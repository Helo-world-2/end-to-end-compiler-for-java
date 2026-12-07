import visitor.GJDepthFirst;
import syntaxtree.*;
import java.util.*;

/**
 * ConstantPropagator.java
 *
 * Intra-procedural CCP for one method.
 *
 * Parameter handling (inter-procedural, insensitive):
 *   - Each parameter is seeded from the shared paramSummary table
 *     (meet of all call-site argument values seen so far).
 *   - If no entry exists yet, we seed TOP (optimistic).
 *
 * When a MessageSend is encountered we delegate to
 * InterproceduralCCP.querySummary() which records the call edge and
 * returns the current best-known return summary for the callee.
 *
 * Lattice per scalar variable:
 *   TOP            – not yet assigned / not yet called with this arg
 *   CONSTANT_INT   – always a known integer
 *   CONSTANT_BOOL  – always a known boolean
 *   BOTTOM         – value not statically known
 *
 * Field numbering (tacojava.jj):
 *   AssignmentStatement:  f0=Identifier f1="=" f2=Expression f3=";"
 *   IfStatement:  f0="if" f1="(" f2=Identifier f3=")" f4=Stmt f5="else" f6=Stmt
 *   WhileStatement: f0="while" f1="(" f2=Identifier f3=")" f4=Statement
 *   Block:          f0="{" f1=(Statement)* f2="}"
 *   IntegerLiteral: f0=NodeToken
 */
public class ConstantPropagator {

    // ================================================================
    // Lattice value
    // ================================================================

    public static class LatticeValue {
        public enum Kind { TOP, CONSTANT_INT, CONSTANT_BOOL, BOTTOM }

        public final Kind kind;
        private final int     intVal;
        private final boolean boolVal;

        public static final LatticeValue TOP    = new LatticeValue(Kind.TOP,    0, false);
        public static final LatticeValue BOTTOM = new LatticeValue(Kind.BOTTOM, 0, false);

        private LatticeValue(Kind k, int iv, boolean bv) {
            kind = k; intVal = iv; boolVal = bv;
        }

        public static LatticeValue ofInt(int v)      { return new LatticeValue(Kind.CONSTANT_INT,  v, false); }
        public static LatticeValue ofBool(boolean v) { return new LatticeValue(Kind.CONSTANT_BOOL, 0, v); }

        public boolean isTop()      { return kind == Kind.TOP; }
        public boolean isBottom()   { return kind == Kind.BOTTOM; }
        public boolean isConstant() { return kind == Kind.CONSTANT_INT || kind == Kind.CONSTANT_BOOL; }
        public boolean isInt()      { return kind == Kind.CONSTANT_INT; }
        public boolean isBool()     { return kind == Kind.CONSTANT_BOOL; }
        public int     getIntValue()  { return intVal; }
        public boolean getBoolValue() { return boolVal; }

        /** Greatest lower bound (lattice meet). */
        public static LatticeValue meet(LatticeValue a, LatticeValue b) {
            if (a.isBottom() || b.isBottom()) return BOTTOM;
            if (a.isTop()) return b;
            if (b.isTop()) return a;
            if (a.kind == Kind.CONSTANT_INT  && b.kind == Kind.CONSTANT_INT)
                return (a.intVal  == b.intVal)  ? a : BOTTOM;
            if (a.kind == Kind.CONSTANT_BOOL && b.kind == Kind.CONSTANT_BOOL)
                return (a.boolVal == b.boolVal) ? a : BOTTOM;
            return BOTTOM;
        }

        @Override
        public boolean equals(Object o) {
            if (!(o instanceof LatticeValue)) return false;
            LatticeValue v = (LatticeValue) o;
            if (kind != v.kind) return false;
            if (kind == Kind.CONSTANT_INT)  return intVal  == v.intVal;
            if (kind == Kind.CONSTANT_BOOL) return boolVal == v.boolVal;
            return true;
        }

        @Override public int hashCode() {
            return kind.hashCode() * 31 + intVal + (boolVal ? 1 : 0);
        }

        @Override public String toString() {
            switch (kind) {
                case TOP:           return "TOP";
                case BOTTOM:        return "BOTTOM";
                case CONSTANT_INT:  return "INT(" + intVal + ")";
                case CONSTANT_BOOL: return "BOOL(" + boolVal + ")";
            }
            return "?";
        }
    }

    // ================================================================
    // Fields
    // ================================================================

    private final SymbolTable        st;
    private final String             className;
    private final String             methodName;
    private final InterproceduralCCP iccp;   // null when running standalone

    private Map<String, LatticeValue> lattice;

    // ================================================================
    // Constructors
    // ================================================================

    /**
     * Full constructor: used by InterproceduralCCP (inter-procedural mode).
     * MessageSend evaluation consults the shared summary table.
     */
    public ConstantPropagator(SymbolTable st,
                               String className,
                               String methodName,
                               InterproceduralCCP iccp) {
        this.st         = st;
        this.className  = className;
        this.methodName = methodName;
        this.iccp       = iccp;
    }

    /**
     * Convenience constructor for standalone / intra-only use.
     * MessageSend returns BOTTOM (no inter-procedural propagation).
     */
    public ConstantPropagator(SymbolTable st, String className, String methodName) {
        this(st, className, methodName, null);
    }

    // ================================================================
    // Main entry point
    // ================================================================

    public Map<String, LatticeValue> analyze() {
        SymbolTable.MethodInfo mi = st.getMethod(className, methodName);
        if (mi == null) return Collections.emptyMap();

        lattice = initialLattice(mi);

        // A whole-method restart loop is unnecessary here and can create
        // non-termination risks if state is accidentally reused across passes.
        // Back-edges are handled explicitly inside processWhile/processFor.
        for (Node stmt : mi.body)
            processStatement(stmt);

        return Collections.unmodifiableMap(new HashMap<>(lattice));
    }

    // ================================================================
    // Statement processing
    // ================================================================

    private void processStatement(Node n) {
        if (n == null) return;

        if (n instanceof Statement) {
            processStatement(((Statement) n).f0.choice);
            return;
        }
        if (n instanceof NodeChoice) {
            processStatement(((NodeChoice) n).choice);
            return;
        }
        if (n instanceof NodeOptional) {
            NodeOptional no = (NodeOptional) n;
            if (no.present()) processStatement(no.node);
            return;
        }

        if      (n instanceof AssignmentStatement) processAssign((AssignmentStatement) n);
        else if (n instanceof IfStatement)         processIf((IfStatement) n);
        else if (n instanceof WhileStatement)      processWhile((WhileStatement) n);
        else if (n instanceof ForStatement)        processFor((ForStatement) n);
        else if (n instanceof Block)               processBlock((Block) n);
    }

    // AssignmentStatement: f0=Identifier f1="=" f2=Expression f3=";"
    private void processAssign(AssignmentStatement n) {
        String lhs = n.f0.f0.tokenImage;
        if (!lattice.containsKey(lhs)) return;

        // Sequential assignment: the new value simply replaces the old one.
        // Meet is only used at join points (if-branches), not here.
        LatticeValue rhs = evalExpression(n.f2);
        lattice.put(lhs, rhs);
    }

    // IfStatement: f0="if" f1="(" f2=Identifier f3=")" f4=Stmt f5="else" f6=Stmt
    private void processIf(IfStatement n) {
        String condVar = n.f2.f0.tokenImage;
        LatticeValue cond = lattice.getOrDefault(condVar, LatticeValue.BOTTOM);

        if (cond.isBool()) {
            // Statically known: only the live branch runs
            if (cond.getBoolValue()) processStatement(n.f4);
            else                     processStatement(n.f6);
        } else {
            // Unknown: process both branches and join (meet) their effects
            Map<String, LatticeValue> save = copyLattice();
            processStatement(n.f4);
            Map<String, LatticeValue> afterThen = copyLattice();

            restoreLattice(save);
            processStatement(n.f6);
            Map<String, LatticeValue> afterElse = copyLattice();

            for (String v : lattice.keySet())
                lattice.put(v, LatticeValue.meet(
                    afterThen.getOrDefault(v, LatticeValue.TOP),
                    afterElse.getOrDefault(v, LatticeValue.TOP)));
        }
    }

    // WhileStatement: f0="while" f1="(" f2=Identifier f3=")" f4=Statement
    private void processWhile(WhileStatement n) {
        String condVar = n.f2.f0.tokenImage;
        LatticeValue cond = lattice.getOrDefault(condVar, LatticeValue.BOTTOM);

        // Dead loop: body never executes
        if (cond.isBool() && !cond.getBoolValue()) return;

        Map<String, LatticeValue> entry = copyLattice();
        Map<String, LatticeValue> head  = copyLattice();
        Set<Map<String, LatticeValue>> seen = new HashSet<>();
        seen.add(new HashMap<>(head));
        int remaining = loopIterationBudget(head.size());
        boolean changed = true;
        while (changed && remaining-- > 0) {
            restoreLattice(head);
            processStatement(n.f4);
            Map<String, LatticeValue> back = copyLattice();
            Map<String, LatticeValue> next = meetLattices(entry, back);
            if (!seen.add(new HashMap<>(next)) && !next.equals(head)) {
                head = meetLattices(head, next);
                break;
            }
            changed = !next.equals(head);
            head = next;
        }
        restoreLattice(head);
    }

    // ForStatement: f0="for" ... f12=Statement
    private void processFor(ForStatement n) {
        String initVar = n.f2.f0.tokenImage;
        if (lattice.containsKey(initVar))
            lattice.put(initVar, evalExpression(n.f4));

        LatticeValue cond = evalExpression(n.f6);
        if (cond.isBool() && !cond.getBoolValue()) return;

        Map<String, LatticeValue> entry = copyLattice();
        Map<String, LatticeValue> head  = copyLattice();
        Set<Map<String, LatticeValue>> seen = new HashSet<>();
        seen.add(new HashMap<>(head));
        int remaining = loopIterationBudget(head.size());
        boolean changed = true;
        while (changed && remaining-- > 0) {
            restoreLattice(head);
            processStatement(n.f12);
            String updVar = n.f8.f0.tokenImage;
            if (lattice.containsKey(updVar))
                lattice.put(updVar, evalExpression(n.f10));
            Map<String, LatticeValue> back = copyLattice();
            Map<String, LatticeValue> next = meetLattices(entry, back);
            if (!seen.add(new HashMap<>(next)) && !next.equals(head)) {
                head = meetLattices(head, next);
                break;
            }
            changed = !next.equals(head);
            head = next;
        }
        restoreLattice(head);
    }

    // Block: f0="{" f1=(Statement)* f2="}"
    private void processBlock(Block n) {
        for (Node sn : n.f1.nodes)
            processStatement(sn);
    }

    // ================================================================
    // Expression evaluation
    // ================================================================

    private LatticeValue evalExpression(Node n) {
        if (n == null) return LatticeValue.BOTTOM;

        if (n instanceof NodeChoice)   return evalExpression(((NodeChoice) n).choice);
        if (n instanceof NodeOptional) {
            NodeOptional no = (NodeOptional) n;
            return no.present() ? evalExpression(no.node) : LatticeValue.BOTTOM;
        }

        if (n instanceof Expression)        return evalExpression(((Expression) n).f0);
        if (n instanceof PrimaryExpression) return evalExpression(((PrimaryExpression) n).f0);

        if (n instanceof Identifier)        return evalId((Identifier) n);
        if (n instanceof IntegerLiteral)    return evalIntLit((IntegerLiteral) n);
        if (n instanceof TrueLiteral)       return LatticeValue.ofBool(true);
        if (n instanceof FalseLiteral)      return LatticeValue.ofBool(false);

        if (n instanceof CompareExpression) return evalCompare((CompareExpression) n);
        if (n instanceof PlusExpression)    return evalPlus((PlusExpression) n);
        if (n instanceof MinusExpression)   return evalMinus((MinusExpression) n);
        if (n instanceof TimesExpression)   return evalTimes((TimesExpression) n);
        if (n instanceof NotExpression)     return evalNot((NotExpression) n);

        // Inter-procedural: consult shared summary table
        if (n instanceof MessageSend) {
            LatticeValue result = evalMessageSend((MessageSend) n);
            // Also propagate argument values into the callee's paramSummary
            if (iccp != null && n instanceof MessageSend)
                propagateArgs((MessageSend) n);
            return result;
        }

        if (n instanceof AllocationExpression)      return LatticeValue.BOTTOM;
        if (n instanceof ArrayAllocationExpression) return LatticeValue.BOTTOM;
        if (n instanceof ArrayLookup)               return LatticeValue.BOTTOM;
        if (n instanceof ArrayLength)               return LatticeValue.BOTTOM;
        if (n instanceof FieldRead)                 return LatticeValue.BOTTOM;
        if (n instanceof ThisExpression)            return LatticeValue.BOTTOM;

        return LatticeValue.BOTTOM;
    }

    // ----------------------------------------------------------------
    // MessageSend: f0=PrimaryExpression f1="." f2=Identifier f3="(" f4=(ArgList)? f5=")"
    // ----------------------------------------------------------------
    private LatticeValue evalMessageSend(MessageSend ms) {
        if (iccp == null) return LatticeValue.BOTTOM;

        String calleeMethod = ms.f2.f0.tokenImage;
        String receiverType = resolveReceiverType(ms.f0);
        if (receiverType == null) return LatticeValue.BOTTOM;

        Set<String> targets = st.getDispatchTargetClasses(receiverType, calleeMethod);
        if (targets.isEmpty()) return LatticeValue.BOTTOM;

        LatticeValue result = LatticeValue.TOP;
        for (String calleeClass : targets) {
            result = LatticeValue.meet(result,
                iccp.querySummary(className, methodName, calleeClass, calleeMethod));
        }
        return result;
    }

    /**
     * Push the lattice values of actual arguments into the callee's
     * paramSummary (meet with whatever is already there).
     * If the summary changes, InterproceduralCCP re-queues the callee.
     */
    private void propagateArgs(MessageSend ms) {
        String calleeMethod = ms.f2.f0.tokenImage;
        String receiverType = resolveReceiverType(ms.f0);
        if (receiverType == null || !ms.f4.present()) return;

        ArgList al = (ArgList) ms.f4.node;
        List<LatticeValue> argVals = new ArrayList<>();
        argVals.add(evalExpression(al.f0));   // first arg (Identifier → evalId)
        for (Node ar : al.f1.nodes)
            argVals.add(evalExpression(((ArgRest) ar).f1));

        for (String calleeClass : st.getDispatchTargetClasses(receiverType, calleeMethod)) {
            SymbolTable.MethodInfo mi = st.lookupMethod(calleeClass, calleeMethod);
            if (mi == null) continue;
            iccp.meetParamSummary(calleeClass, calleeMethod, argVals,
                                  className, methodName);
        }
    }

    /**
     * Resolve the static class type of a message-send receiver.
     */
    private String resolveReceiverType(PrimaryExpression pe) {
        Node choice = pe.f0.choice;

        if (choice instanceof Identifier) {
            String varName = ((Identifier) choice).f0.tokenImage;
            SymbolTable.VarInfo vi = st.lookupVar(className, methodName, varName);
            return (vi != null) ? vi.type : null;
        }
        if (choice instanceof ThisExpression) {
            return className;
        }
        if (choice instanceof AllocationExpression) {
            return ((AllocationExpression) choice).f1.f0.tokenImage;
        }
        return null;
    }

    // ----------------------------------------------------------------
    // Leaf evaluators
    // ----------------------------------------------------------------

    private LatticeValue evalId(Identifier n) {
        return lattice.getOrDefault(n.f0.tokenImage, LatticeValue.BOTTOM);
    }

    private LatticeValue evalIntLit(IntegerLiteral n) {
        try {
            return LatticeValue.ofInt(Integer.parseInt(n.f0.tokenImage));
        } catch (NumberFormatException e) {
            return LatticeValue.BOTTOM;
        }
    }

    private LatticeValue evalCompare(CompareExpression n) {
        LatticeValue l = evalId(n.f0), r = evalId(n.f2);
        if (l.isInt() && r.isInt())
            return LatticeValue.ofBool(l.getIntValue() < r.getIntValue());
        return LatticeValue.BOTTOM;
    }

    private LatticeValue evalPlus(PlusExpression n) {
        LatticeValue l = evalId(n.f0), r = evalId(n.f2);
        if (l.isInt() && r.isInt())
            return LatticeValue.ofInt(l.getIntValue() + r.getIntValue());
        return LatticeValue.BOTTOM;
    }

    private LatticeValue evalMinus(MinusExpression n) {
        LatticeValue l = evalId(n.f0), r = evalId(n.f2);
        if (l.isInt() && r.isInt())
            return LatticeValue.ofInt(l.getIntValue() - r.getIntValue());
        return LatticeValue.BOTTOM;
    }

    private LatticeValue evalTimes(TimesExpression n) {
        LatticeValue l = evalId(n.f0), r = evalId(n.f2);
        if (l.isInt() && r.isInt())
            return LatticeValue.ofInt(l.getIntValue() * r.getIntValue());
        return LatticeValue.BOTTOM;
    }

    private LatticeValue evalNot(NotExpression n) {
        LatticeValue v = evalId(n.f1);
        if (v.isBool()) return LatticeValue.ofBool(!v.getBoolValue());
        return LatticeValue.BOTTOM;
    }

    // ================================================================
    // Helpers
    // ================================================================

    private static boolean isScalar(String type) {
        return "int".equals(type) || "boolean".equals(type);
    }

    private int loopIterationBudget(int vars) {
        return Math.max(8, 4 * Math.max(1, vars));
    }

    private Map<String, LatticeValue> initialLattice(SymbolTable.MethodInfo mi) {
        Map<String, LatticeValue> seed = new HashMap<>();

        // Parameters: seed from the shared paramSummary table (meet of all
        // call-site arguments). If there is no entry yet, use TOP (optimistic).
        // When called in standalone mode (iccp == null) fall back to BOTTOM.
        List<String> paramNames = new ArrayList<>(mi.params.keySet());
        for (int i = 0; i < paramNames.size(); i++) {
            String pname = paramNames.get(i);
            if (!isScalar(mi.params.get(pname).type)) continue;

            LatticeValue paramSeed =
                (iccp != null)
                    ? iccp.getParamSummary(className, methodName, i)
                    : LatticeValue.BOTTOM;
            seed.put(pname, paramSeed);
        }

        // Locals: TOP — not yet assigned
        for (Map.Entry<String, SymbolTable.VarInfo> e : mi.locals.entrySet())
            if (isScalar(e.getValue().type))
                seed.put(e.getKey(), LatticeValue.TOP);

        return seed;
    }

    private Map<String, LatticeValue> copyLattice()  { return new HashMap<>(lattice); }

    private Map<String, LatticeValue> meetLattices(Map<String, LatticeValue> a,
                                                   Map<String, LatticeValue> b) {
        Map<String, LatticeValue> out = new HashMap<>();
        Set<String> vars = new LinkedHashSet<>();
        vars.addAll(a.keySet());
        vars.addAll(b.keySet());
        for (String v : vars) {
            out.put(v, LatticeValue.meet(
                a.getOrDefault(v, LatticeValue.TOP),
                b.getOrDefault(v, LatticeValue.TOP)));
        }
        return out;
    }

    private void restoreLattice(Map<String, LatticeValue> saved) {
        lattice.clear();
        lattice.putAll(saved);
    }

    // ================================================================
    // Collect all LHS identifiers assigned anywhere in a sub-tree
    // (used for conservative while-loop widening)
    // ================================================================
    private static class AssignedVarsCollector extends GJDepthFirst<Object, Object> {
        final Set<String> assigned = new HashSet<>();

        void collectAssigned(Node n) { n.accept(this, null); }

        @Override
        public Object visit(AssignmentStatement n, Object a) {
            assigned.add(n.f0.f0.tokenImage);
            return super.visit(n, a);
        }
    }
}
