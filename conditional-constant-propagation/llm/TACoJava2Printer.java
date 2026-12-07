import visitor.GJDepthFirst;
import syntaxtree.*;
import java.util.*;

/**
 * TACoJava2Printer.java
 *
 * Emits a TACoJava2 program with constant propagation and dead-code
 * elimination applied.
 *
 * KEY DESIGN DECISIONS
 * --------------------
 *
 * 1. MessageSend RHS is replaced by a constant only when the call is
 *    provably pure and the ICCP summary at that call site is constant.
 *    Otherwise the call expression is preserved verbatim.
 *
 *    Example:
 *       rec = c.constFn();       // pure and summary says 42
 *       imp = c.printFn();       // impure, must stay a call
 *    Output:
 *       rec = 42;
 *       imp = c.printFn();
 *
 * 2. The LIVE lattice is updated forward statement-by-statement.
 *    Substitution reads from the lattice AT THE CURRENT PROGRAM POINT.
 *
 * 3. Arguments to method calls are substituted (known constants
 *    are replaced with literals in the argument list).
 *
 * Field numbering (tacojava.jj): see ConstantPropagator for full table.
 */
public class TACoJava2Printer extends GJDepthFirst<String, Void> {

    private static final int MAX_WHILE_ANALYSIS_ITERATIONS = 50;

    private final SymbolTable        st;
    private final InterproceduralCCP iccp;
    private final DeadCodeAnalyzer   dce;

    private int    indent = 0;
    private static final String IND = "   ";

    /** LIVE lattice updated forward as statements are printed. */
    private Map<String, ConstantPropagator.LatticeValue> lattice
        = Collections.emptyMap();

    private String currentClass  = null;
    private String currentMethod = null;

    // ----------------------------------------------------------------
    public TACoJava2Printer(SymbolTable st) {
        this.st   = st;
        this.iccp = InterproceduralCCP.analyze(st);
        this.dce  = DeadCodeAnalyzer.analyze(st, iccp);
    }

    // ----------------------------------------------------------------
    private void println(String s) { System.out.println(s); }
    private void println()         { System.out.println(); }
    private String ind() {
        StringBuilder sb = new StringBuilder();
        for (int i = 0; i < indent; i++) sb.append(IND);
        return sb.toString();
    }

    // ----------------------------------------------------------------
    // Constant substitution: replace a variable name with its literal
    // if the CURRENT live lattice has a known constant for it.
    // ----------------------------------------------------------------
    private String sub(String varName) {
//System.err.println("SUB(" + varName + ") sees " + lattice.get(varName));
        ConstantPropagator.LatticeValue v = lattice.get(varName);
        if (v != null && v.isConstant()) {
            if (v.isInt())  return String.valueOf(v.getIntValue());
            if (v.isBool()) return String.valueOf(v.getBoolValue());
        }
        return varName;
    }

    private Boolean staticBool(String condVar) {
        ConstantPropagator.LatticeValue v = lattice.get(condVar);
        if (v != null && v.isBool()) return v.getBoolValue();
        return null;
    }

    // ----------------------------------------------------------------
    // Method entry / exit
    // ----------------------------------------------------------------
    private void setupMethod(String cls, String meth) {
        currentClass  = cls;
        currentMethod = meth;
        lattice = new HashMap<>(iccp.getResult(cls, meth));

        SymbolTable.MethodInfo mi = st.getMethod(cls, meth);
        if (mi != null) {
            List<String> paramNames = new ArrayList<>(mi.params.keySet());
            for (int i = 0; i < paramNames.size(); i++) {
                String p = paramNames.get(i);
                if (isScalar(mi.params.get(p).type))
                    lattice.put(p, iccp.getParamSummary(cls, meth, i));
            }
            for (Map.Entry<String, SymbolTable.VarInfo> e : mi.locals.entrySet())
                if (isScalar(e.getValue().type))
                    lattice.put(e.getKey(), ConstantPropagator.LatticeValue.TOP);
        }
    }

    private void teardownMethod() {
        lattice       = Collections.emptyMap();
        currentMethod = null;
    }

    private Map<String, ConstantPropagator.LatticeValue> copyLattice() {
        return new HashMap<>(lattice);
    }
    private void restoreLattice(Map<String, ConstantPropagator.LatticeValue> saved) {
        lattice.clear(); lattice.putAll(saved);
    }

    private int loopIterationBudget(int vars) {
        return Math.max(8, 4 * Math.max(1, vars));
    }

    // ----------------------------------------------------------------
    // evalExpr: compute the abstract value of an expression using the
    // CURRENT live lattice.  Used to advance the lattice on assignments.
    //
    // For MessageSend: return the ICCP return summary.  If the call is
    // pure and constant, visit(AssignmentStatement) may print the
    // constant directly; otherwise the call text is preserved.
    // ----------------------------------------------------------------
    private ConstantPropagator.LatticeValue evalExpr(Node n) {
        if (n == null) return ConstantPropagator.LatticeValue.BOTTOM;
        if (n instanceof NodeChoice)   return evalExpr(((NodeChoice)n).choice);
        if (n instanceof NodeOptional) {
            NodeOptional no = (NodeOptional)n;
            return no.present() ? evalExpr(no.node) : ConstantPropagator.LatticeValue.BOTTOM;
        }
        if (n instanceof Expression)        return evalExpr(((Expression)n).f0);
        if (n instanceof PrimaryExpression) return evalExpr(((PrimaryExpression)n).f0);

        if (n instanceof IntegerLiteral) {
            try { return ConstantPropagator.LatticeValue.ofInt(
                    Integer.parseInt(((IntegerLiteral)n).f0.tokenImage)); }
            catch (NumberFormatException e) { return ConstantPropagator.LatticeValue.BOTTOM; }
        }
        if (n instanceof TrueLiteral)  return ConstantPropagator.LatticeValue.ofBool(true);
        if (n instanceof FalseLiteral) return ConstantPropagator.LatticeValue.ofBool(false);
        if (n instanceof Identifier)
            return lattice.getOrDefault(((Identifier)n).f0.tokenImage,
                                        ConstantPropagator.LatticeValue.BOTTOM);

        if (n instanceof PlusExpression) {
            PlusExpression e = (PlusExpression)n;
            ConstantPropagator.LatticeValue l = lattice.getOrDefault(e.f0.f0.tokenImage, ConstantPropagator.LatticeValue.BOTTOM);
            ConstantPropagator.LatticeValue r = lattice.getOrDefault(e.f2.f0.tokenImage, ConstantPropagator.LatticeValue.BOTTOM);
            if (l.isInt() && r.isInt()){ return ConstantPropagator.LatticeValue.ofInt(l.getIntValue() + r.getIntValue());}
            return ConstantPropagator.LatticeValue.BOTTOM;
        }
        if (n instanceof MinusExpression) {
            MinusExpression e = (MinusExpression)n;
            ConstantPropagator.LatticeValue l = lattice.getOrDefault(e.f0.f0.tokenImage, ConstantPropagator.LatticeValue.BOTTOM);
            ConstantPropagator.LatticeValue r = lattice.getOrDefault(e.f2.f0.tokenImage, ConstantPropagator.LatticeValue.BOTTOM);
            if (l.isInt() && r.isInt()) return ConstantPropagator.LatticeValue.ofInt(l.getIntValue() - r.getIntValue());
            return ConstantPropagator.LatticeValue.BOTTOM;
        }
        if (n instanceof TimesExpression) {
            TimesExpression e = (TimesExpression)n;
            ConstantPropagator.LatticeValue l = lattice.getOrDefault(e.f0.f0.tokenImage, ConstantPropagator.LatticeValue.BOTTOM);
            ConstantPropagator.LatticeValue r = lattice.getOrDefault(e.f2.f0.tokenImage, ConstantPropagator.LatticeValue.BOTTOM);
            if (l.isInt() && r.isInt()) return ConstantPropagator.LatticeValue.ofInt(l.getIntValue() * r.getIntValue());
            return ConstantPropagator.LatticeValue.BOTTOM;
        }
        if (n instanceof CompareExpression) {
            CompareExpression e = (CompareExpression)n;
            ConstantPropagator.LatticeValue l = lattice.getOrDefault(e.f0.f0.tokenImage, ConstantPropagator.LatticeValue.BOTTOM);
            ConstantPropagator.LatticeValue r = lattice.getOrDefault(e.f2.f0.tokenImage, ConstantPropagator.LatticeValue.BOTTOM);
            if (l.isInt() && r.isInt()) return ConstantPropagator.LatticeValue.ofBool(l.getIntValue() < r.getIntValue());
            return ConstantPropagator.LatticeValue.BOTTOM;
        }
        if (n instanceof NotExpression) {
            ConstantPropagator.LatticeValue v = lattice.getOrDefault(
                ((NotExpression)n).f1.f0.tokenImage, ConstantPropagator.LatticeValue.BOTTOM);
            if (v.isBool()) return ConstantPropagator.LatticeValue.ofBool(!v.getBoolValue());
            return ConstantPropagator.LatticeValue.BOTTOM;
        }
        if (n instanceof MessageSend) {
            // Only used to advance the LHS lattice value, NOT for printing.
            MessageSend ms = (MessageSend)n;
            String receiverType = resolveReceiverType(ms.f0);
            String calleeMethod = ms.f2.f0.tokenImage;
            if (receiverType == null) return ConstantPropagator.LatticeValue.BOTTOM;

            Set<String> targets = st.getDispatchTargetClasses(receiverType, calleeMethod);
            if (targets.isEmpty()) return ConstantPropagator.LatticeValue.BOTTOM;

            ConstantPropagator.LatticeValue result = ConstantPropagator.LatticeValue.TOP;
            for (String calleeClass : targets)
                result = ConstantPropagator.LatticeValue.meet(
                    result, iccp.getReturnSummary(calleeClass, calleeMethod));
            return result;
        }
        return ConstantPropagator.LatticeValue.BOTTOM;
    }

    private String resolveReceiverType(PrimaryExpression pe) {
        Node choice = pe.f0.choice;
        if (choice instanceof Identifier) {
            SymbolTable.VarInfo vi = st.lookupVar(currentClass, currentMethod,
                ((Identifier)choice).f0.tokenImage);
            return (vi != null) ? vi.type : null;
        }
        if (choice instanceof ThisExpression)      return currentClass;
        if (choice instanceof AllocationExpression)
            return ((AllocationExpression)choice).f1.f0.tokenImage;
        return null;
    }

    private static boolean isScalar(String type) {
        return "int".equals(type) || "boolean".equals(type);
    }

    // ================================================================
    // Goal / class / method structure
    // ================================================================

    @Override
    public String visit(Goal n, Void argu) {
        n.f0.accept(this, argu);
        println();
        for (Node td : n.f1.nodes) { td.accept(this, argu); println(); }
        return null;
    }

    @Override
    public String visit(MainClass n, Void argu) {
        String cname = n.f1.f0.tokenImage;
        String aname = n.f11.f0.tokenImage;
        println("class " + cname + " {");
        indent++;
        println(ind() + "public static void main(String[] " + aname + ") {");
        indent++;
        setupMethod(cname, "main");
        for (Node vd : n.f14.nodes) vd.accept(this, argu);
        printStmtList(n.f15.nodes);
        teardownMethod();
        currentClass = null;
        indent--;
        println(ind() + "}");
        indent--;
        println("}");
        return null;
    }

    @Override public String visit(TypeDeclaration n, Void argu) { n.f0.accept(this, argu); return null; }

    @Override
    public String visit(ClassDeclaration n, Void argu) {
        println("class " + n.f1.f0.tokenImage + " {");
        indent++;
        currentClass = n.f1.f0.tokenImage;
        for (Node vd : n.f3.nodes) vd.accept(this, argu);
        boolean printedMethod = false;
        for (Node md : n.f4.nodes) {
            MethodDeclaration m = (MethodDeclaration) md;
            if (!dce.isMethodReachable(currentClass, m.f2.f0.tokenImage)) continue;
            println();
            md.accept(this, argu);
            printedMethod = true;
        }
        currentClass = null;
        indent--;
        println("}");
        return null;
    }

    @Override
    public String visit(ClassExtendsDeclaration n, Void argu) {
        println("class " + n.f1.f0.tokenImage + " extends " + n.f3.f0.tokenImage + " {");
        indent++;
        currentClass = n.f1.f0.tokenImage;
        for (Node vd : n.f5.nodes) vd.accept(this, argu);
        for (Node md : n.f6.nodes) {
            MethodDeclaration m = (MethodDeclaration) md;
            if (!dce.isMethodReachable(currentClass, m.f2.f0.tokenImage)) continue;
            println();
            md.accept(this, argu);
        }
        currentClass = null;
        indent--;
        println("}");
        return null;
    }

    @Override
    public String visit(VarDeclaration n, Void argu) {
        println(ind() + typeStr(n.f0) + " " + n.f1.f0.tokenImage + ";");
        return null;
    }

    @Override
    public String visit(MethodDeclaration n, Void argu) {
        String retType = typeStr(n.f1);
        String mname   = n.f2.f0.tokenImage;
        String params  = n.f4.present()
            ? formalParamListStr((FormalParameterList)n.f4.node) : "";
        println(ind() + "public " + retType + " " + mname + "(" + params + ") {");
        indent++;
        setupMethod(currentClass, mname);
        for (Node vd : n.f7.nodes) vd.accept(this, argu);
        printStmtList(n.f8.nodes);
        println(ind() + "return " + sub(n.f10.f0.tokenImage) + ";");
        teardownMethod();
        indent--;
        println(ind() + "}");
        return null;
    }

    // ================================================================
    // Statement list + dispatcher
    // ================================================================

    private void printStmtList(List<Node> stmts) {
        for (Node sn : stmts) printStmt(sn);
    }

    private void printStmt(Node n) {
        Node stmt = unwrapStmt(n);
        if (stmt == null) return;
        if (currentMethod != null && dce.isEmpty(currentClass, currentMethod, stmt)) {
            advanceStmt(stmt);
            return;
        }
        if      (stmt instanceof Block)                    visit((Block)stmt, null);
        else if (stmt instanceof AssignmentStatement)      visit((AssignmentStatement)stmt, null);
        else if (stmt instanceof ArrayAssignmentStatement) visit((ArrayAssignmentStatement)stmt, null);
        else if (stmt instanceof FieldAssignmentStatement) visit((FieldAssignmentStatement)stmt, null);
        else if (stmt instanceof IfStatement)              visit((IfStatement)stmt, null);
        else if (stmt instanceof WhileStatement)           visit((WhileStatement)stmt, null);
        else if (stmt instanceof ForStatement)             visit((ForStatement)stmt, null);
        else if (stmt instanceof PrintStatement)           visit((PrintStatement)stmt, null);
    }

    @Override
    public String visit(Block n, Void argu) {
        println(ind() + "{");
        indent++;
        printStmtList(n.f1.nodes);
        indent--;
        println(ind() + "}");
        return null;
    }

    // ================================================================
    // AssignmentStatement: f0=Id f1="=" f2=Expression f3=";"
    //
    // Printing rules:
    //   RHS is a MessageSend
    //     → print a constant literal iff the call is pure and the return
    //       summary is constant at this point; otherwise print the call.
    //       In both cases update the LHS lattice with the summary value.
    //   RHS evaluates to a known constant
    //     → print the constant literal, update LHS lattice.
    //   Otherwise
    //     → print verbatim source text, update LHS lattice to BOTTOM.
    // ================================================================
    @Override
    public String visit(AssignmentStatement n, Void argu) {
        String lhs = n.f0.f0.tokenImage;

        // Unwrap to the actual expression node
        Node exprNode = unwrapExpr(n.f2);

        if (dce.lowerToVoidCall(currentClass, currentMethod, n)
                && exprNode instanceof MessageSend) {
            ConstantPropagator.LatticeValue rhsVal = evalExpr(exprNode);
            println(ind() + msgSendStr((MessageSend)exprNode) + ";");
            lattice.put(lhs, rhsVal);
            return null;
        }

        String rhsStr;
        ConstantPropagator.LatticeValue rhsVal;

        if (exprNode instanceof MessageSend) {
            rhsVal = evalExpr(exprNode);
            if (rhsVal.isConstant()
                    && dce.isPureCall(currentClass, currentMethod, (MessageSend) exprNode)) {
                rhsStr = rhsVal.isInt()
                    ? String.valueOf(rhsVal.getIntValue())
                    : String.valueOf(rhsVal.getBoolValue());
            } else {
                rhsStr = msgSendStr((MessageSend)exprNode);
            }
        } else {
            rhsVal = evalExpr(n.f2);
//System.err.println("ASSIGN " + lhs + " := " + rhsVal);
            if (rhsVal.isConstant()) {
                rhsStr = rhsVal.isInt()
                    ? String.valueOf(rhsVal.getIntValue())
                    : String.valueOf(rhsVal.getBoolValue());
            } else {
                rhsStr = exprStr(n.f2);
            }
        }

        println(ind() + lhs + " = " + rhsStr + ";");

        // Advance live lattice
        //if (lattice.containsKey(lhs))
            lattice.put(lhs, rhsVal);
//System.err.println("LATTICE AFTER " + lhs + " = " + lattice.get(lhs));

        return null;
    }

    /** Unwrap statement wrappers before DCE/printer dispatch. */
    private Node unwrapStmt(Node n) {
        if (n instanceof Statement)   return unwrapStmt(((Statement)n).f0.choice);
        if (n instanceof NodeChoice)  return unwrapStmt(((NodeChoice)n).choice);
        if (n instanceof NodeOptional) {
            NodeOptional no = (NodeOptional)n;
            return no.present() ? unwrapStmt(no.node) : null;
        }
        return n;
    }

    /** Unwrap NodeChoice/NodeOptional/Expression/PrimaryExpression wrappers. */
    private Node unwrapExpr(Node n) {
        if (n instanceof NodeChoice)    return unwrapExpr(((NodeChoice)n).choice);
        if (n instanceof NodeOptional)  {
            NodeOptional no = (NodeOptional)n;
            return no.present() ? unwrapExpr(no.node) : n;
        }
        if (n instanceof Expression)        return unwrapExpr(((Expression)n).f0);
        if (n instanceof PrimaryExpression) return unwrapExpr(((PrimaryExpression)n).f0);
        return n;
    }

    @Override
    public String visit(ArrayAssignmentStatement n, Void argu) {
        // f0=Id f1="[" f2=Id f3="]" f4="=" f5=Id f6=";"
        println(ind()
            + n.f0.f0.tokenImage
            + "[" + sub(n.f2.f0.tokenImage) + "]"
            + " = " + sub(n.f5.f0.tokenImage) + ";");
        return null;
    }

    private void printControlledStmt(Node n) {
        Node stmt = unwrapStmt(n);
        if (stmt == null || dce.isEmpty(currentClass, currentMethod, stmt)) {
            println(ind() + "{");
            println(ind() + "}");
            return;
        }
        if (stmt instanceof Block) {
            printStmt(stmt);
            return;
        }
        println(ind() + "{");
        indent++;
        printStmt(stmt);
        indent--;
        println(ind() + "}");
    }

    private void printFlattened(Node n) {
        Node stmt = unwrapStmt(n);
        if (stmt == null) return;
        if (stmt instanceof Block) {
            for (Node inner : ((Block)stmt).f1.nodes) printStmt(inner);
            return;
        }
        printStmt(stmt);
    }

    private Map<String, ConstantPropagator.LatticeValue> meetLattices(
            Map<String, ConstantPropagator.LatticeValue> a,
            Map<String, ConstantPropagator.LatticeValue> b) {
        Map<String, ConstantPropagator.LatticeValue> out = new HashMap<>();
        Set<String> vars = new LinkedHashSet<>();
        vars.addAll(a.keySet());
        vars.addAll(b.keySet());
        for (String v : vars) {
            out.put(v, ConstantPropagator.LatticeValue.meet(
                a.getOrDefault(v, ConstantPropagator.LatticeValue.TOP),
                b.getOrDefault(v, ConstantPropagator.LatticeValue.TOP)));
        }
        return out;
    }

    private Map<String, ConstantPropagator.LatticeValue> computeWhileHead(WhileStatement n) {
        String condVar = n.f2.f0.tokenImage;
        Boolean known = staticBool(condVar);
        if (known != null && !known) return copyLattice();

        Map<String, ConstantPropagator.LatticeValue> entry = copyLattice();
        Map<String, ConstantPropagator.LatticeValue> head = copyLattice();
        for (int iteration = 0; iteration < MAX_WHILE_ANALYSIS_ITERATIONS; iteration++) {
            restoreLattice(head);
            advanceStmt(n.f4);
            Map<String, ConstantPropagator.LatticeValue> back = copyLattice();
            Map<String, ConstantPropagator.LatticeValue> next = meetLattices(entry, back);
            if (next.equals(head)) {
                head = next;
                break;
            }
            head = next;
        }
        restoreLattice(entry);
        return head;
    }

    private Map<String, ConstantPropagator.LatticeValue> computeForHead(ForStatement n) {
        Map<String, ConstantPropagator.LatticeValue> before = copyLattice();
        ConstantPropagator.LatticeValue initVal = evalExpr(n.f4);
        lattice.put(n.f2.f0.tokenImage, initVal);

        ConstantPropagator.LatticeValue condVal = evalExpr(n.f6);
        if (condVal.isBool() && !condVal.getBoolValue()) {
            Map<String, ConstantPropagator.LatticeValue> dead = copyLattice();
            restoreLattice(before);
            return dead;
        }

        Map<String, ConstantPropagator.LatticeValue> entry = copyLattice();
        Map<String, ConstantPropagator.LatticeValue> head = copyLattice();
        int remaining = loopIterationBudget(head.size());
        while (remaining-- > 0) {
            restoreLattice(head);
            advanceStmt(n.f12);
            lattice.put(n.f8.f0.tokenImage, evalExpr(n.f10));
            Map<String, ConstantPropagator.LatticeValue> back = copyLattice();
            Map<String, ConstantPropagator.LatticeValue> next = meetLattices(entry, back);
            if (next.equals(head)) {
                break;  // Fixed point reached
            }
            head = next;
        }
        restoreLattice(before);
        return head;
    }

    private void advanceStmt(Node n) {
        Node stmt = unwrapStmt(n);
        if (stmt == null) return;

        if (stmt instanceof Block) {
            for (Node inner : ((Block)stmt).f1.nodes) advanceStmt(inner);
            return;
        }

        if (stmt instanceof AssignmentStatement) {
            AssignmentStatement as = (AssignmentStatement)stmt;
            lattice.put(as.f0.f0.tokenImage, evalExpr(as.f2));
            return;
        }

        if (stmt instanceof IfStatement) {
            IfStatement is = (IfStatement)stmt;
            String condVar = is.f2.f0.tokenImage;
            Boolean known = staticBool(condVar);
            if (known != null) {
                advanceStmt(known ? is.f4 : is.f6);
            } else {
                Map<String, ConstantPropagator.LatticeValue> save = copyLattice();
                advanceStmt(is.f4);
                Map<String, ConstantPropagator.LatticeValue> afterThen = copyLattice();
                restoreLattice(save);
                advanceStmt(is.f6);
                Map<String, ConstantPropagator.LatticeValue> afterElse = copyLattice();
                for (String v : new HashSet<>(lattice.keySet()))
                    lattice.put(v, ConstantPropagator.LatticeValue.meet(
                        afterThen.getOrDefault(v, ConstantPropagator.LatticeValue.TOP),
                        afterElse.getOrDefault(v, ConstantPropagator.LatticeValue.TOP)));
            }
            return;
        }

        if (stmt instanceof WhileStatement) {
            WhileStatement ws = (WhileStatement)stmt;
            restoreLattice(computeWhileHead(ws));
            return;
        }

        if (stmt instanceof ForStatement) {
            restoreLattice(computeForHead((ForStatement)stmt));
        }
    }

    @Override
    public String visit(FieldAssignmentStatement n, Void argu) {
        // f0=Id f1="." f2=Id f3="=" f4=Id f5=";"
        println(ind()
            + n.f0.f0.tokenImage + "." + n.f2.f0.tokenImage
            + " = " + sub(n.f4.f0.tokenImage) + ";");
        return null;
    }

    // ================================================================
    // IfStatement: f0="if" f1="(" f2=Id f3=")" f4=Stmt f5="else" f6=Stmt
    // ================================================================
    @Override
    public String visit(IfStatement n, Void argu) {
        if (dce.isEmpty(currentClass, currentMethod, n)) return null;

        String  condVar = n.f2.f0.tokenImage;
        Boolean known   = staticBool(condVar);

        if (known != null) {
            if (known) printFlattened(n.f4);
            else       printFlattened(n.f6);
        } else {
            Map<String, ConstantPropagator.LatticeValue> save = copyLattice();
            println(ind() + "if (" + sub(condVar) + ")");
            printControlledStmt(n.f4);
            Map<String, ConstantPropagator.LatticeValue> afterThen = copyLattice();

            restoreLattice(save);
            println(ind() + "else");
            printControlledStmt(n.f6);
            Map<String, ConstantPropagator.LatticeValue> afterElse = copyLattice();

            for (String v : new HashSet<>(lattice.keySet()))
                lattice.put(v, ConstantPropagator.LatticeValue.meet(
                    afterThen.getOrDefault(v, ConstantPropagator.LatticeValue.TOP),
                    afterElse.getOrDefault(v, ConstantPropagator.LatticeValue.TOP)));
        }
        return null;
    }

    // ================================================================
    // WhileStatement: f0="while" f1="(" f2=Id f3=")" f4=Stmt
    // ================================================================
    @Override
    public String visit(WhileStatement n, Void argu) {
        if (dce.isEmpty(currentClass, currentMethod, n)) return null;

        String  condVar = n.f2.f0.tokenImage;
        Boolean known   = staticBool(condVar);

        if (known != null && !known) return null; // dead loop

        Map<String, ConstantPropagator.LatticeValue> before = copyLattice();
        Map<String, ConstantPropagator.LatticeValue> head = computeWhileHead(n);

        println(ind() + "while (" + condVar + ")");
        restoreLattice(head);
        printControlledStmt(n.f4);
        restoreLattice(head);
        return null;
    }

    // ForStatement
    @Override
    public String visit(ForStatement n, Void argu) {
        if (dce.isEmpty(currentClass, currentMethod, n)) return null;

        Map<String, ConstantPropagator.LatticeValue> before = copyLattice();
        ConstantPropagator.LatticeValue initVal = evalExpr(n.f4);
        String initStr = initVal.isConstant()
            ? (initVal.isInt() ? String.valueOf(initVal.getIntValue())
                               : String.valueOf(initVal.getBoolValue()))
            : exprVerbatim(n.f4);

        lattice.put(n.f2.f0.tokenImage, initVal);
        ConstantPropagator.LatticeValue condVal = evalExpr(n.f6);
        if (condVal.isBool() && !condVal.getBoolValue()) {
            restoreLattice(before);
            return null;
        }

        Map<String, ConstantPropagator.LatticeValue> head = computeForHead(n);
        restoreLattice(head);

        ConstantPropagator.LatticeValue updVal = evalExpr(n.f10);
        String updStr = updVal.isConstant()
            ? (updVal.isInt() ? String.valueOf(updVal.getIntValue())
                              : String.valueOf(updVal.getBoolValue()))
            : exprStr(n.f10);

        println(ind() + "for ("
            + n.f2.f0.tokenImage + " = " + initStr + "; "
            + exprStr(n.f6) + "; "
            + n.f8.f0.tokenImage + " = " + updStr + ")");
        printControlledStmt(n.f12);
        restoreLattice(head);
        return null;
    }

    @Override
    public String visit(PrintStatement n, Void argu) {
        println(ind() + "System.out.println(" + sub(n.f2.f0.tokenImage) + ");");
        return null;
    }

    // ================================================================
    // exprStr: substitute known-constant identifiers.
    // Used in "read" contexts: condition vars, array indices, call args,
    // for-loop conditions, and the argument list of message sends.
    // ================================================================
    private String exprStr(Node n) {
        if (n == null) return "";
        if (n instanceof NodeChoice)   return exprStr(((NodeChoice)n).choice);
        if (n instanceof NodeOptional) {
            NodeOptional no = (NodeOptional)n; return no.present() ? exprStr(no.node) : "";
        }
        if (n instanceof Expression)        return exprStr(((Expression)n).f0);
        if (n instanceof PrimaryExpression) return exprStr(((PrimaryExpression)n).f0);

        if (n instanceof IntegerLiteral) return ((IntegerLiteral)n).f0.tokenImage;
        if (n instanceof TrueLiteral)    return "true";
        if (n instanceof FalseLiteral)   return "false";
        if (n instanceof ThisExpression) return "this";
        if (n instanceof Identifier)     return sub(((Identifier)n).f0.tokenImage);

        if (n instanceof CompareExpression) {
            CompareExpression e = (CompareExpression)n;
            return sub(e.f0.f0.tokenImage) + " < " + sub(e.f2.f0.tokenImage);
        }
        if (n instanceof PlusExpression) {
            PlusExpression e = (PlusExpression)n;
            return sub(e.f0.f0.tokenImage) + " + " + sub(e.f2.f0.tokenImage);
        }
        if (n instanceof MinusExpression) {
            MinusExpression e = (MinusExpression)n;
            return sub(e.f0.f0.tokenImage) + " - " + sub(e.f2.f0.tokenImage);
        }
        if (n instanceof TimesExpression) {
            TimesExpression e = (TimesExpression)n;
            return sub(e.f0.f0.tokenImage) + " * " + sub(e.f2.f0.tokenImage);
        }
        if (n instanceof NotExpression)
            return "!" + sub(((NotExpression)n).f1.f0.tokenImage);
        if (n instanceof ArrayLookup) {
            ArrayLookup e = (ArrayLookup)n;
            return e.f0.f0.tokenImage + "[" + sub(e.f2.f0.tokenImage) + "]";
        }
        if (n instanceof ArrayLength)
            return ((ArrayLength)n).f0.f0.tokenImage + ".length";
        if (n instanceof FieldRead) {
            FieldRead e = (FieldRead)n;
            return e.f0.f0.tokenImage + "." + e.f2.f0.tokenImage;
        }
        if (n instanceof AllocationExpression)
            return "new " + ((AllocationExpression)n).f1.f0.tokenImage + "()";
        if (n instanceof ArrayAllocationExpression)
            return "new int[" + sub(((ArrayAllocationExpression)n).f3.f0.tokenImage) + "]";
        if (n instanceof MessageSend)
            return msgSendStr((MessageSend)n);
        return "/* ? */";
    }

    /**
     * Render a MessageSend with its arguments substituted.
     * This method only renders the call text; call-to-constant rewriting
     * is handled by visit(AssignmentStatement).
     * Arguments that are known constants are substituted with their literals.
     */
    private String msgSendStr(MessageSend ms) {
        String recv = exprStr(ms.f0.f0);          // receiver (PrimaryExpression.f0)
        String meth = ms.f2.f0.tokenImage;
        StringBuilder args = new StringBuilder();
        if (ms.f4.present()) {
            ArgList al = (ArgList)ms.f4.node;
            // ArgList: f0=Identifier f1=(ArgRest)*
            args.append(sub(al.f0.f0.tokenImage));
            for (Node ar : al.f1.nodes)
                args.append(", ").append(sub(((ArgRest)ar).f1.f0.tokenImage));
        }
        return recv + "." + meth + "(" + args + ")";
    }

    // ================================================================
    // exprVerbatim: print without ANY substitution.
    // Used as fallback for assignment RHS / for-loop update when the
    // whole expression is not a known constant.
    // ================================================================
    private String exprVerbatim(Node n) {
        if (n == null) return "";
        if (n instanceof NodeChoice)   return exprVerbatim(((NodeChoice)n).choice);
        if (n instanceof NodeOptional) {
            NodeOptional no = (NodeOptional)n; return no.present() ? exprVerbatim(no.node) : "";
        }
        if (n instanceof Expression)        return exprVerbatim(((Expression)n).f0);
        if (n instanceof PrimaryExpression) return exprVerbatim(((PrimaryExpression)n).f0);

        if (n instanceof IntegerLiteral) return ((IntegerLiteral)n).f0.tokenImage;
        if (n instanceof TrueLiteral)    return "true";
        if (n instanceof FalseLiteral)   return "false";
        if (n instanceof ThisExpression) return "this";
        if (n instanceof Identifier)     return ((Identifier)n).f0.tokenImage; // no sub()

        if (n instanceof CompareExpression) {
            CompareExpression e = (CompareExpression)n;
            return e.f0.f0.tokenImage + " < " + e.f2.f0.tokenImage;
        }
        if (n instanceof PlusExpression) {
            PlusExpression e = (PlusExpression)n;
            return e.f0.f0.tokenImage + " + " + e.f2.f0.tokenImage;
        }
        if (n instanceof MinusExpression) {
            MinusExpression e = (MinusExpression)n;
            return e.f0.f0.tokenImage + " - " + e.f2.f0.tokenImage;
        }
        if (n instanceof TimesExpression) {
            TimesExpression e = (TimesExpression)n;
            return e.f0.f0.tokenImage + " * " + e.f2.f0.tokenImage;
        }
        if (n instanceof NotExpression)
            return "!" + ((NotExpression)n).f1.f0.tokenImage;
        if (n instanceof ArrayLookup) {
            ArrayLookup e = (ArrayLookup)n;
            return e.f0.f0.tokenImage + "[" + e.f2.f0.tokenImage + "]";
        }
        if (n instanceof ArrayLength)
            return ((ArrayLength)n).f0.f0.tokenImage + ".length";
        if (n instanceof FieldRead) {
            FieldRead e = (FieldRead)n;
            return e.f0.f0.tokenImage + "." + e.f2.f0.tokenImage;
        }
        if (n instanceof AllocationExpression)
            return "new " + ((AllocationExpression)n).f1.f0.tokenImage + "()";
        if (n instanceof ArrayAllocationExpression)
            return "new int[" + ((ArrayAllocationExpression)n).f3.f0.tokenImage + "]";
        if (n instanceof MessageSend) {
            // Even in verbatim mode: calls are printed verbatim (no arg sub)
            MessageSend ms = (MessageSend)n;
            String recv = exprVerbatim(ms.f0.f0);
            String meth = ms.f2.f0.tokenImage;
            StringBuilder args = new StringBuilder();
            if (ms.f4.present()) {
                ArgList al = (ArgList)ms.f4.node;
                args.append(al.f0.f0.tokenImage);
                for (Node ar : al.f1.nodes)
                    args.append(", ").append(((ArgRest)ar).f1.f0.tokenImage);
            }
            return recv + "." + meth + "(" + args + ")";
        }
        return "/* ? */";
    }

    // ================================================================
    // Type / param helpers
    // ================================================================
    private String typeStr(Type t) {
        Node c = t.f0.choice;
        if (c instanceof ArrayType)   return "int[]";
        if (c instanceof BooleanType) return "boolean";
        if (c instanceof IntegerType) return "int";
        if (c instanceof Identifier)  return ((Identifier)c).f0.tokenImage;
        return "void";
    }

    private String formalParamListStr(FormalParameterList fpl) {
        StringBuilder sb = new StringBuilder(fpStr(fpl.f0));
        for (Node fr : fpl.f1.nodes)
            sb.append(", ").append(fpStr(((FormalParameterRest)fr).f1));
        return sb.toString();
    }

    private String fpStr(FormalParameter fp) {
        return typeStr(fp.f0) + " " + fp.f1.f0.tokenImage;
    }

    // ================================================================
    // Collect LHS variables assigned in a subtree (for while widening)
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
