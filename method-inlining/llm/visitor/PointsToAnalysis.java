package visitor;

import syntaxtree.*;
import java.util.*;

/**
 * Flow-sensitive, context-sensitive (value-context) points-to analysis.
 *
 * Abstract state:
 *   P : VarName  -> Set<AllocSite>   (points-to map for locals/params/this)
 *   T : (siteId, FieldName) -> Set<AllocSite>  (heap map)
 *
 * Transfer rules:
 *   alloc  x = new A()   =>  P(x) = {Ri}          (strong update)
 *   copy   x = y         =>  P(x) = P(y)           (strong update)
 *   load   x = y.f       =>  P(x) = U{ T(o,f) | o in P(y) }
 *   store  x.f = y       =>  for each o in P(x): T(o,f) |= P(y)  (weak update)
 *
 * At join points (if/while/for) we take the union of outgoing branch states.
 *
 * Context sensitivity: each method is analysed once per distinct receiver
 * points-to set (value context).  The result is cached so repeated calls with
 * the same context reuse the summary.
 *
 * All "which alternative is this NodeChoice?" questions are answered by
 * visitor dispatch — no instanceof checks appear in the analysis logic.
 * The only remaining instanceof calls are in the standard equals() overrides
 * of the two value-type inner classes (AllocSite, PtState), which is
 * unavoidable idiomatic Java and carries no type-dispatch logic.
 */
public class PointsToAnalysis extends GJDepthFirst<Void, PointsToAnalysis.PtState> {

    // -----------------------------------------------------------------------
    // Public data structures
    // -----------------------------------------------------------------------

    /** Immutable allocation-site label. */
    public static class AllocSite {
        public final String className;
        public final String siteId;
        public AllocSite(String cls, String id) { className = cls; siteId = id; }
        @Override public String toString() { return siteId + ":" + className; }
        @Override public boolean equals(Object o) {
            // Standard equals boilerplate — not type-dispatch logic.
            return o instanceof AllocSite && siteId.equals(((AllocSite) o).siteId);
        }
        @Override public int hashCode() { return siteId.hashCode(); }
    }

    /** Mutable points-to state threaded through the visitor. */
    public static class PtState {
        public final Map<String, Set<AllocSite>> varMap;
        public final Map<String, Map<String, Set<AllocSite>>> heapMap;

        public PtState() {
            varMap  = new LinkedHashMap<>();
            heapMap = new LinkedHashMap<>();
        }

        public PtState copy() {
            PtState s = new PtState();
            for (Map.Entry<String, Set<AllocSite>> e : varMap.entrySet())
                s.varMap.put(e.getKey(), new LinkedHashSet<>(e.getValue()));
            for (Map.Entry<String, Map<String, Set<AllocSite>>> e : heapMap.entrySet()) {
                Map<String, Set<AllocSite>> inner = new LinkedHashMap<>();
                for (Map.Entry<String, Set<AllocSite>> f : e.getValue().entrySet())
                    inner.put(f.getKey(), new LinkedHashSet<>(f.getValue()));
                s.heapMap.put(e.getKey(), inner);
            }
            return s;
        }

        public void joinWith(PtState other) {
            for (Map.Entry<String, Set<AllocSite>> e : other.varMap.entrySet())
                varMap.computeIfAbsent(e.getKey(), k -> new LinkedHashSet<>())
                      .addAll(e.getValue());
            for (Map.Entry<String, Map<String, Set<AllocSite>>> e : other.heapMap.entrySet()) {
                Map<String, Set<AllocSite>> myInner =
                    heapMap.computeIfAbsent(e.getKey(), k -> new LinkedHashMap<>());
                for (Map.Entry<String, Set<AllocSite>> f : e.getValue().entrySet())
                    myInner.computeIfAbsent(f.getKey(), k -> new LinkedHashSet<>())
                           .addAll(f.getValue());
            }
        }

        public void alloc(String var, AllocSite site) {
            Set<AllocSite> s = new LinkedHashSet<>();
            s.add(site);
            varMap.put(var, s);
        }

        public void copy(String lhs, String rhs) {
            varMap.put(lhs, new LinkedHashSet<>(varMap.getOrDefault(rhs, Collections.emptySet())));
        }

        public void load(String lhs, String recv, String field) {
            Set<AllocSite> recvSet = varMap.getOrDefault(recv, Collections.emptySet());
            Set<AllocSite> result  = new LinkedHashSet<>();
            for (AllocSite site : recvSet) {
                Map<String, Set<AllocSite>> fieldMap = heapMap.get(site.siteId);
                if (fieldMap != null) {
                    Set<AllocSite> fs = fieldMap.get(field);
                    if (fs != null) result.addAll(fs);
                }
            }
            varMap.put(lhs, result);
        }

        public void store(String recv, String field, String rhs) {
            Set<AllocSite> recvSet = varMap.getOrDefault(recv, Collections.emptySet());
            Set<AllocSite> rhsSet  = varMap.getOrDefault(rhs, Collections.emptySet());
            for (AllocSite site : recvSet) {
                heapMap.computeIfAbsent(site.siteId, k -> new LinkedHashMap<>())
                       .computeIfAbsent(field, k -> new LinkedHashSet<>())
                       .addAll(rhsSet);
            }
        }

        public Set<AllocSite> pts(String var) {
            return varMap.getOrDefault(var, Collections.emptySet());
        }

        @Override
        public boolean equals(Object o) {
            // Standard equals boilerplate — not type-dispatch logic.
            return o instanceof PtState
                && varMap.equals(((PtState) o).varMap)
                && heapMap.equals(((PtState) o).heapMap);
        }

        @Override public int hashCode() { return varMap.hashCode(); }
    }

    // -----------------------------------------------------------------------
    // Internals
    // -----------------------------------------------------------------------

    private final ClassInfo classInfo;
    private int allocCounter = 0;
    private String currentClass = null;
    private final Map<AllocationExpression, AllocSite> allocSites = new IdentityHashMap<>();
    private final Map<String, PtState> methodResultCache = new LinkedHashMap<>();

    public PointsToAnalysis(ClassInfo ci) { this.classInfo = ci; }

    private String freshSite() { return "R" + (++allocCounter); }

    private AllocSite siteFor(AllocationExpression ae) {
        AllocSite existing = allocSites.get(ae);
        if (existing != null) return existing;
        AllocSite site = new AllocSite(ae.f1.f0.tokenImage, freshSite());
        allocSites.put(ae, site);
        return site;
    }

    // -----------------------------------------------------------------------
    // Visitor — structural nodes
    // -----------------------------------------------------------------------

    @Override
    public Void visit(Goal n, PtState state) {
        n.f0.accept(this, state);
        n.f1.accept(this, state);
        return null;
    }

    @Override
    public Void visit(MainClass n, PtState state) {
        n.f14.accept(this, state);
        n.f15.accept(this, state);
        return null;
    }

    @Override
    public Void visit(ClassDeclaration n, PtState state) {
        String savedClass = currentClass;
        currentClass = n.f1.f0.tokenImage;
        n.f4.accept(this, state);
        currentClass = savedClass;
        return null;
    }

    @Override
    public Void visit(ClassExtendsDeclaration n, PtState state) {
        String savedClass = currentClass;
        currentClass = n.f1.f0.tokenImage;
        n.f6.accept(this, state);
        currentClass = savedClass;
        return null;
    }

    @Override
    public Void visit(MethodDeclaration n, PtState state) {
        PtState methodState = new PtState();
        if (currentClass != null) {
            Set<AllocSite> thisPts = new LinkedHashSet<>();
            thisPts.add(new AllocSite(currentClass, "THIS:" + currentClass));
            methodState.varMap.put("this", thisPts);
        }
        n.f7.accept(this, methodState);
        n.f8.accept(this, methodState);
        return null;
    }

    // -----------------------------------------------------------------------
    // Visitor — statements
    // -----------------------------------------------------------------------

    /**
     * AssignmentStatement: f0=Identifier f1="=" f2=RhsExpression f3=";"
     *
     * RhsExpression.f0 is a NodeChoice between DotExpression and Expression.
     * Instead of instanceof, we dispatch through a small visitor that carries
     * the lhs name and the current state, and overrides exactly the two
     * alternatives.
     *
     * Was:
     *   Node rhs = n.f2.f0.choice;
     *   if (rhs instanceof DotExpression) { ... }
     *   else { handleExprAssign(lhs, (Expression) rhs, state); }
     */
    @Override
    public Void visit(AssignmentStatement n, PtState state) {
        String lhs = n.f0.f0.tokenImage;
        // Dispatch into RhsExpression via RhsVisitor — no instanceof needed.
        n.f2.accept(new RhsVisitor(lhs, state), null);
        return null;
    }

    /**
     * RhsVisitor handles the two alternatives of RhsExpression:
     *   f0 -> DotExpression() | Expression()
     *
     * Grammar of RhsExpression (from GJDepthFirst):
     *   f0 -> DotExpression() | Expression()
     *
     * Grammar of DotExpression:
     *   f0 -> Identifier()  f1 -> "."  f2 -> Identifier()
     *   => x = y.f  (load)
     *
     * For Expression we delegate further to ExprAssignVisitor.
     */
    private class RhsVisitor extends GJDepthFirst<Void, Void> {
        private final String  lhs;
        private final PtState state;
        RhsVisitor(String lhs, PtState state) { this.lhs = lhs; this.state = state; }

        /** x = y.f  — load rule. */
        @Override
        public Void visit(DotExpression n, Void a) {
            String recv  = n.f0.f0.tokenImage;
            String field = n.f2.f0.tokenImage;
            state.load(lhs, recv, field);
            return null;
        }

        /**
         * x = <Expression>
         * Delegate to ExprAssignVisitor to handle the Expression alternatives.
         */
        @Override
        public Void visit(Expression n, Void a) {
            n.accept(new ExprAssignVisitor(lhs, state), null);
            return null;
        }
    }

    /**
     * ExprAssignVisitor handles the PTS-relevant alternatives of Expression
     * on the RHS of an assignment.  Expression.f0 is a NodeChoice over:
     *   AndExpression | CompareExpression | PlusExpression | MinusExpression
     *   | TimesExpression | ArrayLookup | ArrayLength | PrimaryExpression
     *
     * Only PrimaryExpression can carry object-typed values; the rest are
     * arithmetic/boolean and do not affect the points-to sets.
     * Within PrimaryExpression.f0 (NodeChoice) the relevant alternatives are:
     *   AllocationExpression  =>  alloc rule
     *   Identifier            =>  copy rule
     *   ThisExpression        =>  copy from "this"
     * All other alternatives (literals, array alloc, not-expr) are ignored.
     *
     * Was: handleExprAssign + objectChoice with instanceof chains.
     */
    private class ExprAssignVisitor extends GJDepthFirst<Void, Void> {
        private final String  lhs;
        private final PtState state;
        ExprAssignVisitor(String lhs, PtState state) { this.lhs = lhs; this.state = state; }

        /**
         * PrimaryExpression.f0 is itself a NodeChoice — dispatch into it.
         * GJDepthFirst.visit(PrimaryExpression) already calls n.f0.accept,
         * so we just need to override the concrete alternatives below.
         */
        @Override
        public Void visit(PrimaryExpression n, Void a) {
            n.f0.accept(this, a);   // descend into the NodeChoice
            return null;
        }

        /** x = new A()  — alloc rule. */
        @Override
        public Void visit(AllocationExpression n, Void a) {
            state.alloc(lhs, siteFor(n));
            return null;
        }

        /** x = y  — copy rule. */
        @Override
        public Void visit(Identifier n, Void a) {
            state.copy(lhs, n.f0.tokenImage);
            return null;
        }

        /** x = this  — copy rule from the receiver object. */
        @Override
        public Void visit(ThisExpression n, Void a) {
            state.copy(lhs, "this");
            return null;
        }

        // All other Expression alternatives (arithmetic, array, literals,
        // NotExpression, ArrayAllocationExpression) do not produce object
        // references — fall through to the GJDepthFirst no-op default.
    }

    @Override
    public Void visit(FieldAssignmentStatement n, PtState state) {
        // x.f = y  (store)
        String recv  = n.f0.f0.tokenImage;
        String field = n.f2.f0.tokenImage;
        // Extract rhs variable name from ConstOrId via visitor.
        String rhs = new ConstOrIdNameVisitor().nameOf(n.f4);
        if (rhs != null) state.store(recv, field, rhs);
        return null;
    }

    @Override
    public Void visit(IfStatement n, PtState state) {
        PtState thenState = state.copy();
        PtState elseState = state.copy();
        n.f4.accept(this, thenState);
        n.f6.accept(this, elseState);
        state.joinWith(thenState);
        state.joinWith(elseState);
        return null;
    }

    @Override
    public Void visit(WhileStatement n, PtState state) {
        PtState prev;
        do {
            prev = state.copy();
            n.f4.accept(this, state);
            state.joinWith(prev);
        } while (!state.equals(prev));
        return null;
    }

    @Override
    public Void visit(ForStatement n, PtState state) {
        // Init: treat the initialiser expression like an assignment.
        n.f4.accept(new ExprAssignVisitor(n.f2.f0.tokenImage, state), null);
        PtState prev;
        do {
            prev = state.copy();
            n.f12.accept(this, state);
            // Update: treat the update expression like an assignment.
            n.f10.accept(new ExprAssignVisitor(n.f8.f0.tokenImage, state), null);
            state.joinWith(prev);
        } while (!state.equals(prev));
        return null;
    }

    /**
     * MessageSendStatement:
     *   f0 -> ( InlineAnn() )?
     *   f1 -> ( VoidMessageSendStmt() | RetMessageSendStmt() )
     *
     * f1 is a NodeChoice.  Instead of instanceof we override visit methods
     * for both alternatives in an inner visitor.
     *
     * Was:
     *   Node inner = n.f1.choice;
     *   if (inner instanceof VoidMessageSendStmt) { ... }
     *   else { RetMessageSendStmt rms = (RetMessageSendStmt) inner; ... }
     */
    @Override
    public Void visit(MessageSendStatement n, PtState state) {
        n.f1.accept(new MessageSendStmtInnerVisitor(state), null);
        return null;
    }

    /**
     * Dispatches into the two alternatives of the NodeChoice inside
     * MessageSendStatement.f1 without any instanceof test.
     */
    private class MessageSendStmtInnerVisitor extends GJDepthFirst<Void, Void> {
        private final PtState state;
        MessageSendStmtInnerVisitor(PtState state) { this.state = state; }

        /** VoidMessageSendStmt: f0=MessageSend f1=";" — no return value. */
        @Override
        public Void visit(VoidMessageSendStmt n, Void a) {
            processMessageSend(n.f0, null, state);
            return null;
        }

        /**
         * RetMessageSendStmt: f0=Identifier f1="=" f2=MessageSend f3=";"
         * The return value is assigned to f0.
         */
        @Override
        public Void visit(RetMessageSendStmt n, Void a) {
            processMessageSend(n.f2, n.f0.f0.tokenImage, state);
            return null;
        }
    }

    /**
     * Core inter-procedural transfer for a single MessageSend.
     *
     * The receiver primary expression sits in ms.f0 (PrimaryExpression).
     * To determine whether it is an Identifier or ThisExpression (the two
     * cases we can track precisely) we use ReceiverNameVisitor, which
     * overrides exactly those two nodes and returns the variable name.
     *
     * Was:
     *   Node primary = ms.f0.f0.choice;
     *   if (primary instanceof Identifier) { recv = ...; }
     *   else if (primary instanceof ThisExpression) { recv = "this"; }
     *   else { return; }
     */
    private void processMessageSend(MessageSend ms, String lhs, PtState state) {
        // Extract receiver name via visitor dispatch — no instanceof.
        String recv = new ReceiverNameVisitor().nameOf(ms.f0);
        if (recv == null) return;   // complex receiver; cannot track precisely

        String method = ms.f2.f0.tokenImage;
        Set<AllocSite> recvPts = new LinkedHashSet<>(state.pts(recv));

        if (recvPts.size() == 1) {
            AllocSite site = recvPts.iterator().next();
            MethodDeclaration callee = classInfo.lookupMethod(site.className, method);
            if (callee != null && !isRecursiveCallee(site.className, method)) {
                PtState calleeState = callMethod(callee, site.className, recvPts, ms, state);
                if (lhs != null)
                    propagateReturn(lhs, callee, calleeState, state);
            }
        } else if (recvPts.size() > 1) {
            for (AllocSite site : recvPts) {
                MethodDeclaration callee = classInfo.lookupMethod(site.className, method);
                if (callee != null && !isRecursiveCallee(site.className, method)) {
                    PtState cs = callMethod(callee, site.className,
                                           Collections.singleton(site), ms, state);
                    if (lhs != null) propagateReturn(lhs, callee, cs, state);
                }
            }
        }
    }

    private boolean isRecursiveCallee(String className, String methodName) {
        String ownerClass = classInfo.owningClass(className, methodName);
        return ownerClass != null && classInfo.isRecursive(ownerClass, methodName);
    }

    /**
     * Propagate the return-value points-to set from callee into lhs in caller.
     *
     * MethodDeclaration.f10 is a ConstOrId node.
     * ConstOrId.f0 is a NodeChoice: Identifier | IntegerLiteral | TrueLiteral | FalseLiteral
     * Only Identifier carries an object reference we can track.
     *
     * Was:
     *   Node retChoice = callee.f10.f0.choice;
     *   if (retChoice instanceof Identifier) { ... }
     *
     * Now: ConstOrIdNameVisitor.nameOf() returns the name when it is an
     * Identifier and null for all literal alternatives.
     */
    private void propagateReturn(String lhs, MethodDeclaration callee,
                                 PtState calleeState, PtState callerState) {
        String retVar = new ConstOrIdNameVisitor().nameOf(callee.f10);
        if (retVar == null) return;   // return value is a literal — no object pts
        Set<AllocSite> retPts = calleeState.pts(retVar);
        if (!retPts.isEmpty())
            callerState.varMap
                .computeIfAbsent(lhs, k -> new LinkedHashSet<>())
                .addAll(retPts);
    }

    private PtState callMethod(MethodDeclaration callee, String className,
                               Set<AllocSite> recvPts,
                               MessageSend callSite, PtState callerState) {
        PtState calleeState = new PtState();
        calleeState.varMap.put("this", new LinkedHashSet<>(recvPts));

        List<String> params   = classInfo.getParamNames(className, callee.f2.f0.tokenImage);
        List<String> argNames = extractArgNames(callSite);

        String cacheKey = cacheKey(className, callee.f2.f0.tokenImage,
                                   recvPts, argNames, callerState);
        PtState cached = methodResultCache.get(cacheKey);
        if (cached != null) {
            mergeHeap(callerState, cached);
            return cached;
        }

        for (int i = 0; i < params.size(); i++) {
            String argName = (i < argNames.size()) ? argNames.get(i) : null;
            Set<AllocSite> argPts = (argName != null)
                ? new LinkedHashSet<>(callerState.pts(argName))
                : Collections.emptySet();
            calleeState.varMap.put(params.get(i), argPts);
        }

        // Deep-copy caller heap into callee
        for (Map.Entry<String, Map<String, Set<AllocSite>>> e : callerState.heapMap.entrySet()) {
            Map<String, Set<AllocSite>> innerCopy = new LinkedHashMap<>();
            for (Map.Entry<String, Set<AllocSite>> f : e.getValue().entrySet())
                innerCopy.put(f.getKey(), new LinkedHashSet<>(f.getValue()));
            calleeState.heapMap.put(e.getKey(), innerCopy);
        }

        callee.f7.accept(this, calleeState);
        callee.f8.accept(this, calleeState);

        mergeHeap(callerState, calleeState);
        methodResultCache.put(cacheKey, calleeState);
        return calleeState;
    }

    // -----------------------------------------------------------------------
    // Inner helper visitors — replace all instanceof-based helpers
    // -----------------------------------------------------------------------

    /**
     * ReceiverNameVisitor: given a PrimaryExpression (ms.f0), returns the
     * variable name if the receiver is an Identifier or ThisExpression,
     * or null for any other primary (complex expressions we cannot track).
     *
     * Replaces the inline instanceof chain in processMessageSend:
     *   if (primary instanceof Identifier) ...
     *   else if (primary instanceof ThisExpression) ...
     *   else return;   // cannot track
     *
     * Usage:  String recv = new ReceiverNameVisitor().nameOf(ms.f0);
     */
    private static class ReceiverNameVisitor extends GJDepthFirst<String, Void> {

        String nameOf(PrimaryExpression pe) {
            return pe.accept(this, null);
        }

        /**
         * PrimaryExpression.f0 is a NodeChoice — descend into it so that the
         * concrete-alternative overrides below are reached.
         */
        @Override
        public String visit(PrimaryExpression n, Void a) {
            return n.f0.accept(this, a);
        }

        /** Receiver is a plain variable: return its name. */
        @Override
        public String visit(Identifier n, Void a) {
            return n.f0.tokenImage;
        }

        /** Receiver is 'this': use the sentinel name. */
        @Override
        public String visit(ThisExpression n, Void a) {
            return "this";
        }

        /**
         * All other PrimaryExpression alternatives
         * (IntegerLiteral, TrueLiteral, FalseLiteral,
         *  ArrayAllocationExpression, AllocationExpression, NotExpression)
         * cannot be a meaningful receiver — return null.
         * GJDepthFirst already returns null by default, so no overrides needed.
         */
    }

    /**
     * ConstOrIdNameVisitor: given a ConstOrId node, returns the identifier
     * name if the choice is an Identifier, or null for any literal alternative.
     *
     * ConstOrId.f0 is a NodeChoice over:
     *   IntegerLiteral | Identifier | TrueLiteral | FalseLiteral
     *
     * Replaces two former instanceof helpers:
     *   • constOrIdName(ConstOrId)   — used in extractArgNames and FieldAssignment
     *   • the instanceof Identifier check in propagateReturn
     *
     * Usage:  String name = new ConstOrIdNameVisitor().nameOf(constOrIdNode);
     */
    private static class ConstOrIdNameVisitor extends GJDepthFirst<String, Void> {

        String nameOf(ConstOrId coi) {
            return coi.accept(this, null);
        }

        /**
         * ConstOrId.f0 is a NodeChoice — descend so the concrete overrides fire.
         */
        @Override
        public String visit(ConstOrId n, Void a) {
            return n.f0.accept(this, a);
        }

        /** The ConstOrId is an identifier — return its name. */
        @Override
        public String visit(Identifier n, Void a) {
            return n.f0.tokenImage;
        }

        /**
         * IntegerLiteral, TrueLiteral, FalseLiteral — not an object reference.
         * GJDepthFirst returns null by default; no explicit overrides needed.
         */
    }

    // -----------------------------------------------------------------------
    // Remaining helpers (no instanceof)
    // -----------------------------------------------------------------------

    /**
     * Extract argument variable names from a MessageSend's ArgList.
     * Uses ConstOrIdNameVisitor instead of the old constOrIdName helper.
     * Returns null entries for non-identifier actuals; callers must handle nulls.
     */
    private List<String> extractArgNames(MessageSend ms) {
        List<String> args = new ArrayList<>();
        if (!ms.f4.present()) return args;
        ArgList al = (ArgList) ms.f4.node;
        ConstOrIdNameVisitor nameVis = new ConstOrIdNameVisitor();
        args.add(nameVis.nameOf(al.f0));
        for (Enumeration<Node> e = al.f1.elements(); e.hasMoreElements(); ) {
            ArgRest ar = (ArgRest) e.nextElement();
            args.add(nameVis.nameOf(ar.f1));
        }
        return args;
    }

    private void mergeHeap(PtState target, PtState source) {
        for (Map.Entry<String, Map<String, Set<AllocSite>>> e : source.heapMap.entrySet()) {
            Map<String, Set<AllocSite>> targetFields =
                target.heapMap.computeIfAbsent(e.getKey(), k -> new LinkedHashMap<>());
            for (Map.Entry<String, Set<AllocSite>> f : e.getValue().entrySet())
                targetFields.computeIfAbsent(f.getKey(), k -> new LinkedHashSet<>())
                            .addAll(f.getValue());
        }
    }

    private String cacheKey(String className, String methodName, Set<AllocSite> recvPts,
                            List<String> argNames, PtState callerState) {
        StringBuilder sb = new StringBuilder();
        sb.append(className).append("::").append(methodName)
          .append("@this=").append(recvPts);
        for (int i = 0; i < argNames.size(); i++) {
            String argName = argNames.get(i);
            sb.append("|a").append(i).append("=");
            if (argName != null) sb.append(callerState.pts(argName));
        }
        return sb.toString();
    }

    /** Public query: points-to set for a variable in the given state. */
    public Set<AllocSite> getReceiverPts(String recv, PtState state) {
        return state.pts(recv);
    }
}