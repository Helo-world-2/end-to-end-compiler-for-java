import syntaxtree.*;
import java.util.*;

/**
 * DeadCodeAnalyzer.java
 *
 * Performs dead assignment elimination, unreachable-code pruning after
 * constant propagation, and method reachability discovery for the final
 * TACoJava2 printer.
 *
 * The analysis is intentionally conservative about side effects:
 * - Assignments are removed only when the defined variable is dead and
 *   the RHS has no side effects.
 * - If the dead RHS is a method call with side effects, the assignment is
 *   rewritten to a standalone call statement in TACoJava2.
 * - while(false) and statically-known if-branches are removed using the
 *   per-program-point lattice produced by the CCP transfer rules.
 * - Methods are printed only if reachable from main through calls that
 *   remain after statement-level DCE.
 */
public class DeadCodeAnalyzer {

    private static final int MAX_WHILE_ANALYSIS_ITERATIONS = 50;

    private final SymbolTable st;
    private final InterproceduralCCP iccp;

    private final Map<String, ForwardData> forwardData = new LinkedHashMap<>();
    private final Map<String, MethodPlan> methodPlans = new LinkedHashMap<>();
    private final Set<String> pureMethods = new LinkedHashSet<>();
    private final Set<String> reachableMethods = new LinkedHashSet<>();

    private DeadCodeAnalyzer(SymbolTable st, InterproceduralCCP iccp) {
        this.st = st;
        this.iccp = iccp;
    }

    public static DeadCodeAnalyzer analyze(SymbolTable st, InterproceduralCCP iccp) {
        DeadCodeAnalyzer dce = new DeadCodeAnalyzer(st, iccp);
        dce.run();
        return dce;
    }

    public boolean isMethodReachable(String cls, String meth) {
        return reachableMethods.contains(InterproceduralCCP.key(cls, meth));
    }

    public boolean isEmpty(String cls, String meth, Node n) {
        MethodPlan plan = methodPlans.get(InterproceduralCCP.key(cls, meth));
        Node actual = unwrapStmt(n);
        return plan != null && actual != null && plan.emptyNodes.contains(actual);
    }

    public boolean lowerToVoidCall(String cls, String meth, AssignmentStatement n) {
        MethodPlan plan = methodPlans.get(InterproceduralCCP.key(cls, meth));
        return plan != null && plan.voidCallAssignments.contains(n);
    }

    public boolean isPureCall(String cls, String meth, MessageSend ms) {
        if (exprHasAllocation(ms)) return false;

        Set<String> callees = resolveCalls(ms, cls, meth);
        if (callees.isEmpty()) return false;

        for (String callee : callees)
            if (!pureMethods.contains(callee))
                return false;
        return true;
    }

    private void run() {
        Map<String, Set<String>> directCalls = new LinkedHashMap<>();
        Set<String> intrinsicImpure = new LinkedHashSet<>();

        for (String methodKey : allMethodKeys()) {
            String[] parts = InterproceduralCCP.splitKey(methodKey);
            String cls = parts[0];
            String meth = parts[1];

            ForwardData fd = scanMethod(cls, meth);
            forwardData.put(methodKey, fd);
            directCalls.put(methodKey, fd.directCalls);
            if (fd.intrinsicallyImpure) intrinsicImpure.add(methodKey);
        }

        pureMethods.clear();
        for (String methodKey : directCalls.keySet())
            if (!intrinsicImpure.contains(methodKey))
                pureMethods.add(methodKey);

        for (String methodKey : allMethodKeys()) {
            String[] parts = InterproceduralCCP.splitKey(methodKey);
            String cls = parts[0];
            String meth = parts[1];

            SymbolTable.MethodInfo mi = st.getMethod(cls, meth);
            if (mi == null) continue;

            MethodPlan plan = new MethodPlan();
            Set<String> liveOut = new LinkedHashSet<>();
            if (mi.returnVar != null) {
                ConstantPropagator.LatticeValue retVal =
                    iccp.getResult(cls, meth).getOrDefault(
                        mi.returnVar, ConstantPropagator.LatticeValue.BOTTOM);
                if (!retVal.isConstant())
                    liveOut.add(mi.returnVar);
            }
            FlowResult result = analyzeStmtList(mi.body, liveOut, cls, meth, plan);
            plan.liveCallees.addAll(result.liveCalls);
            methodPlans.put(methodKey, plan);
        }

        Set<String> impure = new LinkedHashSet<>(intrinsicImpure);

        boolean changed = true;
        while (changed) {
            changed = false;
            for (String methodKey : directCalls.keySet()) {
                if (impure.contains(methodKey)) continue;
                MethodPlan plan = methodPlans.get(methodKey);
                if (plan == null) continue;
                if (hasDeadCallToImpure(methodKey, impure)) {
                    impure.add(methodKey);
                    changed = true;
                    continue;
                }
                for (String callee : plan.liveCallees) {
                    if (impure.contains(callee)) {
                        impure.add(methodKey);
                        changed = true;
                        break;
                    }
                }
            }
        }

        pureMethods.clear();
        for (String methodKey : directCalls.keySet())
            if (!impure.contains(methodKey))
                pureMethods.add(methodKey);

        methodPlans.clear();
        for (String methodKey : allMethodKeys()) {
            String[] parts = InterproceduralCCP.splitKey(methodKey);
            String cls = parts[0];
            String meth = parts[1];

            SymbolTable.MethodInfo mi = st.getMethod(cls, meth);
            if (mi == null) continue;

            MethodPlan plan = new MethodPlan();
            Set<String> liveOut = new LinkedHashSet<>();
            if (mi.returnVar != null) {
                ConstantPropagator.LatticeValue retVal =
                    iccp.getResult(cls, meth).getOrDefault(
                        mi.returnVar, ConstantPropagator.LatticeValue.BOTTOM);
                if (!retVal.isConstant())
                    liveOut.add(mi.returnVar);
            }
            FlowResult result = analyzeStmtList(mi.body, liveOut, cls, meth, plan);
            plan.liveCallees.addAll(result.liveCalls);
            methodPlans.put(methodKey, plan);
        }

        String mainKey = findMainKey();
        if (mainKey == null) return;

        Deque<String> work = new ArrayDeque<>();
        reachableMethods.add(mainKey);
        work.add(mainKey);

        while (!work.isEmpty()) {
            String methodKey = work.removeFirst();
            MethodPlan plan = methodPlans.get(methodKey);
            if (plan == null) continue;
            for (String callee : plan.liveCallees) {
                if (reachableMethods.add(callee))
                    work.addLast(callee);
            }
        }
    }

    private boolean hasDeadCallToImpure(String methodKey, Set<String> impure) {
        MethodPlan plan = methodPlans.get(methodKey);
        if (plan == null) return false;

        String[] parts = InterproceduralCCP.splitKey(methodKey);
        String cls = parts[0];
        String meth = parts[1];

        for (Node n : plan.emptyNodes) {
            if (!(n instanceof AssignmentStatement)) continue;
            Node expr = unwrapExpr(((AssignmentStatement) n).f2);
            if (!(expr instanceof MessageSend)) continue;
            for (String callee : resolveCalls((MessageSend) expr, cls, meth))
                if (impure.contains(callee))
                    return true;
        }
        return false;
    }

    private List<String> allMethodKeys() {
        List<String> keys = new ArrayList<>();
        for (SymbolTable.ClassInfo ci : st.classes.values())
            for (String meth : ci.methods.keySet())
                keys.add(InterproceduralCCP.key(ci.name, meth));
        return keys;
    }

    private String findMainKey() {
        if (st.mainClass == null) return null;
        return InterproceduralCCP.key(st.mainClass.name, "main");
    }

    private ForwardData scanMethod(String cls, String meth) {
        ForwardData data = new ForwardData();
        SymbolTable.MethodInfo mi = st.getMethod(cls, meth);
        if (mi == null) return data;

        Map<String, ConstantPropagator.LatticeValue> lattice = initialLattice(cls, meth);
        scanStmtList(mi.body, lattice, cls, meth, data);
        return data;
    }

    private void scanStmtList(List<Node> stmts,
                              Map<String, ConstantPropagator.LatticeValue> lattice,
                              String cls,
                              String meth,
                              ForwardData data) {
        for (Node stmt : stmts)
            scanStmt(stmt, lattice, cls, meth, data);
    }

    private void scanStmt(Node n,
                          Map<String, ConstantPropagator.LatticeValue> lattice,
                          String cls,
                          String meth,
                          ForwardData data) {
        Node stmt = unwrapStmt(n);
        if (stmt == null) return;

        data.entryLattice.put(stmt, new HashMap<>(lattice));

        if (stmt instanceof Block) {
            scanStmtList(((Block) stmt).f1.nodes, lattice, cls, meth, data);
            return;
        }

        if (stmt instanceof AssignmentStatement) {
            AssignmentStatement as = (AssignmentStatement) stmt;
            collectExprCalls(as.f2, cls, meth, data.directCalls);
            if (exprHasAllocation(as.f2))
                data.intrinsicallyImpure = true;
            lattice.put(as.f0.f0.tokenImage, evalExpr(as.f2, lattice, cls, meth));
            return;
        }

        if (stmt instanceof ArrayAssignmentStatement) {
            return;
        }

        if (stmt instanceof FieldAssignmentStatement) {
            data.intrinsicallyImpure = true;
            return;
        }

        if (stmt instanceof PrintStatement) {
            data.intrinsicallyImpure = true;
            return;
        }

        if (stmt instanceof IfStatement) {
            IfStatement is = (IfStatement) stmt;
            ConstantPropagator.LatticeValue cond =
                lattice.getOrDefault(is.f2.f0.tokenImage, ConstantPropagator.LatticeValue.BOTTOM);

            if (cond.isBool()) {
                scanStmt(cond.getBoolValue() ? is.f4 : is.f6, lattice, cls, meth, data);
            } else {
                Map<String, ConstantPropagator.LatticeValue> thenLat = new HashMap<>(lattice);
                Map<String, ConstantPropagator.LatticeValue> elseLat = new HashMap<>(lattice);
                scanStmt(is.f4, thenLat, cls, meth, data);
                scanStmt(is.f6, elseLat, cls, meth, data);
                meetInto(lattice, thenLat, elseLat);
            }
            return;
        }

        if (stmt instanceof WhileStatement) {
            WhileStatement ws = (WhileStatement) stmt;
            ConstantPropagator.LatticeValue cond =
                lattice.getOrDefault(ws.f2.f0.tokenImage, ConstantPropagator.LatticeValue.BOTTOM);

            if (cond.isBool() && !cond.getBoolValue()) return;

            Map<String, ConstantPropagator.LatticeValue> entry = new HashMap<>(lattice);
            Map<String, ConstantPropagator.LatticeValue> head = new HashMap<>(lattice);
            for (int iteration = 0; iteration < MAX_WHILE_ANALYSIS_ITERATIONS; iteration++) {
                Map<String, ConstantPropagator.LatticeValue> iter = new HashMap<>(head);
                scanStmt(ws.f4, iter, cls, meth, data);
                Map<String, ConstantPropagator.LatticeValue> next =
                    meetLattices(entry, iter);
                if (next.equals(head)) {
                    head = next;
                    break;
                }
                head = next;
            }
            lattice.clear();
            lattice.putAll(head);
            return;
        }

        if (stmt instanceof ForStatement) {
            ForStatement fs = (ForStatement) stmt;
            collectExprCalls(fs.f4, cls, meth, data.directCalls);
            collectExprCalls(fs.f6, cls, meth, data.directCalls);
            collectExprCalls(fs.f10, cls, meth, data.directCalls);
            if (exprHasAllocation(fs.f4)
                    || exprHasAllocation(fs.f6)
                    || exprHasAllocation(fs.f10)) {
                data.intrinsicallyImpure = true;
            }

            lattice.put(fs.f2.f0.tokenImage, evalExpr(fs.f4, lattice, cls, meth));
            ConstantPropagator.LatticeValue cond =
                evalExpr(fs.f6, lattice, cls, meth);
            if (cond.isBool() && !cond.getBoolValue()) return;

            Map<String, ConstantPropagator.LatticeValue> entry = new HashMap<>(lattice);
            Map<String, ConstantPropagator.LatticeValue> head = new HashMap<>(lattice);
            int remaining = loopIterationBudget(head.size());
            while (remaining-- > 0) {
                Map<String, ConstantPropagator.LatticeValue> iter = new HashMap<>(head);
                scanStmt(fs.f12, iter, cls, meth, data);
                iter.put(fs.f8.f0.tokenImage, evalExpr(fs.f10, iter, cls, meth));
                Map<String, ConstantPropagator.LatticeValue> next =
                    meetLattices(entry, iter);
                if (next.equals(head)) {
                    break;  // Fixed point reached
                }
                head = next;
            }
            lattice.clear();
            lattice.putAll(head);
        }
    }

    private FlowResult analyzeStmtList(List<Node> stmts,
                                       Set<String> liveOut,
                                       String cls,
                                       String meth,
                                       MethodPlan plan) {
        LinkedHashSet<String> live = new LinkedHashSet<>(liveOut);
        LinkedHashSet<String> calls = new LinkedHashSet<>();
        boolean empty = true;

        for (int i = stmts.size() - 1; i >= 0; i--) {
            FlowResult res = analyzeStmt(stmts.get(i), live, cls, meth, plan);
            live = new LinkedHashSet<>(res.liveIn);
            calls.addAll(res.liveCalls);
            if (!res.empty) empty = false;
        }
        return new FlowResult(live, calls, empty);
    }

    private FlowResult analyzeStmt(Node n,
                                   Set<String> liveOut,
                                   String cls,
                                   String meth,
                                   MethodPlan plan) {
        Node stmt = unwrapStmt(n);
        if (stmt == null) return new FlowResult(liveOut, Collections.<String>emptySet(), true);

        if (stmt instanceof Block) {
            Block b = (Block) stmt;
            FlowResult inner = analyzeStmtList(b.f1.nodes, liveOut, cls, meth, plan);
            if (inner.empty) plan.emptyNodes.add(stmt);
            return new FlowResult(inner.liveIn, inner.liveCalls, inner.empty);
        }

        if (stmt instanceof AssignmentStatement)
            return analyzeAssignment((AssignmentStatement) stmt, liveOut, cls, meth, plan);

        if (stmt instanceof ArrayAssignmentStatement) {
            Map<String, ConstantPropagator.LatticeValue> entry = entryLattice(cls, meth, stmt);
            Set<String> live = new LinkedHashSet<>(liveOut);
            live.add(((ArrayAssignmentStatement) stmt).f0.f0.tokenImage);
            if (!isKnownConstant(((ArrayAssignmentStatement) stmt).f2.f0.tokenImage, entry))
                live.add(((ArrayAssignmentStatement) stmt).f2.f0.tokenImage);
            if (!isKnownConstant(((ArrayAssignmentStatement) stmt).f5.f0.tokenImage, entry))
                live.add(((ArrayAssignmentStatement) stmt).f5.f0.tokenImage);
            return new FlowResult(live, Collections.<String>emptySet(), false);
        }

        if (stmt instanceof FieldAssignmentStatement) {
            Map<String, ConstantPropagator.LatticeValue> entry = entryLattice(cls, meth, stmt);
            Set<String> live = new LinkedHashSet<>(liveOut);
            live.add(((FieldAssignmentStatement) stmt).f0.f0.tokenImage);
            if (!isKnownConstant(((FieldAssignmentStatement) stmt).f4.f0.tokenImage, entry))
                live.add(((FieldAssignmentStatement) stmt).f4.f0.tokenImage);
            return new FlowResult(live, Collections.<String>emptySet(), false);
        }

        if (stmt instanceof PrintStatement) {
            Map<String, ConstantPropagator.LatticeValue> entry = entryLattice(cls, meth, stmt);
            Set<String> live = new LinkedHashSet<>(liveOut);
            if (!isKnownConstant(((PrintStatement) stmt).f2.f0.tokenImage, entry))
                live.add(((PrintStatement) stmt).f2.f0.tokenImage);
            return new FlowResult(live, Collections.<String>emptySet(), false);
        }

        if (stmt instanceof IfStatement)
            return analyzeIf((IfStatement) stmt, liveOut, cls, meth, plan);

        if (stmt instanceof WhileStatement)
            return analyzeWhile((WhileStatement) stmt, liveOut, cls, meth, plan);

        if (stmt instanceof ForStatement)
            return analyzeFor((ForStatement) stmt, liveOut, cls, meth, plan);

        return new FlowResult(liveOut, Collections.<String>emptySet(), false);
    }

    private FlowResult analyzeAssignment(AssignmentStatement n,
                                         Set<String> liveOut,
                                         String cls,
                                         String meth,
                                         MethodPlan plan) {
        String lhs = n.f0.f0.tokenImage;
        Node expr = unwrapExpr(n.f2);
        Map<String, ConstantPropagator.LatticeValue> entry = entryLattice(cls, meth, n);
        Set<String> uses = exprUses(n.f2, entry);
        boolean replaceCallWithConstant =
            expr instanceof MessageSend
            && isPureCall(cls, meth, (MessageSend) expr)
            && evalExpr(expr, entry, cls, meth).isConstant();

        if (!liveOut.contains(lhs) && exprIsPure(expr, cls, meth)) {
            plan.emptyNodes.add(n);
            return new FlowResult(new LinkedHashSet<>(liveOut),
                                  Collections.<String>emptySet(),
                                  true);
        }

        if (replaceCallWithConstant) {
            LinkedHashSet<String> live = new LinkedHashSet<>(liveOut);
            live.remove(lhs);
            return new FlowResult(live, Collections.<String>emptySet(), false);
        }

        if (!liveOut.contains(lhs) && expr instanceof MessageSend) {
            plan.voidCallAssignments.add(n);
            LinkedHashSet<String> live = new LinkedHashSet<>(liveOut);
            live.addAll(uses);

            LinkedHashSet<String> calls = new LinkedHashSet<>();
            calls.addAll(resolveCalls((MessageSend) expr, cls, meth));
            return new FlowResult(live, calls, false);
        }

        LinkedHashSet<String> live = new LinkedHashSet<>(liveOut);
        live.remove(lhs);
        live.addAll(uses);

        LinkedHashSet<String> calls = new LinkedHashSet<>();
        if (expr instanceof MessageSend)
            calls.addAll(resolveCalls((MessageSend) expr, cls, meth));

        return new FlowResult(live, calls, false);
    }

    private FlowResult analyzeIf(IfStatement n,
                                 Set<String> liveOut,
                                 String cls,
                                 String meth,
                                 MethodPlan plan) {
        ConstantPropagator.LatticeValue condVal = entryValue(cls, meth, n, n.f2.f0.tokenImage);
        if (condVal.isBool()) {
            Node taken = condVal.getBoolValue() ? n.f4 : n.f6;
            FlowResult res = analyzeStmt(taken, liveOut, cls, meth, plan);
            if (res.empty) plan.emptyNodes.add(n);
            return new FlowResult(res.liveIn, res.liveCalls, res.empty);
        }

        FlowResult thenRes = analyzeStmt(n.f4, liveOut, cls, meth, plan);
        FlowResult elseRes = analyzeStmt(n.f6, liveOut, cls, meth, plan);

        LinkedHashSet<String> live = new LinkedHashSet<>(thenRes.liveIn);
        live.addAll(elseRes.liveIn);

        LinkedHashSet<String> calls = new LinkedHashSet<>(thenRes.liveCalls);
        calls.addAll(elseRes.liveCalls);

        boolean empty = thenRes.empty && elseRes.empty;
        if (empty) {
            plan.emptyNodes.add(n);
            return new FlowResult(new LinkedHashSet<>(liveOut), calls, true);
        }
        live.add(n.f2.f0.tokenImage);
        return new FlowResult(live, calls, false);
    }

    private FlowResult analyzeWhile(WhileStatement n,
                                    Set<String> liveOut,
                                    String cls,
                                    String meth,
                                    MethodPlan plan) {
        ConstantPropagator.LatticeValue condVal = entryValue(cls, meth, n, n.f2.f0.tokenImage);
        if (condVal.isBool() && !condVal.getBoolValue()) {
            plan.emptyNodes.add(n);
            return new FlowResult(new LinkedHashSet<>(liveOut),
                                  Collections.<String>emptySet(),
                                  true);
        }

        LinkedHashSet<String> loopLive = new LinkedHashSet<>(liveOut);
        loopLive.add(n.f2.f0.tokenImage);

        LinkedHashSet<String> calls = new LinkedHashSet<>();
        MethodPlan lastIterPlan = null;
        for (int iteration = 0; iteration < MAX_WHILE_ANALYSIS_ITERATIONS; iteration++) {
            MethodPlan iterPlan = new MethodPlan();
            FlowResult bodyRes = analyzeStmt(n.f4, loopLive, cls, meth, iterPlan);
            LinkedHashSet<String> next = new LinkedHashSet<>(liveOut);
            next.add(n.f2.f0.tokenImage);
            next.addAll(bodyRes.liveIn);
            calls.addAll(bodyRes.liveCalls);
            lastIterPlan = iterPlan;
            if (next.equals(loopLive)) {
                loopLive = next;
                break;
            }
            loopLive = next;
        }
        if (lastIterPlan != null) {
            plan.emptyNodes.addAll(lastIterPlan.emptyNodes);
            plan.voidCallAssignments.addAll(lastIterPlan.voidCallAssignments);
            plan.liveCallees.addAll(lastIterPlan.liveCallees);
        }

        return new FlowResult(loopLive, calls, false);
    }

    private FlowResult analyzeFor(ForStatement n,
                                  Set<String> liveOut,
                                  String cls,
                                  String meth,
                                  MethodPlan plan) {
        Map<String, ConstantPropagator.LatticeValue> entry = entryLattice(cls, meth, n);
        Map<String, ConstantPropagator.LatticeValue> afterInit = new HashMap<>(entry);
        afterInit.put(n.f2.f0.tokenImage, evalExpr(n.f4, entry, cls, meth));
        ConstantPropagator.LatticeValue condVal = evalExpr(n.f6, afterInit, cls, meth);
        if (condVal.isBool() && !condVal.getBoolValue()) {
            plan.emptyNodes.add(n);
            return new FlowResult(new LinkedHashSet<>(liveOut),
                                  Collections.<String>emptySet(),
                                  true);
        }

        FlowResult bodyRes = analyzeStmt(n.f12, liveOut, cls, meth, plan);

        LinkedHashSet<String> live = new LinkedHashSet<>(liveOut);
        live.addAll(bodyRes.liveIn);
        live.addAll(exprUses(n.f4, entry));
        live.addAll(exprUses(n.f6, entry));
        live.addAll(exprUses(n.f10, entry));
        live.remove(n.f2.f0.tokenImage);
        live.remove(n.f8.f0.tokenImage);

        LinkedHashSet<String> calls = new LinkedHashSet<>(bodyRes.liveCalls);
        collectExprCalls(n.f4, cls, meth, calls);
        collectExprCalls(n.f6, cls, meth, calls);
        collectExprCalls(n.f10, cls, meth, calls);

        return new FlowResult(live, calls, false);
    }

    private Map<String, ConstantPropagator.LatticeValue> initialLattice(String cls, String meth) {
        Map<String, ConstantPropagator.LatticeValue> lattice =
            new HashMap<>(iccp.getResult(cls, meth));

        SymbolTable.MethodInfo mi = st.getMethod(cls, meth);
        if (mi == null) return lattice;

        List<String> paramNames = new ArrayList<>(mi.params.keySet());
        for (int i = 0; i < paramNames.size(); i++)
            lattice.put(paramNames.get(i), iccp.getParamSummary(cls, meth, i));

        for (String local : mi.locals.keySet())
            lattice.put(local, ConstantPropagator.LatticeValue.TOP);

        return lattice;
    }

    private ConstantPropagator.LatticeValue entryValue(String cls,
                                                       String meth,
                                                       Node stmt,
                                                       String var) {
        Map<String, ConstantPropagator.LatticeValue> lattice = entryLattice(cls, meth, stmt);
        return lattice.getOrDefault(var, ConstantPropagator.LatticeValue.BOTTOM);
    }

    private Map<String, ConstantPropagator.LatticeValue> entryLattice(String cls,
                                                                      String meth,
                                                                      Node stmt) {
        ForwardData fd = forwardData.get(InterproceduralCCP.key(cls, meth));
        if (fd == null) return Collections.emptyMap();
        Map<String, ConstantPropagator.LatticeValue> lattice = fd.entryLattice.get(stmt);
        return lattice != null
            ? lattice
            : Collections.<String, ConstantPropagator.LatticeValue>emptyMap();
    }

    private boolean exprIsPure(Node expr, String cls, String meth) {
        expr = unwrapExpr(expr);
        if (exprHasAllocation(expr))
            return false;
        if (expr instanceof MessageSend) {
            return isPureCall(cls, meth, (MessageSend) expr);
        }
        return true;
    }

    private void collectExprCalls(Node n, String cls, String meth, Set<String> calls) {
        if (n == null) return;
        if (n instanceof NodeChoice) {
            collectExprCalls(((NodeChoice) n).choice, cls, meth, calls);
            return;
        }
        if (n instanceof NodeOptional) {
            NodeOptional no = (NodeOptional) n;
            if (no.present()) collectExprCalls(no.node, cls, meth, calls);
            return;
        }
        if (n instanceof Expression) {
            collectExprCalls(((Expression) n).f0, cls, meth, calls);
            return;
        }
        if (n instanceof PrimaryExpression) {
            collectExprCalls(((PrimaryExpression) n).f0, cls, meth, calls);
            return;
        }
        if (n instanceof MessageSend) {
            calls.addAll(resolveCalls((MessageSend) n, cls, meth));
            return;
        }
        if (n instanceof PlusExpression) {
            PlusExpression e = (PlusExpression) n;
            callsFromConstOrId(e.f0, cls, meth, calls);
            callsFromConstOrId(e.f2, cls, meth, calls);
            return;
        }
        if (n instanceof MinusExpression) {
            MinusExpression e = (MinusExpression) n;
            callsFromConstOrId(e.f0, cls, meth, calls);
            callsFromConstOrId(e.f2, cls, meth, calls);
            return;
        }
        if (n instanceof TimesExpression) {
            TimesExpression e = (TimesExpression) n;
            callsFromConstOrId(e.f0, cls, meth, calls);
            callsFromConstOrId(e.f2, cls, meth, calls);
            return;
        }
        if (n instanceof CompareExpression) {
            CompareExpression e = (CompareExpression) n;
            callsFromConstOrId(e.f0, cls, meth, calls);
            callsFromConstOrId(e.f2, cls, meth, calls);
            return;
        }
        if (n instanceof ArrayLookup) {
            ArrayLookup e = (ArrayLookup) n;
            callsFromConstOrId(e.f0, cls, meth, calls);
            callsFromConstOrId(e.f2, cls, meth, calls);
            return;
        }
        if (n instanceof ArrayAllocationExpression)
            callsFromConstOrId(((ArrayAllocationExpression) n).f3, cls, meth, calls);
    }

    private void callsFromConstOrId(Node n, String cls, String meth, Set<String> calls) {
        collectExprCalls(n, cls, meth, calls);
    }

    private boolean exprHasAllocation(Node n) {
        if (n == null) return false;
        if (n instanceof NodeChoice)
            return exprHasAllocation(((NodeChoice) n).choice);
        if (n instanceof NodeOptional) {
            NodeOptional no = (NodeOptional) n;
            return no.present() && exprHasAllocation(no.node);
        }
        if (n instanceof Expression)
            return exprHasAllocation(((Expression) n).f0);
        if (n instanceof PrimaryExpression)
            return exprHasAllocation(((PrimaryExpression) n).f0);
        // Only object allocation is treated as a side effect.
        if (n instanceof AllocationExpression)
            return true;
        if (n instanceof CompareExpression) {
            CompareExpression e = (CompareExpression) n;
            return exprHasAllocation(e.f0) || exprHasAllocation(e.f2);
        }
        if (n instanceof PlusExpression) {
            PlusExpression e = (PlusExpression) n;
            return exprHasAllocation(e.f0) || exprHasAllocation(e.f2);
        }
        if (n instanceof MinusExpression) {
            MinusExpression e = (MinusExpression) n;
            return exprHasAllocation(e.f0) || exprHasAllocation(e.f2);
        }
        if (n instanceof TimesExpression) {
            TimesExpression e = (TimesExpression) n;
            return exprHasAllocation(e.f0) || exprHasAllocation(e.f2);
        }
        if (n instanceof ArrayLookup) {
            ArrayLookup e = (ArrayLookup) n;
            return exprHasAllocation(e.f0) || exprHasAllocation(e.f2);
        }
        if (n instanceof ArrayLength)
            return exprHasAllocation(((ArrayLength) n).f0);
        if (n instanceof FieldRead)
            return exprHasAllocation(((FieldRead) n).f0);
        if (n instanceof MessageSend) {
            MessageSend ms = (MessageSend) n;
            if (exprHasAllocation(ms.f0)) return true;
            if (ms.f4.present()) {
                ArgList al = (ArgList) ms.f4.node;
                if (exprHasAllocation(al.f0)) return true;
                for (Node ar : al.f1.nodes)
                    if (exprHasAllocation(((ArgRest) ar).f1)) return true;
            }
        }
        return false;
    }

    private Set<String> exprUses(Node n,
                                 Map<String, ConstantPropagator.LatticeValue> lattice) {
        LinkedHashSet<String> uses = new LinkedHashSet<>();
        collectExprUses(n, lattice, uses);
        return uses;
    }

    private void collectExprUses(Node n,
                                 Map<String, ConstantPropagator.LatticeValue> lattice,
                                 Set<String> uses) {
        if (n == null) return;
        if (n instanceof NodeChoice) {
            collectExprUses(((NodeChoice) n).choice, lattice, uses);
            return;
        }
        if (n instanceof NodeOptional) {
            NodeOptional no = (NodeOptional) n;
            if (no.present()) collectExprUses(no.node, lattice, uses);
            return;
        }
        if (n instanceof Expression) {
            collectExprUses(((Expression) n).f0, lattice, uses);
            return;
        }
        if (n instanceof PrimaryExpression) {
            collectExprUses(((PrimaryExpression) n).f0, lattice, uses);
            return;
        }
        if (n instanceof Identifier) {
            String name = ((Identifier) n).f0.tokenImage;
            if (!isKnownConstant(name, lattice)) uses.add(name);
            return;
        }
        if (n instanceof NotExpression) {
            String name = ((NotExpression) n).f1.f0.tokenImage;
            if (!isKnownConstant(name, lattice)) uses.add(name);
            return;
        }
        if (n instanceof CompareExpression) {
            CompareExpression e = (CompareExpression) n;
            collectExprUses(e.f0, lattice, uses);
            collectExprUses(e.f2, lattice, uses);
            return;
        }
        if (n instanceof PlusExpression) {
            PlusExpression e = (PlusExpression) n;
            collectExprUses(e.f0, lattice, uses);
            collectExprUses(e.f2, lattice, uses);
            return;
        }
        if (n instanceof MinusExpression) {
            MinusExpression e = (MinusExpression) n;
            collectExprUses(e.f0, lattice, uses);
            collectExprUses(e.f2, lattice, uses);
            return;
        }
        if (n instanceof TimesExpression) {
            TimesExpression e = (TimesExpression) n;
            collectExprUses(e.f0, lattice, uses);
            collectExprUses(e.f2, lattice, uses);
            return;
        }
        if (n instanceof ArrayLookup) {
            ArrayLookup e = (ArrayLookup) n;
            uses.add(e.f0.f0.tokenImage);
            if (!isKnownConstant(e.f2.f0.tokenImage, lattice))
                uses.add(e.f2.f0.tokenImage);
            return;
        }
        if (n instanceof ArrayLength) {
            uses.add(((ArrayLength) n).f0.f0.tokenImage);
            return;
        }
        if (n instanceof FieldRead) {
            uses.add(((FieldRead) n).f0.f0.tokenImage);
            return;
        }
        if (n instanceof MessageSend) {
            MessageSend ms = (MessageSend) n;
            collectExprUses(ms.f0, lattice, uses);
            if (ms.f4.present()) {
                ArgList al = (ArgList) ms.f4.node;
                if (!isKnownConstant(al.f0.f0.tokenImage, lattice))
                    uses.add(al.f0.f0.tokenImage);
                for (Node ar : al.f1.nodes)
                    if (!isKnownConstant(((ArgRest) ar).f1.f0.tokenImage, lattice))
                        uses.add(((ArgRest) ar).f1.f0.tokenImage);
            }
            return;
        }
        if (n instanceof ArrayAllocationExpression) {
            String name = ((ArrayAllocationExpression) n).f3.f0.tokenImage;
            if (!isKnownConstant(name, lattice)) uses.add(name);
        }
    }

    private boolean isKnownConstant(String var,
                                    Map<String, ConstantPropagator.LatticeValue> lattice) {
        ConstantPropagator.LatticeValue v = lattice.get(var);
        return v != null && v.isConstant();
    }

    private ConstantPropagator.LatticeValue evalExpr(Node n,
                                                     Map<String, ConstantPropagator.LatticeValue> lattice,
                                                     String cls,
                                                     String meth) {
        if (n == null) return ConstantPropagator.LatticeValue.BOTTOM;
        if (n instanceof NodeChoice) return evalExpr(((NodeChoice) n).choice, lattice, cls, meth);
        if (n instanceof NodeOptional) {
            NodeOptional no = (NodeOptional) n;
            return no.present()
                ? evalExpr(no.node, lattice, cls, meth)
                : ConstantPropagator.LatticeValue.BOTTOM;
        }
        if (n instanceof Expression) return evalExpr(((Expression) n).f0, lattice, cls, meth);
        if (n instanceof PrimaryExpression) return evalExpr(((PrimaryExpression) n).f0, lattice, cls, meth);

        if (n instanceof IntegerLiteral) {
            try {
                return ConstantPropagator.LatticeValue.ofInt(
                    Integer.parseInt(((IntegerLiteral) n).f0.tokenImage));
            } catch (NumberFormatException e) {
                return ConstantPropagator.LatticeValue.BOTTOM;
            }
        }
        if (n instanceof TrueLiteral) return ConstantPropagator.LatticeValue.ofBool(true);
        if (n instanceof FalseLiteral) return ConstantPropagator.LatticeValue.ofBool(false);
        if (n instanceof Identifier)
            return lattice.getOrDefault(((Identifier) n).f0.tokenImage,
                                        ConstantPropagator.LatticeValue.BOTTOM);

        if (n instanceof PlusExpression) {
            PlusExpression e = (PlusExpression) n;
            ConstantPropagator.LatticeValue l = evalExpr(e.f0, lattice, cls, meth);
            ConstantPropagator.LatticeValue r = evalExpr(e.f2, lattice, cls, meth);
            if (l.isInt() && r.isInt())
                return ConstantPropagator.LatticeValue.ofInt(l.getIntValue() + r.getIntValue());
            return ConstantPropagator.LatticeValue.BOTTOM;
        }
        if (n instanceof MinusExpression) {
            MinusExpression e = (MinusExpression) n;
            ConstantPropagator.LatticeValue l = evalExpr(e.f0, lattice, cls, meth);
            ConstantPropagator.LatticeValue r = evalExpr(e.f2, lattice, cls, meth);
            if (l.isInt() && r.isInt())
                return ConstantPropagator.LatticeValue.ofInt(l.getIntValue() - r.getIntValue());
            return ConstantPropagator.LatticeValue.BOTTOM;
        }
        if (n instanceof TimesExpression) {
            TimesExpression e = (TimesExpression) n;
            ConstantPropagator.LatticeValue l = evalExpr(e.f0, lattice, cls, meth);
            ConstantPropagator.LatticeValue r = evalExpr(e.f2, lattice, cls, meth);
            if (l.isInt() && r.isInt())
                return ConstantPropagator.LatticeValue.ofInt(l.getIntValue() * r.getIntValue());
            return ConstantPropagator.LatticeValue.BOTTOM;
        }
        if (n instanceof CompareExpression) {
            CompareExpression e = (CompareExpression) n;
            ConstantPropagator.LatticeValue l = evalExpr(e.f0, lattice, cls, meth);
            ConstantPropagator.LatticeValue r = evalExpr(e.f2, lattice, cls, meth);
            if (l.isInt() && r.isInt())
                return ConstantPropagator.LatticeValue.ofBool(l.getIntValue() < r.getIntValue());
            return ConstantPropagator.LatticeValue.BOTTOM;
        }
        if (n instanceof NotExpression) {
            ConstantPropagator.LatticeValue v =
                lattice.getOrDefault(((NotExpression) n).f1.f0.tokenImage,
                                     ConstantPropagator.LatticeValue.BOTTOM);
            if (v.isBool())
                return ConstantPropagator.LatticeValue.ofBool(!v.getBoolValue());
            return ConstantPropagator.LatticeValue.BOTTOM;
        }
        if (n instanceof MessageSend) {
            Set<String> callees = resolveCalls((MessageSend) n, cls, meth);
            if (callees.isEmpty()) return ConstantPropagator.LatticeValue.BOTTOM;
            ConstantPropagator.LatticeValue result = ConstantPropagator.LatticeValue.TOP;
            for (String callee : callees) {
                String[] parts = InterproceduralCCP.splitKey(callee);
                result = ConstantPropagator.LatticeValue.meet(
                    result, iccp.getReturnSummary(parts[0], parts[1]));
            }
            return result;
        }
        return ConstantPropagator.LatticeValue.BOTTOM;
    }

    private Set<String> resolveCalls(MessageSend ms, String cls, String meth) {
        LinkedHashSet<String> calls = new LinkedHashSet<>();
        String receiverType = resolveReceiverType(ms.f0, cls, meth);
        if (receiverType == null) return calls;
        String calleeMethod = ms.f2.f0.tokenImage;
        for (String calleeClass : st.getDispatchTargetClasses(receiverType, calleeMethod))
            calls.add(InterproceduralCCP.key(calleeClass, calleeMethod));
        return calls;
    }

    private String resolveReceiverType(PrimaryExpression pe, String cls, String meth) {
        Node choice = pe.f0.choice;
        if (choice instanceof Identifier) {
            SymbolTable.VarInfo vi =
                st.lookupVar(cls, meth, ((Identifier) choice).f0.tokenImage);
            return vi != null ? vi.type : null;
        }
        if (choice instanceof ThisExpression) return cls;
        if (choice instanceof AllocationExpression)
            return ((AllocationExpression) choice).f1.f0.tokenImage;
        return null;
    }

    private static Node unwrapStmt(Node n) {
        if (n instanceof Statement) return unwrapStmt(((Statement) n).f0.choice);
        if (n instanceof NodeChoice) return unwrapStmt(((NodeChoice) n).choice);
        if (n instanceof NodeOptional) {
            NodeOptional no = (NodeOptional) n;
            return no.present() ? unwrapStmt(no.node) : null;
        }
        return n;
    }

    private static Node unwrapExpr(Node n) {
        if (n instanceof NodeChoice) return unwrapExpr(((NodeChoice) n).choice);
        if (n instanceof NodeOptional) {
            NodeOptional no = (NodeOptional) n;
            return no.present() ? unwrapExpr(no.node) : null;
        }
        if (n instanceof Expression) return unwrapExpr(((Expression) n).f0);
        if (n instanceof PrimaryExpression) return unwrapExpr(((PrimaryExpression) n).f0);
        return n;
    }

    private void meetInto(Map<String, ConstantPropagator.LatticeValue> target,
                          Map<String, ConstantPropagator.LatticeValue> a,
                          Map<String, ConstantPropagator.LatticeValue> b) {
        LinkedHashSet<String> vars = new LinkedHashSet<>();
        vars.addAll(target.keySet());
        vars.addAll(a.keySet());
        vars.addAll(b.keySet());
        for (String v : vars) {
            target.put(v, ConstantPropagator.LatticeValue.meet(
                a.getOrDefault(v, ConstantPropagator.LatticeValue.TOP),
                b.getOrDefault(v, ConstantPropagator.LatticeValue.TOP)));
        }
    }

    private Map<String, ConstantPropagator.LatticeValue> meetLattices(
            Map<String, ConstantPropagator.LatticeValue> a,
            Map<String, ConstantPropagator.LatticeValue> b) {
        Map<String, ConstantPropagator.LatticeValue> out = new HashMap<>();
        LinkedHashSet<String> vars = new LinkedHashSet<>();
        vars.addAll(a.keySet());
        vars.addAll(b.keySet());
        for (String v : vars) {
            out.put(v, ConstantPropagator.LatticeValue.meet(
                a.getOrDefault(v, ConstantPropagator.LatticeValue.TOP),
                b.getOrDefault(v, ConstantPropagator.LatticeValue.TOP)));
        }
        return out;
    }

    private int loopIterationBudget(int vars) {
        return Math.max(8, 4 * Math.max(1, vars));
    }

    private static class ForwardData {
        final Map<Node, Map<String, ConstantPropagator.LatticeValue>> entryLattice =
            new IdentityHashMap<>();
        final Set<String> directCalls = new LinkedHashSet<>();
        boolean intrinsicallyImpure = false;
    }

    private static class MethodPlan {
        final Set<Node> emptyNodes =
            Collections.newSetFromMap(new IdentityHashMap<Node, Boolean>());
        final Set<AssignmentStatement> voidCallAssignments =
            Collections.newSetFromMap(new IdentityHashMap<AssignmentStatement, Boolean>());
        final Set<String> liveCallees = new LinkedHashSet<>();
    }

    private static class FlowResult {
        final Set<String> liveIn;
        final Set<String> liveCalls;
        final boolean empty;

        FlowResult(Set<String> liveIn, Set<String> liveCalls, boolean empty) {
            this.liveIn = liveIn;
            this.liveCalls = liveCalls;
            this.empty = empty;
        }
    }

    private static class AssignedVarsCollector extends visitor.GJDepthFirst<Object, Object> {
        final Set<String> assigned = new HashSet<>();

        void collectAssigned(Node n) {
            if (n != null) n.accept(this, null);
        }

        @Override
        public Object visit(AssignmentStatement n, Object a) {
            assigned.add(n.f0.f0.tokenImage);
            return super.visit(n, a);
        }
    }
}
