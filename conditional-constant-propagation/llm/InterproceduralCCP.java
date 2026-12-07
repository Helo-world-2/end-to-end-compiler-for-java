import syntaxtree.*;
import java.util.*;

/**
 * InterproceduralCCP.java
 *
 * Whole-program inter-procedural Conditional Constant Propagation.
 *
 * DESIGN
 * ------
 * All methods — including recursive and mutually-recursive ones — are
 * analyzed with the same optimistic (TOP) starting point for both
 * parameters and the return value.  The worklist fixed-point iteration
 * ensures summaries converge monotonically downward (TOP → CONSTANT →
 * BOTTOM), which guarantees termination and correctness.
 *
 * Recursive functions are NOT special-cased.  If a recursive method
 * always returns a constant (e.g. always returns 42), the analysis will
 * discover that and propagate it to callers.  Only if the return value
 * genuinely depends on runtime arguments will the summary settle at
 * BOTTOM.
 *
 * PRINTER RULE (TACoJava2Printer)
 * ---------------------------------
 * When a MessageSend is the RHS of an assignment, the printer may replace
 * it with a literal only when the call is pure and the return summary is
 * constant. Otherwise the call expression is preserved verbatim.
 *
 * Termination: lattice height 2 (TOP → CONSTANT → BOTTOM), monotone.
 */
public class InterproceduralCCP {

    // ----------------------------------------------------------------
    // Shared summary tables
    // ----------------------------------------------------------------

    /** Return-value summary.  Key: "ClassName\0methodName" */
    final Map<String, ConstantPropagator.LatticeValue> returnSummary = new HashMap<>();

    /**
     * Parameter summaries (meet of all call-site arg values seen).
     * Key: "ClassName\0methodName"
     * Value: list of LatticeValues, one per parameter (declaration order).
     */
    final Map<String, List<ConstantPropagator.LatticeValue>> paramSummary = new HashMap<>();

    /** Call graph: callee key → set of caller keys (for re-queuing). */
    final Map<String, Set<String>> callers = new HashMap<>();

    private final SymbolTable st;

    /** Final per-method lattice results (used by printer). */
    private final Map<String, Map<String, ConstantPropagator.LatticeValue>> results
        = new HashMap<>();

    /** Kept as field so meetParamSummary can add to it. */
    private LinkedHashSet<String> worklist;

    private InterproceduralCCP(SymbolTable st) { this.st = st; }

    // ----------------------------------------------------------------
    // Public entry point
    // ----------------------------------------------------------------

    public static InterproceduralCCP analyze(SymbolTable st) {
        InterproceduralCCP iccp = new InterproceduralCCP(st);
        iccp.run();
        return iccp;
    }

    /** Final lattice map for a method (used by printer for seeding). */
    public Map<String, ConstantPropagator.LatticeValue> getResult(
            String className, String methodName) {
        String key = key(className, methodName);
        Map<String, ConstantPropagator.LatticeValue> r = results.get(key);
        return (r != null) ? r : Collections.emptyMap();
    }

    /** Return the best-known param summary for parameter index i. */
    public ConstantPropagator.LatticeValue getParamSummary(
            String cls, String meth, int paramIndex) {
        List<ConstantPropagator.LatticeValue> ps = paramSummary.get(key(cls, meth));
        if (ps == null || paramIndex >= ps.size())
            return ConstantPropagator.LatticeValue.TOP;
        return ps.get(paramIndex);
    }

    /** Return the current summary for a method without recording a call edge. */
    public ConstantPropagator.LatticeValue getReturnSummary(String cls, String meth) {
        return returnSummary.getOrDefault(key(cls, meth),
            ConstantPropagator.LatticeValue.TOP);
    }

    /**
     * Return the current return summary for a callee.
     *
     * All methods (including recursive ones) are analyzed normally.
     * Parameters and the return value start at TOP (optimistic).
     * The worklist fixed-point iteration converges monotonically.
     *
     * While a method has not yet been analyzed its summary is TOP —
     * "no concrete return value seen yet".  Callers that read TOP are
     * re-queued once the callee's summary updates.
     */
    public ConstantPropagator.LatticeValue querySummary(
            String callerClass, String callerMethod,
            String calleeClass, String calleeMethod) {

        String calleeKey = key(calleeClass, calleeMethod);
        String callerKey = key(callerClass, callerMethod);

        Set<String> calleeCallers =
            callers.computeIfAbsent(calleeKey, k -> new LinkedHashSet<>());
        boolean newCaller = calleeCallers.add(callerKey);

        if (worklist != null && newCaller && !results.containsKey(calleeKey))
            worklist.add(calleeKey);

        // Default is TOP: "not yet analyzed" is the optimistic starting point.
        // Once the callee is processed the summary descends toward BOTTOM.
        return returnSummary.getOrDefault(calleeKey,
            ConstantPropagator.LatticeValue.TOP);
    }

    /**
     * Meet actual argument values into the callee's paramSummary.
     * Re-queues callee if any parameter summary descends.
     */
    public void meetParamSummary(
            String calleeClass, String calleeMethod,
            List<ConstantPropagator.LatticeValue> argVals,
            String callerClass, String callerMethod) {

        String calleeKey = key(calleeClass, calleeMethod);
        String callerKey = key(callerClass, callerMethod);

        Set<String> calleeCallers =
            callers.computeIfAbsent(calleeKey, k -> new LinkedHashSet<>());
        boolean newCaller = calleeCallers.add(callerKey);

        List<ConstantPropagator.LatticeValue> ps =
            paramSummary.computeIfAbsent(calleeKey, k -> {
                SymbolTable.MethodInfo mi = st.getMethod(calleeClass, calleeMethod);
                int cnt = (mi != null) ? mi.params.size() : argVals.size();
                List<ConstantPropagator.LatticeValue> lst = new ArrayList<>();
                for (int i = 0; i < cnt; i++)
                    lst.add(ConstantPropagator.LatticeValue.TOP);
                return lst;
            });

        boolean changed = false;
        for (int i = 0; i < Math.min(ps.size(), argVals.size()); i++) {
            ConstantPropagator.LatticeValue old    = ps.get(i);
            ConstantPropagator.LatticeValue merged =
                ConstantPropagator.LatticeValue.meet(old, argVals.get(i));
            if (!merged.equals(old)) {
                ps.set(i, merged);
                changed = true;
            }
        }

        if (worklist != null && (changed || (newCaller && !results.containsKey(calleeKey))))
            worklist.add(calleeKey);
    }

    // ----------------------------------------------------------------
    // Worklist driver
    // ----------------------------------------------------------------

    private void run() {
        List<String> allKeys = new ArrayList<>();

        if (st.mainClass != null) {
            for (String meth : st.mainClass.methods.keySet()) {
                String k = key(st.mainClass.name, meth);
                allKeys.add(k);
                returnSummary.put(k, ConstantPropagator.LatticeValue.TOP);
                callers.put(k, new LinkedHashSet<>());
                initParamSummary(st.mainClass.name, meth);
            }
        }
        for (SymbolTable.ClassInfo ci : st.classes.values()) {
            for (String meth : ci.methods.keySet()) {
                String k = key(ci.name, meth);
                if (!allKeys.contains(k)) allKeys.add(k);
                returnSummary.put(k, ConstantPropagator.LatticeValue.TOP);
                callers.put(k, new LinkedHashSet<>());
                initParamSummary(ci.name, meth);
            }
        }

        // All methods are analyzed uniformly — recursive or not.
        // The callers map is populated lazily via querySummary/meetParamSummary
        // as call edges are discovered during analysis.
        worklist = new LinkedHashSet<>(allKeys);

        while (!worklist.isEmpty()) {
            String methodKey = worklist.iterator().next();
            worklist.remove(methodKey);

            String[] parts   = splitKey(methodKey);
            String className = parts[0];
            String methName  = parts[1];

            SymbolTable.MethodInfo mi = st.getMethod(className, methName);
            if (mi == null) continue;

            boolean isMainMethod =
                st.mainClass != null
                && className.equals(st.mainClass.name)
                && "main".equals(methName);
            if (!isMainMethod
                    && callers.getOrDefault(methodKey, Collections.emptySet()).isEmpty()) {
                continue;
            }

            // Analyze this method (recursive or not — all treated uniformly).
            // Parameters start at TOP (optimistic); the fixed-point iteration
            // in ConstantPropagator converges correctly even for cyclic calls.
            ConstantPropagator cp =
                new ConstantPropagator(st, className, methName, this);
            Map<String, ConstantPropagator.LatticeValue> lattice = cp.analyze();
            results.put(methodKey, lattice);

            // Compute new return summary from the return variable's value
            ConstantPropagator.LatticeValue newSummary =
                (mi.returnVar != null)
                    ? lattice.getOrDefault(mi.returnVar,
                          ConstantPropagator.LatticeValue.BOTTOM)
                    : ConstantPropagator.LatticeValue.BOTTOM;

            ConstantPropagator.LatticeValue oldSummary =
                returnSummary.getOrDefault(methodKey,
                    ConstantPropagator.LatticeValue.TOP);

            // Monotone meet: summary can only descend (TOP→CONSTANT→BOTTOM).
            // This guarantees termination and correctness across iterations.
            ConstantPropagator.LatticeValue merged =
                ConstantPropagator.LatticeValue.meet(oldSummary, newSummary);
            returnSummary.put(methodKey, merged);

            if (!merged.equals(oldSummary)) {
                // Summary changed: re-queue all callers
                worklist.addAll(
                    callers.getOrDefault(methodKey, Collections.emptySet()));
            }
        }
    }

    // ----------------------------------------------------------------
    // Init
    // ----------------------------------------------------------------

    private void initParamSummary(String cls, String meth) {
        SymbolTable.MethodInfo mi = st.getMethod(cls, meth);
        if (mi == null) return;
        List<ConstantPropagator.LatticeValue> ps = new ArrayList<>();
        for (int i = 0; i < mi.params.size(); i++)
            ps.add(ConstantPropagator.LatticeValue.TOP);
        paramSummary.put(key(cls, meth), ps);
    }

    // ----------------------------------------------------------------
    // Key helpers
    // ----------------------------------------------------------------

    static String   key(String cls, String meth) { return cls + "\u0000" + meth; }
    static String[] splitKey(String key)          { return key.split("\u0000", 2); }

}
