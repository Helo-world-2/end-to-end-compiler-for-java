package visitor;

import syntaxtree.*;
import java.util.*;

/**
 * Pass 1 – collect everything we need before inlining:
 *
 *   • class hierarchy (parent map)
 *   • method AST nodes   keyed by (className, methodName)
 *   • field declared type keyed by (className, fieldName)
 *   • formal parameter names keyed by (className, methodName)
 *   • call graph (for SCC / recursion detection)
 *
 * Extends GJDepthFirst with no return value and no argument (both Void).
 */
public class ClassInfo extends GJDepthFirst<Void, Void> {

    // -----------------------------------------------------------------------
    // Collected data
    // -----------------------------------------------------------------------

    /** className -> parentClassName (null if no extends) */
    public final Map<String, String> parentClass = new LinkedHashMap<>();

    /** (className, methodName) -> MethodDeclaration AST node */
    private final Map<String, MethodDeclaration> methods = new LinkedHashMap<>();

    /** (className, methodName) -> list of formal parameter names (in order) */
    private final Map<String, List<String>> paramNames = new LinkedHashMap<>();

    /** (className, fieldName) -> declared type string */
    private final Map<String, String> fieldTypes = new LinkedHashMap<>();

    /**
     * Declared type of every local variable and formal parameter,
     * keyed by "className::methodName::varName".
     */
    private final Map<String, String> localVarTypes = new LinkedHashMap<>();

    /** call graph: caller key -> set of callee keys  (key = className::methodName) */
    private final Map<String, Set<String>> callGraph = new LinkedHashMap<>();

    /** set of method keys that participate in a recursive cycle */
    private final Set<String> recursiveMethods = new LinkedHashSet<>();

    // bookkeeping during traversal
    private String currentClass  = null;
    private String currentMethod = null;

    // -----------------------------------------------------------------------
    // Visit methods
    // -----------------------------------------------------------------------

    @Override
    public Void visit(MainClass n, Void argu) {
        currentClass  = n.f1.f0.tokenImage;
        currentMethod = "main";
        callGraph.put(key(currentClass, currentMethod), new LinkedHashSet<>());
        n.f14.accept(this, argu);  // VarDeclarations
        n.f15.accept(this, argu);  // Statements
        currentMethod = null;
        currentClass  = null;
        return null;
    }

    @Override
    public Void visit(ClassDeclaration n, Void argu) {
        currentClass = n.f1.f0.tokenImage;
        parentClass.put(currentClass, null);
        n.f3.accept(this, argu);  // fields
        n.f4.accept(this, argu);  // methods
        currentClass = null;
        return null;
    }

    @Override
    public Void visit(ClassExtendsDeclaration n, Void argu) {
        currentClass = n.f1.f0.tokenImage;
        String parent = n.f3.f0.tokenImage;
        parentClass.put(currentClass, parent);
        n.f5.accept(this, argu);  // fields
        n.f6.accept(this, argu);  // methods
        currentClass = null;
        return null;
    }

    @Override
    public Void visit(VarDeclaration n, Void argu) {
        String typeName  = typeString(n.f0);
        String fieldName = n.f1.f0.tokenImage;
        if (currentClass != null && currentMethod == null) {
            // class field
            fieldTypes.put(currentClass + "::" + fieldName, typeName);
        } else if (currentClass != null && currentMethod != null) {
            // local variable
            localVarTypes.put(currentClass + "::" + currentMethod + "::" + fieldName, typeName);
        }
        return null;
    }

    @Override
    public Void visit(MethodDeclaration n, Void argu) {
        String mname = n.f2.f0.tokenImage;
        currentMethod = mname;
        String k = key(currentClass, mname);
        methods.put(k, n);
        callGraph.put(k, new LinkedHashSet<>());

        // collect formal parameter names AND their declared types
        List<String> pnames = new ArrayList<>();
        if (n.f4.present()) {
            FormalParameterList fpl = (FormalParameterList) n.f4.node;
            String pname0 = fpl.f0.f1.f0.tokenImage;
            pnames.add(pname0);
            localVarTypes.put(key(currentClass, mname) + "::" + pname0, typeString(fpl.f0.f0));
            for (Enumeration<Node> e = fpl.f1.elements(); e.hasMoreElements(); ) {
                FormalParameterRest fpr = (FormalParameterRest) e.nextElement();
                String pname = fpr.f1.f1.f0.tokenImage;
                pnames.add(pname);
                localVarTypes.put(key(currentClass, mname) + "::" + pname, typeString(fpr.f1.f0));
            }
        }
        paramNames.put(k, pnames);

        n.f7.accept(this, argu);  // local VarDeclarations (ignored for fields)
        n.f8.accept(this, argu);  // Statements (to find call-graph edges)

        currentMethod = null;
        return null;
    }

    /** Record a call-graph edge whenever we see a MessageSend. */
    @Override
    public Void visit(MessageSend n, Void argu) {
        if (currentClass != null && currentMethod != null) {
            // We don't know the exact callee class yet (that needs pts-to),
            // but we record the method name as a wildcard so SCC detection
            // can conservatively flag mutual recursion.
            String callerKey = key(currentClass, currentMethod);
            String calleeMethod = n.f2.f0.tokenImage;
            // add edge to all known methods with this name
            for (String k : methods.keySet()) {
                if (k.endsWith("::" + calleeMethod))
                    callGraph.get(callerKey).add(k);
            }
            // also add forward-declared ones (we do a second pass below)
            callGraph.get(callerKey).add("*::" + calleeMethod);
        }
        return null;
    }

    // -----------------------------------------------------------------------
    // Post-construction: build SCC and mark recursive methods
    // -----------------------------------------------------------------------

    /** Call after visiting the whole AST to compute recursion information. */
    public void computeRecursion() {
        // Resolve wildcard edges now that all methods are known
        Map<String, Set<String>> resolved = new LinkedHashMap<>();
        for (Map.Entry<String, Set<String>> e : callGraph.entrySet()) {
            Set<String> targets = new LinkedHashSet<>();
            for (String t : e.getValue()) {
                if (t.startsWith("*::")) {
                    String mname = t.substring(3);
                    for (String k : methods.keySet())
                        if (k.endsWith("::" + mname)) targets.add(k);
                } else {
                    if (methods.containsKey(t)) targets.add(t);
                }
            }
            resolved.put(e.getKey(), targets);
        }
        // Kosaraju's SCC
        List<String> order = new ArrayList<>();
        Set<String> visited = new LinkedHashSet<>();
        for (String v : resolved.keySet()) dfs1(v, resolved, visited, order);

        // Build reverse graph
        Map<String, Set<String>> rev = new LinkedHashMap<>();
        for (String v : resolved.keySet()) rev.put(v, new LinkedHashSet<>());
        for (Map.Entry<String, Set<String>> e : resolved.entrySet())
            for (String t : e.getValue()) rev.computeIfAbsent(t, k -> new LinkedHashSet<>()).add(e.getKey());

        visited.clear();
        for (int i = order.size() - 1; i >= 0; i--) {
            String v = order.get(i);
            if (!visited.contains(v)) {
                Set<String> comp = new LinkedHashSet<>();
                dfs2(v, rev, visited, comp);
                if (comp.size() > 1) recursiveMethods.addAll(comp);
                // self-loop?
                else if (comp.size() == 1) {
                    String only = comp.iterator().next();
                    Set<String> outs = resolved.getOrDefault(only, Collections.emptySet());
                    if (outs.contains(only)) recursiveMethods.add(only);
                }
            }
        }
    }

    private void dfs1(String v, Map<String, Set<String>> g, Set<String> vis, List<String> order) {
        if (vis.contains(v)) return;
        vis.add(v);
        for (String u : g.getOrDefault(v, Collections.emptySet())) dfs1(u, g, vis, order);
        order.add(v);
    }

    private void dfs2(String v, Map<String, Set<String>> g, Set<String> vis, Set<String> comp) {
        if (vis.contains(v)) return;
        vis.add(v); comp.add(v);
        for (String u : g.getOrDefault(v, Collections.emptySet())) dfs2(u, g, vis, comp);
    }

    // -----------------------------------------------------------------------
    // Public query API
    // -----------------------------------------------------------------------

    /** Look up a method, walking up the class hierarchy if needed. */
    public MethodDeclaration lookupMethod(String className, String methodName) {
        String c = className;
        while (c != null) {
            MethodDeclaration md = methods.get(key(c, methodName));
            if (md != null) return md;
            c = parentClass.get(c);
        }
        return null;
    }

    /** Owning class name of a method (resolving inheritance). */
    public String owningClass(String className, String methodName) {
        String c = className;
        while (c != null) {
            if (methods.containsKey(key(c, methodName))) return c;
            c = parentClass.get(c);
        }
        return null;
    }

    public List<String> getParamNames(String className, String methodName) {
        String k = key(owningClass(className, methodName), methodName);
        return paramNames.getOrDefault(k, Collections.emptyList());
    }

    public boolean isRecursive(String className, String methodName) {
        return recursiveMethods.contains(key(className, methodName));
    }

    public Set<String> allClassNames() { return parentClass.keySet(); }

    /** Declared type of a local variable or parameter in className::methodName. */
    public String getDeclaredLocalType(String className, String methodName, String varName) {
        return localVarTypes.get(className + "::" + methodName + "::" + varName);
    }

    /** Declared type of a field (resolving inheritance). */
    public String fieldType(String className, String fieldName) {
        String c = className;
        while (c != null) {
            String t = fieldTypes.get(c + "::" + fieldName);
            if (t != null) return t;
            c = parentClass.get(c);
        }
        return null;
    }

    // -----------------------------------------------------------------------
    // Helpers
    // -----------------------------------------------------------------------

    private static String key(String cls, String method) { return cls + "::" + method; }

    /** Visitor that returns the source-level name of a Type node. */
    private static final GJDepthFirst<String, Void> TYPE_NAME_VISITOR =
        new GJDepthFirst<String, Void>() {
            @Override public String visit(ArrayType n,   Void a) { return "int[]";   }
            @Override public String visit(BooleanType n, Void a) { return "boolean"; }
            @Override public String visit(IntegerType n, Void a) { return "int";     }
            @Override public String visit(Identifier n,  Void a) { return n.f0.tokenImage; }
            // Type.f0 is a NodeChoice — delegate to whichever alternative matched
            @Override public String visit(Type n, Void a) { return n.f0.accept(this, a); }
        };

    private static String typeString(Type t) {
        return t.accept(TYPE_NAME_VISITOR, null);
    }
}