import java.util.*;

/**
 * SymbolTable.java
 *
 * Stores class -> method -> variable type information gathered during
 * the first pass over the TACoJava AST.  Also holds the raw method-body
 * statement lists so that later passes can iterate over them.
 */
public class SymbolTable {

    // ---- nested record types ----------------------------------------

    public static class VarInfo {
        public final String type;   // "int", "boolean", "int[]", or class name
        public VarInfo(String type) { this.type = type; }
    }

    public static class MethodInfo {
        public final String returnType;
        public final String className;
        /** Parameters in declaration order */
        public final List<String> paramNames   = new ArrayList<>();
        public final Map<String,VarInfo> params = new LinkedHashMap<>();
        /** Local variables declared in the method body */
        public final Map<String,VarInfo> locals = new LinkedHashMap<>();
        /** The syntactic Statement list nodes (syntaxTree.Node) */
        public final List<syntaxtree.Node> body = new ArrayList<>();
        /** The return identifier name (last token of "return id ;") */
        public String returnVar = null;

        public MethodInfo(String returnType, String className) {
            this.returnType = returnType;
            this.className  = className;
        }

        /** All variables visible in this method (params + locals). */
        public Map<String,VarInfo> allVars() {
            Map<String,VarInfo> all = new LinkedHashMap<>(params);
            all.putAll(locals);
            return all;
        }
    }

    public static class ClassInfo {
        public final String name;
        public String superName = null;          // null if no extends
        /** Fields declared at class level */
        public final Map<String,VarInfo>   fields  = new LinkedHashMap<>();
        public final Map<String,MethodInfo> methods = new LinkedHashMap<>();

        public ClassInfo(String name) { this.name = name; }
    }

    // ---- the table itself -------------------------------------------

    /** All classes, keyed by class name. */
    public final Map<String,ClassInfo> classes = new LinkedHashMap<>();

    /** The main-class info (treated specially). */
    public ClassInfo mainClass = null;

    // ---- convenience accessors --------------------------------------

    public ClassInfo getClass(String name) {
        return classes.get(name);
    }

    public MethodInfo getMethod(String className, String methodName) {
        ClassInfo ci = classes.get(className);
        if (ci == null) return null;
        return ci.methods.get(methodName);
    }

    /** Look up a method in the class or any ancestor class. */
    public MethodInfo lookupMethod(String className, String methodName) {
        String owner = lookupMethodOwner(className, methodName);
        return (owner != null) ? getMethod(owner, methodName) : null;
    }

    /** Return the class that provides the implementation of the method. */
    public String lookupMethodOwner(String className, String methodName) {
        String current = className;
        Set<String> seen = new HashSet<>();
        while (current != null && seen.add(current)) {
            ClassInfo ci = classes.get(current);
            if (ci == null) return null;
            if (ci.methods.containsKey(methodName)) return current;
            current = ci.superName;
        }
        return null;
    }

    /** Whether candidate is the same as ancestor or transitively extends it. */
    public boolean isSubtype(String candidate, String ancestor) {
        String current = candidate;
        Set<String> seen = new HashSet<>();
        while (current != null && seen.add(current)) {
            if (current.equals(ancestor)) return true;
            ClassInfo ci = classes.get(current);
            current = (ci != null) ? ci.superName : null;
        }
        return false;
    }

    /**
     * Dispatch targets for a virtual call whose receiver has the declared
     * static type {@code staticType}. We conservatively include the target
     * selected for every subclass runtime type.
     */
    public Set<String> getDispatchTargetClasses(String staticType, String methodName) {
        LinkedHashSet<String> targets = new LinkedHashSet<>();
        if (staticType == null) return targets;

        if (classes.containsKey(staticType)) {
            for (String runtimeType : classes.keySet()) {
                if (!isSubtype(runtimeType, staticType)) continue;
                String owner = lookupMethodOwner(runtimeType, methodName);
                if (owner != null) targets.add(owner);
            }
        }

        if (targets.isEmpty()) {
            String owner = lookupMethodOwner(staticType, methodName);
            if (owner != null) targets.add(owner);
        }

        return targets;
    }

    /**
     * Look up a variable visible inside the given method:
     * first locals, then params, then class fields.
     */
    public VarInfo lookupVar(String className, String methodName, String varName) {
        MethodInfo mi = getMethod(className, methodName);
        if (mi != null) {
            if (mi.locals.containsKey(varName))  return mi.locals.get(varName);
            if (mi.params.containsKey(varName))  return mi.params.get(varName);
        }
        String current = className;
        Set<String> seen = new HashSet<>();
        while (current != null && seen.add(current)) {
            ClassInfo ci = classes.get(current);
            if (ci == null) break;
            if (ci.fields.containsKey(varName))
                return ci.fields.get(varName);
            current = ci.superName;
        }
        return null;
    }

    // ---- debug dump --------------------------------------------------

    public void dump() {
        System.err.println("=== SymbolTable ===");
        for (ClassInfo ci : classes.values()) {
            System.err.println("Class: " + ci.name
                + (ci.superName != null ? " extends " + ci.superName : ""));
            for (Map.Entry<String,VarInfo> e : ci.fields.entrySet())
                System.err.println("  field " + e.getKey() + " : " + e.getValue().type);
            for (Map.Entry<String,MethodInfo> me : ci.methods.entrySet()) {
                MethodInfo mi = me.getValue();
                System.err.println("  method " + me.getKey()
                    + " -> " + mi.returnType);
                for (String p : mi.paramNames)
                    System.err.println("    param " + p + " : " + mi.params.get(p).type);
                for (Map.Entry<String,VarInfo> le : mi.locals.entrySet())
                    System.err.println("    local " + le.getKey() + " : " + le.getValue().type);
            }
        }
        System.err.println("===================");
    }
}
