package visitor;

import syntaxtree.*;
import java.util.*;

/**
 * InliningVisitor — extends PrettyPrinter and overrides only the nodes
 * involved in inlining.
 *
 * Algorithm (per call-site marked /* INLINE *\/):
 *  1. Check points-to: receiver must be monomorphic (|pts(recv)| == 1).
 *  2. Resolve the unique callee class and look up the MethodDeclaration.
 *  3. Check the callee is not recursive (via ClassInfo.isRecursive).
 *  4. If all checks pass, substitute the call with the inlined body:
 *       a. Emit a local var for each formal, initialised to the actual arg.
 *       b. Emit locals for the callee's own declared variables (renamed).
 *       c. Emit callee statements through a nested InliningVisitor
 *          (handles nested INLINE calls automatically).
 *       d. For RetMessageSendStmt: assign the callee's return expression
 *          to the original LHS.
 *  5. If any check fails, fall back to plain pretty-printing (no INLINE tag).
 *
 * Variable renaming: every local / parameter of the callee is prefixed with
 * a fresh string like "_il1_" so that names do not clash with the call-site
 * scope.  The override of Identifier.visit applies this rename map.
 */
public class InliningVisitor extends PrettyPrinter {

    private final ClassInfo        classInfo;
    private final PointsToAnalysis pta;

    /** Live points-to state at the current program point. */
    private PointsToAnalysis.PtState ptState;

    /** Rename map for the current scope (callee locals -> prefixed names). */
    private Map<String, String> renameMap = Collections.emptyMap();

    /** Counter for generating fresh prefixes. */
    private int inlineCounter = 0;

    private String currentClass = null;
    private Map<String, String> hoistedDecls = new LinkedHashMap<>();

    // -----------------------------------------------------------------------
    // Constructors
    // -----------------------------------------------------------------------

    public InliningVisitor(ClassInfo ci,
                           PointsToAnalysis pta,
                           PointsToAnalysis.PtState initialState) {
        this.classInfo = ci;
        this.pta       = pta;
        this.ptState   = initialState;
    }

    // -----------------------------------------------------------------------
    // Structural overrides — reset pts state per method
    // -----------------------------------------------------------------------

    @Override
    public String visit(MainClass n, Void a) {
        PointsToAnalysis.PtState savedState = ptState;
        Map<String, String> savedDecls = hoistedDecls;
        ptState = new PointsToAnalysis.PtState();
        hoistedDecls = new LinkedHashMap<>();

        StringBuilder body = new StringBuilder();
        for (Enumeration<Node> e = n.f15.elements(); e.hasMoreElements(); )
            body.append(indent(e.nextElement().accept(this, a), 4)).append("\n");

        StringBuilder sb = new StringBuilder();
        sb.append("class ").append(n.f1.f0.tokenImage).append(" {\n");
        sb.append("  public static void main(String[] ").append(n.f11.f0.tokenImage).append(") {\n");
        for (Enumeration<Node> e = n.f14.elements(); e.hasMoreElements(); )
            sb.append("    ").append(e.nextElement().accept(this, a)).append("\n");
        appendHoistedDecls(sb, 4);
        sb.append(body);
        sb.append("  }\n}");

        hoistedDecls = savedDecls;
        ptState = savedState;
        return sb.toString();
    }

    @Override
    public String visit(ClassDeclaration n, Void a) {
        String savedClass = currentClass;
        currentClass = n.f1.f0.tokenImage;
        String result = super.visit(n, a);
        currentClass = savedClass;
        return result;
    }

    @Override
    public String visit(ClassExtendsDeclaration n, Void a) {
        String savedClass = currentClass;
        currentClass = n.f1.f0.tokenImage;
        String result = super.visit(n, a);
        currentClass = savedClass;
        return result;
    }

    @Override
    public String visit(MethodDeclaration n, Void a) {
        PointsToAnalysis.PtState saved = ptState;
        Map<String, String> savedDecls = hoistedDecls;
        ptState = new PointsToAnalysis.PtState();
        hoistedDecls = new LinkedHashMap<>();
        if (currentClass != null) {
            Set<PointsToAnalysis.AllocSite> thisPts = new LinkedHashSet<>();
            thisPts.add(new PointsToAnalysis.AllocSite(currentClass, "THIS:" + currentClass));
            ptState.varMap.put("this", thisPts);
        }

        StringBuilder body = new StringBuilder();
        for (Enumeration<Node> e = n.f8.elements(); e.hasMoreElements(); )
            body.append(indent(e.nextElement().accept(this, a), 2)).append("\n");

        StringBuilder sb = new StringBuilder();
        sb.append("public ").append(n.f1.accept(this, a))
          .append(" ").append(n.f2.f0.tokenImage).append("(");
        if (n.f4.present()) sb.append(n.f4.node.accept(this, a));
        sb.append(") {\n");
        for (Enumeration<Node> e = n.f7.elements(); e.hasMoreElements(); )
            sb.append("  ").append(e.nextElement().accept(this, a)).append("\n");
        appendHoistedDecls(sb, 2);
        sb.append(body);
        sb.append("  return ").append(n.f10.accept(this, a)).append(";\n}");

        ptState = saved;
        hoistedDecls = savedDecls;
        return sb.toString();
    }

    // -----------------------------------------------------------------------
    // MessageSendStatement — the heart of inlining
    // -----------------------------------------------------------------------

    @Override
    public String visit(MessageSendStatement n, Void a) {
        PointsToAnalysis.PtState callEntryState = ptState.copy();
        // Advance pts-to state so following statements see the call effects.
        pta.visit(n, ptState);

        boolean annotated = n.f0.present();

        return n.f1.accept(new MessageSendStatementInliningVisitor(annotated, callEntryState), a);
    }

    // -----------------------------------------------------------------------
    // Inlining helpers
    // -----------------------------------------------------------------------

    private String tryInlineVoid(MessageSend ms, PointsToAnalysis.PtState callEntryState, Void a) {
        CalleeInfo ci = resolveCallee(ms, callEntryState);
        if (ci == null) return null;
        String prefix = freshPrefix();
        return "{\n"
             + buildInlinedBody(ci, ms, null, prefix, callEntryState, a)
             + "}";
    }

    private String tryInlineRet(String lhs, MessageSend ms, PointsToAnalysis.PtState callEntryState, Void a) {
        CalleeInfo ci = resolveCallee(ms, callEntryState);
        if (ci == null) return null;
        String prefix = freshPrefix();
        return "{\n"
             + buildInlinedBody(ci, ms, lhs, prefix, callEntryState, a)
             + "}";
    }

    /**
     * Emit the inlined body of callee ci at the call-site ms.
     * lhs is the assignment target (null for void calls).
     */
    private String buildInlinedBody(CalleeInfo ci,
                                    MessageSend ms,
                                    String lhs,
                                    String prefix,
                                    PointsToAnalysis.PtState callEntryState,
                                    Void a) {
        MethodDeclaration callee = ci.methodDecl;
        StringBuilder sb = new StringBuilder();

        // --- 1. Bind formals to actuals ---
        List<String> formals = collectFormals(callee);
        List<String> actuals = collectActuals(ms, a);

        for (int i = 0; i < formals.size(); i++) {
            String renamed = prefix + formals.get(i);
            String actual  = (i < actuals.size()) ? actuals.get(i) : "0";
            String type    = getFormalType(callee, i);
            hoistDecl(type, renamed);
            sb.append("  ").append(renamed).append(" = ").append(actual).append(";\n");
        }

        // --- 2. Declare callee locals (renamed) ---
        if (callee.f7.present()) {
            for (Enumeration<Node> e = callee.f7.elements(); e.hasMoreElements(); ) {
                VarDeclaration vd = (VarDeclaration) e.nextElement();
                String type    = vd.f0.accept(this, a);
                String renamed = prefix + vd.f1.f0.tokenImage;
                hoistDecl(type, renamed);
            }
        }

        // --- 3. Build rename map ---
        Map<String, String> newRenameMap = new LinkedHashMap<>(this.renameMap);
        for (String f : formals)
            newRenameMap.put(f, prefix + f);
        if (callee.f7.present()) {
            for (Enumeration<Node> e = callee.f7.elements(); e.hasMoreElements(); ) {
                VarDeclaration vd = (VarDeclaration) e.nextElement();
                String orig = vd.f1.f0.tokenImage;
                newRenameMap.put(orig, prefix + orig);
            }
        }
        // Map 'this' to the actual receiver at the call-site
        String recvOrig = receiverName(ms);
        if (recvOrig != null)
            newRenameMap.put("this", renameMap.getOrDefault(recvOrig, recvOrig));

        // --- 4. Emit callee body using a nested InliningVisitor ---
        InliningVisitor bodyPrinter =
            new InliningVisitor(classInfo, pta, calleeEntryState(ms, formals, callEntryState));
        bodyPrinter.renameMap    = newRenameMap;
        bodyPrinter.inlineCounter = this.inlineCounter; // share counter
        bodyPrinter.hoistedDecls  = this.hoistedDecls;

        if (callee.f8.present()) {
            for (Enumeration<Node> e = callee.f8.elements(); e.hasMoreElements(); ) {
                String printed = e.nextElement().accept(bodyPrinter, a);
                sb.append(indent(printed, 2)).append("\n");
            }
        }
        // Propagate counter back so outer scope keeps unique prefixes.
        this.inlineCounter = bodyPrinter.inlineCounter;

        // --- 5. Return-value assignment ---
        if (lhs != null) {
            String retExpr = callee.f10.accept(bodyPrinter, a);
            sb.append("  ").append(lhs).append(" = ").append(retExpr).append(";\n");
        }

        return sb.toString();
    }

    // -----------------------------------------------------------------------
    // Resolve callee — monomorphism + non-recursion guards
    // -----------------------------------------------------------------------

    private static class CalleeInfo {
        final String            className;
        final String            methodName;
        final MethodDeclaration methodDecl;
        CalleeInfo(String c, String m, MethodDeclaration md) {
            className = c; methodName = m; methodDecl = md;
        }
    }

    /**
     * Returns CalleeInfo if the call is safe to inline; null otherwise.
     *
     * Conditions:
     *   (a) receiver is a simple Identifier or 'this' in the source
     *   (b) pts(receiver) is a singleton  => monomorphic
     *   (c) callee found in ClassInfo
     *   (d) callee is NOT recursive
     */
    private CalleeInfo resolveCallee(MessageSend ms, PointsToAnalysis.PtState state) {
        String origRecv = receiverName(ms);
        if (origRecv == null) return null;

        String method = ms.f2.f0.tokenImage;

        Set<PointsToAnalysis.AllocSite> pts = state.pts(origRecv);
        if (pts.size() != 1) return null;   // not monomorphic — cannot inline

        PointsToAnalysis.AllocSite site = pts.iterator().next();
        String className  = site.className;
        String ownerClass = classInfo.owningClass(className, method);
        if (ownerClass == null) return null;

        // Do NOT inline recursive methods
        if (classInfo.isRecursive(ownerClass, method)) return null;

        MethodDeclaration md = classInfo.lookupMethod(className, method);
        if (md == null) return null;

        return new CalleeInfo(className, method, md);
    }

    // -----------------------------------------------------------------------
    // Renaming overrides — apply renameMap to every name-bearing node
    // -----------------------------------------------------------------------

    @Override
    public String visit(Identifier n, Void a) {
        String orig = n.f0.tokenImage;
        return renameMap.getOrDefault(orig, orig);
    }

    @Override
    public String visit(ThisExpression n, Void a) {
        String mapped = renameMap.get("this");
        return (mapped != null) ? mapped : "this";
    }

    @Override
    public String visit(AssignmentStatement n, Void a) {
        pta.visit(n, ptState);
        String lhs = renameMap.getOrDefault(n.f0.f0.tokenImage, n.f0.f0.tokenImage);
        return lhs + " = " + n.f2.accept(this, a) + ";";
    }

    @Override
    public String visit(ArrayAssignmentStatement n, Void a) {
        String lhs = renameMap.getOrDefault(n.f0.f0.tokenImage, n.f0.f0.tokenImage);
        return lhs + "[" + n.f2.accept(this, a) + "] = "
             + n.f5.accept(this, a) + ";";
    }

    @Override
    public String visit(FieldAssignmentStatement n, Void a) {
        pta.visit(n, ptState);
        String recv = renameMap.getOrDefault(n.f0.f0.tokenImage, n.f0.f0.tokenImage);
        return recv + "." + n.f2.f0.tokenImage + " = "
             + n.f4.accept(this, a) + ";";
    }

    @Override
    public String visit(IfStatement n, Void a) {
        String cond = renameMap.getOrDefault(n.f2.f0.tokenImage, n.f2.f0.tokenImage);
        PointsToAnalysis.PtState entry = ptState.copy();

        ptState = entry.copy();
        String thenText = n.f4.accept(this, a);
        PointsToAnalysis.PtState thenOut = ptState;

        ptState = entry.copy();
        String elseText = n.f6.accept(this, a);
        PointsToAnalysis.PtState elseOut = ptState;

        entry.joinWith(thenOut);
        entry.joinWith(elseOut);
        ptState = entry;

        return "if (" + cond + ") " + thenText + " else " + elseText;
    }

    @Override
    public String visit(WhileStatement n, Void a) {
        String cond = renameMap.getOrDefault(n.f2.f0.tokenImage, n.f2.f0.tokenImage);
        PointsToAnalysis.PtState entry = ptState.copy();
        ptState = entry.copy();
        String body = n.f4.accept(this, a);

        PointsToAnalysis.PtState after = entry.copy();
        pta.visit(n, after);
        ptState = after;

        return "while (" + cond + ") " + body;
    }

    @Override
    public String visit(ForStatement n, Void a) {
        String iter = renameMap.getOrDefault(n.f2.f0.tokenImage, n.f2.f0.tokenImage);
        String upd  = renameMap.getOrDefault(n.f8.f0.tokenImage, n.f8.f0.tokenImage);
        PointsToAnalysis.PtState entry = ptState.copy();
        ptState = entry.copy();
        String body = n.f12.accept(this, a);

        PointsToAnalysis.PtState after = entry.copy();
        pta.visit(n, after);
        ptState = after;

        return "for (" + iter + " = " + n.f4.accept(this, a)
             + "; " + n.f6.accept(this, a) + "; " + upd
             + " = " + n.f10.accept(this, a) + ") " + body;
    }

    @Override
    public String visit(ArrayLookup n, Void a) {
        String arr = renameMap.getOrDefault(n.f0.f0.tokenImage, n.f0.f0.tokenImage);
        return arr + "[" + n.f2.accept(this, a) + "]";
    }

    @Override
    public String visit(ArrayLength n, Void a) {
        String arr = renameMap.getOrDefault(n.f0.f0.tokenImage, n.f0.f0.tokenImage);
        return arr + ".length";
    }

    @Override
    public String visit(DotExpression n, Void a) {
        String recv = renameMap.getOrDefault(n.f0.f0.tokenImage, n.f0.f0.tokenImage);
        return recv + "." + n.f2.f0.tokenImage;
    }

    @Override
    public String visit(MessageSend n, Void a) {
        // Receiver is printed via PrimaryExpression -> Identifier/This,
        // which already applies renaming through the overrides above.
        String base = n.f0.accept(this, a);
        StringBuilder sb = new StringBuilder();
        sb.append(base).append(".").append(n.f2.f0.tokenImage).append("(");
        if (n.f4.present()) sb.append(n.f4.node.accept(this, a));
        sb.append(")");
        return sb.toString();
    }

    @Override
    public String visit(NotExpression n, Void a) {
        String var = renameMap.getOrDefault(n.f1.f0.tokenImage, n.f1.f0.tokenImage);
        return "!" + var;
    }

    // -----------------------------------------------------------------------
    // Utilities
    // -----------------------------------------------------------------------

    private String freshPrefix() { return "_il" + (++inlineCounter) + "_"; }

    private void hoistDecl(String type, String name) {
        hoistedDecls.putIfAbsent(name, type);
    }

    private void appendHoistedDecls(StringBuilder sb, int spaces) {
        String pad = repeatSpaces(spaces);
        for (Map.Entry<String, String> e : hoistedDecls.entrySet())
            sb.append(pad).append(e.getValue()).append(" ").append(e.getKey()).append(";\n");
    }

    private String repeatSpaces(int spaces) {
        StringBuilder sb = new StringBuilder();
        for (int i = 0; i < spaces; i++) sb.append(' ');
        return sb.toString();
    }

    private List<String> collectFormals(MethodDeclaration md) {
        List<String> names = new ArrayList<>();
        if (!md.f4.present()) return names;
        FormalParameterList fpl = (FormalParameterList) md.f4.node;
        names.add(fpl.f0.f1.f0.tokenImage);
        for (Enumeration<Node> e = fpl.f1.elements(); e.hasMoreElements(); ) {
            FormalParameterRest fpr = (FormalParameterRest) e.nextElement();
            names.add(fpr.f1.f1.f0.tokenImage);
        }
        return names;
    }

    private String getFormalType(MethodDeclaration md, int index) {
        if (!md.f4.present()) return "Object";
        FormalParameterList fpl = (FormalParameterList) md.f4.node;
        if (index == 0) return fpl.f0.f0.accept(this, null);
        int i = 1;
        for (Enumeration<Node> e = fpl.f1.elements(); e.hasMoreElements(); ) {
            FormalParameterRest fpr = (FormalParameterRest) e.nextElement();
            if (i == index) return fpr.f1.f0.accept(this, null);
            i++;
        }
        return "Object";
    }

    private List<String> collectActuals(MessageSend ms, Void a) {
        List<String> args = new ArrayList<>();
        if (!ms.f4.present()) return args;
        ArgList al = (ArgList) ms.f4.node;
        args.add(al.f0.accept(this, a));
        for (Enumeration<Node> e = al.f1.elements(); e.hasMoreElements(); ) {
            ArgRest ar = (ArgRest) e.nextElement();
            args.add(ar.f1.accept(this, a));
        }
        return args;
    }

    private String receiverName(MessageSend ms) {
        return ms.f0.accept(RECEIVER_NAME_VISITOR, null);
    }

    private PointsToAnalysis.PtState calleeEntryState(MessageSend ms,
                                                      List<String> formals,
                                                      PointsToAnalysis.PtState callEntryState) {
        PointsToAnalysis.PtState entry = new PointsToAnalysis.PtState();
        for (Map.Entry<String, Map<String, Set<PointsToAnalysis.AllocSite>>> e
                : callEntryState.heapMap.entrySet()) {
            Map<String, Set<PointsToAnalysis.AllocSite>> fields = new LinkedHashMap<>();
            for (Map.Entry<String, Set<PointsToAnalysis.AllocSite>> f : e.getValue().entrySet())
                fields.put(f.getKey(), new LinkedHashSet<>(f.getValue()));
            entry.heapMap.put(e.getKey(), fields);
        }

        String recv = receiverName(ms);
        if (recv != null)
            entry.varMap.put("this", new LinkedHashSet<>(callEntryState.pts(recv)));

        List<String> rawActuals = collectRawActualNames(ms);
        for (int i = 0; i < formals.size(); i++) {
            String actual = (i < rawActuals.size()) ? rawActuals.get(i) : null;
            Set<PointsToAnalysis.AllocSite> pts = (actual == null)
                ? Collections.emptySet()
                : callEntryState.pts(actual);
            entry.varMap.put(formals.get(i), new LinkedHashSet<>(pts));
        }

        return entry;
    }

    private List<String> collectRawActualNames(MessageSend ms) {
        List<String> args = new ArrayList<>();
        if (!ms.f4.present()) return args;
        ArgList al = (ArgList) ms.f4.node;
        args.add(rawConstOrIdName(al.f0));
        for (Enumeration<Node> e = al.f1.elements(); e.hasMoreElements(); ) {
            ArgRest ar = (ArgRest) e.nextElement();
            args.add(rawConstOrIdName(ar.f1));
        }
        return args;
    }

    private String rawConstOrIdName(ConstOrId node) {
        return node.accept(CONST_OR_ID_NAME_VISITOR, null);
    }

    private static final ReceiverNameVisitor RECEIVER_NAME_VISITOR =
        new ReceiverNameVisitor();
    private static final ConstOrIdNameVisitor CONST_OR_ID_NAME_VISITOR =
        new ConstOrIdNameVisitor();

    private class MessageSendStatementInliningVisitor extends GJDepthFirst<String, Void> {
        private final boolean annotated;
        private final PointsToAnalysis.PtState callEntryState;

        MessageSendStatementInliningVisitor(boolean annotated,
                                            PointsToAnalysis.PtState callEntryState) {
            this.annotated = annotated;
            this.callEntryState = callEntryState;
        }

        @Override
        public String visit(VoidMessageSendStmt n, Void a) {
            if (annotated) {
                String inlined = tryInlineVoid(n.f0, callEntryState, a);
                if (inlined != null) return inlined;
            }
            return n.f0.accept(InliningVisitor.this, a) + ";";
        }

        @Override
        public String visit(RetMessageSendStmt n, Void a) {
            String lhs = renameMap.getOrDefault(n.f0.f0.tokenImage,
                                                n.f0.f0.tokenImage);
            if (annotated) {
                String inlined = tryInlineRet(lhs, n.f2, callEntryState, a);
                if (inlined != null) return inlined;
            }
            return lhs + " = " + n.f2.accept(InliningVisitor.this, a) + ";";
        }
    }

    private static class ReceiverNameVisitor extends GJDepthFirst<String, Void> {
        @Override public String visit(PrimaryExpression n, Void a) { return n.f0.accept(this, a); }
        @Override public String visit(Identifier n, Void a)        { return n.f0.tokenImage; }
        @Override public String visit(ThisExpression n, Void a)    { return "this"; }
    }

    private static class ConstOrIdNameVisitor extends GJDepthFirst<String, Void> {
        @Override public String visit(ConstOrId n, Void a)    { return n.f0.accept(this, a); }
        @Override public String visit(Identifier n, Void a)   { return n.f0.tokenImage; }
    }
}
