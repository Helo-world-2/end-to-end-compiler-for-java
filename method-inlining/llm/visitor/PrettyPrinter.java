package visitor;

import syntaxtree.*;
import java.util.*;

/**
 * PrettyPrinter — GJDepthFirst<String, Void> that reconstructs FunkyTACoJava
 * source text from the AST.  InliningVisitor extends this class and overrides
 * only the nodes relevant to inlining, keeping the rest of the grammar intact.
 *
 * Each visit method returns the pretty-printed fragment for that subtree.
 * Callers concatenate fragments.
 */
public class PrettyPrinter extends GJDepthFirst<String, Void> {

    // -----------------------------------------------------------------------
    // Structural nodes
    // -----------------------------------------------------------------------

    @Override
    public String visit(Goal n, Void a) {
        StringBuilder sb = new StringBuilder();
        sb.append(n.f0.accept(this, a));  // MainClass
        for (Enumeration<Node> e = n.f1.elements(); e.hasMoreElements(); )
            sb.append("\n").append(e.nextElement().accept(this, a));
        return sb.toString();
    }

    @Override
    public String visit(MainClass n, Void a) {
        StringBuilder sb = new StringBuilder();
        sb.append("class ").append(n.f1.f0.tokenImage).append(" {\n");
        sb.append("  public static void main(String[] ").append(n.f11.f0.tokenImage).append(") {\n");
        for (Enumeration<Node> e = n.f14.elements(); e.hasMoreElements(); )
            sb.append("    ").append(e.nextElement().accept(this, a)).append("\n");
        for (Enumeration<Node> e = n.f15.elements(); e.hasMoreElements(); )
            sb.append(indent(e.nextElement().accept(this, a), 4)).append("\n");
        sb.append("  }\n}");
        return sb.toString();
    }

    @Override
    public String visit(TypeDeclaration n, Void a) {
        return n.f0.accept(this, a);
    }

    @Override
    public String visit(ClassDeclaration n, Void a) {
        StringBuilder sb = new StringBuilder();
        sb.append("class ").append(n.f1.f0.tokenImage).append(" {\n");
        for (Enumeration<Node> e = n.f3.elements(); e.hasMoreElements(); )
            sb.append("  ").append(e.nextElement().accept(this, a)).append("\n");
        for (Enumeration<Node> e = n.f4.elements(); e.hasMoreElements(); )
            sb.append(indent(e.nextElement().accept(this, a), 2)).append("\n");
        sb.append("}");
        return sb.toString();
    }

    @Override
    public String visit(ClassExtendsDeclaration n, Void a) {
        StringBuilder sb = new StringBuilder();
        sb.append("class ").append(n.f1.f0.tokenImage)
          .append(" extends ").append(n.f3.f0.tokenImage).append(" {\n");
        for (Enumeration<Node> e = n.f5.elements(); e.hasMoreElements(); )
            sb.append("  ").append(e.nextElement().accept(this, a)).append("\n");
        for (Enumeration<Node> e = n.f6.elements(); e.hasMoreElements(); )
            sb.append(indent(e.nextElement().accept(this, a), 2)).append("\n");
        sb.append("}");
        return sb.toString();
    }

    @Override
    public String visit(VarDeclaration n, Void a) {
        return n.f0.accept(this, a) + " " + n.f1.f0.tokenImage + ";";
    }

    @Override
    public String visit(MethodDeclaration n, Void a) {
        StringBuilder sb = new StringBuilder();
        sb.append("public ").append(n.f1.accept(this, a))
          .append(" ").append(n.f2.f0.tokenImage).append("(");
        if (n.f4.present()) sb.append(n.f4.node.accept(this, a));
        sb.append(") {\n");
        for (Enumeration<Node> e = n.f7.elements(); e.hasMoreElements(); )
            sb.append("  ").append(e.nextElement().accept(this, a)).append("\n");
        for (Enumeration<Node> e = n.f8.elements(); e.hasMoreElements(); )
            sb.append(indent(e.nextElement().accept(this, a), 2)).append("\n");
        sb.append("  return ").append(n.f10.accept(this, a)).append(";\n}");
        return sb.toString();
    }

    @Override
    public String visit(FormalParameterList n, Void a) {
        StringBuilder sb = new StringBuilder(n.f0.accept(this, a));
        for (Enumeration<Node> e = n.f1.elements(); e.hasMoreElements(); )
            sb.append(e.nextElement().accept(this, a));
        return sb.toString();
    }

    @Override
    public String visit(FormalParameter n, Void a) {
        return n.f0.accept(this, a) + " " + n.f1.f0.tokenImage;
    }

    @Override
    public String visit(FormalParameterRest n, Void a) {
        return ", " + n.f1.accept(this, a);
    }

    // -----------------------------------------------------------------------
    // Types
    // -----------------------------------------------------------------------

    @Override public String visit(Type n, Void a)        { return n.f0.accept(this, a); }
    @Override public String visit(ArrayType n, Void a)   { return "int[]"; }
    @Override public String visit(BooleanType n, Void a) { return "boolean"; }
    @Override public String visit(IntegerType n, Void a) { return "int"; }

    // -----------------------------------------------------------------------
    // Statements
    // -----------------------------------------------------------------------

    @Override
    public String visit(Statement n, Void a) { return n.f0.accept(this, a); }

    @Override
    public String visit(Block n, Void a) {
        StringBuilder sb = new StringBuilder("{\n");
        for (Enumeration<Node> e = n.f1.elements(); e.hasMoreElements(); )
            sb.append(indent(e.nextElement().accept(this, a), 2)).append("\n");
        sb.append("}");
        return sb.toString();
    }

    @Override
    public String visit(AssignmentStatement n, Void a) {
        return n.f0.f0.tokenImage + " = " + n.f2.accept(this, a) + ";";
    }

    @Override
    public String visit(RhsExpression n, Void a) { return n.f0.accept(this, a); }

    @Override
    public String visit(ArrayAssignmentStatement n, Void a) {
        return n.f0.f0.tokenImage + "[" + n.f2.accept(this, a) + "] = "
             + n.f5.accept(this, a) + ";";
    }

    @Override
    public String visit(FieldAssignmentStatement n, Void a) {
        return n.f0.f0.tokenImage + "." + n.f2.f0.tokenImage + " = "
             + n.f4.accept(this, a) + ";";
    }

    @Override
    public String visit(IfStatement n, Void a) {
        return "if (" + n.f2.f0.tokenImage + ") "
             + n.f4.accept(this, a) + " else " + n.f6.accept(this, a);
    }

    @Override
    public String visit(WhileStatement n, Void a) {
        return "while (" + n.f2.f0.tokenImage + ") " + n.f4.accept(this, a);
    }

    @Override
    public String visit(ForStatement n, Void a) {
        return "for (" + n.f2.f0.tokenImage + " = " + n.f4.accept(this, a)
             + "; " + n.f6.accept(this, a) + "; " + n.f8.f0.tokenImage
             + " = " + n.f10.accept(this, a) + ") " + n.f12.accept(this, a);
    }

    @Override
    public String visit(PrintStatement n, Void a) {
        return "System.out.println(" + n.f2.accept(this, a) + ");";
    }

    @Override
    public String visit(MessageSendStatement n, Void a) {
        // Keep the INLINE annotation if present (it will be stripped by InliningVisitor
        // when inlining actually happens).
        String ann = n.f0.present() ? "/* INLINE */ " : "";
        return ann + n.f1.accept(this, a);
    }

    @Override
    public String visit(VoidMessageSendStmt n, Void a) {
        return n.f0.accept(this, a) + ";";
    }

    @Override
    public String visit(RetMessageSendStmt n, Void a) {
        return n.f0.f0.tokenImage + " = " + n.f2.accept(this, a) + ";";
    }

    @Override
    public String visit(InlineAnn n, Void a) { return "/* INLINE */"; }

    // -----------------------------------------------------------------------
    // Expressions
    // -----------------------------------------------------------------------

    @Override
    public String visit(Expression n, Void a)        { return n.f0.accept(this, a); }
    @Override
    public String visit(AndExpression n, Void a)     { return n.f0.accept(this, a) + " & " + n.f2.accept(this, a); }
    @Override
    public String visit(CompareExpression n, Void a) { return n.f0.accept(this, a) + " < " + n.f2.accept(this, a); }
    @Override
    public String visit(PlusExpression n, Void a)    { return n.f0.accept(this, a) + " + " + n.f2.accept(this, a); }
    @Override
    public String visit(MinusExpression n, Void a)   { return n.f0.accept(this, a) + " - " + n.f2.accept(this, a); }
    @Override
    public String visit(TimesExpression n, Void a)   { return n.f0.accept(this, a) + " * " + n.f2.accept(this, a); }
    @Override
    public String visit(ArrayLookup n, Void a)       { return n.f0.f0.tokenImage + "[" + n.f2.accept(this, a) + "]"; }
    @Override
    public String visit(ArrayLength n, Void a)       { return n.f0.f0.tokenImage + ".length"; }
    @Override
    public String visit(DotExpression n, Void a)     { return n.f0.f0.tokenImage + "." + n.f2.f0.tokenImage; }

    @Override
    public String visit(MessageSend n, Void a) {
        StringBuilder sb = new StringBuilder();
        sb.append(n.f0.accept(this, a)).append(".").append(n.f2.f0.tokenImage).append("(");
        if (n.f4.present()) sb.append(n.f4.node.accept(this, a));
        sb.append(")");
        return sb.toString();
    }

    @Override
    public String visit(ArgList n, Void a) {
        StringBuilder sb = new StringBuilder(n.f0.accept(this, a));
        for (Enumeration<Node> e = n.f1.elements(); e.hasMoreElements(); )
            sb.append(e.nextElement().accept(this, a));
        return sb.toString();
    }

    @Override
    public String visit(ArgRest n, Void a) { return ", " + n.f1.accept(this, a); }

    // -----------------------------------------------------------------------
    // Primary expressions & literals
    // -----------------------------------------------------------------------

    @Override public String visit(PrimaryExpression n, Void a)          { return n.f0.accept(this, a); }
    @Override public String visit(IntegerLiteral n, Void a)              { return n.f0.accept(this, a); }
    @Override public String visit(PlainIntegerLiteral n, Void a)         { return n.f0.tokenImage; }
    @Override public String visit(IntegerLiteralWithPosSign n, Void a)   { return "+" + n.f1.tokenImage; }
    @Override public String visit(IntegerLiteralWithNegSign n, Void a)   { return "-" + n.f1.tokenImage; }
    @Override public String visit(ConstOrId n, Void a)                   { return n.f0.accept(this, a); }
    @Override public String visit(TrueLiteral n, Void a)                 { return "true"; }
    @Override public String visit(FalseLiteral n, Void a)                { return "false"; }
    @Override public String visit(Identifier n, Void a)                  { return n.f0.tokenImage; }
    @Override public String visit(ThisExpression n, Void a)              { return "this"; }
    @Override public String visit(AllocationExpression n, Void a)        { return "new " + n.f1.f0.tokenImage + "()"; }
    @Override public String visit(ArrayAllocationExpression n, Void a)   { return "new int[" + n.f3.accept(this, a) + "]"; }
    @Override public String visit(NotExpression n, Void a)               { return "!" + n.f1.f0.tokenImage; }
    @Override public String visit(NodeToken n, Void a)                   { return n.tokenImage; }

    // -----------------------------------------------------------------------
    // Utility
    // -----------------------------------------------------------------------

    protected String indent(String block, int spaces) {
        String pad = " ".repeat(spaces);
        StringBuilder sb = new StringBuilder();
        for (String line : block.split("\n", -1)) {
            sb.append(pad).append(line).append("\n");
        }
        // remove trailing newline added by split
        if (sb.length() > 0 && sb.charAt(sb.length() - 1) == '\n')
            sb.setLength(sb.length() - 1);
        return sb.toString();
    }
}
