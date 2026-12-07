import visitor.GJDepthFirst;
import syntaxtree.*;
import java.util.*;

/**
 * SymbolTableBuilder.java
 *
 * First-pass GJ visitor over the TACoJava AST that populates a
 * SymbolTable with every class, field, method, parameter, and local
 * variable declaration.
 *
 * Field numbering is taken directly from tacojava.jj — every token
 * (keyword or punctuation) AND every non-terminal each occupy one fN.
 *
 *   MainClass:
 *     f0="class"  f1=Identifier(className)  f2="{"
 *     f3="public" f4="static" f5="void" f6="main"
 *     f7="("  f8="String"  f9="["  f10="]"  f11=Identifier(args)
 *     f12=")" f13="{" f14=(VarDeclaration)* f15=(Statement)* f16="}" f17="}"
 *
 *   ClassDeclaration:
 *     f0="class" f1=Identifier f2="{" f3=(VarDecl)* f4=(MethodDecl)* f5="}"
 *
 *   ClassExtendsDeclaration:
 *     f0="class" f1=Identifier f2="extends" f3=Identifier
 *     f4="{" f5=(VarDecl)* f6=(MethodDecl)* f7="}"
 *
 *   VarDeclaration:  f0=Type  f1=Identifier  f2=";"
 *
 *   MethodDeclaration:
 *     f0="public" f1=Type f2=Identifier f3="(" f4=(FormalParamList)?
 *     f5=")"      f6="{" f7=(VarDecl)*  f8=(Statement)* f9="return"
 *     f10=Identifier(retVar) f11=";" f12="}"
 *
 *   FormalParameter:     f0=Type  f1=Identifier
 *   FormalParameterRest: f0=","   f1=FormalParameter
 */
public class SymbolTableBuilder extends GJDepthFirst<String, Void> {

    private final SymbolTable st;
    private String currentClass  = null;
    private String currentMethod = null;

    public SymbolTableBuilder(SymbolTable st) { this.st = st; }

    // ----------------------------------------------------------------
    // Goal
    // ----------------------------------------------------------------
    @Override
    public String visit(Goal n, Void argu) {
        n.f0.accept(this, argu);  // MainClass
        n.f1.accept(this, argu);  // (TypeDeclaration)*
        return null;
    }

    // ----------------------------------------------------------------
    // MainClass
    // f0="class" f1=Identifier f2="{" f3="public" f4="static" f5="void"
    // f6="main"  f7="("  f8="String"  f9="["  f10="]"  f11=Identifier(args)
    // f12=")"    f13="{" f14=(VarDecl)* f15=(Statement)* f16="}" f17="}"
    // ----------------------------------------------------------------
    @Override
    public String visit(MainClass n, Void argu) {
        String name = n.f1.f0.tokenImage;   // class name identifier

        SymbolTable.ClassInfo ci = new SymbolTable.ClassInfo(name);
        st.classes.put(name, ci);
        st.mainClass = ci;

        SymbolTable.MethodInfo mi = new SymbolTable.MethodInfo("void", name);
        ci.methods.put("main", mi);

        currentClass  = name;
        currentMethod = "main";

        n.f14.accept(this, argu);           // (VarDeclaration)*
        for (Node sn : n.f15.nodes)         // (Statement)*
            mi.body.add(sn);

        currentMethod = null;
        currentClass  = null;
        return null;
    }

    // ----------------------------------------------------------------
    // ClassDeclaration
    // f0="class" f1=Identifier f2="{" f3=(VarDecl)* f4=(MethodDecl)* f5="}"
    // ----------------------------------------------------------------
    @Override
    public String visit(ClassDeclaration n, Void argu) {
        String name = n.f1.f0.tokenImage;
        SymbolTable.ClassInfo ci = new SymbolTable.ClassInfo(name);
        st.classes.put(name, ci);
        currentClass = name;
        n.f3.accept(this, argu);  // fields
        n.f4.accept(this, argu);  // methods
        currentClass = null;
        return null;
    }

    // ----------------------------------------------------------------
    // ClassExtendsDeclaration
    // f0="class" f1=Identifier f2="extends" f3=Identifier
    // f4="{"     f5=(VarDecl)* f6=(MethodDecl)* f7="}"
    // ----------------------------------------------------------------
    @Override
    public String visit(ClassExtendsDeclaration n, Void argu) {
        String name   = n.f1.f0.tokenImage;
        String parent = n.f3.f0.tokenImage;
        SymbolTable.ClassInfo ci = new SymbolTable.ClassInfo(name);
        ci.superName = parent;
        st.classes.put(name, ci);
        currentClass = name;
        n.f5.accept(this, argu);  // fields
        n.f6.accept(this, argu);  // methods
        currentClass = null;
        return null;
    }

    // ----------------------------------------------------------------
    // VarDeclaration  ->  f0=Type  f1=Identifier  f2=";"
    // ----------------------------------------------------------------
    @Override
    public String visit(VarDeclaration n, Void argu) {
        String type  = n.f0.accept(this, argu);
        String vname = n.f1.f0.tokenImage;
        SymbolTable.VarInfo vi = new SymbolTable.VarInfo(type);

        if (currentMethod != null) {
            st.classes.get(currentClass).methods.get(currentMethod)
              .locals.put(vname, vi);
        } else if (currentClass != null) {
            st.classes.get(currentClass).fields.put(vname, vi);
        }
        return null;
    }

    // ----------------------------------------------------------------
    // MethodDeclaration
    // f0="public" f1=Type f2=Identifier f3="(" f4=(FormalParamList)?
    // f5=")"      f6="{" f7=(VarDecl)*  f8=(Statement)* f9="return"
    // f10=Identifier(retVar) f11=";" f12="}"
    // ----------------------------------------------------------------
    @Override
    public String visit(MethodDeclaration n, Void argu) {
        String retType = n.f1.accept(this, argu);
        String mname   = n.f2.f0.tokenImage;

        SymbolTable.MethodInfo mi = new SymbolTable.MethodInfo(retType, currentClass);
        st.classes.get(currentClass).methods.put(mname, mi);

        currentMethod = mname;

        n.f4.accept(this, argu);            // (FormalParameterList)?
        n.f7.accept(this, argu);            // (VarDeclaration)*

        for (Node sn : n.f8.nodes)          // (Statement)*
            mi.body.add(sn);

        mi.returnVar = n.f10.f0.tokenImage; // return identifier

        currentMethod = null;
        return null;
    }

    // ----------------------------------------------------------------
    // FormalParameter  ->  f0=Type  f1=Identifier
    // ----------------------------------------------------------------
    @Override
    public String visit(FormalParameter n, Void argu) {
        String type  = n.f0.accept(this, argu);
        String pname = n.f1.f0.tokenImage;
        SymbolTable.MethodInfo mi =
            st.classes.get(currentClass).methods.get(currentMethod);
        mi.paramNames.add(pname);
        mi.params.put(pname, new SymbolTable.VarInfo(type));
        return null;
    }

    // ----------------------------------------------------------------
    // Type  ->  f0=NodeChoice{ ArrayType | BooleanType | IntegerType | Identifier }
    // ----------------------------------------------------------------
    @Override public String visit(Type n, Void argu)        { return n.f0.accept(this, argu); }
    @Override public String visit(ArrayType n, Void argu)   { return "int[]"; }
    @Override public String visit(BooleanType n, Void argu) { return "boolean"; }
    @Override public String visit(IntegerType n, Void argu) { return "int"; }

    /** Identifier used as a class-name type (or any identifier). */
    @Override public String visit(Identifier n, Void argu)  { return n.f0.tokenImage; }
}
