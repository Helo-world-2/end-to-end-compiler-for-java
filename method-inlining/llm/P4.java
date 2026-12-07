import syntaxtree.*;
import visitor.*;
import ParseFiles.FunkyTacoJavaParser;
import java.io.*;

/**
 * P4 — Method-Inlining Pass
 *
 * Pipeline:
 *   1.  Parse stdin  → AST  (MiniJava / FunkyTACoJava parser)
 *   2.  ClassInfo    → collect class hierarchy, method ASTs, call-graph, SCC
 *   3.  PointsToAnalysis  → whole-program, flow-sensitive, value-context PTA
 *   4.  InliningVisitor   → pretty-print with INLINE call-sites expanded
 *
 * Usage:
 *   java P4 < input.java > output.java
 */
public class P4 {

    public static void main(String[] args) {

        // ------------------------------------------------------------------
        // 1.  Parse
        // ------------------------------------------------------------------
        Goal root;
        try {
            root = new FunkyTacoJavaParser(System.in).Goal();
        } catch (Exception e) {
            System.err.println("Parse error: " + e.getMessage());
            System.exit(1);
            return;
        }

        // ------------------------------------------------------------------
        // 2.  Pass 1 — ClassInfo
        //     Collect class hierarchy, method/field tables, call-graph, SCC.
        // ------------------------------------------------------------------
        ClassInfo classInfo = new ClassInfo();
        root.accept(classInfo, null);
        classInfo.computeRecursion();   // run Kosaraju to mark recursive methods

        // ------------------------------------------------------------------
        // 3.  Pass 2 — Points-to Analysis
        //     Whole-program, flow-sensitive, value-context sensitive.
        //     We run it over the entire AST so that the final PtState at
        //     program start is populated; individual statement-level states
        //     are maintained inside InliningVisitor as it walks the tree.
        // ------------------------------------------------------------------
        PointsToAnalysis pta = new PointsToAnalysis(classInfo);
        PointsToAnalysis.PtState globalState = new PointsToAnalysis.PtState();
        root.accept(pta, globalState);

        // ------------------------------------------------------------------
        // 4.  Pass 3 — Inlining + Pretty-print
        //     InliningVisitor extends PrettyPrinter; it re-runs a lightweight
        //     flow-sensitive PTA as it emits code so that pts() queries at
        //     each INLINE site use up-to-date information.
        // ------------------------------------------------------------------
        InliningVisitor inliner =
            new InliningVisitor(classInfo, pta, new PointsToAnalysis.PtState());
        String output = root.accept(inliner, null);

        System.out.println(output);
    }
}
