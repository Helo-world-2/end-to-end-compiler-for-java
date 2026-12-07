import ParseFiles.*;
import syntaxtree.*;
import visitor.*;

/**
 * P3.java  —  Main driver for Project 3
 *
 * Reads a TACoJava program from stdin, runs Conditional Constant
 * Propagation (CCP) and dead/unreachable code elimination, then
 * prints the transformed TACoJava2 program to stdout.
 *
 * Compile (from the project root, after running jjtree/javacc):
 *   javac -cp .:javacc.jar ParseFiles/TACoJavaParser.java syntaxtree/*.java visitor/*.java *.java
 *
 * Run:
 *   java P3 < input.java
 */
public class P3 {

    public static void main(String[] args) {
        try {
            // --------------------------------------------------------
            // 1. Parse the TACoJava input from stdin
            // --------------------------------------------------------
            TACoJavaParser parser = new TACoJavaParser(System.in);
            Goal root = parser.Goal();

            // --------------------------------------------------------
            // 2. Build the symbol table (first pass)
            // --------------------------------------------------------
            SymbolTable symTable = new SymbolTable();
            SymbolTableBuilder stb = new SymbolTableBuilder(symTable);
            root.accept(stb, null);

            // Optional: uncomment to debug the symbol table
            // symTable.dump();

            // --------------------------------------------------------
            // 3. Print the CCP-transformed TACoJava2 program
            //
            //    The printer internally runs CCP + reachability for
            //    each method as it visits them, so a single pass
            //    produces the final output.
            // --------------------------------------------------------
            TACoJava2Printer printer = new TACoJava2Printer(symTable);
            root.accept(printer, null);
            System.out.println(); // trailing newline

        } catch (ParseException e) {
            System.err.println("Parse error: " + e.getMessage());
            System.exit(1);
        } catch (Exception e) {
            System.err.println("Error: " + e.getMessage());
            e.printStackTrace(System.err);
            System.exit(1);
        }
    }
}
