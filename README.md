# End to End Compiler for Java

A small compiler project for a subset of Java, organized as two source-to-source optimization passes. Each pass is a standalone command-line program that reads source from standard input and writes transformed source to standard output.

## Passes

| Directory | Driver | Optimization |
| --- | --- | --- |
| `conditional-constant-propagation/llm` | `P3` | Interprocedural conditional constant propagation and dead or unreachable code removal; emits TACoJava2 source. |
| `method-inlining/llm` | `P4` | Inlines eligible method calls marked with `/* INLINE */`; emits formatted source. |

The two stages use different parser grammars and are currently run independently. The repository preserves both implementations as submitted; it does not yet provide a combined driver that feeds one pass into the other.

## Build and run

Use Java 8 through 21. Run each command from its `llm` directory.

### Conditional constant propagation

```sh
cd conditional-constant-propagation/llm
javac P3.java ParseFiles/*.java syntaxtree/*.java visitor/*.java *.java
java P3 < input.java > output.java
```

### Method inlining

```sh
cd method-inlining/llm
javac P4.java ParseFiles/*.java syntaxtree/*.java visitor/*.java
java P4 < input.java > output.java
```

The inlining pass expands call sites annotated with `/* INLINE */` when its analysis determines that inlining is safe. Unsupported or ineligible calls remain ordinary calls.
