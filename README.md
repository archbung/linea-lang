# Linea

Linea is an experimental programming language with quantitative dependent
types. This first Lean library proves a rule for sharing a variable across
two branches. The demo checks that rule on two examples. There is no
general language parser or type checker yet.

## Can a choice promise to use x once?

Suppose one branch returns x. If the other branch also returns x,
either path uses x exactly once. If the other branch returns a constant,
one path uses x once and the other uses it zero times.

| First branch | Second branch | Least shared allowance |
| --- | --- | --- |
| 0 | 0 | 0 |
| 1 | 1 | 1 |
| 1 | 0 | ω |

The grades 0 and 1 are exact. Neither covers the other. Only ω permits
both, so taking the numerical maximum would give the wrong answer.
The guard is charged separately.

[Grade.join_le_iff](Linea/Core.lean) proves that a shared demand fits
a given allowance exactly when both branches fit it. This follows the
B-Elim rule in Atkey’s [Syntax and Semantics of Quantitative Type Theory](https://bentnib.org/quantitative-type-theory.pdf).

```lean
import Linea.Core
open Linea.Core

#check Grade.join_le_iff
#guard decide (Grade.join .one .one ≤ .one)
#guard !(decide (Grade.join .one .zero ≤ .one))
```

## Run and verify

Use the [pinned Lean toolchain](lean-toolchain) with Lake. Run these
commands from the repository root. The package has no external dependencies.

```sh
lake build
lake test
lake lean Audit.lean
lake exe core
lake exe cliTests
```

The demo prints `shared: true` and `missing: false`. Run
`lake exe core shared` for acceptance (exit 0) or
`lake exe core missing` for rejection (exit 1). Other arguments
give usage information (exit 2).

[Tests](CoreTests.lean) cover all 27 combinations of demands and allowance.
[CLI tests](CliTests.lean) check both output streams and exit codes.
The [audit](Audit.lean) checks the compiled library, tests and executables
for dependencies on axioms outside `propext` and `Quot.sound`.
Build first so both executable modules are available.

## License

[Apache License 2.0](LICENSE).
