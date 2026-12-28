# Linea

Linea is an experimental programming language with quantitative dependent
types. Its Lean library implements scoped terms and proves substitution
laws and a rule for sharing a variable across branches. The demo checks
the sharing rule on two examples. There is no general parser or type
checker yet.

## How does a variable survive substitution?

[Term](Linea/Core/Syntax.lean) has five forms. Variables are indices,
universes carry levels, and dependent functions, lambdas and applications
carry grades. In `Term n`, an index must be smaller than `n`. The newest
binder has index zero.

Consider substituting a free variable for the parameter of a function
that returns a lambda. The free variable has index zero outside the
lambda. Inside it, the same variable needs index one.

```lean
import Linea.Core
open Linea.Core

def body : Term 2 := .lam .one (.univ 0) (.var 1)
#guard body.instantiate (.var 0) == .lam .one (.univ 0) (.var 1)
```

Returning `.var 0` inside the lambda would capture the argument.
[Subst.lift](Linea/Core/Syntax.lean) keeps the new binder and weakens
older images. [Term.subst_instantiate](Linea/Core/Substitution.lean)
shows that substitution commutes with opening a binder.

In a scope of size `d + n`, the oldest `d` slots are declarations and
the rest are locals. [Subst.ofLocals](Linea/Core/Scope.lean) takes images
for the locals and preserves each declaration by its level. Appending
a declaration moves existing declaration indices up one while local
indices stay put. A raw substitution can swap two declarations and
still satisfy composition. `Subst.Preserves` rules that swap out.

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

[Grade.join_le_iff](Linea/Core/Grade.lean) proves that a shared demand fits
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

[Tests](CoreTests.lean) cover capture, simultaneous substitution, declaration
ordering, scope extension and all 27 combinations of demands and allowance.
[CLI tests](CliTests.lean) check both output streams and exit codes.
The [audit](Audit.lean) checks the compiled library, tests and executables
for dependencies on axioms outside `propext` and `Quot.sound`.
Build first so both executable modules are available.

## License

[Apache License 2.0](LICENSE).
