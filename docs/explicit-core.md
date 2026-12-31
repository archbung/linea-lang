# Explicit Core

[All guides](README.md)

Run a fold that adds one and two. Its base is the identity on Nat and
its step composes successor with the previous function.

```sh
lake exe core check examples/add.core
lake exe core eval examples/add.core
```

The commands print `accepted` and `3`, respectively. The
[file](../examples/add.core) supplies every application grade, including
the erased motive. A smaller input is

```text
((\ (%1 x : Nat) -> x) %1 Nat.Zero) : Nat
```

Write one closed term and its expected type separated by `:`.
Use the declarations of [the prelude](standard-library.md#how-the-prelude-is-built), including
qualified names such as `Vec.Nil`. Expand signed definitions such
as foldNat yourself. There are no free locals, so the supplied local
budget is empty. The syntax has five forms.

| Form | Example |
| --- | --- |
| Bound variable or declaration | `x`, `Nat.Succ` |
| Universe with decimal level | `Type 0` |
| Dependent function type | `(forall (%0 A : Type 0) -> A)` |
| Lambda | `(\ (%w x : Nat) -> x)` |
| Application | `(Nat.Succ %1 Nat.Zero)` |

Use %0, %1 or %w at every binder and application. Compound terms
require parentheses. Names use the surface identifier syntax with
the nearest binder taking precedence in its body. Each binder needs
a name. The parser accepts the same comments as surface files.
The [printer](../Linea/Explicit.lean) numbers binders from x0 outwards
and preserves levels and grades.

Use `core check FILE [CHECK]` or `core eval FILE [CHECK [EVAL]]`.
By default both phases run to completion. An optional decimal CHECK
limits each normalization during checking. EVAL limits the final source
normalization. Supplying just CHECK leaves evaluation unlimited.
Generated dispatch takes priority. Otherwise the normalizer visits
the left and right children before β, including annotations, bodies
and erased arguments. Each contraction takes one probe and confirming
normality takes one more. The addition example needs 11 evaluator
probes. A normal input needs one. For example, the
[computed index](../examples/computed-index.core) applies the identity
256 times to zero. Try the same input with and without limits.

```sh
lake exe core eval examples/computed-index.core          # ((Refl %0 Nat) %0 Zero)
lake exe core check examples/computed-index.core 128     # checker exhausted
lake exe core eval examples/computed-index.core 1024 128 # evaluator exhausted
```

On success (exit 0), evaluation prints the decoded decimal numeral
when the result is a grade-one successor spine ending at Nat.Zero,
or the explicit normal form otherwise. Syntax and scope errors include
locations. Those errors and rejected judgments exit 1. Exit 2 reports
invalid command arguments, an input or setup failure, or inconclusive
search naming the exhausted phase. A larger bound may settle a request.

The [evaluator](../Linea/Core/TotalEvaluation.lean) requires the full accepted
judgment, including payment. Both [bad usage](../examples/bad-use.core)
and [bad typing](../examples/bad-type.core) could reduce to zero as raw
terms. Neither enters evaluation. Checking itself can run conversion.
Every returned Evaluation contains a reduction path, normality and a
check at the original expected type and allowance, also for open Lean
clients. `Checker.evaluateTotal` takes this judgment directly.
`Checker.runTotal` checks it first. By `runTotal_none_iff`, this operation
returns `none` exactly for rejection. In the [bounded evaluator](../Linea/Core/Evaluate.lean),
`Checker.evaluate` takes an accepted judgment and `none` means exhaustion.
`Checker.evaluate_eventually` gives each accepted input a bound above
which the bounded and total evaluators agree. `Evaluation.uniqueValue`
identifies the result of every path to normal form.

For a [unary Nat family](../Linea/Core/Numerals.lean) with linear successor
in the table, `Checker.NatShape.succeeds` proves that decoding a closed
request at Nat succeeds exactly when the judgment holds. `NatShape.run_iff`
identifies the numeral reached using that family's own constructor slots.
The CLI resolves Nat.Zero and Nat.Succ by name in the prelude.

[Tests](../CoreTests/Execution.lean) cover parsing, name resolution,
printing and command routing. The proofs start at scoped Core terms.
