# Read a Lean proof in the browser

Linea programs use the [surface language](language-basics.md). Lean is
the language we use to implement Linea and prove claims about it.
You can follow the next two arguments without installing anything.

## Read the result before the tactics

Open [Grade.lean](../Linea/Core/Grade.lean) and find `linear_iff`.
The surrounding namespaces give it the full name
`Linea.Core.Grade.linear_iff`.

```lean
theorem linear_iff (a b : Grade) :
    join a b ≤ one ↔ a = one ∧ b = one := by
  rw [join_le_iff]
  cases a <;> cases b <;> decide
```

The inputs `a` and `b` are usage grades for two alternatives.
`join a b` calls a function with two arguments. The colon after the
inputs starts the claim. Read `≤` as “fits the allowance”. Here zero
cannot fit one because one promises an exact use.

The double arrow `↔` means the two claims imply each other. The shared
cost fits one exactly when **both** arms spend one. The symbol `∧`
joins two obligations that must both hold. Predict what happens with
one use in the first branch and none in the other.

After `:= by`, each instruction, or **tactic**, moves the proof forward.

1. `rw` rewrites the left side using the preceding theorem. The new
   left side is `a ≤ one ∧ b ≤ one`.
2. `cases` splits a grade into zero, one and unrestricted use.
   `<;>` applies the next tactic to each resulting case.
3. `decide` checks the remaining concrete statements. In the mixed
   example both sides are false, so the equivalence holds.

## Unpack a guarantee about evaluation

Find [`Checked.preserve`](../Linea/Core/Mixed/Resources.lean). Here is its
statement without the proof.

```lean
theorem Checked.preserve (ok : load ds = true) (h : Checked ds l x A u)
    (e : Steps (program ds) x y) : Checked ds l y A u
```

Look above it for `variable` declarations. Braces such as
`{ds : Library d}` mark **implicit** inputs Lean can usually infer from
other arguments. Parentheses introduce explicit inputs, here three
named hypotheses, meaning facts the caller must supply.

| Input | What we know |
| --- | --- |
| `ok` | The declaration table loads. |
| `h` | In local context `l`, term `x` checks at type `A` with allowance `u`. Type comparison uses computation in this table. |
| `e` | A finite sequence of steps, possibly empty, leads from `x` to `y`. |

The library `ds` can contain both data and codata declarations.
`program ds` compiles their computation rules, so `e` can include
both elimination and observation steps.

Compare the conclusion with `h`. Only the term changes. The result
keeps its type and allowance. Find `abbrev Checked` above the theorem.
It specializes [`Checks`](../Linea/Core/Usage.lean) to the library’s
signature and conversion relation. The proof has three jobs because
`Checks` is a conjunction. Keep the valid context, carry typing along
the steps in that context, then carry usage along the same steps.
Loading suffices for all three.

A dot can select a field or apply a theorem to a fact. For example,
`ds.signature` calls the signature function on the library.
[`Joint`](../Linea/Core/Mixed/Joint.lean) is a structure with named fields.
For evidence `j` of that structure, `j.terminates` selects the
termination proof. In a conjunction, `h.1` selects the first fact,
and `h.2.1` selects the first fact in the remaining pair.
Here `h.1` gives validity, `h.2.1` gives typing and `h.2.2` gives usage.
The [checked prototype](https://github.com/archbung/linea-lang/issues/67#issuecomment-8223017072)
shows the names chosen for [#72](https://github.com/archbung/linea-lang/issues/72),
`h.valid`, `h.typed` and `h.usage`. Both spellings describe proofs
about the same conjunction.

## Follow an import or check a small example

The import `Linea.Core.Mixed.Charge` at the top of Resources
maps to [Linea/Core/Mixed/Charge.lean](../Linea/Core/Mixed/Charge.lean).
Search for `demand_steps` there. It proves the last part of
`Checked.preserve`. A name can be split across namespaces, so search
for the final component and look at the enclosing namespace.

Optionally save this complete example as `Read.lean` after
[setup](getting-started.md). Run `lake build` and
`lake env lean Read.lean` from the repository root. Lean checks the
proof and prints the type of the preservation theorem. The `@` exposes
the normally implicit inputs.

```lean
import Linea.Core
open Linea.Core

example (a b : Grade) :
    Grade.join a b ≤ Grade.one ↔ a = Grade.one ∧ b = Grade.one := by
  rw [Grade.join_le_iff]
  cases a <;> cases b <;> decide

#check @Mixed.Checked.preserve
```
