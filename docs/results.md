# What Linea has established

[All guides](README.md) · [Why the proofs work](metatheory.md) · [Open questions](../ROADMAP.md)

Start with a question about [checking](#checking), [evaluation](#evaluation),
[erased execution](#erased-execution) or [programs](#programs).
Search each linked file for the last part of the name. For example,
look for `theorem complete` inside `namespace Source` for `Source.complete`.

The [static module example](modules.md) checks clients before selecting a
provider. [Regression tests](../CoreTests/Modules.lean) distinguish shared
imports from fresh results and reject an opaque observation. These are
tests of [source linking](../Linea/Modules.lean) over the fixed prelude.
The proofs below start with the generated Core terms.

## Where the guarantees begin

The **Lean proofs** below concern Core terms whose variable references
already fit their scope. A **loaded** library passes structural checks
on its declarations. **Admission** adds restrictions needed for results
like termination. A **typed** term has the stated type. A **checked**
term also satisfies its usage allowance in a valid local context.
[Joint.checked](../Linea/Core/Joint.lean) collects the guarantees for
a checked term in an admitted library.

A **Linea proof** is a program whose type states a claim. For example,
it can take an arbitrary tree and return evidence about that tree.
The [surface checker](../Linea/Surface.lean) returns a `Checked` value
with Lean evidence about the expanded Core term and type. Parsing and
expansion are exercised by [finite tests](../CoreTests/Implicit.lean).
Those comparisons leave open whether every source program expands as intended.

## Checking

### How little allowance is enough?

For a use expression with any valid budget, inference finds one that
fits every valid budget and works itself. This lets a caller infer demand
without guessing. It concerns the static cost produced by the
[scanner](../Linea/Core/Usage.lean). An exact zero and an exact one are
different promises, so their shared allowance must permit reuse.
See [Use.principal and Cost.sound](../Linea/Core/Demand.lean).
Runtime reads need a separate argument below.

### Can the checker always decide?

[Checker.check and Checker.equal](../Linea/Core/Decision.lean) give total
yes or no answers for scoped Core. The first decides admission, context
validity, typing and usage together. The second checks both terms at a
common type and compares them by computation, without a usage test.
This gives an independent way to check an expansion. Surface search has
a step limit. Running out leaves the answer unknown.

### Can later declarations change an old comparison?

[Extension.conservative](../Linea/Core/Extension.lean) lets us reuse a
conversion result when the old library loads and the enlarged one is
admitted. Two old terms are equal by computation after embedding exactly
when they were equal before. Both ends must come from the old scope.
A term using a new eliminator can compute to an old value.

### Can a program produce a value of any requested type?

[GraphReal.noBottom](../Linea/Core/Semantics/Declarations.lean) rules out
a closed, typed function that takes any type in one universe and returns
a member of it. Such a function could even fill an empty type. This
consistency result holds for each universe and grade under admission.
An open term can still assume an impossible input.

## Evaluation

### Does a step invalidate the check?

The Lean theorem [Checks.preserve](../Linea/Core/Preservation.lean) keeps the expected type
and original budget along any finite sequence of Core steps in a loaded
library. You can keep using a partly evaluated result in its old context.
The theorem assumes a finite path. [Termination](#does-evaluation-end)
requires a separate argument.

### Can evaluation order change the answer?

[Confluence](../Linea/Core/Confluence.lean) says that two finite paths
from one term in a loaded library can continue to a common term. Thus
two fully reduced answers must agree, which makes comparison reliable.
Even untyped terms have this joining property. They can still fail to finish.

### Does evaluation end?

[Library.normalizeBoth](../Linea/Core/Normalization.lean) proves that
every reduction sequence ends for a typed term and its type in a valid
context over an admitted library. Even steps inside functions count.
This supports total type comparison without a usage or closedness
requirement. It gives no fixed time limit.

### Will I get a constructor?

[Library.closedData](../Linea/Core/TotalEvaluation.lean) gives a unique
fully reduced constructor value for a closed term typed at an applied
family in an admitted library. A caller can inspect which constructor
was returned. An open term can instead wait for an unknown input.

## Erased execution

### Can execution skip erased work?

[Runtime.simulateCounted](../Linea/Core/Joint.lean) maps a path of
`k` source contractions to at most `k` erased contractions, assuming
admission and demand covered by the supplied budget. A step in a type
may disappear entirely. This bounds the simulated path, not wall time
or every possible execution.

### When is a linear input read?

[Runtime.observeTotal_sound](../Linea/Core/RuntimeExecution.lean) and
[Outcome](../Linea/Core/RuntimeSoundness.lean) account for reads **plus
remaining demand**. Start with a checked term in an admitted library.
Each store entry must have its type after substitution. Entries for
nonzero allowances must also pass the usage check with an empty budget.

For the name and strict strategies, reads plus remaining demand fit the
original budget. If the actual stopped term passes the static demand
check at the empty budget, the log records exactly one read per linear
slot. A weak stop can still leave work inside a constructor. Forcing both
branches is excluded because they share a budget. See [runtime](runtime.md).

## Programs

### Which console traces are possible?

For the [console runner](console.md), consider a checked closed start
and transition in one admitted library with a validated protocol.
[Program.progress](../Linea/Console/Machine.lean) says every checked
state at the same small type yields a decodable result or request,
and every legal reply to that request gives a checked application of
the actual callback. The argument uses constructor inversion, including
the callback's usage allowance, in [coverage](../Linea/Console/Progress.lean).
[decode_encoded](../Linea/Console/Protocol.lean) recovers the stop,
including its payload and continuation. [pack_bits and bits_pack](../Linea/Console/Codec.lean)
prove the two byte round trips.

[extend_layout](../Linea/Console/Load.lean) preserves family and
constructor levels and field grades when growing the table and appending
declarations. The loader also checks names against expected prefix
levels and validates layouts and constructor types in the final admitted
table. The source of that prefix and the mapping of operations to host
meanings are trusted. This result assumes a table extension of the
stated form. It does not verify parsing or name resolution.

[Program.script_iff](../Linea/Console/Machine.lean) characterizes
successful finite prefixes in both directions. The reference
`Program.History` uses Core reductions to normal constructor forms,
matching replies and reduction of the resumed state. The end can be
a pending read, a pending write of a particular byte or a return.
A wrong write can invalidate a history even when the outcome agrees.

Under the one-step hypotheses in [Program.Equations](../Linea/Console/Examples.lean),
`echo`, `empty`, `pending`, `errors` and `copyUntilEOF` derive the
corresponding script results. Copy allows any finite byte list with
successful acknowledgements followed by EOF. The [echo](../examples/console/echo.linea)
and [copy](../examples/console/copy.linea) files separately check the
transition equations by Linea conversion. There is no Lean proof
connecting those source files to the hypotheses. [Handler laws](../examples/console/handlers.linea)
are also Linea proofs. [Process tests](../scripts/test_console.py)
and [provider tests](../CliTests.lean) exercise the executable.
Serialization, actual stream behavior, lack of replay and the mapping
of exceptions to replies remain host responsibilities. No theorem
asserts eventual response, bounded space or exclusive host custody.

### Choice

[The Linea proof `same`](../examples/choice.linea) lets a caller use
either `direct` or `late` to apply two linear bit functions to a data bit
`x` in the order chosen by a second bit `b`. It proves equality of the
results for every input by splitting on `b`. [Tests.Choice.beyondConversion](../CoreTests/Choice.lean)
proves in Lean that the corresponding open Core terms at the specified
slots are distinct by computation under loading. The source comparison
in `checks` ties this example to those terms. [Compare the two cases](standard-library.md#prove-two-linear-programs-equal)
with `passed`, which agrees with `direct` even by open computation.

### Mirror

[The Linea proof `involution`](../examples/mirror.linea) says a tree
at any given index can be recovered by mirroring twice. This is a
round-trip guarantee. It leaves open whether children were exchanged.
Check the fork equation in the same file and the
[open proof and budget checks](../CoreTests/Mirror.lean). [Trace the two swaps](standard-library.md#return-a-mirrored-tree-with-a-proof)
and see [why the identity fails](../CoreTests/Cases.lean) when asked
to satisfy that equation on arbitrary children.

### Stable sorting

[The Linea proof `sortStable`](../examples/stability.linea) uses
[sortBits](../examples/sort.linea) and shows that each bit key keeps
its payload sequence for an arbitrary input vector. Ties retain their order.
This alone allows the identity function. The Lean theorem
[Source.complete](../CoreTests/SortingIntegration.lean) includes ordering
and permutation for every finite list encoded with literal Boolean keys
in the tested table. Payloads can be open given a valid context, a small
payload type and typing and usage evidence for each input payload.
[CLI replay](../CliTests.lean) checks one concrete tied sort.
[Compare the tied outputs](standard-library.md#prove-stability-for-an-unknown-vector)
and [follow the Lean computation proof](standard-library.md#relate-finite-encodings-to-core-reductions).
The proof for arbitrary vectors takes the whole vector as an input.
The Lean computation proof builds the vector from the given list.
