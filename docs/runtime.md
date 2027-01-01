# Erasure and execution

[All guides](README.md) · [Glossary of terms including runtime read](glossary.md#runtime-read)

[Erasure](../Linea/Core/Erasure.lean) keeps slot numbers, grades and binders.
It replaces universes, Π types, annotations and [erased](glossary.md#erased) operands with
`univ 0`. [Dispatch](../Linea/Core/Mixed/ErasedRootBase.lean) restores the only
possible tag for erased scrutiny from the actual rule head. [Admission](glossary.md#admission)
requires a single fieldless constructor there. Live recursion retains
the original child where unrestricted elimination requires it.

Data eliminators and codata observers use [one library](../Linea/Core/Mixed/Declaration.lean).
An observer needs a live receiver. For an admitted library,
[`liveRootLift`](../Linea/Core/Mixed/ErasedRoot.lean) recovers a source
step for each live dispatch on an erased source call. The observer
selects the same `roll` or `intro` with the same argument grades.

For admitted libraries and paid terms, [Runtime.forward](../Linea/Core/Mixed/ErasedPaths.lean)
maps each source step to zero or one compatible target steps. The proof
uses the scanner even partway through a shared method group. A paid
grade-zero binder has no surviving occurrence. Under [loading](glossary.md#loading) alone,
`residual` preserves the allowance along **any finite target path** from
a paid target. Apply `Runtime.simulate` to the path in a checked
evaluation to reach the erasure of its result. [`Runtime.simulateCounted`](../Linea/Core/Mixed/ErasedPathsCounted.lean)
bounds the length of this simulation by the number of source steps.
[Neutral transport](../CoreTests/Transport.lean) shows why
source reachability cannot be recovered from erasures alone.

[Runtime.observe](../Linea/Core/Mixed/Observe.lean) takes an open term, a
strategy, a store of declaration slots and fuel. A [read](glossary.md#runtime-read) is one lookup
of an original external slot. Internal β uses substitution. Dispatch
and β have separate events in `Runtime.run`. Both machines stop at
lambdas and skip erased arguments. Strict evaluation visits ordinary
live operands and fields left to right, delaying shared methods even on
partial applications. This includes the alternatives of a multi-method
`roll`. Name evaluation demands a live operand when it is the scrutinee
of a data eliminator or the receiver of an observer. Insufficient fuel
gives `none`. A raw stop can be stuck.

[Runtime.observeTotal](../Linea/Core/Mixed/RuntimeExecution.lean) returns the same
stop and read log without a fuel argument. Supply a full open
`Checker.Judgment` and a [Closing](../Linea/Core/Mixed/RuntimeSoundness.lean).
Every store image must have its substituted type. Each image of a slot
with nonzero allowance must also satisfy demand at the empty budget.
A bare eliminator waiting for a shared method group can fail that test.
In [unpaidImage](../CoreTests/Runtime.lean), replacing a local function
by such an eliminator turns two ordinary operands into alternatives.
The closed program rechecks but both machines skip a linear slot.

`observeTotal_sound` applies to selective strict and name evaluation in
any admitted table. Its [Outcome](../Linea/Core/Mixed/RuntimeSoundness.lean)
relates the actual stop to the total source normal form after closing.

* The stopped term is already erased. Read it back through the store
  to get the erasure of a checked source reduct. That reduct can still
  reduce to the source normal form. The proof [lifts weak steps](../Linea/Core/Mixed/RuntimeTermination.lean)
  to positive source paths, except for lookups that decrease the number
  of exposed locals. Erased scrutiny may need several source steps to
  expose the proof constructor. The induction uses source accessibility
  and the remaining exposed locals. It does not reduce under lambdas.
* For a result at an installed receiver type, [`Outcome.receiver`](../Linea/Core/Mixed/RuntimeAnswers.lean)
  gives the same producer head and argument grades at the stop and
  in the source normal form. The payloads may differ.
* For an installed data family at the declared head, `Outcome.data`
  identifies the same constructor and argument grades in the actual
  stop and source answer. Fields can retain work. For a family with
  no constructor arguments (including erased parameters),
  `Outcome.nullary` gives literal agreement.
  For an installed `NatShape`, `Outcome.natural` proves strict evaluation
  returns the literal numeral reported by the checked decoder.
* [Each tick](../Linea/Core/Mixed/RuntimeCharge.lean) charges a lookup or zero.
  [The log plus residual demand](../Linea/Core/Mixed/RuntimeCost.lean) fits the
  original allowance. Use the actual stopped term before readback.
  When it admits empty demand, grade zero means no reads, one means
  exactly one, and ω permits any count. Both literal results above
  discharge that demand. `observe_subst` uses the typed substitution
  matrix to compute the new allowance, including sequential aliases.

A linear slot x holding Zero distinguishes the observations. Name
evaluation returns `Succ x` with no reads. Strict evaluation returns
`Succ Zero` with one read. Projecting through the store would hide the
difference. A returned function can also defer a lookup.

[Runtime.observeSpine](../Linea/Core/Mixed/RuntimeSpine.lean) asks for a complete
Nat by name. After a weak stop it continues inside a literal successor.
`observeSpine_sound` proves agreement with the checked numeral and exact
grade-zero and grade-one counts. This forces x in `Succ x`. For
`Succ ((λ^ω _. Zero) x)`, the name observer and strict evaluation both
return one, with zero and one reads of the unrestricted x respectively.

For arbitrary typed closing code paid on live slots, `closeNat` relates
checked Nat decoding to both complete observations after substitution. Erased
images need agree only on declarations and live locals. Pre-substitution
does not measure original lookups. Independently,
[NatShape.run_runtime_iff](../Linea/Core/Mixed/RuntimeJoin.lean) characterizes
success by the closed judgment, a source path to the numeral and
continuation with payment after **every** finite erased prefix. This
includes compatible steps inside lambdas. Parallel reduction joins the
erased paths. It need not recover a source path for a given prefix,
and it gives no bound on arbitrary reduction sequences.

## Resume a finite observation

In the [callback test](../CoreTests/Mixed/RuntimeScripts.lean), two
observations stop at exactly the same erased function. One callback
accepts `Star`. The other needs a pair containing `Star` twice. The runtime term
alone cannot tell which reply is legal.

A [script](../Linea/Core/Mixed/Scripts.lean) starts with a closed checked
state. The protocol uses the type and source normal form to read a label
and accept or reject each event. An accepted event supplies a checked
function taking the state at a live grade. The machine passes the whole
saved value to that function, including pending work.

[`execute_iff`](../Linea/Core/Mixed/Resumption.lean) relates these scripts
to selective execution. `Executes.split` lets you pause at any event
boundary and keep the actual residual. With `Executes.resume` you may
even switch strategies at the pause. The remaining labels and final
normal form agree with uninterrupted play. For an open stop,
`readback` uses the closing store to obtain a closed, typed state.
See [the results and limits](results.md#what-survives-a-pause-between-observations)
for the bisimulation guarantee.

## Compare read counts

Run `lake build CoreTests.RuntimeExecution` for the
[total API tests](../CoreTests/RuntimeExecution.lean) and their dependencies.
The [Bit examples](../CoreTests/Reads.lean)
check both the open program and each closed instance. For all four
stores, `Sample` compares a source normal form with both literal machine
results and checks zero lookups at grade zero and exactly one at grade
one. Slot 0 holds b and slot 1 holds x, even when their values coincide.

| Observation | Strict reads | Name reads |
| --- | --- | --- |
| Direct or passed choice | b x | b x |
| Bind x before choice | x b | b x |
| Return the closure, before applying it | x | none |
| Apply that closure and observe the bit | x b | b x |
| Erase b or fold zero or one over seed x | x | x |
| Visit both leaves after two mirrors | b x | b x |
| Ignore unrestricted x | x | none |
| Request an unrestricted producer twice | x | x x |

The closure row measures a prefix only. In `controls`, eagerly forcing
both arms reads x twice. In `armEntries`, caching x hides that error
from the lookup count. The marked arms still reveal both contractions.
Lookup counts alone cannot establish exclusive branch entry. Physical
ownership, disposal, cancellation, external scheduling and a backend
evaluation order remain outside the model.
