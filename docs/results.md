# What Linea has established

[All guides](README.md) · [Why the proofs work](metatheory.md) · [Open questions](../ROADMAP.md)

Start with a question about [checking](#checking), [evaluation](#evaluation),
[erased execution](#erased-execution) or [programs](#programs).
Search each linked file for the last part of the name. For example,
look for `theorem complete` inside `namespace Source` for `Source.complete`.

The [static module proofs](modules.md#what-the-resolver-proves) cover
provider selection, origin sharing, fresh applications and exact use
of live linear parameters. See [Link](../Linea/Modules/Link.lean) for
the statements. [Examples](../CoreTests/Modules.lean) also test source
qualification and linking through a diamond. The Core theorems below
start with the generated terms.

[Module declaration tests](../CoreTests/Modules.lean) exercise shared
and distinct data origins, signature imports and hidden constructors
and eliminators. [The token program](modules.md#declare-data-across-files)
checks both file orders. Admission applies to the assembled table.
[Polymorphic module tests](../CoreTests/ModuleLevels.lean) check
level applications across imports. These tests leave general hiding
and table embedding proofs open.

The [prelude](standard-library.md#how-the-prelude-is-built) exercises
the same module checker without an existing library. The
[interface test](../CoreTests/Prelude.lean) compares the ordered slots
with 55 independently written types at level zero.
[Default-level tests](../CoreTests/DefaultLevels.lean) compare the terms
and types before reduction for omitted and explicit zeros and reject a
partial level tuple. They also distinguish an independent pair from a
dependent pair with a constant second type. Opening arbitrary modules
can change name resolution.

## Where the guarantees begin

The **Lean proofs** below concern Core terms whose variable references
already fit their scope. A **loaded** library passes structural checks
on its declarations. **Admission** adds restrictions needed for results
like termination. A **typed** term has the stated type. A **checked**
term also satisfies its usage allowance in a valid local context.
[Joint.checked](../Linea/Core/Mixed/Joint.lean) collects the guarantees for
a checked term in an admitted library. [Joint.subst](../Linea/Core/Mixed/Joint.lean)
transports the whole result through typed substitution with a usage
matrix. If several images use one slot, their costs add. The same
[library](../Linea/Core/Public.lean) supplies the declaration types,
admission decision and compiled program to checking, certificate replay,
evaluation and execution. [Explicit applications](../CoreTests/ExplicitLibrary.lean)
exercise both producer forms, a forbidden receiver grade, the wrong
application grade and exhaustion of either search.

A **Linea proof** is a program whose type states a claim. For example,
it can take an arbitrary tree and return evidence about that tree.
The [surface checker](../Linea/Surface/Elaboration.lean) returns a `Checked` value
with Lean evidence about the expanded Core term and type. Parsing and
expansion are exercised by [finite tests](../CoreTests/Implicit.lean).
Those comparisons leave open whether every source program expands as intended.

## Checking

### What does the direct row preserve?

[Row.labels_map and DataRow.toResponse_subst](../Linea/Core/Row.lean)
show that scope changes preserve slot roles and grades, and that
embedding a direct row commutes with simultaneous substitution.
ResponseRow.toData_iff characterizes successful decoding exactly.
A single reply binder rules out a direct data interpretation.

[RowReference](../CoreTests/RowReference.lean) proves both inverse laws
for the raw data grammar. Its recursive_direct, ctor_direct and method_direct
compare recursion detection and generated types by induction on the
spine, for arbitrary heads and substitutions where applicable. They
share the existing index application, term and grade operations.
[RowLibrary](../CoreTests/RowLibrary.lean) lifts both inverse laws to
whole ordered tables. [RowTraversal](../CoreTests/RowTraversal.lean)
identifies specialization and context growth with the common row map.

For any raw table, including one that fails to load, the following
Lean comparisons use the data equations from
[the original revision](https://github.com/archbung/linea-lang/tree/d28dfcdd4e6e2e70615a4a3aa118fa754089351bfbcb846dd9585b35280eec19/Linea/Core).

* [RowTable](../CoreTests/RowTable.lean) compares entries, allocation,
  names, signatures including choice groups, loading and admission.
  It shares the parameter, index, motive, result, mode and literal operations.
* [RowDispatch](../CoreTests/RowDispatch.lean) compares the first matching
  rule and constructor, supplied arguments, open steps and erased roots,
  including failure. It shares spine operations, substitution and erasure.
* [RowDecision](../CoreTests/RowDecision.lean) lifts step agreement through
  compatible reduction and conversion. Its checking and equality theorems
  characterize acceptance by the total checker with the reference
  signature, admission and conversion. The typing and usage rules are
  unchanged. These results say nothing about how much fuel a bounded
  checker needs.

[Mutation tests](../CoreTests/RowMutations.lean) replace an erased child
by an ordinary field. The constructor type stays equal, but the method
loses its induction hypothesis and the table fails admission. Neither
the comparisons nor the tests establish typing or productivity for
response descriptions.

### What does a mixed table check?

[Mixed.load](../Linea/Core/Mixed/Validation.lean) checks ordered allocation,
literal sorting and receiver formation. Admission adds the original
data checks. [Allocation](../Linea/Core/Mixed/Allocation.lean) proves
unique_role, covers_role and prefix_order for allocated tables.
[Demand resolution](../Linea/Core/Mixed/Dependencies.lean) shows that
both resolved blocks precede the receiver. [Marking](../Linea/Core/Mixed/Mark.lean)
proves mark_grades, aligned_marks and aligned_length. Both instances
must supply a marked view of every row.

For any list of data instances, including malformed tables, entries_data,
resolveName_data, signature_data, load_data and admit_data recover
the existing decisions and choice groups. The [indexed](../CoreTests/Mixed/Indexed.lean)
and [mixed-level](../CoreTests/Mixed/Layers.lean) examples check
specific signatures, index mismatches, missing modes and dependency
violations. The [declaration guide](declarations.md#how-are-mixed-declaration-slots-checked)
explains the boundary. Loading suffices for
[finite type preservation](#does-a-mixed-reduction-preserve-its-type).
Admission supplies [strong normalization](#do-typed-mixed-terms-normalize).

### Does every loaded table generate actions?

[compile_total](../Linea/Core/Mixed/Total.lean) proves that compilation
succeeds for every loaded library. The earlier instances supply a
linear eliminator and a marked view of every constructor. The equal
constructor counts let the generator consume both lists together.
[compile_data](../Linea/Core/Mixed/Compile.lean) and
[step_dataProgram](../Linea/Core/Mixed/Data.lean) recover data dispatch,
including failed matches, without assuming loading.

[action_subst and action_rename](../Linea/Core/Mixed/ActionSubst.lean)
commute generation with open substitutions and renamings fixing the
declaration slots. The proof lifts the substitution once per request
or reply, and separately once per stored field. It also covers failed
generation. [Pair](../CoreTests/Mixed/PairAction.lean) checks coincident
carriers, and [the indexed case](../CoreTests/Mixed/IndexedAction.lean)
tracks the actual reply. See also
[typing](#does-a-mixed-reduction-preserve-its-type),
[scanner budgets](#how-much-can-an-observation-use) and
[graph actions](#what-do-the-mixed-operations-denote) for these terms.

### What can an open observation reduce to?

[observe_roll_loaded and observe_intro_loaded](../Linea/Core/Mixed/Reach.lean)
apply at the actual keys of a loaded declaration, for a method in its
ordered list, a declared specialization for intro and matching argument
grades. They derive successful lookup. The roll equation returns the
selected argument literally. Intro fills the [generated template](../Linea/Core/Mixed/Compile.lean)
from its own spine. [step_subst](../Linea/Core/Mixed/Reduction.lean)
preserves a successful step through substitutions fixing declarations.
A substitution can enable a new match.

[compiled_separated](../Linea/Core/Mixed/Separation.lean) uses unique roles
to show that no producer can also dispatch. This keeps both spines
intact under parallel reduction before the root contracts. The
[diamond proof](../Linea/Core/Mixed/Joining.lean) joins discarded as well
as retained arguments. [join_loaded](../Linea/Core/Mixed/Integration.lean)
gives a common reduct for arbitrary convertible open terms. Conv.apps_inj
requires two rigid heads, each with no code at its key.

[prefix_conservative](../Linea/Core/Mixed/Prefix.lean) assumes a loaded
prefix and an admitted extension. Recompiling the earlier blocks
relocates their code without changing their instance choices. New heads
occupy fresh slots. Reflecting both paths to a common reduct gives
conversion in the original prefix. [Tests](../CoreTests/Mixed/PairSteps.lean)
exercise an actual extension, incorrect grades and cross-owner calls.
These are raw reduction theorems. They make no typing, normalization,
semantic or usage assumptions.

### How much can an observation use?

[map_demand](../Linea/Core/Mixed/MapDemand.lean) constructs a payable
map for every method and introduction in a loaded table. Its callback
is reusable and its input linear. Each request and reply is checked
under its own binder before the surrounding cost scales its captures.
[applyTemplate_demand](../Linea/Core/Mixed/MapDemand.lean) allows the
callback and input to share variables. Their costs combine as ω·a + u.
The erased successor index adds no second charge for a live reply.

[roll_payment and roll_partial](../Linea/Core/Mixed/ChoiceSpines.lean)
use the allocated scanner groups. A roll with several methods pays
each alternative at the same allowance. A partial group cannot escape
in a live position. A single method uses ordinary linear application.
[Simultaneous fields](../Linea/Core/Mixed/MapDemandRows.lean) add costs
instead. [The scanner tests](../CoreTests/Mixed/Demand.lean) use the
same variable in both positions to expose the difference.

[introContract_demand](../Linea/Core/Mixed/ChoiceContract.lean) pays
the generated result from the introduction's incoming allowance.
[Mixed.charge](../Linea/Core/Mixed/Charge.lean) covers data elimination
and both observation rules. Under a surrounding application the proof
tracks pending choices as well as the cost already incurred.
[Checked.preserve](../Linea/Core/Mixed/Resources.lean) keeps the same
type and allowance along every finite compatible path in a loaded table.

For [Checked.subst](../Linea/Core/Mixed/Resources.lean), every local
image needs its substituted type. Only live images must pay. The matrix
adds costs when images alias. In the [examples](../CoreTests/Mixed/Resources.lean)
two simultaneous fields need both uses. When the same alias appears
across roll alternatives, rescanning can certify a smaller allowance
than the transported one. Erased execution remains separate.

### What do the mixed operations denote?

[Graph.all_locals](../Linea/Core/Mixed/Graph.lean) proves equality of
denotations for convertible terms over a loaded mixed table. The
caller supplies graphs at family and receiver type slots. All local
graphs are arbitrary, even empty or partial. The other global slots
are [generated together](../Linea/Core/Mixed/GraphOperations.lean).
Each finite approximation interprets introductions using the compiled
arms and the previous approximation. Continuity gives the
[fixed point equation](../Linea/Core/Mixed/GraphFix.lean).

[observe_roll](../Linea/Core/Mixed/GraphObservation.lean) projects
the selected graph unchanged. Rebuilding a stored function could
lose a token even if all its applications agree.
[observe_action](../Linea/Core/Mixed/GraphObservation.lean) gives
the [generated map](../Linea/Core/Mixed/MapGraphAction.lean) on the
producer's actual offer. [emitted_tag](../Linea/Core/Mixed/MapGraphRows.lean)
recovers the target constructor and marked row at the source tag.
[Examples](../CoreTests/Mixed/MapGraph.lean) distinguish empty, indexed
and marked inputs.

[Graph.open_term](../Linea/Core/Mixed/GraphPrefix.lean) preserves the
denotation of an earlier term when both tables load, the supplied type
codes agree on old type slots and the locals agree. Admission gives
a [realizing valuation](#do-admitted-mixed-tables-have-a-model).

### Does a mixed reduction preserve its type?

[Mixed.preserve](../Linea/Core/Mixed/Preservation.lean) applies to
any finite reduction path over a loaded table in a valid local
telescope. The source must have its type under the table's own
conversion. No payment or normalization premise is needed. This
includes reductions under binders and in erased arguments.

[Inversion](../Linea/Core/Mixed/Static.lean) recovers the principal
spines through casts. [Receiver.inject](../Linea/Core/Mixed/ReceiverInject.lean)
recovers agreement of their parameters and optional index. The roll
case [selects a stored result](../Linea/Core/Mixed/ObserveTypedRoll.lean).
The [intro case](../Linea/Core/Mixed/ObserveTyped.lean) types the
[generated action](../Linea/Core/Mixed/ActionTyped.lean) at the producer's
arguments, then converts to the observer's result. In the
[row proof](../Linea/Core/Mixed/RowTyped.lean), source and target
substitutions agree on ordinary fields. Marked fields may differ.
The [dependent motive](../Linea/Core/Mixed/LayerTypedMotive.lean)
reduces by β at the actual selector. [Data dispatch](../Linea/Core/Mixed/DataTyped.lean)
uses the same mixed conversion.

[Examples](../CoreTests/Mixed/Preservation.lean) include a mixed-level
reduct that literal inference cannot type, a free indexed request,
a visible step with coincident carriers and a typed observation that
fails a linear budget. See [mixed decisions](#what-can-the-mixed-checker-decide).

### Do admitted mixed tables have a model?

[Real.real](../Linea/Core/Mixed/Real.lean) derives membership for every
declaration from admission. The [dependency bound](../Linea/Core/Mixed/ArmScope.lean)
allows an introduction to mention its own callback. It excludes later
slots, so the [global operations](../Linea/Core/Mixed/RealStable.lean)
agree on earlier declarations while type codes are assigned in order.

[The receiver code](../Linea/Core/Mixed/Cuts.lean) tests the same stored
answers at every finite depth. Membership in the limit is equivalent
to passing all the tests at the current index. The receiver stays at
its declared universe because the tests quantify over observations
without storing a seed type. For an [introduction](../Linea/Core/Mixed/RealOpsIntro.lean)
each recursive callback needs the previous depth. Roll projects the
stored answer exactly. [Examples](../CoreTests/Mixed/Real.lean) use
states at two levels for one level-zero receiver and a continuation
carrying a token that function reconstruction would lose.

[Real.sound and Real.noBottom](../Linea/Core/Mixed/Real.lean) give
open semantic soundness under a realizing environment and exclude a
closed term of type `(%q A : Type i) -> A` at every grade and level.
Neither result requires payment or normalization.

### What must a successor callback establish?

[Marked.observeIntroAt](../Linea/Core/Mixed/Marked.lean) uses a loaded
method, matching spines and a computable offer. At each computable
index the callback may land in a separate candidate X. Only marked
positions consult X. An [example with identical carrier syntax](../CoreTests/Mixed/MarkedDirect.lean)
accepts the generated action at the normalization candidate and rejects
the corresponding requirement at a stronger candidate. This tests
the predicates without asserting that the example callback is typed.

[Ordinary](../Linea/Core/Mixed/MarkedBase.lean) supplies the local
formation, function and conversion laws. [ResultForm](../Linea/Core/Mixed/MarkedResult.lean)
requires both specializations to be formed, including the
[data interpretation](../Linea/Core/Mixed/MarkLayerBase.lean) at a
layer. Every reachable constructor must pass the field and result
tests. The proof normalizes the erased motive and method arguments,
uses a fresh reply under binders and expands β for actual replies.
[Layer tests](../CoreTests/Mixed/MarkedLayers.lean) distinguish a
neutral input from a visible response. The [Pair example](../CoreTests/Mixed/MarkedAction.lean)
applies the emitted layer action to both inputs under a
[concrete interpretation](../CoreTests/Mixed/MarkedModel.lean).

[The result laws](../Linea/Core/Mixed/MarkedLaws.lean) give candidate
closure, recovery in both directions at full membership and
commutation with countable nonempty intersections at fixed syntax.
The [normalization proof](#do-typed-mixed-terms-normalize) supplies the
receiver interpretation and the ordinary laws for admitted tables.

### Which observations survive erasure?

For an admitted table, [forwardRoot and liveRootLift](../Linea/Core/Mixed/ErasedRoot.lean)
commute successful source dispatch with erasure and recover a source
step for every live root on an erased source. The same observation
and arm match even when the arguments at grade zero differ.
[Singleton reconstruction](../Linea/Core/Mixed/ErasedRootBase.lean)
applies only to erased data scrutiny. In that case runtime dispatch
can succeed before the source proof exposes its constructor.

[Residual payment](../Linea/Core/Mixed/ErasedPaths.lean) requires
loading and an incoming allowance. With admission and source payment,
[simulateCounted](../Linea/Core/Mixed/ErasedPathsCounted.lean) gives
an erased path of at most the source length. A step inside an erased
argument can disappear. [Confluence](../Linea/Core/Mixed/ErasedJoin.lean)
joins arbitrary runtime paths from the same erasure in an admitted
table without requiring payment.

[Controls](../CoreTests/Mixed/Erased.lean) distinguish two seed levels
even at identical raw inputs, follow a live reply and reject cross-owner
matches. Execution strategies and read bounds remain separate.

### What survives a pause between observations?

A read can be deferred. Forcing two alternatives that capture the same
linear input could read it twice. [Selective execution](../Linea/Core/Mixed/Observe.lean)
waits for a choice. On a loaded table with a paid store and initial demand,
[observe_budget](../Linea/Core/Mixed/RuntimeCost.lean) bounds reads plus
the demand of the actual stop for both name and strict evaluation.
Exact reads require an empty residual payment. Simultaneous fields add.

Given a checked term and typed closing store,
[observeTotal_sound](../Linea/Core/Mixed/RuntimeExecution.lean) returns
[one outcome](../Linea/Core/Mixed/RuntimeSoundness.lean) including a checked
source reduct whose erasure is the projected stop. [Receiver agreement](../Linea/Core/Mixed/RuntimeAnswers.lean)
identifies the producer without requiring normal payloads.

A [script](../Linea/Core/Mixed/Scripts.lean) starts at a closed checked term.
The protocol reads a label from its type and normal form. For each event
it supplies a checked function using the current term at a live grade or
rejects the event. Two [identical erased callbacks](../CoreTests/Mixed/RuntimeScripts.lean)
can require different replies. The saved type distinguishes them.

`Cursor.play_append` splits at any finite prefix.
[Execution and resumption](../Linea/Core/Mixed/Resumption.lean) use the typed
representative at each pause. `execute_iff` relates successful play to
a weak run at each step. `Executes.resume` even permits switching
between the two selective strategies. `Bisimulation.agree` gives matching rejection
or equal label sequences with related residuals for every finite script
when the relation holds on the initial normal forms and preserves labels
and steps. This does not establish equality in Core or host custody.
[Machine tests](../CoreTests/Mixed/Runtime.lean) compare the two strategies
with eager selection and exercise a saved continuation.

### Do typed mixed terms normalize?

[Mixed.normalizeBoth](../Linea/Core/Mixed/Normalization.lean) proves
strong normalization of **both the term and its given type** in an
admitted mixed table, for any valid local telescope and static typing
derivation. It covers every compatible reduction, including under
binders and inside erased arguments. No payment, closedness or supplied
interpretation is required.

[The receiver predicate](../Linea/Core/Mixed/NormCut.lean) tests the
term at every finite observation depth. Depth zero already requires
strong normalization. The next depth checks every observation that
can fire after local renaming and reduction. Intersecting the tests
gives the fixed point. [Uniqueness](../Linea/Core/Mixed/NormCoverCuts.lean)
compares the tests at the same arguments using agreement on the
ordinary domains. Recursive positions need only the preceding depth.

For [intro](../Linea/Core/Mixed/NormOpsDepth.lean), the state must be
fully computable. The callback only has to pass the preceding depth
at the successor index. The [generated map](../Linea/Core/Mixed/NormOpsAction.lean)
then gives the next test. Roll returns the selected answer directly.
[Declaration order](../Linea/Core/Mixed/NormDeclarations.lean) supplies
the ordinary interpretations and the computability of each generated
slot. The [fundamental theorem](../Linea/Core/Mixed/NormGraph.lean)
applies these results to open terms.

[Examples](../CoreTests/Mixed/Normalization.lean) exercise an
observation that fails its live budget, a reduction in its given
type, an indexed request and a state above the receiver universe.

### What can the mixed checker decide?

For an admitted table and valid locals,
[inferTotal](../Linea/Core/Mixed/Checker.lean) infers a type or rules
out every typing. [check and equal](../Linea/Core/Mixed/Decision.lean)
decide the full judgments, including admission and context validity.
Checking enforces the caller's budget. Equality requires both terms
at the proposed type and uses static conversion, independently of
payment. Acceptance coincides with the existence of a replayable
[certificate](../Linea/Core/Mixed/Certificate.lean). The bounded
variants can exhaust their search before deciding.

[Checker.tryCheckWithAdmission_eq](../Linea/Core/Mixed/Checker.lean)
proves that [reusing the admission decision](checking.md#how-do-i-check-a-term-without-a-plan)
for the same table preserves the entire bounded result at every fuel
limit, including exhaustion. This permits one decision per table while
each request still needs its own typing and usage checks.

[runTotal](../Linea/Core/Mixed/TotalEvaluation.lean) succeeds exactly
on checked inputs. The result is unique, retains the allowance and
preserves the denotation. For closed terms, static typing alone on
an admitted table suffices for `closedData` and `closedReceiver`.
The [canonical forms](../Linea/Core/Mixed/Canonical.lean) at those
types are complete constructors and complete producers respectively.
For a typed closed call with its full observer prefix, `closedObservation`
exposes a producer, takes the generated step and reaches the unique
normal result. A method can return a function.

[Console tests](../CoreTests/Mixed/Decisions.lean) distinguish a
stored answer from a generated callback, reject a malformed erased
argument even when its raw reduction succeeds, and separate budget
failure from exhausted search.

### Do mixed schemes preserve the selected operation?

[Spec.Plan.instantiate](../Linea/Core/Mixed/SpecPlan.lean) takes a
successful symbolic check and **any** assignment of natural levels.
It proves admission and checks every emitted definition, including
unused ones. `Plan.certify` also relates the specialized operation
table to the successful compilation of the selected template.

Resolve equalities before allocating slots. Each branch has its own
layout. [Validation](../Linea/Core/Mixed/SpecValidation.lean) reserves
numeric label zero for the constant zero in generated terms. It checks
separation of the remaining instances and seed levels, sorting and
smallness. Symbolic comparisons can be incomplete. Failure to prove
a separation can reject a layout.

For [bindings supplied by the layout](../Linea/Core/Mixed/SpecAlias.lean),
two slots coincide exactly when the evaluated owner and operation
agree. This includes the constructor or method ordinal, eliminator
mode or introduction level. [Reading through an alias](../Linea/Core/Mixed/SpecDispatch.lean)
preserves the type, choice group, dispatch rule and selected arm.
[Open reduction](../Linea/Core/Mixed/SpecReduction.lean) transports
the actual generated body, conversion and successful roots. A live
match retains the selected arm after erasure. [Scanning](../Linea/Core/Mixed/SpecSigLayout.lean)
keeps its original demand.

[Two seed requests](../CoreTests/Mixed/Schemes.lean) exercise both
layouts and a wrong owner. [The Console map](../CoreTests/Mixed/SchemeMap.lean)
uses an eliminator at the destination level even when the source is
smaller. The guarantee starts at the resolved plan. Completeness of
the frontend's request list and translation of source names remain
outside it.

### What does checking a universe scheme establish?

[Spec.Plan.instantiate](../Linea/Core/Mixed/SpecPlan.lean) takes a successful
symbolic check and **any** assignment. The emitted table passes Core
admission and every emitted definition satisfies `Checker.Judgment`,
including its usage check. The proof needs no successful concrete recheck.
Each split records equality on one path and inequality on the other.
The checker can use an inequality to distinguish two eliminators at
the same grade. When checking constructor levels, it can extend a
maximum containing one side of an equation with the other side.
[Equalities.equal_sound](../Linea/Core/LevelFacts.lean) proves that
a successful comparison holds for every assignment following that path.
For example, under `v = r`, a leaf requiring `max u v ≠ max u r` has no
such assignment. Only a proved contradiction permits ignoring a failed
leaf. The bounded search can miss consequences of equations, including
under successor. No rule lifts a type to a higher universe. The [admission proof](../Linea/Core/Scheme.lean) checks the
generated rows and constructor bodies, including their original bounds.

For a list of resolved requests,
[Choice.alias_iff](../Linea/Core/Resolve.lean) identifies two positions
exactly when the declaration identifiers and **all** evaluated arguments
match. On the data fragment, [Specialize.subst](../Linea/Core/Specialize.lean)
preserves binding, [Specialize.conv](../Linea/Core/SpecializeReduction.lean)
transports open conversion paths, including generated computation, and
[Specialize.scan](../Linea/Core/Template.lean) preserves demand. These
hold even for noninjective maps on universe labels.
[Spec.data_conv_map](../Linea/Core/Mixed/SpecReduction.lean) transports
raw data conversion even for an unadmitted table. A general mixed layout
needs the [instance and seed checks](#do-mixed-schemes-preserve-the-selected-operation).

The proof starts at resolved requests and symbolic layouts. It does not
certify that a source translator chose the intended layout or body.
In the [source allocator](../Linea/Surface/Bindings.lean), `classes_correct`
preserves the values of level expressions in the chosen branch.
`same_owner` proves that a match preserves declaration identity and the
whole evaluated tuple. `ground` proves the converse too for closed requests.
Each [accepted scheme](../Linea/Surface/Universes.lean) carries the
all-assignment proof for its plan. The correspondence between these plans
and elaborating a concrete client is covered by
[example tests](../CoreTests/Universes.lean).

For [codata](codata.md), the frontend checks the declaration
with an independent state level even if no client calls `intro`.
[Level tests](../CoreTests/CodataLevels.lean) exercise this check.
[Observation tests](../CoreTests/Codata.lean) distinguish returning
an open function unchanged from wrapping it in another lambda. These
tests cover the translation from source syntax. The Core theorems above
start with the translated declarations.

The [tests](../CoreTests/Schemes.lean) swap two reusable arguments and
observe a different answer although both versions check. Symbolic
definition inference requires visible function types and compares types
by level equality and bounded beta reduction. Failure to find a common
reduct leaves conversion open. The concrete Core decision is unchanged.

### When are two universe levels equal?

In the [level algebra](../Linea/Core/Levels.lean), `Level.equal_iff`
proves that comparison succeeds exactly when two expressions evaluate
to the same natural number under every assignment to their parameters.
`Level.le_iff` gives the corresponding bound test. `Level.eval_subst`
commutes evaluation with simultaneous substitution. `Level.equal_subst`
allows the same replacement in both sides of an established equality.

The procedure records the value at all zeros and the largest number
of successors above each parameter. It distinguishes absence from a
parameter occurring with no successors. For example, max(u, 4) and 4
agree at every u through four. Raising u to five separates them.
In general, raising one parameter above the right side's constant
exposes any violation of its offset bound. The proof in the other
direction shows that the constant and the shifted parameters cover
every possible contribution to the maximum.

These [Lean tests](../CoreTests/Levels.lean) include a substitution
that identifies two distinct parameters. The comparison takes both
expressions as input. Solving for unknown levels and checking a whole
polymorphic declaration are separate problems. Core terms still have
numeric universes.

### Can a fold return at a different universe level?

Yes. Each [Core eliminator](declarations.md) has its own result level.
For an admitted library, [the mode check](../Linea/Core/Mixed/Validation.lean)
ensures uniqueness by scrutiny grade and resolved level within a family.
The [computability proof](../Linea/Core/Mixed/NormElim.lean)
uses `motiveEq` and `motiveResult` at the selected level while keeping
membership in the original family. [GraphAction.realize](../Linea/Core/Semantics/Elimination.lean)
still requires sortedness and smallness of the original constructor
fields. Neither argument requires an order between the two levels.
The [tests](../CoreTests/MotiveLevels.lean) exercise admitted libraries,
usage rejection, actual results and erased recursive dispatch.

### How little allowance is enough?

For a use expression with any valid budget, inference finds one that
fits every valid budget and works itself. This lets a caller infer demand
without guessing. It concerns the static cost produced by the
[scanner](../Linea/Core/Usage.lean). An exact zero and an exact one are
different promises, so their shared allowance must permit reuse.
See [Use.principal and Cost.sound](../Linea/Core/Demand.lean).
Runtime reads need a separate argument below.

### Can the checker always decide?

[Checker.check and Checker.equal](../Linea/Core/Mixed/Decision.lean) give total
yes or no answers for scoped Core. The first decides admission, context
validity, typing and usage together. The second checks both terms at a
common type and compares them by computation, without a usage test.
This gives an independent way to check an expansion. Surface search has
a step limit. Running out leaves the answer unknown.

### Can later declarations change an old comparison?

[Mixed.prefix_conservative](../Linea/Core/Mixed/Prefix.lean) lets us reuse a
conversion result when the old library loads and the enlarged one is
admitted. Two old terms are equal by computation after embedding exactly
when they were equal before. Both ends must come from the old scope.
A term using a new eliminator can compute to an old value.

With both tables loaded, [prefix_old_path](../Linea/Core/Mixed/PrefixNormal.lean)
reflects paths from old terms, including normality and strong normalization.
[Typed.extend](../Linea/Core/Mixed/ExtendTyping.lean) transports typing
and `valid_extend` transports valid locals.
[Real.realizedExtension](../Linea/Core/Mixed/RealPrefix.lean) preserves
the actual interpretation on admitted extensions. The proof compares
the codes at equal depths, then uses stability of the old prefix for the
remaining passes. It works for open terms and arbitrary local values.

### Can a program produce a value of any requested type?

[Mixed.Real.noBottom](../Linea/Core/Mixed/Real.lean) rules out
a closed, typed function that takes any type in one universe and returns
a member of it. Such a function could even fill an empty type. This
consistency result holds for each universe and grade under admission.
An open term can still assume an impossible input.

## Evaluation

### Does a step invalidate the check?

The Lean theorem [Mixed.Checked.preserve](../Linea/Core/Mixed/Resources.lean) keeps the expected type
and original budget along any finite sequence of Core steps in a loaded
library. You can keep using a partly evaluated result in its old context.
The theorem assumes a finite path. [Termination](#does-evaluation-end)
requires a separate argument.

### Can evaluation order change the answer?

[Confluence](../Linea/Core/Mixed/Joining.lean) says that two finite paths
from one term in a loaded library can continue to a common term. Thus
two fully reduced answers must agree, which makes comparison reliable.
Even untyped terms have this joining property. They can still fail to finish.

### Does evaluation end?

[Mixed.normalizeBoth](../Linea/Core/Mixed/Normalization.lean) proves that
every reduction sequence ends for a typed term and its type in a valid
context over an admitted library. Even steps inside functions count.
This supports total type comparison without a usage or closedness
requirement. It gives no fixed time limit.

### Will I get a constructor?

[Mixed.closedData](../Linea/Core/Mixed/TotalEvaluation.lean) gives a unique
fully reduced constructor value for a closed term typed at an applied
family in an admitted library. A caller can inspect which constructor
was returned. An open term can instead wait for an unknown input.

## Erased execution

### Can execution skip erased work?

[Runtime.simulateCounted](../Linea/Core/Mixed/ErasedPathsCounted.lean) maps a path of
`k` source contractions to at most `k` erased contractions, assuming
admission and demand covered by the supplied budget. A step in a type
may disappear entirely. This bounds the simulated path, not wall time
or every possible execution.

### When is a linear input read?

[Runtime.observeTotal_sound](../Linea/Core/Mixed/RuntimeExecution.lean) and
[Outcome](../Linea/Core/Mixed/RuntimeSoundness.lean) account for reads **plus
remaining demand**. Start with a checked term in an admitted library.
Each store entry must have its type after substitution. Entries for
nonzero allowances must also pass the usage check with an empty budget.

For the name and strict strategies, reads plus remaining demand fit the
original budget. If the actual stopped term passes the static demand
check at the empty budget, the log records exactly one read per linear
slot. A weak stop can still leave work inside a constructor. Forcing both
branches is excluded because they share a budget. See [runtime](runtime.md).

### Can I run an erased program by itself?

[Standalone programs](standalone.md) exercise the strict evaluator on
a checked entry embedded with its declaration table. The builder checks
the linked data and tests all Bit and Nat inputs and a sample of
[lookup requests](standalone.md#package-an-ordered-lookup) against source evaluation.
[Process tests](../scripts/test_package.py) also check independently
specified answers. The [lexical comparison](standalone.md#compare-lookup-with-the-frontend)
checks which binder each use selects against the local index in the
checked term, and checks single misses against a located scope error.
These are finite tests. The runtime results above
leave the host compiler, argument decoding and output outside the proof.

## Programs

### Does a split pull return the same receiver?

For the [alternating bit source](../CoreTests/Mixed/Pulls.lean),
`PullTests.split_pull` covers either starting bit and every two
natural counts. The first evaluation gives a list and a producer.
Using that producer for the second evaluation gives the same final
producer as pulling the sum at once. The two lists concatenate to
the uninterrupted list. `restart_wrong` distinguishes restarting
from resuming after one element for every positive second count.

This example uses a handwritten Core instance of
[`sourcePull`](../Coinduction.linea). `pull_checked` proves typing and
usage for every count. `pulls` instantiates two open reduction paths
and inducts on the count. Bounded search certifies those paths, so
its bound places no limit on the count. `evaluated` identifies the
normal pair returned by the total evaluator. Splitting the generated
list and seed calculation proves the result for two calls.

The [Linea client](../examples/codata/sources.linea) proves a separate
length law for every small element type and source. The [process
tests](../scripts/test_codata.py) exercise the surface translation,
the `sourceResume` wrapper and two representations of a stream.
The Core example does not certify that translation or prove equality
of arbitrary producers. See the [library guide](coinduction.md).

### Which effect laws hold?

For [ordered rows](rows.md#carry-state-through-a-request), the
[Linea equations](../examples/rows/laws.linea) check both units and
associativity under runRows. They quantify over the environment
and return continuation, with small reply and result types.


**Linea proofs.** Fix any small operation type O, reply family
`R : O -> Type`, small result types and small answer X. The
[effects library](../Effects.linea) proves `leftUnit`, `rightUnit`
and `associativity` as equalities in X after applying `run` to each
side with any reusable operation clause and linear return clause.
`operation` passes the reply to the remaining computation and
`returned` applies the return clause. `sameFirst` lets an observed
equality replace the first computation in a bind. `closed` checks
`runPure` on pure values.

The explicit lambda in [run](effects.md#check-the-laws) matters
for right unit by conversion. These equations leave equality of
the functions themselves and substitution into arbitrary contexts
open. No law forces all handlers to have the intended behavior.

In the [example](../examples/effects/client.linea), `delegate` and
`resumeOuter` check forwarding and resumption with the current state
for an arbitrary outer signature. [Exchange and quiet](../examples/effects/laws.linea)
check the full six-request computation for setting On and seed Off,
with any small linear argument. Both preserve that argument and
end in state On. The collecting handler also records Off then On.
[CliTests](../CliTests.lean) checks these last two proofs at fuel 512.

**Tests.** The [process tests](../scripts/test_effects.py) compare
two log traces and a silent run, and distinguish a false logger
from a lost update. They also exercise wrong replies and linear
misuse. The [console](console.md) separately handles external actions.

### What does the IO interpreter require?

**Linea proofs.** For any small carrier R and reusable roll consuming
one Step R, [finishLaw, readLaw and writeLaw](../IO.linea) identify
the rolled step for pure and for a read or write followed by a bind.
Given `ObserveRoll`, an equality for every step, `observeReturn`,
`observeRead` and `observeWrite` recover the step with its original
payload and the interpreted continuation on the actual reply.
[nativeLaw](../examples/resumptions/native.linea) discharges that
premise by reflexivity for an unknown step. This uses the computation
rule for the [native carrier](../examples/resumptions/carrier.linea).

**Tests.** [The two-byte client](effects.md#interpret-two-reads-and-two-writes)
runs against a pure history, a checked script and real streams.
A well-typed mutation writes in input order and still returns Success.
[Process tests](../scripts/test_console.py) distinguish the output,
including binary input. [Provider tests](../CliTests.lean) pause after
one read, refuse stale reads, writes and cancellations, and stop on an
unknown first write. At each pending request they check that
[cancellation](console.md#cancel-a-live-request) skips that operation,
preserves earlier attempts and runs the host release action once. These test the serialized host implementation. The equations
alone cannot prevent replay by a different host.

### Which console traces are possible?

For [scoped cancellation](console.md#cancel-with-source-cleanup),
[decision](../Linea/Console/Protocol.lean) checks both constructors at
each reply type. [Resumes](../Linea/Console/Progress.lean) covers any
checked argument of that type. [Program.decline](../Linea/Console/Machine.lean)
therefore returns the application of the observed callback to a checked
stop together with a proof that it has the machine state type, when
a stop is available. The script theorem below covers ordinary events.
Budget enforcement, masking, release order and the treatment of
provider errors in the live loop have [host tests](../CliTests.lean)
and [process tests](../scripts/test_scoped_console.py).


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
declarations. A client can also request a new eliminator on a protocol
family, shifting the slots of later declarations. In that case
[`protocol`](../Linea/Console/Load.lean) resolves each name and checks
it against the declaration origin, level tuple and constructor row in the
final table. It validates layouts, grades and constructor types there.
The source of the prefix and the mapping of operations to host meanings
are trusted. The extension theorem covers appending declarations.
Parsing, specialization and name resolution have separate tests.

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
