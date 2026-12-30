# Linea

Linea is an experimental programming language with quantitative dependent
types. Its Lean library generates and checks inductive families, verifies
finite typing certificates and decides typing, usage and typed conversion
for open Core terms.
The demo checks the sharing rule on two examples. A small surface
checker accepts data declarations and signed definitions with explicit arguments.

## Check and evaluate explicit Core

Run a fold that adds one and two. Its base is the identity on Nat and
its step composes successor with the previous function.

```sh
lake exe core check examples/add.core
lake exe core eval examples/add.core
```

The commands print `accepted` and `3`, respectively. The
[file](examples/add.core) supplies every application grade, including
the erased motive. A smaller input is

```text
((\ (%1 x : Nat) -> x) %1 Nat.Zero) : Nat
```

Write one closed term and its expected type separated by `:`.
Use the declarations of [Prelude.linea](Prelude.linea), including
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
The [printer](Linea/Explicit.lean) numbers binders from x0 outwards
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
[computed index](examples/computed-index.core) applies the identity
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

The [evaluator](Linea/Core/TotalEvaluation.lean) requires the full accepted
judgment, including payment. Both [bad usage](examples/bad-use.core)
and [bad typing](examples/bad-type.core) could reduce to zero as raw
terms. Neither enters evaluation. Checking itself can run conversion.
Every returned Evaluation contains a reduction path, normality and a
check at the original expected type and allowance, also for open Lean
clients. `Checker.evaluateTotal` takes this judgment directly.
`Checker.runTotal` checks it first. By `runTotal_none_iff`, this operation
returns `none` exactly for rejection. In the [bounded evaluator](Linea/Core/Evaluate.lean),
`Checker.evaluate` takes an accepted judgment and `none` means exhaustion.
`Checker.evaluate_eventually` gives each accepted input a bound above
which the bounded and total evaluators agree. `Evaluation.uniqueValue`
identifies the result of every path to normal form.

For a [unary Nat family](Linea/Core/Numerals.lean) with linear successor
in the table, `Checker.NatShape.succeeds` proves that decoding a closed
request at Nat succeeds exactly when the judgment holds. `NatShape.run_iff`
identifies the numeral reached using that family's own constructor slots.
The CLI resolves Nat.Zero and Nat.Succ by name in the prelude.

[Tests](CoreTests/Execution.lean) cover parsing, name resolution,
printing and command routing. The proofs start at scoped Core terms.

## Compare erased runs

[Erasure](Linea/Core/Erasure.lean) keeps slot numbers, grades and binders.
It replaces universes, Π types, annotations and erased operands with
`univ 0`. [Dispatch](Linea/Core/ErasedDispatch.lean) restores the only
possible tag for erased scrutiny from the actual rule head. Admission
requires a single fieldless constructor there. Live recursion retains
the original child where unrestricted elimination requires it.

For admitted libraries and paid terms, [Runtime.forward](Linea/Core/ErasedPaths.lean)
maps each source step to zero or one compatible target steps. The proof
uses the scanner even partway through a shared method group. A paid
grade-zero binder has no surviving occurrence. Under loading alone,
`residual` preserves the allowance along **any finite target path** from
a paid target. `result` reaches the erasure of a successful checked
evaluation. [Neutral transport](CoreTests/Transport.lean) shows why
source reachability cannot be recovered from erasures alone.

[Runtime.observe](Linea/Core/Observe.lean) takes an open term, a
strategy, a store of declaration slots and fuel. A read is one lookup
of an original external slot. Internal β uses substitution. Dispatch
and β have separate events in `Runtime.run`. Both machines stop at
lambdas and skip erased arguments. Strict evaluation visits ordinary
live operands and fields left to right, delaying shared methods even on
partial applications. Name evaluation demands operands at a generated
scrutinee. Insufficient fuel gives `none`. A raw stop can be stuck.

[Runtime.observeTotal](Linea/Core/RuntimeExecution.lean) returns the same
stop and read log without a fuel argument. Supply a full open
`Checker.Judgment` and a [Closing](Linea/Core/RuntimeSoundness.lean).
Every store image must have its substituted type. Each image of a slot
with nonzero allowance must also satisfy demand at the empty budget.
A bare eliminator waiting for a shared method group can fail that test.
In [unpaidImage](CoreTests/Runtime.lean), replacing a local function
by such an eliminator turns two ordinary operands into alternatives.
The closed program rechecks but both machines skip a linear slot.

`observeTotal_sound` applies to selective strict and name evaluation in
any admitted table. Its [Outcome](Linea/Core/RuntimeSoundness.lean)
relates the actual stop to the total source normal form after closing.

* Read back the stop through the store. It can reduce to the erasure
  of that normal form. The proof [lifts weak steps](Linea/Core/RuntimeTermination.lean)
  to positive source paths, except for lookups that decrease the number
  of exposed locals. Erased scrutiny may need several source steps to
  expose the proof constructor. The induction uses source accessibility
  and the remaining exposed locals. It does not reduce under lambdas.
* For an installed data family at the declared head, `Outcome.data`
  identifies the same constructor and argument grades in the actual
  stop and source answer. Fields can retain work. For a family with
  no constructor arguments (including erased parameters),
  `Outcome.nullary` gives literal agreement.
  For an installed `NatShape`, `Outcome.natural` proves strict evaluation
  returns the literal numeral reported by the checked decoder.
* [Each tick](Linea/Core/RuntimeCharge.lean) charges a lookup or zero.
  [The log plus residual demand](Linea/Core/RuntimeCost.lean) fits the
  original allowance. Use the actual stopped term before readback.
  When it admits empty demand, grade zero means no reads, one means
  exactly one, and ω permits any count. Both literal results above
  discharge that demand. `observe_subst` uses the typed substitution
  matrix to compute the new allowance, including sequential aliases.

A linear slot x holding Zero distinguishes the observations. Name
evaluation returns `Succ x` with no reads. Strict evaluation returns
`Succ Zero` with one read. Projecting through the store would hide the
difference. A returned function can also defer a lookup.

[Runtime.observeSpine](Linea/Core/RuntimeSpine.lean) asks for a complete
Nat by name. After a weak stop it continues inside a literal successor.
`observeSpine_sound` proves agreement with the checked numeral and exact
grade-zero and grade-one counts. This forces x in `Succ x`. For
`Succ ((λ^ω _. Zero) x)`, the name observer and strict evaluation both
return one, with zero and one reads of the unrestricted x respectively.

For arbitrary typed closing code paid on live slots, `closeNat` relates
checked Nat decoding to both complete observations after substitution. Erased
images need agree only on declarations and live locals. Pre-substitution
does not measure original lookups. Independently,
[NatShape.run_runtime_iff](Linea/Core/RuntimeJoin.lean) characterizes
success by the closed judgment, a source path to the numeral and
continuation with payment after **every** finite erased prefix. This
includes compatible steps inside lambdas. Parallel reduction joins the
erased paths. It need not recover a source path for a given prefix,
and it gives no bound on arbitrary reduction sequences.

Run `lake build CoreTests.RuntimeExecution` for the
[total API tests](CoreTests/RuntimeExecution.lean) and their dependencies.
The [Bit examples](CoreTests/Reads.lean)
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

## Use the standard library

[Prelude.linea](Prelude.linea) declares Empty, Unit, Bit, Nat, Sigma,
Id, Ur, List, Vec, Fin and Tree. Check the file itself with
`lake exe surface Prelude.linea`. To use it, write signed definitions in
a separate file and run `lake exe surface --prelude examples/prelude.linea`.

```linea
twoBits : Pair Bit Bit
twoBits = dup Bit (MkUr Bit On)

oneBit : Vec Bit (Succ Zero)
oneBit = singleton Bit Off
```

`Pair A B` specializes Sigma to the constant family returning B.
`mkPair` uses Pack. Neither needs its own declaration slot. `dup` consumes
the Ur wrapper once and uses its unrestricted field twice. Forming
`MkUr A x` requires permission to reuse x. A linear x alone will fail.
Qualify `List.Cons` and `Vec.Cons` even when the expected type is known.

### Fold a natural number

Use `foldNat` to consume a seed once while repeating a step. Run
`lake exe surface --prelude examples/fold-nat.linea` to check this
[addition example](examples/fold-nat.linea).

```linea
add : %1 Nat -> %1 Nat -> Nat
add x y = foldNat Nat x (\_ acc -> Succ acc) y
```

The step receives the erased predecessor and the linear recursive
answer. It can run many times, so it cannot capture a linear seed.
The generated `Nat.elim` also requires a reusable base case. In the
[prelude](Prelude.linea), `foldNat` builds a function of type `%1 A -> A`.
The base is the identity. Each successor composes the step with the
previous function. The final function takes the seed once.

Two anonymous proofs use `Refl` to check the equations for any seed
`z`, step `s` and predecessor `k`. At zero the result is `z`. At
`Succ k` it is `s k (foldNat A z s k)`. The proofs use erased
parameters. [Usage tests](CoreTests/FoldNat.lean) check the live
definition separately and reject a missing seed allowance.

### Prove two linear programs equal

Run `lake exe surface --prelude examples/choice.linea`. In the
[example](examples/choice.linea), `direct` selects between `f (g x)` and
`g (f x)`. The other program, `late`, selects a composition operator
before supplying `f`, `g` and `x`. Each uses all four inputs linearly.

```linea
same : (%0 x : Bit) -> (%0 f : Endo) -> (%0 g : Endo) -> (%1 b : Bit) ->
       Id Bit (direct x f g b) (late x f g b)
same x f g b =
  Bit.elim (\c -> Id Bit (direct x f g c) (late x f g c))
    (Refl Bit (f (g x))) (Refl Bit (g (f x))) b
```

Only the bit is live in this proof. Each branch checks by reflexivity
once the bit is known. With the bit open the programs have distinct
normal forms. [`Tests.Choice.beyondConversion`](CoreTests/Choice.lean)
proves this for the two Core bodies under library loading. A separate
test checks that the file elaborates to those bodies.

`passed` supplies both alternatives before passing the selector to
another function. Passing the [bare selector](examples/bare-selector.linea)
first fails usage checking. Its ordinary function type cannot express
the shared allowance for the two arms.

### Return a mirrored tree with a proof

Run `lake exe surface --prelude examples/mirror.linea`. The
[example](examples/mirror.linea) mirrors a tree of any depth and
returns evidence that mirroring the result gives the original tree.

```linea
checkedMirror : (%0 A : Type) -> (%0 k : Nat) -> (%1 t : Tree A k) ->
                Sigma (Tree A k) (\u -> Id (Tree A k) (mirror A k u) t)
checkedMirror A k t =
  Pack (Tree A k) (\u -> Id (Tree A k) (mirror A k u) t)
    (mirror A k t) (involution A k t)
```

The tip and fork equations specify which function we mean. Returning
the input unchanged would also be an involution, but fails the fork
equation. At a fork the induction proof transports reflexivity along
the two child equalities. Those proofs and the tip payload occur only
in erased positions. A live induction would have to consume them.
`involution` supplies the induction as the erased argument of `Id.elim0`.

[Open tests](CoreTests/Mirror.lean) check the proof with an empty
budget and the pair with one allowance for the tree.
`Tests.Mirror.residuals` uses quantitative substitution and preservation.
Given the open check, a typed substitution fixing declarations into a
valid context and an allowance for the tree image, every finite reduct
keeps that allowance and the substituted result type.

### Sort records without losing ties

Run `lake exe surface --prelude examples/sort.linea`. The
[sorter](examples/sort.linea) takes a reusable comparator that consumes
both arguments once. Insertion returns a linear function, so the
incoming record stays outside the reusable step. `byBit` puts Off first
and keeps the left record first on ties. The last equation checks that
`On x, Off y, Off z` becomes `Off y, Off z, On x` for unknown payloads.

[Tests.Sorting.client](CoreTests/Sorting.lean) generates Linea source
for a list of literal keys. Each payload has a separate linear slot.
Three proofs about the same call use no external allowance.

- `ordered` checks that scanning returns On and the result vector.
- `permuted` uses the empty, keep, adjacent exchange and transitivity
  rules of a relation on vectors of equal length.
- `stable` compares the two lists of payloads grouped by key before
  and after sorting. Swapping tied functions passes the order check
  and fails this equality.

The tests include a rejected singleton whose payload uses its linear
argument in only one alternative. They check generated clients with
512 probes per normalization. Larger terms can exhaust search. Each
witness concerns one encoding. A proof inside Linea for an unknown
vector remains open.

In Lean, [`correct`](CoreTests/Sorting/Rows.lean) proves order,
permutation and preservation of both tie blocks for the stable
partition of every finite key list. [`Code.computes`](CoreTests/Sorting/Computation.lean)
connects the sorter to that partition by induction using nine open
equations checked on the source definitions. In a loaded library
where the data heads cannot dispatch, `Code.reduces` uses normality
on variables and substitution to obtain a reduction to that output.
The proof needs no search bound on the list or its payloads.

Given an open call judgment, conversion to the encoded call and
these same hypotheses, [`paths`](CoreTests/Sorting/Budgets.lean)
allows a typed substitution fixing declarations into a valid context.
Each payload image must pay its own shared demand. Every finite reduct
and a common reduct with the output retain the type and the sum of
those allowances. `specializeProof` preserves each checked proof's
zero allowance.

[`Source.complete`](CoreTests/SortingIntegration.lean) builds those
judgments for the quoted program on the 51-slot prelude. Start with
a valid telescope, a small payload type and any finite list of literal
bit keys. For each payload that occurs, give a term of that type and
an allowance covering its demand. Count repeated occurrences separately.
The proof substitutes the terms in [open templates](CoreTests/SortingTemplates.lean)
and inducts over the input and the [permutation](CoreTests/SortingPermutation.lean).
It proves a directed path to the stable partition. Each finite reduct
joins that output at the summed allowance.

The same call occurs in [order](CoreTests/SortingScan.lean),
permutation and [stability](CoreTests/SortingBins.lean) judgments.
The permutation witness also works at the encoded output. Each live
observation of the grouped payloads is funded separately. The three
witnesses themselves have zero allowance. `Source.ties` instantiates
the result with three unknown linear payloads. These are scoped
judgments. The source generator and printer have separate finite tests.

### Use one judgment throughout

[`Joint.checked`](Linea/Core/Joint.lean) takes a quantitative judgment
for any admitted library and valid locals. It supplies a successful
decision and certificate, strong normalization, total evaluation and
uniqueness of the source normal form. Graph membership quantifies over
realizing locals. Source reducts keep the type and budget. A path of
`k` contractions gives at most `k` runtime contractions, since steps in
annotations can disappear. All finite paths from the erasure retain
payment and any two join. The weak observation clause takes a typed
closing store with paid live images and counts reads plus residual work.

[Client proofs](CoreTests/Joint.lean) apply this result to the fold,
both open choices and their identity proof, and the mirror functions
and bodies. For example, the direct base puts the seed in a reusable
method and fails at one. Supplying the seed after recursion succeeds.
[Quotation](CoreTests/Reify.lean) constructs syntax. Regression tests
compare it with the loaded programs. Lean checks the judgments again.
An open judgment by itself supplies neither a realizing environment
nor a store of closed declarations for a machine run.

### Check the library from Lean

For Lean clients, import [`Linea.Library`](Linea/Library.lean). Lake tracks
the prelude as a build input. `Linea.Library.preludeFile` loads the source
with its admission evidence. `Linea.Library.check` checks signed clients
and returns their entries in the same environment. The flag prints only
the client names. Plain `surface FILE` still starts empty. The Core target
`lake build Linea.Core` remains independent.

[Signature tests](CoreTests/Prelude.lean) compare all 51 generated types
and names in order. [Open equations](CoreTests/PreludeEquations.lean)
check 34 distinct eliminator and constructor pairs with certificates at
both endpoints. The tests also abstract the locals at their actual
grades, print and parse each closed request and check the evaluation.
Empty contributes no equation. Its two eliminators stay neutral under
the binders. [Conversion tests](CoreTests/PreludeConversion.lean)
distinguish transport along Refl from a neutral proof, and check index
errors, branch usage and replay addresses. These are finite regressions.
The declaration checker alone would also admit a different Vec whose
Cons preserves the length.

## Write a function

Run `lake exe surface examples/binders.linea` to check the
[example file](examples/binders.linea). Start each signature and its
equation in column one. Indent continuation lines. Use `--` for line
comments, ASCII names, `\` for lambdas and `->` for arrows.

Block comments `{- ... -}` can span lines and nest without a fixed
depth limit. They count as whitespace and preserve line breaks, so a
definition following a comment still has to start in column one.

```linea
{- The type argument is explicit.
   {- It has no live uses. -}
-}
id : (%0 A : Type) -> %1 A -> A
id A x = x
```

Inside a line comment, block delimiters have no effect. Inside a block
comment, `--` has no special meaning. Comments can contain Unicode.
An unclosed block reports the innermost unmatched opening delimiter.
Line and column numbers start at one and count Unicode scalars.

```linea
id : (%0 A : Type) -> %1 A -> A
id A x = x

apply : (%0 A : Type) -> %1 (%1 A -> A) -> %1 A -> A
apply = \A f x -> f x

example : (%0 A : Type) -> %1 A -> A
example A x = apply A (\y -> y) (id A x)
```

`Type` denotes universe zero. Application associates left and binds
tighter than the right-associative arrow. Types and values use the same
binders and applications. Write every argument, including `A` in `id A x`.
The grammar has no `forall`, `/\`, `@` or implicit arguments.

A grade belongs to a binder. `%0` erases an input, `%1` requires one
live use and `%w` permits dropping or repeating it. Unmarked domains,
including `(x : A) -> B`, use `%w`. A prefix covers the whole domain.
For example `%1 F A -> B` uses an `F A` once. A standalone `%1 A` fails
to parse.

Equation parameters introduce lambdas in order. The signature of `id`
also accepts `id = \A x -> x` and `id = \(%0 A : Type) (%1 x : A) -> x`.
A signature binder scopes over the rest of its type. Equation names
bind separately. An expected function type supplies missing domains
and grades, including for `\y -> y` passed to `apply`. Explicit annotations
must agree.

Use `_` for an argument you do not need to name. Each occurrence in a
lambda, equation parameter list or function domain binds a separate slot.
For example, `keep x _ = x` still refers to the first argument. Its second
argument is unrestricted here. Ignoring a linear input in a live body
fails the usual usage check. An annotation such as `(%0 _ : Nat)` keeps
its grade. Names such as `_x` work like any other name.

```linea
keep : %1 Nat -> Nat -> Nat
keep x _ = x

_ : Id Nat (keep Zero (Succ Zero)) Zero
_ = Refl Nat Zero
```

An equation signed with `_` checks an assertion without exporting a name.
You can write several in one file. Run
`lake exe surface --prelude examples/anonymous.linea` to check all three
equations. Only `keep` appears in the output. A bare `_` in a term or
type is an error, including the final `_` in `\_ -> _`.

In `(\y -> y) x` the argument supplies the domain when its type can be
synthesized. Without a grade or an expected arrow the elaborator takes
the newest slot's demand from the Core usage scanner. Identity chooses
`%1`. In `\y -> f y` an unrestricted input to `f` requires `%w` even
though `y` occurs once. A bare `\y -> y` without a domain source
needs an annotation. This local algorithm does no general unification.

Try `lake exe surface examples/data.linea`. Put data declarations before
signed equations. Start each header in column one, and write it on one line.
Indent constructor signatures equally and indent continuations further.
The next item in column one ends the block. A block may be empty.

```linea
data Nat : Type where
  Zero : Nat
  Succ : %1 Nat -> Nat

data Vec (%0 A : Type) : %0 Nat -> Type where
  Nil : Vec A Zero
  Cons : (%0 n : Nat) -> %1 A -> %1 Vec A n -> Vec A (Succ n)
```

Supply uniform parameters explicitly, with grade `%0`. A family may have
one index, also explicitly erased. Constructor results and direct recursive
fields must apply the family to the original parameters in order. Only
the index may vary. Other annotations can use earlier declarations,
parameters and preceding fields. Core checks literal typing and size
at admission. Conversion is available in the signed definitions.

Families, constructors and both parts of a qualified name require names
other than `_`. An erased uniform parameter may be anonymous, for example
in `data Void (%0 _ : Type) : Type where`. Constructor results must still
supply each original parameter explicitly, so give those parameters names
when declaring constructors.

Resolve `Vec.Nil` by its owner. A short constructor name must be unique
among visible declarations. Local binders take precedence. The reserved
names `elim` and `elimW` select linear and unrestricted scrutiny under
the family name. Only a family with exactly one fieldless constructor
also has `F.elim0`. See the [tests](CoreTests/Data.lean).

The CLI starts with an empty table. [`Surface.loadBytes`](Linea/Surface.lean)
admits the complete table and checks signed definitions in order. Earlier
definitions expand to checked closed terms. Use `Source.checkBytes` for
further signed clients. There are no imports, patterns, recursive equations
or evaluator in this fragment. Use [`Surface.check` or `Surface.checkFile`](Linea/Surface.lean)
with a library and a source name table for declared constants. The
[tests](CoreTests/Surface.lean) supply Nat and check the exact elaboration
of `(\x -> x) Zero`. Fuel bounds each normalization search. Exit status
0 means checked, 1 reports invalid input and 2 reports usage or exhaustion.

Each successful `Checked` value includes a proof of `Checker.Judgment`
for the generated term and type. `demand_attained` and `demand_le`
establish attainability and minimality for a fixed scanned body.
The correspondence between source and generated terms is tested.
Completeness of inference remains open.

## Read a diagnostic

Run `lake exe surface --prelude examples/capture.linea`. This client
passes a linear input to a constructor whose field can be reused.

```text
examples/capture.linea:2:18: error[usage] a reusable argument cannot capture linear binder 'x'
  | bad x = MkUr Nat x
  |                  ^
examples/capture.linea:2:5: note bound here
```

The caller needs to provide an unrestricted input to make this definition
valid. By contrast, `examples/wrong-argument.linea` passes On to Succ.
That failure points at On and reports `expected Nat, found Bit`.

[Source spans](Linea/Surface/Diagnostic.lean) count lines and Unicode
scalar columns from one. CR, LF and CRLF each start one new line. A tab
is one column and appears as a space. Excerpts show the original line.
Wide or combining characters in comments can affect terminal alignment.
The caret marks the relevant token or the head of a longer expression.
Related notes identify a signature, binder or previous declaration.
In a displayed type, `X#1` and `X#2` distinguish two binders both named
X by their positions from the outside. These labels are diagnostic output.
Try `lake exe surface --prelude examples/exhausted.linea` to see the
separate inconclusive result for a length that exceeds the search budget.

The Lean parser reports a `Diagnostic` with category, site, message and
optional related site. Surface checking returns `Error.invalid` with that
detail or `Error.exhausted` with a location. Syntax, scope and declaration
failures can occur before Core checking. After a negative Core decision,
[the explanation pass](Linea/Surface/Explain.lean) uses the same inference
rules and usage scanner to localize type and usage failures. It respects
erased arguments and shared alternatives. An expanded definition is
reported at its reference. Diagnostics can fall back to a broader message
if no more specific source premise is available. The checker decides the
verdict independently. [Regression cases](CoreTests/Diagnostics.lean) and
[CLI tests](CliTests.lean) exercise the reported sites and output.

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

## What can the checker decide?

[Checks](Linea/Core/Usage.lean) requires valid local annotations, a static
typing derivation and a usage budget. All three refer to the same term
scope and [signature](Linea/Core/Typing.lean). The signature supplies
declaration types in the full prefix and identifies choice heads by level.
A hand-built signature leaves the types and method groups to the caller.
[Installing a library](#how-does-a-declaration-become-a-program) generates
both from the declarations. Every declaration has unrestricted allowance.

The universe at level `i` inhabits level `i + 1`. A graded Π lives at the
maximum of the domain and codomain levels. There is no cumulativity.
`HasType` takes a conversion relation and checks the target type of a
conversion. The supplied `betaConversion` is compatible equivalence
generated by β steps with matching application and lambda grades.
[Beta.subst](Linea/Core/Typing.lean) proves stability under substitution.
An arbitrary supplied relation carries no such guarantee.

[Usage.check_iff](Linea/Core/Usage.lean) characterizes the usage component
on every raw term. The scanner reads applications from the head outwards.

- Ordinary application adds the function cost to the argument cost scaled
  by its grade, following [Atkey’s App rule](https://bentnib.org/quantitative-type-theory.pdf#page=3).
  Two simultaneous linear fields containing x exceed a linear budget.
  A grade-zero argument contributes nothing, even if its method group
  is incomplete. It still requires static typing.
- For a declared choice, the scanner skips the specified grade-zero prefix
  and shares one allowance across at least two grade-one methods, as in
  [B-Elim](https://bentnib.org/quantitative-type-theory.pdf#page=4).
  It checks both paths even for a literal tag. The tag costs extra.
- A primitive Boolean rule leaves open what happens between applications.
  A caller could take a selector with a constant first method, supply x
  as the second and pick the constant. The scanner rejects the unfinished
  group in a live position. Once all methods arrive, the function awaiting
  its tag may pass through an ordinary caller.

[Use](Linea/Core/Demand.lean) gives the declarative rules on the scanned
cost. `Cost.sound` and `Use.principal` prove that inference succeeds with
the least admissible budget whenever one exists. This establishes agreement
with the usage rules independently of evaluation or preservation.

## What does a certificate establish?

[Certificate.verify](Linea/Core/Certificate.lean) checks the library, each
local annotation over its predecessors, a typing plan at the proposed type
and the original term's usage at the supplied allowance. A plan follows
the syntax. At a conversion it gives the new type, a plan establishing that
this type inhabits a universe and [two reduction paths](Linea/Core/Replay.lean)
to the same term. Each address selects a grade-matched β or generated ι
step. Paths can enter binders and stop before normal form.

```lean
import Linea.Core
open Linea.Core Certificate

-- One local x : U₀. The requested type reduces to U₀.
def locals : Locals 0 1 := .push .empty (.univ 0)
def target : Term (0+1) := .app .one (.lam .one (.univ 1) (.var 0)) (.univ 0)
def plan : Plan 0 1 :=
  .cast target ⟨[],[.beta]⟩ .atom (.app (.lam .atom .atom) .atom)
#guard verify [] locals (.var 0) target (Budget.single 0) (.push .empty .atom) plan
#guard !verify [] locals (.var 0) target (Budget.single 0) (.push .empty .atom) .atom
```

Both checks ask the same question. Only the first plan supplies the conversion.
`Certificate.verify_iff` proves that a successful outline and plan exist
exactly when the library passes admission and `Checks` holds. Completeness
uses confluence to replace any conversion by a join. No normalization
hypothesis is needed to check finite evidence.

For typed conversion, [`Certificate.verifyEqual`](Linea/Core/Agreement.lean)
checks the context, a typing plan for each term at the supplied common
type and a replay witness joining the terms. `Checker.check_iff_certificate`
and `Checker.equal_iff_certificate` equate acceptance by each total decision
with existence of successful evidence. Rejection rules out every witness.
A failed plan rules out only that plan.

## How do I check a term without a plan?

Use [`Checker.check` and `Checker.equal`](Linea/Core/Decision.lean).
Both check admission and local validity. The first checks a term against
its proposed type and allowance. The second checks two terms at a common
type and compares them by conversion, independently of usage. Each returns
a Lean decision proving or refuting the full proposition, even on a
malformed table, an invalid telescope or an ill-typed term. The terms
and local annotations must already be scoped. No plan or fuel is required.

```lean
import Linea.Core
open Linea.Core Checker

def exampleLocals : Locals 0 1 := .push .empty (.univ 0)
def computed : Term (0+1) := .app .one (.lam .one (.univ 1) (.var 0)) (.univ 0)
#guard verdict (some (check [] exampleLocals (.var 0) computed (Budget.single 0))) == .accepted
#guard verdict (some (equal [] exampleLocals computed (.univ 0) (.univ 1))) == .accepted
#guard verdict (some (equal [] exampleLocals computed (.univ 0) (.univ 0))) == .rejected

def ask (fuel : Nat) (a : Term (0+1)) :=
  verdict (tryCheck [] fuel exampleLocals (.var 0) a (Budget.single 0))

#guard ask 1 computed == .exhausted
#guard ask 2 computed == .accepted
#guard ask 2 (.univ 1) == .rejected
```

The [bounded variants](Linea/Core/Checker.lean) `tryCheck` and `tryEqual`
count [probes](Linea/Core/Normalize.lean) per normalization, including
the final check for a normal form. The computed type needs one β step.
An exhausted call returns `none`, leaving the question open. Every
`some` contains a Lean decision proving or refuting the judgment.

[Inference](Linea/Core/Inference.lean) visits the syntax and normalizes
types after proving that they inhabit a universe. Regularity and preservation
justify replacing an inferred type by its normal form. Uniqueness up to
conversion and confluence justify rejection when normal types disagree.
An erased argument still needs a derivation.

For an admitted library, `decideCheck` takes strong normalization of
universe-typed terms in valid open contexts (`SortedSN`). `decideEqual`
uses strong normalization of all statically typed terms (`TypedSN`).
Neither requires callers to establish the proposed typing judgments.
`sorted_iff` proves the premises equivalent under loading. Apply an
erasing constant function returning a universe to any typed argument.
The application is sorted and compatible reduction visits its argument.
[`Library.typedSN`](Linea/Core/Normalization.lean) supplies both proofs
from admission. The total procedures first decide admission and use
those proofs only in the admitted case. `check_accepted` and `check_rejected`
characterize the two answers for `Judgment`. `equal_accepted` and
`equal_rejected` do the same for `EqualAt`.

## How does a declaration become a program?

A [family](Linea/Core/Family.lean) specifies a universe, erased uniform
parameters, an optional erased index and constructors with graded fields.
The generator supplies the family type, constructor types and a dependent
eliminator for each selected mode. Each motive returns at the family
level. Unit with one linear eliminator needs three slots.

```lean
import Linea.Core
open Linea.Core

def unitBlock : Family 3 :=
  { key := ⟨20, 0⟩, arity := 0, params := .nil, index := none,
    universeLevel := 0, ctors := [⟨⟨9, 1⟩, .result .none⟩], elim := ⟨33, 2⟩ }

#guard Library.resolve [unitBlock] 9 == some 1
#guard (Library.install [unitBlock]).isSome
```

Each key pairs an external number with a level. Names may be sparse.
Allocate one slot per entry, starting at level zero. Within each block
put the family first, its constructors next and its eliminator heads last.
Annotations use [scoped terms](Linea/Core/Scope.lean) with the whole
table allocated and the indicated number of locals. Use `Key.term` to
refer to a declaration underneath binders.

To request every permitted mode, supply the first eliminator key and
call [`Family.generate`](Linea/Core/Generate.lean) with the external
names for the unrestricted and erased heads. It replaces the input's
mode selection. Reserve two consecutive eliminator slots, or three for
a single fieldless constructor. The generator fails if these slots do
not fit. `Family.generated` proves the exact order, names and grades.
The caller still checks allocation for collisions across the table.
Explicit single-mode inputs can go directly to admission.
[Examples](CoreTests/Generate.lean) include a renamed indexed singleton,
an empty family and a constructor with one erased field.

[Loading and admission](Linea/Core/Admission.lean) have different jobs.

- `Library.load_iff` checks distinct names, the level order and formation
  of every generated type using only earlier entries. [Literal inference](Linea/Core/Literal.lean)
  requires syntactically equal argument types and matching grades.
  It can reject a term that would type-check after β reduction.
- `Library.admit_iff` also checks that annotations refer only to earlier
  blocks and local binders. The constructor body after opening parameters
  must inhabit the family universe. Even an erased field of type U₀
  rules out a family in U₀. Erased scrutiny requires one nullary constructor.
- Use `.child` for direct recursion. It preserves parameters and supplies
  the new index when required. An ordinary field cannot mention its own
  family, even through a positive callback. Mutual and nested recursion
  are outside this format. [Library.positive](Linea/Core/Positivity.lean)
  proves syntactic strict positivity of each admitted constructor type.

For admitted constructors, [`Library.independent`](Linea/Core/LiteralStrengthening.lean)
shows that ordinary field types, child indices and the result index omit
all earlier recursive children. The scope check alone permits those
variables. Literal typing rules them out because the type of a child
has the family at its head, and the family is unavailable in annotations.
This result concerns stored syntax before substituting for parameters.

For example, a [two-child constructor](CoreTests/LiteralStrengthening.lean)
binds `x : A`, a child at `x`, a function `f : A → A` and another child at
`f x`. Its result index can use `f x` even after both children. Using the
second child itself as that index passes the scope check and fails admission.

`Library.install` returns a `Program` only after admission. Its signature
and [root ι operation](Linea/Core/Dispatch.lean) use the same
[rule lookup](Linea/Core/Admission.lean). `Dispatch.find` selects by
allocated level. A `Rule` exposes the owning family, the selected key
and the scrutinee grade. Each family supplies one primary rule and any
`additional` keyed modes. Admission checks mode uniqueness. A fieldless
singleton can therefore have a linear and an erased eliminator with a
shared constructor. Even a partial application selects a single type. On raw input
the first matching head wins, even if its constructor lookup fails.
Loading excludes duplicate levels. `Library.selected_type` recovers
the selected type in a loaded signature.

Nonrecursive choices share methods. Recursive methods have grade ω.
Following the elimination scheme in [Dybjer, Inductive Families](https://doi.org/10.1007/BF01211308),
a method gets the original child and the recursive answer. Each rule's
`scrut` is a grade. For single-mode Lean declarations, the former
`live` values `true` and `false` correspond to `.one` and `.zero`.
For a field of grade q the method binders are

| Scrutiny | Ordinary field | Direct child | Answer |
| --- | --- | --- | --- |
| Linear | q | 0 | q |
| Unrestricted | ω × q | ω × q | ω × q |
| Erased | 0 | 0 | 0 |

Only a fieldless singleton admits the last row. The preservation proof
also covers loaded inputs with fields. At unrestricted scrutiny, a
method can use both the vector tail and the recursive answer. The
length stays erased. Constructor applications keep their original grades.

[Open examples](CoreTests/Unrestricted.lean) check projection, duplication
and a linear capture in a nonrecursive method. The recursive Cons case
explains the restriction on captures. A hypothetical linear method can
appear once in the source, then twice in its reduct when the recursive
call passes the method along. The usage proof charges the method separately
from the scrutinee and uses reusability precisely at a direct child.

`Program.step` requires a saturated eliminator and a matching saturated
constructor with the generated grades. It returns `none` on a neutral
scrutinee, wrong head, wrong grade or wrong arity. It does no type checking.
The recursive call retains the eliminator parameters and computes its
index from the constructor arguments. `Program.step_subst` proves successful
steps survive substitution fixing the declarations. Substitution may expose
a new step where none was possible before.

[Tests](CoreTests/Declarations.lean) include a declaration with an
unrestricted field of type D ⊸ Empty. It loads and admits a typed loop
at Empty in the raw table. One ι and one β step return to the same term.
Admission rejects the declaration.

## What survives computation?

[Checks.preserve](Linea/Core/Preservation.lean) keeps the original expected
type and the supplied budget along every finite [reduction](Linea/Core/Reduction.lean).
The library must load. The source must check in a valid local context
with the generated signature and `Conv`, the equivalence generated by
grade-matched β and successful dispatch. Both steps are allowed in every
position, including under binders. For installed programs use
`Program.preserve`. The loop above shows why preservation alone gives
no termination guarantee.

[Checks.subst and Checks.rename](Linea/Core/Quantitative.lean) transport the
term and its type together into a valid context. Fix the declaration levels
and supply typed images even for erased locals. A [matrix](Linea/Core/Matrix.lean)
acts on local budgets. For each nonzero source allowance, the corresponding
row must cover the image's use. Renaming maps locals to locals with the
corresponding unit rows. If two locals become one, the transported budget
can exceed the least budget. [Scanner simulation](Linea/Core/Simulation.lean)
tracks unfinished method groups so that the argument also applies partway
through a choice.

For dependent elimination the constructor and eliminator parameters may
differ by reduction. [Confluence](Linea/Core/Confluence.lean) follows from
a diamond for parallel steps under load. It gives injectivity of products
and of applications headed by rigid declarations. The proof recovers the
constructor index, reconciles the parameters by injectivity, then types
each recursive answer at the child's index. [Usage preservation](Linea/Core/UsagePreservation.lean)
accounts separately for the chosen method and the scrutinee.

[Examples](CoreTests/Preservation.lean) reduce an open indexed call in
two orders. They also pass a choice with x in both methods through a
linear caller. Using x again for the tag still type-checks, but requires
ω instead of 1.

## Why test an eliminator on its arguments?

A partial application of an eliminator can be normal without ever
reducing to a lambda. Supplying a constructor can still expose a method.
In a [raw example](CoreTests/PartialEliminator.lean), the method applies
its argument to itself. After dispatch, one more argument makes a β loop.
The method is deliberately ill-typed.

[`FunctionAt`](Linea/Core/Reducibility/Candidate.lean) tests the action
on every computable argument under renamings that keep locals local and
fix declarations. A map fixing declarations alone can turn a local head
into the eliminator in that example. `LocalRen.origin` reflects each
compatible step under the stronger condition.

[`ListShape.Loaded.eliminate`](Linea/Core/Reducibility/List.lean)
proves conditional computability of a generated List elimination. It
requires a loaded table with the specified List shape, a selected rule,
normalization of the parameter, motive and step method, a conversion-stable
interpretation with candidates at the applied motive, computable base
and method action, and membership of the scrutinee in the List candidate.
Membership accounts for every reachable constructor and its actual tail.
The [general proof](#what-terminates-in-an-admitted-library) uses the
actual telescope of each constructor to derive the required action.

The [open tail](CoreTests/Reducibility.lean) substitutes a constructor
for a neutral scrutinee. The parameter on the constructor still has a β
step. Dispatch followed by three β steps returns the original tail.
The example checks static typing and all-path termination separately.
The linear projection uses the erased child, so it makes no usage claim.

## What terminates in an admitted library?

[`Library.normalizeBoth`](Linea/Core/Normalization.lean) proves strong
normalization of a statically typed term and its type in any valid open
context. It covers every compatible β and generated ι step, including
steps in annotations, binder bodies and erased arguments. No payment
or closedness hypothesis enters the theorem. The loaded negative family
above explains why the theorem takes admission.

The proof uses three inductions.

1. [Computable substitutions](Linea/Core/Normalization/Candidates.lean)
   validate the typing rules. The graph of a type selects a unique
   predicate on terms. Products test application under every local
   renaming. A universe admits only lower universe levels in its
   graph. The identity substitution follows by extending a computable
   declaration table with fresh locals.
2. [Declaration order](Linea/Core/Normalization/Declarations.lean)
   supplies that table. Literal inference checks each slot type using
   earlier slots. To interpret a family, the graph requests smaller
   derivations for ordinary field types. [Formation](Linea/Core/Normalization/Formation.lean)
   derives those requests from admission and the computable parameters.
   It can skip recursive children because stored annotations are
   independent of them. [Uniqueness](Linea/Core/Normalization/Data.lean)
   compares the two interpretations on the fields actually reached.
3. [Elimination](Linea/Core/Normalization/Eliminators.lean) recurses on
   membership of every reachable constructor's children. The generated
   method consumes the actual child and its answer. If the two copies
   of a parameter reduce differently, the call keeps the eliminator's
   parameters and evaluates the index in the constructor's environment.
   [The payload proof](Linea/Core/Normalization/Payload.lean) separates
   normalization of that index from computability of a convertible
   representative. Conversion transports the motive's **type**. Replacing
   an argument by an arbitrary convertible term could introduce a loop.

[Regressions](CoreTests/Normalization.lean) check eleven families together,
including List, Fin and Tree. A further family places a function field
after one child and uses its application as the second child's index.
Substituting for the open child exposes a second recursive computation.

## Can a new declaration change an old equation?

[Extension.conservative](Linea/Core/Extension.lean) says conversion agrees
in both directions for any two open terms from a loaded library when the
extended library passes admission. [Growing the table](Linea/Core/Scope.lean)
shifts old declaration indices while preserving declaration levels and
local indices. Normality and strong normalization also agree for each
old term. [HasType.extend](Linea/Core/ExtendTyping.lean)
carries typing forward when both libraries load. Reflection of typing
remains open.

At a fixed table size, [Support.no_new_elim](Linea/Core/Restriction.lean)
only needs admission of the concatenation and absence of new eliminator
levels from **both** endpoints, including erased arguments and annotations.
A conversion can expand through new declarations. Joining first gives
two forward paths, which use only old rules. Admission ensures even the
child indices used in dispatch refer back to earlier declarations.

The [singleton example](CoreTests/Conversion.lean) shows why both endpoints
matter. A new eliminator returns an old value. Before the extension that
call is stuck. Both terms have the old type in the extended library.

## What does a closed normal value look like?

[canonical](Linea/Core/Canonical.lean) assumes a loaded library and a closed
term typed at an application of a declared family in its generated context.
If no step is possible anywhere, the term is a fully applied constructor
of that family. Its [argument grades](Linea/Core/Shape.lean) match in order,
including erased parameters. Changing a linear child to ω breaks this
condition.

For an admitted library, [`Library.closedData`](Linea/Core/TotalEvaluation.lean)
also proves existence and uniqueness of that normal form. It supplies
`Library.typedSN` to `GraphReal.canonicalData` and uses confluence for
uniqueness. The index can still require computation. Static typing suffices
for this result. With usage checked too, `Checker.Evaluation.canonicalData`
proves that the actual evaluator returns such a constructor with the same
denotation as the input.

## How can a size bound preserve the child?

The optional [bounded codes](Linea/Core/BoundedCodes.lean) study a
fragment of indexed data. A value stores its constructor tag, fields
and exact node count. A child in a parent of size `k` must have size
`m < k`. [`children_iff`](Linea/Core/BoundedCodes/Size.lean) proves
that the very same value belongs to the full family and meets the bound.
The proof of `payload_small` uses induction on size. It needs a small
recursive code only when the guard has an inhabitant.

[`Tower.decode`](Linea/Core/BoundedCodes.lean) characterizes membership
for an admitted family at level one. A step stores an erased type,
a child and an element of the stored type. The [tests](CoreTests/BoundedCodes.lean)
reject a wrong payload, result index or size. `Tower.inhabited` supplies
a value at every index. This example interprets small types as predicates
on natural numbers. The type field requires level one. Forming the later
field uses the stored type witness. [Indexed telescopes](Linea/Core/BoundedCodes/Fields.lean)
take a reader for annotations and a proof about ordinary domains.
These codes ignore grades. The general interpretation below evaluates
the annotations in a graph model with dependent functions.

## What does an admitted declaration mean?

[`GraphReal.real`](Linea/Core/Semantics/Declarations.lean) in
`Linea.Core.Semantics` constructs one valuation of every declaration in
an admitted library. This works before choosing local arguments or a
typing judgment. [Extension](Linea/Core/Semantics/Extension.lean)
preserves the earlier values and the denotations of old open terms.

* [Values](Linea/Core/Semantics/Domain.lean) are predicates on tokens.
  A function can produce each output token using finite evidence about
  its argument. The graph β law follows from this continuity. Universe
  codes at level i use lower universes, with dependent products
  interpreted on all members of their domains. The construction uses
  Lean's predicates, propositional extensionality and quotient soundness.
* [Family codes](Linea/Core/Semantics/Codes.lean) store a node count,
  a guard, a constructor tag and the original fields. Each child has
  strictly smaller count, even at the same index. A separate equality
  guard compares the **full** interpreted result index. For example, the
  index may itself be a small type. [Formation](Linea/Core/Semantics/Parameters.lean)
  uses earlier declarations and the actual parameters to interpret
  ordinary fields. [Elimination](Linea/Core/Semantics/Elimination.lean)
  checks the action of the recursive operation on finite members.
* [Soundness](Linea/Core/Semantics/Soundness.lean) extends the generated
  valuation with local values inhabiting their dependent domains.
  `GraphReal.typing` proves membership and `GraphReal.images` validates
  substitution. `GraphReal.raw` validates conversion even for arbitrary
  locals with the prescribed globals. It covers untyped intermediate
  terms and unequal parameter spines. The denotation forgets grades
  and makes no claim about consumption. [`Checker.Evaluation.denotation`](Linea/Core/TotalEvaluation.lean)
  applies this conversion law to the evaluator's path for arbitrary local
  values with those globals.

`GraphReal.noBottom` excludes a closed term of Π X : Uᵢ. X at every
grade and universe level without assuming normalization. `GraphReal.data`
recovers an actual constructor, fields and index evidence in a realizing
environment. A valid telescope containing a local of Empty has no such
environment. For a closed datum, `GraphReal.canonicalData` takes strong
normalization of that term to obtain an operational result, including
the syntactic constructor grades. `GraphReal.normalAgreement` identifies
its packed fields with the semantic observation.

[Tests](CoreTests/Semantics.lean) exclude Empty and Fin Zero, distinguish
trees with swapped children, and check a dependent open environment.
They also collapse both Bit constructors to a single value and choose
the first method on both inputs. Every slot inhabits its type in this
alternative assignment. A checked closed judgment nevertheless loses
membership because the second constructor computes by the wrong equation.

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

The test target uses Lake's `precompileImports` to run the imported
checker and evaluator as native code during regression tests. A first
`lake test` builds shared libraries for those imports. Changes to a
library can trigger a wider test rebuild. Lean still checks the proof
terms in the kernel, including the `decide +kernel` proofs. CI reports
the five commands separately so changes in test cost are visible.

Pull request checks can start with compiled modules, native libraries
and Lake traces from a successful clean push to `master` at the exact
base revision. Lake checks the declared inputs and rebuilds affected
targets. Files embedded by `include_str` use byte traces so changes to
line endings also trigger a rebuild. All five commands still run. Missing artifacts, a removed
Lean module or a change to the workflow, toolchain or package configuration
give a cold build. Only a push to `master` publishes a build, kept for
seven days. The audit inspects compiled declarations. Reusing a module
relies on the build that checked its proof. Use a fresh checkout for an
independent clean run.

The demo prints `shared: true` and `missing: false`. Run
`lake exe core shared` for acceptance (exit 0) or
`lake exe core missing` for rejection (exit 1). See also
[explicit Core](#check-and-evaluate-explicit-core).

[Tests](CoreTests.lean) cover capture, simultaneous substitution, declaration
ordering, scope extension, all 27 grade combinations, typed branch and field
examples, partial application, erasure and a three-method group.
[CLI tests](CliTests.lean) check both output streams and exit codes.
They print seven expanded calls from the four clients. On these closed
inputs they compare strict erased results and weak constructor heads
with the source and check that both logs are empty. Replay the tied
sort after running `lake exe cliTests` with

```sh
lake exe core check .lake/build/explicit/sorted.core
lake exe core eval .lake/build/explicit/sorted.core
```

The three payloads occur in order 1, 2, 0. Reversing the two Off
payloads would preserve key order and fail this test.

[Literal inference](Linea/Core/LiteralSoundness.lean) remains sound when
a slot's type needs conversion to inhabit a universe. The conversion
must be stable under substitutions fixing declarations. For successful
[root dispatch](Linea/Core/UsagePreservation.lean), distinct internal
levels suffice for usage preservation. [Two controls](CoreTests/DistinctIota.lean)
separate that premise from distinct external names.

The [audit](Audit.lean) checks the compiled library, tests and executables
for dependencies on axioms outside `propext` and `Quot.sound`.
It also verifies all five term constructors and checks the transitive
imports of Core and the two production executables. Core imports only
its own modules and Lean's prelude.
Build first so all executable modules are available.

## License

[Apache License 2.0](LICENSE).
