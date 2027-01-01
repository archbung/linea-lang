# How does a declaration become a program?

[All guides](README.md) · [Glossary of terms including family](glossary.md#family)

A [Core library](../Linea/Core/Mixed/Declaration.lean) is an ordered
list of blocks. A data block describes how to build a value. A codata
block describes the observations a caller can make. The checker,
verifier and evaluators use the same library. The proofs use the
namespace `Linea.Core.Mixed`. The [public API](../Linea/Core/Public.lean)
exports the library operations under `Linea.Core.Library`.

A data [family](../Linea/Core/Family.lean) specifies a [universe](glossary.md#universe), erased uniform
parameters, an optional erased [index](glossary.md#index) and constructors with graded fields.
The generator supplies the family type, constructor types and a dependent
[eliminator](glossary.md#eliminator) for each selected mode. Each [motive](glossary.md#motive)
returns at the selected result level, which defaults to the family level.
Unit with one linear eliminator needs three slots.

```lean
import Linea.Core
open Linea.Core

def unitBlock : Family 3 :=
  { key := ⟨20, 0⟩, arity := 0, params := .nil, index := none,
    universeLevel := 0, ctors := [⟨⟨9, 1⟩, .result .none⟩], elim := ⟨33, 2⟩ }

def units : Library 3 := Library.ofFamilies [unitBlock]

#guard Library.resolveName units 9 == some 1
#guard Library.admit units
```

Each key pairs an external number with a level. Names may be sparse.
Allocate one slot per entry, starting at level zero. Within each data block
put the family first, its constructors next and its eliminator heads last.
Annotations use [scoped terms](../Linea/Core/Scope.lean) with the whole
table allocated and the indicated number of locals. Use `Key.term` to
refer to a declaration underneath binders.

To request every permitted grade at the family level, supply the first eliminator key and
call [`Family.generate`](../Linea/Core/Generate.lean) with the external
names for the unrestricted and erased heads. It replaces the input's
mode selection. Reserve two consecutive eliminator slots, or three for
a single fieldless constructor. The generator fails if these slots do
not fit. `Family.generated` proves the exact order, names and grades.
The caller still checks allocation for collisions across the table.
Explicit single-mode inputs can go directly to admission.
[Examples](../CoreTests/Generate.lean) include a renamed indexed singleton,
an empty family and a constructor with one erased field.

[Loading and admission](../Linea/Core/Mixed/Validation.lean) have different jobs.

- `Library.load` checks distinct names, the level order and formation
  of every generated type using only earlier entries. [Literal inference](../Linea/Core/Literal.lean)
  requires syntactically equal argument types and matching grades.
  It can reject a term that would type-check after β reduction.
  A library containing codata must also have distinct block identities
  and pass the [receiver checks](#how-are-mixed-declaration-slots-checked).
- `Library.admit` also checks that data annotations refer only to earlier
  blocks and local binders. The constructor body after opening parameters
  must inhabit the family universe. Even an erased field of type U₀
  rules out a family in U₀. Erased scrutiny requires one nullary constructor.
- Use `.child` for direct recursion. It preserves parameters and supplies
  the new index when required. An ordinary field cannot mention its own
  family, even through a positive callback. Mutual and nested recursion
  are outside this format. The [positivity proof](../Linea/Core/Positivity.lean)
  uses `Fields.positive` for the constructor body and `Parameters.positive`
  for the uniform parameter telescope.

For admitted constructors, [`Mixed.Real.independent`](../Linea/Core/Mixed/RealData.lean)
shows that ordinary field types, child indices and the result index omit
all earlier recursive children. The scope check alone permits those
variables. Literal typing rules them out because the type of a child
has the family at its head, and the family is unavailable in annotations.
This result concerns stored syntax before substituting for parameters.

For example, a [two-child constructor](../CoreTests/LiteralStrengthening.lean)
binds `x : A`, a child at `x`, a function `f : A → A` and another child at
`f x`. Its result index can use `f x` even after both children. Using the
second child itself as that index passes the scope check and fails admission.

Use `Library.admit` to check the declarations. Given a library `ds`,
`ds.signature` supplies types and choice groups, and `ds.program`
[compiles](../Linea/Core/Mixed/Compile.lean) the root rules. Obtaining
that list of rules alone gives no evidence of admission. The
[checker](checking.md) checks admission as part of its judgment.

For data, a `Rule` records the family, selected key and
[scrutinee](glossary.md#scrutinee) grade. Each family supplies one
`primary` mode and any `additional` keyed modes. Each pair of grade and
resolved answer level must occur at most once for that family. A fieldless
singleton can therefore have a linear and an erased eliminator with a
shared constructor. Even a partial application selects a single type. On raw input
the first matching head wins, even if its constructor lookup fails.
Loading excludes duplicate levels. [`Mixed.entry`](../Linea/Core/Mixed/Allocation.lean)
recovers a generated type at its allocated slot. The
[data comparison](../Linea/Core/Mixed/Integration.lean) includes raw
step results on malformed data tables.

In the Lean API, [ElimMode](../Linea/Core/Family.lean) pairs the grade
with an optional result level. Omitting the level uses the family's
universe. For example, `⟨.one, some 1⟩` and `.one` can coexist on Nat at
zero. On a family at one they would specify the same mode. The level
changes the motive's codomain. The constructor bound still uses the
family universe. On the [surface](universes.md#read-the-syntax),
`Nat.elim` uses the default level and `Nat.elim {1}` requests a second
eliminator with a larger motive.

The [mixed-level tests](../CoreTests/MotiveLevels.lean) use the same
natural numbers for both an ordinary fold and one returning a type.
An indexed chain at level one folds back to a natural number at zero.
The recursive call carries the predecessor index and the selected key.
Using the primary key there would call the wrong eliminator.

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

[Open examples](../CoreTests/Unrestricted.lean) check projection, duplication
and a linear capture in a nonrecursive method. The recursive Cons case
explains the restriction on captures. A hypothetical linear method can
appear once in the source, then twice in its reduct when the recursive
call passes the method along. The usage proof charges the method separately
from the scrutinee and uses reusability precisely at a direct child.

For data, [`Mixed.step ds.program`](../Linea/Core/Mixed/Code.lean)
requires a saturated eliminator and a matching saturated constructor
with the generated grades. It returns `none` on a neutral
scrutinee, wrong head, wrong grade or wrong arity. It does no type checking.
The recursive call retains the eliminator parameters and computes its
index from the constructor arguments. [`Mixed.step_subst`](../Linea/Core/Mixed/Reduction.lean) proves successful
steps survive substitution fixing the declarations. Substitution may expose
a new step where none was possible before.

## How does a row distinguish a child from a field?

Each constructor's [Fields](../Linea/Core/Family.lean) is a direct
data [row](../Linea/Core/Row.lean). It records the grade and role of each
slot and the index of the result. In the direct data view a child
specifies a recursive index. Even an erased child contributes an
induction hypothesis. An ordinary field of the same type does not.

In the response view a successor can have a different index family
from the result. Consider a slot storing a function from a reply to
a successor. Inside the successor index the newest variable is the
reply. In the next field it is the whole function. Each reply extends
only the scope inside that slot. [Scope examples](../CoreTests/RowScopes.lean)
exercise both meanings with an open substitution.

The [correspondence proofs](results.md#what-does-the-direct-row-preserve)
compare the data path with the original grammar, including failed
checks. Codata uses the response view for its successor positions.

### How are mixed declaration slots checked?

The [allocation order](../Linea/Core/Mixed/Allocation.lean) for a
receiver is its type, observers, roll and one intro for each requested
seed level. There must be at least one method and one introduction.
Seed levels must be distinct within a receiver. An introduction can use
a seed in a larger universe while the [observation result](../Linea/Core/Mixed/Signatures.lean)
must fit at the receiver level. Fixed annotations see only
earlier declarations. A direct successor has no field for changing its
owner. Each observer takes the receiver once or allows reuse. Roll takes
one linear argument per method and groups alternatives after the erased
prefix. Intro takes a reusable transition per method and one linear seed.

A layer can refer to an earlier data instance. In
[the Pair example](../CoreTests/Mixed/Pair.lean), the result uses a pair
at levels zero and zero. For a seed at level one we need a second pair
at zero and one. Only the second field contains a successor. Changing
the first level would produce the wrong instance even though both levels
started equal.

[Dependencies](../Linea/Core/Mixed/Dependencies.lean) collects these
demands by declaration origin, complete level tuple and carrier position.
It resolves the linear eliminator at the destination answer level.
Repeated demands share the same earlier allocation. The input is a
finite table with explicit keys and evaluated instances. A missing
instance, ambiguous identity or missing mode fails loading. This pass
does not infer the parameters of a universe scheme.

[Marking](../Linea/Core/Mixed/Mark.lean) inspects the formal parameter
before substituting a concrete type. A field can return a successor
after any finite number of replies. A later domain or index cannot
inspect a marked field. The source and destination must agree on the
ordinary domains, constructor order, grades and indices. A field taking
a successor as input is legal in ordinary data but rules out this use.

Try [declaring a receiver](codata.md) in a surface file or
[using that environment with explicit Core](explicit-core.md#which-declarations-can-i-use). See
[what the table checks](results.md#what-does-a-mixed-table-check)
for the conditions on the resulting Core declarations.

### What does an observation map do?

The [generator](../Linea/Core/Mixed/Action.lean) works on ordinary Core
terms. It forwards a fixed function unchanged. For a request it binds
the caller's argument, applies the offer to that variable and continues.
For a layer it uses the earlier data eliminator and reconstructs the
same constructor at the destination. A method supplies both the original
payload and the continuation. Only marked fields get the callback.

For instance, a Read branch holding a function `k` returns a function
whose body is `g (k a)` on reply `a`. If the successor is indexed, the
same `a` also selects the erased index passed to `g`. When the carrier
types happen to coincide, skipping `g` can still change the next reply.
See the [same-type mutation](../CoreTests/Mixed/LayerAction.lean)
and the [generation results](results.md#does-every-loaded-table-generate-actions).

### When does an observation compute?

In the [dispatcher](../Linea/Core/Mixed/Code.lean), the last
argument of an observer is its receiver. The observer and producer
must belong together and both spines must have exactly the expected
grades. A request after the receiver is a separate application.
The saturated observation inside it can step.

* Observing a roll selects one of the stored values. Even an unknown
  function comes back unchanged.
* Observing an intro applies the selected transition to the current
  state and maps the result. Its callback retains the same intro,
  seed carrier and transitions. The producer supplies the parameters
  and current index, even if a raw observer spine uses different
  erased arguments.

The [open laws](results.md#what-can-an-open-observation-reduce-to) concern
one raw root. The [console example](../CoreTests/Mixed/LayerSteps.lean)
also follows compatible steps beneath applications. After an Off reply,
the generated continuation produces Write On. A branch with the same
inferred type that skips the callback produces Write Off.

## Why loading alone isn't enough

In [Negative.typed and Negative.cycle](../CoreTests/Declarations.lean),
a constructor wraps a reusable function from its own family D to Empty.
The method unwraps the function and feeds it a fresh wrapper around
itself. Starting with the eliminator applied to its own wrapper, one
dispatch and one function application return to the same term.

The raw table loads. The term has type Empty using even just the
function computation rule for conversion, and its usage check passes.
The family occurs inside a field type where only earlier declarations
are allowed, so admission rejects the table. This explains why the
[termination proof](metatheory.md#what-terminates-in-an-admitted-library)
needs admission even though finite preservation needs only loading.
