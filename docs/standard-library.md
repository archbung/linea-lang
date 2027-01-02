# Standard library

[All guides](README.md)

Use [explicit imports](modules.md#start-with-an-entry-file) to depend on
individual files without opening the prelude. For example, run
`lake exe surface --entry examples/imports/box/Main.linea .`.

## Import the libraries

From the checkout root, supply `.` as the source root. These clients
use the ordinary files in [Std](../Std) and [Prelude](../Prelude).

```sh
lake exe surface --entry examples/imports/pull/Main.linea .
lake exe surface --entry examples/imports/replace/Main.linea .
lake exe surface --entry examples/imports/handler/Main.linea .
lake exe surface --entry examples/imports/source/Main.linea .
lake exe surface --entry examples/imports/reverse/Main.linea .
lake exe surface --explicit Std/*.linea Prelude/*.linea
```

- [Pull](../examples/imports/pull/Main.linea) observes a reusable stream,
  then compares 1, 0 and 3 pulls with a batch of 4. Each sequence
  On Off On Off is printed as unary 21, using the bits in little-endian
  order and a final 1 to mark length. Both successors give On.
- [Replacement](../examples/imports/replace/Main.linea) prints Off, Off,
  Off and On. The first two flags detect a recycled key even if the
  same owner and vector come back.
- [Handlers](../examples/imports/handler/Main.linea) imports two different
  Eff definitions. Its flag and fetched bit are On and Off. Only
  `Std.Rows` supplies the generated row combinators. Write one import
  for that dependency and qualify its Eff type. An imported effect's
  public declaration supplies operation order, arity and indexed
  constructor types. A seal hides the operation syntax as well.
  With a Rows import, an equation ending in `= do`, `= handler E where`
  or `= handle E m with` followed by an indented block selects notation.
  Keep ordinary function arguments on the header line or use parentheses.
- [Source](../examples/imports/source/Main.linea) passes a bit to an
  indexed handler. Both the resume and cancellation path consume the
  successor exactly once. Expect On and Off.
- [Reverse](../examples/imports/reverse/Main.linea) and the whole-library
  check succeed silently. The [cancellable client](../examples/imports/console/Main.linea)
  uses a distinct Step type with a decision on every reply. Checking
  either client grants no access to a console.

The root-level standalone libraries remain available for the earlier
examples. Use the module files for these clients. The [regression
suite](../scripts/test_library_imports.py) also exercises wrong indices,
reordered handlers, duplicate usage and hidden operations.

## Standalone files

The prelude supports both [small and large types](universes.md#use-the-library).
Use it with [the effects library](effects.md) to compose requests
or [the coinduction library](coinduction.md) to pull a finite prefix
from a stream.

The [prelude modules](../Prelude) declare Empty, Unit, Bit, Nat, Sigma,
Id, Ur, List, Vec, Fin, Tree and Pair. Check the whole library with
`lake exe surface --check-prelude`. To use it, write signed definitions in
a separate file and run `lake exe surface --prelude examples/prelude.linea`.

```linea
twoBits : Pair Bit Bit
twoBits = dup Bit (MkUr On)

oneBit : Vec Bit (Succ Zero)
oneBit = singleton Bit Off
```

`dup` consumes the Ur wrapper once and uses its unrestricted field
twice. Forming `MkUr {A} x` requires permission to reuse `x`. A linear
`x` alone will fail. Qualify `List.Cons` and `Vec.Cons` even when the
expected type is known.

## Choose a pair type

[Pair](../Prelude/Pair.linea) stores two independent fields. Build one
with `Pair.Mk`, `mkPair` or `pair`. Open it with `Pair.elim`.
For example, `Pair Bit Bit` means `Pair {0} {0} Bit Bit`.
`Pair {0} {1} Bit Type` can hold a bit and a type.

Use [Sigma](../Prelude/Sigma.linea) with `Pack` and `Sigma.elim`
when the second field's type depends on the first. Even for a constant
family, `Sigma A (\_ -> B)` and `Pair A B` are distinct types. To
move between them, unpack the fields once and rebuild the result.
For example, append this definition to the file above.

```linea
asSigma : (%0 A : Type) -> (%0 B : Type) -> %1 Pair A B -> Sigma A (\_ -> B)
asSigma A B p =
  Pair.elim A B (\_ -> Sigma A (\_ -> B)) (\x y -> Pack x y) p
```

`#run asSigma Bit Bit twoBits` produces a `Pack` with two `On` fields.
Replacing the body with `p` fails because the result must be a `Sigma`.

## How the prelude is built

The [manifest](../Linea/Prelude.lean) lists the source modules in dependency
order. For example, [Vector](../Prelude/Vector.linea) imports
[Nat](../Prelude/Nat.linea) as `N` to refer to `N.Nat.Succ` in the result
index of `Vec.Cons`. Removing the import fails even when Nat appears
earlier in the manifest.

[Modules.linked](../Linea/Modules/Assembly.lean) checks the closed,
transparent modules and their [polymorphic declarations](universes.md)
with an empty starting library. [Library](../Linea/Library.lean) checks
them again after [opening the declared imports](../Linea/Prelude.lean),
so clients can use short names such as `Succ`. Anonymous equations must
check in both views.

The concrete tables must agree on the type at every declaration slot,
constructor argument visibility and each named definition's type, body
and argument visibility. Clients can then request additional instances.
For example, `List Bit` and `List {1} Type` select two families from
one declaration. The [projection tests](../CoreTests/PreludeLevels.lean)
exercise import scope and detect a missing level argument that checking
only at zero would miss.

Run `lake build` and `lake exe surface --check-prelude` to print the
families and named definitions. Run `lake test` for the
[interface tests](../CoreTests/Prelude.lean) and
[fold equations](../CoreTests/FoldNat.lean). When adding a file,
update both `Prelude.sources` and the inputs of `Standard` in
[lakefile.toml](../lakefile.toml).

## Fold a natural number

Use `foldNat` to consume a seed once while repeating a step. Run
`lake exe surface --prelude examples/fold-nat.linea` to check this
[addition example](../examples/fold-nat.linea).

```linea
add : %1 Nat -> %1 Nat -> Nat
add x y = foldNat Nat x (\_ acc -> Succ acc) y
```

The step receives the erased predecessor and the linear recursive
answer. It can run many times, so it cannot capture a linear seed.
The generated `Nat.elim` also requires a reusable base case. In the
[Fold module](../Prelude/Fold.linea), `foldNat` builds a function of type `%1 A -> A`.
The base is the identity. Each successor composes the step with the
previous function. The final function takes the seed once.

Two anonymous proofs at level zero use `Refl` to check the equations for any seed
`z`, step `s` and predecessor `k`. At zero the result is `z`. At
`Succ k` it is `s k (foldNat A z s k)`. The proofs use erased
parameters. [Usage tests](../CoreTests/FoldNat.lean) check the live
definition separately and reject a missing seed allowance.

## Prove two linear programs equal

Run `lake exe surface --prelude examples/choice.linea`. In the
[example](../examples/choice.linea), `direct` selects between `f (g x)` and
`g (f x)`. The other program, `late`, selects a composition operator
before supplying `f`, `g` and `x`. Each uses all four inputs linearly.

```linea
same : (%0 x : Bit) -> (%0 f : Endo) -> (%0 g : Endo) -> (%1 b : Bit) ->
       Id Bit (direct x f g b) (late x f g b)
same x f g b =
  Bit.elim (\c -> Id Bit (direct x f g c) (late x f g c))
    Refl Refl b
```

Freeze the data bit `x` and the two functions. With `b = Off`, both
results compute to `f (g x)`. With `b = On`, both give `g (f x)`.
While `b` is unknown, `direct` waits with two **results** as alternatives.
`late` waits with two **functions** as alternatives, with the arguments
still outside the choice. Computation cannot push those arguments into
the branches. The [open comparison checks](../CoreTests/Choice.lean)
also show why replacing `late` with `passed` makes the test easier.
Applying the waiting selector to `b` recovers the original call.

Only the selector bit is live in this proof. Each branch checks by reflexivity
once the bit is known. With the bit open the programs have distinct
normal forms. [`Tests.Choice.beyondConversion`](../CoreTests/Choice.lean)
proves this for the two Core bodies under library loading. A separate
test checks that the file elaborates to those bodies.

`passed` supplies both alternatives before passing the selector to
another function. Passing the [bare selector](../examples/bare-selector.linea)
first fails usage checking. Its ordinary function type cannot express
the shared allowance for the two arms.

## Return a mirrored tree with a proof

Run `lake exe surface --prelude examples/mirror.linea`. The
[example](../examples/mirror.linea) mirrors a tree of any depth and
returns evidence that mirroring the result gives the original tree.

```linea
checkedMirror : (%0 A : Type) -> (%0 k : Nat) -> (%1 t : Tree A k) ->
                Sigma (Tree A k) (\u -> Id (Tree A k) (mirror A k u) t)
checkedMirror A k t =
  Pack (mirror A k t) (involution A k t)
```

Ignore the common depth and type arguments for a moment. Write
`M` for mirror. Follow one fork using the second anonymous equation.

```text
Fork left right
    → Fork (M right) (M left)
    → Fork (M (M left)) (M (M right))
```

Each arrow represents one whole mirroring operation. The children are
back on their original sides. The two smaller proofs identify their
contents with `left` and `right`. In `forkEq` the inner replacement
fixes the left child, then the outer one fixes the right child.

The tip and fork equations specify which function we mean. Returning
the input unchanged would also be an involution, but fails the fork
equation on unknown children. [The identity control](../CoreTests/Cases.lean)
checks both outcomes. In the induction, the child proofs and tip payload occur only
in erased positions. A live induction would have to consume them.
`involution` supplies the induction as the erased argument of `Id.elim0`.

[Open tests](../CoreTests/Mirror.lean) check the proof with an empty
budget and the pair with one allowance for the tree.
`Tests.Mirror.residuals` uses quantitative substitution and preservation.
Given the open check, a typed substitution fixing declarations into a
valid context and an allowance for the tree image, every finite reduct
keeps that allowance and the substituted result type.

## Sort records without losing ties

Run `lake exe surface --prelude examples/sort.linea`. The
[sorter](../examples/sort.linea) takes a reusable comparator that consumes
both arguments once. Insertion returns a linear function, so the
incoming record stays outside the reusable step. `byBit` puts Off first
and keeps the left record first on ties. The last equation checks that
`On x, Off y, Off z` becomes `Off y, Off z, On x` for unknown payloads.

[Tests.Sorting.client](../CoreTests/Sorting.lean) generates Linea source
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
of these witnesses concerns one encoding.

### Prove stability for an unknown vector

The Linea proof [`sortStable`](../examples/stability.linea) quantifies
over the payload type, length and whole vector. All three are erased.

```linea
sortStable : (%0 A : Type) -> (%0 n : Nat) -> (%0 xs : Vec (Row A) n) ->
             Id (Bins A) (bins A n (sortBits A n xs)) (bins A n xs)
```

`push` puts one payload at the front of its key's list. Exchanging
`On x` with `Off y` adds to different lists, so either order gives the
same bins. The other three key pairs keep their original order.
`insertLaw` proves by vector induction that inserting any row has the
same effect on the bins as putting that row at the front. Its induction
hypothesis accepts **any** incoming row because the comparison chooses
which row goes into the tail. A second induction applies this law to
the sorted tail and uses its stability under `push`. As with the mirror
proof, `evidence` uses `Id.elim0` to transport reflexivity along an
erased argument. The induction goes in that argument, so the proof
requires no live copy of the vector.

Run `lake build CoreTests.Sorting.Stability` to check the proof.
[The test](../CoreTests/Sorting/Stability.lean) concatenates `sort.linea`
and `stability.linea` and checks them against the prelude with 512 probes
per normalization. The command-line default of 128 runs out in
`exchangeKeys`. This limit concerns the checker search. The statement
has no length bound. The test checks the open proof again against a
separately assembled Core type at zero allowance. Reflexivity alone
fails on the unknown input. For the input `On x, Off y, Off z`, track the payloads as distinct labels.

| Proposed output | Ordered | Permutation | Off list | On list |
| --- | --- | --- | --- | --- |
| Off y, Off z, On x | yes | yes | y, z | x |
| Off z, Off y, On x | yes | yes | z, y | x |
| On x, Off y, Off z | no | yes | y, z | x |

The [reverseTies control](../CoreTests/Sorting/Stability.lean) tests
the first two outputs. Only the second fails the bins equality.
The third row explains the converse limitation. Leaving the input
alone preserves both lists even when the keys are out of order.

### Relate finite encodings to Core reductions

In Lean, [`correct`](../CoreTests/Sorting/Rows.lean) proves order,
permutation and preservation of both tie blocks for the stable
partition of every finite key list. [`Code.computes`](../CoreTests/Sorting/Computation.lean)
connects the sorter to that partition by induction using nine open
equations checked on the source definitions. In a loaded library
where the data heads cannot dispatch, `Code.reduces` uses normality
on variables and substitution to obtain a reduction to that output.
The proof needs no search bound on the list or its payloads.

Given an open call judgment, conversion to the encoded call and
these same hypotheses, [`paths`](../CoreTests/Sorting/Budgets.lean)
allows a typed substitution fixing declarations into a valid context.
Each payload image must pay its own shared demand. Every finite reduct
and a common reduct with the output retain the type and the sum of
those allowances. `specializeProof` preserves each checked proof's
zero allowance.

[`Source.complete`](../CoreTests/SortingIntegration.lean) builds those
judgments for the quoted program on the 55-slot prelude. Start with
a valid telescope, a small payload type and any finite list of literal
bit keys. For each payload that occurs, give a term of that type and
an allowance covering its demand. Count repeated occurrences separately.
The proof substitutes the terms in [open templates](../CoreTests/SortingTemplates.lean)
and inducts over the input and the [permutation](../CoreTests/SortingPermutation.lean).
It proves a directed path to the stable partition. Each finite reduct
joins that output at the summed allowance.

The same call occurs in [order](../CoreTests/SortingScan.lean),
permutation and [stability](../CoreTests/SortingBins.lean) judgments.
The permutation witness also works at the encoded output. Each live
observation of the grouped payloads is funded separately. The three
witnesses themselves have zero allowance. `Source.ties` instantiates
the result with three unknown linear payloads. These are scoped
judgments. The source generator and printer have separate finite tests.

## Use one judgment throughout

[`Joint.checked`](../Linea/Core/Mixed/Joint.lean) takes a quantitative judgment
for any admitted library and valid locals. It supplies a successful
decision and certificate, strong normalization, total evaluation and
uniqueness of the source normal form. Graph membership quantifies over
realizing locals. Source reducts keep the type and budget. A path of
`k` contractions gives at most `k` runtime contractions, since steps in
annotations can disappear. All finite paths from the erasure retain
payment and any two join. The weak observation clause takes a typed
closing store with paid live images and counts reads plus residual work.

[Client proofs](../CoreTests/Joint.lean) apply this result to the fold,
both open choices and their identity proof, and the mirror functions
and bodies. For example, the direct base puts the seed in a reusable
method and fails at one. Supplying the seed after recursion succeeds.
[Quotation](../CoreTests/Reify.lean) constructs syntax. Regression tests
compare it with the loaded programs. Lean checks the judgments again.
An open judgment by itself supplies neither a realizing environment
nor a store of closed declarations for a machine run.

## Check the library from Lean

For Lean clients, import [`Linea.Library`](../Linea/Library.lean). Lake tracks
the prelude as a build input. Use `Library.preludeFile ()` for the level-zero
table or `Library.preludeAt` to set a custom fuel bound. `Library.check`
checks a client string and `Library.checkBytes` takes bytes. Both return
the checked `Source` on success. For the client's scheme certificates
as well, pass bytes to `Library.checkFile`. Higher levels can add slots
to the client's table.
Plain `surface FILE` still starts empty.
The Core target `lake build Linea.Core` remains independent.

[Signature tests](../CoreTests/Prelude.lean) compare all 55 generated types
and names in order. [Open equations](../CoreTests/PreludeEquations.lean)
check 36 distinct eliminator and constructor pairs with certificates at
both endpoints. The tests also abstract the locals at their actual
grades, print and parse each closed request and check the evaluation.
Empty contributes no equation. Its two eliminators stay neutral under
the binders. [Conversion tests](../CoreTests/PreludeConversion.lean)
distinguish transport along Refl from a neutral proof, and check index
errors, branch usage and replay addresses. These are finite regressions.
The declaration checker alone would also admit a different Vec whose
Cons preserves the length.
