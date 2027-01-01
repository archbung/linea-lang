# Write a universe-polymorphic declaration

[All guides](README.md) · [Surface syntax](surface.md) · [Checking guarantees](results.md#what-does-checking-a-universe-scheme-establish)

Use a level parameter when one definition should work both on ordinary
values and on types. For example, a bit belongs to `Bit` in `Type`. The
type `Bit` itself belongs to `Type` in `Type 1`. A pair containing a bit
and a type therefore needs two independently chosen levels.

## Try a pair

Save this complete file as `Pair.linea` and run
`lake exe surface Pair.linea` from the repository root.

```linea
data Bit : Type where
  On : Bit

data Pair {u v : Level} (%0 A : Type u) (%0 B : Type v) : Type (max u v) where
  Mk : %1 A -> %1 B -> Pair {u} {v} A B

pair {u v : Level} : (%0 A : Type u) -> (%0 B : Type v) -> %1 A -> %1 B -> Pair {u} {v} A B
pair A B x y = Pair.Mk {u} {v} x y

#run pair Bit Bit On On
#run pair {0} {1} Bit Type On Bit
```

The first call chooses both levels as zero. Its result is
`Pair{0}{0}.Mk Bit Bit On On`. The second call chooses levels zero and
one and gives `Pair{0}{1}.Mk Bit Type On Bit`. The printed name
identifies the concrete owner. In source, put the level arguments
after the qualified constructor name. Ordinary erased parameters still
use the usual argument rules. The signature introduces the levels once,
so the equation starts with the ordinary parameters.

Try changing the family result from `Type (max u v)` to `Type u`.
Checking fails at the family declaration. The second field can be larger
than the first. Even omitting the run commands or making both levels zero
at each call cannot repair this declaration. Restore the maximum to fix it.

## Read the syntax

- A declaration can bind a group such as `{u v : Level}` after its name.
  These parameters are separate from term variables. They have no grade
  or runtime argument. There is no quantification over levels inside a type.
- `Type` abbreviates `Type 0`. Write `Type u`, `Type (suc u)` and
  `Type (max u v)`. A universe at level u belongs to its successor.
  An unconditional equality holds for every natural assignment. For example, `max u 0`
  equals `u`. A type in `Type u` cannot be used directly as a type in
  `Type (suc u)`.
- Omit the entire group of levels to choose zero for every parameter,
  even in a polymorphic definition. For example, the signature of
  `pair` above must spell out `Pair {u} {v}` to pass its own levels along.
  Linea never infers a higher level from an argument's type.
- Once you write a level, supply one braced expression per level parameter
  in order. For example, `Pair {0} Bit Bit` is missing a level. Write
  `Pair Bit Bit` or `Pair {0} {0} Bit Bit`. The order matters.
  `Pair {0} {1}` and `Pair {1} {0}` have equal result levels and distinct
  parameters. Use `Pair.Mk {0} {1}` for the first owner. In a single file,
  qualify constructors of your own polymorphic families at every level.
  Recursive fields must refer to the same instance.
- A local variable can shadow a declaration.
  For example, in `test step = step` the body uses the argument, so the
  scheme has no dependency on an earlier definition named `step`.
  In `\(T : T) -> T`, the annotation sees the outer `T` and the body
  sees the parameter. The outer name is visible again after the lambda.
  A local binder must be a plain name. Writing a level application in a
  binder position or applying levels to that local is an error.
- Braces after a name can also supply a [hidden term](surface.md#hidden-arguments).
  A numeral, a level parameter in scope, `suc` or `max` starts a level
  expression, including inside parentheses. In `List.Nil {Bit}`, `Bit`
  is the hidden element type and the level defaults to zero.
  `List.Nil {0} {Bit}` supplies both explicitly. A named argument
  like `{A = Bit}` always supplies a term.
- An eliminator accepts an optional final level for its motive after the
  owner's levels. `List.elim {1} {0}` folds a large list to a small result.
  `Bit.elim {1}` lets an ordinary bit choose a type. Omitting the result
  level selects the family level. The choice of `.elim`, `.elimW` or
  `.elim0` still determines scrutiny. Only a singleton with no fields
  permits erased scrutiny.
- [Codata](codata.md#build-an-alternating-stream) has a separate level
  for the state used by `intro`. For instance, `Stream.intro {0} {1}`
  builds a small stream from a state type in `Type 1`. The observer still
  takes just the stream level, as in `Stream.head {0}`. For `intro`,
  either omit all levels or specify the owner levels followed by
  the state level. `Stream.intro` means `Stream.intro {0} {0}`.
- Put `data` and `codata` before signed equations and all `#run` commands
  last in a single file. For transparent exports, see [modules](modules.md).

## Use the library

```sh
lake exe surface --prelude examples/universes.linea
lake exe surface examples/successor.linea
```

The first command loads [the prelude](standard-library.md#how-the-prelude-is-built)
and [a client](../examples/universes.linea) in the same table. It checks
small and large pairs, dependent sums, identities, lists and indexed
vectors together. The two uses of `identity` in `both` can share a
definition when their levels coincide. Each linear input is still spent
once. The final three results are `Nat`, a singleton vector containing
`Bit`, and `On`.

At level zero, the prelude uses short names. For example, the result
of `#run pair Bit Bit On Off` prints as `Mk Bit Bit On Off`.
Use a qualified name when several constructors share a name, as in
`List.Cons` and `Vec.Cons`. Higher instances always need the family name,
as in `Pair.Mk {0} {1}`.

The same client uses `repack` to change just the second field of a pair.
Its input and output levels are `max u v` and `max u r`. In a layout
where `v` already equals `max u v`, the checker can use `v` for that
first maximum. Other layouts still need their own justification. Try
changing `{max u r}` in the eliminator to `{u}`. The scheme must also
work when `r` exceeds `u`, so the checker rejects the change.

The second command checks [a standalone producer](../examples/successor.linea).
The package hides its seed type and supplies a reusable step and close
operation with a single-use seed. The consumer observes `On`, stores the
repackaged successor in `List {1} Source`, and folds that list directly
to `Bit`. Its three results end in `On Off`, `On` and `Off`. Changing the
transition to retain the old state still type-checks and changes the first
answer to `On On`.

The package's continuation returns a type in `Type 0`. Storing a successor
inside the continuation works. Asking that same continuation to return
`Pair {0} {1} Bit Source` fails because the pair lives in `Type 1`.
This restriction comes from the chosen continuation type. Compare
[a native receiver](codata.md#reply-to-a-request) that returns its
successor inside an earlier data type.
The example checks finite observations. It gives no guarantee about host
custody, physical reads or productive recursive definitions.

## Know the checking boundary

[The loader](../Linea/Surface/Universes.lean) validates each quantified
declaration, even unused ones. It follows earlier dependencies, considers
coinciding argument levels and checks the resulting layouts symbolically.
The concrete client then gets a finite table with ordinary Core admission
and checking. See [the proofs and their assumptions](results.md#what-does-checking-a-universe-scheme-establish)
and [the source tests](../CoreTests/Universes.lean).

The symbolic checker can miss valid programs. It needs a visible function
type at applications and looks for common beta reducts when comparing
types. A failure to establish a symbolic type leaves full Core conversion
open. The command uses 128 search steps, accepts decimal level literals
through 1024 and allows seven potentially coinciding expressions per
symbolic comparison set. Exceeding a search limit reports exhaustion
(exit 2). This leaves the result undecided. Assignments in the theorem
range over all natural numbers. The number of dependency instances and
partitions can grow rapidly. If each definition requests at most r earlier
ones and the longest chain has d edges, one root requests at most
1 + r + … + rᵈ instances, counting repeated paths. Data recursion stays
within one instance. In the [branching test](../CoreTests/Universes.lean),
two calls per definition produce 15 distinct instances at depth four when
the levels differ by one at every step. Doubling the offset at each step
produces all 31. This count bounds instance requests for one root. It
does not bound the size of expanded terms or the work of checking all
possible partitions.
