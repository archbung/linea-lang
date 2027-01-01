# Write and use codata

[All guides](README.md) · [Declaration syntax](surface.md#declare-codata) · [Universe levels](universes.md)

A `codata` declaration lists the questions a client can ask. Each
question is an **observation**. The value it acts on is the **receiver**.
An answer can include another receiver, so the client can continue.

## Store an answer or compute it

Run `lake exe surface examples/codata/box.linea` from the repository
root. Here is the [complete file](../examples/codata/box.linea).

```linea
data Bit : Type where
  Off : Bit
  On : Bit

codata Box : Type where
  get : %1 Box -> Bit

#run Box.get (Box.roll On)
#run Box.get (Box.intro Bit (\b -> b) Off)
```

The last two lines of output are `On` and `Off`. The declaration gives
you three operations.

- `Box.get` consumes a box once, as the `%1` on its receiver requires.
- `Box.roll` stores the answer. Asking for it returns exactly what you
  supplied.
- `Box.intro` takes a state type, a transition and a starting state
  (the **seed**). Here the state is a bit. When you ask for the answer,
  the identity transition returns the seed.

Try removing `%1` from the signature of `get`. This intentional error
leaves the receiver grade unspecified. Restore `%1` to consume the box
or write `%w` to require a reusable box.

## Build an alternating stream

Run `lake exe surface examples/codata/bits.linea`. This
excerpt from [bits.linea](../examples/codata/bits.linea) uses the same
`Bit` declaration.

```linea
codata Stream {u : Level} (%0 A : Type u) : Type u where
  head : %w Stream {u} A -> A
  tail : %w Stream {u} A -> Stream {u} A

flip : %1 Bit -> Bit
flip b = Bit.elim (\_ -> Bit) On Off b

bits : Stream {0} Bit
bits = Stream.intro {0} {0} Bit Bit (\b -> b) flip On

#run Stream.head {0} Bit bits
#run Stream.head {0} Bit (Stream.tail {0} Bit bits)
```

The last two lines are again `On` and `Off`. This time the second answer
comes from the **successor**. Both observations require a reusable
stream. The closed definition `bits` satisfies that requirement. Passing
a linear stream variable to either observation would fail usage checking.

Read the arguments of `Stream.intro` from left to right.

| Arguments | Meaning |
| --- | --- |
| `{0} {0}` | Level of the stream parameter, then level of the state type |
| `Bit Bit` | Element type, then state type |
| `(\b -> b) flip` | One transition per observation, in declaration order |
| `On` | Initial state |

Here both levels default to zero. Omitting the braced zeros in
the type and definition of `bits` and in both `#run` expressions
gives the same answers. Keep the level parameter in the declaration of
`Stream` so it can also hold elements of higher types.

Each transition must be reusable, so it cannot capture a linear
variable. It receives a state to use once on each call. The first
transition returns an element. The second returns a new state, which
`intro` wraps in a stream with the same transitions. Thus `tail` moves
from seed `On` to seed `Off`, and `head` reads that new seed. No
transition needs to call itself.

For a stream whose tail you already have, `Stream.roll {0} Bit On bits`
stores both answers directly. Supply all the alternatives together.
The caller selects one observation per use of the receiver. The
[usage checker](results.md#how-much-can-an-observation-use) checks
alternatives against the same allowance. For two fields returned
together in one answer, it adds their costs.

## Reply to a request

Run `lake exe surface examples/codata/console.linea`.
In this excerpt from [console.linea](../examples/codata/console.linea),
the producer can finish with a bit or ask the client for one.

```linea
data Step {v : Level} (%0 X : Type v) : Type v where
  Done : %1 Bit -> Step {v} X
  Read : %1 (%1 Bit -> X) -> Step {v} X

data State : Type where
  Waiting : State
  Received : %1 Bit -> State

codata Console : Type where
  observe : %1 Console -> Step {0} Console
```

1. The file starts a console with `Console.intro State step Waiting`.
   The transition consumes a `State` and returns `Step {0} State`.
2. `Console.observe` consumes the console. The transition chooses
   `Read`. Linea wraps the continuation so a reply produces a new
   `Console`. The client sees `Step {0} Console`.
3. The client uses the continuation once, passing `On`. The new
   console has state `Received On`. Observing it produces the final
   line `Step{0}.Done Console On`.

The input bit here comes from a Linea expression. For actual byte I/O,
see [Console programs](console.md).

## Design an observation

Write the full receiver with its declared levels and parameters.
For an indexed family, bind the erased current index first. For
example, given the earlier `Bit`, this declaration excerpt lets the
caller choose the next index.

```linea
codata Cursor : %0 Bit -> Type where
  move : (%0 i : Bit) -> %1 Cursor i -> (%1 b : Bit) -> Cursor b
```

The starting receiver must be at `i`. The successor may change the
index to `b`. An indexed `intro` takes a state family. Each transition
takes its own erased current index and a state at that index. Supply
the starting index just before the seed. On an observer or `roll`,
supply the current index after the family parameters. See the
[indexed response test](../CoreTests/CodataLevels.lean) for a case
where the next index depends on a reply.

The result determines where Linea must turn states into receivers.

- **No successor.** The whole answer passes through unchanged, even
  a function such as `%1 Bit -> Bit`. If the transition returns a
  variable `h`, the observation yields `h` itself. The
  [open equations](../CoreTests/Codata.lean) test this inside types.
- **Direct successor.** A transition returns a state in place of the
  receiver. Arguments before the successor, like `b` above, let the
  caller make a request. Their types must be independent of the
  receiver. For example, a second `Box` input in
  `get : %1 Box -> %1 Box -> Bit` is rejected. Remove the second
  input to recover the original `get`.
- **Successor inside data.** Use a fully applied earlier nonrecursive
  `data` family such as `Step`. Give the receiver type or indexed
  family as exactly one parameter with its own level parameter.
  Constructor fields can return it directly or after replies. A
  field accepting it as input, a later field depending on a successor
  field or another layer around it falls outside the supported forms.

The index type, request domains and answers must fit in the receiver's
universe. The state has its own level. On `intro`, omit all levels for
zero or supply the declaration levels followed by the state level.
For example, `Console.intro {1}` takes a state type `S` in
`Type 1`, a transition returning `Step {1} S` and a seed of type `S`.
The client still observes `Step {0} Console`.

See [how Core checks the declarations](declarations.md#how-are-mixed-declaration-slots-checked)
and [what survives a pause](results.md#what-survives-a-pause-between-observations).
These examples inspect finite sequences of observations. They use
ordinary total definitions. Agreement on observed answers does not
add a conversion rule equating producers.

Next, [pull a prefix and resume](coinduction.md) with the library.
