# Pass a handler to a program

[Guides](README.md) · [Single-signature Eff](effects.md) · [Layout examples](handlers.md)

See [ordinary library imports](standard-library.md#import-the-libraries) for a multi-file client.

The [ordered library](../Rows.linea) uses the prelude List. It has its
own Eff definition. Load it separately from Effects.linea. Build with
`lake build`, then run this from the checkout root.

```sh
cat examples/rows/signatures.linea Rows.linea examples/rows/fetch.linea > .lake/build/fetch.linea
.lake/build/bin/surface --prelude .lake/build/fetch.linea
```

## Choose the implementation

In [the declarations](../examples/rows/signatures.linea) each effect
is an ordinary family indexed by its reply type. The constructor
`From : (%1 n : Nat) -> Fetch (Vec Bit n)` fixes the length of the
reply. The [client](../examples/rows/fetch.linea) takes a value of
type `Handler Fetch`. Passing `fill On` returns a singleton containing
On. Passing `fill Off` gives Off at the same length. Replace
`repeatBit b n` with `repeatBit b (Succ n)` to see a type error.

A handler works at every small answer type X. It takes one request
of type E B and a continuation that consumes a B to produce X.
`install` adds that handler to the front of the environment for the
duration of a computation. The environment can be used repeatedly,
so a handler installed there cannot capture a linear ticket. The
continuation itself is linear. The computation and the final return
path may each own a resource.

## Choose the occurrence

Replace fetch.linea in the input list above with
[orders.linea](../examples/rows/orders.linea). The same `both` accepts
two paths into an arbitrary row. Reversing the order of installation
and adjusting both paths still gives On paired with Zero. The ordered
lists remain different indices. There is no search or permutation rule.

For two Readers of Bit, `Here tail` selects the inner On and
`There (Reader Bit) tail (Here empty)` selects the outer Off.
The first output, Off, comes from a different arrangement.
`handleWith` lets an inner handler explicitly select the outer one.

## Carry state through a request

[State](../examples/rows/state.linea) uses the answer type `Bit -> X`
to thread a bit through the remaining program. Its environment has
one outer Fetch handler. The adapter `relay` passes the updated state
to the continuation after the outer handler replies. The final pair
contains On and a singleton containing Off. Changing the adapter to
restore Off loses the update even though the program still checks.

[Three equations](../examples/rows/laws.linea) check left and right
unit and associativity by reflexivity under `runRows` for each row,
answer type, environment and linear return path. They make no claim
about handlers commuting. [Process tests](../scripts/test_rows.py)
check the examples, including the deliberately lost update.

## Write effects directly in a surface file

With `lake build` complete, run the [signed example](../examples/rows/native.linea).

```sh
.lake/build/bin/surface --prelude examples/rows/native.linea
.lake/build/bin/surface --prelude examples/rows/scope.linea
.lake/build/bin/surface --prelude examples/rows/nominal.linea
```

Start with `using Effects` on a line by itself. This opts one file into
the ordered library. Declare each effect before the definitions.

```linea
effect Fetch where
  from : (%1 n : Nat) -> Vec Bit n
```

Each effect becomes a distinct data family with one erased reply index.
An operation becomes a constructor whose result fixes the reply. The
[Light example](../examples/rows/nominal.linea) rejects a Switch
operation where a Light request is needed even though both return Bit.
Parameterize an effect with erased binders as in
[the two Readers](../examples/rows/scope.linea). Supply a parameterized
effect in parentheses where a single name would go.

Here is the central block from the signed example.

```linea
client : Eff full (Pair Bit (Vec Bit (Succ Zero)))
client = do
  b : Bit <- request Flag (Here device) ask
  xs : Vec Bit (Succ Zero) <- request Fetch (There Flag device (Here empty)) (from (Succ Zero))
  pure (Pair.Mk b xs)
```

Write the effect, membership path and operation after `request`.
The binding supplies the expected reply type and the signature supplies
the row. A binding can also take an ordinary computation after the arrow.
End the block with `pure value` or a computation in that row.
Each binding consumes its reply once. A reusable handler can itself be
returned from a function.

```linea
fill : Bit -> Handler Fetch
fill b = handler Fetch where
  from n k -> k (repeatBit b n)

local : Eff device (Pair Bit (Vec Bit (Succ Zero)))
local = handle Flag client with
  ask k -> k On
```

The inline form installs the head handler and leaves the declared tail.
Write one clause per operation, in any order, with a name for each
argument followed by the continuation. The first example returns pairs
containing On and the two different vectors. The second returns On and
Off. The third returns On.

[Expansion](../Linea/Surface/Effects.lean) runs before specialization.
Use these blocks as whole equation bodies, with one operation, binding
or clause per indented line. Use the explicit library functions in nested
expressions. The forms require signed definitions. Keep the generated
library names in scope. The separate [finite frontend](handlers.md)
still supports inferred closed programs.

## Scope a close and branch on a pure choice

Run `.lake/build/bin/surface --prelude examples/rows/scoped.linea`.
The first line `using ScopedEffects` adds [control operations](../Scoped.linea)
to the ordered library.

In [this example](../examples/rows/scoped.linea), `openEach` accepts two
different handlers. The first picks Off. The second resumes with both
bits and returns two independently acquired tickets. Each branch of
`choose` consumes a single Bit. Its enclosing function must be reusable
and produce `Eff empty A`. Closing over an existing linear ticket fails.
So does returning a computation whose row merely mentions a device,
even if the branch sends no requests. A single device operation can
still occur outside the choice. The result contains the pair and On.

The check applies at this library boundary. It does not prohibit an
author from writing two explicit reads, or from returning a pure value
that another program later interprets as instructions.

`finally` takes custody of the ticket separately from the computation.
When the computation returns an Exit, the join consumes the ticket
and runs the finalizer. Nesting joins releases the inner ticket first.
A Cancel delivered to `onReply` produces a stopped exit and skips the
ordinary next action. The skipped action must therefore be reusable.
Both exits in the test record the rejection from the outer close.
An unconfirmed cleanup dominates a rejection, which dominates success.
This report describes the provided finalizers. A caller could supply a
different finalizer, and this library alone cannot ensure a host wait
ends or an external write commits.

The Linea equations `stopClose` and `returnClose` check that recording
one more result preserves the kind of exit and combines both statuses.
They quantify over earlier and later cleanup results. They assume an
exit has already been obtained.

## Take a ticket through a device wait

Use [the console example](../examples/rows/console.linea) with
[the console runner](console.md#cancel-with-source-cleanup). Its
`using ConsoleEffects` header supplies the scoped library and
[device interpreter](../ConsoleRows.linea). The local Acquire
handler produces the outer ticket. The two `finally` calls own their
tickets while the body waits for a byte. A normal reply can start
the echo. A cancellation skips it and enters the same joins. In either
case the inner ticket supplies B and the outer one supplies A.

`interpret` installs Device at the native result type `R`. Each method
rolls one Step, giving its linear continuation to the host. Calling
`advance` observes that step. A pending read receives `Decision Answer`
and a pending write receives `Decision Ack`. Only `Resume` contains
a reply. The console uses the same ordinary lists and paths as pure
clients. The empty handler environment type is called `EmptyEnv` to
leave `End` available for the console's end-of-input constructor.
