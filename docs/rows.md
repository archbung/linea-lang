# Pass a handler to a program

[Guides](README.md) · [Single-signature Eff](effects.md) · [Layout examples](handlers.md)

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
