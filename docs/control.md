# Delimit a computation in Linea

[All guides](README.md) · [Ordered effects](rows.md)

Run [a choice](../examples/control/split.linea) and keep one resource
outside the repeated work. From the repository root after `lake build`, run

```sh
cat Delimited.linea examples/control/split.linea > .lake/split.linea
.lake/build/bin/surface --prelude .lake/split.linea
```

The first result is the pair Off and On. In the second, a single extra
On sits outside that pair. The third result is Off and Off.

## What did the helper capture?

```linea
split : Frame Bit Bit Bits
split = shift0 Bit Bit Bits (\k -> Pair.Mk (k On) (k Off))

bothWays : (%1 Bit -> Bit) -> Bits
bothWays f = reset0 Bit Bit Bits
  (thenF Bit Bit Bit Bit Bits split (\a -> yieldF Bit Bit (f a))) (\b -> b)
```

`Bits` abbreviates `Pair Bit Bit`. A `Frame A I O` supplies a reply
of type A to the caller. Each call of the continuation returns I.
The computation decides how to produce O. Here `split` has no mention
of `f`. Sequencing with `thenF` puts `f` inside the continuation.
The final identity function in `reset0` tells it how to return a Bit.
The two calls get different replies and produce a pair at the boundary.
`bothWaysLaw` checks the order for any supplied linear Bit function.

[Delimited.linea](../Delimited.linea) defines these operations by
ordinary functions. `captureLaw` checks the expansion of sequencing
under a delimiter for arbitrary body, suffix and return function.
`captureOnceLaw` checks the one-use version. The middle answer J joins
the output of the suffix to the input expected by the preceding frame.
Only work composed through the library enters the continuation.
An ordinary call returning a bare Bit cannot capture a stack frame.

## Which values can travel with the continuation?

| Computation | Allowance for k | Each call of k |
| --- | --- | --- |
| `Frame A I O` | Zero or more uses | Consumes one A and returns I |
| `Once A I O` | Exactly one use | Consumes one A and returns I |

In `outside` the owner is paired with the final result. In `inside`
the owner is in the return function, so the example uses `resetOnce`.
Moving it into a reusable return function fails usage checking. A
reusable function can describe actions. Its grade alone gives no
permission to replay a pending device callback.

An [ordered clause](../examples/control/ordered.linea) already consumes
its continuation once. `requestLaw` checks the adapter at an arbitrary
reply and answer. Run `python3 -I -B scripts/test_control.py` for both
clients, the equations and the rejected programs.
