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

## Hand a request to a responder

Run two requests with one installed responder.

```sh
cat examples/rows/signatures.linea Segments.linea Delimited.linea Resumptions.linea \
  examples/control/fetch.linea examples/control/handoff.linea > .lake/handoff.linea
.lake/build/bin/surface --prelude .lake/handoff.linea
```

[Segments.linea](../Segments.linea) records how to resume a request
for A. The continuation returns X. The caller specifies a result
shape Y by choosing a constructor.

| Segment | Allowed uses of its function | Y | What the example does |
| --- | --- | --- | --- |
| `Single` | Exactly once | X | Return the first vector with its owner |
| `Double` | Zero or more | `Pair X X` | Pair the two branch results |

[sendOnce and sendBoth](../Resumptions.linea) obtain the continuation
through `shiftOnce` and `shift0`. A `Responder E` accepts a linear
operation of family E and one segment for its reply. The type requires
a pair in the second case. The particular responder chooses how to
compute that pair. It can be passed to another function as a value.

[serve](../examples/control/fetch.linea) consumes the requested length
once to build a reusable function. That function fills a vector of the
right length with its argument. In [sample](../examples/control/handoff.linea)
the first call returns Off paired with [On]. The second gets [On] and
[Off]. Its continuation holds no owner. Change only the second reply
to see which branch depends on it.

If lookup fails, `deliver` returns `Waiting` with both fields intact.
A caller can also stop before dispatch by constructing `Waiting`.
`resume` hands that request to another entry with `forwardTo`. Expect
Off paired with [On, On]. The equations `missLaw`, `handoffLaw` and
`answeredLaw` check that a miss preserves the inputs, a hit on a pending
request applies the supplied responder, and forwarding an answer leaves
it alone. Stopping here transfers an obligation. It does not release
an external resource or undo an attempted action.
