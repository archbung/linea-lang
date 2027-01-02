# Pull a prefix and resume

[All guides](README.md) · [Declare codata](codata.md) · [Standard library](standard-library.md)

See [ordinary library imports](standard-library.md#import-the-libraries) for a multi-file client.

You need the first bit now and three more later. Save the receiver
returned with the first bit. Starting over would repeat that bit.
[Coinduction.linea](../Coinduction.linea) gives you two ways to
express who may use the saved receiver.

| Operation | Reusable `Stream` | Consuming `Source` |
| --- | --- | --- |
| Read | Ask for `head` and `tail` separately | `next` returns an element and the next source together |
| Finish | Stop asking | Consume the last source with `close` |
| Transform | `streamMap`, `streamZip` | `sourceMap`, `sourceZip` |
| Pull | `streamPull` takes a reusable stream | `sourcePull` consumes the supplied source |

## Run the library clients

Run from the repository root. Put the library before the client so
that declarations precede definitions. The library is opt-in and
uses the prelude for `Unit`, `Pair`, `List` and `Nat`.

```sh
lake build surface
cat Coinduction.linea examples/codata/streams.linea > .lake/build/streams.linea
lake exe surface --prelude .lake/build/streams.linea
cat Coinduction.linea examples/codata/sources.linea > .lake/build/sources.linea
lake exe surface --prelude .lake/build/sources.linea
```

Both clients start an alternating sequence at `On`. A pull returns a
pair containing a list in reading order and the receiver to use next.
Here is what you should see after appending each new list. The
clients sample the next bit to make a wrong saved state visible.

| Pull sizes | Accumulated bits | Next bit |
| --- | --- | --- |
| 1 | On | Off |
| 1, 0 | On | Off |
| 1, 0, 3 | On Off On Off | On |
| 4 | On Off On Off | On |

In [streams.linea](../examples/codata/streams.linea), change
`streamPull {0} Bit n rest` to `streamPull {0} Bit n alternating`.
The program still checks. The split run now reads `On On Off On` and
leaves `Off` next. The uninterrupted run exposes the mistake.

## Reuse a stream

`ones` repeats one bit. `naturals` starts at zero and advances with
`Succ`. The two alternating streams use different state types. One
stores a bit. The other stores a stream one step ahead and flips its
answers. The last three runs compare their finite observations.

An `intro` transition takes its state once. Passing `Stream.head`
directly as that transition would require a reusable state.
`streamMap` consumes a `StreamBox` whose field gives it a reusable
stream. Likewise, `streamZip` unpacks two reusable fields. The mapping
function can be called repeatedly and takes each element once.
`streamMapHead` proves by reflexivity that the head of a mapped stream
is the function applied to the original head for any small element
types and any such function and stream.

## Consume a source

The [source client](../examples/codata/sources.linea) uses this
definition to read one element and finish.

```linea
sourceFirst {u : Level} : (%0 A : Type u) -> %1 Source {u} A -> A
sourceFirst A s = Pair.elim {u} {u} A (Source {u} A) (\_ -> A)
  (\a rest -> Unit.elim {u} (\_ -> A) a (Source.close {u} A rest))
  (Source.next {u} A s)
```

The pair has two live fields. Returning just `a` drops `rest`.
Closing it twice also fails. `sourceResume` passes it to another pull
instead. Closing a zipped source closes both underlying sources.
Each `#run` starts a fresh calculation. The usage rule applies to
a linear input within that calculation.

`sourceLength` proves by induction on the count that pulling from
any source of small elements returns exactly that many elements.
The proof splits the response and applies the induction hypothesis
to the returned source. All inspections for the equation are erased.
A length proof alone cannot catch a stale seed. Compare `sourceBits`
and `sourceStale` after one pull. Both give the singleton `On`, but the
next bit is `Off` for the first and `On` for the second.

## Pause with a reply still due

Run the standalone [indexed console](../examples/codata/indexed-console.linea).

```sh
lake exe surface --prelude examples/codata/indexed-console.linea
```

The console lives in `Type`. Its state lives in `Type 1` and carries
a type code. The caller chooses `ask` or `close`. For `ask`, the caller
also chooses whether to advance. The producer can finish, read or
write. Each reply determines the next index. For example, the
continuation of a write of `b` requires an acknowledgment of type
`Ack b`.

Read `Off` as A and `On` as B. Pause after A, supply B, then
acknowledge the two writes. You get BA, printed as
`Sent On (Sent Off (Stopped Success))`. Other runs cover cancellation,
end of input, a failed read and a refused write.

In the last run, the first pending write is B. The client checks a
claim that it is A. On mismatch it saves that same write with its
continuation. Supplying `Unknown` gives
`Mismatch (Sent On (Stopped Uncertain))`. There is no retry.
The [process tests](../scripts/test_codata.py) check the trace and
exercise wrong replies and well-typed changes to the behavior.
These are pure scripts. They perform no device I/O and establish no
host guarantee about delivery or custody.
