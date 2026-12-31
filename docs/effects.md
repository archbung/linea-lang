# Give one program different handlers

[All guides](README.md) · [Checked equations](results.md#which-effect-laws-hold) · [Binary I/O](console.md)

A program can ask for a bit without knowing where the answer comes
from. The caller supplies a **handler**, a function that receives
the request and the rest of the program. Try the same request twice.

## Ask for a bit

Run these commands from the repository root.

```sh
lake build surface
cat Effects.linea examples/effects/ask.linea > .lake/build/ask.linea
.lake/build/bin/surface --universes --prelude .lake/build/ask.linea
```

After the checking messages, expect three lines.

```text
On
Off
On
```

The first two use `give On` and `give Off`. The last one returns
a pure value with no possible requests. Here is an excerpt from
[ask.linea](../examples/effects/ask.linea).

```linea
Answer : Unit -> Type
Answer op = Bit

ask : Eff Unit Answer Bit
ask = perform Unit Answer Star

give : Bit -> Clause Unit Answer Bit
give b op k = Unit.elim (\_ -> Bit) (k b) op

#run run Unit Answer Bit ask Bit (give On) (\x -> x)
```

There is only one request, `Star`. The handler consumes it by cases
and gives the answer b to k. This k is the **resumption**. It describes
what the program will do with the reply. The last lambda says how
to return the final value. `#run` evaluates an expression. The second
`run` is a function defined in [Effects.linea](../Effects.linea).

## Write a client

Use the [quantified prelude](universes.md#use-the-library). This mode
checks one file. Put your data declarations first, then the contents of
`Effects.linea`, your definitions and finally any `#run` commands.
The library supplies Empty and Unit. The prelude supplies Bit, Pair
and Id. The examples below assemble these parts without editing the
library or the prelude.

Choose a type O of requests and a family R assigning a reply type
to each request. A and B below are result types. O, each R o, A,
B and the handler's answer X must all live in `Type`. A computation
`Eff O R A` quantifies over X, so the computation type lives in `Type 1`.

| Expression | Meaning |
| --- | --- |
| `pure O R A a` | Finish with a. |
| `perform O R o` | Ask for o and return its reply of type R o. |
| `bind O R A B m f` | Run m and pass its result once to f to continue with a result of type B. |
| `run O R A m X h k` | Interpret m with operation clause h and return clause k, producing X. |
| `runPure A m` | Extract a result from the empty signature with constant Unit replies. |

The handler h is reusable. Each call receives one linear request and
one linear resumption of type `%1 R o -> X`. The return clause is
linear too. That lets f keep a linear argument alive across a request.
A clause can transfer an obligation into X. A usage check alone promises
no deadline, physical resource cleanup or external action.

## Combine Reader, State and logging

The [signature](../examples/effects/signature.linea) adds three local
requests to any outer type O. Ask reads a fixed setting. Get reads
the current state. Both return Bit. Put carries a new bit and returns
Unit. Lift forwards an outer request with its original reply type.

```sh
cat examples/effects/signature.linea Effects.linea \
  examples/effects/client.linea examples/effects/run.linea > .lake/build/effects.linea
.lake/build/bin/surface --universes --prelude .lake/build/effects.linea
```

Follow [client](../examples/effects/client.linea) through six requests.
It reads the old state, logs it, reads the setting, writes that setting
to the state, reads the state again and logs the new value. Throughout,
it holds an argument of any small type H and returns it once.

The [three runs](../examples/effects/run.linea) use Off as that
argument. Read each `Emit` as one log entry and the final pair as
the original argument followed by the final state.

| Log handler | Setting | Initial state | Log in order | Returned pair |
| --- | --- | --- | --- | --- |
| collect | On | Off | Off, On | Off, On |
| collect | Off | On | On, Off | Off, Off |
| silent | On | Off | suppressed | Off, On |

The local handler uses `Bit -> X` as the answer type so that each
resumption can take the current state. The state and setting are
reusable bits. The clause for Lift is `\o k s -> outer o (\u -> k u s)`.
The outer handler sees o. Its reply u goes back to the client under
the same local handler with state s. Passing the setting in place of
s breaks `delegate` even though both are bits.

## Check the laws

The [library](../Effects.linea) checks left unit, right unit and
associativity through `run`. For example, binding m to pure has
the same observed result as m for every X, h and k. Why does
`run` pass `\a -> k a` to m? On the left, the continuation reduces
to this lambda. On the right, supplying k directly would ask conversion
to identify an unknown function with its expansion. The checker has
no such rule. See [the precise scope](results.md#which-effect-laws-hold).

Sequencing laws alone allow a logger that inverts every bit. The
example checks the local clauses and the log separately. Run the
[negative controls](../scripts/test_effects.py) and the two longer
[client proofs](../examples/effects/laws.linea) with

```sh
lake exe cliTests
```

Expect exit zero. The CLI uses a checking budget of 128. It checks
the library and both runnable examples. The longer proofs reach
that limit at `exchange`, so [the test](../CliTests.lean) loads them
at 512 without changing the CLI default.

All requests here are ordinary Linea values. To read or write real
bytes use the [console protocol](console.md). Its driver needs a
state after each reply. This library supplies no general conversion
from a suspended computation to that state.
