# Give one program different handlers

[All guides](README.md) · [Ordered effects](rows.md) · [Inline handlers](handlers.md) · [Checked equations](results.md#which-effect-laws-hold) · [Binary I/O](console.md)

See [ordinary library imports](standard-library.md#import-the-libraries) for a multi-file client.

A program can ask for a bit without knowing where the answer comes
from. The caller supplies a **handler**, a function that receives
the request and the rest of the program. Try the same request twice.

## Ask for a bit

Run these commands from the repository root.

```sh
lake build surface
cat Effects.linea examples/effects/ask.linea > .lake/build/ask.linea
.lake/build/bin/surface --prelude .lake/build/ask.linea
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

Use `--prelude` for [Empty, Unit, Bit, Pair and Id](standard-library.md).
In one file put your data declarations first, then the contents of
`Effects.linea`, your definitions and finally any `#run` commands.
The examples below assemble these parts without editing the library.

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
.lake/build/bin/surface --prelude .lake/build/effects.linea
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

## Interpret two reads and two writes

[IO.linea](../IO.linea) specializes Eff to two
[requests](../examples/resumptions/operations.linea). Input returns
Answer. Output carries a Byte and returns Ack. The
[client](../examples/resumptions/reverse.linea) reads two bytes
and writes them in reverse order, stopping on any unsuccessful reply.
Build with `lake build console surface`. From the checkout root,
assemble a client using the [native carrier](../examples/resumptions/carrier.linea)
and [entry](../examples/resumptions/native.linea).

```sh
cat examples/resumptions/operations.linea examples/resumptions/carrier.linea \
  Effects.linea IO.linea examples/resumptions/reverse.linea \
  examples/resumptions/native.linea > .lake/build/reverse-io.linea
.lake/build/bin/console check .lake/build/reverse-io.linea
printf AB | .lake/build/bin/console run .lake/build/reverse-io.linea
.lake/build/bin/console script .lake/build/reverse-io.linea read:41 read:42 write:42:unknown
```

Checking is silent. The live run writes exactly `BA`. The script reports
`Uncertain` on stderr without attempting A. To use your own `IO Outcome`
computation, replace `reverseTwo` in `start`. The [console](console.md)
supplies Step and the byte protocol. It checks the closed entry before
giving the program access to stdin and stdout.

```linea
nativeLaw : ObserveRoll R R.roll R.observe
nativeLaw t = Refl

start : R
start = interpretIO R R.roll reverseTwo

advance : %1 R -> Step R
advance r = R.observe r
```

To examine a pure history instead, use the same client with the
standard prelude and a separate test carrier.

```sh
sed -n '/^data Duo /,/^data Call /{ /^data Call /!p; }' Console.linea > .lake/build/reverse.linea
cat examples/resumptions/operations.linea examples/resumptions/trace.linea \
  Effects.linea IO.linea examples/resumptions/reverse.linea \
  examples/resumptions/script.linea >> .lake/build/reverse.linea
.lake/build/bin/surface --prelude .lake/build/reverse.linea
```

The [script](../examples/resumptions/script.linea) supplies two
answers and two acknowledgements. Additional requests appear in the
trace and receive Failed or Unknown. The first two runs produce
two Asked nodes, two Sent nodes and Halt Success. Input AB gives BA
and input BA gives AB. EOF or failure on either read gives no Sent.
An unknown acknowledgement gives Halt Uncertain with one or two
attempts depending on which write received it.

The carrier R of `interpretIO` must be small. It takes a reusable
function `roll : %1 Step R -> R`. Each call passes exactly one step,
including the actual linear callback. For a native resumption the
consumer also needs `observe : %1 R -> Step R`. The
[conditional equations](results.md#what-does-the-io-interpreter-require)
assume that observing a rolled step gives that step back.

The test carrier maps replies to a history. The live entry uses
[codata](codata.md) to supply the open equation by computation. Try
replacing `R.roll` in the type of `nativeLaw` with
`(\_ -> R.roll (Step.Done Success))`. Refl fails because an arbitrary
step may be a read or write.
