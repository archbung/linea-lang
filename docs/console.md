# Run a Linea program with binary input and output

[All guides](README.md) · [What is proved](results.md#which-console-traces-are-possible)

## Run an imported program

Build with `lake build console`. The runner searches the entry directory
and the supplied source root, here `.`. Use `--entry` for plain replies
and `--scoped-entry` for cancellable replies.

```sh
.lake/build/bin/console --entry . check examples/imports/reverse/Main.linea
.lake/build/bin/console --entry . script examples/imports/reverse/Main.linea read:41 read:42 write:42:ok write:41:ok
printf AB | .lake/build/bin/console --entry . run examples/imports/reverse/Main.linea
printf X | .lake/build/bin/console --scoped-entry . cancel examples/imports/console/Main.linea 0 2
```

Checking is silent. The script reports Success on stderr. The live
[reverse client](../examples/imports/reverse/Main.linea) writes exactly
BA. An unknown first write ends the script with Uncertain and consumes
no second reply. The [cancellable client](../examples/imports/console/Main.linea)
cancels before reading X and writes BA during cleanup. Expect
`Cancelled (Success)` on stderr.

Use an unsealed, parameterless Main with no run requests. Define
`start : S` and `advance : %1 S -> Step S` at concrete levels. Both
are checked under the same abstract dependencies, closed over the
same ordered witnesses and rechecked. The [sealed example](../examples/imports/sealed/Main.linea)
uses two aliases for one state. Substituting a different seal fails
even if it has the same representation.

The runner selects Bit from Prelude.Foundation and the byte and reply
families from Std.Console. It checks Step at level zero from Std.Plain
or Std.ConsoleRows, with Std.Scoped.Decision in the latter case.
It validates the selected declaration positions, constructor order,
layouts, types and grades against the admitted table. These are logical
source identities. Choose roots you trust for live execution. The
checker does not authenticate file contents or open streams.

## Run a standalone file

From the checkout root, build once and use the executable directly
to keep build messages out of a pipe.

```sh
lake build console
.lake/build/bin/console check examples/console/echo.linea
.lake/build/bin/console script examples/console/echo.linea read:41 write:41:ok
printf AB | .lake/build/bin/console run examples/console/echo.linea
```

Checking succeeds silently. The script reports `Success` on stderr.
The last command writes just `A`, with no newline. All three exit 0.
The [copy program](../examples/console/copy.linea) continues until EOF.

```sh
.lake/build/bin/console script examples/console/copy.linea read:41 write:41:ok read:42 write:42:ok read:end
printf AB | .lake/build/bin/console run examples/console/copy.linea
```

Expect `Ended` on stderr from the script and exactly `AB` on stdout
from the live run. Both exit 0.

For a client written using `read`, `write` and `bind`, try
[reversing two bytes](effects.md#interpret-two-reads-and-two-writes).
It uses native codata for the suspended state and the same provider as echo.

## Write a client

Start with [echo](../examples/console/echo.linea) or its
[sum encoding](../examples/console/sum.linea). Without a [scoped header](#cancel-with-source-cleanup), console files get
[these declarations and functions](../Console.linea) automatically.
They use [surface syntax](surface.md), including [universe
parameters](universes.md), with their own data declarations before
definitions. Use a single file without `#run`, imports or the standard
prelude. The runner looks for two closed definitions.

* `start : S` supplies the state. Its type must inhabit `Type`.
* `advance : %1 S -> Step S` consumes one state. The host can apply
  this same function again to each successor.

Step and Id are level-polymorphic in the console prefix. The runner
requires the original Step declaration at level zero, including when
another instance or a family with similar constructors is present.

To try a higher level, replace the two `start` lines in echo with this
excerpt and rerun the same script.

```linea
pass {u : Level} : (%0 A : Type u) -> %1 A -> A
pass A x = x

start : pass {1} Type (Bit.elim {1} (\_ -> Type) Phase Unit Off)
start = pass Phase Need
```

The eliminator chooses a type, so it needs a result level of one.
The first use of `pass` returns that type, which reduces to `Phase`.
The second uses the level-zero default to return `Need`. The state
stays in `Type` and the script still reports `Success`.

Here is the transition from echo, excerpted after defining its state
and reply functions.

```linea
advance : %1 Phase -> Step Phase
advance p = Phase.elim (\_ -> Step Phase)
  (Read afterRead) (\b -> Write b afterWrite) (\o -> Done o) p
```

Starting in `Need` gives a read request. A successful read yields
`Have b`. The next step requests a write of that byte. Only a successful
acknowledgement takes echo to `Halt Success`. Copy changes that successor
to `Need`. Both reach `Halt Ended` on EOF. The host grants authority
only at the outermost checked stop in live mode. Constructing a request,
checking equality, normalizing a callback or inspecting another branch
has no access to the provider.

| Stop | Reply or result |
| --- | --- |
| `Read k` | Supply `Got b`, `End` or `Failed` to `k`. The byte in `Got` is reusable. |
| `Write b k` | Supply `Ok`, `Refused` or `Unknown` to `k`. The byte has eight bits, most significant first. |
| `Done o` | Return the client's outcome, with no further reply. |

The script syntax uses two hex digits per byte. Give the whole sequence
of requests and replies as arguments. Each write must match the requested
byte. An incomplete, extra, malformed or mismatched script exits 2.
Try this complete failure case.

```sh
.lake/build/bin/console script examples/console/echo.linea read:ff write:ff:unknown
```

It reports `Uncertain` on stderr and exits 0 because the script matched.
Other events include `read:end`, `read:failed` and `write:00:refused`.
The checker and script leave client stdin and stdout alone. Source rejection
exits 1. Bad command lines, unreadable files and exhausted elaboration limits
exit 2. Diagnostics go to stderr.

In live mode a read asks for one byte. An empty result signals EOF and
a caught read error yields `Failed`. The adapter gives `Ok` only after
write and flush both return. An exception in either gives `Unknown`
because the byte might already have escaped. Reserve `Refused` for a
provider that knows nothing was written. The driver never automatically
retries. A client can request another write. Live `Success` and `Ended`
exit 0 silently. `ReadFailed`, `WriteFailed` and `Uncertain` print
their name on stderr and exit 3. The client decides which outcome to
return, including after an error.

## Change the handler

[handlers.linea](../examples/console/handlers.linea) defines `Sensor`
and an indexed family `Reply`. A sample needs a bit and reset needs a
different acknowledgement. `Ask o k` packages a local operation and a
linear continuation expecting precisely `Reply o`. The library gives
four ways to assemble a handler explicitly.

| Function | What it does |
| --- | --- |
| `answerCall` | Compute a reply from the operation and pass it to the continuation. |
| `handleCall` | Give the clause both the operation and its continuation. |
| `mapCall` | Compose a typed return function with the continuation. |
| `routeCall` | Handle the left alternative locally and pass the right one to the outer handler. |

In `run`, two nested calls carry a single linear value of an arbitrary
small type through both resumptions. Reinstalling the On handler produces
On, On. Switching to Off after the first reply produces On, Off.
The program passes the next handler explicitly at each layer. In `route`,
the outer handler records the supplied bit. The equations `loggerLaw`
and `forwardLaw` check that fact for an arbitrary bit. A clause could
consume a bit once and still log its opposite.

Run the same live input through a different local interpretation.

```sh
printf A | .lake/build/bin/console run examples/console/handlers.linea
```

Expect `A`, no stderr and exit 0. In a copy of this file, change
`(sensor On) c` to `(sensor Off) c` in `choice`. Running the copy
on the same input exits 0 with both streams empty. The script for the
changed file is just `read:41` and reports `Success`. The handler decides
whether the client requests a write. No new operation can reach the host
until the client interprets it as a console step.

## Cancel with source cleanup

Put `using ConsoleEffects` first to load the
[ordered library](rows.md#take-a-ticket-through-a-device-wait).
This single-file mode shares Bit through Outcome with ordinary console
clients, adds the other prelude data families and supplies
[Step, R, Device and advance](../ConsoleRows.linea). Define `start : R`.
Keep data and effect declarations before equations.

Try [the ticket example](../examples/rows/console.linea).

```sh
.lake/build/bin/console script examples/rows/console.linea read:58 write:58:ok write:42:unknown write:41:ok
printf X | .lake/build/bin/console run examples/rows/console.linea
printf X | .lake/build/bin/console cancel examples/rows/console.linea 1 2
```

The script reports `Uncertain` after B's unknown acknowledgement and
A's success. The normal run prints `XBA`. The last command allows read
zero, declines write one before touching stdout and permits up to two
subsequent writes. It prints `BA` and reports `Cancelled (Success)` on
stderr. Cancelling at zero skips the read too. Set the limit to one
and only B is attempted. A zero limit permits no cleanup writes.
Exhaustion requires a further pending write. Exactly two writes
followed by completion fit a limit of two.

The [host](../Linea/Console.lean) uses `runScoped program provider
control limit release` for these clients. The request numbers and
stale command rules are the same as for `runControlled`. The two
interfaces reject each other's cancellation protocols. On cancellation
the driver supplies `Cancel` to the current callback once. Every
following request belongs to cleanup. The driver ignores further
control commands and denies [input](../examples/rows/cleanup-read.linea)
before calling the device. It charges every attempted write and gives
the source its acknowledgement. A thrown write becomes `Unknown`.
The library continues remaining closes after refusal or uncertainty.
The host remembers the worst cleanup acknowledgement independently,
even when a later write succeeds or the budget runs out. Neither side
automatically retries. A blocked write can still stall indefinitely.

`cancel` reports `Finished` if the program ends before reaching the
requested number. A denied read or exhausted budget ends source
execution immediately and reports the earlier cleanup write status in
parentheses. Both exit 3, as do failed and uncertain terminal outcomes.
The host release runs once on exit, including on errors. A source can
choose its own continuation and writes. The host cannot tell whether a
permitted write genuinely closes a resource, guarantee that all closes
fit the budget, or undo a previous write.

## Cancel a live request

The [host interface](../Linea/Console.lean) takes a controller
and an optional release action. At each request the controller can
wait, then return `Command.resume n` or `Command.cancel n` for that
request number. Both decisions use the same check. A stale number
causes the same request to be offered with `stale` set, before any
device action. Only the serial driver has the reply callback.

```lean
let result ← runControlled program provider (fun request => do
  if request.number == 1 then return .cancel request.number
  return .resume request.number) release
```

On the [two-byte example](effects.md#interpret-two-reads-and-two-writes),
request zero reads A. Cancelling request one ends the run before
reading B and returns `none`. Cancelling request three leaves the
first write of B visible. Completion returns `some outcome`, including
`some .uncertain` if a write cannot be confirmed. The host runs the
registered release action once when leaving the loop, including
on cancellation or an IO exception. A failing release can itself
raise an exception. The default does nothing with borrowed streams.

Numbers are local to one run. A host can start a new execution.
The [provider tests](../CliTests.lean) interleave command rejections,
reads, writes and release. A suspended controller or blocking device
call can wait indefinitely. There is no asynchronous interruption,
rollback or automatic retry. The CLI uses `runLive`, which immediately
resumes each request.

## Limits

This is an explicit library for finite local compositions. It provides
no automatic handler selection, implicit stack capture, open effect rows
or new recursive data rule. Every individual checked step is pure.
The [host loop](../Linea/Console.lean) is partial and serial. It keeps
the current normalized successor without a transcript. It may block
or run forever, and the client's state can grow. Full source evaluation
and rechecking on each reply can be expensive. Scripts also need space
for the event list.

The adapter trusts the streams to honor their contracts. Acknowledgement
says nothing about downstream receipt, durability or system call counts.
Signals and process termination have no recovery protocol.
Linear source usage cannot prevent a different host from replaying a
pure state. See [the evidence and assumptions](results.md#which-console-traces-are-possible).
