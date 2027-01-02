# Infer effects and handle them locally

[All guides](README.md) · [The Eff library](effects.md) · [Signed Linea syntax](rows.md#write-effects-directly-in-a-surface-file)

Run `python3 -I -B scripts/handlers.py --modules examples/handlers/nested.eff`
after building. It prints On. The generator emits a separate Operations
module and imports it into Main alongside the [ordinary libraries](standard-library.md#import-the-libraries).
Use `--emit` to inspect both units. Add `--check` instead for programs
such as `examples/handlers/cleanup.eff` whose reports are outside the
module printer. This checks definitions and omits run requests. The
input effect declarations still live in one layout file.

Build with `lake build`. From the repository root, run the same
computation under two handlers in [reader.eff](../examples/handlers/reader.eff).

```sh
python3 -I -B scripts/handlers.py --rows examples/handlers/reader.eff
python3 -I -B scripts/handlers.py examples/handlers/reader.eff
```

```text
effect Reader where
  ask : Bit

effect Log where
  tell : Bit -> Unit

sample = do
  x <- ask
  tell x
  ask

bright = handle sample with
  ask k -> k On
```

The first command prints `sample : Eff [Log, Reader] Bit` and
`bright : Eff [Log] Bit` among the inferred types. The first ask
supplies the value for tell. The second supplies the result. Handling
Reader removes it. The file finishes by handling Log, then runs both
versions. Expect `On` followed by `Off`.

## Which handler answers?

Try [nested.eff](../examples/handlers/nested.eff). The inner Store
handler replies `On` to get and explicitly delegates put.

```text
inner = handle sample with
  get k -> k On
  put b k -> forward

outer = handle inner with
  get k -> k Off
  put b k -> k (ignore b)
```

The inner handler is nearest to sample. Its forwarded put keeps Store in
the row, so the outer handler can answer it. The result is `On`. Change
the inner get clause to `get k -> forward` to get `Off`. Forwarding
passes both the original payload and the continuation. Omitting a clause
is an error. Labels outside the handler pass through automatically.

## Write a file

- Use two spaces per layout level and `--` for comments. Declare effects
  and computations before use. Capitalize effects. Start operation names,
  computations and local variables with a lowercase letter.
- An operation takes zero or one linear argument and returns a reply.
  Use `Bit`, `Unit` or `Nat`. If two effects have an operation with
  the same name, qualify calls and clauses, for example `Reader.ask`.
- A computation is a single call, a `do` block or `handle name with`
  followed by clauses. A call invokes a named computation, performs an
  operation or returns a value with `pure`. Bind intermediate results
  with `x <- call` and use each binding once, including results of `pure`. Only a Unit result may be discarded implicitly.
  The last call determines the result type.
- Values include earlier bindings, `On`, `Off`, `Star`, `Zero` and
  applications of `flip`, `ignore` (consume a Bit for Unit) and `succ`.
  Use parentheses to group values.
- Each handled operation takes its payload, if any, and a continuation.
  Reply with `k value`, use `forward` or choose a [control action](#cancel-or-branch).
  Use `#run name` only at an empty row.

## Inspect the translation

```sh
python3 -I -B scripts/handlers.py --emit examples/handlers/nested.eff > nested.linea
.lake/build/bin/surface --prelude nested.linea
python3 -I -B scripts/test_handlers.py
```

The [frontend](../scripts/handlers.py) computes the union of required labels
at calls and removes a label when all operations are handled locally.
Repeated occurrences share the nearest dictionary. Nested handlers layer
dictionaries for the same label. Printed rows show the remaining outward
requirements once each. This is finite, first-order inference within one
file. There are no row variables, imported instances or recursive definitions.

One label uses [Eff](../Effects.linea) directly. Multiple labels use its
continuation encoding with one reusable Clause argument per label in sorted
order. An empty row takes just the result type and return continuation.
The checker enforces linear use of each operation payload and reply.
All modes submit the generated program to `surface` before printing.
The [tests](../scripts/test_handlers.py) check selection, forwarding and
diagnostics, and replay emitted code. They provide evidence for the
translation. Typechecking alone cannot distinguish two well-typed replies.
These local files have no host I/O authority.

## Cancel or branch

```sh
python3 -I -B scripts/handlers.py examples/handlers/choice.eff
python3 -I -B scripts/handlers.py examples/handlers/cleanup.eff
```

[Choice](../examples/handlers/choice.eff) flips the bit supplied by the
handler. `choose k -> both (k On) (k Off)` returns
`Branch Bit (Returned Bit Off) (Returned Bit On)`. The reversed answers
show that both branches ran the rest of the computation. Replace the
second action with `abort` to cancel just that branch.

[Cleanup](../examples/handlers/cleanup.eff) gives the same session three
handlers. Each ticket carries a Bit that identifies its close event.

| Handler | First wait | Second wait | Events in order |
| --- | --- | --- | --- |
| normal | reply | reply | attempt On, close Off, close On, return On |
| early | abort | unreachable | close On, cancel |
| late | reply | abort | attempt On, close Off, close On, cancel |

```text
session = do
  outer <- pure (open On)
  finally (close outer) do
    wait Off
    inner <- pure (open Off)
    finally (close inner) do
      write On
      wait On
      pure On
```

- `open bit` constructs a linear Ticket. Place `finally (close f) do`
  after acquiring it. The indented tail of this definition is its scope.
  Use nested scopes for multiple tickets. Each scope releases its ticket
  on return to its caller or on cancellation. A ticket can also be
  transferred as a result. Dropping an outstanding binding is an error.
- `abort` ends the current branch, unwinding all active scopes across
  calls. The handler still has to consume any operation argument.
  For example, `wait b k -> if b then abort else k Star` consumes b and
  stops only when the second wait supplies On. Use one conditional per
  clause and one action per arm.
- `attempt b (action)` records an attempted write before the action.
  Cancellation leaves earlier attempts visible. These are model events.
  No OS write or file close occurs. There is no rollback or asynchronous
  interruption.
- `both (action) (action)` uses the same continuation for two branches.
  Nest it for more answers. Pending linear captures, including a close,
  prevent reuse. For example, insert a ticket and a finally scope around
  choose in the search computation. The checker rejects the repeated
  resumption but accepts a single reply or cancellation. Opening a fresh
  ticket from the reply inside each branch also works. Each branch owns
  its own close.

### What enforces this?

For computations with a scope or control action the frontend specializes
the handler stack at each closed definition. It expands named calls with
fresh binders, preserving the nearest non-forwarding handler. The source
rows still describe the requests and ordinary result. A closed controlled
entry produces a [Report](../Control.linea) of that result. Each open
controlled definition must reach a closed one. Expansion has a shared
limit of 4096 calls per file. Use `--emit` to inspect the resulting code.

Each operation clause becomes a function. The frontend infers a reusable
continuation argument when it sees `both`. Otherwise the continuation is
linear, including across exclusive arms of a conditional. Each reply
argument stays linear in either case. Linea checks the actual function
passed to that clause. A pending close in a reusable function would capture
a linear ticket. A clause that can abort receives a continuation taking a
Decision. A Stop consumes the continuation once and runs the active
releases from the innermost scope outward. When tickets are opened
before either scope begins, the nesting of `finally` determines the
order. A Reply continues normally.
For any remaining report, `releaseLaw` checks by reflexivity that
releasing an opened ticket prefixes exactly its close event. The
checker enforces usage on each path. The [process tests](../scripts/test_handlers.py)
separately check the order of releases and the selection of paths.

This translation handles finite closed computations. It conservatively
rejects branching anywhere in a closed handler stack involving an attempt
or an effect labelled Console or IO. Those labels do not grant access to
a device. The [live driver](console.md#cancel-a-live-request) keeps its one-shot
callback inside a serial loop. Its host can cancel before an operation
and register one release action for that run. The layout frontend
cannot acquire that callback. A local `finally` scope consumes a Linea
ticket in a report. A live release runs in the host.
