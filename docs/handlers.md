# Infer effects and handle them locally

[All guides](README.md) · [The Eff library](effects.md)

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
  Reply with `k value` or use `forward`. Use `#run name` only at an empty row.

## Inspect the translation

```sh
python3 -I -B scripts/handlers.py --emit examples/handlers/nested.eff > nested.linea
.lake/build/bin/surface --universes --prelude nested.linea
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
