# Static modules

[All guides](README.md) · [Complete store example](../examples/modules)

A reader produces a key. A writer consumes it. We want both to agree on
the key's origin and index while leaving its representation up to the
program that connects them.

## Check the clients first

Run these commands at the repository root.

```sh
lake build
lake exe surface --modules examples/modules/Store.linea examples/modules/Reader.linea examples/modules/Writer.linea
```

The second command succeeds silently. It needs no store implementation.
Each file starts with one header. The first item after `where` sets the
indentation of the remaining items. Indent continuation lines further.
The mode always loads the [prelude](../Prelude.linea). Use the usual
[surface syntax](surface.md) for types, equations, grades and comments.

Here is the complete [signature](../examples/modules/Store.linea).

```linea
signature Store where
  Key : %0 Nat -> Type
  get : (%0 n : Nat) -> %1 Bit -> Key n
  put : (%0 n : Nat) -> %1 Bit -> %1 Key n -> Bit

  index : %1 Nat -> Nat
  index n = n
```

Each abstract field can mention earlier fields. Use explicit parameters
in those field types. In ordinary operations, fields whose type ends in `Type` become
erased parameters. A definition computing a type, such as a wrapper
defining `Key n = S.Key n`, receives reusable parameters so it can
compute its result. Other fields are reusable throughout. Pass live resources
to operations as linear arguments.

A signed equation after the abstract fields supplies a shared definition.
Every client can reduce `index n` to `n`. The provider supplies only
`Key`, `get` and `put`. It cannot replace `index`. A field with a type
and no equation remains abstract, even if it has a proof of equality
among the other fields. Use [transport](proofs.md) to apply such a proof.

The [reader](../examples/modules/Reader.linea) takes one module parameter.

```linea
module Reader (S : Store) where
  read : (%0 n : Nat) -> %1 Bit -> S.Key n
  read n r = S.get n r
```

Try replacing the body with `r`. The checker rejects a `Bit` at the
abstract type `S.Key n`. Changing just the result index to `Succ n`
also fails. Both mistakes would be easy to miss after choosing a
representation that ignores its index.

## Supply implementations

```sh
lake exe surface --modules examples/modules/*.linea
lake exe surface --modules --trace examples/modules/*.linea
```

The first command prints the four results below. The second also shows
how imports resolve and lists generated parameters in order, starting
at zero. These positions are local to each module.

```text
On
Off
On
Off
```

[Bits](../examples/modules/Bits.linea) starts with
`module Bits : Store where`. The ascription seals the result. A client
can use only the fields in `Store`. The helper `flip` and the equation
`Key n = Bit` stay private. [Wrapped](../examples/modules/Wrapped.linea)
uses a pair instead. A module without an ascription exports its named
definitions transparently.

Here is an excerpt from [Main](../examples/modules/Main.linea).

```linea
  import Bits as X
  import Bits as Y
  import Reader X as R
  import Writer Y as W

  relay : (%0 n : Nat) -> %1 Bit -> %1 Bit -> Bit
  relay n r w = W.write n w (R.read n r)
```

The two aliases of `Bits` share one abstract family. Change just
`import Bits as Y` to `import Wrapped as Y`. The writer now expects
a key from Wrapped and the reader still produces a key from Bits.
Changing both imports to Wrapped restores agreement. Even with matching
imports the two arguments `r` and `w` have independent linear obligations.
A single linear handle cannot pay for both.

## How names and applications work

- Supply all files explicitly, in any order. Names come from headers.
  A missing module, duplicate unit or import cycle is an error. The
  checker checks all supplied files, including unused ones.
- Write imports before definitions. `import Bits` binds `Bits`.
  `import Bits as X` binds only `X`. Use qualified member names.
  Choose aliases, module parameters and members distinct from prelude
  names. Reserve `as` and `import` in headers and imports. References
  to parameters use the same qualified syntax.
- A header can take several parameters, each with a named signature.
  Supply earlier sealed imports in order, one per parameter. The
  required signature name must match. To forward an operation of a
  formal parameter, use its qualified name in a definition.
- Importing a closed provider through multiple paths shares its identity.
  For a parameterized provider such as `module Make (S : Store) : Store where`,
  `import Make X as A` and `import Make X as B` introduce **distinct**
  opaque results. To share one result, pass `A` to both clients.
- Only a parameterless, unsealed `Main` accepts trailing `#run` commands.
  Results must have public type `Bit` or `Nat` before linking. This keeps
  a request such as `#run X.get Zero On` from printing a hidden key.
  Use exit 0 for success, 1 for a rejected program and 2 for usage,
  file errors or an inconclusive checker result.

## Checking boundary

[The linker](../Linea/Modules.lean) turns an interface into a sequence of
ordinary dependent parameters. A provider must pass its fields to a
checked function over those parameters. The checker validates each
client and the composition with distinct abstract parameters for
distinct seals. It then checks each request applied to its concrete
witnesses before evaluation. The generated names start with `@`, which
source identifiers cannot contain.

This is an experimental source linker over a fixed declaration table.
There are no new data blocks in module files, persistent compiled
interfaces, automatic dependency selection or effectful initializers.
The checker may exhaust its normalization budget. As elsewhere, Core
checks the resulting terms. See [the resolver proofs](#what-the-resolver-proves)
and [module tests](../CoreTests/Modules.lean).

## What the resolver proves

Give two providers the same signature and opposite initial bits.
Either is well typed. Changing just a written argument from Start
to Stop must change the answer. [The resolver](../Linea/Modules/Link.lean)
uses the following results, in namespace `Linea.Modules.Link`.

- `selected` identifies a member of the actual table with the requested
  name. `supply` returns an ordered list with evidence of `Supplies`.
  `Supplies.byAlias` shows that the argument at any written position
  selects the earlier binding of that alias provided subsequent imports
  have distinct names. The frontend rejects duplicate aliases.
- `alias` and `fresh` give identity rules for closed providers and
  nonempty applications. The latter use the importing unit and alias.
  `merge_origins` describes the union of dependencies at a diamond and
  `merge_preserves` shows its first witness survives. Before checking a
  module, the linker validates the generated parameter names.
  `Layout.unique` rules out a collision between different fields in
  that telescope. Local positions can change across compositions.
- `linearArgument` takes a Core-checked entry and a path through the
  live usage scan, including applications and alternatives but excluding
  erased arguments. Each linear binder there
  has inferred usage exactly one. `noDoubleSpend` excludes a sequential
  body whose two costs each use that slot once. Exclusive alternatives
  share an allowance. The argument uses Core's principal usage result
  and makes no claim about physical memory or actions outside Core.

These are local guarantees about the functions used in linking and
the checked terms. The tests additionally exercise the path from
source bytes through qualification, expansion and execution. A full
source correspondence theorem and representation independence remain open.
