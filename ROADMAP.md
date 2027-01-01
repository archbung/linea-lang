# Roadmap

Linea is a research language. These questions guide experiments. They
carry no release schedule or compatibility promise.

## What works today

You can [check a file](docs/getting-started.md) with inductive data,
graded functions and proofs. The [standard library](docs/standard-library.md)
includes a tree mirror with a proof and a stable sorting example.
The [Core checker](docs/checking.md) decides typing and usage for open
terms over admitted declarations. You can [evaluate closed Core terms](docs/explicit-core.md)
and [inspect the Lean proofs](docs/README.md#implementation-and-proofs).
You can [declare codata](docs/codata.md) alongside data and use the
generated observations, `intro` and `roll`. A finite sequence of observations can
[pause and resume](docs/results.md#what-survives-a-pause-between-observations)
with a checked continuation. The [library](docs/coinduction.md) includes
map, zip and finite pulls with the remaining receiver.

The [console runner](docs/console.md) can drive a checked client until EOF.
Programs can define operations and pass handlers explicitly.

## Can one file take a program from definition to execution?

The [finite handler](examples/server.linea) uses [`#run`](docs/surface.md#run-a-closed-expression)
to evaluate examples in the same file as its equations. How far can we
take this approach? Linea can [prove stability](docs/standard-library.md#prove-stability-for-an-unknown-vector)
for a vector of unknown length with bit keys. Can it also prove
sortedness and permutation for that vector? How much of a proof can
[experimental constructor notation](docs/surface.md#experimental-constructor-notation)
simplify, and how would the checker explain a failed proof?

## What would it take to serve requests indefinitely?

Imagine describing an HTTP route once and deriving the types of its
requests and responses. A server must be able to handle the next
request while accounting for each response it has promised.

- How should a host drive a checked sequence of observations while
  retaining each pending reply exactly once?
- Could algebraic effects and handlers describe receiving a request,
  sending a response and cancelling an operation? Who owns the right to
  reply after cancellation?
- Could temporal logic distinguish “never replies twice” from “eventually
  replies or reports cancellation”? What assumptions about scheduling
  and the network would the second claim need?

A server can keep answering other clients forever while one client waits.
These are open design questions. Linea has no built-in server runtime,
coinductive declarations, implicit effect handlers or temporal proof system.
