# Linea

Linea is an experimental programming language for writing functions and
checking claims about them. Its **dependent types** let a result type
mention the input, like a vector whose length is the length of the input
plus one. Its **usage grades** let you say which inputs can be erased,
which must be used once and which can be reused.

Here’s [addition](examples/fold-nat.linea) with two single-use inputs and
a proof that adding zero on the right returns the original number.

```linea
add : %1 Nat -> %1 Nat -> Nat
add x y = foldNat Nat x (\_ acc -> Succ acc) y

_ : (%0 x : Nat) -> Id Nat (add x Zero) x
_ x = Refl
```

The first line makes dropping either input a type error. The last two
lines check an equation for every natural number. Try changing the body
to `add x y = x` and the checker will point out the unused `y`.

With [Lean and Lake installed](docs/getting-started.md), check the file
from the repository root.

```sh
lake exe surface --prelude examples/fold-nat.linea
```

## Explore Linea

- [Get started](docs/getting-started.md) with a first file, a usage error and a calculation.
- [Learn the language](docs/language-basics.md) through functions, data and proofs.
- [Use one definition at different universe levels](docs/universes.md) for values and types.
- [Declare codata](docs/codata.md) and observe an alternating stream or a one-use console.
- [Pull a prefix and resume](docs/coinduction.md) with a reusable stream or a consuming source.
- [Use the standard library](docs/standard-library.md) to mirror a tree with a proof or sort records without losing ties.
- [Read a proof by cases](examples/choice.linea) or [try it yourself](docs/standard-library.md#prove-two-linear-programs-equal).
- [Run a console program](docs/console.md) with a script or binary standard streams.
- [Build a standalone executable](docs/standalone.md) for a calculation, a function of two bits or ordered name lookup.
- [Explore key results](docs/results.md) and [their implementation](docs/README.md#implementation-and-proofs).
- [Contribute](CONTRIBUTING.md) by reproducing a bug, adding a test or checking a proof.

Check one ordered file with an optional prelude, or link [static modules](docs/modules.md).
Use [`#run`](docs/surface.md#run-a-closed-expression) to evaluate a closed
expression in the same file, or evaluate [explicit Core](docs/explicit-core.md).
The syntax and interfaces can change during research.

[Roadmap](ROADMAP.md) · [Contributing](CONTRIBUTING.md) · [Apache License 2.0](LICENSE)
