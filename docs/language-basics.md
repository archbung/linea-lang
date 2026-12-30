# Language basics

After [getting started](getting-started.md), try the examples below.
Each command checks a complete file in [the repository](../README.md).
The snippets show the parts to look for. The [glossary](glossary.md)
collects the terms used here.

## Count uses

A function has a signature and an equation. In [anonymous.linea](../examples/anonymous.linea)
the function `keep` returns its first argument and ignores its second.

```linea
keep : %1 Nat -> Nat -> Nat
keep x _ = x
```

Read the arrows from the right. After taking one `Nat`, `keep` returns
a function of type `Nat -> Nat`. A grade on each input says how the
function may use it in a live computation.

| Grade | Meaning | Example |
| --- | --- | --- |
| `%0` | Erased. Can appear in types and erased arguments. | The element type of a vector |
| `%1` | Must be used exactly once. | The first input to `keep` |
| `%w` or omitted | Can be ignored or reused. | The second input to `keep` |

An underscore leaves a binder unnamed. It gives no permission to drop
a linear argument. Try putting `%1` on the second input too.

```sh
lake exe surface --prelude examples/anonymous.linea
```

## Make a type depend on an input

[binders.linea](../examples/binders.linea) defines identity for any
`A : Type`. Here `Type` is the lowest universe.

```linea
id : (%0 A : Type) -> %1 A -> A
id A x = x
```

The binder names a type `A` that appears later in the signature. You
write `id Nat Zero` to choose `Nat` explicitly when the prelude is in
scope. The choice of type is erased. The value `Zero` is used once.
The equivalent definition `id = \A x -> x` uses a lambda.

## Build data with an index

The file [data.linea](../examples/data.linea) declares its own natural
numbers and vectors. Check it with `lake exe surface examples/data.linea`
without loading the prelude.

```linea
data Vec (%0 A : Type) : %0 Nat -> Type where
  Nil : Vec A Zero
  Cons : (%0 n : Nat) -> %1 A -> %1 Vec A n -> Vec A (Succ n)
```

The element type `A` stays fixed. The index tracks the length.
`Vec.Cons Zero Zero Vec.Nil` takes an empty vector, adds
one element and produces a `Vec Nat (Succ Zero)`. The first `Zero`
is the erased length and the second is the live element. The constructors
inherit the element type as a [hidden argument](surface.md#hidden-arguments).
You can also write `Vec.Cons {Nat} Zero Zero (Vec.Nil {Nat})`.

## Check an equation

[fold-nat.linea](../examples/fold-nat.linea) defines addition by applying
successor to the first number as many times as the second number specifies.

```linea
add : %1 Nat -> %1 Nat -> Nat
add x y = foldNat Nat x (\_ acc -> Succ acc) y

_ : (%0 x : Nat) -> Id Nat (add x Zero) x
_ x = Refl
```

`Id Nat a b` says that the two natural numbers are equal. The proof
`Refl` establishes that `x` equals itself. It works here because
folding over zero leaves the seed unchanged, so the checker can reduce
`add x Zero` to `x` even when the value of `x` is unknown. The leading
`_` asks the checker to verify the proof without naming it.

```sh
lake exe surface --prelude examples/fold-nat.linea
```

Only `checked add` appears. The anonymous proofs are checked too.
[Try swapping the operands](proofs.md) and prove the harder direction.
Continue with [the standard library](standard-library.md) or look up
[syntax and diagnostics](surface.md).
