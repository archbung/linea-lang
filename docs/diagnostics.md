# Why did my program fail?

After [building Linea](getting-started.md), save one example at a time
as `.lake/build/try.linea`. This is a scratch file. Replace its contents
for each example and run the same command after each repair.

```sh
lake exe surface --prelude .lake/build/try.linea
```

The declaration example uses its own types and a different command.
A successful check exits 0. Rejection exits 1. Status 2 means the tool
couldn't complete the check. Errors go to stderr. Even a failure at the
end of the file suppresses earlier results.

## Where do I start reading the error?

```linea
next : %1 Nat -> Nat
next x = Zero
```

```text
.lake/build/try.linea:2:6: error[usage] linear binder 'x' is unused
  | next x = Zero
  |      ^
.lake/build/try.linea:1:8: note signature declared here
```

Start at line 2, column 6. Both counts start at one. The excerpt shows
your equation and the caret marks `x`. The note points back to the
signature where `%1` promises to use the input exactly once. The equation
never uses it. Try `next x = Succ x` and look for `checked next`.
See [source locations](surface.md#read-a-diagnostic) for longer expressions.

## Why can't I put the same input in two fields?

```linea
twice : %1 Nat -> Pair Nat Nat
twice x = mkPair Nat Nat x x
```

`both subterms spend linear binder 'x'`. Building the pair needs both fields.
The second `x` spends an input already used by the first. If the second
field should be zero, write `twice x = mkPair Nat Nat x Zero`.
If you need two independent values, ask the caller for two inputs.

## Why does one use count as a capture?

```linea
wrap : %1 Nat -> Ur Nat
wrap x = MkUr x
```

`a reusable argument cannot capture linear binder 'x'`. Someone can unpack the
wrapper and reuse its contents. If callers can supply a reusable number,
change the signature to `wrap : %w Nat -> Ur Nat`. That changes the
contract. If the input must stay linear, choose a result that uses it once.

## Why must both branches use the input?

```linea
pick : %1 Nat -> Nat
pick x = Bit.elim (\_ -> Nat) x Zero On
```

`use linear binder 'x' exactly once in each alternative`. The alternatives are `x`
and `Zero`. Only one runs, but each must meet the same promise, even
with a known final bit. Try `pick x = Bit.elim (\_ -> Nat) x x On`.

## Why doesn't the checker recognize this name?

```linea
#run Succ Zreo
```

`unknown name 'Zreo'`. Check spelling and whether the command loads
the prelude. Try `#run Succ Zero` to get `Succ Zero`.

## Which empty collection did I mean?

```linea
#run Nil {Nat}
```

`ambiguous constructor 'Nil', use List.Nil or Vec.Nil`. Both families define
that short name. For a list, write `#run List.Nil {Nat}` to get `List.Nil Nat`.

## Why do I have to supply a hidden argument?

```linea
#run List.Nil
```

`cannot infer 'A', supply {A = value}`. There is no element or expected result
type here to tell Linea which list you want. Supply `#run List.Nil {Nat}`.
The printer shows `List.Nil Nat`. Keep the braces when writing it back.
See [hidden arguments](surface.md#hidden-arguments) for named slots.

## Why can't Refl prove my equality?

```linea
_ : Id Bit Off On
_ = Refl
```

`Refl cannot establish this equality by computation: Off and On reduce to different forms`. These are distinct bit
constructors. If you meant to compare `Off` with itself, change the claim
to `_ : Id Bit Off Off`. An anonymous proof succeeds silently. That is a
different claim. For a calculation stuck on an unknown input, a case
split or induction may establish the original claim. See the
[choice proof by cases](standard-library.md#prove-two-linear-programs-equal).

## What is wrong with my constructor's result?

Run this standalone example with `lake exe surface .lake/build/try.linea`.

```linea
data N : Type where
  Z : N
data K : %0 N -> Type where
  U : K N
```

`invalid result index in constructor 'U'`. The note points to the declaration
of `K`. It expects a value of type `N` in the index position. The last
line gives it the type itself. Replace that line with `  U : K Z`, keeping
the indentation. Look for `admitted N` followed by `admitted K`.

## Did the checker reject my program when it ran out of fuel?

Run `lake exe surface --prelude examples/exhausted.linea`.

```text
examples/exhausted.linea:26:6: inconclusive: normalization fuel exhausted
  | xs = Vec.Nil {Nat}
  |      ^^^^^^^
```

The checker stopped before deciding. The caret can identify the body
even when the expensive work is in its expected type. In a scratch copy
of [the example](../examples/exhausted.linea), change the last signature
to `xs : Vec Nat Zero`. Each `step` returns its input, so this writes the
computed length directly. Run the first command again. The output ends
with `checked xs`.

## Why is there no excerpt?

If the file is missing, `lake exe surface --prelude missing.linea` prints
`cannot read missing.linea` and exits 2 before parsing. Check the path
from the repository root and read permissions. Retry with a readable file.
