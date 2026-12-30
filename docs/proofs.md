# Prove an equation in Linea

Can you add zero without changing a number? Try to answer for **any**
number, including one you cannot inspect yet.

All excerpts below come from [proofs.linea](../examples/proofs.linea).
After [setup](getting-started.md), run the commands below from the
repository root. Linea checks a proof
like any other program. Its type describes the claim, and its body
supplies the evidence.

## Predict which side computes

```linea
add : %1 Nat -> %1 Nat -> Nat
add x y = foldNat Nat x (\_ acc -> Succ acc) y

rightZero : (%0 x : Nat) -> Id Nat (add x Zero) x
rightZero x = Refl
```

`Id Nat a b` asks for evidence that the two natural numbers agree.
`%0` lets the input `x` appear in the claim without requiring a runtime
read. `Refl` proves that a value equals itself. The checker can compute
first. Here the fold starts at `x` and takes zero steps, so the goal
becomes `Id Nat x x`.

**Predict the result.** Copy the block above into `attempt.linea`.
Change only `add x Zero` to `add Zero x`. Which input tells the fold
when to stop? Will the same proof still work?

```sh
lake exe surface --prelude attempt.linea
```

Expect exit 1 at `Refl`. The fold now needs to know whether `x` is
`Zero` or `Succ k`. The equation remains open. We will prove it below.

## Split a bit into two cases

```linea
flip : %1 Bit -> Bit
flip b = Bit.elim (\_ -> Bit) On Off b

flipTwice : (%1 b : Bit) -> Id Bit (flip (flip b)) b
flipTwice b = Bit.elim (\c -> Id Bit (flip (flip c)) c) Refl Refl b
```

`flip` chooses `On` for `Off` and `Off` for `On`. Does flipping twice
always return the input? The function after `Bit.elim` tells the checker
which claim to prove for each possible bit `c`. The last input `b` is
the actual bit to inspect, so we spend it once (`%1`).

| Known input | First flip | Second flip | Evidence |
| --- | --- | --- | --- |
| Off | On | Off | `Refl` |
| On | Off | On | `Refl` |

This explains the two copies of `Refl`. In [choice.linea](../examples/choice.linea),
`same` uses the same split. Fixing the selector tells both programs which
function to call first, even though the functions themselves are unknown.

## Use an equality you already have

Suppose you know that `a` equals `b`. Can you also prove their successors
equal? The next helper replaces one occurrence of `a` with `b`.

```linea
succEq : (%0 a : Nat) -> (%0 b : Nat) -> (%0 p : Id Nat a b) ->
         Id Nat (Succ a) (Succ b)
succEq a b p =
  Id.elim0 Nat a (\z _ -> Id Nat (Succ a) (Succ z)) Refl b p
```

Start at `a`. The function with input `z` describes what can change.
At `z = a`, the two successors are identical, so `Refl` works.
`Id.elim0` takes that proof along the equality `p` to `z = b`.
The underscore ignores the evidence itself in the description.
The prelude permits this erased use because equality has one constructor
with no extra fields. Neither number nor the proof needs a runtime read.

## Return to the unfinished equation

For a natural number, splitting into cases gives a smaller number in
the successor case. **Induction** lets you use the answer for that
smaller input. Read the inner `Nat.elim` first.

```linea
leftZero : (%0 x : Nat) -> Id Nat (add Zero x) x
leftZero x =
  Id.elim0 Nat (add Zero x) (\z _ -> Id Nat (add Zero x) z) Refl x
    (Nat.elim (\n -> Id Nat (add Zero n) n)
      Refl (\k ih -> succEq (add Zero k) k ih) x)
```

1. At zero, `add Zero Zero` computes to `Zero`.
2. At `Succ k`, one fold step gives `Succ (add Zero k)`.
   The smaller answer `ih` proves `add Zero k` equals `k`.
   Applying `succEq` gives precisely the successor claim.
3. The outer `Id.elim0` starts with reflexivity at `add Zero x` and
   replaces the right side with `x`. This places the induction in an
   erased proof argument, so it can inspect `x` there despite its grade.

Check the complete solution now.

```sh
lake exe surface --prelude examples/proofs.linea
```

Look for six checked names ending with `leftZero`.
The failed attempt and `leftZero` ask the same mathematical question.
Only the second supplies the missing reasoning.

## Follow two larger proofs

```sh
lake exe surface --prelude examples/choice.linea
lake exe surface --prelude examples/mirror.linea
```

In [mirror.linea](../examples/mirror.linea), find `involution`. At a
fork there are two smaller trees, so you get two smaller answers.
`forkEq` uses replacement twice to rebuild equality of whole trees.
For the exact promises these examples make, see the
[results catalogue](results.md#programs).
