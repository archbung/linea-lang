# Linea glossary

[All guides](README.md) · [First examples](language-basics.md) · [Results](results.md)

## Binder

A place that introduces an input. In `next x = Succ x`, the first
`x` is a binder and the second refers to it.

## Scope

Where a binder is available. An input of `next` is in scope inside its
body. Another function cannot refer to it by name.

## Grade

A promise about how an input can be used. `%0` means erased, `%1` means
linear and `%w` allows any number of uses, including none.

## Usage budget

An allowance for each local input. The [checker](checking.md) compares
a term's demand with that budget. Two alternative branches can share
one use of `x` if each spends it once.

## Erased

Needed only for checking or other erased work. The element type in
`List.Nil {Bit}` is erased. The [runtime model](runtime.md) replaces
erased arguments with a placeholder.

## Linear

A linear input requires exactly one use in live code. Returning
`Succ x` spends `x` once. Returning `Zero` would drop it.
The time of the [runtime read](#runtime-read) is a separate question.

## Universe

A type whose elements are types. `Nat` belongs to `Type`, the lowest
universe. In Core, that universe belongs to the next one up.

## Index

An input to a type that can vary between constructors. The length in
`Vec Bit Zero` is an index. In implementation discussions a *variable
index* instead counts back to a [binder](#binder).

## Family

A collection of related types from one [data declaration](declarations.md).
For example, `Vec` describes vectors at different element types and lengths.

## Eliminator

A generated function for using data. `Bit.elim` selects a branch for
`Off` or `On`. For recursive data an eliminator can also provide the
answer for a smaller input.

## Motive

The result type as a function of the data being inspected. To return a
number for either bit, give `Bit.elim` the motive `\_ -> Nat`. A
[proof by cases](proofs.md) can vary the claim with the bit instead.

## Scrutinee

The value being inspected. In `case b of`, the scrutinee is `b`.

## Core

The small language checked by Lean definitions. It has five term
forms and uses numbered slots for variables. See [explicit Core](explicit-core.md).

## Elaboration

Turning written syntax into Core. For example, the elaborator can
infer the element type in `List.Cons On List.Nil`.
[Follow a full call](architecture.md).

## Substitution

Replacing an input with a term while preserving which binder each
reference means. Substituting `Zero` for `x` in `Succ x` gives `Succ Zero`.

## Conversion

Equality by computation, allowing computation steps in either direction
and inside larger expressions. `add x Zero` converts to `x`.
Some [true equations](proofs.md) need a separate proof.

## Beta step

A β step applies a function by substitution. For instance,
`(\x -> Succ x) Zero` becomes `Succ Zero`.

## Iota step

An ι step selects a method when an eliminator sees a constructor.
`Bit.elim (\_ -> Bit) On Off On` selects the second branch, `Off`.

## Normal form

A term with no remaining computation step anywhere. An open variable
can already be normal. A machine that stops at an outer constructor
can still leave work inside.

## Preservation

A step keeps the promised type and budget valid under the conditions
in [the proof guide](metatheory.md#what-survives-computation).

## Confluence

Two finite paths from the same term can continue to a common answer.
This explains [why different reduction orders agree](metatheory.md#why-order-does-not-change-a-comparison).

## Strong normalization

Every reduction path ends, even if it chooses steps under functions.
See [which terms qualify](metatheory.md#what-terminates-in-an-admitted-library).

## Loading

Checking that a Core declaration table is laid out correctly and its
slot types are well formed using earlier declarations.

## Admission

Loading plus checks on dependencies, universe bounds and allowed ways
to inspect data. A [loaded table can still fail admission](declarations.md#why-loading-alone-isnt-enough).

## Fuel

A limit on a search or execution. Exhausting the limit leaves the
answer unknown. See [checking](checking.md).

## Runtime read

One machine lookup of a stored input. With `x` holding `Zero`, the
static cost of `Succ x` includes one use of `x`. The name strategy
can stop at `Succ x` with no reads and one use remaining. The strict
strategy reads once to return `Succ Zero`. See [read accounting](runtime.md).
