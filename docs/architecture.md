# Follow one program through Linea

After [setup](getting-started.md), save this as `first.linea`.

```linea
next : %1 Nat -> Nat
next x = Succ x
#run next Zero
```

Run `lake exe surface --prelude first.linea`. Expect `checked next`
and then `Succ Zero`. To follow the implementation in a browser, open
each file and search for the declaration name.

## From bytes to a function

1. [main](../SurfaceMain.lean) reads the file.
   [Library.checkFile](../Linea/Library.lean) checks it with the
   [prelude](standard-library.md#how-the-prelude-is-built). The
   [loader](../Linea/Surface/Universes.lean) checks [schemes](universes.md)
   and prepares the concrete declaration table. Here all levels are zero.
2. [parseBlocks](../Linea/Surface/Parser.lean) separates the definition
   from the run request. In `definition`,
   the equation [binder](glossary.md#binder) becomes a
   lambda. Think of the body as `\x -> Succ x`. The parser keeps token
   positions for later errors.
3. [checkProgram](../Linea/Surface/Elaboration.lean) starts with prelude names.
   `verify` asks `elaborate` for a [Core](glossary.md#core) type from the signature and
   uses it to guide the lambda. The signature supplies the missing
   domain `Nat` and [grade](glossary.md#grade) `%1`.

## From names to slots

Inside the body the closest input is `x`. Give it slot 0.
Adding a closer binder would move this reference to slot 1.
These numbers count outwards from the use. Declarations such as
`Succ` instead have stable levels. [Slot.decl](../Linea/Core/Scope.lean)
turns a level into a slot beyond the locals.

With declaration names left readable, the function looks like this
(schematic Core, with `.one` meaning one use).

```text
.lam .one Nat (.app .one Succ (.var 0))
```

The first grade comes from the signature. The second comes from the
type of `Succ`. In [Arguments](../Linea/Surface/Arguments.lean), start
at `apply` and follow the loop that builds each `.app`. Both appear in the term even though the source
body contains no grade.

## What earns a check?

[Checker.tryCheck](../Linea/Core/Mixed/Checker.lean) checks admission and
calls `quantitative`. It validates the local context, checks the term
against its type with `checkType`, then calls
[Usage.check](../Linea/Core/Usage.lean). Here the outside budget is
empty because the function is closed. Inside the lambda, `scan` sees
one use of slot 0 as a [linear](glossary.md#linear) argument. That meets the binder's promise.

Success supplies a proof of `Checker.Judgment`. Only then can
[verify](../Linea/Surface/Elaboration.lean) package the term, type and proof in
`Checked`. These [guarantees](results.md) concern scoped Core.
[CLI tests](../CliTests.lean) exercise this particular path through
parsing and expansion. They give finite evidence for that translation.

Try replacing the equation with `next x = Zero` and rerun the command.
The type is still right. Zero uses cannot meet the exact promise of one.
After rejection, [explain](../Linea/Surface/Explain.lean) uses
`usageProblem` to find the unused binder at line 2, column 6.
[Error.render](../Linea/Surface/Diagnostic.lean) prints the original
line, a caret and the signature note. The CLI returns 1 without running
the request. Bounded normalization during [elaboration](glossary.md#elaboration) or checking can
also run out of fuel. That leaves the result unknown and returns 2.

## Evaluate the restored file

With `Succ x` restored, `checkProgram` adds the checked definition to
its scope. The run expands `next` and checks the application using its
inferred type. Here is the request in [explicit Core](explicit-core.md)
as printed by [printRequest](../Linea/Explicit.lean).

```text
((\ (%1 x0 : Nat) -> (Succ %1 x0)) %1 Zero) : Nat
```

[Source.results](../Linea/Surface/Elaboration.lean) uses
[Checker.evaluateTotal](../Linea/Core/Mixed/TotalEvaluation.lean) with the
proof from the checked request. Substituting `Zero` for slot 0 gives
`Succ Zero`. This computes the full source normal form. The separate
[erased execution model](runtime.md) studies what survives erasure,
when evaluation stops and which stored inputs it reads.
