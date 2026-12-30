# Surface syntax and diagnostics

[All guides](README.md)

## Write a function

Run `lake exe surface examples/binders.linea` to check the
[example file](../examples/binders.linea). Start each signature and its
equation in column one. Indent continuation lines. Use `--` for line
comments, ASCII names, `\` for lambdas and `->` for arrows.

The surface language now reserves `case` and `of` for
[case expressions](#experimental-constructor-notation). Rename either
word wherever it was used as a name, including in binders and qualified
constructors. For example, an application `case x of` followed by an
indented arrow type could otherwise read like a branch. Names such as
`caseFn` and `offset` still work. Explicit Core syntax is unchanged.

Block comments `{- ... -}` can span lines and nest without a fixed
depth limit. They count as whitespace and preserve line breaks, so a
definition following a comment still has to start in column one.

```linea
{- The type argument is explicit.
   {- It has no live uses. -}
-}
id : (%0 A : Type) -> %1 A -> A
id A x = x
```

Inside a line comment, block delimiters have no effect. Inside a block
comment, `--` has no special meaning. Comments can contain Unicode.
An unclosed block reports the innermost unmatched opening delimiter.
Line and column numbers start at one and count Unicode scalars.

```linea
id : (%0 A : Type) -> %1 A -> A
id A x = x

apply : (%0 A : Type) -> %1 (%1 A -> A) -> %1 A -> A
apply = \A f x -> f x

example : (%0 A : Type) -> %1 A -> A
example A x = apply A (\y -> y) (id A x)
```

`Type` denotes universe zero. Application associates left and binds
tighter than the right-associative arrow. Types and values use the same
binders and applications. Write every argument, including `A` in `id A x`.
The grammar has no `forall`, `/\`, `@` or implicit application. The
[experimental notation](#experimental-constructor-notation) lets you
mark a constructor parameter for local inference.

A grade belongs to a binder. `%0` erases an input, `%1` requires one
live use and `%w` permits dropping or repeating it. Unmarked domains,
including `(x : A) -> B`, use `%w`. A prefix covers the whole domain.
For example `%1 F A -> B` uses an `F A` once. A standalone `%1 A` fails
to parse.

Equation parameters introduce lambdas in order. The signature of `id`
also accepts `id = \A x -> x` and `id = \(%0 A : Type) (%1 x : A) -> x`.
A signature binder scopes over the rest of its type. Equation names
bind separately. An expected function type supplies missing domains
and grades, including for `\y -> y` passed to `apply`. Explicit annotations
must agree.

### Anonymous binders

Use `_` for an argument you do not need to name. Each occurrence in a
lambda, equation parameter list or function domain binds a separate slot.
For example, `keep x _ = x` still refers to the first argument. Its second
argument is unrestricted here. Ignoring a linear input in a live body
fails the usual usage check. An annotation such as `(%0 _ : Nat)` keeps
its grade. Names such as `_x` work like any other name.

```linea
keep : %1 Nat -> Nat -> Nat
keep x _ = x

_ : Id Nat (keep Zero (Succ Zero)) Zero
_ = Refl Nat Zero
```

An equation signed with `_` checks an assertion without exporting a name.
You can write several in one file. Run
`lake exe surface --prelude examples/anonymous.linea` to check all three
equations. Only `keep` appears in the output. A bare `_` cannot
refer to a binder, including the final `_` in `\_ -> _`. In a constructor
argument position it can request inference as described below.

### Local inference

In `(\y -> y) x` the argument supplies the domain when its type can be
synthesized. Without a grade or an expected arrow the elaborator takes
the newest slot's demand from the Core usage scanner. Identity chooses
`%1`. In `\y -> f y` an unrestricted input to `f` requires `%w` even
though `y` occurs once. A bare `\y -> y` without a domain source
needs an annotation. This local algorithm does no general unification.

## Experimental constructor notation

Run `lake exe surface --prelude examples/cases.linea` to try two opt-in
forms. You can still supply every parameter and call the eliminators directly.

```linea
wrap : (%0 A : Type) -> %1 A -> Vec A (Succ Zero)
wrap A x = Vec.Cons _ Zero x (Vec.Nil _)

choose : %1 Bit -> %1 Bit -> Bit
choose b x = case b of
  Off -> x
  On -> x
```

In `wrap`, both underscores stand for `A`. The first comes from
the expected result `Vec A (Succ Zero)`. The second comes from the
expected tail `Vec A Zero`. Write `_` only in a uniform, erased
parameter position of a fully applied constructor. The elaborator
normalizes the expected type, checks the family head and copies the
parameter at that position. Write the predecessor `Zero` explicitly
because it is a field. A bare `#run Vec.Nil _` lacks an expected type.
Use `#run Vec.Nil Bit` instead. An ambiguous `Nil` still needs its owner.

Use `case name of` as the entire body of a signed equation. Indent
the branches equally, in declaration order. Indent a continuation
further. The named scrutinee supplies the family and its parameters.
The expected result type supplies a constant motive. Both uses of
`x` in `choose` share a single allowance. Its body expands to `Bit.elim (\_ -> Bit) x x b`. Each branch must use
the linear input once.

In [server.linea](../examples/server.linea), compare `byCases` with
`handle`. The first branch binds the received vector.

```linea
byCases : (i : Nat) -> (%0 n : Nat) -> %1 Decision i n -> Reply i n
byCases i n d = case d of
  Ready xs -> Done _ _ i (Refl _ _) xs
  Stop -> Cancelled _ _ i (Refl _ _)
```

This experiment limits cases to unindexed, nonrecursive families named
`Bit` and `Decision` with two constructors. Branch labels resolve through
the scrutinee’s family even if a local shares a constructor name. Field
binders are local to one branch. Use the explicit eliminator for dependent motives or
induction. The [comparison tests](../CoreTests/Cases.lean) also try
omissions on mirror. The proof still needs explicit transports.

## Declare data

Try `lake exe surface examples/data.linea`. Put data declarations before
signed equations. Start each header in column one, and write it on one line.
Indent constructor signatures equally and indent continuations further.
The next item in column one ends the block. A block may be empty.

```linea
data Nat : Type where
  Zero : Nat
  Succ : %1 Nat -> Nat

data Vec (%0 A : Type) : %0 Nat -> Type where
  Nil : Vec A Zero
  Cons : (%0 n : Nat) -> %1 A -> %1 Vec A n -> Vec A (Succ n)
```

Supply uniform parameters explicitly, with grade `%0`. A family may have
one index, also explicitly erased. Constructor results and direct recursive
fields must apply the family to the original parameters in order. Only
the index may vary. Other annotations can use earlier declarations,
parameters and preceding fields. Core checks literal typing and size
at admission. Conversion is available in the signed definitions.

Families, constructors and both parts of a qualified name require names
other than `_`. An erased uniform parameter may be anonymous, for example
in `data Void (%0 _ : Type) : Type where`. Constructor results must still
supply each original parameter explicitly, so give those parameters names
when declaring constructors.

Resolve `Vec.Nil` by its owner. A short constructor name must be unique
among visible declarations. Local binders take precedence. The reserved
names `elim` and `elimW` select linear and unrestricted scrutiny under
the family name. Only a family with exactly one fieldless constructor
also has `F.elim0`. See the [tests](../CoreTests/Data.lean).

## Checking a file

Without `--prelude`, the CLI starts with an empty table. [`Surface.loadBytes`](../Linea/Surface.lean)
admits the complete table and checks signed definitions in order. Earlier
definitions expand to checked closed terms. Use `Source.checkBytes` for
further signed clients or `Source.client` for a file with run commands.
Imports, general pattern matching and recursive equations remain open.
Use [`Surface.check` or `Surface.checkFile`](../Linea/Surface.lean)
with a library and a source name table for declared constants. The
[tests](../CoreTests/Surface.lean) supply Nat and check the exact elaboration
of `(\x -> x) Zero`. Fuel bounds each normalization search. Exit status
0 means checked, 1 reports invalid input and 2 reports usage or exhaustion.

Each successful `Checked` value includes a proof of `Checker.Judgment`
for the generated term and type. `demand_attained` and `demand_le`
establish attainability and minimality for a fixed scanned body.
The correspondence between source and generated terms is tested.
Completeness of inference remains open.

## Run a closed expression

Append `#run` commands after all equations. Start each one in column one
and indent any continuation. Each expression needs a type the checker
can infer from this file and the optional prelude. For example, add
`#run add (Succ Zero) (Succ Zero)` to a copy of
[fold-nat.linea](../examples/fold-nat.linea) and check it with `--prelude`.
The last line of output will be `Succ (Succ Zero)`.

The command checks the entire file before printing any results. Even a
bad final expression suppresses earlier output. After checking, `Source.results`
uses [`Checker.evaluateTotal`](../Linea/Core/TotalEvaluation.lean) on each
checked expression in order. It prints full source normal forms, including
type arguments and proofs. Each evaluation is pure. A failed search during
elaboration or checking can still report exhaustion.

[server.linea](../examples/server.linea) contains an exchange law, a finite
request handler, proofs for both branches and four calls. Run it with
`lake exe surface examples/server.linea`. The first pair ends in `On Off`.
The next two results start with `Done` and carry distinct request IDs.
The last starts with `Cancelled`. These are separate calls. The caller
selects each decision. Checking its ID and vector length leaves the
origin of the selected data to the caller.

Try replacing `pair y x` with `pair x y` in `route` alone. Both bodies
use each bit once. The exchange proof fails for the changed program.
If the proof also changes to demand the new order, both can pass. The
[order tests](../CoreTests/Run.lean) compare the generated slots against
the written operands independently of the supplied proof.

## Read a diagnostic

Run `lake exe surface --prelude examples/capture.linea`. This client
passes a linear input to a constructor whose field can be reused.

```text
examples/capture.linea:2:18: error[usage] a reusable argument cannot capture linear binder 'x'
  | bad x = MkUr Nat x
  |                  ^
examples/capture.linea:2:5: note bound here
```

The caller needs to provide an unrestricted input to make this definition
valid. By contrast, `examples/wrong-argument.linea` passes On to Succ.
That failure points at On and reports `expected Nat, found Bit`.

[Source spans](../Linea/Surface/Diagnostic.lean) count lines and Unicode
scalar columns from one. CR, LF and CRLF each start one new line. A tab
is one column and appears as a space. Excerpts show the original line.
Wide or combining characters in comments can affect terminal alignment.
The caret marks the relevant token or the head of a longer expression.
Related notes identify a signature, binder or previous declaration.
In a displayed type, `X#1` and `X#2` distinguish two binders both named
X by their positions from the outside. These labels are diagnostic output.
Try `lake exe surface --prelude examples/exhausted.linea` to see the
separate inconclusive result for a length that exceeds the search budget.

The Lean parser reports a `Diagnostic` with category, site, message and
optional related site. Surface checking returns `Error.invalid` with that
detail or `Error.exhausted` with a location. Syntax, scope and declaration
failures can occur before Core checking. After a negative Core decision,
[the explanation pass](../Linea/Surface/Explain.lean) uses the same inference
rules and usage scanner to localize type and usage failures. It respects
erased arguments and shared alternatives. An expanded definition is
reported at its reference. Diagnostics can fall back to a broader message
if no more specific source premise is available. The checker decides the
verdict independently. [Regression cases](../CoreTests/Diagnostics.lean) and
[CLI tests](../CliTests.lean) exercise the reported sites and output.
