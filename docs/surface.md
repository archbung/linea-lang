# Surface syntax and diagnostics

[All guides](README.md)

[Universe parameters](universes.md) work in single files and
[static modules](modules.md). Omit the levels at a use to select zero
for every parameter, as in `List Bit`.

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

`Type` denotes universe zero. Write `Type 1` for the next universe.
Application associates left and binds
tighter than the right-associative arrow. Types and values use the same
binders and applications. Parentheses in `(%0 A : Type)` keep the argument
visible, so the caller supplies `A` in `id A x`. Braces can supply a
[level](universes.md#read-the-syntax) or a [hidden argument](#hidden-arguments).
In `List.Nil {1} {Type}` the first argument sets the level and the
second supplies the element type.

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
_ = Refl
```

An equation signed with `_` checks an assertion without exporting a name.
You can write several in one file. Run
`lake exe surface --prelude examples/anonymous.linea` to check all three
equations. Only `keep` appears in the output. A bare `_` cannot
refer to a binder, including the final `_` in `\_ -> _`.

### Local inference

In `(\y -> y) x` the argument supplies the domain when its type can be
synthesized. Without a grade or an expected arrow the elaborator takes
the newest slot's demand from the Core usage scanner. Identity chooses
`%1`. In `\y -> f y` an unrestricted input to `f` requires `%w` even
though `y` occurs once. A bare `\y -> y` without a domain source
needs an annotation. This local algorithm does no general unification.

## Hidden arguments

Try `lake exe surface --prelude examples/implicit.linea`. Each identity
call in [the file](../examples/implicit.linea) produces `Zero`.

```linea
id : {%0 A : Type} -> %1 A -> A
id x = x

oneBit : List Bit
oneBit = List.Cons On List.Nil

#run id Zero
#run id {Nat} Zero
#run id {A = Nat} Zero
#run oneBit
```

The type of `Zero` supplies `Nat` in the first call. Braces in the next
two calls supply the argument by position or by its signature name.
A label can skip earlier hidden arguments. Keep labels in declaration
order and supply each at most once. A visible argument must come before
any override for a later slot.

Only erased binders can be hidden. Use `{%0 A : Type}` in a signed
definition or constructor field. On an equation's left side, write
the visible binders in order. The reader inserts hidden binders under
their signature names. Give them distinct names that do not collide
with the equation parameters. Local variables use their ordinary
function types and can shadow a definition without inheriting its labels.

A family takes its parameters explicitly, as in `List Bit`. Each
constructor inherits them as hidden arguments. In older files change
`List.Cons Bit On (List.Nil Bit)` to the form above or to
`List.Cons {Bit} On (List.Nil {Bit})`. For partial applications write
`Tip {A}` in place of `Tip A`. The parser never tries the old argument
order. Replace constructor placeholders such as `Vec.Nil _` by omission
or request inference explicitly with `Vec.Nil {_}` or `Vec.Nil {A = _}`.
An unbraced `_` in a visible argument position fails.

[Argument inference](../Linea/Surface/Arguments.lean) applies to direct
calls of signed definitions and constructors. It looks for a hidden
variable as the entire domain or result, or as an immediate argument of
a known family. For example, in `keep : {%0 n : Nat} -> %1 Vec Bit n ->
Vec Bit n`, the length can come from a separately known input type
or the expected result. Multiple candidates must agree by bounded
conversion. The first candidate in input order takes precedence among
equal terms, followed by the expected result. A fuel limit reports
exhaustion separately from a conflict.

A length under `Succ` or inside a sum does not determine an argument
by this rule. Give an override if no direct occurrence settles the
call. In particular, a result length of six leaves the two lengths
of an append open. The reader does no higher-order matching or proof
search. Every expansion still needs to pass the Core checker.
[Tests](../CoreTests/Implicit.lean) compare terms and grades with
explicit controls and exercise rejected calls.

## Experimental constructor notation

Run `lake exe surface --prelude examples/cases.linea`. You can still supply
every parameter and call the eliminators directly.

```linea
wrap : (%0 A : Type) -> %1 A -> Vec A (Succ Zero)
wrap A x = Vec.Cons Zero x Vec.Nil

choose : %1 Bit -> %1 Bit -> Bit
choose b x = case b of
  Off -> x
  On -> x
```

In `wrap`, the result `Vec A (Succ Zero)` and the type of `x` agree on
`A`. The expected tail `Vec A Zero` determines the element type of
`Vec.Nil`. Write the predecessor `Zero` explicitly because its field
has parentheses. A bare `#run Vec.Nil` lacks an expected type.
Use `#run Vec.Nil {Bit}` instead. An ambiguous `Nil` still needs its owner.

Use `case name of` as the entire body of a signed equation. Indent
the branches equally, in declaration order. Indent a continuation
further. The named scrutinee supplies the family and its parameters.
The expected result type supplies a constant motive. Both uses of
`x` in `choose` share a single allowance. Its body expands to `Bit.elim (\_ -> Bit) x x b`. Each branch must use
the linear input once.

In [server.linea](../examples/server.linea), compare `byCases` with
`handle`. The first branch binds the received vector.

```linea
byCases : (i : Nat) -> {%0 n : Nat} -> %1 Decision i n -> Reply i n
byCases i d = case d of
  Ready xs -> Done i Refl xs
  Stop -> Cancelled i Refl
```

At a call, a decision with known type `Decision i n` supplies `n`.
Inside the handler, `Reply i n` supplies the parameters of `Done`.
Then `Id Nat i i` supplies the arguments of `Refl`. The live tag
`i` and payload `xs` still come from the program.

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
among visible declarations. In a single file, qualify constructors of
your own [polymorphic families](universes.md#read-the-syntax) and of
higher-level prelude instances. Local binders take precedence. The reserved
names `elim` and `elimW` select linear and unrestricted scrutiny under
the family name. Only a family with exactly one fieldless constructor
also has `F.elim0`. See the [tests](../CoreTests/Data.lean).

## Declare codata

Use the same layout as [data](#declare-data). Give at least one named
observation. Here is an excerpt from [box.linea](../examples/codata/box.linea).

```linea
codata Box : Type where
  get : %1 Box -> Bit
```

Write the receiver type in full with an explicit `%1` or `%w`. The
receiver is anonymous. For an indexed family, bind the current erased
index just before it. Call the observation by its qualified name,
`Box.get`. The names `intro` and `roll` are reserved for the two generated
ways to build a value. See [Codata](codata.md) for argument order,
grades and supported results. Use a single file for these declarations.

## Checking a file

Plain `surface FILE` starts with an empty table. Add `--prelude` to use
the [standard library](standard-library.md). Both forms check
[polymorphic declarations](universes.md#know-the-checking-boundary),
admit the complete concrete table and check signed definitions in order.
Earlier definitions expand to checked closed terms. Use
[`--modules`](modules.md) for imports. General pattern matching and
recursive equations remain open.

From Lean, [`Surface.loadBytes`](../Linea/Surface.lean) checks a file
from scratch. [`Library.checkBytes`](../Linea/Library.lean) includes the
prelude. Use [`Surface.check` or `Surface.checkFile`](../Linea/Surface/Elaboration.lean)
for an expression or signed equations against an existing environment
with fixed declaration slots. The
[tests](../CoreTests/Surface.lean) supply Nat and check the exact elaboration
of `(\x -> x) Zero`. Fuel bounds each normalization search. Exit status
0 means checked and 1 means the program was rejected. Status 2 covers
incorrect command usage, an unreadable file (`cannot read FILE`) or
inconclusive checking when search runs out of fuel. Errors go to stderr
and suppress all program output.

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
uses [`Checker.evaluateTotal`](../Linea/Core/Mixed/TotalEvaluation.lean) on each
checked expression in order. It prints full source normal forms, including
type arguments and proofs. The printer shows hidden arguments in Core
order without braces, so reinsert braces before using that output in a
surface file. Each evaluation is pure. A failed search during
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

Look up [common failures and working repairs](diagnostics.md) by question.

Run `lake exe surface --prelude examples/capture.linea`. This client
passes a linear input to a constructor whose field can be reused.

```text
examples/capture.linea:2:14: error[usage] a reusable argument cannot capture linear binder 'x'
  | bad x = MkUr x
  |              ^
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
detail. Inconclusive results include a location and distinguish normalization
fuel (`Error.exhausted`) from the [universe checking limits](universes.md)
(`Error.levelLimit`). Syntax, scope and declaration
failures can occur before Core checking. After a negative Core decision,
[the explanation pass](../Linea/Surface/Explain.lean) uses the same inference
rules and usage scanner to localize type and usage failures. It respects
erased arguments and shared alternatives. An expanded definition is
reported at its reference. Diagnostics can fall back to a broader message
if no more specific source premise is available. The checker decides the
verdict independently. [Regression cases](../CoreTests/Diagnostics.lean) and
[CLI tests](../CliTests.lean) exercise the reported sites and output.
