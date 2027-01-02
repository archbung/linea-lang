# Linea documentation

[Look up a word in the glossary](glossary.md)

## Get started

[Check your first function](getting-started.md#check-a-first-file), fix an
unused input and [run a calculation](getting-started.md#evaluate-a-number).
Start at the [installation steps](getting-started.md) if you need the tools.

## Write and check a program

| Guide | What you can do |
| --- | --- |
| [Getting started](getting-started.md) | Install the tools, check a function and fix a usage error. |
| [Language basics](language-basics.md) | Read grades, dependent types, indexed data and a proof. |
| [Universes](universes.md) | Omit zero levels, define a pair at two levels and fold a large list to a bit. |
| [Coinduction library](coinduction.md) | Pull a prefix, save the receiver and resume. |
| [Codata](codata.md) | Build an alternating stream and reply to a one-use request. |
| [Writing proofs](proofs.md) | Try computation, cases, replacement and induction. |
| [Surface syntax](surface.md) | Look up binders, [hidden arguments](surface.md#hidden-arguments), declarations, [experimental cases](surface.md#experimental-constructor-notation) and [diagnostics](surface.md#read-a-diagnostic). |
| [Static modules](modules.md) | Check clients against a signature, supply a provider and [share data across files](modules.md#declare-data-across-files). |
| [Standard library](standard-library.md) | Try [addition](standard-library.md#fold-a-natural-number), [choice](standard-library.md#prove-two-linear-programs-equal), [mirror](standard-library.md#return-a-mirrored-tree-with-a-proof) and [sorting](standard-library.md#sort-records-without-losing-ties). |
| [Delimited continuations](control.md) | Repeat a caller's suffix and keep a linear owner outside the boundary. |
| [Ordered effects](rows.md) | Pass first-class handlers and check request-dependent replies. |
| [Inline handlers](handlers.md) | Infer rows from a do block and forward requests to an outer handler. |
| [User-defined effects](effects.md) | Compose linear requests, handle state and choose a logger. |
| [Console programs](console.md) | Read and write bytes, replay a script and change a local handler. |
| [Standalone programs](standalone.md) | Package a checked program and supply inputs after copying the executable. |
| [Explicit Core](explicit-core.md) | Check and evaluate a closed term, set limits and interpret exit codes. |

## Key results

[Browse the results catalogue](results.md) for claims, assumptions, limits and evidence.

- [When are two universe levels equal?](results.md#when-are-two-universe-levels-equal)
  Compare level expressions under every assignment.
- [What survives evaluation?](metatheory.md) Explore why types and usage
  allowances survive each step and when evaluation must end.
- [What does erased code read?](runtime.md) Compare the checked program
  with two ways of running it.
- [What can I prove in Linea?](standard-library.md) See two ways to
  compose functions, a tree mirrored twice and a sort that respects ties.

## Contribute

[Read a Lean proof](reading-lean.md) in the browser or check a small example.
[Trace a first program](architecture.md) through parsing, checking and evaluation.
[Run the checks](../CONTRIBUTING.md#run-and-verify) and follow the
[pull request guide](../CONTRIBUTING.md#prepare-a-pull-request).
Use the [guide checklist](../CONTRIBUTING.md#maintain-a-guide) when editing docs.
For a language change, compare the [syntax](surface.md) with a
[working example](getting-started.md). For a proof, start below.

## Implementation and proofs

The [Lean implementation](../Linea/Core.lean) represents Core terms
with five forms. Follow a term from its binders to evaluation, or start
with the guarantee you want to inspect.

- [Checking and certificates](checking.md) covers substitution, usage, typed conversion, finite certificates and automatic checking.
- [Declarations](declarations.md) explains how Core generates operations and computation rules for data and codata.
- [Metatheory](metatheory.md) covers preservation, normalization, conservative extension, canonical forms and the interpretation of declarations.
- [Erasure and execution](runtime.md) relates source terms to erased runs and accounts for variable reads.

See [Contributing](../CONTRIBUTING.md) to run the tests and axiom audit.
The [roadmap](../ROADMAP.md) describes open questions.
