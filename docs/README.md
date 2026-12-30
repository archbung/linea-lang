# Linea documentation

## Write and check a program

| Guide | What you can do |
| --- | --- |
| [Getting started](getting-started.md) | Install the tools, check a function and fix a usage error. |
| [Language basics](language-basics.md) | Read grades, dependent types, indexed data and a proof. |
| [Surface syntax](surface.md) | Look up binders, [hidden arguments](surface.md#hidden-arguments), declarations, [experimental cases](surface.md#experimental-constructor-notation) and [diagnostics](surface.md#read-a-diagnostic). |
| [Standard library](standard-library.md) | Try [addition](standard-library.md#fold-a-natural-number), [choice](standard-library.md#prove-two-linear-programs-equal), [mirror](standard-library.md#return-a-mirrored-tree-with-a-proof) and [sorting](standard-library.md#sort-records-without-losing-ties). |
| [Explicit Core](explicit-core.md) | Check and evaluate a closed term, set limits and interpret exit codes. |

## Implementation and proofs

The [Lean implementation](../Linea/Core.lean) represents Core terms
with five forms. Follow a term from its binders to evaluation, or start
with the guarantee you want to inspect.

- [Checking and certificates](checking.md) covers substitution, usage, typed conversion, finite certificates and automatic checking.
- [Declarations](declarations.md) explains how a data declaration generates constructors, eliminators and computation rules.
- [Metatheory](metatheory.md) covers preservation, normalization, conservative extension, canonical forms and the interpretation of declarations.
- [Erasure and execution](runtime.md) relates source terms to erased runs and accounts for variable reads.

See [Contributing](../CONTRIBUTING.md) to run the tests and axiom audit.
The [roadmap](../ROADMAP.md) describes open questions.
