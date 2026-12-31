# Contributing to Linea

Start with [a working example](docs/getting-started.md) and the
[guide to the implementation](docs/README.md#implementation-and-proofs).
If you have found a bug, include the smallest input that shows it,
the command, the expected result and the actual output. For a proposed
change to the language, describe which programs would change behavior.

## Prepare a pull request

1. Create a branch from current `master`. Keep each PR focused on one change.
2. Add a regression case. Use [CoreTests](CoreTests.lean) for checker and proof
   examples and [CliTests.lean](CliTests.lean) for command output and exit codes.
   If a module embeds a file with `include_str`, declare the file as a
   byte-traced input and add it to the target’s `needs` in [lakefile.toml](lakefile.toml).
3. Update the affected [guides](docs/README.md) and examples. For a proof,
   name the declaration, list its assumptions and explain what the result
   lets a caller conclude. Keep proofs free of `sorry` and new axioms.
4. Run the checks below and `git diff --check`. Open a PR against `master`
   describing the change, the evidence and any limitations. Keep the branch
   current and wait for the required [Lean check](.github/workflows/lean.yml).

## Write proofs for a reader in a browser

Can someone follow the argument without a Lean goal display?

- State the assumptions and conclusion so the theorem makes sense on
  its own. Name facts by their role. In [normalizeBoth](Linea/Core/Normalization/Candidates.lean),
  the identity substitution and typing of the type explain why we can
  apply the same argument twice. Give a reusable step its own lemma.
- Keep short computations short. [Grade.linear_iff](Linea/Core/Grade.lean)
  exposes the key rewrite before deciding the remaining finite cases.
  For larger arguments, name intermediate facts before using automation.
- Keep `Checks` and `Checker.Judgment` as conjunctions. Follow
  [the accessor decision](https://github.com/archbung/linea-lang/issues/67#issuecomment-8223115852)
  for recurring facts such as `h.admitted` and `h.checks.typed`.
  See the [checked comparison](https://github.com/archbung/linea-lang/issues/67#issuecomment-8223017072)
  for a complete example.
  In [Checks.preserve](Linea/Core/Preservation.lean), make validity,
  typing and usage visible. Use a helper with named arguments when
  constructing all three, or destructure a one-off grouping locally.
- Open a module with its purpose and a useful entry point. Explain a
  surprising invariant or step nearby. Put intuition, informal proofs,
  diagrams and longer examples in a flat guide under `docs/`.
- For a counterexample, name the assumption removed and show what
  fails. Include a nearby passing case that restores it.

## Run and verify

Use the [pinned Lean toolchain](lean-toolchain) with Lake. Run these
commands from the repository root. There are no external Lean packages.
The process tests also use Python 3 and [native tools](#standalone-programs).

```sh
lake build
lake test
lake lean Audit.lean
lake exe core
lake exe cliTests
```

### Add a diagnostic regression

In [Diagnostics](CoreTests/Diagnostics.lean), call `pair` with a failing
program, a minimal repair and the exact category, span, message and note.
Use `signedAndRun` when both forms should agree. Count columns from one
in the `#run` line. The helper adjusts for the shorter equation prefix.
Use `diagnosticPair` in [CliTests](CliTests.lean) for rendered errors and
exit codes. Check inconclusive results separately with exit 2. Run
`lake test` (including all 135 branch combinations) and `lake exe cliTests`.

### How CI works

The test target uses Lake's `precompileImports` to run the imported
checker and evaluator as native code during regression tests. A first
`lake test` builds shared libraries for those imports. Changes to a
library can trigger a wider test rebuild. Lean still checks the proof
terms in the kernel, including the `decide +kernel` proofs. CI reports
the five commands separately so changes in test cost are visible.

Pull request checks can start with compiled modules, native libraries
and Lake traces from a successful clean push to `master` at the exact
base revision. Lake checks the declared inputs and rebuilds affected
targets. Files embedded by `include_str` use byte traces so changes to
line endings also trigger a rebuild. All five commands still run. Missing artifacts, a removed
Lean module or a change to the workflow, toolchain or package configuration
give a cold build. Only a push to `master` publishes a build, kept for
seven days. The audit inspects compiled declarations. Reusing a module
relies on the build that checked its proof. Use a fresh checkout for an
independent clean run.

### What to expect

The demo prints `shared: true` and `missing: false`. Run
`lake exe core shared` for acceptance (exit 0) or
`lake exe core missing` for rejection (exit 1). See also
[explicit Core](docs/explicit-core.md).

[Tests](CoreTests.lean) cover capture, simultaneous substitution, declaration
ordering, scope extension, all 27 grade combinations, typed branch and field
examples, partial application, erasure and a three-method group.
[CLI tests](CliTests.lean) check both output streams and exit codes.
The [console tests](scripts/test_console.py) also require Python 3.9+
and POSIX pipes. They launch fresh processes and check exact bytes,
including output while stdin is still open. Injected provider tests
in Lean check attempts, acknowledgements and failures.

The explicit Core tests print seven expanded calls from the four clients. On these closed
inputs they compare strict erased results and weak constructor heads
with the source and check that both logs are empty. Replay the tied
sort after running `lake exe cliTests` with

```sh
lake exe core check .lake/build/explicit/sorted.core
lake exe core eval .lake/build/explicit/sorted.core
```

The three payloads occur in order 1, 2, 0. Reversing the two Off
payloads would preserve key order and fail this test.

### Standalone programs

`lake exe cliTests` runs [the packaging tests](scripts/test_package.py).
They build native programs including a lookup worker with the pinned toolchain and Python 3,
inspect dependencies with `otool` on macOS or `readelf` on Linux and run
copies in an empty environment. See [standalone programs](docs/standalone.md)
to inspect the build record and replay a single case. The suite also
[compares local bindings](docs/standalone.md#compare-lookup-with-the-frontend)
with the copied lookup worker and checks the expected source positions.
It also sends [scope events](docs/standalone.md#construct-scopes-in-linea)
to a second worker and compares the whole sequence of answers.

### Axiom and import audit

The [audit](Audit.lean) checks the compiled library, tests and executables
for dependencies on axioms outside `propext` and `Quot.sound`.
It also verifies all five term constructors and checks the transitive
imports of Core, the four production executables and the standalone
runtime. Core imports only its own modules and Lean's prelude. The
standalone runtime has the same restriction on its dependencies.
Build first so all executable modules are available.

## Maintain a guide

- [ ] Keep guides directly under `docs/`. Link from the relevant task in
  [the index](docs/README.md) and from a page readers already use.
  Follow changed relative links in the Markdown preview, including each
  heading fragment. Before renaming a heading, search for its old anchor
  and keep it available to existing links.
- [ ] Label complete inputs, excerpts and intentional failures. Run each
  complete example from the root with the stated prelude and limits.
  Compare output, stderr and exit status. For a failure, try the repair too.
- [ ] After `lake build`, copy one complete Lean block including imports
  into `.lake/build/Guide.lean` and run `lake env lean .lake/build/Guide.lean`.
  This uses the [pinned toolchain](lean-toolchain). Repeat for each block.
  The [substitution example](docs/checking.md#how-does-a-variable-survive-substitution)
  succeeds silently when its guard passes.
- [ ] For a new claim, update [the results catalogue](docs/results.md).
  Name and link the evidence, explain why it matters, and state assumptions,
  scope and limits. Distinguish a theorem proved in Lean, a proof written
  in Linea and a test on particular inputs. See [finite preservation](docs/results.md#does-a-step-invalidate-the-check).

Keep short reasoning cues in source and longer explanations in the guides.
