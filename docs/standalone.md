# Build a standalone program

Package a pure function and choose its inputs **after** copying the file.
The executable contains the erased program, its checked declaration table,
Linea's strict evaluator and the Lean runtime. It runs on a compatible
host with system libraries. You can leave the source, Python, Lake,
Lean installation and Linea checkout on the build machine.

## Try two bits

From the repository root, use Python 3 and the [pinned Lean and Lake
toolchain](getting-started.md). Choose fresh output paths on a filesystem
that supports hard links. The [builder](../scripts/package.py) builds the
required tools and refuses to overwrite existing files.

```sh
out=$(mktemp -d)
python3 -I -B scripts/package.py examples/package/bits.linea keep -o "$out/keep" --record "$out/record"
python3 -I -B scripts/package.py examples/package/bits.linea choose -o "$out/choose"
"$out/keep" Off On
"$out/keep" On Off
"$out/choose" On Off
```

Expect `On`, `Off`, then `On`, each on its own line.
[Both functions](../examples/package/bits.linea) take a selector and a
payload. Each consumes the selector by case analysis. `keep` returns
the payload in either arm. `choose` flips it in the On arm. Reversing
the arguments preserves every answer for `choose` and changes two for
`keep`. That makes `keep` a useful check on the launcher's argument order.

| Selector | Payload | keep | choose |
| --- | --- | --- | --- |
| Off | Off | Off | Off |
| Off | On | On | On |
| On | Off | Off | On |
| On | On | On | Off |

## Try a closed calculation

Using the same output directory, build [next applied to zero](../examples/package/next.linea)
and [explicit Core addition](../examples/add.core). Omit the definition
name for a single explicit Core request.

```sh
python3 -I -B scripts/package.py examples/package/next.linea answer -o "$out/one"
python3 -I -B scripts/package.py examples/add.core -o "$out/three"
"$out/one"
"$out/three"
lake exe core check "$out/record/entry.core"
```

Expect `1`, `3` and `accepted`. The optional record contains the exact
`input`, a printable expanded request with its type in `entry.core` and
the generated constant in `Payload.lean.txt`. Keep the toolchain and
checkout revision with the record for replay. Only the executable is
needed at launch.

## Package an ordered lookup

The [scope module](../examples/package/Scope.linea) describes an ordered
list of bindings and the two possible answers. The [worker](../examples/package/Lookup.linea)
compares numeric spellings and folds over that list. Build it once, then
change the scope at launch.

```sh
python3 -I -B scripts/package.py --lookup examples/package/Lookup.linea -o "$out/lookup" --record "$out/worker"
"$out/lookup" 2 7  2 type 6  3 term 2  2 term 4  2 term 5
"$out/lookup" 2 7  2 type 6  3 term 2  2 term 5  2 term 4
"$out/lookup" 2 7  2 type 6  3 term 2
```

Expect `Uses 4 7`, `Uses 5 7` and `Missing 7`. The first two arguments
are the query and its use site. Supply zero to four triples of key,
namespace (`term` or `type`) and declaration ID, nearest binding first.
Each number in the request and answer is one ASCII digit from 0 through 7. These limits keep the
input small for the experiment. A miss is a successful result, distinct
from an ID of zero or a malformed request.

The caller interns names as numbers and supplies the visibility order.
The adapter maps `type` to `On` and `term` to `Off`, builds constructor
applications in order and decodes the result. The Linea function chooses
the first matching term. This exercises one operation a compiler needs.
The compiler still does its own name resolution.

`--lookup` selects `lookup : Scope -> Nat -> Nat -> Result`. The builder
checks the prelude, the repository's `Scope.linea` and the selected
worker in that order through [module bootstrap](../Linea/Modules/Assembly.lean).
The build record includes `Scope.linea`. Its `entry.core` requires the
extended table and is checked during packaging. The ordinary `core check`
command knows only the prelude. To replay the worker on the same revision,
pass `"$out/worker/input"` with `--lookup` and a fresh output path.

### Compare lookup with the frontend

Use the worker from the previous example. Build the test adapter and
compare both uses of `x` in [this equation](../examples/package/shadow.linea).

```linea
f : Bit -> Bit
f x = (\x -> x) x
```

```sh
lake build lexicalTests
python3 -I -B scripts/test_lexical.py "$out/lookup" examples/package/shadow.linea
```

| Use on line 2 | Request sent to the worker | Expected from checked Core |
| --- | --- | --- |
| Column 14, inside the lambda | `0 2 0 term 1 0 term 0` | `Uses 1 2` |
| Column 17, outside it | `0 3 0 term 0` | `Uses 0 3` |

[The adapter](../LexicalTests.lean) numbers binders and uses together
from zero, visiting a function before its argument. A spelling gets the
number of its first occurrence. Each use keeps its own number as the
site and its original line, column and width for reporting. Before
checking, the adapter records every visible named binder nearest first.
Only this numeric request reaches the worker.

The ordinary [frontend](../Linea/Surface.lean) independently checks the
file. The adapter reads each local variable index from the resulting
Core term and counts back through the enclosing lambdas to recover the
binder number. An anonymous binder occupies a Core slot and contributes
no name to the request. A single unknown use counts as a miss only if
the compiler reports that name at the exact source span.

Run the same command without the file to replay [the comparison suite](../scripts/test_lexical.py).
It includes all one-to-four parameter lists over `x`, `y` and `_` with
a final use of `x`, `y` or `z`. Reversing the two rows of the first
request above returns `Uses 0 2`. Changing only its site to 1 returns
`Uses 1 1`. Comparing just the result type or the binder misses errors.

Each file contains one named, signed definition with explicit parameters.
The body may contain local names, unannotated lambdas and applications
that preserve the parsed shape. The test covers up to eight binder and
use positions and four visible names, including shadowed declarations.
Every local uses the term namespace, even a parameter of type `Type`.
Qualified names, global references, hidden arguments, partial checks with several uses
and module alias resolution fall outside the comparison. The parser is
shared. Agreement on these cases leaves general resolution correctness
open.

## Construct scopes in Linea

The [event worker](../examples/package/Resolve.linea) starts with an
empty scope. Give it a single traversal of the same shadowing example.

```sh
python3 -I -B scripts/package.py --events examples/package/Resolve.linea -o "$out/resolve"
"$out/resolve" enter 0 0 enter 0 1 use 0 2 leave use 0 3 leave
"$out/resolve" enter 0 0 enter 0 1 use 0 2 use 0 3 leave leave
```

Expect `Uses 1 2 Uses 0 3 Complete` on the first run. Moving the first
`leave` past the second use gives `Uses 1 2 Uses 1 3 Complete`.
Both declarations have key 0. The second use can see declaration 1
only while the inner lambda is open.

The launcher encodes up to 16 [events](../examples/package/Events.linea).
Every numeric field is one ASCII digit from 0 through 7.

| Event | Action in Linea |
| --- | --- |
| `enter KEY ID` | Push a term binding on the current scope. |
| `use KEY SITE` | Run [lookup](../examples/package/Lookup.linea) and record the result in order. |
| `leave` | Restore the outer scope or stop with `Invalid` on an empty scope. |

A fold over the events builds a function from the current scope to
the remaining answers. At the end, an empty scope gives `Complete`.
Unclosed bindings give `Invalid`. An invalid stream can have earlier
answers, for example `enter 0 0 use 0 1` gives `Uses 0 1 Invalid`.
Accept a comparison only with a final `Complete`. Both markers are
ordinary Linea results with exit status 0. Malformed event syntax
fails at the launcher. Even well-formed inputs can exhaust fuel.
Four copies of `enter 7 7`, four of `use 7 7` and four leaves reach
that limit on this evaluator.

To compare both workers with the frontend, use the earlier lookup
binary and test adapter. Omit the source path to run the full suite.

```sh
python3 -I -B scripts/test_lexical.py --events "$out/resolve" "$out/lookup" examples/package/shadow.linea
```

The host still parses the source and numbers spellings and positions.
It emits an enter and leave around each named lambda body. Anonymous
binders advance the position without emitting either event. Only the
older lookup comparison sends visible rows. The event stream comes
from a separate traversal of the same syntax. The tests check every
stream and compare all answers in a file with the same checked Core
indices or located miss. Production resolution is unchanged.

`--events` selects `resolve : Events -> Answers`. The build record
includes `Scope.linea`, `Lookup.linea` and `Events.linea` from the
checkout. A mutation that resumes with the inner scope on exit
type-checks but fails the builder’s shadowing sample.

## What can fail?

Without either worker flag, a surface file contains signed definitions against the ordinary prelude.
Use a named definition and put the call in its body. Module files,
new data declarations and `#run` requests are outside this input format.
The checked entry type must have exactly the Core shape of `Nat` or
`%1 Bit -> %1 Bit -> Bit`. The builder rejects other shapes even if
conversion could relate them. It checks the entire file. A failed build
returns a nonzero status and publishes no executable.

The [launcher](../Linea/Deploy/Runtime.lean) accepts no arguments
for Nat, exactly two case-sensitive words (`Off` or `On`) for a Bit
function, or one of the worker forms above. For example, `"$out/keep" On` fails with status 2.
On success it prints one bit, numeral, lookup answer or event result and exits with status 0.
Handled failures write a diagnostic to stderr and leave stdout empty.

| Status | Meaning |
| --- | --- |
| 2 | Wrong argument count, spelling or numeric range |
| 3 | Inconclusive execution within the evaluator limit |
| 4 | The evaluator stopped with a malformed result or an out-of-range lookup field |

## What gets checked?

1. The [build tool](../Linea/Deploy/Build.lean) checks a snapshot and
   selects the closed entry. The [emitter](../Linea/Deploy/Emit.lean)
   renders a typed Lean constant using constructors and numbers. It
   embeds the whole table, the constructor slots for decoding and the
   erasure of the entry before evaluation.
2. Lean compiles that constant once. A verifier and the launcher link
   the same object. The verifier rereads the snapshot and compares the
   linked data structurally with the checked table, slots and erasure.
   It parses the printed Core record back and compares term and type.
3. For every Bit or Nat input and four sample calls per worker, the verifier
   rechecks the application in Core with a limit of 512
   and compares its erasure to the call assembled by the launcher.
   It computes the answer separately by [source evaluation](../Linea/Core/Evaluate.lean).
   The builder runs the executable on each input and checks exit status,
   stdout and stderr. Both evaluators have fuel 4096. Exhaustion in
   either prevents publication.
4. Each launch constructs a fresh call and invokes
   [Runtime.run](../Linea/Core/Observe.lean) with an empty store and the
   [strict strategy](runtime.md). It decodes only exact constructor
   tags, complete grade-one numerals and fully applied lookup and event results.

[Lean tests](../CoreTests/Deploy.lean) change the code, slots and table
and exercise malformed results and exhaustion. [Process tests](../scripts/test_package.py)
run copied files with an empty environment against the answers above.
The lookup tests compare 49 queries with a separate scan. Swapping the
declaration and site in Linea still type-checks, but the builder rejects
`Uses 7 4` for the first example. A change that ignores key zero passes
all four build samples. Only the wider tests expose that error.
Agreement with source evaluation alone could miss both. These tests give finite evidence. They leave source elaboration,
the host compiler, linker, operating system and native runtime trusted.
The layout is internal to one build. Rebuild together when Core changes.
This experiment makes no general code generation or memory bound claim.

## Measure a build

With the tools already built, time three separate packaging commands for
`keep` using fresh paths and records. Time each new file on `Off On` once,
then 20 more times in separate processes with an empty environment,
capturing output. Include process startup and exit. Inspect file size
with `wc -c` and dependencies with `otool -L` on macOS or `readelf -d`
on Linux.

At [the first packaging revision](https://github.com/archbung/linea-lang/tree/880fa32a0d91246809cb0c7b14dfee56b4fb4fe7967c4ff0698be6ac50e32a2a)
on one arm64 macOS 27.3.1 host with Lean 4.36.0 and Python 3.15.3,
packaging including checks and linking took a median 1.98 s (1.96–2.95 s).
The first launch after publication took 76–98 ms. The next 20 launches
of the first copy took a median 3.02 ms (2.52–3.68 ms). The file was
2,486,768 bytes and depended on `libc++` and `libSystem`. One additional
`/usr/bin/time -l` run reported 3,866,624 bytes maximum resident size.
These samples include host overhead. They do not isolate evaluator time,
live data, allocations or stack depth.
