# Build a standalone program

Package a pure function and choose its inputs **after** copying the file.
The executable contains the erased program, the checked prelude table,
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

## What can fail?

A surface file contains signed definitions against the ordinary prelude.
Use a named definition and put the call in its body. Module files,
new data declarations and `#run` requests are outside this input format.
The checked entry type must have exactly the Core shape of `Nat` or
`%1 Bit -> %1 Bit -> Bit`. The builder rejects other shapes even if
conversion could relate them. It checks the entire file. A failed build
returns a nonzero status and publishes no executable.

The [launcher](../Linea/Deploy/Runtime.lean) accepts either no arguments
or exactly two case-sensitive words, each `Off` or `On`, according to
the entry type. For example, `"$out/keep" On` fails with status 2.
On success it prints one bit or decimal numeral and exits with status 0.
Handled failures write a diagnostic to stderr and leave stdout empty.

| Status | Meaning |
| --- | --- |
| 2 | Wrong argument count or spelling |
| 3 | Inconclusive execution within the evaluator limit |
| 4 | The evaluator stopped without a complete result of the required shape |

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
3. For each of the four possible bit calls or the single closed number,
   the verifier rechecks the application in Core with a limit of 512
   and compares its erasure to the call assembled by the launcher.
   It computes the answer separately by [source evaluation](../Linea/Core/Evaluate.lean).
   The builder runs the executable on each input and checks exit status,
   stdout and stderr. Both evaluators have fuel 4096. Exhaustion in
   either prevents publication.
4. Each launch constructs a fresh call and invokes
   [Runtime.run](../Linea/Core/Observe.lean) with an empty store and the
   [strict strategy](runtime.md). It decodes only exact constructor
   tags or a full chain of grade-one successors ending in zero.

[Lean tests](../CoreTests/Deploy.lean) change the code, slots and table
and exercise malformed results and exhaustion. [Process tests](../scripts/test_package.py)
run copied files with an empty environment against the answers above.
Agreement with the source evaluator alone could miss a shared translation
error. These tests give finite evidence. They leave source elaboration,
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

On one arm64 macOS 27.3.1 host with Lean 4.36.0 and Python 3.15.3,
packaging including checks and linking took a median 1.98 s (1.96–2.95 s).
The first launch after publication took 76–98 ms. The next 20 launches
of the first copy took a median 3.02 ms (2.52–3.68 ms). The file was
2,486,768 bytes and depended on `libc++` and `libSystem`. One additional
`/usr/bin/time -l` run reported 3,866,624 bytes maximum resident size.
These samples include host overhead. They do not isolate evaluator time,
live data, allocations or stack depth.
