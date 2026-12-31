"""Compare a packaged lookup worker with local references in checked source."""
import argparse
import itertools
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
ADAPTER = ROOT / ".lake/build/bin/lexicalTests"
SHADOW = ROOT / "examples/package/shadow.linea"


def launch(worker, args, expected):
    run = subprocess.run([worker, *args.split()], env={}, capture_output=True, timeout=10)
    if (run.returncode, run.stdout, run.stderr) != (0, (expected + "\n").encode(), b""):
        raise AssertionError((args, expected, run))


def compare(worker, paths, expected=None, events=None):
    run = subprocess.run([ADAPTER, *paths], capture_output=True, text=True, timeout=120)
    if run.returncode or run.stderr:
        raise AssertionError(run.stderr or run)
    rows = [[] for _ in paths]
    streams = {}
    for line in run.stdout.splitlines():
        index, span, request, answer = line.split("\t")
        i = int(index)
        if span == "events":
            if i in streams:
                raise AssertionError("duplicate event stream")
            streams[i] = request, answer
        else:
            rows[i].append((span, request, answer))
    for i, uses in enumerate(rows):
        if not uses or (expected is not None and uses != expected[i]):
            raise AssertionError((paths[i].read_text(), uses, expected and expected[i]))
        request, answer = streams[i]
        if answer != " ".join([row[2] for row in uses] + ["Complete"]):
            raise AssertionError((request, answer, uses))
        if events:
            if expected is None:
                print(f"{paths[i]}  {request}  =>  {answer}")
            launch(events, request, answer)
        for span, request, answer in uses:
            if expected is None:
                print(f"{paths[i]}:{span}  {request}  =>  {answer}")
            launch(worker, request, answer)
    return rows, streams


def projections():
    # Compute expected positions directly from the written binder sequence.
    # Include '_' in the Core depth but never send it as a visible binding.
    for n in range(1, 5):
        for slots in itertools.product(("x", "y", "_"), repeat=n):
            for use in ("x", "y", "z"):
                src = "f : " + "Bit -> " * n + "Bit\nf " + " ".join(slots) + " = "
                key = (slots + (use,)).index
                args = [str(key(use)), str(n)]
                for pos in reversed(range(n)):
                    if slots[pos] != "_":
                        args.extend((str(key(slots[pos])), "term", str(pos)))
                if use in slots:
                    answer = f"Uses {n - 1 - slots[::-1].index(use)} {n}"
                else:
                    answer = f"Missing {n}"
                col = len(src.splitlines()[1]) + 1
                yield src + use, [(f"2:{col}:1", " ".join(args), answer)]


def controls():
    yield SHADOW.read_text(), [("2:14:1", "0 2 0 term 1 0 term 0", "Uses 1 2"),
                               ("2:17:1", "0 3 0 term 0", "Uses 0 3")]
    yield "f : Bit -> Bit -> Bit\nf x = \\x -> x", [
        ("2:13:1", "0 2 0 term 1 0 term 0", "Uses 1 2")]
    yield "f : Bit -> Bit\nf On = On", [("2:8:2", "0 1 0 term 0", "Uses 0 1")]
    yield "f : Type -> Type\nf a = a", [("2:7:1", "0 1 0 term 0", "Uses 0 1")]
    yield "f : Bit -> Bit\nf x = {- λ -} x", [("2:15:1", "0 1 0 term 0", "Uses 0 1")]
    yield "f : Bit -> Bit\nf x = {- λ -} missing", [("2:15:7", "1 1 0 term 0", "Missing 1")]
    yield "f : ((Bit -> Bit) -> Bit -> Bit) -> Bit -> Bit\nf g x = g (\\x -> x) x", [
        ("2:9:1", "0 2 1 term 1 0 term 0", "Uses 0 2"),
        ("2:18:1", "1 4 1 term 3 1 term 1 0 term 0", "Uses 3 4"),
        ("2:21:1", "1 5 1 term 1 0 term 0", "Uses 1 5")]
    yield "f : (Bit -> Bit) -> Bit -> Bit\nf g x = g (g (g (g (g x))))", [
        (f"2:{9+3*i}:1", f"0 {2+i} 1 term 1 0 term 0", f"Uses 0 {2+i}") for i in range(5)
    ] + [("2:23:1", "1 7 1 term 1 0 term 0", "Uses 1 7")]


def expected_events():
    # Hand-written traversals for controls(), including both sibling cases.
    yield "enter 0 0 enter 0 1 use 0 2 leave use 0 3 leave"
    yield "enter 0 0 enter 0 1 use 0 2 leave leave"
    for _ in range(3):
        yield "enter 0 0 use 0 1 leave"
    yield "enter 0 0 use 1 1 leave"
    yield "enter 0 0 enter 1 1 use 0 2 enter 1 3 use 1 4 leave use 1 5 leave leave"
    yield "enter 0 0 enter 1 1 use 0 2 use 0 3 use 0 4 use 0 5 use 0 6 use 1 7 leave leave"
    for n in range(1, 5):
        for slots in itertools.product(("x", "y", "_"), repeat=n):
            enter = [f"enter {slots.index(x)} {i}" for i, x in enumerate(slots) if x != "_"]
            for use in ("x", "y", "z"):
                key = (slots + (use,)).index(use)
                yield " ".join(enter + [f"use {key} {n}"] + ["leave"] * len(enter))


def test(worker, directory, events=None):
    paths, expected = [], []
    for i, (src, rows) in enumerate(itertools.chain(controls(), projections())):
        path = directory / f"{i}.linea"
        path.write_text(src + "\n", encoding="utf-8")
        paths.append(path)
        expected.append(rows)
    actual, streams = compare(worker, paths, expected, events)
    requests = list(expected_events())
    if len(requests) != len(paths) or len(streams) != len(paths):
        raise AssertionError("event count mismatch")
    for i, request in enumerate(requests):
        if streams[i][0] != request:
            raise AssertionError((i, streams[i], request))
    total = sum(map(len, actual))

    # Reversing just the two visible rows in the first call changes the
    # answer. Both bindings are in scope and have the same type.
    _, original, good = actual[0][0]
    words = original.split()
    reversed_scope = " ".join(words[:2] + words[5:] + words[2:5])
    launch(worker, reversed_scope, "Uses 0 2")
    # Change only the site. Compare the complete answer, including that site.
    words[1] = "1"
    launch(worker, " ".join(words), "Uses 1 1")
    if good != "Uses 1 2":
        raise AssertionError(good)

    if events:
        # Move a Leave across the argument. Only its binding should change.
        launch(events, "enter 0 0 enter 0 1 use 0 2 use 0 3 leave leave",
               "Uses 1 2 Uses 1 3 Complete")
        print(f"scope events passed {len(paths)} streams, {total} uses and the delayed leave")

    bad = [
        ("f : Bit -> Bit\nf x = Bit.Nope", "qualified name"),
        ("f : Bit -> Bit\nf x = Bit.On", "qualified name"),
        ("_ : Bit -> Bit\n_ x = miss", "unnamed definition"),
        ("_ : Bit -> Bit\n_ x = x", "unnamed definition"),
        ("f : Bit -> Bit\nf x = On", "nonlocal variable"),
        ("f : Bit -> Bit\nf x = (\\(y : Bit) -> y) x", "unsupported body"),
        ("f : Bit -> Bit\nf x = x\n#run f On", "expected one signed equation"),
        ("f : {%0 A : Type} -> A -> A\nf x = x", "hidden binder"),
        ("f : Bit -> Bit\nf x = missing x", "cannot align a partial check"),
        ("f : Bit -> Bit\nf x = one", "unrelated diagnostic"),
        ("f : Bad -> Bit\nf x = Bad", "unrelated diagnostic"),
        ("f : Bit -> Bit -> Bit -> Bit -> Bit -> Bit\nf a b c d e = e", "too many visible bindings"),
        ("f : (Bit -> Bit) -> Bit -> Bit\nf g x = g (g (g (g (g (g x)))))", "too many tokens"),
    ]
    path = directory / "unsupported.linea"
    for source, reason in bad:
        path.write_text(source + "\n")
        run = subprocess.run([ADAPTER, path], text=True, capture_output=True, timeout=10)
        if (run.returncode, run.stdout, run.stderr) != (1, "", f"{path}: {reason}\n"):
            raise AssertionError((source, run))
    print(f"lexical lookup passed {total} uses in {len(paths)} files, "
          f"{len(bad)} exclusions and two mutations")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--events", type=Path)
    parser.add_argument("worker", type=Path)
    parser.add_argument("files", nargs="*", type=Path)
    opts = parser.parse_args()
    binary = opts.worker.resolve()
    resolver = opts.events.resolve() if opts.events else None
    if opts.files:
        compare(binary, opts.files, events=resolver)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            test(binary, Path(tmp), resolver)
