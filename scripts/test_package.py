"""Exercise the user command, then run only copies of the delivered files."""
import itertools
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
DRIVER = [sys.executable, "-I", "-B", ROOT / "scripts/package.py"]
BITS = ROOT / "examples/package/bits.linea"
MIXED = ROOT / "examples/package/mixed.linea"
LOOKUP = ROOT / "examples/package/Lookup.linea"
CASES = list(itertools.product(("Off", "On"), repeat=2))


def expect(cmd, code, out, err, **kwargs):
    run = subprocess.run(cmd, capture_output=True, timeout=120, **kwargs)
    if (run.returncode, run.stdout, run.stderr) != (code, out, err):
        raise AssertionError(run)


def dependencies(path):
    if sys.platform == "darwin":
        lines = subprocess.check_output(["otool", "-L", path]).splitlines()[1:]
        if any(not line.strip().startswith((b"/usr/lib/", b"/System/Library/")) for line in lines):
            raise AssertionError(lines)
    elif sys.platform == "linux":
        lines = subprocess.check_output(["readelf", "-d", path]).splitlines()
        for line in lines:
            if b"NEEDED" in line and any(x in line.lower() for x in (b"lean", b"lake", b"linea")):
                raise AssertionError(line)


def build(directory, name, source, *entry):
    binary = directory / name
    record = directory / (name + "-record")
    subprocess.run([*DRIVER, source, *entry, "-o", binary, "--record", record],
                   cwd=directory, check=True, timeout=120)
    assert (record / "input").read_bytes() == source.read_bytes()
    assert (record / "Payload.lean.txt").read_text().startswith("import Linea.Deploy.Runtime\n")
    if "--lookup" in entry:
        assert (record / "Scope.linea").read_bytes() == LOOKUP.with_name("Scope.linea").read_bytes()
        assert "Scope.elimW" in (record / "entry.core").read_text()
    elif source == MIXED:
        # The verifier parses this request in the expanded table.
        request = (record / "entry.core").read_text()
        assert "Pair.elimW{0}{1}{0}" in request and "Pair.Mk{0}{1}" in request
    else:
        expect([ROOT / ".lake/build/bin/core", "check", record / "entry.core"],
               0, b"accepted\n", b"", cwd=directory)
    dependencies(binary)
    return binary


def reject(directory, source, entry, reason):
    path = directory / "bad"
    output = directory / "forbidden"
    path.write_text(source)
    run = subprocess.run([*DRIVER, path, *entry, "-o", output], capture_output=True,
                         cwd=directory, timeout=120)
    if run.returncode != 1 or reason not in run.stderr or output.exists():
        raise AssertionError(run)


def check_worker_levels(directory, source):
    """The lookup adapter still requires a concrete Scope -> Nat -> Nat -> Result."""
    helper = """  carry {u : Level} : (%0 A : Type u) -> %0 A -> %1 S.Result -> S.Result
  carry A x r = r

"""
    worker = source.replace("  import Compiler.Scope", "  import Prelude.List as L\n  import Compiler.Scope")
    worker = worker.replace("  lookup :", helper + "  lookup :").replace(
        "(S.Missing site)", "(carry {1} (L.List {1} Type) (L.Nil {1} {Type}) (S.Missing site))")
    assert "carry {1}" in worker
    shutil.copy2(LOOKUP.with_name("Scope.linea"), directory)
    path = directory / "levels.linea"
    cmd = [ROOT / ".lake/build/bin/emit", "lookup", path]
    path.write_text(worker)
    emitted = subprocess.check_output(cmd, cwd=directory, timeout=120)
    assert b".lookup" in emitted
    extra = "  data Extra {u : Level} : Type u where\n    E : Extra {u}\n\n  same :"
    scheme = source.split("  lookup :")[0] + """  lookup {u : Level} : S.Scope -> N.Nat -> N.Nat -> S.Result
  lookup s n site = S.Missing site
"""
    for text, reason in [
        (worker.replace("carry {1}", "carry {0}"), b"error[type]"),
        (worker.replace("L.Nil", "Nil"), b"error[scope]"),
        (worker.replace("  same :", extra), b"unexpected lookup declarations"),
        (scheme, b"missing lookup definition"),
    ]:
        path.write_text(text)
        bad = subprocess.run(cmd, cwd=directory, capture_output=True, timeout=120)
        if bad.returncode != 1 or bad.stdout or reason not in bad.stderr:
            raise AssertionError(bad)


def check_lookup(clean):
    # Independently scan left to right. The worker instead folds the tail first.
    alphabet = [(0, "term", 0), (0, "term", 1), (0, "type", 2), (1, "term", 2)]
    cases = [(query, 3, rows) for n in range(3)
             for rows in itertools.product(alphabet, repeat=n) for query in (0, 1)]
    skip = [(2, "type", 6), (3, "term", 2)]
    hits = [(2, "term", 4), (2, "term", 5)]
    cases += [(2, 7, skip + hits), (2, 7, skip + hits[::-1]), (2, 4, skip + hits),
              (2, 7, skip), (7, 7, [(7, "type", 7)] * 3 + [(7, "term", 7)]),
              (7, 0, [(7, "term", 0)] * 4), (7, 7, [(7, "type", 7)] * 4)]
    for query, site, rows in cases:
        args = [str(query), str(site)] + [str(field) for row in rows for field in row]
        chosen = next((i for k, kind, i in rows if k == query and kind == "term"), None)
        answer = f"Missing {site}" if chosen is None else f"Uses {chosen} {site}"
        expect([clean / "lookup", *args], 0, (answer + "\n").encode(), b"", cwd=clean, env={})

    bad = [[], ["1"], ["1", "2", "3"], ["1", "2", "3", "term"],
           ["1", "2", "3", "Term", "4"], ["0", "0"] + ["0", "term", "0"] * 5]
    for pos in (0, 1, 2, 4):
        for word in ("", "-1", "00", "+1", "8", "10", "１", "0 "):
            args = ["1", "2", "3", "term", "4"]
            args[pos] = word
            bad.append(args)
    for args in bad:
        expect([clean / "lookup", *args], 2, b"",
               b"expected QUERY SITE and up to four KEY (term|type) ID triples, digits 0 to 7\n",
               cwd=clean, env={})

    # A well-typed worker that ignores key zero passes the four build
    # samples. The same launch must follow the embedded code in each file.
    args = ["0", "3", "0", "term", "1"]
    expect([clean / "lookup", *args], 0, b"Uses 1 3\n", b"", cwd=clean, env={})
    expect([clean / "skip-zero", *args], 0, b"Missing 3\n", b"", cwd=clean, env={})
    print(f"lookup passed {len(cases)} comparisons, {len(bad)} rejections and the key-zero mutation")


def test(clean):
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        for name in ("choose", "keep"):
            shutil.copy2(build(directory, name, BITS, name), clean)
        shutil.copy2(build(directory, "one", ROOT / "examples/package/next.linea", "answer"), clean)
        shutil.copy2(build(directory, "two", MIXED, "answer"), clean)
        shutil.copy2(build(directory, "three", ROOT / "examples/add.core"), clean)
        shutil.copy2(build(directory, "lookup", LOOKUP, "--lookup"), clean)
        source = LOOKUP.read_text()
        check_worker_levels(directory, source)
        reject(directory, source.replace("S.Uses ident site", "S.Uses site ident"),
               ["--lookup"], b"returned Uses 7 4, expected Uses 4 7")
        reject(directory, source.replace("lookup", "other"), ["--lookup"], b"missing lookup")
        mutant = directory / "SkipZero.linea"
        mutant.write_text(source.replace("(same key query)",
                          r"(B.Bit.elim (\_ -> B.Bit) (same key query) B.Off (same key N.Zero))"))
        shutil.copy2(build(directory, "skip-zero", mutant, "--lookup"), clean)
        reject(directory, "bad : %1 Bit -> %1 Bit -> Bit\nbad b x = x\n", ["bad"], b"usage")
        reject(directory, "f : Bit -> Bit -> Bit\nf b x = x\n", ["f"], b"unsupported entry type")
        reject(directory, "x : Nat\nx = Zero\n#run x\n", ["x"], b"error[")
        reject(directory, "data Coin : Type where\n  Heads : Coin\nx : Nat\nx = Zero\n",
               ["x"], b"error[")
        reject(directory, "x : Nat\nx = Zero\n", ["y"], b"no definition named")
        mixed = MIXED.read_text()
        reject(directory, mixed.replace("first {0} {1}", "first {0} {0}"),
               ["answer"], b"expected Type, found Type 1")
        reject(directory, mixed + "invalid {u : Level} : Type u\ninvalid = Type u\n",
               ["answer"], b"cannot establish the type of 'invalid' for all levels")
        # Even a generated instance with the right entry type needs a concrete wrapper.
        reject(directory, "zeroAt {u : Level} : Nat\nzeroAt = Zero\nanswer : Nat\nanswer = zeroAt {1}\n",
               ["zeroAt{1}"], b"no definition named")
        reject(directory, "Nat.Zero : Bit\n", [], b"Core rejected")
        existing = directory / "keep"
        before = existing.read_bytes()
        run = subprocess.run([*DRIVER, BITS, "choose", "-o", existing],
                             capture_output=True, timeout=120)
        assert run.returncode == 1 and b"already exists" in run.stderr
        assert existing.read_bytes() == before

    # Both the packaging scratch space and the records are gone.
    check_lookup(clean)
    subprocess.run([sys.executable, "-I", "-B", ROOT / "scripts/test_lexical.py", clean / "lookup"],
                   cwd=clean, check=True, timeout=180)
    for name, table in [("choose", ["Off", "On", "On", "Off"]),
                        ("keep", ["Off", "On", "Off", "On"])]:
        for args, answer in zip(CASES, table):
            expect([clean / name, *args], 0, (answer + "\n").encode(), b"", cwd=clean, env={})
        for args in [[], ["On"], ["On", "On", "On"], ["On", "on"], ["", "On"]]:
            expect([clean / name, *args], 2, b"", b"expected two arguments, each Off or On\n",
                   cwd=clean, env={})
    for name, answer in [("one", b"1\n"), ("two", b"2\n"), ("three", b"3\n")]:
        expect([clean / name], 0, answer, b"", cwd=clean, env={})
        expect([clean / name, "Off"], 2, b"", b"expected no arguments\n", cwd=clean, env={})


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as clean_dir:
        test(Path(clean_dir))
