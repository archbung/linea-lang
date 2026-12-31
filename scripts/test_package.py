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


def test(clean):
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        for name in ("choose", "keep"):
            shutil.copy2(build(directory, name, BITS, name), clean)
        shutil.copy2(build(directory, "one", ROOT / "examples/package/next.linea", "answer"), clean)
        shutil.copy2(build(directory, "three", ROOT / "examples/add.core"), clean)
        reject(directory, "bad : %1 Bit -> %1 Bit -> Bit\nbad b x = x\n", ["bad"], b"usage")
        reject(directory, "f : Bit -> Bit -> Bit\nf b x = x\n", ["f"], b"unsupported entry type")
        reject(directory, "x : Nat\nx = Zero\n#run x\n", ["x"], b"error[")
        reject(directory, "data Coin : Type where\n  Heads : Coin\nx : Nat\nx = Zero\n",
               ["x"], b"error[")
        reject(directory, "x : Nat\nx = Zero\n", ["y"], b"no definition named")
        reject(directory, "Nat.Zero : Bit\n", [], b"Core rejected")
        existing = directory / "keep"
        before = existing.read_bytes()
        run = subprocess.run([*DRIVER, BITS, "choose", "-o", existing],
                             capture_output=True, timeout=120)
        assert run.returncode == 1 and b"already exists" in run.stderr
        assert existing.read_bytes() == before

    # Both the packaging scratch space and the records are gone.
    for name, table in [("choose", ["Off", "On", "On", "Off"]),
                        ("keep", ["Off", "On", "Off", "On"])]:
        for args, answer in zip(CASES, table):
            expect([clean / name, *args], 0, (answer + "\n").encode(), b"", cwd=clean, env={})
        for args in [[], ["On"], ["On", "On", "On"], ["On", "on"], ["", "On"]]:
            expect([clean / name, *args], 2, b"", b"expected two arguments, each Off or On\n",
                   cwd=clean, env={})
    for name, answer in [("one", b"1\n"), ("three", b"3\n")]:
        expect([clean / name], 0, answer, b"", cwd=clean, env={})
        expect([clean / name, "Off"], 2, b"", b"expected no arguments\n", cwd=clean, env={})


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as clean_dir:
        test(Path(clean_dir))
