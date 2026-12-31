"""Build a single native program with the pinned Linea runtime."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BUILD = ROOT / ".lake" / "build"
LAUNCH = """import Payload

def main (args : List String) : IO UInt32 :=
  Linea.Deploy.launch payload args
"""
VERIFY = """import Payload
import Linea.Deploy.Build

def main (args : List String) : IO UInt32 :=
  Linea.Deploy.Build.verify payload args
"""


def build_tools():
    subprocess.run(["lake", "build", "emit", "Linea:static", "Standard:static"],
                   cwd=ROOT, check=True)


def compile_image(tmp, request):
    """One payload object goes into both the checker and the delivered file."""
    lib = BUILD / "lib"
    env = dict(os.environ, LEAN_PATH=str(tmp))
    with (tmp / "Payload.lean").open("wb") as out:
        subprocess.run([BUILD / "bin" / "emit", *request], stdout=out, cwd=tmp, check=True)
    for name, text in [("Payload", None), ("Verify", VERIFY), ("Launch", LAUNCH)]:
        unit = tmp / name
        if text is not None:
            unit.with_suffix(".lean").write_text(text)
        subprocess.run(["lake", "env", "lean", "-R", tmp, "-o", unit.with_suffix(".olean"),
                        "-c", unit.with_suffix(".c"), unit.with_suffix(".lean")],
                       env=env, cwd=ROOT, check=True)
    subprocess.run(["lake", "env", "leanc", "-O2", "-c", tmp / "Payload.c",
                    "-o", tmp / "Payload.o"], cwd=ROOT, check=True)
    for name in ("Verify", "Launch"):
        archives = [lib / "liblinea_x2dcore_Linea.a"]
        if name == "Verify":
            archives.insert(0, lib / "liblinea_x2dcore_Standard.a")
        subprocess.run(["lake", "env", "leanc", "-O2", tmp / (name + ".c"),
                        tmp / "Payload.o", *archives, "-o", tmp / name],
                       cwd=ROOT, check=True)


def validate(tmp, request):
    answers = subprocess.check_output([tmp / "Verify", *request], cwd=tmp).splitlines()
    if len(answers) not in (1, 4) or (request[0] in ("lookup", "events") and len(answers) != 4):
        raise ValueError("unexpected number of checked results")
    for line in answers:
        words, expected = line.split(b"\t")
        args = words.decode("ascii").split()
        run = subprocess.run([tmp / "Launch", *args], cwd=tmp, env={},
                             capture_output=True, check=True)
        if run.stdout != expected + b"\n" or run.stderr:
            raise ValueError(f"standalone output disagrees for {args}")


def package(source, entry, output, record=None, *, worker=None):
    if output.exists() or output.is_symlink():
        raise ValueError(f"output already exists: {output}")
    if record is not None and record.resolve() == output.resolve():
        raise ValueError("output and record directory must be different")
    if record is not None and (record.exists() or record.is_symlink()):
        raise ValueError(f"record directory already exists: {record}")
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as scratch:
        tmp = Path(scratch)
        (tmp / "input").write_bytes(source.read_bytes())
        files = ["input", "entry.core", "Payload.lean"]
        if worker:
            deps = ["Scope.linea"]
            if worker == "events":
                deps += ["Lookup.linea", "Events.linea"]
            for name in deps:
                shutil.copyfile(ROOT / "examples/package" / name, tmp / name)
            files.extend(deps)
            request = [worker, "input"]
        else:
            request = ["core", "input"] if entry is None else ["surface", "input", entry]
        compile_image(tmp, request)
        validate(tmp, request)
        if record is not None:
            record.mkdir()
            for name in files:
                shutil.copyfile(tmp / name, record / (name + ".txt" if name == "Payload.lean" else name))
        # Publish only after validation. Never replace a file created concurrently.
        with tempfile.TemporaryDirectory(dir=output.parent) as staging:
            binary = Path(staging) / "program"
            shutil.copy2(tmp / "Launch", binary)
            os.link(binary, output)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("entry", nargs="?", help="surface definition (omit for explicit Core)")
    workers = parser.add_mutually_exclusive_group()
    workers.add_argument("--events", dest="worker", action="store_const", const="events",
                         help="package resolve for lexical scope events")
    workers.add_argument("--lookup", dest="worker", action="store_const", const="lookup",
                         help="package the lookup definition in a closed worker module")
    parser.add_argument("-o", "--output", type=Path, required=True)
    parser.add_argument("--record", type=Path, help="new directory for source and checked data")
    options = parser.parse_args()
    if options.worker and options.entry is not None:
        parser.error(f"--{options.worker} takes no entry name")
    try:
        build_tools()
        package(options.source, options.entry, options.output, options.record, worker=options.worker)
    except subprocess.CalledProcessError as error:
        print(f"packaging failed (status {error.returncode})", file=sys.stderr)
        return 1
    except (ValueError, OSError) as error:
        print(error, file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
