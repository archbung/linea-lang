"""Process tests for the layout frontend and its checked output."""

from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


def check(source, expected=None, *, error=None, mode=()):
    with TemporaryDirectory() as temp:
        path = Path(temp) / "test.eff"
        path.write_text(source)
        run = subprocess.run([sys.executable, "-I", "-B", "scripts/handlers.py", *mode, path],
                             capture_output=True, text=True, timeout=90)
        if error:
            if not run.returncode or run.stdout or error not in run.stderr:
                raise AssertionError((error, run))
            return
        if run.returncode:
            raise AssertionError(run.stderr)
        output = run.stdout.splitlines()
        if "--emit" in mode:
            path = path.with_suffix(".linea")
            path.write_text(run.stdout)
            replay = subprocess.check_output(
                [".lake/build/bin/surface", "--universes", "--prelude", path], text=True, timeout=90)
            output = [x for x in replay.splitlines() if not x.startswith("checked ")]
        if expected != output:
            raise AssertionError((expected, output))
        return run.stdout


examples = Path("examples/handlers")
reader = (examples / "reader.eff").read_text()
nested = (examples / "nested.eff").read_text()
check(reader, ["On", "Off"])
terms = check(reader, ["On", "Off"], mode=["--emit"])
if "progbright : Eff SigLog ReplyLog Bit" not in terms:
    raise AssertionError("singleton row should use the library")
check(reader, ["sample : Eff [Log, Reader] Bit", "bright : Eff [Log] Bit",
               "dark : Eff [Log] Bit", "pass : Eff [Log] Bit",
               "one : Eff [] Bit", "two : Eff [] Bit"], mode=["--rows"])
check(nested, ["On"])
check(nested.replace("k On", "forward"), ["Off"])
check(nested.replace("k On", "k Star"), error="expects reply Bit")
check(nested.replace("  put b k -> forward\n", ""), error="missing clause Store.put")
check(nested.replace("k (ignore b)", "k Star"), error="linear binder 'payload' is unused")
check(nested.replace("#run outer", "#run inner"), error="unhandled effects")
check(nested.replace("  put x", "  put On"), error="linear binder 'v0' is unused")
check(nested.replace("  put x", "  put x\n  put x"), error="error[usage]")
check(nested.replace("  put x", "  put x\n  put Star"), error="expects Bit")
check(nested.replace("  put x", "  get"), error="bind the Bit")
check(nested.replace("  get k -> k On", "  get k -> k On\n  get k -> k Off"),
      error="repeated handler clause")
check(nested.replace("  get k -> k On", "  get k -> On"), error="expected k")
collision = "effect Other where\n  get : Bit\n\n" + nested
check(collision, error="ambiguous or unknown operation get")
check(collision.replace("get", "Store.get").replace("Store.get :", "get :"), ["On"])
check("""v0 = pure Off
main = do
  x <- pure On
  pure x
#run main
""", ["On"])
check("""effect Id where
  echo : Unit -> Unit
  increment : Nat -> Nat

loop = do
  x <- pure On
  echo (ignore x)
  n <- increment Zero
  pure (succ n)

test = handle loop with
  echo b k -> k b
  increment n k -> k (succ n)

#run test
""", ["Succ (Succ Zero)"])


for call in ("pure On", "source"):
    start = f"source = pure On\nmain = do\n  x <- {call}\n"
    check(start + "  pure Off\n", error="error[usage]")
    check(start + "  pure (ignore x)\n  pure x\n", error="error[usage]")

forwarding = """effect Channel where
  pass : Bit -> Bit

send = pass On
relay = handle send with
  pass b k -> forward
main = handle relay with
  pass b k -> k b
#run main
"""
check(forwarding, ["On"])
check(forwarding.replace("pass On", "pass Off"), ["Off"])
