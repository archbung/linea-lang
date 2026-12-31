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


choice = (examples / "choice.eff").read_text()
cleanup = (examples / "cleanup.eff").read_text()
branches = ["Branch Bit (Returned Bit Off) (Returned Bit On)"]
check(choice, branches)
emitted = check(choice, branches, mode=["--emit"])
if "%w (%1 Bit -> Report Bit)" not in emitted:
    raise AssertionError("missing reusable continuation")
check(choice.replace("(k Off)", "(abort)"), ["Branch Bit (Returned Bit Off) (Cancelled Bit)"])
check(choice.replace("both (k On) (k Off)", "both (k On) (both (k Off) (k On))"),
      ["Branch Bit (Returned Bit Off) (Branch Bit (Returned Bit On) (Returned Bit Off))"])
check(choice.replace("both (k On) (k Off)", "both (k On) (k Star)"), error="expects reply Bit")
check(choice.replace("both (k On) (k Off)", "both (k On)"), error="expected both")
check(choice.replace("Choice", "Console"), error="cannot replay console actions")
check(choice.replace("both (k On)", "both (attempt On (k On))"),
      error="cannot replay console actions")

traces = [
    "Attempted Bit On (Closed Bit Off (Closed Bit On (Returned Bit On)))",
    "Closed Bit On (Cancelled Bit)",
    "Attempted Bit On (Closed Bit Off (Closed Bit On (Cancelled Bit)))",
]
check(cleanup, traces)
check(cleanup, traces, mode=["--emit"])
check(cleanup.replace("close inner", "close outer"), error="error[usage]")
check(cleanup.replace("close inner", "close unknown"), error="requires a bound Ticket")
check(cleanup.replace("      write On", "    write On"), error="scope depth")
check(cleanup.split("normal =")[0], error="needs a closed handler")
check(cleanup.replace("attempt b (k Star)", "abort"), error="linear binder 'payload' is unused")

held = choice.replace("  b <- choose\n  pure (flip b)", """  f <- pure (open Off)
  finally (close f) do
    b <- choose
    pure (flip b)""")
check(held, error="a reusable argument cannot capture linear binder")
check(held.replace("both (k On) (k Off)", "abort"), ["Closed Bit Off (Cancelled Bit)"])
check(held.replace("both (k On) (k Off)", "k On"),
      ["Closed Bit Off (Returned Bit Off)"])
check(held.replace("  finally (close f) do\n", "").replace("    ", "  "),
      error="error[usage]")
check(held.replace("  f <- pure (open Off)", "  f <- pure Off"),
      error="requires a bound Ticket")
check(held.replace("  f <-", "  v <- pure On\n  f <-").replace("pure (flip b)",
      "pure (ignore b)\n    pure v").replace("both (k On) (k Off)", "abort"),
      error="error[usage]")

# A forwarded cancellation must unwind into the caller. A normal return
# must first close the inner scope, then continue with the caller's result.
for answer, result in [("abort", "Cancelled Bit"), ("k On", "Returned Bit On")]:
    source = held.split("results =")[0] + """middle = handle search with
  choose k -> forward
caller = do
  f <- pure (open On)
  finally (close f) do
    b <- middle
    pure (flip b)
main = handle caller with
  choose k -> """ + answer + "\n#run main\n"
    check(source, [f"Closed Bit Off (Closed Bit On ({result}))"])


# Scope order can differ from acquisition order.
check("""effect Request where
  pause : Bit

session = do
  f <- pure (open On)
  g <- pure (open Off)
  finally (close g) do
    finally (close f) do
      pause

stop = handle session with
  pause k -> abort
finish = handle session with
  pause k -> k On

#run stop
#run finish
""", ["Closed Bit On (Closed Bit Off (Cancelled Bit))",
      "Closed Bit On (Closed Bit Off (Returned Bit On))"])

# A fresh ticket per reply is independent of the other branch.
check("""effect Choice where
  choose : Bit

search = do
  b <- choose
  f <- pure (open b)
  finally (close f) do
    pure Star

results = handle search with
  choose k -> both (k On) (k Off)

#run results
""", ["Branch Unit (Closed Unit On (Returned Unit Star)) (Closed Unit Off (Returned Unit Star))"])
