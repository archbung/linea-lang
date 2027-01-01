"""Check native observations and rejected clients after lake build."""

from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


EXAMPLES = Path("examples/codata")
LIBRARY = Path("Coinduction.linea").read_text() + "\n"
STREAMS = LIBRARY + (EXAMPLES / "streams.linea").read_text()
SOURCES = LIBRARY + (EXAMPLES / "sources.linea").read_text()
CONSOLE = (EXAMPLES / "indexed-console.linea").read_text()


def check(source, values=(), *, proof=None, diagnostic=None):
    with TemporaryDirectory() as folder:
        path = Path(folder) / "test.linea"
        path.write_text(source)
        result = subprocess.run(
            [".lake/build/bin/surface", "--universes", "--prelude", path],
            stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=120,
        )
    if diagnostic:
        # Exhaustion (exit 2) provides no evidence of a rejection.
        if result.returncode == 1 and not result.stdout and diagnostic in result.stderr:
            return
    else:
        lines = result.stdout.splitlines()
        outputs = [line for line in lines if not line.startswith("checked ")]
        if (result.returncode == 0 and not result.stderr and outputs == list(values)
                and (proof is None or "checked " + proof in lines)):
            return
    raise AssertionError((diagnostic, values, result.returncode, result.stdout, result.stderr))


def change(source, old, new):
    if source.count(old) != 1:
        raise AssertionError(f"expected one occurrence of {old!r}")
    return source.replace(old, new)


def reject_example(source, name, message):
    """Enable exactly one commented example in its original context."""
    lines = source.splitlines()
    i = next(i for i, line in enumerate(lines) if line.startswith(f"-- {name} :"))
    while i < len(lines) and lines[i].startswith("-- "):
        lines[i] = lines[i][3:]
        i += 1
    check("\n".join(lines), diagnostic=message)


def sample(prefix, head):
    xs = "List{0}.Nil Bit"
    for bit in reversed(prefix.split()):
        xs = f"List{{0}}.Cons Bit {bit} ({xs})"
    return f"Pair{{0}}{{0}}.Mk (List{{0}} Bit) Bit ({xs}) {head}"


mixed = "Pair{0}{1}.Mk Bit Type On Nat"
one = sample("On", "Off")
four = sample("On Off On Off", "On")
# Compare the paused run, a fresh four-element pull and the alternate seed.
start = ["On", "Succ (Succ Zero)", "Pair{0}{0}.Mk Bit Nat Off (Succ Zero)", mixed, one]
stale = sample("On", "On")
check(STREAMS, start + [one, four, four, four], proof="streamMapHead")
check(change(STREAMS, "streamPull {0} Bit n rest", "streamPull {0} Bit n alternating"),
      start + [stale, sample("On On Off On", "Off"), four, four])
reject_example(STREAMS, "badObserver", "found (%w #2 : Stream{0} Bit) -> Bit")
reject_example(STREAMS, "badTail", "cannot capture linear binder 's'")
reject_example(STREAMS, "badSelf", "unknown name 'badSelf'")

# Returning the old seed also passes usage checking. It changes the next bit.
check(SOURCES, [mixed, one, stale, four, four], proof="sourceLength")
repeated = sample("On On On On", "On")
check(change(SOURCES, "(Pair.Mk {0} {0} On Off) b", "(Pair.Mk {0} {0} On On) b"),
      [mixed, stale, stale, repeated, repeated], proof="sourceLength")
reject_example(SOURCES, "sourceDrop", "linear binder 'rest' is unused")
reject_example(SOURCES, "sourceReplay", "both subterms spend linear binder 'x'")
reject_example(SOURCES, "sourceTwice", "both subterms spend linear binder 'rest'")

check(CONSOLE, [
    "Cancelled", "Stopped Cancelled", "Stopped Eof", "Stopped ReadFailed",
    "Sent On (Sent Off (Stopped Success))", "Sent On (Stopped WriteFailed)",
    "Mismatch (Sent On (Stopped Uncertain))",
], proof="select")
program = CONSOLE.split("#run", 1)[0]
check(change(program, "Console.roll i h o) m", "Console.roll i h o) On"),
      diagnostic="conflicting evidence")
check(change(program, "b (acknowledge T (Last T a) b)", "a (acknowledge T (Last T b) a)")
      + "#run send Ok (send Ok finish) afterAB\n", ["Sent Off (Sent On (Stopped Success))"])


# A mistyped acknowledgment is rejected. A policy to retry B after an
# uncertain acknowledgment is well typed, but adds a second Sent On.
retry = change(program, "  Halt :", """  Retry : (%0 b : Bit) -> %0 Type -> State (Output b (Unknown b))
  Halt :""")
retry = change(retry, "Halt (Output x (Unknown x)) T Uncertain", "Retry x T")
retry = change(retry, r"(\j T o -> Step.Done", r"""(\x T -> Step.Write {1} On (acknowledge T (Last T On) On))
  (\j T o -> Step.Done""")
retry = change(retry, r"(\j T o -> o)", r"(\x T -> Cancelled) (\j T o -> o)")
check(retry + "#run uncertain (claimA afterAB)\n",
      ["Mismatch (Sent On (Sent On (Stopped Cancelled)))"])


# Keep the callback and both indices tied to the reply being supplied.
protocol = program.split("receive :", 1)[0] + """
ackB : %1 ((%1 a : Ack On) -> Console (Output On a)) -> Outcome
ackB k = Console.close (Output On (Ok On)) (k (Ok On))

readB : %1 ((%1 a : Answer) -> Console (Input a)) -> Outcome
readB k = Console.close (Input (Got On)) (k (Got On))
"""
check(protocol, proof="readB")
check(change(protocol, "k (Ok On)", "k (Ok Off)"), diagnostic="expected Ack On, found Ack Off")
check(change(protocol, "Input (Got On)", "Input (Got Off)"),
      diagnostic="expected Console (Input (Got Off)), found Console (Input (Got On))")
check(protocol + """
twice : %1 ((%1 a : Ack On) -> Console (Output On a)) -> Pair {0} {0} Outcome Outcome
twice k = Pair.Mk {0} {0} (Console.close (Output On (Unknown On)) (k (Unknown On))) (ackB k)
""", diagnostic="both subterms spend linear binder 'k'")
