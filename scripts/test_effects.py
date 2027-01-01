"""Run the effects examples and negative controls from the root after lake build."""

from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


EXAMPLES = Path("examples/effects")
LIBRARY = Path("Effects.linea").read_text()
ASK = LIBRARY + (EXAMPLES / "ask.linea").read_text()
BASE = (EXAMPLES / "signature.linea").read_text() + LIBRARY
CLIENT = BASE + (EXAMPLES / "client.linea").read_text()
RUN = (EXAMPLES / "run.linea").read_text()


def change(source, old, new):
    if source.count(old) != 1:
        raise AssertionError(f"expected one occurrence of {old!r}")
    return source.replace(old, new)


def check(source, values=(), *, proofs=(), diagnostic=None):
    with TemporaryDirectory() as folder:
        path = Path(folder) / "test.linea"
        path.write_text(source)
        result = subprocess.run(
            [".lake/build/bin/surface", "--prelude", path],
            stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=120,
        )
    if diagnostic:
        # A budget error (exit 2) is never evidence for rejection.
        if result.returncode == 1 and not result.stdout and diagnostic in result.stderr:
            return
    else:
        lines = result.stdout.splitlines()
        outputs = [line for line in lines if not line.startswith("checked ")]
        if (result.returncode == 0 and not result.stderr and outputs == list(values)
                and all("checked " + name in lines for name in proofs)):
            return
    raise AssertionError((diagnostic, values, result.returncode, result.stdout, result.stderr))


def pair(state):
    return f"Mk Bit Bit Off {state}"


def trace(old, new, state):
    ty = "(Pair Bit Bit)"
    return f"Emit {ty} {old} (Emit {ty} {new} (Return {ty} ({pair(state)})))"


check(ASK, ["On", "Off", "On"],
      proofs=["leftUnit", "rightUnit", "associativity", "sameFirst", "operation", "returned", "closed"])
check(CLIENT + RUN, [trace("Off", "On", "On"), trace("On", "Off", "Off"), pair("On")],
      proofs=["delegate", "resumeOuter", "readLaw", "getLaw", "putLaw", "loggerLaw", "forwardLaw"])

check(change(LIBRARY, r"m X h (\a -> k a)", "m X h k"),
      diagnostic="rightUnit O R A m X h k = Id.Refl")
check(change(LIBRARY, "Eff O R A = (%0 X : Type) -> Clause O R X -> %1",
             "Eff O R A = (%0 X : Type) -> Clause O R X ->"),
      diagnostic="cannot capture linear binder 'f'")
check(change(CLIENT, "get = perform Op Reply Get", "get = perform Op Reply (Put On)"),
      diagnostic="get = perform Op Reply (Put On)")
check(change(CLIENT, r"\u -> k u s", r"\u -> k u env"),
      diagnostic="delegate O R o env s X h k = Id.Refl")
check(change(ASK, "(k b) op", "b op"), diagnostic="linear binder 'k' is unused")
check(change(ASK, "(k b) op", "(k (k b)) op"),
      diagnostic="both subterms spend linear binder 'k'")
check(CLIENT + r"""
bad : %1 Bit -> Eff Op Reply Bit
bad x = thenDo Bit (tell x) (pure Op Reply Bit x)
""", diagnostic="both subterms spend linear binder 'x'")

# Each corrupted interpreter runs until its own equations are required.
liar = change(CLIENT, "Emit b (k Star)", r"Emit (Bit.elim (\_ -> Bit) On Off b) (k Star)")
check(liar[:liar.index("loggerLaw :")] + RUN,
      [trace("On", "Off", "On"), trace("Off", "On", "Off"), pair("On")])
check(liar, diagnostic="loggerLaw b = Id.Refl")
lost = change(CLIENT, "(k Star On) b", "(k Star Off) b")
check(lost[:lost.index("putLaw :")] + RUN,
      [trace("Off", "Off", "Off"), trace("On", "Off", "Off"), pair("Off")])
check(lost, diagnostic="Refl cannot establish this equality by computation")

# The script is a model for the Eff algebra, with no access to host I/O.
IO_EXAMPLES = Path("examples/resumptions")
console = Path("Console.linea").read_text()
types = console[console.index("data Duo "):console.index("data Call ")]
io_client = "".join((types, (IO_EXAMPLES / "operations.linea").read_text(),
                     (IO_EXAMPLES / "trace.linea").read_text(), LIBRARY,
                     Path("IO.linea").read_text(), (IO_EXAMPLES / "reverse.linea").read_text(),
                     (IO_EXAMPLES / "script.linea").read_text()))


def history(reads, writes, outcome):
    result = f"Halt {outcome}"
    for byte in reversed(writes):
        ends = {"A": "Off On", "B": "On Off"}[byte]
        result = f"Sent (B (N (D Off On) (D Off Off)) (N (D Off Off) (D {ends}))) ({result})"
    for _ in range(reads):
        result = f"Asked ({result})"
    return result


def histories(two):
    return [
        history(2, two, "Success"), history(2, two[::-1], "Success"),
        history(1, "", "Ended"), history(2, "", "Ended"),
        history(1, "", "ReadFailed"), history(2, "", "ReadFailed"),
        history(2, two[0], "Uncertain"), history(2, two[0], "WriteFailed"),
        history(2, two, "Uncertain"), history(2, two, "WriteFailed"),
    ]


check(io_client, histories("BA"), proofs=[
    "finishLaw", "readLaw", "writeLaw", "observeReturn", "observeRead", "observeWrite",
])
check(change(io_client, "sendBoth a b) reply", "sendBoth b a) reply"), histories("AB"))
check(change(io_client, "roll (Step.Write b k)", r"roll (Step.Write b (\r -> k Unknown))"),
      diagnostic="linear binder 'r' is unused")
check(change(io_client, r"law (Step.Read (\a -> interpretIO R roll (f a)))",
             r"law (Step.Read (\a -> interpretIO R roll (f End)))"),
      diagnostic="error[type]")

check(change(io_client, "roll (Step.Read k)", r"roll (Step.Read (\a -> k Ok))"),
      diagnostic="error[type]")
native = "".join((types, (IO_EXAMPLES / "operations.linea").read_text(),
                  (IO_EXAMPLES / "carrier.linea").read_text(), LIBRARY,
                  Path("IO.linea").read_text(), (IO_EXAMPLES / "reverse.linea").read_text(),
                  (IO_EXAMPLES / "native.linea").read_text()))
check(native, proofs=["nativeLaw", "start", "advance"])
check(change(native, "ObserveRoll R R.roll R.observe",
             r"ObserveRoll R (\_ -> R.roll (Step.Done Success)) R.observe"),
      diagnostic="nativeLaw t = Refl")
