"""Check delimited computations with the stock surface checker."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory


def source(*paths):
    return "\n".join(Path(path + ".linea").read_text() for path in paths)


def change(text, before, after):
    if text.count(before) != 1:
        raise AssertionError(before)
    return text.replace(before, after)


def check(text, results=(), *, laws=(), error=None):
    with TemporaryDirectory() as temp:
        path = Path(temp) / "control.linea"
        path.write_text(text)
        p = run([".lake/build/bin/surface", "--prelude", path],
                capture_output=True, text=True, timeout=120)
    if error is not None:
        if p.returncode != 1 or p.stdout or error not in p.stderr:
            raise AssertionError((error, p))
        return
    lines = p.stdout.splitlines()
    if (p.returncode or p.stderr or [s for s in lines if not s.startswith("checked ")] != list(results)
            or any("checked " + name not in lines for name in laws)):
        raise AssertionError((results, laws, p))


frames = source("Delimited")
split = frames + source("examples/control/split")
check(split, ["Mk Bit Bit Off On", "Mk (Pair Bit Bit) Bit (Mk Bit Bit Off On) On",
              "Mk Bit Bit Off Off"], laws=["captureLaw", "captureOnceLaw", "bothWaysLaw"])
check(change(split, "(k On) (k Off)", "(k Off) (k On)"), error="bothWaysLaw f = Refl")
check(frames + r"""
bad : Once Bit Bit (Pair Bit Bit)
bad = shiftOnce Bit Bit (Pair Bit Bit) (\k -> Pair.Mk (k On) (k Off))
""", error="both subterms spend linear binder 'k'")
check(frames + r"""
bad : %1 Bit -> Pair Bit Bit
bad owner = reset0 Bit (Pair Bit Bit) (Pair Bit Bit)
  (yieldF Bit (Pair Bit Bit) On) (\b -> Pair.Mk b owner)
""", error="a reusable argument cannot capture linear binder 'owner'")
ordered = source("examples/rows/signatures", "Rows", "Delimited", "examples/control/ordered")
check(ordered, ["Mk Bit Bit On Off", "Mk Bit Bit Off On"], laws=["requestLaw"])

# Render constructor arguments independently of the evaluated source.
def block(n, bit):
    size, value = "Zero", "Vec.Nil Bit"
    for _ in range(n):
        value = f"Vec.Cons Bit {size} {bit} ({value})"
        size = f"(Succ {size})"
    return f"(Vec Bit {size})", f"({value})"


def sample_result(x, y):
    t, first = block(1, x)
    _, second = block(1, y)
    own = f"(Pair Bit {t})"
    one = f"Fetch {t} {own} {own}"
    two = f"Fetch {t} {t} (Pair {t} {t})"
    return (f"Mk (Delivery {one}) (Delivery {two}) "
            f"(Answered {one} (Mk Bit {t} Off {first})) "
            f"(Answered {two} (Mk {t} {t} {first} {second}))")


delivery = source("examples/rows/signatures", "Segments", "Delimited", "Resumptions",
                  "examples/control/fetch", "examples/control/handoff")
t, xs = block(2, "On")
resumed = f"Answered Fetch {t} (Pair Bit {t}) (Pair Bit {t}) (Mk Bit {t} Off {xs})"
check(delivery, [sample_result("On", "Off"), resumed], laws=["missLaw", "handoffLaw", "answeredLaw"])
check(change(delivery, "sample (Found (serve On Off))", "sample (Found (serve Off On))"),
      [sample_result("Off", "On"), resumed])
check(change(delivery, "slot (From n)", "slot (From (Succ n))"), error="expected Fetch")
check(delivery.partition("#run")[0] + r"""
bad : %1 Bit -> Segment Bit (Pair Bit Bit) (Pair (Pair Bit Bit) (Pair Bit Bit))
bad owner = Double (\b -> Pair.Mk owner b)
""", error="a reusable argument cannot capture linear binder 'owner'")
check(delivery.partition("#run")[0] + r"""
bad : %1 Fetch (Block Zero) -> Pair (Fetch (Block Zero)) (Fetch (Block Zero))
bad op = Pair.Mk op op
""", error="both subterms spend linear binder 'op'")
check(change(delivery, r"(\h op k -> Answered (h A X Y op k))", r"(\h op k -> Waiting op k)"),
      error="handoffLaw E A X Y h op k = Refl")

registry = source("examples/rows/signatures", "Segments", "Keys", "Delimited",
                  "Resumptions", "Registry")
laws = registry + source("examples/control/generations")
check(laws, laws=["replaceLaw", "staleLaw", "freshLaw", "prematureLaw"])
check(change(laws, "same key n", "On"), error="(Id.Refl {1}) Off")
check(change(laws, "(Active (Succ n) h)", "(Active n h)"), error="replaceLaw E R i old h k =")

client = registry + source("examples/control/fetch", "examples/control/replace")
t, on = block(1, "On")
_, off = block(1, "Off")
job = f"Fetch {t} (Pair Bit {t}) (Pair Bit {t})"
d = f"(Delivery {job})"
trace_type = f"(Pair Bit (Pair Bit {d}))"


def trace(first, second, xs):
    answer = f"(Answered {job} (Mk Bit {t} Off {xs}))"
    return f"Mk Bit (Pair Bit {d}) {first} (Mk Bit {d} {second} {answer})"


result = trace("Off", "Off", on)
check(client, [result, f"Mk {trace_type} {d} ({result}) (Answered {job} (Mk Bit {t} On {off}))"])
single = client.partition("#run withHandler")[0]
check(change(single, "(serve On Off) t", "(serve Off On) t"), [trace("Off", "Off", off)])
# Deliberately recycle the original generation on the second replacement.
wrap = change(single, "replace : ", r"""toggle : Nat -> Nat
toggle n = Bit.elim (\_ -> Nat) Zero (Succ Zero) (same n Zero)

replace : """)
check(change(wrap, "k (Succ n) (Active (Succ n) h)", "k (toggle n) (Active (toggle n) h)"),
      [trace("On", "On", on)])
check(change(single, "Q T use swap inner t\n\nnested", "Q T use swap outer t\n\nnested"),
      error="expected Q")
check(change(single, "tryKey n P S use first job u", "tryKey n P S use Zero job u"),
      error="expected P")
check(registry + """
alias : (%0 S : Type 1) -> %1 S -> Pair {1} {1} S S
alias S state = Pair.Mk {1} {1} state state
""", error="both subterms spend linear binder 'state'")
