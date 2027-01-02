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
