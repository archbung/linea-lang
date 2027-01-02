"""Process-level checks of the ordered library, run by cliTests after lake build."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory


def check(text, results=(), error=None, command=(".lake/build/bin/surface", "--prelude")):
    with TemporaryDirectory() as temp:
        file = Path(temp) / "probe.linea"
        file.write_text(text)
        p = run([*command, file], capture_output=True, text=True, timeout=90)
    if error is not None:
        if p.returncode != 1 or p.stdout or error not in p.stderr:
            raise AssertionError((error, p))
    else:
        output = [s for s in p.stdout.splitlines() if not s.startswith("checked ")]
        if p.returncode or p.stderr or output != list(results):
            raise AssertionError((results, p))


def change(text, old, new):
    if text.count(old) != 1:
        raise AssertionError(old)
    return text.replace(old, new)


def example(name):
    return Path("examples/rows", name + ".linea").read_text()


library = example("signatures") + Path("Rows.linea").read_text()
check(library + example("laws"))
pair = "Mk Bit Nat On Zero"
orders = library + example("orders")
check(orders, ["Off", "On", "Off", pair, pair])
check(change(orders, "tail Bit On", "tail Bit Off"), ["Off", "Off", "Off", pair, pair])
check(change(orders, "(There (Reader Nat) tail (Here empty))", "(Here tail)"),
      error="error[type]")
check(change(orders, "A -> %1 Eff (List.Cons", "%1 A -> %1 Eff (List.Cons"),
      error="error[usage]")
fetch = library + example("fetch")
check(fetch, [f"Vec.Cons Bit Zero {b} (Vec.Nil Bit)" for b in ["On", "Off"]])
check(change(fetch, "k (repeatBit b n)", "k (repeatBit b (Succ n))"), error="expected Vec Bit n")
check(change(fetch, "k (repeatBit b n)", "k (repeatBit b Zero)"), error="expected Vec Bit n")
check(change(fetch, "(Vec Bit n) m (From n)", "(Vec Bit n) (Here empty) (From n)"),
      error="error[type]")
state = library + example("state")
result = "Mk Bit (Vec Bit (Succ Zero)) {} (Vec.Cons Bit Zero Off (Vec.Nil Bit))"
check(state, [result.format("On")])
check(change(state, "(Put On)", "(Put Off)"), [result.format("Off")])
check(change(state, "k reply b", "k reply Off"), [result.format("Off")])
