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
    return p.stdout.splitlines()


def change(text, old, new):
    if text.count(old) != 1:
        raise AssertionError(old)
    return text.replace(old, new)


def example(name):
    return Path("examples/rows", name + ".linea").read_text()


library = example("signatures") + Path("Rows.linea").read_text()
laws = check(library + example("laws"))
for name in ("leftUnit", "rightUnit", "associativity"):
    if "checked " + name not in laws:
        raise AssertionError(name)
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

native = example("native")
check(native, [result.format("On"), result.format("On").replace("Zero Off", "Zero On")])
check(change(native, "repeatBit b n)", "repeatBit b (Succ n))"), error="expected Vec Bit n")
check(change(native, "ask k -> k On", "ask k -> k (k On)"), error="error[")
check(change(native, "b : Bit <-", "bind : Bit <-"), error="shadows a name")
check(change(native, "b : Bit <-", "b <-"), error="expected 'name : type")
check(change(native, "xs : Vec", " xs : Vec"), error="align each line")
check(change(native, "ask k -> k On", "ask k -> k Off"),
      [result.format("Off"), result.format("Off").replace("Zero Off", "Zero On")])
scope = example("scope")
check(scope, ["On", "Off"])
check(change(scope, "pick b = handler", "pick bind = handler"), error="shadows an effect")
nominal = example("nominal")
check(nominal, ["On"])
crossed = change(nominal, "program :", """first : {%0 A : Type} -> A -> A -> A
first x y = x

program :""")
crossed = change(crossed, "reset b k -> k b", "reset b k -> k b)")
check(change(crossed, "light k -> k On", r"light k -> k On) (first (\b k -> k (Bit.elim (\_ -> Bit) On Off b)"),
      error="unmatched delimiter")
check(change(nominal, "pure v", "pure (v"), error="unclosed delimiter")
check(change(nominal, "light : Bit", "light : (Bit}"), error="unmatched delimiter")
double = nominal.split("program :")[0] + """applyTwo : {%0 X : Type} -> ((%0 Y : Type) -> %1 Y -> %1 Y -> Y) -> %1 X -> %1 X -> X
applyTwo f x y = f X x y

program : ((%0 Y : Type) -> %1 Y -> %1 Y -> Y) -> Eff empty Bit
program merge = handle Light session with
  reset b k -> k b
  light k -> applyTwo merge (k On) (k Off)
"""
check(double, error="error[usage]")
check(change(nominal, "(Here empty) light", "(Here empty) switch"), error="error[type]")
check(change(nominal, "  light k -> k On", ""), error="missing clause")
check(change(nominal, "light k -> k On", "light k -> k On\n  light k -> k Off"), error="duplicate operation")
check(change(nominal, "light k ->", "switch k ->"), error="unknown operation")
check(change(nominal, "reset b k ->", "reset k ->"), error="expected operation arguments")
check(change(nominal, "reset b k -> k b", "reset b k -> k On"), error="error[usage]")
check(change(nominal, "reset b k ->", "reset b = ->"), error="expected plain clause binders")
check(change(native, "fill b", "fill RowsAnswer").replace("k (repeatBit b n)", "k (repeatBit RowsAnswer n)"),
      [result.format("On"), result.format("On").replace("Zero Off", "Zero On")])
