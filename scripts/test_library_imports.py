"""Imported sources, prompts, scoped handlers and silent device clients."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

surface = ".lake/build/bin/surface"
base = Path("examples/imports")


def check(args, expected=(), error=""):
    p = run(args, input="AB", text=True, capture_output=True, timeout=180)
    assert (p.returncode, p.stdout.splitlines()) == (int(bool(error)), list(expected)), p
    assert error in p.stderr if error else not p.stderr, p


def client(name):
    return base / name / "Main.linea"


def numeral(n):
    result = "Zero"
    for i in range(n):
        result = f"Succ ({result})" if i else "Succ Zero"
    return result


check([surface, "--explicit", *Path("Std").glob("*.linea"), *Path("Prelude").glob("*.linea")])
pull = ["On", numeral(21), "On", numeral(21), "On"]
for name, expected in [("source", ["On", "Off"]), ("pull", pull), ("orders", ["Off", "On", "Off"]),
                       ("handler", ["On", "Off"]), ("split", []), ("replace", ["Off"] * 3 + ["On"]),
                       ("reverse", []), ("console", [])]:
    check([surface, "--entry", client(name), "."], expected)

with TemporaryDirectory() as tmp:
    root = Path(tmp)
    path = root / "Main.linea"

    def test(source, result=(), error=""):
        path.write_text(source)
        check([surface, "--entry", path, "."], result, error)

    for word in ("effect", "do", "handler", "handle"):
        test(f"""module Main where
  {word} : (%0 A : Type) -> %1 A -> A
  {word} A x = x
  call : (%0 A : Type) -> %1 A -> A
  call A x = {word} A
    x
""")
        check([surface, "--modules", path])
    # Starting a new source after the first pull changes both the digits and successor.
    restarted = client("pull").read_text().replace(
        "(Co.sourcePull {0} Base.Bit n rest)",
        r"(Co.sourcePull {0} Base.Bit n (Base.Unit.elim (\_ -> Co.Source Base.Bit) sourceBits (Co.Source.close Base.Bit rest)))")
    test(restarted, ["On", numeral(27), "Off", numeral(21), "On"])
    source = client("source").read_text().partition("#run")[0]
    for term in ["F.Star", r"F.Unit.elim (\_ -> F.Unit) (Co.Source.close F.Bit s) (Co.Source.close F.Bit s)"]:
        test(source.replace("Co.Source.close F.Bit s", term), error="error[usage]")
    split = client("split").read_text()
    test(split + r"""
  bad : Delimited.Once Base.Bit Base.Bit Bits
  bad = Delimited.shiftOnce Base.Bit Base.Bit Bits (\k -> Pairs.Mk (k Base.On) (k Base.Off))
""", error="error[usage]")
    test(split + r"""
  bad : %1 Base.Bit -> Bits
  bad owner = Delimited.reset0 Base.Bit Bits Bits
    (Delimited.yieldF Base.Bit Bits Base.On) (\b -> Pairs.Mk b owner)
""", error="error[usage]")
    replacement = client("replace").read_text()
    test(replacement.replace("))) Q T use swap inner t", "))) Q T use swap outer t"), error="expected Q")
    registry = Path("Std/Registry.linea").read_text()
    toggle = r"""  toggle : Num.Nat -> Num.Nat
  toggle n = Base.Bit.elim (\_ -> Num.Nat) Num.Zero (Num.Succ Num.Zero) (same n Num.Zero)

"""
    recycled = registry.replace("  replace : ", toggle + "  replace : ").replace(
        "k (Num.Succ n) (Keys.Active (Num.Succ n) h)", "k (toggle n) (Keys.Active (toggle n) h)")
    (root / "Alt.linea").write_text(recycled.replace("module Std.Registry", "module Alt"))
    test(replacement.replace("Std.Registry", "Alt"), ["On", "On", "Off", "On"])

    handler = client("handler").read_text()
    test(handler.replace("O.from (N.Succ N.Zero)", "O.from N.Zero"), error="error[type]")
    test(handler.replace("  import Std.Rows as R\n", ""), error="import Std.Rows")
    test(handler.replace("as R\n", "as Queue\n").replace("R.", "Queue."), ["On", "Off"])
    test(handler.replace("  device :", "  bind : F.Bit\n  bind = F.Off\n\n  device :"), ["On", "Off"])
    test(handler.replace("  fill b =", "  fill O =").replace("repeatBit b n)", "repeatBit O n)"),
         error="shadow")
    test(handler.replace("  import Std.Operations as O", "  import Hidden as O"), error="missing module")
    (root / "Private.linea").write_text("signature Private where\n")
    (root / "Hidden.linea").write_text(Path("Std/Operations.linea").read_text().replace(
        "module Std.Operations where", "module Hidden : Private where"))
    test(handler.replace("Std.Operations", "Hidden"), error="unknown effect")

    layout = ["python3", "-I", "-B", "scripts/handlers.py", "--modules"]
    nested = Path("examples/handlers/nested.eff")
    check(layout + [nested], ["On"])
    outer = root / "outer.eff"
    outer.write_text(nested.read_text().replace("k On", "forward"))
    check(layout + [outer], ["Off"])
    check(layout + ["--check", "examples/handlers/cleanup.eff"])
