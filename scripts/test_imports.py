"""Exercise both source selection paths and observable module boundaries."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

surface = ".lake/build/bin/surface"


def check(*args, output="", error=""):
    p = run([surface, *args], text=True, capture_output=True, timeout=90)
    assert (p.returncode, p.stdout) == (int(bool(error)), output), (args, p)
    assert error in p.stderr if error else not p.stderr, (args, p)


base = Path("examples/imports")
foundation = Path("Prelude/Foundation.linea")
for case, output in [("box", "On\nOff\n"), ("tokens", "Succ Zero\nZero\n"),
                     ("store", "On\nOff\nOn\nOff\n")]:
    root = base / case
    check("--entry", root / "Main.linea", ".", output=output)
    check("--explicit", *reversed(sorted(root.rglob("*.linea"))),
          *sorted(Path("Prelude").glob("*.linea")), output=output)
check("--explicit", *Path("Prelude").glob("*.linea"))

with TemporaryDirectory() as tmp:
    root = Path(tmp)

    def unit(name, body):
        path = root / (name + ".linea")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(body + "\n")
        return path

    def client(body, **kw):
        check("--entry", unit("Main", "module Main where\n" + body), ".", **kw)

    client("  #run On", error="On")
    client("  import Bad", error="missing module")
    bad = unit("Bad", "module Other where")
    client("  import Bad", error="declares Other")
    unit("Bad", "module Bad where\n  import Main")
    client("  import Bad", error="cyclic module")
    unit("Bad", "module Bad where\n  oops : Type\n  oops = Type")
    client("  import Prelude.Foundation as F\n  #run F.On", output="On\n")
    check("--explicit", root / "Main.linea", foundation, bad, error="error[type]")
    check("--explicit", foundation, foundation, error="duplicate unit")
    unit("Prelude/Foundation", foundation.read_text())
    client("  import Prelude.Foundation as F", error="ambiguous module")
    (root / "Prelude/Foundation.linea").unlink()
    client("  data Bit : Type where\n    On : Bit\n  #run On", error="public Bit")
    substituted = unit("alternate", foundation.read_text().replace("Bit : Type", "Bit : Type 1"))
    other = unit("Observe", "module Main where\n  import Prelude.Foundation as F\n  #run F.On")
    check("--explicit", substituted, other, error="public Bit")
    unit("Value", "signature Value where\n  Key : Type\n  key : Key")
    unit("Secret", """module Secret : Value where
  import Prelude.Foundation as F
  codata Box : Type where
    get : %1 Box -> F.Bit
  Key : Type
  Key = F.Bit
  key : Key
  key = F.On""")
    client("  import Secret as S\n  #run S.key", error="public Bit")
    for hidden in ("Box.get", "Box.roll", "Box.intro"):
        client("  import Secret as S\n  #run S." + hidden, error=hidden)
    unit("Bad", "signature Bad where\n  x : Type\n  y : y")
    check("--entry", bad, error="error[scope]")
    unit("Id", "signature Id where\n  f : (%0 A : Type) -> %1 A -> A")
    wrong = unit("Wrong", "module Wrong : Id where\n  f : Type 1\n  f = Type")
    check("--entry", wrong, error="error[type]")
    unit("D", "module D where\n  import P\n  data X : Type where\n    C : X")
    unit("S", "signature S where\n  import D\n  x : D.X")
    unit("P", "module P : S where\n  import D\n  x : D.X\n  x = D.C")
    client("  import D", error="cyclic module")
    # A signature dependency back to the importing module is legal.
    unit("S", "signature S where\n  import D\n  f : %1 D.X -> D.X")
    unit("P", "module P : S where\n  f : (%0 A : Type) -> %1 A -> A\n  f A x = x")
    client("  import D", error="error[type]")
    unit("S", "signature S where\n  import D\n  id : %1 D.X -> D.X\n  id x = x")
    unit("P", "module P : S where")
    client("  import D")
    unit("alt/D", "module D where")
    check("--entry", root / "D.linea", root / "alt", error="ambiguous module")

    box = (base / "box/Boxes.linea").read_text()
    for name in ("X", "Y"):
        unit(name, box.replace("Boxes", name))
    client("""  import X
  import Y
  bad : %1 X.Box -> Y.Box
  bad b = b""", error="error[type]")
    client("""  import X
  import X as Y
  import Prelude.Foundation as F
  import Prelude.Pair as P
  bad : %1 X.Box -> P.Pair F.Bit F.Bit
  bad b = P.Mk (X.Box.get b) (Y.Box.get b)""", error="error[usage]")
    unit("Index", """module Index where
  import Prelude.Nat as N
  codata Counter : %0 N.Nat -> Type where
    next : (%0 n : N.Nat) -> %1 Counter n -> Counter (N.Succ n)
  data Wrap : Type where
    Hold : %1 Counter N.Zero -> Wrap""")
    indexed = """  import Index as I
  import Prelude.Nat as N
  take : %1 I.Counter N.Zero -> I.Counter (N.Succ N.Zero)
  take c = I.Counter.next N.Zero c"""
    client(indexed)
    client(indexed.replace("next N.Zero", "next (N.Succ N.Zero)"), error="error[type]")
    unit("Layer", """module Layer where
  import Prelude.Foundation as F
  import Prelude.Pair as P
  codata Source : Type where
    next : %1 Source -> P.Pair {0} {0} F.Bit Source
  codata Request : Type where
    ask : %1 Request -> %1 F.Bit -> F.Bit""")
    law = r"""  import Prelude.Nat as N
  import Layer as L
  import Prelude.Foundation as F
  import Prelude.Equality as E
  import Prelude.Pair as P
  import Prelude.Vector as V
  high : Type 1
  high = V.Vec {1} Type N.Zero
  build {v : Level} : (%0 S : Type v) -> %w (%1 S -> P.Pair {0} {v} F.Bit S) ->
    %1 S -> L.Source
  build S step x = L.Source.intro {v} S step x
  law : (%0 h : %1 F.Bit -> F.Bit) -> (%0 m : F.Bit) ->
    E.Id F.Bit (L.Request.ask (L.Request.roll h) m) (h m)
  law h m = E.Refl"""
    client(law)
    client(law.replace("(h m)", "F.On"), error="error[type]")
