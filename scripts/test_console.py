"""Fresh-process console checks. Run from the checkout after lake build."""

import os
from pathlib import Path
import select
import subprocess
import tempfile

EXE = ".lake/build/bin/console"
ROOT = Path("examples/console")
ECHO, COPY, LOCAL = (ROOT / (name + ".linea") for name in ("echo", "copy", "handlers"))


def check(path, *events, data=None, mode="script", code=0, out=b"", err=b"", contains=None):
    cmd = [EXE, mode, path, *events]
    with tempfile.TemporaryFile() as sentinel:
        sentinel.write(b"must remain unread")
        sentinel.seek(0)
        kwargs = {"input": data} if data is not None else {"stdin": sentinel}
        r = subprocess.run(cmd, capture_output=True, timeout=120, **kwargs)
        if sentinel.tell() != 0:
            raise AssertionError(f"unexpected stdin read by {cmd}")
    match = contains in r.stderr if contains else r.stderr == err
    if r.returncode != code or r.stdout != out or not match:
        raise AssertionError((cmd, r.returncode, r.stdout, r.stderr, code, out, err, contains))


def interactive():
    # Do not close stdin until the first output byte becomes visible.
    with subprocess.Popen([EXE, "run", COPY], stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE) as p:
        try:
            p.stdin.write(b"\xff")
            p.stdin.flush()
            if not select.select([p.stdout], [], [], 20)[0] or os.read(p.stdout.fileno(), 1) != b"\xff":
                raise AssertionError("output delayed or changed")
            result = p.communicate(timeout=20)
            if result != (b"", b"") or p.returncode != 0:
                raise AssertionError((p.returncode, result))
        finally:
            if p.poll() is None:
                p.kill()


for client in (ECHO, COPY, LOCAL, ROOT / "sum.linea"):
    check(client, mode="check")
    check(client, "read:end", err=b"Ended\n")
    check(client, "read:failed", err=b"ReadFailed\n")
    check(client, "read:41", "write:41:refused", err=b"WriteFailed\n")
    check(client, "read:41", "write:41:unknown", err=b"Uncertain\n")
    for buf in (b"", b"\x00", b"A", b"\xff", b"AB\x00\xff"):
        expected = buf if client == COPY else buf[:1]
        check(client, data=buf, mode="run", out=expected)
        events = [e for b in expected for e in (f"read:{b:02x}", f"write:{b:02x}:ok")]
        if client == COPY or not buf:
            events.append("read:end")
        check(client, *events, err=b"Ended\n" if events[-1] == "read:end" else b"Success\n")

check(ECHO, code=2, err=b"missing read reply\n")
check(ECHO, "read:41", code=2, err=b"missing write reply for byte 65\n")
for script in ("write:41:ok", "read:41 write:42:ok", "read:41 write:41:ok write:41:ok",
               "read:end read:end", "read:41 read:41"):
    check(ECHO, *script.split(), code=2, err=b"wrong request, byte or extra event\n")
check(ECHO, "read:100", code=2, contains=b"expected read:HH")
interactive()

ZERO = "B (N (D Off Off) (D Off Off)) (N (D Off Off) (D Off Off))"
A = "B (N (D Off On) (D Off Off)) (N (D Off Off) (D Off On))"
writes = r"""
data Plan : Type where
  First : Plan
  Second : Plan
  Stop : %1 Outcome -> Plan

start : Plan
start = First

go : %1 Plan -> %1 Ack -> Plan
go p a = Ack.elim (\_ -> Plan) p p p a

advance : %1 Plan -> Step Plan
advance p = Plan.elim (\_ -> Step Plan)
  (Write (ONE) (go Second))
  (Write (TWO) (go (Stop Success)))
  (\o -> Done o) p
"""
with tempfile.TemporaryDirectory() as directory:
    path = Path(directory) / "client.linea"

    def put(s):
        path.write_text(s, encoding="utf-8")
        return path

    # Check and run the same native resumption. Every non-live invocation
    # inherits the stdin sentinel from check, including all rejections.
    native = "".join(Path(name).read_text() for name in [
        "examples/resumptions/operations.linea", "examples/resumptions/carrier.linea",
        "Effects.linea", "IO.linea", "examples/resumptions/reverse.linea",
        "examples/resumptions/native.linea",
    ])
    check(put(native), mode="check")
    check(path, "read:41", code=2, err=b"missing read reply\n")
    check(path, "read:41", "read:42", "write:42:ok", "write:41:ok", err=b"Success\n")
    check(path, "read:41", "read:42", "write:42:unknown", err=b"Uncertain\n")
    check(path, "read:41", "read:42", "write:42:unknown", "write:42:ok",
          code=2, err=b"wrong request, byte or extra event\n")
    check(path, "read:41", "read:42", "write:41:ok", code=2,
          err=b"wrong request, byte or extra event\n")
    check(path, "read:41", "read:failed", err=b"ReadFailed\n")
    for buf in (b"", b"A", b"AB", b"BA", b"\x00\xff", b"\xfe\x00!"):
        check(path, mode="run", data=buf, out=buf[:2][::-1] if len(buf) >= 2 else b"")
    check(put(native.replace("sendBoth a b) reply", "sendBoth b a) reply")),
          mode="run", data=b"AB", out=b"AB")
    check(put(native.replace("ObserveRoll R R.roll R.observe",
                             r"ObserveRoll R (\_ -> R.roll (Step.Done Success)) R.observe")),
          mode="run", code=1, contains=b"nativeLaw t = Refl")
    # A higher Step instance must leave the checked zero-level entry intact.
    check(put(native + "\nhigh : %1 Step {1} Type -> Step {1} Type\nhigh x = x\n"),
          mode="run", data=b"AB", out=b"BA")

    # Checking an equality with Read and selecting the other arm both leave
    # the file offset unchanged. Omitting data gives the process a sentinel.
    put(r"""start : Bit
start = Off

discard : %1 Answer -> Bit
discard a = Answer.elim (\_ -> Bit) Off Off (\b -> Off) a

advance : %1 Bit -> Step Bit
advance b = Bit.elim (\_ -> Step Bit) (Done Success) (Read discard) b

otherLaw : Id (Step Bit) (advance On) (Read discard)
otherLaw = Refl
""")
    check(path, mode="check")
    check(path, mode="run")

    for fst, snd, buf in ((A, ZERO, b"A\x00"), (ZERO, A, b"\x00A"), (A, A, b"AA")):
        put(writes.replace("ONE", fst).replace("TWO", snd))
        check(path, mode="run", out=buf)
        check(path, *(f"write:{b:02x}:ok" for b in buf), err=b"Success\n")

    client = LOCAL.read_text()
    put(client.replace("(sensor On) c", "(sensor Off) c"))
    check(path, mode="run", data=b"A", out=b"")
    check(path, "read:41", err=b"Success\n")
    put(client.replace("(Have b) decision", f"(Have ({ZERO})) decision"))
    check(path, mode="run", data=b"A", out=b"\x00")
    check(path, "read:41", "write:00:ok", err=b"Success\n")
    put("data Padding : Type where\n  Pad : Padding\n\n" + client)
    check(path, mode="run", data=b"A", out=b"A")

    # The trusted library also uses Ask. The echo client has no ambiguous use.
    put("data Local : Type where\n  Ask : Local\n\n" + ECHO.read_text())
    check(path, mode="run", data=b"A", out=b"A")

    def reject(src, reason):
        check(put(src), mode="run", code=1, contains=reason)

    # Higher motives shift the generated slots of every later protocol
    # family. The checked request stream and the byte order must survive.
    levels = ECHO.read_text().replace("start : Phase", r"""pass {u : Level} : (%0 A : Type u) -> %1 A -> A
pass A x = x

start : pass {1} Type (Bit.elim {1} (\_ -> Type) Phase Unit Off)""").replace(
        "start = Need", "start = pass Phase Need")
    put(levels)
    check(path, mode="check")
    check(path, "read:41", "write:41:ok", err=b"Success\n")
    check(path, mode="run", data=b"A", out=b"A")
    reject(levels.replace("pass {1}", "pass {0}"), b"client.linea:9:18: error[type]")
    reject(levels + "\ninvalid {u : Level} : Type u\ninvalid = Type u\n",
           b"cannot establish the type of 'invalid'")
    # Larger intermediate types cannot widen the trusted host entry.
    reject("start : Type\nstart = Bit\nadvance : Bit\nadvance = Off\n",
           b"the type S of start must inhabit Type")
    reject(client + "\n#run decision\n", b"cannot contain #run")
    reject("start : Bit\nstart = On\n", b"missing advance")
    reject(client.replace("advance : %1", "advance : %w"), b"expected advance")
    reject(client + "\nbad : Bit\nbad = absent\n", b"absent")
    reject(client.replace(r"(\b -> b) op", r"(\b -> Bit.elim (\_ -> Bit) On Off b) op"),
           b"loggerLaw")
    reject(client.replace("run H h On Off", "run H h On On"), b"switchLaw")
    reject(client.replace("Both h (Both x y)", "Both h (Both x x)"), b"usage")
    reject(client.replace("Value b", "ResetDone", 1), b"error[type]")
    reject(client + "\ncopyOwner : (%0 H : Type) -> %1 H -> Call Sensor Reply (Pair H (Pair H (Reply Sample)))\n"
           "copyOwner H h = Ask Sample (\\r -> Both h (Both h r))\n", b"usage")
    for body in ("On", r"Bit.elim (\_ -> Bit) (k On) (k Off) (k On)"):
        reject(client + "\nbad : %1 (%1 Bit -> Bit) -> Bit\nbad k = " + body + "\n", b"usage")
    # Even matching all three step constructors cannot change the family
    # at the host boundary. Select Step and keep the same protocol.
    lookalike = r"""data Fake {u : Level} (%0 S : Type u) : Type u where
  Done : %1 Outcome -> Fake {u} S
  Read : %1 (%1 Answer -> S) -> Fake {u} S
  Write : %1 Byte -> %1 (%1 Ack -> S) -> Fake {u} S
start : Bit
start = On
advance : %1 Bit -> Fake Bit
advance b = Bit.elim (\_ -> Fake Bit) (Fake.Done Success) (Fake.Done Ended) b
"""
    reject(lookalike, b"expected advance")
    check(put(lookalike.replace("Fake Bit", "Step Bit").replace("Fake.Done", "Step.Done")),
          err=b"Ended\n")

# More than one pass over the byte alphabet, including binary pipe boundaries.
long_input = bytes(range(256)) * 2
check(COPY, mode="run", data=long_input, out=long_input)
