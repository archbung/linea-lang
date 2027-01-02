"""The same providers serve both ordinary console protocols."""
from pathlib import Path
from shutil import copytree
from subprocess import run
from tempfile import TemporaryDirectory

console = ".lake/build/bin/console"
examples = Path("examples/imports")
reverse = examples / "reverse/Main.linea"
scoped = examples / "console/Main.linea"
sealed = examples / "sealed/Main.linea"


def check(mode, *args, entry=reverse, cancel=False, data=b"", out=b"", err="", code=0, root="."):
    cmd = [console, "--scoped-entry" if cancel else "--entry", root, mode, entry, *args]
    p = run(cmd, input=data, capture_output=True, timeout=120)
    assert (p.returncode, p.stdout) == (code, out), p
    if code == 1:
        assert err and err in p.stderr.decode(), p
    else:
        assert p.stderr == ((err + "\n").encode() if err else b""), p


# Check and script must leave the shared input position untouched.
with TemporaryDirectory() as tmp:
    buf = Path(tmp) / "input"
    buf.write_bytes(b"AB")
    for command in ([console, "--entry", ".", "check", reverse],
                    [console, "--entry", ".", "script", reverse, "read:end"],
                    [console, "--scoped-entry", ".", "check", scoped],
                    [".lake/build/bin/surface", "--entry", reverse, "."]):
        with buf.open("rb") as stream:
            p = run(command, stdin=stream, capture_output=True, timeout=120)
            status = b"Ended\n" if "script" in command else b""
            assert (p.returncode, p.stderr, p.stdout, stream.read()) == (0, status, b"", b"AB"), p

reads = ["read:41", "read:42"]
writes = ["write:42:ok", "write:41:ok"]
check("run", data=b"AB", out=b"BA")
check("script", *reads, *writes, err="Success")
check("script", *reads, "write:42:refused", err="WriteFailed")
check("script", *reads, "write:42:unknown", err="Uncertain")
check("script", *reads, "write:42:unknown", writes[0], err="wrong request, byte or extra event", code=2)
check("script", "read:58", "write:58:ok", *writes, entry=scoped, cancel=True, err="Success")
check("run", entry=scoped, cancel=True, data=b"X", out=b"XBA")
check("cancel", "0", "2", entry=scoped, cancel=True, data=b"X", out=b"BA", err="Cancelled (Success)")
check("cancel", "0", "1", entry=scoped, cancel=True, data=b"X", out=b"B",
      err="cleanup limit exhausted (Success)", code=3)
check("script", entry=sealed, err="Success")

with TemporaryDirectory() as tmp:
    project = Path(tmp)
    copytree(sealed.parent, project / "client")
    main = project / "client/Main.linea"
    machine = sealed.with_name("Machine.linea").read_text()
    (main.parent / "Other.linea").write_text(machine.replace("Machine", "Other").replace("Success", "Ended"))
    original = main.read_text()
    main.write_text(original.replace("import Machine as B", "import Other as B"))
    check("check", entry=main, code=1, err="error[type]")
    main.write_text(original.replace("import Machine as B", "import Machine as B\n  import Other"))
    check("script", entry=main, err="Success")
    main.write_text(original.replace("  advance :", "  ignored :").replace("  advance =", "  ignored ="))
    check("check", entry=main, code=1, err="missing advance")
    main.write_text(original + "\n  #run A.start\n")
    check("check", entry=main, code=1, err="without #run")

    # Decoy exports and extra specializations may move every protocol slot.
    main.write_text(reverse.read_text().replace("  import Std.Plain", """  import Other
  import Prelude.Vector as V
  import Prelude.Nat as N
  import Std.Plain""").replace("  nativeLaw :", """  unrelated : Type 1
  unrelated = V.Vec {1} Type N.Zero

  nativeLaw :"""))
    check("run", entry=main, data=b"AB", out=b"BA")
    main.write_text(reverse.read_text().replace(
        "advance : %1 Plain.R", "advance : %w Plain.R"))
    check("check", entry=main, code=1, err="error[type]")

    # Matching spellings cannot override the required constructor order.
    for folder in ["Std", "Prelude"]:
        copytree(Path(folder), project / folder)
    protocol = project / "Std/Console.linea"
    protocol.write_text(protocol.read_text().replace("Ok : Ack\n    Refused : Ack", "Refused : Ack\n    Ok : Ack"))
    check("check", root=project, code=1, err="invalid console declaration table")
