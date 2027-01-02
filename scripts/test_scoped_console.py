"""Exercise the signed source through both console providers."""
from subprocess import run

source = "examples/rows/console.linea"


def check(mode, *args, data=b"", out=b"", err="", status=0, file=source):
    p = run([".lake/build/bin/console", mode, file, *args], input=data,
            capture_output=True, timeout=90)
    if (p.returncode, p.stdout, p.stderr) != (status, out, (err + ("\n" if err else "")).encode()):
        raise AssertionError(p)


ok = ["write:42:ok", "write:41:ok"]
check("script", "read:ff", "write:ff:ok", *ok, err="Success")
check("script", "read:end", *ok, err="Ended")
check("script", "read:failed", *ok, err="ReadFailed")
check("script", "read:end", "write:42:refused", ok[1], err="WriteFailed")
check("script", "read:end", "write:42:unknown", ok[1], err="Uncertain")
check("script", "read:end", ok[0], err="missing write reply for byte 65", status=2)
for events in [["read:end", *ok, "read:end"], ["read:end", ok[1]]]:
    check("script", *events, err="wrong request, byte or extra event", status=2)
check("run", data=b"\x00\xff", out=b"\x00BA")
check("run", data=b"\xff", out=b"\xffBA")
check("run", out=b"BA")
check("cancel", "0", "2", data=b"X", out=b"BA", err="Cancelled (Success)")
check("cancel", "1", "2", data=b"X", out=b"BA", err="Cancelled (Success)")
check("cancel", "2", "1", data=b"X", out=b"XA", err="Cancelled (WriteFailed)", status=3)
check("cancel", "0", "1", out=b"B", err="cleanup limit exhausted (Success)", status=3)
check("cancel", "0", "0", err="cleanup limit exhausted (Success)", status=3)
check("cancel", "4", "0", data=b"X", out=b"XBA", err="Finished (Success)")
check("cancel", "0", "1", file="examples/console/copy.linea",
      err="expected using ConsoleEffects", status=2)
