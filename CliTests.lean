/-! Run from the package root. The demo prints at most two short lines.
Read one extra line to catch trailing output on either stream. -/

private def check (args : Array String) (code : UInt32) (out err : String) : IO Unit := do
  let child ← IO.Process.spawn {
    cmd := ".lake/build/bin/core", args, stdin := .null, stdout := .piped, stderr := .piped }
  let stdout := (← child.stdout.getLine) ++ (← child.stdout.getLine) ++ (← child.stdout.getLine)
  let stderr := (← child.stderr.getLine) ++ (← child.stderr.getLine)
  let actual ← child.wait
  -- Use decidable equality directly to stay within the package axiom audit.
  unless decide (actual = code ∧ stdout = out ∧ stderr = err) do
    throw <| IO.userError s!"unexpected demo result, stdout [{stdout}], stderr [{stderr}]"

def main : IO Unit := do
  check #[] 0 "shared: true\nmissing: false\n" ""
  check #["shared"] 0 "accepted\n" ""
  check #["missing"] 1 "rejected\n" ""
  check #["other"] 2 "" "usage: core [shared|missing]\n"
  check #["shared", "missing"] 2 "" "usage: core [shared|missing]\n"
