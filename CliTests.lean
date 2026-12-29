/-! Run from the package root. Read one more line than expected to detect trailing output. -/

private def check (args : Array String) (code : UInt32) (out err : String) (exe := "core") : IO Unit := do
  let child ← IO.Process.spawn {
    cmd := ".lake/build/bin/" ++ exe, args, stdin := .null, stdout := .piped, stderr := .piped }
  let readLines := fun (h : IO.FS.Handle) (expected : String) => do
    let mut output := ""
    for _ in (expected.toUTF8.data.toList.map fun b => Char.ofNat b.toNat).splitOn '\n' do
      output := output ++ (← h.getLine)
    pure output
  let stdout ← readLines child.stdout out
  let stderr ← readLines child.stderr err
  let actual ← child.wait
  -- Use decidable equality directly to stay within the package axiom audit.
  unless decide (actual = code ∧ stdout = out ∧ stderr = err) do
    throw <| IO.userError s!"unexpected result from {exe}, stdout [{stdout}], stderr [{stderr}]"

def main : IO Unit := do
  check #[] 0 "shared: true\nmissing: false\n" ""
  check #["shared"] 0 "accepted\n" ""
  check #["missing"] 1 "rejected\n" ""
  check #["other"] 2 "" "usage: core [shared|missing]\n"
  check #["shared", "missing"] 2 "" "usage: core [shared|missing]\n"
  check #["examples/binders.linea"] 0 "checked id\nchecked apply\nchecked example\nchecked direct\n" "" "surface"
  check #[] 2 "" "usage: surface [--prelude] FILE\n" "surface"
  check #["examples/data.linea"] 0
    "admitted Empty\nadmitted Nat\nadmitted Vec\nchecked singleton\n" "" "surface"
  check #["examples/invalid-data.linea"] 1 ""
    "bad: 'Empty.elim0' requires exactly one fieldless constructor\n" "surface"
  check #["--prelude","examples/prelude.linea"] 0 "checked twoBits\nchecked oneBit\n" "" "surface"
  check #["--prelude","examples/wrong-index.linea"] 1 ""
    "bad: Core rejected the type or usage\n" "surface"
  check #["--prelude"] 2 "" "usage: surface [--prelude] FILE\n" "surface"
  check #["Prelude.linea"] 0
    ("admitted Empty\nadmitted Unit\nadmitted Bit\nadmitted Nat\nadmitted Sigma\nadmitted Id\n" ++
     "admitted Ur\nadmitted List\nadmitted Vec\nadmitted Fin\nadmitted Tree\n" ++
     "checked Pair\nchecked mkPair\nchecked dup\nchecked singleton\nchecked one\n") "" "surface"
