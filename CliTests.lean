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
  check #["other"] 2 "" "usage: core [shared|missing|check FILE [CHECK]|eval FILE [CHECK [EVAL]]]\n"
  check #["shared", "missing"] 2 "" "usage: core [shared|missing|check FILE [CHECK]|eval FILE [CHECK [EVAL]]]\n"
  check #["check","examples/add.core"] 0 "accepted\n" ""
  check #["eval","examples/add.core"] 0 "3\n" ""
  check #["eval","examples/add.core","128","10"] 2 "" "inconclusive: evaluator fuel exhausted\n"
  check #["eval","examples/add.core","128","11"] 0 "3\n" ""
  check #["eval","examples/add.core","0"] 2 "" "inconclusive: checker fuel exhausted\n"
  let indexed := "examples/computed-index.core"
  check #["check",indexed] 0 "accepted\n" ""
  check #["check",indexed,"128"] 2 "" "inconclusive: checker fuel exhausted\n"
  check #["eval",indexed] 0 "((Refl %0 Nat) %0 Zero)\n" ""
  check #["eval",indexed,"1024"] 0 "((Refl %0 Nat) %0 Zero)\n" ""
  check #["eval",indexed,"1024","128"] 2 "" "inconclusive: evaluator fuel exhausted\n"
  for path in ["examples/bad-use.core","examples/bad-type.core"] do
    check #["check",path] 1 "" "rejected: expected type or usage check failed\n"
    check #["eval",path] 1 "" "rejected: expected type or usage check failed\n"
  check #["examples/binders.linea"] 0 "checked id\nchecked apply\nchecked example\nchecked direct\n" "" "surface"
  check #[] 2 "" "usage: surface [--prelude] FILE\n" "surface"
  check #["examples/data.linea"] 0
    "admitted Empty\nadmitted Nat\nadmitted Vec\nchecked singleton\n" "" "surface"
  check #["examples/invalid-data.linea"] 1 ""
    ("examples/invalid-data.linea:4:7: error[scope] 'Empty.elim0' requires exactly one fieldless constructor\n" ++
     "  | bad = Empty.elim0\n  |       ^^^^^^^^^^^\n" ++
     "examples/invalid-data.linea:3:7: note signature declared here\n") "surface"
  check #["--prelude","examples/prelude.linea"] 0 "checked twoBits\nchecked oneBit\n" "" "surface"
  check #["--prelude","examples/anonymous.linea"] 0 "checked keep\n" "" "surface"
  check #["--prelude","examples/anonymous-reference.linea"] 1 ""
    ("examples/anonymous-reference.linea:2:11: error[scope] '_' cannot be used as an expression\n" ++
     "  | f = \\_ -> _\n  |           ^\n") "surface"
  check #["--prelude","examples/wrong-index.linea"] 1 ""
    ("examples/wrong-index.linea:2:7: error[type] expected Vec Bit Zero, found Vec Bit (Succ Zero)\n" ++
     "  | bad = singleton Bit Off\n  |       ^^^^^^^^^\n" ++
     "examples/wrong-index.linea:1:7: note signature declared here\n") "surface"
  check #["examples/bad-syntax.linea"] 1 ""
    ("examples/bad-syntax.linea:1:7: error[syntax] a graded domain needs an arrow\n" ++
     "  | bad : %1 Nat\n  |       ^^\n") "surface"
  check #["examples/bad-declaration.linea"] 1 ""
    ("examples/bad-declaration.linea:3:3: error[declaration] duplicate constructor 'Heads'\n" ++
     "  |   Heads : Coin\n  |   ^^^^^\n" ++
     "examples/bad-declaration.linea:2:3: note first declared here\n") "surface"
  check #["--prelude","examples/wrong-argument.linea"] 1 ""
    ("examples/wrong-argument.linea:2:12: error[type] expected Nat, found Bit\n" ++
     "  | bad = Succ On\n  |            ^^\n" ++
     "examples/wrong-argument.linea:1:7: note signature declared here\n") "surface"
  check #["--prelude","examples/capture.linea"] 1 ""
    ("examples/capture.linea:2:18: error[usage] a reusable argument cannot capture linear binder 'x'\n" ++
     "  | bad x = MkUr Nat x\n  |                  ^\n" ++
     "examples/capture.linea:2:5: note bound here\n") "surface"
  check #["--prelude"] 2 "" "usage: surface [--prelude] FILE\n" "surface"
  check #["Prelude.linea"] 0
    ("admitted Empty\nadmitted Unit\nadmitted Bit\nadmitted Nat\nadmitted Sigma\nadmitted Id\n" ++
     "admitted Ur\nadmitted List\nadmitted Vec\nadmitted Fin\nadmitted Tree\n" ++
     "checked Pair\nchecked mkPair\nchecked dup\nchecked singleton\nchecked one\n" ++
     "checked foldNat\n") "" "surface"
  check #["--prelude","examples/fold-nat.linea"] 0 "checked add\n" "" "surface"
  check #["--prelude","examples/choice.linea"] 0
    ("checked Endo\nchecked Order\nchecked direct\nchecked passed\nchecked late\nchecked same\n") "" "surface"
  check #["--prelude","examples/bare-selector.linea"] 1 ""
    ("examples/bare-selector.linea:3:5: error[usage] incomplete shared eliminator or invalid usage\n" ++
     "  | bad x f g b =\n  |     ^\n" ++
     "examples/bare-selector.linea:2:7: note signature declared here\n") "surface"
  check #["--prelude","examples/mirror.linea"] 0
    ("checked mirror\nchecked forkEq\nchecked twice\nchecked involution\nchecked checkedMirror\n") "" "surface"
  check #["--prelude","examples/sort.linea"] 0
    ("checked insert\nchecked sort\nchecked Row\nchecked Exchange\nchecked byBit\n" ++
     "checked sortBits\nchecked Bins\nchecked bins\nchecked Report\nchecked scan\n") "" "surface"
  check #["--prelude","examples/exhausted.linea"] 2 ""
    ("examples/exhausted.linea:26:6: inconclusive: normalization fuel exhausted\n" ++
     "  | xs = Vec.Nil Nat\n  |      ^^^^^^^\n") "surface"
