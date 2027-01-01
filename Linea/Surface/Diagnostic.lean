/-! One-based lines and Unicode scalar columns. Locations refer to the
original input, before layout, expansion of equations or Core checking. -/
namespace Linea.Surface

structure Span where
  line : Nat
  column : Nat
  width : Nat := 1
  deriving DecidableEq, Inhabited

inductive Category where
  | grammar | scope | declaration | typing | usage
  deriving DecidableEq

structure Diagnostic where
  category : Category
  site : Span
  message : String
  note : Option (Span × String) := none
  deriving DecidableEq

inductive Error where
  | invalid (detail : Diagnostic)
  | exhausted (site : Span)
  | levelLimit (site : Span)
  deriving DecidableEq

def failure (kind : Category) (site : Span) (message : String)
    (note : Option (Span × String) := none) : Error :=
  .invalid ⟨kind,site,message,note⟩

private def Category.label : Category → String
  | .grammar => "syntax"
  | .scope => "scope"
  | .declaration => "declaration"
  | .typing => "type"
  | .usage => "usage"

-- Preserve the source bytes of UTF-8 comments. Use the same CR, LF and
-- CRLF handling as the lexer. Expand each tab to one space in excerpts.
private def excerpt (source : ByteArray) (target : Nat) : ByteArray := Id.run do
  let mut line := 1
  let mut cr := false
  let mut out := ByteArray.empty
  for byte in source.data.toList do
    let c := byte.toNat
    if c == 13 || c == 10 then
      unless cr && c == 10 do
        if line == target then break
        line := line + 1
      cr := c == 13
    else
      cr := false
      if line == target then out := out.push (if c < 32 || c == 127 then 32 else byte)
  return out

private def location (file : String) (s : Span) := s!"{file}:{s.line}:{s.column}"

def Error.render (file : String) (source : ByteArray) (err : Error) : ByteArray :=
  let (site,title,note) := match err with
    | .invalid d => (d.site,s!"error[{d.category.label}] {d.message}",d.note)
    | .exhausted s => (s,s!"inconclusive: normalization fuel exhausted",none)
    | .levelLimit s => (s,"inconclusive: universe checking budget exhausted",none)
  let heading := s!"{location file site}: {title}\n  | "
  let spaces := String.ofList (List.replicate (site.column-1) ' ')
  let marker := String.ofList (List.replicate (max 1 site.width) '^')
  let extra := match note with
    | none => ""
    | some (pos,msg) => s!"{location file pos}: note {msg}\n"
  heading.toUTF8 ++ excerpt source site.line ++ ("\n  | " ++ spaces ++ marker ++ "\n" ++ extra).toUTF8

end Linea.Surface
