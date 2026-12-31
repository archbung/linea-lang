import Linea.Surface

/-! Evidence for the operations used by the static linker. Start with
`selectNamed`, `supply`, `Layout.unique` and `linearArgument`. -/
namespace Linea.Modules.Link
open Surface Core

/-- A provider's identity and a path that names it are different things.
Only a sealed application obtains a new identity at the import site. -/
inductive Origin where
  | provider (unit : String)
  | application (owner alias : String)
  | parameter (owner name : String)
  deriving DecidableEq

def origin (owner target alias : String) (args : List Token) : Origin :=
  match args with
  | [] => .provider target
  | _ :: _ => .application owner alias

theorem alias (owner owner' target x y : String) :
    origin owner target x [] = origin owner' target y [] := rfl

theorem fresh {owner owner' target target' x y : String} {a b : Token} {as bs : List Token}
    (different : (owner,x) ≠ (owner',y)) :
    origin owner target x (a :: as) ≠ origin owner' target' y (b :: bs) := by
  intro h
  cases h
  exact different rfl

def Origin.render : Origin → String
  | .provider name => name
  | .application owner x => owner ++ ".@app." ++ x
  | .parameter owner x => owner ++ ".@" ++ x

/-- A key identifies a field independently of its position in the telescope. -/
abbrev Key := Origin × String

def binder (k : Key) := "@@" ++ k.1.render ++ "." ++ k.2

-- Validate the actual names in the generated telescope. Even a malformed
-- internal name containing a separator cannot conflate two slots.
def Layout (ks : List Key) : Prop :=
  ∀ i j : Fin ks.length, binder ks[i] = binder ks[j] → i = j

instance (ks : List Key) : Decidable (Layout ks) :=
  inferInstanceAs (Decidable (∀ i j : Fin ks.length, binder ks[i] = binder ks[j] → i = j))

theorem Layout.unique {ks : List Key} (h : Layout ks) (i j : Fin ks.length) :
    binder ks[i] = binder ks[j] ↔ ks[i] = ks[j] := by
  constructor
  · intro e
    rw [h i j e]
  · exact congrArg binder

/-- Lookup returns an actual entry under the requested name. A different
name cannot intercept the request, regardless of its signature. -/
def selectNamed (name : α → String) (entries : List α) (key : String) :=
  entries.find? fun x => decide (name x = key)

theorem selected {name : α → String} {entries : List α} {key : String} {v : α}
    (h : selectNamed name entries key = some v) : v ∈ entries ∧ name v = key :=
  ⟨List.mem_of_find?_eq_some h, of_decide_eq_true (List.find?_some (p := fun x => decide (name x = key)) h)⟩

theorem unrelated {name : α → String} {entries : List α} {key : String} {other : α}
    (h : name other ≠ key) :
    selectNamed name (other :: entries) key = selectNamed name entries key := by
  simp [selectNamed, List.find?, h]

/-- Merge dependencies in encounter order. A diamond can revisit a
provider but must keep the witnesses already assigned to it. -/
def merge (key : α → Origin) (old : List α) : List α → List α
  | [] => old
  | v :: vs =>
    let next := if key v ∈ old.map key then old else old ++ [v]
    merge key next vs

theorem merge_origins (key : α → Origin) (old more : List α) (k : Origin) :
    k ∈ (merge key old more).map key ↔ k ∈ old.map key ∨ k ∈ more.map key := by
  induction more generalizing old with
  | nil => simp [merge]
  | cons v vs ih =>
    rw [merge,ih]
    by_cases h : key v ∈ old.map key
    · simp only [ite_eq_left h,List.map_cons,List.mem_cons]
      constructor
      · exact fun p => p.imp_right Or.inr
      · rintro (a | e | b)
        · exact .inl a
        · exact .inl (e.symm ▸ h)
        · exact .inr b
    · simp [h,or_assoc]

theorem merge_preserves (key : α → Origin) (old more : List α) (k : Origin) (v : α)
    (first : old.find? (fun x => decide (key x = k)) = some v) :
    (merge key old more).find? (fun x => decide (key x = k)) = some v := by
  induction more generalizing old with
  | nil => exact first
  | cons x xs ih =>
    rw [merge]
    apply ih
    split
    · exact first
    · rw [List.find?_append,first]
      rfl

/-- Specification in source order. At every position the actual must be
the earlier binding of the written alias and match the formal signature. -/
inductive Supplies (spec : α → String) (scope : List (String × α)) :
    List Token → List (Token × Token) → List α → Prop where
  | nil : Supplies spec scope [] [] []
  | cons {arg x ty args params a rest} :
      selectNamed Prod.fst scope arg.text = some (arg.text,a) →
      spec a = ty.text →
      Supplies spec scope args params rest →
      Supplies spec scope (arg :: args) ((x,ty) :: params) (a :: rest)

/-- Check once, retaining a positional proof that erases during compilation. -/
def supply (spec : α → String) (scope : List (String × α)) (target : Token) :
    (args : List Token) → (params : List (Token × Token)) →
    Except Error {xs // Supplies spec scope args params xs}
  | [], [] => .ok ⟨[],.nil⟩
  | arg :: args, (_,ty) :: params => do
    match h : selectNamed Prod.fst scope arg.text with
    | none => throw (failure .scope arg.site s!"expected an earlier sealed import '{arg.text}'")
    | some (key,v) =>
      if he : spec v = ty.text then
        let tail ← supply spec scope target args params
        have eq : key = arg.text := (selected h).2
        return ⟨v :: tail.val,.cons (by rw [eq] at h; exact h) he tail.property⟩
      else throw (failure .scope arg.site s!"expected signature '{ty.text}', got '{spec v}'")
  | _, _ => .error (failure .scope target.site "wrong number of module arguments")

theorem Supplies.atPosition {spec : α → String} {scope args params xs}
    (h : Supplies spec scope args params xs) {i : Nat} {arg : Token}
    (atArg : args[i]? = some arg) :
    ∃ v, xs[i]? = some v ∧ (arg.text,v) ∈ scope ∧
      selectNamed Prod.fst scope arg.text = some (arg.text,v) := by
  induction h generalizing i with
  | nil => simp at atArg
  | cons found _ _ ih =>
    cases i with
    | zero =>
      simp at atArg
      subst arg
      exact ⟨_,rfl,(selected found).1,found⟩
    | succ i => exact ih (i := i) atArg

/-- The binding installed for an alias supplies the corresponding argument.
Intervening imports may add names, but cannot replace this alias. -/
theorem Supplies.byAlias {spec : α → String} {args params xs}
    {i : Nat} {arg : Token} {earlier later : List (String × α)} {v : α}
    (h : Supplies spec (later ++ (arg.text,v) :: earlier) args params xs)
    (atArg : args[i]? = some arg) (freshNames : ∀ x ∈ later, x.1 ≠ arg.text) :
    xs[i]? = some v := by
  obtain ⟨w,hw,_,found⟩ := h.atPosition atArg
  have skip : later.find? (fun x => decide (x.1 = arg.text)) = none := by
    cases e : later.find? (fun x => decide (x.1 = arg.text)) with
    | none => rfl
    | some y =>
      have hy := selected (name := Prod.fst) (key := arg.text) e
      exact (freshNames y hy.1 hy.2).elim
  simp [selectNamed,List.find?_append,skip,List.find?] at found
  subst w
  exact hw

/-- A live path through the actual Core cost. Do not descend through
erased arguments, where even an impossible obligation can be discharged. -/
inductive Under : {n m : Nat} → Cost n → Cost m → Prop where
  | here {n} (c : Cost n) : Under c c
  | step {n m} {body : Cost (n+1)} {c : Cost m} {q} :
      Under body c → Under (.bind q body) c
  | seqLeft {n m} {l r : Cost n} {c : Cost m} : Under l c → Under (.seq l r) c
  | seqRight {n m} {l r : Cost n} {c : Cost m} : Under r c → Under (.seq l r) c
  | altLeft {n m} {l r : Cost n} {c : Cost m} : Under l c → Under (.alt l r) c
  | altRight {n m} {l r : Cost n} {c : Cost m} : Under r c → Under (.alt l r) c
  | pay {n m} {t : Cost n} {c : Cost m} {q} : q ≠ .zero → Under t c → Under (.pay q t) c

theorem Under.inferred {n m : Nat} {root : Cost n} {c : Cost m} (p : Under root c)
    (live : ∃ u, root.infer = some u) : ∃ v, c.infer = some v := by
  induction p with
  | here => exact live
  | @step _ _ body _ _ _ ih =>
    apply ih
    obtain ⟨u, hu⟩ := live
    cases e : body.infer with
    | none => simp [Cost.infer, e] at hu
    | some v => exact ⟨v,rfl⟩
  | @pay _ _ t _ q nz _ ih =>
    apply ih
    obtain ⟨u,hu⟩ := live
    cases e : t.infer with
    | none => simp [Cost.infer,nz,e] at hu
    | some v => exact ⟨v,rfl⟩
  | @seqLeft _ _ l r _ _ ih | @altLeft _ _ l r _ _ ih =>
    apply ih
    obtain ⟨u,hu⟩ := live
    cases e : l.infer with
    | none => simp [Cost.infer,e] at hu
    | some v => exact ⟨v,rfl⟩
  | @seqRight _ _ l r _ _ ih | @altRight _ _ l r _ _ ih =>
    apply ih
    obtain ⟨u,hu⟩ := live
    cases e : r.infer with
    | none => cases el : l.infer <;> simp [Cost.infer,e,el] at hu
    | some v => exact ⟨v,rfl⟩

/-- Every live linear binder in a checked definition or linked request
has exact demand one on its own slot, including beneath module parameters. -/
theorem linearArgument {d n} {ds : Core.Library d} (entry : Checked ds)
    {body : Cost (n+1)}
    (p : Under (Usage.scan ds.signature (n := 0) entry.term).out (.bind .one body)) :
    ∃ b, body.infer = some b ∧ b 0 = .one := by
  obtain ⟨u,hu,_⟩ := Use.principal entry.valid.checks.usage
  obtain ⟨v,hv⟩ := p.inferred ⟨u,hu⟩
  cases e : body.infer with
  | none => simp [Cost.infer,e] at hv
  | some b =>
    refine ⟨b,rfl,?_⟩
    by_cases h : b 0 ≤ .one
    · exact h.resolve_right (by decide)
    · simp [Cost.infer,e,h] at hv

theorem noDoubleSpend {d n} {ds : Core.Library d} (entry : Checked ds)
    {left right : Cost (n+1)} {a b}
    (p : Under (Usage.scan ds.signature (n := 0) entry.term).out (.bind .one (.seq left right)))
    (ha : left.infer = some a) (hb : right.infer = some b) (x : a 0 = .one) (y : b 0 = .one) :
    False := by
  obtain ⟨u,hu,h⟩ := linearArgument entry p
  simp [Cost.infer,ha,hb] at hu
  subst u
  simp [Budget.add,x,y,Grade.plus] at h

end Linea.Modules.Link
