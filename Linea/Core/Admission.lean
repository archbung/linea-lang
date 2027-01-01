import Linea.Core.Family

/-! Loading checks generated types in dependency order. Admission also
checks original annotations, constructor levels and erased scrutiny.
Direct recursive positions are explicit in Fields. Never rediscover
them by inspecting a type after parameter substitution. -/
namespace Linea.Core
variable {d k : Nat} {b : Bool}

def earlier (level : Fin d) (i : Fin (d+k)) : Bool :=
  Slot.split (fun _ => true) (fun c => decide (c.val < level.val)) i

def Parameters.before (level : Fin d) {k} : Parameters d k → Bool
  | .nil => true
  | .snoc p a => p.before level && Literal.inScope (earlier level) a

def Index.before (level : Fin d) : Index d b k → Bool
  | .none => true
  | .atTerm i => Literal.inScope (earlier level) i

def Fields.before (level : Fin d) {k} : Fields d b k → Bool
  | .result i => i.before level
  | .field _ a rest => Literal.inScope (earlier level) a && Fields.before level rest
  | .child _ i rest => i.before level && Fields.before level rest

namespace Family

variable (D : Family d)

def annotations : Bool :=
  D.params.before D.key.level &&
  (D.index.all (Literal.inScope (earlier D.key.level))) &&
  D.ctors.all (fun c => c.fields.before D.key.level)

def singleton : Bool :=
  match D.ctors with
    | [⟨_, .result _⟩] => true
    | _ => false

def modesOK : Bool := decide (D.rules.map (fun r => (r.scrut, r.scheme.resultLevel))).Nodup
def erasedOK : Bool := D.rules.all fun r => r.scrut != .zero || D.singleton

/-- Check after opening the parameters. Even erased fields count towards
the universe bound. -/
def small (Γ : Context d) : Bool :=
  D.ctors.all fun c =>
    decide (Literal.infer (D.params.context Γ) (D.constructorBody c) = some (.univ D.universeLevel))

end Family

abbrev Library (d : Nat) := List (Family d)

namespace Dispatch

/-- Select by allocated level. Even before loading, the first matching
head determines the rule for both method sharing and computation. -/
def find (ds : Library d) (j : Fin d) : Option (Rule d) :=
  (ds.flatMap Family.rules).find? (fun r => r.key.level.val == j.val)

variable {ds : Library d} {j : Fin d} {r : Rule d}

theorem selected (h : find ds j = some r) :
    r.owner ∈ ds ∧ r.key.level = j ∧ r.entry ∈ r.owner.entries := by
  obtain ⟨D,hd,hr⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some h)
  have key := List.find?_some h
  rw [D.owns hr]
  exact ⟨hd, Fin.ext (Nat.eq_of_beq_eq_true key),
    List.mem_append_right _ (List.mem_map_of_mem hr)⟩

theorem find_none : find ds j = none ↔
    ∀ D ∈ ds, ∀ r ∈ D.rules, ¬ (r.key.level.val == j.val) = true := by
  rw [find,List.find?_eq_none]
  constructor
  · exact fun h D hd r hr => h r (List.mem_flatMap.mpr ⟨D,hd,hr⟩)
  · intro h r hr
    obtain ⟨D,hd,m⟩ := List.mem_flatMap.mp hr
    exact h D hd r m

theorem find_append (ds es : Library d) (j : Fin d) :
    find (ds ++ es) j = (find ds j).or (find es j) := by
  rw [find,List.flatMap_append,List.find?_append]
  rfl

end Dispatch

namespace Library
variable (ds : Library d)

def entries := ds.flatMap Family.entries

def resolve (name : Nat) : Option (Fin d) :=
  (ds.entries.find? fun (key, _) => key.name == name).map (fun e => e.1.level)

/-- Internal levels are allocated consecutively. External names need only
be distinct. A bad allocation fails loading before any default is usable. -/
def allocated : Bool :=
  decide (ds.entries.map (fun e => e.1.level.val) = List.range d) &&
  decide (ds.entries.map (fun e => e.1.name)).Nodup

def types : Context d := fun i =>
  (ds.entries[i.rev.val]?.map Prod.snd).getD (.univ 0)

def signature : Signature d where
  types := ds.types
  choice c := (Dispatch.find ds c).bind fun r => r.owner.group

def sorted (Γ : Context d) (i : Fin d) : Bool :=
  Literal.inScope (earlier (k := 0) i.rev) (Γ i) &&
  match Literal.infer Γ (Γ i) with
  | some (.univ _) => true
  | _ => false

def load : Bool := ds.allocated && decide (∀ i, sorted ds.types i = true)

def admit : Bool :=
  ds.load && ds.all (fun D => D.annotations && D.erasedOK && D.small ds.types && D.modesOK)

variable {ds}

theorem loaded (h : ds.admit = true) : ds.load = true := (Bool.and_eq_true_iff.mp h).1

theorem constraints (h : ds.admit = true) {D : Family d} (p : D ∈ ds) :
    D.annotations = true ∧ D.erasedOK = true ∧ D.small ds.types = true := by
  have ok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 D p
  simpa only [Bool.and_eq_true, and_assoc] using (Bool.and_eq_true_iff.mp ok).1

theorem modes (h : ds.admit = true) {D : Family d} (p : D ∈ ds) : D.modesOK = true :=
  (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 D p)).2

theorem sorted_entry (h : ds.load = true) (i : Fin d) :
    Literal.inScope (earlier (k := 0) i.rev) (ds.types i) = true ∧
    ∃ j, Literal.infer ds.types (ds.types i) = some (.univ j) := by
  have e := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2 i
  obtain ⟨p, q⟩ := Bool.and_eq_true_iff.mp e
  refine ⟨p, ?_⟩
  split at q <;> try contradiction
  exact ⟨_, by assumption⟩

theorem earlier_slot (i j : Fin d) :
    earlier (k := 0) i j = true ↔ j.rev.val < i.val := by
  have e : j = Slot.decl (n := 0) j.rev := by
    apply Fin.ext
    simp [Slot.decl, Fin.rev]
    omega
  conv => lhs; rw [e, earlier, Slot.split_decl]
  exact decide_eq_true_iff

/-- Induction over levels rules out using an entry to justify itself.
All derivations use literal equality, so they work for any conversion. -/
theorem formed (h : ds.load = true) (C : Conversion d) (i : Fin d) :
    ∃ j, HasType d C (n := 0) ds.types (ds.types i) (.univ j) := by
  suffices all : ∀ k, ∀ i : Fin d, i.rev.val < k →
      ∃ j, Literal.Typed (n := 0) (d := d) ds.types (ds.types i) (.univ j) by
    obtain ⟨j, t⟩ := all d i i.rev.isLt
    exact ⟨j, Literal.transport C t⟩
  intro k
  induction k with
  | zero => exact fun _ lt => (Nat.not_lt_zero _ lt).elim
  | succ k ih =>
    intro i lt
    obtain ⟨ok, j, e⟩ := sorted_entry h i
    have v : Literal.Valid (n := 0) (d := d) ds.types (earlier i.rev) := by
      intro l p
      have := (earlier_slot i.rev l).mp p
      exact ih l (Nat.lt_of_lt_of_le this (Nat.le_of_lt_succ lt))
    exact ⟨j, ((Literal.derives (d := d) (n := 0) e).sound v ok).1⟩

theorem admitted_formed (h : ds.admit = true) (C : Conversion d) (i : Fin d) :
    ∃ j, HasType d C (n := 0) ds.signature.types (ds.signature.types i) (.univ j) :=
  formed (loaded h) C i

theorem layout (h : ds.load = true) :
    ds.entries.map (fun e => e.1.level.val) = List.range d ∧
    (ds.entries.map (fun e => e.1.name)).Nodup := by
  simpa only [allocated, Bool.and_eq_true, decide_eq_true_eq] using
    (Bool.and_eq_true_iff.mp h).1

theorem entry (h : ds.load = true) {key : Key d} {t : Term d} (p : (key, t) ∈ ds.entries) :
    ds.signature.types (Slot.decl (n := 0) key.level) = t := by
  obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp p
  have atLevel := congrArg (fun xs => xs[i]?) (layout h).1
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, eq, Option.map_some] at atLevel
  have bound := congrArg List.length (layout h).1
  simp only [List.length_map, List.length_range] at bound
  rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_range] at atLevel
  have pos : (Slot.decl (n := 0) key.level).rev.val = i := by
    have e : key.level.val = i := Option.some.inj atLevel
    simp [Slot.decl, Fin.rev]
    omega
  simp only [signature, types, pos, List.getElem?_eq_getElem hi, eq, Option.map_some,
    Option.getD_some]

/-- The selected rule's own slot supplies its generated type. -/
theorem selected_type (ok : ds.load = true) {j : Fin d} {r : Rule d}
    (h : Dispatch.find ds j = some r) :
    ds.signature.types (Slot.decl (n := 0) j) = r.entry.2 := by
  obtain ⟨mem,rfl,row⟩ := Dispatch.selected h
  exact entry ok (key := r.key) (List.mem_flatMap.mpr ⟨_,mem,row⟩)

theorem erased (h : ds.admit = true) {D : Family d} (p : D ∈ ds)
    {r : Rule d} (hr : r ∈ D.rules) (e : r.scrut = .zero) :
    ∃ key ix, D.ctors = [⟨key, .result ix⟩] := by
  have ok := List.all_eq_true.mp (constraints h p).2.1 r hr
  simp [e, Family.singleton] at ok
  split at ok <;> try contradiction
  exact ⟨_, _, by assumption⟩

/-- Literal checking is exact for ordered tables, independently of the
stronger formation conditions on inductive blocks. -/
theorem load_iff :
    ds.load = true ↔ ds.allocated = true ∧ ∀ i : Fin d,
      Literal.inScope (earlier (k := 0) i.rev) (ds.types i) = true ∧
      ∃ j, Literal.Typed (d := d) (n := 0) ds.types (ds.types i) (.univ j) := by
  constructor
  · intro h
    exact ⟨(Bool.and_eq_true_iff.mp h).1, fun i =>
      ⟨(sorted_entry h i).1, formed h (Literal.literal d) i⟩⟩
  · rintro ⟨ok, valid⟩
    rw [load, ok, Bool.true_and, decide_eq_true_eq]
    intro i
    obtain ⟨scope, j, deriv⟩ := valid i
    rw [sorted, scope, Literal.complete deriv]
    rfl

theorem full_scope {k : Nat} (u : Term k) (p : Fin k → Bool) (hp : ∀ i, p i = true) :
    Literal.inScope p u = true := by
  induction u with
  | var => exact hp _
  | univ => rfl
  | app _ _ _ ih jh => simp [Literal.inScope, ih p hp, jh p hp]
  | pi _ _ _ ih jh | lam _ _ _ ih jh =>
    have ext : ∀ i, Slot.cons true p i = true := by
      intro i
      cases i using Fin.cases <;> simp [hp]
    simp [Literal.inScope, ih p hp, jh _ ext]

theorem check_term (h : ds.load = true) {t a : Term (d+0)}
    (e : Literal.infer ds.types t = some a) (C : Conversion d) :
    HasType d C (n := 0) ds.types t a := by
  have v : Literal.Valid (n := 0) (d := d) ds.types (fun _ => true) :=
    fun i _ => formed h (Literal.literal d) i
  exact Literal.transport C
    ((Literal.derives (n := 0) (d := d) e).sound v (full_scope _ _ (fun _ => rfl))).1

private theorem opened (p : Parameters d k) {Γ : Context d}
    (v : Literal.Valid (d := d) (n := 0) Γ (fun _ => true))
    (t : Term (d+k)) {i} (h : Literal.Typed (d := d) (n := 0) Γ (p.bind t) (.univ i)) :
    Literal.Valid (d := d) (n := k) (p.context Γ) (fun _ => true) ∧
      ∃ j, Literal.Typed (p.context Γ) t (.univ j) := by
  induction p generalizing i with
  | nil => exact ⟨v, _, h⟩
  | snoc p a ih =>
    obtain ⟨ok, _, pi⟩ := ih (.pi .zero a t) h
    obtain ⟨_, _, ha, ht⟩ := Literal.pi_inv pi rfl
    refine ⟨?_, _, ht⟩
    intro j _
    apply ok.push ha j
    cases j using Fin.cases <;> rfl

/-- Formation at the family level after opening the erased parameters. -/
theorem body_level (h : ds.admit = true) {D : Family d} (p : D ∈ ds)
    {c : D.Ctor} (q : c ∈ D.ctors) :
    Literal.Typed (D.params.context ds.types) (D.constructorBody c) (.univ D.universeLevel) := by
  have hl := loaded h
  have mem : (D.key, D.familyType) ∈ ds.entries :=
    List.mem_flatMap.mpr ⟨D, p, by simp [Family.entries]⟩
  obtain ⟨_, sorted⟩ := formed hl (Literal.literal d) (Slot.decl (n := 0) D.key.level)
  have e : ds.types (Slot.decl (n := 0) D.key.level) = D.familyType := entry hl mem
  rw [e] at sorted
  have v : Literal.Valid (d := d) (n := 0) ds.types (fun _ => true) :=
    fun i _ => formed hl (Literal.literal d) i
  unfold Family.familyType at sorted
  have params := (opened D.params v _ sorted).1
  have small := (constraints h p).2.2
  have inferred := of_decide_eq_true (List.all_eq_true.mp small c q)
  exact ((Literal.derives inferred).sound params (full_scope _ _ (fun _ => rfl))).1

theorem admit_iff :
    ds.admit = true ↔ ds.load = true ∧ ∀ D ∈ ds,
      D.annotations = true ∧ D.erasedOK = true ∧ D.modesOK = true ∧ ∀ c ∈ D.ctors,
      Literal.Typed (D.params.context ds.types) (D.constructorBody c) (.univ D.universeLevel) := by
  constructor
  · intro h
    exact ⟨loaded h, fun _ p =>
      ⟨(constraints h p).1, (constraints h p).2.1, modes h p, fun _ q => body_level h p q⟩⟩
  · rintro ⟨hl, ok⟩
    rw [admit, hl, Bool.true_and, List.all_eq_true]
    intro D p
    obtain ⟨a, e, m, l⟩ := ok D p
    simp only [a, e, m, Bool.and_true, Bool.true_and, Family.small, List.all_eq_true, decide_eq_true_eq]
    exact fun c q => Literal.complete (l c q)

end Library

/-- Keep the declarations and their admission evidence together. The
signature and dispatch operation both project from this same input. -/
structure Program (d : Nat) where
  families : Library d
  admitted : families.admit = true

def Library.install (ds : Library d) : Option (Program d) :=
  if h : ds.admit = true then some ⟨ds, h⟩ else none

def Program.signature (p : Program d) : Signature d := p.families.signature

theorem Program.formed (p : Program d) (C : Conversion d) (i : Fin d) :
    ∃ j, HasType d C (n := 0) p.signature.types (p.signature.types i) (.univ j) :=
  Library.admitted_formed p.admitted C i

end Linea.Core
