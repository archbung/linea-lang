import Linea.Core.Mixed.Shape
import Linea.Core.Mixed.NormDataHeads

/-! At load strength a closed normal form at a declared carrier is
fully applied. See `canonicalData`, `canonicalReceiver` and
`Producer.observe`. Normality is supplied by the caller. -/
namespace Linea.Core.Mixed
open Dispatch (Args applyArgs head view view_args ctorGrades elimGrades)
open Marked (Declared)
variable {d n : Nat} {ds : Library d} {a : Instance d} {D : Family d} {B : Receiver d}
  {x y f A : Term (d+n)} {T : Term (d+(n+1))} {q : Grade} {j : Fin d} {xs : Args (d+n)}

/-- All erased arguments are included. An intro also supplies its
initial seed after every reusable transition and any current index. -/
inductive Producer (B : Receiver d) : Term (d+n) → Prop where
  | roll {ys : Args (d+n)} : ys.map Prod.fst = rollGrades B → Producer B (applyArgs B.roll.term ys)
  | intro {i : Intro d} {ys : Args (d+n)} : i ∈ B.intros → ys.map Prod.fst = introGrades B →
      Producer B (applyArgs i.key.term ys)

theorem Producer.observe {p : Method d B.index.isSome (depth B.arity B.index.isSome) × Nat}
    (h : Producer B x) (ok : load ds = true) (hb : Block.codata B ∈ ds)
    (hp : p ∈ B.methods.zipIdx) (hx : xs.map Prod.fst = observerGrades B) :
    ∃ y, step (program ds) (.app p.1.grade (applyArgs p.1.key.term xs) x) = some y := by
  cases h with
  | roll hy => exact ⟨_,observe_roll_loaded ok hb hp hx hy⟩
  | intro hi hy =>
    obtain ⟨_,_,e⟩ := observe_intro_loaded ok hb hp hi hx hy
    exact ⟨_,e⟩

namespace Canonical

/-- A slot's full list of arguments before its endpoint. At an input
endpoint the next argument triggers a generated rule. -/
inductive SlotSpec (ds : Library d) : Fin d → End d → List Grade → Prop where
  | ctor {D : Family d} {c : D.Ctor} : Declared ds D → c ∈ D.ctors →
      SlotSpec ds c.key.level (.output D.key.level) (ctorGrades D c)
  | elim {r : Rule d} : Declared ds r.owner →
      lookup (program ds) r.key.level = some (dataCode r) →
      SlotSpec ds r.key.level (.input r.owner.key.level r.scrut) (elimGrades r.owner)
  | roll {B : Receiver d} : Block.codata B ∈ ds →
      SlotSpec ds B.roll.level (.output B.key.level) (rollGrades B)
  | intro {B : Receiver d} {i : Intro d} : Block.codata B ∈ ds → i ∈ B.intros →
      SlotSpec ds i.key.level (.output B.key.level) (introGrades B)
  | observer {B : Receiver d} {p : Method d B.index.isSome (depth B.arity B.index.isSome) × Nat} :
      Block.codata B ∈ ds → p ∈ B.methods.zipIdx →
      SlotSpec ds p.1.key.level (.input B.key.level p.1.grade) (observerGrades B)

inductive Track (ds : Library d) : {n : Nat} → Term (d+n) → End d → List Grade → Prop where
  | sort : Track ds t .sort qs
  | spine {j : Fin d} {n} {us : Args (d+n)} {z gs qs} :
      SlotSpec ds j z gs → us.map Prod.fst ++ qs = gs →
      Track ds (applyArgs (head j) us) z qs

theorem Track.next {z qs} (h : Track ds f z (q :: qs)) (x : Term (d+n)) :
    Track ds (.app q f x) z qs := by
  cases h with
  | sort => exact .sort
  | @spine _ _ us _ _ _ slot eq =>
    have a := Track.spine (us := us ++ [(q,x)]) (qs := qs) slot (by simpa using eq)
    rw [Dispatch.append] at a
    exact a

inductive Output (ds : Library d) (x : Term (d+n)) : Fin d → Prop where
  | data {D : Family d} : Declared ds D → Value D x → Output ds x D.key.level
  | receiver {B : Receiver d} : Block.codata B ∈ ds → Producer B x → Output ds x B.key.level

theorem Track.output (h : Track ds x (.output j) []) : Output ds x j := by
  cases h with
  | @spine _ _ us _ _ _ slot grades =>
    rw [List.append_nil] at grades
    cases slot with
    | ctor hd hc => exact .data hd ⟨_,hc,us,rfl,grades⟩
    | roll hb => exact .receiver hb (.roll grades)
    | intro hb hi => exact .receiver hb (.intro hi grades)

theorem Output.rigid (ok : load ds = true) (h : Output ds x j) :
    lookup (program ds) j = none := by
  cases h with
  | data hd _ => exact hd.family ok
  | receiver hb _ => exact receiver_rigid ok hb

theorem Output.value (ok : load ds = true) (hd : Declared ds D) (h : Output ds x D.key.level) :
    Value D x := by
  generalize eq : D.key.level = k at h
  cases h with
  | data he v => exact (Marked.family_eq ok hd he eq).symm ▸ v
  | receiver hb _ => exact (Marked.family_ne_receiver ok hd hb eq).elim

theorem Output.producer (ok : load ds = true) (hb : Block.codata B ∈ ds)
    (h : Output ds x B.key.level) : Producer B x := by
  generalize eq : B.key.level = k at h
  cases h with
  | data hd _ => exact (Marked.family_ne_receiver ok hd hb eq.symm).elim
  | receiver hc v => exact (Marked.receiver_eq ok hb hc eq).symm ▸ v

inductive Class (ds : Library d) : {n : Nat} → Term (d+n) → Term (d+n) → Prop where
  | lam {n : Nat} {q : Grade} {a U : Term (d+n)} {b t : Term (d+(n+1))} :
      Conv (program ds) (.pi q a b) U → Class ds (.lam q a t) U
  | spine {n : Nat} {t U a : Term (d+n)} :
      Track ds t z qs → Shape z qs U → Conv (program ds) U a → Class ds t a

theorem Class.conv (h : Class ds x A) (e : Conv (program ds) A y) : Class ds x y := by
  cases h with
  | lam g => exact .lam (g.trans e)
  | spine tr form g => exact .spine tr form (g.trans e)

private theorem rigidPi (ok : load ds = true) (hj : lookup (program ds) j = none)
    (e : Conv (program ds) (.pi q A T) (applyArgs (head j) xs)) : False := by
  obtain ⟨_,s⟩ := Marked.rigidHead ok hj e
  obtain ⟨_,_,eq,_⟩ := pathPi s
  have h := congrArg (fun t => view (d := d) t []) eq
  rw [view_args] at h
  contradiction

private theorem rigidSort {i : Nat} (ok : load ds = true) (hj : lookup (program ds) j = none)
    (e : Conv (program ds) (.univ i) (applyArgs (head j) xs)) : False := by
  obtain ⟨_,s⟩ := Marked.rigidHead ok hj e
  have nf : Marked.Normal (program ds) (n := n) (.univ i) := by
    intro y r
    cases r with | root h => contradiction
  have h := congrArg (fun t => view (d := d) t []) (nf.stop s)
  rw [view_args] at h
  contradiction

theorem Class.output (ok : load ds = true) (hj : lookup (program ds) j = none)
    (h : Class ds x (applyArgs (head j) xs)) : Output ds x j := by
  cases h with
  | lam e => exact (rigidPi ok hj e).elim
  | spine tr ty e =>
    cases ty with
    | sort => exact (rigidSort ok hj e).elim
    | more | input => exact (rigidPi ok hj e).elim
    | output =>
      have out := tr.output
      exact (e.apps_inj (disjoint ok) (out.rigid ok) hj).1 ▸ out

/-- The final argument has a known owner by inversion of the input
type. Both data dispatch and observation therefore have a matching arm. -/
private theorem fires (ok : load ds = true) (tr : Track ds f (.input j q) [])
    (hx : Class ds x (applyArgs (head j) xs)) :
    ∃ y, step (program ds) (.app q f x) = some y := by
  cases tr with
  | spine slot grades =>
    rw [List.append_nil] at grades
    cases slot with
    | @elim r hd found =>
      obtain ⟨c,hc,ys,rfl,hy⟩ := (hx.output ok (hd.family ok)).value ok hd
      have arm : select (dataCode r) c.key.level = some (dataArm r c) := by
        rw [select_dataCode,hd.pick ok hc]
        rfl
      have m : Match (program ds) (dataCode r) (dataArm r c) _ ys :=
        ⟨found,arm,grades,hy⟩
      exact ⟨_,m.step⟩
    | observer hb hp =>
      have prod := (hx.output ok (receiver_rigid ok hb)).producer ok hb
      exact prod.observe ok hb hp grades

theorem Class.apply (ok : load ds = true) (hf : Class ds f (.pi q A T)) (hx : Class ds x A)
    (nf : Marked.Normal (program ds) (.app q f x)) :
    Class ds (.app q f x) (T.instantiate x) := by
  cases hf with
  | lam e =>
    cases (e.pi_inj (disjoint ok)).1
    exact (nf .beta).elim
  | spine tr ty e =>
    cases ty with
    | sort => exact (Marked.univPi (disjoint ok) e).elim
    | output => exact (rigidPi ok (tr.output.rigid ok) e.symm).elim
    | more form =>
      obtain ⟨rfl,_,cod⟩ := e.pi_inj (disjoint ok)
      exact .spine (tr.next x) (form.sub (Subst.preserves_instantiate x)) (cod.instantiate (.refl _))
    | input =>
      obtain ⟨rfl,dom,_⟩ := e.pi_inj (disjoint ok)
      obtain ⟨_,hit⟩ := fires ok tr (hx.conv dom.symm)
      exact (nf (.root hit)).elim

private theorem dataSlot (ok : load ds = true) (hd : Declared ds D) {k : Key d} {U : Term d}
    (row : (k,U) ∈ D.entries) : Class ds (n := 0) k.term U := by
  rw [Family.entries,List.mem_append,List.mem_cons] at row
  rcases row with (e|h)|h
  · cases e
    unfold Family.familyType
    cases D.index with
    | none => exact .spine .sort (Shape.bind _ .sort) (.refl _)
    | some a => exact .spine .sort (Shape.bind _ (.more .sort)) (.refl _)
  · obtain ⟨c,hc,e⟩ := List.mem_map.mp h
    cases e
    exact .spine (.spine (us := []) (.ctor hd hc) rfl)
      (ofData (Core.Canonical.Shape.bind _ (Core.Canonical.constructor c.fields
        (Core.Canonical.base D)))) (.refl _)
  · obtain ⟨r,hr,eq⟩ := List.mem_map.mp h
    unfold Rule.entry at eq
    cases eq
    have own : Declared ds r.owner := (D.owns hr).symm ▸ hd
    exact .spine (.spine (us := []) (.elim own (hd.rule ok hr)) rfl)
      (ofData (Core.Canonical.eliminator r.scheme)) (.refl _)

private theorem receiverSlot (hb : Block.codata B ∈ ds) {k : Key d} {U : Term d}
    (row : (k,U) ∈ (Block.codata B).entries (catalog ds)) : Class ds (n := 0) k.term U := by
  rw [Block.entries,List.mem_cons,List.mem_append,List.mem_cons] at row
  rcases row with e|h|e|h
  · cases e
    exact .spine .sort (receiver B) (.refl _)
  · obtain ⟨m,hm,e⟩ := List.mem_map.mp h
    cases e
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hm
    have hp : (m,j) ∈ B.methods.zipIdx := List.mem_zipIdx_iff_getElem?.mpr hj
    exact .spine (.spine (us := []) (.observer hb hp) rfl) (observer _ B m) (.refl _)
  · cases e
    exact .spine (.spine (us := []) (.roll hb) rfl) (roll _ B) (.refl _)
  · obtain ⟨i,hi,e⟩ := List.mem_map.mp h
    cases e
    exact .spine (.spine (us := []) (.intro hb hi) rfl) (intro _ B i) (.refl _)

theorem globalSlot (ok : load ds = true) (i : Fin d) :
    Class ds (n := 0) (.var i) (types ds i) := by
  have hit : i.rev.val ∈ (entries ds).map (fun e => e.1.level.val) := by
    rw [(layout (ordered ok)).1]
    exact List.mem_range.mpr i.rev.isLt
  obtain ⟨⟨k,U⟩,mem,eq⟩ := List.mem_map.mp hit
  have he : Slot.decl (n := 0) k.level = i := by
    have h : k.level = i.rev := Fin.ext eq
    rw [h]
    apply Fin.ext
    simp only [Slot.decl,Fin.rev]
    omega
  subst i
  have atKey : types ds (Slot.decl (n := 0) k.level) = U := entry (ordered ok) mem
  rw [atKey]
  obtain ⟨b,hb,row⟩ := List.mem_flatMap.mp mem
  cases b with
  | data a => exact dataSlot ok (D := a.family) ⟨_,hb,rfl⟩ row
  | codata B => exact receiverSlot hb row

theorem classify {Γ : Context (d+n)} (ok : load ds = true) (h : Typed ds Γ x A)
    (empty : n = 0) (ctx : HEq Γ (types ds)) (nf : Marked.Normal (program ds) x) :
    Class ds x A := by
  induction h with
  | var => subst empty; cases ctx; exact globalSlot ok _
  | univ | pi => exact .spine .sort .sort (.refl _)
  | lam => exact .lam (.refl _)
  | conv _ _ e ih _ => exact (ih empty ctx nf).conv e
  | app _ _ _ _ _ _ ih jh =>
    exact Class.apply ok (ih empty ctx (fun _ r => nf (.appL r)))
      (jh empty ctx (fun _ r => nf (.appR r))) nf

end Canonical

variable {t : Term d} {us : Args d}

/-- A closed normal term at a declared family has a constructor head
with every parameter and field supplied at the declared grade. -/
theorem canonicalData (ok : load ds = true) (hd : Block.data a ∈ ds)
    (typed : Typed ds (n := 0) (types ds) t (applyArgs a.family.key.term us))
    (nf : Marked.Normal (program ds) (n := 0) t) : Value a.family (n := 0) t :=
  ((Canonical.classify ok typed rfl HEq.rfl nf).output ok (family_rigid ok hd)).value
    ok ⟨_,hd,rfl⟩

/-- A closed normal term at a declared receiver supplies a complete
roll or a complete intro belonging to this receiver. -/
theorem canonicalReceiver (ok : load ds = true) (hb : Block.codata B ∈ ds)
    (typed : Typed ds (n := 0) (types ds) t (applyArgs B.key.term us))
    (nf : Marked.Normal (program ds) (n := 0) t) : Producer B (n := 0) t :=
  ((Canonical.classify ok typed rfl HEq.rfl nf).output ok (receiver_rigid ok hb)).producer ok hb

end Linea.Core.Mixed
