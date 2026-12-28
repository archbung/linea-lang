import Linea.Core.Confluence

/-! Finite witnesses for conversion. The two paths may meet before normal form. -/
namespace Linea.Core.Replay
variable {d n : Nat} {ds : Library d} {x y : Term (d+n)}

/-- Left selects the domain or function. Right enters a binder or selects the argument. -/
inductive Address where
  | beta
  | iota
  | left (next : Address)
  | right (next : Address)

def walk (ds : Library d) {n} (t : Term (d+n)) (p : Address) : Option (Term (d+n)) :=
  match p, t with
  | .iota, _ => Dispatch.step ds t
  | .beta, .app q (.lam r _ b) a => if q = r then some (b.instantiate a) else none
  | .left i, .pi q a b => (walk ds a i).map fun c => .pi q c b
  | .right i, .pi q a b => (walk ds (n := n+1) b i).map (.pi q a)
  | .left i, .lam q a b => (walk ds a i).map fun c => .lam q c b
  | .right i, .lam q a b => (walk ds (n := n+1) b i).map (.lam q a)
  | .left i, .app q f a => (walk ds f i).map fun g => .app q g a
  | .right i, .app q f a => (walk ds a i).map (.app q f)
  | _, _ => none
termination_by structural p

theorem walk_sound {p} (e : walk ds x p = some y) : Step ds x y := by
  induction p generalizing n with
  | iota => exact .root e
  | beta =>
    cases x <;> try contradiction
    rename_i q f a
    cases f <;> try contradiction
    rw [walk] at e
    split at e <;> try contradiction
    rename_i h
    cases h
    cases e
    exact .beta
  | left i ih | right i ih =>
    cases x <;> simp only [walk, Option.map_eq_some_iff] at e <;>
      (first | contradiction | obtain ⟨_,h,rfl⟩ := e)
    all_goals first
      | exact .piL (ih h)
      | exact .piR (ih h)
      | exact .lamL (ih h)
      | exact .lamR (ih h)
      | exact .appL (ih h)
      | exact .appR (ih h)

theorem walk_complete (h : Step ds x y) : ∃ p, walk ds x p = some y := by
  induction h with
  | root e => exact ⟨.iota,e⟩
  | beta => exact ⟨.beta,by simp [walk]⟩
  | piL _ ih | lamL _ ih | appL _ ih =>
    obtain ⟨i,e⟩ := ih
    exact ⟨.left i,by simp [walk,e]⟩
  | piR _ ih | lamR _ ih | appR _ ih =>
    obtain ⟨i,e⟩ := ih
    exact ⟨.right i,by simp [walk,e]⟩

def follow (ds : Library d) (x : Term (d+n)) : List Address → Option (Term (d+n))
  | [] => some x
  | i :: rest => (walk ds x i).bind fun z => follow ds z rest

theorem follow_sound {ps} (e : follow ds x ps = some y) : Steps ds x y := by
  induction ps generalizing x with
  | nil => cases e; exact .nil
  | cons i ps ih =>
    obtain ⟨_,h,k⟩ := Option.bind_eq_some_iff.mp e
    exact Path.trans (.snoc .nil (walk_sound h)) (ih k)

theorem follow_complete (h : Steps ds x y) : ∃ ps, follow ds x ps = some y := by
  suffices ∀ ps z, follow ds y ps = some z → ∃ qs, follow ds x qs = some z from
    this [] y rfl
  induction h with
  | nil => exact fun ps _ e => ⟨ps,e⟩
  | snoc _ r ih =>
    obtain ⟨i,e⟩ := walk_complete r
    exact fun ps z k => ih (i :: ps) z (Option.bind_eq_some_iff.mpr ⟨_,e,k⟩)

structure Witness where
  lhs : List Address
  rhs : List Address

/-- Two failed paths must never count as equal endpoints. -/
def compare (ds : Library d) (x y : Term (d+n)) (w : Witness) : Bool :=
  match follow ds x w.lhs, follow ds y w.rhs with
  | some a, some b => decide (a = b)
  | _, _ => false

theorem sound {w} (e : compare ds x y w = true) : Conv ds x y := by
  unfold compare at e
  split at e <;> try contradiction
  rename_i a b h k
  have eq := of_decide_eq_true e
  subst b
  exact (follow_sound h).conv.trans (follow_sound k).conv.symm

theorem complete (ok : ds.load = true) (h : Conv ds x y) :
    ∃ w, compare ds x y w = true := by
  obtain ⟨_,l,r⟩ := h.join ok
  obtain ⟨p,hp⟩ := follow_complete l
  obtain ⟨q,hq⟩ := follow_complete r
  exact ⟨⟨p,q⟩,by simp [compare,hp,hq]⟩

end Linea.Core.Replay
