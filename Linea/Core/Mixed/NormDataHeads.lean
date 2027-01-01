import Linea.Core.Mixed.NormData
import Linea.Core.Mixed.NormCoverMethods
import Linea.Core.Mixed.NormGraphBase

/-! Recover the unique block and the actual arguments of a rigid
type head. Data and receiver slots share the same allocation. -/
namespace Linea.Core.Mixed.Marked
open Dispatch Indexed
variable {d n : Nat} {ds : Library d} {D E : Family d} {B C : Receiver d}

private def levels (b : Block d) := b.roles.map (fun e => e.1.level.val)

private theorem owner (ok : load ds = true) {a b : Block d} (ha : a ∈ ds) (hb : b ∈ ds)
    {i : Nat} (p : i ∈ levels a) (q : i ∈ levels b) : a = b := by
  have nd := role_nodup (ordered ok)
  rw [roles, List.map_flatMap] at nd
  change (ds.flatMap levels).Nodup at nd
  clear ok
  induction ds with
  | nil => contradiction
  | cons c ds ih =>
    rw [List.flatMap_cons, List.nodup_append] at nd
    rcases List.mem_cons.mp ha with h|h <;> rcases List.mem_cons.mp hb with u|u <;> subst_vars
    · rfl
    · exact (nd.2.2 _ p _ (List.mem_flatMap.mpr ⟨_,u,q⟩) rfl).elim
    · exact (nd.2.2 _ q _ (List.mem_flatMap.mpr ⟨_,h,p⟩) rfl).elim
    · exact ih h u nd.2.1

theorem family_eq (ok : load ds = true) (hd : Declared ds D) (he : Declared ds E)
    (eq : D.key.level = E.key.level) : D = E := by
  obtain ⟨a,ha,rfl⟩ := hd
  obtain ⟨b,hb,rfl⟩ := he
  have h := owner ok ha hb (i := a.family.key.level.val)
    (by rw [levels,Block.roles,List.map_cons]; exact List.mem_cons_self)
    (by rw [eq,levels,Block.roles,List.map_cons]; exact List.mem_cons_self)
  cases h
  rfl

theorem receiver_eq (ok : load ds = true) (hb : Block.codata B ∈ ds)
    (hc : Block.codata C ∈ ds) (eq : B.key.level = C.key.level) : B = C :=
  Block.codata.inj (owner ok hb hc (i := B.key.level.val)
    (by rw [levels,Block.roles,List.map_cons]; exact List.mem_cons_self)
    (by rw [eq,levels,Block.roles,List.map_cons]; exact List.mem_cons_self))

theorem family_ne_receiver (ok : load ds = true) (hd : Declared ds D) (hb : Block.codata B ∈ ds)
    (eq : D.key.level = B.key.level) : False := by
  obtain ⟨a,ha,rfl⟩ := hd
  have h := owner ok ha hb (i := a.family.key.level.val)
    (by rw [levels,Block.roles,List.map_cons]; exact List.mem_cons_self)
    (by rw [eq,levels,Block.roles,List.map_cons]; exact List.mem_cons_self)
  contradiction

theorem dataArgs {s : Subst (d+D.arity) (d+n)} (hs : Fixed s) (i : Index d D.index.isSome n) :
    indexed (HeadAt D s) i = applyArgs (head D.key.level)
      (uniform .zero (D.params.values s) ++ suffix i) := by
  rw [HeadAt,D.head_sub _ hs,Dispatch.append]
  generalize D.index.isSome = b at i
  cases i <;> rfl

def indexArgs {k} : Option (Term k) → Args k
  | none => []
  | some i => [(.zero,i)]

theorem receiverArgs {p : Subst (d+B.arity) (d+n)} (hp : Fixed p) (i : Option (Term (d+n))) :
    atIndex (B.head.subst p) i = applyArgs (head B.key.level)
      (uniform .zero (B.params.values p) ++ indexArgs i) := by
  rw [Receiver.head,Core.Parameters.applied,Key.term,Term.subst,hp B.key.level,Dispatch.append]
  cases i <;> rfl

theorem indexArgsConv {i j : Option (Term (d+n))}
    (h : ArgsRel (Conv (program ds)) (indexArgs i) (indexArgs j)) : IndexConv ds i j := by
  cases i <;> cases j <;> cases h
  · trivial
  · assumption

variable {x y : Term (d+n)} {j : Fin d} {xs : Args (d+n)}

theorem Normal.stop (h : Normal (program ds) x) (p : Steps (program ds) x y) : x = y := by
  induction p with
  | nil => rfl
  | snoc _ e ih => cases ih; exact (h e).elim

theorem rigidHead (ok : load ds = true) (miss : lookup (program ds) j = none)
    (e : Conv (program ds) x (applyArgs (head j) xs)) :
    ∃ ys, Steps (program ds) x (applyArgs (head j) ys) := by
  obtain ⟨y,l,r⟩ := e.join (disjoint ok)
  obtain ⟨ys,rfl,_⟩ := steps_spine miss r
  exact ⟨_,l⟩

theorem noMix (ok : load ds = true) (miss : lookup (program ds) j = none)
    (e : Conv (program ds) x (applyArgs (head j) xs))
    (nf : Normal (program ds) x) (safe : Safe (program ds) x) : False := by
  obtain ⟨_,l⟩ := rigidHead ok miss e
  rw [nf.stop l] at safe
  obtain ⟨_,v,_⟩ := safe.view [] (view_args _ _ _)
  rw [miss] at v
  contradiction

end Linea.Core.Mixed.Marked
