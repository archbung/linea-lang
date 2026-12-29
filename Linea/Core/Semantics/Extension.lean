import Linea.Core.Semantics.Declarations

namespace Linea.Core.Semantics

/-! Coherence under insertion of new declaration levels.
The old values, including their graph function tokens, agree on the nose. -/
namespace GraphExtend
open Operations GraphBuild GraphCode GraphStable Meaning
open Domain (D Val push lam app)

variable {d e n : Nat} {b : Bool} (h : d ≤ e)

def restrict (v : Val (e+n)) : Val (d+n) := fun i => v (Ren.extend h i)

theorem more (v : Val (e+n)) (x : D) :
    restrict (n := n+1) h (push v x) = push (restrict h v) x := by
  funext i
  unfold restrict
  rw [← Ren.lift_extend]
  cases i using Fin.cases <;> rfl

theorem term (t : Term (d+n)) (v : Val (e+n)) :
    den (t.grow h) v = den t (restrict h v) := Operations.rename _ _ _

theorem indexGrow (j : Index d b n) (v : Val (e+n)) :
    index (j.grow h) v = index j (restrict h v) := by
  cases j with
  | none => rfl
  | atTerm t => exact term h t v

theorem telescopeGrow (fs : Fields d b n) (v : Val (e+n)) (C : D → D) (k i s : D) :
    telescope C k i (fs.grow h) v s = telescope C k i fs (restrict h v) s := by
  induction fs generalizing s with
  | result j =>
    rw [Fields.grow, telescope, telescope, indexGrow]
  | field _ a fs ih =>
    rw [Fields.grow, telescope, telescope, term]
    apply congrArg (sigma _)
    funext x
    rw [ih,more]
  | child _ j fs ih =>
    rw [Fields.grow, telescope, telescope, indexGrow]
    apply congrArg (sigma _)
    funext x
    rw [ih,more]

theorem layerGrow (cs : List (Constructor d b n)) (v : Val (e+n)) (C : D → D) (k i : D) :
    layer C k i v (cs.map (Constructor.grow h)) = layer C k i (restrict h v) cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons,layer,layer,ih]
    apply congrArg (sigma _)
    funext t
    rw [Constructor.grow,telescopeGrow]

theorem codeGrow (cs : List (Constructor d b n)) (v : Val (e+n)) (i : D) :
    code (cs.map (Constructor.grow h)) v i = code cs (restrict h v) i := by
  unfold code
  apply congrArg (fun r => sized r _ i)
  unfold payload
  apply congrArg Domain.fixD
  funext r
  apply congrArg lam
  funext k
  apply congrArg lam
  exact funext fun j => layerGrow h cs v _ _ j

theorem bindGrow (ps : Parameters d n) (v : Val e) (f : Val (e+n) → D)
    (g : Val (d+n) → D) (eq : ∀ u, f u = g (restrict h u)) :
    GraphBuild.bind (ps.grow h) f v = GraphBuild.bind ps g (restrict (n := 0) h v) := by
  induction ps with
  | nil => exact eq v
  | snoc ps _ ih =>
    rw [Parameters.grow,GraphBuild.bind,GraphBuild.bind]
    apply ih
    intro u
    apply congrArg lam
    funext x
    rw [eq,more]

theorem forkGrow (ps : Parameters d n) (cs : List (Constructor d b n)) (v : Val e) :
    GraphBuild.bind (ps.grow h) (fork (cs.map (Constructor.grow h))) v =
      GraphBuild.bind ps (fork cs) (restrict (n := 0) h v) := by
  apply bindGrow
  intro u
  unfold fork
  split
  · exact congrArg lam (funext (codeGrow h cs u))
  · exact codeGrow h cs u _

theorem interpGrow (F : Family d) (v : Val e) :
    interp (F.grow h) v = interp F (restrict (n := 0) h v) := by
  cases F with
  | mk _ _ p i _ cs _ _ _ => cases i <;> exact forkGrow h p cs v

theorem countGrow (fs : Fields d b n) (p s : D) :
    count (fs.grow h) p s = count fs p s := by
  induction fs generalizing p s <;> simp_all only [Fields.grow,count]

theorem makeGrow (fs : Fields d b n) (j : Nat) : make (fs.grow h) j = make fs j := by
  funext p
  rw [make,make,countGrow]

theorem posGrow (cs : List (Constructor d b n)) (i : Nat) :
    (cs.map (Constructor.grow h)).findIdx (fun a => a.key.level.val == i) =
      cs.findIdx (fun a => a.key.level.val == i) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons,List.findIdx_cons,Constructor.grow,Key.grow,Fin.val_castLE,ih]

theorem ctorGrow (F : Family d) {c : F.Ctor} (mc : c ∈ F.ctors) :
    ∃ u ∈ (F.grow h).ctors, u.key = c.key.grow h ∧ ctor (F.grow h) u = ctor F c := by
  cases F with
  | mk _ _ p i _ cs _ _ _ =>
    cases i <;> refine ⟨c.grow h,List.mem_map_of_mem mc,rfl,?_⟩ <;>
      simp only [Family.grow,ctor,pos,Constructor.grow,Key.grow,Fin.val_castLE,Dispatch.grow_grades,
        makeGrow,posGrow] <;> rfl

theorem invokeGrow (fs : Fields d b n) (r f p : D) :
    invoke r (fs.grow h) f p = invoke r fs f p := by
  induction fs generalizing f p <;> simp_all only [Fields.grow,invoke]

theorem chooseGrow (cs : List (Constructor d b n)) (r ms w : D) :
    choose r (cs.map (Constructor.grow h)) ms w = choose r cs ms w := by
  induction cs generalizing ms w with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons,choose,Constructor.grow,invokeGrow,ih]

theorem elimGrow (F : Family d) : elim (F.grow h) = elim F := by
  cases F with
  | mk _ _ p i _ cs _ _ _ =>
    cases i <;> simp only [Family.grow,elim,recG,List.length_map,chooseGrow] <;> rfl

variable {ds : Library d} {es : Library e}
  (ok : ds.load = true) (ext : (ds.grow h ++ es).load = true)

include ok ext in
theorem worldGrow {A : Family d → D} {B : Family e → D}
    (eq : ∀ F ∈ ds, B (F.grow h) = A F) :
    restrict (n := 0) h (world (ds.grow h ++ es) B) = world ds A := by
  funext i
  obtain ⟨k,T,mem,rfl⟩ := Library.covers ok i
  rw [restrict,Ren.extend,Slot.split_decl,Meaning.pin (codes := B),Meaning.pin (codes := A)]
  obtain ⟨F,m,row⟩ := List.mem_flatMap.mp mem
  have mg : F.grow h ∈ ds.grow h ++ es := List.mem_append_left _ (List.mem_map_of_mem m)
  rw [Family.entries,List.mem_append,List.mem_cons] at row
  rcases row with (u|row)|row
  · cases u
    have key : F.key.level.castLE h = (F.grow h).key.level := by
      cases F with | mk _ _ _ i _ _ _ _ _ => cases i <;> rfl
    rw [key,getType ext mg,getType ok m,eq F m]
  · obtain ⟨c,mc,u⟩ := List.mem_map.mp row
    cases u
    obtain ⟨c',mc',key,val⟩ := ctorGrow h F mc
    change globals _ _ (c.key.grow h).level = _
    rw [← key,getCtor ext mg mc',getCtor ok m mc,val]
  · obtain ⟨r,mr,u⟩ := List.mem_map.mp row
    cases u
    have mr' : r.grow h ∈ (F.grow h).rules := by
      rw [Family.grow_rules]
      exact List.mem_map_of_mem mr
    change globals _ _ (r.grow h).key.level = _
    rw [getElim ext mg mr',getElim ok m mr]
    exact elimGrow h r.owner

include ok ext in
theorem approxGrow (k : Nat) (F : Family d) :
    approx (ds.grow h ++ es) k (F.grow h) = approx ds k F := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih =>
    rw [approx,approx,interpGrow,worldGrow h ok ext (fun F _ => ih F)]

include h in
theorem later (ok : ds.admit = true) {F : Family d} (m : F ∈ ds) :
    approx ds e F = codes ds F := by
  induction h with
  | refl => rfl
  | @step k hk ih =>
    exact (fixedBelow ok k m (Nat.lt_of_lt_of_le F.key.level.isLt hk)).symm.trans ih

theorem coherent (a : ds.admit = true) (b : (ds.grow h ++ es).admit = true) :
    restrict (n := 0) h (GraphReal.vals (ds.grow h ++ es)) = GraphReal.vals ds := by
  apply worldGrow h (Library.loaded a) (Library.loaded b)
  intro F m
  exact (approxGrow h (Library.loaded a) (Library.loaded b) e F).trans (later h a m)

theorem openTerm (a : ds.admit = true) (b : (ds.grow h ++ es).admit = true)
    (t : Term (d+n)) (u : Val n) :
    den (t.grow h) (Slot.split u (globals (ds.grow h ++ es) (codes (ds.grow h ++ es)))) =
    den t (Slot.split u (globals ds (codes ds))) := by
  rw [term]
  apply congrArg (den t)
  funext i
  cases i using Slot.cases (d := d) (n := n) with
  | l j => rw [restrict,Ren.extend,Slot.split_loc,Slot.split_loc,Slot.split_loc]
  | g j =>
    rw [restrict,Ren.extend,Slot.split_decl,Slot.split_decl,Slot.split_decl]
    have eq := congrFun (coherent h a b) (Slot.decl (n := 0) j)
    rw [restrict,Ren.extend,Slot.split_decl,GraphReal.pinned,GraphReal.pinned] at eq
    exact eq

theorem realizedExtension (a : ds.admit = true) (b : (ds.grow h ++ es).admit = true) :
    Real (ds.grow h ++ es).types (GraphReal.vals (ds.grow h ++ es)) ∧
    Real ds.types (restrict (n := 0) h (GraphReal.vals (ds.grow h ++ es))) := by
  rw [coherent h a b]
  exact ⟨GraphReal.real b, GraphReal.real a⟩

end GraphExtend

end Linea.Core.Semantics
