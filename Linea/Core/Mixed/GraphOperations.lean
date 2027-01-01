import Linea.Core.Mixed.GraphFix
import Linea.Core.Mixed.Reach
import Linea.Core.Mixed.MapGraph

/-! Continuous operations for a loaded mixed table. A receiver contains
the packed method results and a constant function returning the same
pack with reflexivity. Selection reads only the pack. The intro uses
the actual compiled arms, including their recursive references to the
intro slot. A simultaneous graph fixed point supplies these references.
Only the family and receiver codes are external inputs. -/
namespace Linea.Core.Mixed.Graph
open Semantics Domain Operations
variable {d n : Nat}

def store (w : D) : D := pair w (lam fun _ => pair w (atom .refl))

theorem store_cont {f : D → D} (h : Cont f) : Cont (fun x => store (f x)) :=
  .mk _ h (.abs fun _ => .mk _ h (.cst _))

def observer (B : Receiver d) (j : Nat) : D :=
  discard (observerGrades B).length (lam fun w => project j (L w))

def roll (B : Receiver d) : D :=
  discard (observerGrades B).length (bundle B.methods.length store)

/-- The newest locals are the producer arguments in reverse order.
The compiler skips the observer locals. Fill those slots with a
constant so no observer arguments enter the stored response. -/
def environment (a : Arm d) (world args : D) : Val (d+a.arity) :=
  Slot.split (fun i => if i.val < a.grades.length then
      project (a.grades.length-1-i.val) args else atom (.u 0))
    (fun j => project j.val world)

def response (p : Program d) (m i : Fin d) (world args : D) : D :=
  match (Mixed.lookup p m).bind (fun r => select r i) with
  | none => emp
  | some a => den a.body (environment a world args)

def results (p : Program d) (B : Receiver d) (i : Intro d) (world args : D) : D :=
  store (pack (B.methods.map fun m => response p m.key.level i.key.level world args))

def introduce (p : Program d) (B : Receiver d) (i : Intro d) (world : D) : D :=
  bundle (introGrades B).length (results p B i world)

variable {w y : D → D}

theorem response_cont (p : Program d) (m i : Fin d) (hw : Cont w) (hy : Cont y) :
    Cont (fun x => response p m i (w x) (y x)) := by
  unfold response
  split
  · exact .cst _
  · apply Operations.cont
    intro j
    cases j using Slot.cases (d := d) with
    | g k =>
      simp only [environment, Slot.split_decl]
      exact project_cont _ hw
    | l k =>
      simp only [environment, Slot.split_loc]
      split
      · exact project_cont _ hy
      · exact .cst _

theorem results_cont (p : Program d) (B : Receiver d) (i : Intro d)
    (hw : Cont w) (hy : Cont y) :
    Cont (fun x => results p B i (w x) (y x)) :=
  store_cont (pack_cont B.methods fun _ _ => response_cont _ _ _ hw hy)

theorem introduce_cont (p : Program d) (B : Receiver d) (i : Intro d) (hw : Cont w) :
    Cont (fun x => introduce p B i (w x)) :=
  bundleCont _ fun _ => results_cont p B i hw (.cst _)

abbrev Op (d : Nat) := Val d → D → D

def block (p : Program d) : Block d → List (Nat × Op d)
  | .data a =>
    (a.family.key.level.val, fun (codes : Val d) (_ : D) => codes a.family.key.level) ::
      (a.family.ctors.map (fun c => (c.key.level.val, fun (_ : Val d) (_ : D) => ctor a.family c)) ++
       a.family.rules.map (fun r => (r.key.level.val, fun (_ : Val d) (_ : D) => elim r.owner)))
  | .codata B =>
    (B.key.level.val, fun (codes : Val d) (_ : D) => codes B.key.level) ::
      (B.methods.zipIdx.map (fun m => (m.1.key.level.val, fun (_ : Val d) (_ : D) => observer B m.2)) ++
       (B.roll.level.val, fun (_ : Val d) (_ : D) => roll B) ::
       B.intros.map (fun i => (i.key.level.val, fun (_ : Val d) => introduce p B i)))

def slots (ds : Library d) := ds.flatMap (block (program ds))

def update (ds : Library d) (codes : Val d) (world : D) : D :=
  pack ((slots ds).map fun a => a.2 codes world)

def globals (ds : Library d) (codes : Val d) (i : Fin d) : D :=
  project i.val (limit (update ds codes))

def Pinned (ds : Library d) (codes : Val d) (e : Val (d+n)) : Prop :=
  ∀ i, e (Slot.decl i) = globals ds codes i

theorem update_cont (ds : Library d) {c : D → Val d} (hc : Vary c) (hw : Cont w) :
    Cont (fun x => update ds (c x) (w x)) := by
  apply pack_cont
  intro a ha
  obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp ha
  cases b with
  | data s =>
    rw [block,List.mem_cons,List.mem_append] at hb
    rcases hb with rfl | h | h
    · exact hc _
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
      exact .cst _
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
      exact .cst _
  | codata B =>
    rw [block,List.mem_cons,List.mem_append,List.mem_cons] at hb
    rcases hb with rfl | h | rfl | h
    · exact hc _
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
      exact .cst _
    · exact .cst _
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact introduce_cont _ _ _ hw

theorem globals_cont (ds : Library d) {c : D → Val d} (hc : Vary c) :
    Vary (fun x => globals ds (c x)) :=
  fun i => project_cont i.val (limit_cont (fun h => update_cont ds hc h))

variable {ds : Library d} {codes : Val d} {e : Val (d+n)}

theorem levels (ok : load ds = true) : (slots ds).map Prod.fst = List.range d := by
  have keys (b : Block d) : (block (program ds) b).map Prod.fst =
      b.roles.map (fun x => x.1.level.val) := by
    cases b with
    | data => simp only [block,Block.roles,List.map_cons,List.map_append,List.map_map]; rfl
    | codata B =>
      have ms := congrArg (List.map (fun m => m.key.level.val)) (List.zipIdx_map_fst 0 B.methods)
      simp only [List.map_map, Function.comp_def] at ms
      simp only [block,Block.roles,List.map_cons,List.map_append,List.map_map,Function.comp_def,ms]
  rw [← role_levels (ordered ok)]
  simp only [slots,roles,List.map_flatMap,keys]

theorem global_eq (ok : load ds = true) {i : Fin d} {op : Op d}
    (mem : (i.val,op) ∈ slots ds) :
    globals ds codes i = op codes (limit (update ds codes)) := by
  obtain ⟨k,hk,eq⟩ := List.mem_iff_getElem.mp mem
  have key := congrArg (fun xs => xs[k]?) (levels ok)
  have len := congrArg List.length (levels ok)
  simp only [List.length_map,List.length_range] at len
  simp only [List.getElem?_map,List.getElem?_eq_getElem hk,eq,Option.map_some] at key
  rw [List.getElem?_eq_getElem (by simpa [len] using hk),List.getElem_range] at key
  have fixed := unfold_limit (f := update ds codes) (update_cont ds (Vary.cst codes) .id)
  refine (congrArg (project i.val) fixed).trans (project_pack ?_)
  rw [show i.val = k from Option.some.inj key, List.getElem?_map,
    List.getElem?_eq_getElem hk,eq]
  rfl

theorem get_family (ok : load ds = true) {a : Instance d} (ha : Block.data a ∈ ds) :
    globals ds codes a.family.key.level = codes a.family.key.level :=
  global_eq (op := fun c _ => c a.family.key.level) ok
    (List.mem_flatMap.mpr ⟨_,ha,List.mem_cons_self⟩)

theorem get_receiver (ok : load ds = true) {B : Receiver d} (hb : Block.codata B ∈ ds) :
    globals ds codes B.key.level = codes B.key.level :=
  global_eq (op := fun c _ => c B.key.level) ok
    (List.mem_flatMap.mpr ⟨_,hb,List.mem_cons_self⟩)

theorem Pinned.data (pin : Pinned ds codes e) (ok : load ds = true) :
    MapGraph.Pin (catalog ds) e := by
  intro a ha
  obtain ⟨b,hb,h⟩ := List.mem_filterMap.mp ha
  cases b with
  | codata => contradiction
  | data b =>
    cases h
    constructor
    · intro c hc
      refine (pin _).trans (global_eq (op := fun _ _ => ctor a.family c) ok ?_)
      exact List.mem_flatMap.mpr ⟨_,hb,List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_map.mpr ⟨c,hc,rfl⟩))⟩
    · intro r hr
      refine (pin _).trans (global_eq (op := fun _ _ => elim r.owner) ok ?_)
      exact List.mem_flatMap.mpr ⟨_,hb,List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_map.mpr ⟨r,hr,rfl⟩))⟩

variable {B : Receiver d}
  {m : Method d B.index.isSome (depth B.arity B.index.isSome) × Nat} {i : Intro d}

theorem get_observer (ok : load ds = true) (hb : Block.codata B ∈ ds)
    (hm : m ∈ B.methods.zipIdx) :
    globals ds codes m.1.key.level = observer B m.2 :=
  global_eq (op := fun _ _ => observer B m.2) ok (List.mem_flatMap.mpr
    ⟨_,hb,List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨m,hm,rfl⟩))⟩)

theorem get_roll (ok : load ds = true) (hb : Block.codata B ∈ ds) :
    globals ds codes B.roll.level = roll B :=
  global_eq (op := fun _ _ => roll B) ok (List.mem_flatMap.mpr
    ⟨_,hb,List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)⟩)

theorem get_intro (ok : load ds = true) (hb : Block.codata B ∈ ds) (hi : i ∈ B.intros) :
    globals ds codes i.key.level =
      introduce (program ds) B i (limit (update ds codes)) :=
  global_eq (op := fun _ => introduce (program ds) B i) ok (List.mem_flatMap.mpr
    ⟨_,hb,List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,hi,rfl⟩)))⟩)

end Linea.Core.Mixed.Graph
