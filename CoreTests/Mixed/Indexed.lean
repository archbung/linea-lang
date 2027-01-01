import Linea.Core.Mixed.Validation

/-! In `table`, the caller selects a response at Ask. A reply under
Read selects the next receiver at I. The two indices have distinct
types even though all four earlier families are finite and small. -/
namespace Linea.Core.Mixed.IndexedTests

def key (j : Fin 23) : Key 23 := ⟨100 + j.val, j⟩

private def finiteType (head : Fin 23) (ctors : List (Fin 23)) (elim : Fin 23) : Block 23 :=
  .data ⟨⟨head.val, []⟩, ⟨key head, 0, .nil, none, 0,
    ctors.map (fun j => ⟨key j, .result .none⟩), key elim, .one, []⟩⟩

def indexKey := key 0
def askKey := key 4
def answerKey := key 8
def doneKey := key 12

def nextType : Term (23+0) :=
  .pi .zero indexKey.term (.pi .zero answerKey.term (indexKey.term (n := 2)))

def responseId : InstanceId := ⟨15, [0]⟩

-- Under the reply binder the locals are nextIndex, i, X, a.
def successor : Term (23+4) := .app .zero (.app .zero (.var 3) (.var 2)) (.var 0)

def response (j : Term (23+4)) : Family 23 where
  key := key 15
  arity := 3
  params := .snoc (.snoc (.snoc .nil nextType) indexKey.term)
    (.pi .zero indexKey.term (.univ 0))
  index := some askKey.term
  universeLevel := 0
  ctors := [
    ⟨key 16, .field .one doneKey.term (.result (.atTerm (key 5).term))⟩,
    ⟨key 17, .field .one (.pi .one answerKey.term (.app .zero (.var 1) j))
      (.result (.atTerm (key 6).term))⟩]
  elim := key 18

-- The request sees nextIndex and i. Its result sees m as well.
def ask (m : Term (23+3)) : Method 23 true 2 :=
  ⟨key 20, .one, .request .one askKey.term (.layer
    ⟨responseId, 0, 2, [.var 2, .var 1], some m⟩)⟩

def receiver (m : Term (23+3)) : Receiver 23 where
  id := ⟨19, []⟩
  key := key 19
  arity := 1
  params := .snoc .nil nextType
  index := some indexKey.term
  level := 0
  methods := [ask m]
  roll := key 21
  intros := [⟨key 22, 0⟩]

def declarations (j : Term (23+4)) (m : Term (23+3)) : Library 23 :=
  [finiteType 0 [1, 2] 3, finiteType 4 [5, 6] 7, finiteType 8 [9, 10] 11,
   finiteType 12 [13] 14, .data ⟨responseId, response j⟩, .codata (receiver m)]

def table := declarations successor (.var 0)

#guard Mixed.admit table
-- Substituting i for m or using Next as a successor crosses the two sorts.
#guard !load (declarations successor (.var 1))
#guard !load (declarations (key 6).term (.var 0))

-- The receiver binder separates i from m in the generated observer.
def expectedAsk : Term 23 :=
  .pi .zero nextType (.pi .zero indexKey.term
    (.pi .one (.app .zero (.app .zero ((key 19).term (n := 2)) (.var 1)) (.var 0))
      (.pi .one (askKey.term (n := 3)) (Dispatch.applyArgs ((key 15).term (n := 4))
        [(.zero, .var 3), (.zero, .var 2), (.zero, .app .zero ((key 19).term (n := 4)) (.var 3)),
         (.zero, .var 0)]))))

#guard observerType (catalog table) (receiver (.var 0)) (ask (.var 0)) == expectedAsk

-- The transition binds its own i before its seed and request. The
-- initial index follows the transition and feeds both S and R.
def expectedIntro : Term 23 :=
  let transition : Term (23+2) :=
    .pi .zero indexKey.term (.pi .one (.app .zero (.var 1) (.var 0))
      (.pi .one (askKey.term (n := 4)) (Dispatch.applyArgs ((key 15).term (n := 5))
        [(.zero, .var 4), (.zero, .var 2), (.zero, .var 3), (.zero, .var 0)])))
  .pi .zero nextType (.pi .zero (.pi .zero indexKey.term (.univ 0))
    (.pi .many transition (.pi .zero (indexKey.term (n := 3))
      (.pi .one (.app .zero (.var 2) (.var 0))
        (.app .zero (.app .zero ((key 19).term (n := 5)) (.var 4)) (.var 1))))))

#guard introType (catalog table) (receiver (.var 0)) ⟨key 22, 0⟩ == expectedIntro

end Linea.Core.Mixed.IndexedTests
