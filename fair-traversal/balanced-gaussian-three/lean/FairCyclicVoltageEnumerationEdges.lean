import FairCyclicVoltageEnumerationWalk
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal

namespace GillibertFairTraversal.CyclicVoltage
open SimpleGraph

/- Source under development: actual edge membership of enumerationWalk,
not a supplied incidence or coverage hypothesis. -/
theorem enumerationWalk_length_add_one {W : Type*} [DecidableEq W]
    (K : SimpleGraph W) {N : ℕ} (hN : 0 < N) (e : Fin N ≃ W)
    (hadj : ∀ (i : ℕ) (hi : i+1 < N),
      K.Adj (e ⟨i,by omega⟩) (e ⟨i+1,hi⟩)) :
    (enumerationWalk K hN e hadj).2.2.length+1=N := by
  have h := congrArg List.length (enumerationWalk_support K hN e hadj)
  simpa only [Walk.length_support,List.length_ofFn] using h

theorem enumerationWalk_getVert {W : Type*} [DecidableEq W]
    (K : SimpleGraph W) {N : ℕ} (hN : 0 < N) (e : Fin N ≃ W)
    (hadj : ∀ (i : ℕ) (hi : i+1 < N),
      K.Adj (e ⟨i,by omega⟩) (e ⟨i+1,hi⟩)) (i : Fin N) :
    (enumerationWalk K hN e hadj).2.2.getVert i.val=e i := by
  have hlen := enumerationWalk_length_add_one K hN e hadj
  rw [Walk.getVert_eq_support_getElem _ (by omega)]
  simp only [enumerationWalk_support,List.getElem_ofFn]

theorem enumerationWalk_mk_mem_edges_iff {W : Type*} [DecidableEq W]
    (K : SimpleGraph W) {N : ℕ} (hN : 0 < N) (e : Fin N ≃ W)
    (hadj : ∀ (i : ℕ) (hi : i+1 < N),
      K.Adj (e ⟨i,by omega⟩) (e ⟨i+1,hi⟩)) (x y : W) :
    s(x,y) ∈ (enumerationWalk K hN e hadj).2.2.edges ↔
      ∃ (i : ℕ) (hi : i+1 < N),
        s(e ⟨i,by omega⟩,e ⟨i+1,hi⟩)=s(x,y) := by
  have hlen := enumerationWalk_length_add_one K hN e hadj
  rw [Walk.mk_mem_edges_iff_exists]
  constructor
  · rintro ⟨i,hi,he⟩
    have hn : i+1 < N := by omega
    refine ⟨i,hn,?_⟩
    simpa only [enumerationWalk_getVert K hN e hadj ⟨i,by omega⟩,
      enumerationWalk_getVert K hN e hadj ⟨i+1,hn⟩] using he
  · rintro ⟨i,hi,he⟩
    have hw : i < (enumerationWalk K hN e hadj).2.2.length := by omega
    refine ⟨i,hw,?_⟩
    simpa only [enumerationWalk_getVert K hN e hadj ⟨i,by omega⟩,
      enumerationWalk_getVert K hN e hadj ⟨i+1,hi⟩] using he

#print axioms enumerationWalk_length_add_one
#print axioms enumerationWalk_getVert
#print axioms enumerationWalk_mk_mem_edges_iff
end GillibertFairTraversal.CyclicVoltage
