import FairOddGPCRTGraph
import Mathlib.Data.List.ChainOfFn

/-! SOURCE ONLY. Explicit real segment vertices and all consecutive
adjacencies, before any cycle concatenation or Hamilton-path claim.
The +2 and +4 phase advances are exact coordinate identities. -/
namespace GillibertFairTraversal.OddGPCRT
open SimpleGraph

def pairSegment {r s : ℕ} (a : ZMod r) (y : ZMod s) : Fin 5 → Vertex r s :=
  ![(false,(a,y)),(false,(a+1,y+1)),(true,(a+1,y+1)),
    (true,(a,y+2)),(false,(a,y+2))]

def tripleSegment (r s : ℕ) (y : ZMod s) : Fin 7 → Vertex r s :=
  ![(false,(0,y)),(false,(1,y+1)),(true,(1,y+1)),
    (true,(0,y+2)),(true,(-1,y+3)),(false,(-1,y+3)),(false,(0,y+4))]

theorem add_one_twice {s : ℕ} (y : ZMod s) : y+1+1=y+2 := by ring
theorem add_two_one {s : ℕ} (y : ZMod s) : y+2+1=y+3 := by ring
theorem add_three_one {s : ℕ} (y : ZMod s) : y+3+1=y+4 := by ring

@[simp] theorem pairSegment_start {r s : ℕ} (a : ZMod r) (y : ZMod s) :
    pairSegment a y 0=(false,(a,y)) := rfl

@[simp] theorem pairSegment_end {r s : ℕ} (a : ZMod r) (y : ZMod s) :
    pairSegment a y 4=(false,(a,y+2)) := rfl

@[simp] theorem tripleSegment_start (r s : ℕ) (y : ZMod s) :
    tripleSegment r s y 0=(false,(0,y)) := rfl

@[simp] theorem tripleSegment_end (r s : ℕ) (y : ZMod s) :
    tripleSegment r s y 6=(false,(0,y+4)) := rfl

theorem pairSegment_consecutive (r s : ℕ) (hr : 3 ≤ r)
    (a : ZMod r) (y : ZMod s) (j : Fin 4) :
    (graph r s).Adj (pairSegment a y ⟨j.val,by omega⟩)
      (pairSegment a y ⟨j.val+1,by omega⟩) := by
  fin_cases j
  · simpa [pairSegment] using outer_forward_adj r s hr a y
  · simpa [pairSegment] using spoke_adj r s (a+1) (y+1)
  · simpa [pairSegment,add_one_twice] using inner_backward_adj r s hr (a+1) (y+1)
  · simpa [pairSegment] using (spoke_adj r s a (y+2)).symm

theorem tripleSegment_consecutive (r s : ℕ) (hr : 3 ≤ r)
    (y : ZMod s) (j : Fin 6) :
    (graph r s).Adj (tripleSegment r s y ⟨j.val,by omega⟩)
      (tripleSegment r s y ⟨j.val+1,by omega⟩) := by
  fin_cases j
  · simpa [tripleSegment] using outer_forward_adj r s hr 0 y
  · simpa [tripleSegment] using spoke_adj r s 1 (y+1)
  · simpa [tripleSegment,add_one_twice] using inner_backward_adj r s hr 1 (y+1)
  · simpa [tripleSegment,add_two_one] using inner_backward_adj r s hr 0 (y+2)
  · simpa [tripleSegment] using (spoke_adj r s (-1) (y+3)).symm
  · simpa [tripleSegment,add_three_one] using outer_forward_adj r s hr (-1) (y+3)

theorem pairSegment_concat {r s : ℕ} (a : ZMod r) (y : ZMod s) :
    pairSegment a y 4=pairSegment a (y+2) 0 := rfl

theorem tripleSegment_concat (r s : ℕ) (y : ZMod s) :
    tripleSegment r s y 6=tripleSegment r s (y+4) 0 := rfl

theorem pairSegment_isChain (r s : ℕ) (hr : 3 ≤ r)
    (a : ZMod r) (y : ZMod s) :
    (List.ofFn (pairSegment a y)).IsChain (graph r s).Adj := by
  apply List.isChain_ofFn.mpr
  intro j hj
  exact pairSegment_consecutive r s hr a y ⟨j,by omega⟩

theorem tripleSegment_isChain (r s : ℕ) (hr : 3 ≤ r) (y : ZMod s) :
    (List.ofFn (tripleSegment r s y)).IsChain (graph r s).Adj := by
  apply List.isChain_ofFn.mpr
  intro j hj
  exact tripleSegment_consecutive r s hr y ⟨j,by omega⟩

def pairCycleVertex {r s : ℕ} (a : ZMod r) (y t : ZMod s) (j : Fin 4) : Vertex r s :=
  pairSegment a (y+2*t) ⟨j.val,by omega⟩

def tripleCycleVertex (r s : ℕ) (y t : ZMod s) (j : Fin 6) : Vertex r s :=
  tripleSegment r s (y+4*t) ⟨j.val,by omega⟩

theorem pairCycleVertex_phase_join {r s : ℕ} (a : ZMod r) (y t : ZMod s) :
    pairSegment a (y+2*t) 4=pairSegment a (y+2*(t+1)) 0 := by
  simp only [pairSegment_start,pairSegment_end]
  congr 2
  ring

theorem tripleCycleVertex_phase_join (r s : ℕ) (y t : ZMod s) :
    tripleSegment r s (y+4*t) 6=tripleSegment r s (y+4*(t+1)) 0 := by
  simp only [tripleSegment_start,tripleSegment_end]
  congr 2
  ring

#print axioms pairSegment_consecutive
#print axioms tripleSegment_consecutive
#print axioms pairSegment_isChain
#print axioms tripleSegment_isChain
#print axioms pairCycleVertex_phase_join
#print axioms tripleCycleVertex_phase_join
end GillibertFairTraversal.OddGPCRT
