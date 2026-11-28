import FairOddGPCRTCycles

/-! SOURCE ONLY. Genuine graph edges of the cyclic coordinate successors.
The successor carries from the last segment position to phase t+1 in
ZMod s, so the wrap in the second coordinate is automatic even for s=1.
No Hamiltonian path is postulated or concluded by these declarations. -/
namespace GillibertFairTraversal.OddGPCRT
open SimpleGraph

def cycleNext {s d : ℕ} (hd : 0 < d) (x : ZMod s × Fin d) : ZMod s × Fin d :=
  if h : x.2.val+1 < d then (x.1,⟨x.2.val+1,h⟩) else (x.1+1,⟨0,hd⟩)

theorem pairCycleEquiv_next_adj (r s : ℕ) (hr : 3 ≤ r) (hs : Odd s)
    (a : ZMod r) (c t : ZMod s) (j : Fin 4) :
    (graph r s).Adj (pairCycleEquiv r s hr hs a c (t,j)).val
      (pairCycleEquiv r s hr hs a c (cycleNext (by decide) (t,j))).val := by
  by_cases hj : j.val+1<4
  · simp only [cycleNext,dif_pos hj]
    rw [pairCycleEquiv_apply,pairCycleEquiv_apply]
    exact pairSegment_consecutive r s hr a (c+2*t) j
  · have hlast : j=(3 : Fin 4) := by apply Fin.ext; have := j.isLt; omega
    subst j
    change (graph r s).Adj (pairCycleEquiv r s hr hs a c (t,(3 : Fin 4))).val
      (pairCycleEquiv r s hr hs a c (t+1,(0 : Fin 4))).val
    rw [pairCycleEquiv_apply,pairCycleEquiv_apply]
    have hphase : c+2*(t+1)=c+2*t+2 := by ring
    simpa [pairCycleVertex,pairSegment,hphase] using
      pairSegment_consecutive r s hr a (c+2*t) (3 : Fin 4)

theorem tripleCycleEquiv_next_adj (r s : ℕ) (hr : 3 ≤ r) (hs : Odd s)
    (c t : ZMod s) (j : Fin 6) :
    (graph r s).Adj (tripleCycleEquiv r s hr hs c (t,j)).val
      (tripleCycleEquiv r s hr hs c (cycleNext (by decide) (t,j))).val := by
  by_cases hj : j.val+1<6
  · simp only [cycleNext,dif_pos hj]
    rw [tripleCycleEquiv_apply,tripleCycleEquiv_apply]
    exact tripleSegment_consecutive r s hr (c+4*t) j
  · have hlast : j=(5 : Fin 6) := by apply Fin.ext; have := j.isLt; omega
    subst j
    change (graph r s).Adj (tripleCycleEquiv r s hr hs c (t,(5 : Fin 6))).val
      (tripleCycleEquiv r s hr hs c (t+1,(0 : Fin 6))).val
    rw [tripleCycleEquiv_apply,tripleCycleEquiv_apply]
    have hphase : c+4*(t+1)=c+4*t+4 := by ring
    simpa [tripleCycleVertex,tripleSegment,hphase] using
      tripleSegment_consecutive r s hr (c+4*t) (5 : Fin 6)

#print axioms pairCycleEquiv_next_adj
#print axioms tripleCycleEquiv_next_adj
end GillibertFairTraversal.OddGPCRT
