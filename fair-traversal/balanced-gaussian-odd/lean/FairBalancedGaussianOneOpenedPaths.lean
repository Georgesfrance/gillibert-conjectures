import FairBalancedGaussianOneCyclicEdges
import FairOddGPCRTLinearEdges

/-! SOURCE ONLY. Actual paths obtained by cutting the actual outer edge. -/
namespace GillibertFairTraversal.BalancedGaussianOne
open SimpleGraph

def openedIndex (d : ℕ) : Fin (cycleSize d) ≃ Fin (cycleSize d) :=
  (OddGPCRT.cutIndex _ (by unfold cycleSize; omega)).trans
    (cyclicStartRotation _ (by unfold cycleSize; omega))

noncomputable def openedVertex (T : ℕ) (hT : 0  <  T) (d : Fin T)
    (i : Fin (cycleSize d.val)) : Bool × ZMod (vertexModulus T) :=
  actualCycleVertex T hT d (openedIndex d.val i)

theorem openedVertex_injective (T : ℕ) (hT : 0  <  T) (d : Fin T) :
    Function.Injective (openedVertex T hT d) :=
  (actualCycleVertex_injective T hT d).comp (openedIndex d.val).injective

theorem rotation_commutes_next (N : ℕ) (hN : 0  <  N) (i : Fin N) :
    cyclicStartRotation N hN (OddGPCRT.cyclicNextIndex hN i)=
      OddGPCRT.cyclicNextIndex hN (cyclicStartRotation N hN i) := rfl

theorem openedVertex_adj (T : ℕ) (hT : 0  <  T) (d : Fin T)
    (i : ℕ) (hi : i+1 < cycleSize d.val) :
    (GeneralizedPetersen.graph (vertexModulus T) (innerParameter T)).Adj
      (openedVertex T hT d ⟨i,by omega⟩) (openedVertex T hT d ⟨i+1,hi⟩) := by
  let G := (GeneralizedPetersen.graph (vertexModulus T) (innerParameter T)).comap
    (fun v : Set.range (cycleVertexAt T hT d) => (v.val.1,v.val.2.val))
  have hcyc (j : Fin (cycleSize d.val)) :
      G.Adj (cycleOrder T hT d j)
        (cycleOrder T hT d (OddGPCRT.cyclicNextIndex (by unfold cycleSize; omega) j)) := by
    rw [cycleOrder,Equiv.trans_apply,Equiv.trans_apply,rotation_commutes_next]
    exact actualCycleVertex_cyclic_adj T hT d _
  have hline (j : ℕ) (hj : j+1 < cycleSize d.val) := hcyc ⟨j,by omega⟩
  have hwrap := hcyc ⟨cycleSize d.val-1,by unfold cycleSize; omega⟩
  have hc := OddGPCRT.cutCycleOrder_consecutive G (by unfold cycleSize; omega)
    (cycleOrder T hT d)
    (by intro j hj; simpa [OddGPCRT.cyclicNextIndex,hj] using hline j hj)
    (by simpa [OddGPCRT.cyclicNextIndex,show ¬(cycleSize d.val-1+1 < cycleSize d.val) by omega]
      using hwrap) i hi
  exact hc

theorem openedVertex_first (T : ℕ) (hT : 0  <  T) (d : Fin T) :
    openedVertex T hT d ⟨0,by unfold cycleSize; omega⟩=
      (false,((startLabel T d.val : ℤ) : ZMod (vertexModulus T))) := by
  change actualCycleVertex T hT d
    (cyclicStartRotation (cycleSize d.val) (by unfold cycleSize; omega)
      (OddGPCRT.cutIndex (cycleSize d.val) (by unfold cycleSize; omega)
        ⟨0,by unfold cycleSize; omega⟩))=_
  rw [OddGPCRT.cutIndex_zero,BalancedGaussian.cyclicStartRotation_zero _ (by unfold cycleSize; omega)]
  exact actualCycleVertex_one T hT d

theorem openedVertex_last (T : ℕ) (hT : 0  <  T) (d : Fin T) :
    openedVertex T hT d ⟨cycleSize d.val-1,by unfold cycleSize; omega⟩=
      (false,((startLabel T d.val+1 : ℤ) : ZMod (vertexModulus T))) := by
  change actualCycleVertex T hT d
    (cyclicStartRotation _ _ (OddGPCRT.cutIndex _ _ ⟨cycleSize d.val-1,_⟩))=_
  rw [OddGPCRT.cutIndex_last _ (by unfold cycleSize; omega),
    BalancedGaussian.cyclicStartRotation_one _ (by unfold cycleSize; omega)]
  exact actualCycleVertex_two T hT d

theorem openedIndex_val (d : ℕ) (i : Fin (cycleSize d)) :
    (openedIndex d i).val =
      if i.val = 0 then 1 else if i.val = 1 then 0 else cycleSize d-i.val+1 := by
  have hN : 8 <= cycleSize d := by unfold cycleSize; omega
  have hi := i.isLt
  change (OddGPCRT.cyclicNextIndex _ (OddGPCRT.cutIndexFun _ _ i)).val = _
  by_cases h0 : i.val = 0
  · simp [OddGPCRT.cutIndexFun,OddGPCRT.cyclicNextIndex,h0,
      show 1 < cycleSize d by omega]
  · by_cases h1 : i.val = 1
    · simp [OddGPCRT.cutIndexFun,OddGPCRT.cyclicNextIndex,h0,h1,
        show ¬ (cycleSize d-1+1 < cycleSize d) by omega]
    · have hlt : cycleSize d-i.val+1 < cycleSize d := by omega
      simp [OddGPCRT.cutIndexFun,OddGPCRT.cyclicNextIndex,h0,h1,hlt]

theorem opened_spoke_edge_survives (d : ℕ) (i : ℕ) (hi : i+1 < cycleSize d)
    (hcut : i = 0 ∨ 2 <= i) :
    ∃ j : ℕ,∃ hj : j+1 < cycleSize d,
      openedIndex d ⟨j,by omega⟩=⟨i+1,hi⟩ ∧
      openedIndex d ⟨j+1,hj⟩=⟨i,by omega⟩ := by
  rcases hcut with rfl | hcut
  · refine ⟨0,by unfold cycleSize; omega,?_,?_⟩ <;>
      apply Fin.ext <;> rw [openedIndex_val] <;> simp
  · refine ⟨cycleSize d-i,by omega,?_,?_⟩
    · apply Fin.ext
      rw [openedIndex_val]
      change (if cycleSize d-i = 0 then 1 else
        if cycleSize d-i = 1 then 0 else cycleSize d-(cycleSize d-i)+1) = i+1
      rw [if_neg (by omega),if_neg (by omega)]
      omega
    · apply Fin.ext
      rw [openedIndex_val]
      change (if cycleSize d-i+1 = 0 then 1 else
        if cycleSize d-i+1 = 1 then 0 else cycleSize d-(cycleSize d-i+1)+1) = i
      rw [if_neg (by omega),if_neg (by omega)]
      omega

#print axioms openedVertex_adj
#print axioms openedVertex_first
#print axioms openedVertex_last
#print axioms opened_spoke_edge_survives
end GillibertFairTraversal.BalancedGaussianOne
