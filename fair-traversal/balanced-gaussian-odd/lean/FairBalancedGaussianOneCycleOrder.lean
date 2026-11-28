import FairBalancedGaussianOneCycleWords
import FairBalancedGaussianCycleOrder

/-! SOURCE ONLY, K=4T+1. Actual A, B, negative-A and negative-B orders use the NEW
lengths2d+2 and2d+1; generic rotation/cut helpers are reused. -/
namespace GillibertFairTraversal.BalancedGaussianOne

abbrev boolOrder := BalancedGaussian.boolOrder
abbrev cyclicStartRotation := BalancedGaussian.cyclicStartRotation

def localTagOrder (d : ℕ) : Fin (4*d+3) ≃ LocalPairIndex d :=
  (finCongr (by omega : 4*d+3=(2*d+2)+(2*d+1))).trans
    (finSumFinEquiv.symm.trans
      (Equiv.sumCongr (Equiv.refl (Fin (2*d+2))) Fin.revPerm))

def localPairOrder (d : ℕ) : Fin ((4*d+3)*2) ≃ LocalPairIndex d × Bool :=
  (finCongr (by omega : (4*d+3)*2=2*(4*d+3))).trans
    (finProdFinEquiv.symm.trans
      ((Equiv.prodCongr boolOrder (localTagOrder d)).trans (Equiv.prodComm _ _)))

def cycleSize (d : ℕ) : ℕ := ((4*d+3)*2)*4

def cycleIndexOrder (d : ℕ) :
    Fin (cycleSize d) ≃ (LocalPairIndex d × Bool) × Fin 4 :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (localPairOrder d) (Equiv.refl _))

noncomputable def cycleVertexAt (T : ℕ) (hT : 0 < T) (d : Fin T)
    (i : Fin (cycleSize d.val)) : Bool × {z : ZMod (vertexModulus T) // z≠0} :=
  cycleVertexChart T hT d (cycleIndexOrder d.val i)

theorem cycleVertexAt_injective (T : ℕ) (hT : 0 < T) (d : Fin T) :
    Function.Injective (cycleVertexAt T hT d) :=
  (cycleVertexChart_injective T hT d).comp (cycleIndexOrder d.val).injective

noncomputable def cycleRangeEquiv (T : ℕ) (hT : 0 < T) (d : Fin T) :
    Fin (cycleSize d.val) ≃ Set.range (cycleVertexAt T hT d) :=
  Equiv.ofInjective (cycleVertexAt T hT d) (cycleVertexAt_injective T hT d)

noncomputable def cycleOrder (T : ℕ) (hT : 0 < T) (d : Fin T) :
    Fin (cycleSize d.val) ≃ Set.range (cycleVertexAt T hT d) :=
  (cyclicStartRotation _ (by unfold cycleSize; omega)).trans (cycleRangeEquiv T hT d)

noncomputable def openedCycleOrder (T : ℕ) (hT : 0 < T) (d : Fin T) :
    Fin (cycleSize d.val) ≃ Set.range (cycleVertexAt T hT d) :=
  OddGPCRT.cutCycleOrder (by unfold cycleSize; omega) (cycleOrder T hT d)

theorem openedCycleOrder_first (T : ℕ) (hT : 0 < T) (d : Fin T) :
    (openedCycleOrder T hT d ⟨0,by unfold cycleSize; omega⟩).val=
      cycleVertexAt T hT d ⟨1,by unfold cycleSize; omega⟩ := by
  rw [openedCycleOrder,OddGPCRT.cutCycleOrder_first]
  simp only [cycleOrder,Equiv.trans_apply,BalancedGaussian.cyclicStartRotation_zero
    (cycleSize d.val) (by unfold cycleSize; omega)]
  rfl

theorem openedCycleOrder_last (T : ℕ) (hT : 0 < T) (d : Fin T) :
    (openedCycleOrder T hT d ⟨cycleSize d.val-1,by unfold cycleSize; omega⟩).val=
      cycleVertexAt T hT d ⟨2,by unfold cycleSize; omega⟩ := by
  rw [openedCycleOrder,OddGPCRT.cutCycleOrder_last (by unfold cycleSize; omega)]
  simp only [cycleOrder,Equiv.trans_apply,BalancedGaussian.cyclicStartRotation_one
    (cycleSize d.val) (by unfold cycleSize; omega)]
  rfl

#print axioms cycleVertexAt_injective
#print axioms cycleRangeEquiv
#print axioms openedCycleOrder_first
#print axioms openedCycleOrder_last
end GillibertFairTraversal.BalancedGaussianOne
