import FairBalancedGaussianCycleWords
import FairCutCyclePredicateCount

/-! SOURCE ONLY: genuine finite cycle orders, with exact cut indices.
Global cyclic adjacency and explicit coordinate evaluation are the next
obligations; no cycle/path proof is supplied as a hypothesis here. -/
namespace GillibertFairTraversal.BalancedGaussian

def boolOrder : Fin 2 ≃ Bool where
  toFun i := decide (i.val=1)
  invFun b := if b then 1 else 0
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro b; cases b <;> decide

def localTagOrder (d : ℕ) : Fin (4*d+1) ≃ LocalPairIndex d :=
  (finCongr (by omega : 4*d+1=(2*d+1)+2*d)).trans
    (finSumFinEquiv.symm.trans
      (Equiv.sumCongr (Equiv.refl (Fin (2*d+1))) Fin.revPerm))

/-- A then B, then their negatives. B is reversed relative to its
partition index r, exactly as required by the actual four-leg word. -/
def localPairOrder (d : ℕ) : Fin ((4*d+1)*2) ≃ LocalPairIndex d × Bool :=
  (finCongr (by omega : (4*d+1)*2=2*(4*d+1))).trans
    (finProdFinEquiv.symm.trans
      ((Equiv.prodCongr boolOrder (localTagOrder d)).trans (Equiv.prodComm _ _)))

def cycleSize (d : ℕ) : ℕ := ((4*d+1)*2)*4

def cycleIndexOrder (d : ℕ) :
    Fin (cycleSize d) ≃ (LocalPairIndex d × Bool) × Fin 4 :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (localPairOrder d) (Equiv.refl _))

noncomputable def cycleVertexAt (T : ℕ) (hT : 0 < T) (d : Fin T)
    (i : Fin (cycleSize d.val)) :
    Bool × {z : ZMod (vertexModulus T) // z≠0} :=
  cycleVertexChart T hT d (cycleIndexOrder d.val i)

theorem cycleVertexAt_injective (T : ℕ) (hT : 0 < T) (d : Fin T) :
    Function.Injective (cycleVertexAt T hT d) :=
  (cycleVertexChart_injective T hT d).comp (cycleIndexOrder d.val).injective

noncomputable def cycleRangeEquiv (T : ℕ) (hT : 0 < T) (d : Fin T) :
    Fin (cycleSize d.val) ≃ Set.range (cycleVertexAt T hT d) :=
  Equiv.ofInjective (cycleVertexAt T hT d) (cycleVertexAt_injective T hT d)

def cyclicStartRotation (N : ℕ) (hN : 0 < N) : Fin N ≃ Fin N where
  toFun := OddGPCRT.cyclicNextIndex hN
  invFun i := if hi : i.val=0 then ⟨N-1,by omega⟩ else ⟨i.val-1,by omega⟩
  left_inv := by
    intro i
    apply Fin.ext
    dsimp [OddGPCRT.cyclicNextIndex]
    split_ifs <;> dsimp at * <;> omega
  right_inv := by
    intro i
    apply Fin.ext
    by_cases hi : i.val = 0
    · simp [hi,OddGPCRT.cyclicNextIndex,show ¬ (N-1+1 < N) by omega]
    · have hsub : i.val-1+1 = i.val := by omega
      simp [hi,OddGPCRT.cyclicNextIndex,hsub,i.isLt]

theorem cyclicStartRotation_zero (N : ℕ) (hN : 2 ≤ N) :
    cyclicStartRotation N (by omega) ⟨0,by omega⟩=⟨1,by omega⟩ := by
  apply Fin.ext
  simp [cyclicStartRotation,OddGPCRT.cyclicNextIndex,show 1<N by omega]

theorem cyclicStartRotation_one (N : ℕ) (hN : 3 ≤ N) :
    cyclicStartRotation N (by omega) ⟨1,by omega⟩=⟨2,by omega⟩ := by
  apply Fin.ext
  simp [cyclicStartRotation,OddGPCRT.cyclicNextIndex,show 2<N by omega]

/-- Rotate past v_x so the first edge is the actual OUTER cut u_x--u_(x+1). -/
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
  simp only [cycleOrder,Equiv.trans_apply,cyclicStartRotation_zero
    (cycleSize d.val) (by unfold cycleSize; omega)]
  rfl

theorem openedCycleOrder_last (T : ℕ) (hT : 0 < T) (d : Fin T) :
    (openedCycleOrder T hT d ⟨cycleSize d.val-1,by unfold cycleSize; omega⟩).val=
      cycleVertexAt T hT d ⟨2,by unfold cycleSize; omega⟩ := by
  rw [openedCycleOrder,OddGPCRT.cutCycleOrder_last (by unfold cycleSize; omega)]
  simp only [cycleOrder,Equiv.trans_apply,cyclicStartRotation_one
    (cycleSize d.val) (by unfold cycleSize; omega)]
  rfl

#print axioms cycleVertexAt_injective
#print axioms cycleRangeEquiv
#print axioms openedCycleOrder_first
#print axioms openedCycleOrder_last
end GillibertFairTraversal.BalancedGaussian
