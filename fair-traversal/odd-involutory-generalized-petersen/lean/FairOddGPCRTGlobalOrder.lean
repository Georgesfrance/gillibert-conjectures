import FairOddGPCRTLinearEdges
import FairOddGPCRTBandPartition

/-! New source: global bijective order, with the triple band first and
then the pair bands. The cut phase is the integer label a in ZMod s;
choosing phase zero in every pair band would give wrong bridge endpoints.
Consecutive adjacency and the actual global HP are derived below, never
assumed in the order construction. -/
namespace GillibertFairTraversal.OddGPCRT
open SimpleGraph
open CyclicVoltage

def pairBlockOrder (q s : ℕ) (hs0 : 0 < s) (hs : Odd s) (j : Fin q) :
    Fin (s*4) ≃ GlobalPairBand q s j :=
  pairCutOrder (2*q+3) s (by omega) hs0 hs
    ((2*(j.val+1) : ℕ) : ZMod (2*q+3)) ((2*(j.val+1) : ℕ) : ZMod s)

def pairBlocksEquiv (q s : ℕ) (hs0 : 0 < s) (hs : Odd s) :
    (Fin q × Fin (s*4)) ≃ (Σ j : Fin q,GlobalPairBand q s j) where
  toFun x := ⟨x.1,pairBlockOrder q s hs0 hs x.1 x.2⟩
  invFun x := (x.1,(pairBlockOrder q s hs0 hs x.1).symm x.2)
  left_inv x := by rcases x with ⟨j,i⟩; simp
  right_inv x := by rcases x with ⟨j,v⟩; simp

noncomputable def globalHighOrder (q s : ℕ) (hs0 : 0 < s) (hs : Odd s) :
    Fin (s*6+q*(s*4)) ≃ Vertex (2*q+3) s :=
  (finSumFinEquiv.symm : Fin (s*6+q*(s*4)) ≃ Fin (s*6) ⊕ Fin (q*(s*4))).trans
    ((Equiv.sumCongr (tripleCutOrder (2*q+3) s (by omega) hs0 hs 0)
      (finProdFinEquiv.symm.trans (pairBlocksEquiv q s hs0 hs))).trans
        (globalBandPartitionEquiv q s))

theorem globalHighOrder_triple (q s : ℕ) (hs0 : 0 < s) (hs : Odd s)
    (i : Fin (s*6)) :
    globalHighOrder q s hs0 hs (finSumFinEquiv (Sum.inl i))=
      (tripleCutOrder (2*q+3) s (by omega) hs0 hs 0 i).val := by
  simp [globalHighOrder]

theorem globalHighOrder_pair (q s : ℕ) (hs0 : 0 < s) (hs : Odd s)
    (j : Fin q) (i : Fin (s*4)) :
    globalHighOrder q s hs0 hs (finSumFinEquiv (Sum.inr (finProdFinEquiv (j,i))))=
      (pairBlockOrder q s hs0 hs j i).val := by
  simp [globalHighOrder,pairBlocksEquiv]
  rw [Equiv.symm_apply_apply]

theorem pairBlockOrder_first (q s : ℕ) (hs0 : 0 < s) (hs : Odd s) (j : Fin q) :
    (pairBlockOrder q s hs0 hs j ⟨0,by omega⟩).val=
      (false,(((2*(j.val+1) : ℕ) : ZMod (2*q+3)),((2*(j.val+1) : ℕ) : ZMod s))) :=
  pairCutOrder_first (2*q+3) s (by omega) hs0 hs _ _

theorem pairBlockOrder_last (q s : ℕ) (hs0 : 0 < s) (hs : Odd s) (j : Fin q) :
    (pairBlockOrder q s hs0 hs j ⟨s*4-1,by omega⟩).val=
      (false,(((2*(j.val+1) : ℕ) : ZMod (2*q+3))+1,((2*(j.val+1) : ℕ) : ZMod s)+1)) :=
  pairCutOrder_last (2*q+3) s (by omega) hs0 hs _ _

theorem pairBlockOrder_consecutive (q s : ℕ) (hs0 : 0 < s) (hs : Odd s)
    (j : Fin q) (k : ℕ) (hk : k+1 < s*4) :
    (graph (2*q+3) s).Adj (pairBlockOrder q s hs0 hs j ⟨k,by omega⟩).val
      (pairBlockOrder q s hs0 hs j ⟨k+1,hk⟩).val :=
  pairCutOrder_consecutive (2*q+3) s (by omega) hs0 hs _ _ k hk

#print axioms globalHighOrder
#print axioms globalHighOrder_triple
#print axioms globalHighOrder_pair
end GillibertFairTraversal.OddGPCRT
