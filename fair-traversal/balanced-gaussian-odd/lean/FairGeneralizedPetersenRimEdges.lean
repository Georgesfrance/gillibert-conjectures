import FairGeneralizedPetersenGraph
import FairCyclicVoltageResidueStep

namespace GillibertFairTraversal.GeneralizedPetersen
open SimpleGraph

theorem outer_adj (n k : ℕ) (hn : 3 ≤ n) (x : ZMod n) :
    (graph n k).Adj (false,x) (false,x+1) := by
  have hone : (1 : ZMod n) ≠ 0 := CyclicVoltage.cyclic_one_ne_zero n hn
  have hne : (false,x) ≠ (false,x+1) := by
    intro h
    have hs := congrArg Prod.snd h
    have hz : (1 : ZMod n)=0 := by
      apply add_left_cancel (a := x)
      simpa using hs.symm
    exact hone hz
  exact ⟨hne,Or.inl ⟨rfl,Or.inl rfl⟩⟩

theorem inner_adj (n k : ℕ) (hk : (k : ZMod n) ≠ 0) (x : ZMod n) :
    (graph n k).Adj (true,x) (true,x+(k : ZMod n)) := by
  have hne : (true,x) ≠ (true,x+(k : ZMod n)) := by
    intro h
    have hs := congrArg Prod.snd h
    have hz : (k : ZMod n)=0 := by
      apply add_left_cancel (a := x)
      simpa using hs.symm
    exact hk hz
  exact ⟨hne,Or.inl ⟨rfl,Or.inl rfl⟩⟩

#print axioms outer_adj
#print axioms inner_adj
end GillibertFairTraversal.GeneralizedPetersen
