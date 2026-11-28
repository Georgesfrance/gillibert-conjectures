import FairCyclicTwoChoiceLowEdges
import FairTwoStagePairEnumeration
import FairCyclicVoltageEnumerationEdges

/-! SOURCE ONLY. The LOW is constructed from its bijective vertex order
and its actual consecutive edges; no path or incidence profile is supplied. -/
namespace GillibertFairTraversal.CyclicTwoChoice
open SimpleGraph CyclicVoltage

theorem lowVertexOrder_consecutive (c mu : ℕ) [NeZero c] [NeZero mu]
    (hmu : 2 ≤ mu) (alpha beta : ZMod c → ZMod mu)
    (choice : ZMod c → Bool) (branch : ZMod c)
    (hunits : ∀ i,IsUnit (beta i-alpha i))
    (t : ℕ) (ht : t+1<c*(mu*2)) :
    (graph c mu alpha beta).Adj
      (lowVertexOrder c mu alpha beta choice branch hunits ⟨t,by omega⟩)
      (lowVertexOrder c mu alpha beta choice branch hunits ⟨t+1,ht⟩) := by
  apply pairedBlock_consecutive (graph c mu alpha beta) c mu hmu
    (lowVertexOrder c mu alpha beta choice branch hunits)
  · intro i j
    exact low_pair_edge c mu alpha beta choice branch hunits i j
  · intro i j hj
    exact low_phase_edge c mu alpha beta choice branch hunits i j hj
  · intro i hi
    exact low_block_edge c mu alpha beta choice branch hunits i hi

noncomputable def lowWalk (c mu : ℕ) [NeZero c] [NeZero mu]
    (hc : 3 ≤ c) (hmu : 2 ≤ mu) (alpha beta : ZMod c → ZMod mu)
    (choice : ZMod c → Bool) (branch : ZMod c)
    (hunits : ∀ i,IsUnit (beta i-alpha i)) :
    Σ a : Vertex c mu,Σ b : Vertex c mu,(graph c mu alpha beta).Walk a b :=
  enumerationWalk (graph c mu alpha beta)
    (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by decide)) : 0<c*(mu*2))
    (lowVertexOrder c mu alpha beta choice branch hunits)
    (lowVertexOrder_consecutive c mu hmu alpha beta choice branch hunits)

theorem lowWalk_isHamiltonian (c mu : ℕ) [NeZero c] [NeZero mu]
    (hc : 3 ≤ c) (hmu : 2 ≤ mu) (alpha beta : ZMod c → ZMod mu)
    (choice : ZMod c → Bool) (branch : ZMod c)
    (hunits : ∀ i,IsUnit (beta i-alpha i)) :
    (lowWalk c mu hc hmu alpha beta choice branch hunits).2.2.IsHamiltonian :=
  enumerationWalk_isHamiltonian _ _ _ _

theorem exists_actual_low (c mu : ℕ) (hc : 3 ≤ c) (hmu : 2 ≤ mu)
    (alpha beta : ZMod c → ZMod mu) (choice : ZMod c → Bool) (branch : ZMod c)
    (hunits : ∀ i,IsUnit (beta i-alpha i)) :
    ∃ (a b : Vertex c mu),∃ P : (graph c mu alpha beta).Walk a b,P.IsHamiltonian := by
  letI : NeZero c := ⟨by omega⟩
  letI : NeZero mu := ⟨by omega⟩
  exact ⟨_,_,(lowWalk c mu hc hmu alpha beta choice branch hunits).2.2,
    lowWalk_isHamiltonian c mu hc hmu alpha beta choice branch hunits⟩

#print axioms lowVertexOrder_consecutive
#print axioms lowWalk_isHamiltonian
#print axioms exists_actual_low
end GillibertFairTraversal.CyclicTwoChoice
