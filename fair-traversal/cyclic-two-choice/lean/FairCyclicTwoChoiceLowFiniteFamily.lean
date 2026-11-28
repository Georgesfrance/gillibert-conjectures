import FairCyclicTwoChoiceLowProfiles
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Choose

/-! SOURCE ONLY. A finite family of 2c actual LOWs, with aggregated
profiles derived from their verified individual profiles. -/
namespace GillibertFairTraversal.CyclicTwoChoice
open scoped BigOperators

abbrev LowFamilyIndex (c : ℕ) := ZMod c × Bool

theorem lowFamilyIndex_card (c : ℕ) [NeZero c] :
    Fintype.card (LowFamilyIndex c)=2*c := by
  simp [LowFamilyIndex,Fintype.card_prod,ZMod.card,Nat.mul_comm]

theorem lowFamily_matching_sum (c : ℕ) [NeZero c] (v : ZMod c) :
    (∑ j : LowFamilyIndex c,if v=j.1+1 then 0 else 1)=2*(c-1) := by
  classical
  have hf : (Finset.univ.filter fun b : ZMod c => v≠b+1)=Finset.univ.erase (v-1) := by
    ext b
    have he : v=b+1 ↔ b=v-1 := by
      constructor <;> intro h <;> rw [h] <;> abel
    simp [he,eq_comm]
  have hs : (∑ b : ZMod c,if v=b+1 then 0 else 1)=c-1 := by
    have heq (b : ZMod c) : (if v=b+1 then 0 else 1)=(if v≠b+1 then 1 else 0) := by
      by_cases h : v=b+1 <;> simp [h]
    simp_rw [heq]
    rw [Finset.sum_boole,hf]
    simp [ZMod.card]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  simp_rw [← two_mul]
  rw [← Finset.mul_sum,hs]

theorem lowFamily_alpha_sum (c mu : ℕ) [NeZero c] (hmu : 2 ≤ mu) :
    (∑ j : LowFamilyIndex c,if j.2 then mu else mu-1)=c*(2*mu-1) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,Bool.false_eq_true,ite_false,ite_true]
  have hpair : (mu-1)+mu=2*mu-1 := by omega
  have hpair' : mu+(mu-1)=2*mu-1 := by omega
  simp [hpair,hpair',ZMod.card]

theorem lowFamily_beta_sum (c mu : ℕ) [NeZero c] (hmu : 2 ≤ mu) :
    (∑ j : LowFamilyIndex c,if j.2 then mu-1 else mu)=c*(2*mu-1) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,Bool.false_eq_true,ite_false,ite_true]
  have hpair : (mu-1)+mu=2*mu-1 := by omega
  have hpair' : mu+(mu-1)=2*mu-1 := by omega
  simp [hpair,hpair',ZMod.card]

theorem exists_low_finite_family_profiles (c mu : ℕ) [NeZero c] [NeZero mu]
    (hc : 3 ≤ c) (hmu : 2 ≤ mu) (alpha beta : ZMod c → ZMod mu)
    (hunits : ∀ i,IsUnit (beta i-alpha i)) :
    ∃ (a b : LowFamilyIndex c → Vertex c mu),
      ∃ P : ∀ j,(graph c mu alpha beta).Walk (a j) (b j),
        (∀j,(P j).IsHamiltonian) ∧
        (∀v,∑ j,(walkSeedEdges (graph c mu alpha beta) (P j) ∩
          edgeClass c mu alpha beta (v,0)).card=2*(c-1)) ∧
        (∀v,∑ j,(walkSeedEdges (graph c mu alpha beta) (P j) ∩
          edgeClass c mu alpha beta (v,1)).card=c*(2*mu-1)) ∧
        (∀v,∑ j,(walkSeedEdges (graph c mu alpha beta) (P j) ∩
          edgeClass c mu alpha beta (v,2)).card=c*(2*mu-1)) := by
  classical
  have hex (j : LowFamilyIndex c) :=
    exists_actual_low_with_profiles c mu hc hmu alpha beta (fun _ => j.2) j.1 hunits
  choose a b P hHP hM hA hB using hex
  refine ⟨a,b,P,hHP,?_,?_,?_⟩
  · intro v
    simp_rw [hM]
    exact lowFamily_matching_sum c v
  · intro v
    simp_rw [hA]
    exact lowFamily_alpha_sum c mu hmu
  · intro v
    simp_rw [hB]
    exact lowFamily_beta_sum c mu hmu

#print axioms lowFamilyIndex_card
#print axioms lowFamily_matching_sum
#print axioms lowFamily_alpha_sum
#print axioms lowFamily_beta_sum
#print axioms exists_low_finite_family_profiles
end GillibertFairTraversal.CyclicTwoChoice
