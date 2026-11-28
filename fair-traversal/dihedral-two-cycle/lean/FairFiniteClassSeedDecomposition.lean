import FairEvenGPOrbitAssembly
import Mathlib.Data.Finset.Card

/-! SOURCE ONLY. The Hamiltonian seed cardinal lemma is imported from
the frozen even-GP assembly; it is deliberately not proved a second time. -/
namespace GillibertFairTraversal

theorem finite_class_seed_card_sum {E C : Type*} [DecidableEq E]
    [Fintype C] [DecidableEq C] (S : Finset E) (F : C → Finset E)
    (hcover : ∀ e,∃ c,e ∈ F c)
    (hdisjoint : ∀ c d,c≠d → Disjoint (F c) (F d)) :
    (∑ c,(S∩F c).card)=S.card := by
  classical
  have hd : ∀ c∈(Finset.univ : Finset C),∀ d∈(Finset.univ : Finset C),
      c≠d → Disjoint (S∩F c) (S∩F d) := by
    intro c hc d hd hcd
    exact (hdisjoint c d hcd).mono Finset.inter_subset_right Finset.inter_subset_right
  have hu : (Finset.univ.biUnion fun c => S∩F c)=S := by
    ext e
    simp only [Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_inter]
    constructor
    · rintro ⟨c,he,hc⟩
      exact he
    · intro he
      obtain ⟨c,hc⟩ := hcover e
      exact ⟨c,he,hc⟩
  rw [← Finset.card_biUnion hd,hu]

#print axioms finite_class_seed_card_sum
end GillibertFairTraversal
