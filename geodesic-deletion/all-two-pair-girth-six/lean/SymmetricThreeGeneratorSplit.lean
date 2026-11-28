import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Finset.Card

namespace GillibertGeodesicDeletion

/-- An inverse-closed three-element generating set with a noninvolutive
member is exactly one involution together with an inverse pair. -/
theorem symmetric_three_set_with_noninvolution_is_oriented
    {H : Type*} [Group H] [DecidableEq H] (S : Finset H)
    (hcard : S.card=3) (hInv : ∀ x ∈ S, x⁻¹ ∈ S)
    (f : H) (hfS : f ∈ S) (hf : f*f≠1) :
    ∃ m, m ∈ S ∧ m*m=1 ∧ S={m,f,f⁻¹} ∧ m≠f ∧ m≠f⁻¹ ∧ f≠f⁻¹ := by
  classical
  have hff : f≠f⁻¹ := by
    intro he
    apply hf
    calc
      f*f = f*f⁻¹ := congrArg (fun z => f*z) he
      _ = 1 := mul_inv_cancel f
  have hfiS : f⁻¹ ∈ S := hInv f hfS
  have hfiErase : f⁻¹ ∈ S.erase f := Finset.mem_erase.mpr ⟨hff.symm,hfiS⟩
  have hremaining : ((S.erase f).erase f⁻¹).card=1 := by
    rw [Finset.card_erase_of_mem hfiErase,Finset.card_erase_of_mem hfS,hcard]
  obtain ⟨m,hm⟩ := Finset.card_pos.mp (show 0 < ((S.erase f).erase f⁻¹).card by omega)
  have hmfi : m≠f⁻¹ := (Finset.mem_erase.mp hm).1
  have hmf : m≠f := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
  have hmS : m ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).2
  have hsub : ({m,f,f⁻¹} : Finset H) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hmS
    · exact hfS
    · exact hfiS
  have hthree : ({m,f,f⁻¹} : Finset H).card=3 := by simp [hmf,hmfi,hff]
  have hset : S={m,f,f⁻¹} := (Finset.eq_of_subset_of_card_le hsub (by rw [hcard,hthree])).symm
  have hmi : m⁻¹=m := by
    have hh := hInv m hmS
    rw [hset] at hh
    simp only [Finset.mem_insert,Finset.mem_singleton] at hh
    rcases hh with he | he | he
    · exact he
    · exact (hmfi (by simpa using congrArg Inv.inv he)).elim
    · exact (hmf (by simpa using congrArg Inv.inv he)).elim
  have hm2 : m*m=1 := by
    calc
      m*m = m*m⁻¹ := congrArg (fun z => m*z) hmi.symm
      _ = 1 := mul_inv_cancel m
  exact ⟨m,hmS,hm2,hset,hmf,hmfi,hff⟩

#print axioms symmetric_three_set_with_noninvolution_is_oriented
end GillibertGeodesicDeletion
