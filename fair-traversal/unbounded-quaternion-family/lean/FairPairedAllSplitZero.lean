import FairPairedThreeRowMix
import FairPairedEThreeComponentExactPath

namespace GillibertFairTraversal.PairedPrimitive
open PairedPhysicalLift.EThreeComponent

theorem three_row_split_uniform_family (L j : Nat) (hL : 0<L)
    (hj : j%6=0) (hc : Nat.Coprime L (1+8*(j/3))) : UniformFamily (3*L) j (by omega) := by
  obtain ⟨p,hi,hs,he,hp,hl⟩ := physical_E_three_component_exact_path_of_mod L j hL hj hc
  apply three_row_family_of_E L j hL hj ((pathWord L).map (Fin.ofNat 3))
  exact seed_of_exact_word (by omega) (by omega) _ hl hp p hi hs he

/-- No coprimality, parity or prime-factor hypothesis on the size parameter. -/
theorem all_split_zero_uniform_family (m : Nat) (hm : 0<m) : UniformFamily m 0 hm := by
  by_cases h : 3 ∣ m
  · obtain ⟨L,rfl⟩ := h
    exact three_row_split_uniform_family L 0 (by omega) rfl (Nat.coprime_one_right L)
  · apply split_zero_parameter_uniform_family m hm
    change Nat.gcd m 3=1
    rw [Nat.gcd_comm,Nat.gcd_rec]
    have no : m%3≠0 := fun z => h (Nat.dvd_of_mod_eq_zero z)
    rcases (show m%3=1 ∨ m%3=2 by omega) with h|h <;> rw [h] <;> decide

#print axioms three_row_split_uniform_family
#print axioms all_split_zero_uniform_family
end GillibertFairTraversal.PairedPrimitive
