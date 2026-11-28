import FairBalancedGaussianThreeFairness
import FairBalancedGaussianOneFairness

/-! SOURCE ONLY, NOT CHECKED. Combine both constructed branches.
This is the norm family n=(K^2+1)/2 for odd K>=3; it is not the family
of all odd n admitting any square root of -1, or the full catalogue.
No Hamiltonian-path or Fair premise is supplied by the caller. -/
namespace GillibertFairTraversal

private theorem fair_gp_parameter_transport (n n' k k' : ℕ)
    (hn : 0 < n) (hn' : 0 < n') (he : n = n') (hk : k = k') :
    (letI : NeZero n := ⟨by omega⟩
     Fair (GeneralizedPetersen.graph n k)) →
    (letI : NeZero n' := ⟨by omega⟩
     Fair (GeneralizedPetersen.graph n' k')) := by
  subst n'
  subst k'
  exact fun h => h

theorem balanced_gaussian_modulus_pos (K : ℕ) (hK : 3 ≤ K) :
    0 < (K^2+1)/2 := by
  have hs : 9 ≤ K^2 := by nlinarith
  omega

theorem fair_balanced_gaussian_odd (K : ℕ) (hK : 3 ≤ K) (hodd : Odd K) :
    letI : NeZero ((K^2+1)/2) :=
      ⟨by have := balanced_gaussian_modulus_pos K hK; omega⟩
    Fair (GeneralizedPetersen.graph ((K^2+1)/2) K) := by
  letI : NeZero ((K^2+1)/2) :=
    ⟨by have := balanced_gaussian_modulus_pos K hK; omega⟩
  have hmod : K % 4 = 1 ∨ K % 4 = 3 := by
    obtain ⟨r,hr⟩ := hodd
    omega
  rcases hmod with hmod | hmod
  · let T := K/4
    have hT : 0 < T := by dsimp [T]; omega
    have hk : BalancedGaussianOne.innerParameter T = K := by
      unfold BalancedGaussianOne.innerParameter
      dsimp [T]
      omega
    have hn : BalancedGaussianOne.vertexModulus T = (K^2+1)/2 := by
      simpa only [hk] using BalancedGaussianOne.balanced_norm_formula T
    exact fair_gp_parameter_transport _ _ _ _
      (by have := (BalancedGaussianOne.actual_parameters T hT).1; omega)
      (balanced_gaussian_modulus_pos K hK) hn hk
      (BalancedGaussianOne.fair_balanced_gaussian_one T hT)
  · let T := K/4+1
    have hT : 0 < T := by dsimp [T]; omega
    have hk : BalancedGaussian.innerParameter T = K := by
      unfold BalancedGaussian.innerParameter
      dsimp [T]
      omega
    have hn : BalancedGaussian.vertexModulus T = (K^2+1)/2 := by
      simpa only [hk] using BalancedGaussian.balanced_norm_formula T hT
    exact fair_gp_parameter_transport _ _ _ _
      (by have := BalancedGaussian.vertexModulus_ge_five T hT; omega)
      (balanced_gaussian_modulus_pos K hK) hn hk
      (BalancedGaussian.fair_balanced_gaussian_three T hT)

#print axioms balanced_gaussian_modulus_pos
#print axioms fair_balanced_gaussian_odd
end GillibertFairTraversal
