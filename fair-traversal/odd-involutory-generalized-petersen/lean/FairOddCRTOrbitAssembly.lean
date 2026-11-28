import FairEvenGPOrbitAssembly

namespace GillibertFairTraversal
open SimpleGraph

theorem odd_crt_profile_balance (q s : ℕ) (hs : 0 < s) :
    (2*((2*q+3)*s))*((2*q*s+1)*1+
      (2*((2*q+3)*s)-4)*((2*q+2)*s)) =
    ((2*q+3)*s)*((2*q*s+1)*(2*((2*q+3)*s)-2)+
      (2*((2*q+3)*s)-4)*((2*q+4)*s-1)) := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show 1 ≤ s by omega)
  subst s
  have hB : 2*((2*q+3)*(1+t))-4=4*q*t+4*q+6*t+2 := by
    have he : 2*((2*q+3)*(1+t))=(4*q*t+4*q+6*t+2)+4 := by ring
    rw [he,Nat.add_sub_cancel]
  have hL : 2*((2*q+3)*(1+t))-2=4*q*t+4*q+6*t+4 := by
    have he : 2*((2*q+3)*(1+t))=(4*q*t+4*q+6*t+4)+2 := by ring
    rw [he,Nat.add_sub_cancel]
  have hH : (2*q+4)*(1+t)-1=2*q*t+2*q+4*t+3 := by
    have he : (2*q+4)*(1+t)=(2*q*t+2*q+4*t+3)+1 := by ring
    rw [he,Nat.add_sub_cancel]
  rw [hB,hL,hH]
  ring

/-- Assembly for the real LOW=1 and HIGH=(r-1)*s spoke profiles,
where r=2*q+3. Actual paths, group actions and profiles are still required. -/
theorem fair_of_odd_crt_orbit_profiles
    {V Γ : Type} [Fintype V] [DecidableEq V] [Group Γ] [Fintype Γ]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (ρ : Γ →* (G ≃g G)) (F : Finset G.edgeSet)
    (q s : ℕ) (hs : 0 < s)
    (hvertices : Fintype.card V=2*((2*q+3)*s))
    (hFcard : F.card=(2*q+3)*s) (hCcard : Fᶜ.card=2*((2*q+3)*s))
    {a₀ b₀ a₁ b₁ : V} (p₀ : G.Walk a₀ b₀) (p₁ : G.Walk a₁ b₁)
    (hp₀ : p₀.IsHamiltonian) (hp₁ : p₁.IsHamiltonian)
    (hlow : ((walkSeedEdges G p₀)∩F).card=1)
    (hhigh : ((walkSeedEdges G p₁)∩F).card=(2*q+2)*s)
    (hstable : ∀ (g : Γ) e,(ρ g).mapEdgeSet e ∈ F ↔ e ∈ F)
    (htransF : ∀ x ∈ F,∀ y ∈ F,∃ g : Γ,(ρ g).mapEdgeSet x=y)
    (htransC : ∀ x ∈ Fᶜ,∀ y ∈ Fᶜ,∃ g : Γ,(ρ g).mapEdgeSet x=y) : Fair G := by
  classical
  have hn : 3≤(2*q+3)*s := by nlinarith [Nat.zero_le (q*s)]
  have hpos : 0<(2*q+4)*s := Nat.mul_pos (by omega) hs
  have hrow₀ := hamiltonian_walkSeedEdges_card G p₀ hp₀
  have hrow₁ := hamiltonian_walkSeedEdges_card G p₁ hp₁
  rw [hvertices] at hrow₀ hrow₁
  have hsplit₀ := seed_complement_profile (walkSeedEdges G p₀) F
  have hsplit₁ := seed_complement_profile (walkSeedEdges G p₁) F
  have hpoly : 2*((2*q+3)*s)=(2*q+2)*s+(2*q+4)*s := by ring
  have hc₀ : ((walkSeedEdges G p₀)∩Fᶜ).card=2*((2*q+3)*s)-2 := by omega
  have hc₁ : ((walkSeedEdges G p₁)∩Fᶜ).card=(2*q+4)*s-1 := by omega
  have hseed : (walkSeedEdges G p₀).Nonempty := by
    apply Finset.card_pos.mp
    omega
  apply fair_of_balanced_two_weighted_orbit_paths G ρ F p₀ p₁ hp₀ hp₁
    (2*q*s+1) (2*((2*q+3)*s)-4) (by omega)
    (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
    hseed hstable htransF htransC
  rw [hCcard,hFcard,hlow,hhigh,hc₀,hc₁]
  exact odd_crt_profile_balance q s hs

#print axioms odd_crt_profile_balance
#print axioms fair_of_odd_crt_orbit_profiles
end GillibertFairTraversal
