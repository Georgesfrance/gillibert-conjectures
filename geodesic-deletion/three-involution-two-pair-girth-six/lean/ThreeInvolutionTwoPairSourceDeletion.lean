import ThreeInvolutionTwoPairGenericDeletion
import MinimumCyclePairTransport

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- The three-involution, two-pair, girth-six Cayley class, with all
canonical matching data DERIVED from the actual source minimum pairs. -/
theorem hasGeodesicDeletion_of_three_involution_two_pair_source
    {H : Type*} [Group H] [Fintype H] [DecidableEq H]
    (G : SimpleGraph H) [DecidableRel G.Adj]
    (hG : G.Connected) (hreg : ∀ x, G.degree x = 3) (hGirth : G.girth = 6)
    (m f g : H) (hm : m*m = 1) (hf : f*f = 1) (hg : g*g = 1)
    (hmf : m ≠ f) (hfg : f ≠ g) (hgm : g ≠ m)
    (hstep : ∀ x s, s=m ∨ s=f ∨ s=g → G.Adj x (x*s))
    (hall : ∀ x y, G.Adj x y → y=x*m ∨ y=x*f ∨ y=x*g)
    (hpairF : MinimumCyclePair G 1 m f)
    (hpairG : MinimumCyclePair G 1 m g)
    (hnotFG : ¬ MinimumCyclePair G 1 f g) : HasGeodesicDeletion G := by
  classical
  let S : Set H := {m,f,g}
  have hSteps : ∀ x s, s ∈ S → G.Adj x (x*s) := by
    intro x s hs
    exact hstep x s hs
  have hAll : ∀ x y, G.Adj x y → ∃ s ∈ S, y=x*s := by
    intro x y h
    rcases hall x y h with he | he | he
    · exact ⟨m,by simp [S],he⟩
    · exact ⟨f,by simp [S],he⟩
    · exact ⟨g,by simp [S],he⟩
  let left (x : H) := rightGeneratorLeftTranslationIso G S hSteps hAll x
  have hleft (x y : H) : left x y = x*y := rfl
  have hVT : ∀ x y, ∃ φ : G ≃g G, φ x=y := by
    intro x y
    refine ⟨left (y*x⁻¹), ?_⟩
    simp [hleft,mul_assoc]
  have hall1 : ∀ x, G.Adj 1 x → x=m ∨ x=f ∨ x=g := by
    intro x hx
    simpa only [one_mul] using hall 1 x hx
  have hsource := unique_common_neighbour_of_two_minimum_pairs G 1 m f g
    hfg hall1 hpairF hpairG hnotFG
  obtain ⟨ν,hν,hνeq,_⟩ := equivariant_selection_of_unique_invariant_relation
    G (MinimumCycleCommonNeighbour G) hVT (minimumCycleCommonNeighbour_invariant G) 1 hsource
  have hνone : ν 1=m := by
    obtain ⟨_,C,hC,hCl,hCN⟩ := hpairF
    obtain ⟨_,D,hD,hDl,hDN⟩ := hpairG
    have hCmem := hν 1 C hC hCl
    have hDmem := hν 1 D hD hDl
    simp only [hCN,hDN,Set.mem_insert_iff,Set.mem_singleton_iff] at hCmem hDmem
    rcases hCmem with he | he
    · exact he
    · rcases hDmem with ht | ht
      · exact ht
      · exact (hfg (he.symm.trans ht)).elim
  have hνform (x : H) : ν x=x*m := by
    have hh := hνeq (left x) 1
    simpa only [hleft,mul_one,hνone] using hh
  have hcommon : ∀ x, MinimumCycleCommonNeighbour G x (x*m) := by
    intro x
    simpa only [hνform x] using hν x
  have hMateEq : ∀ (φ : G ≃g G) x, φ x*m=φ (x*m) := by
    intro φ x
    simpa only [hνform] using hνeq φ x
  have hMF : ∀ x y, G.Adj x y → y≠x*m → MinimumCyclePair G x (x*m) y := by
    intro x y hxy hy
    rcases hall x y hxy with he | he | he
    · exact (hy he).elim
    · have hh := minimumCyclePair_map G (left x) hpairF
      simpa only [hleft,mul_one,← he] using hh
    · have hh := minimumCyclePair_map G (left x) hpairG
      simpa only [hleft,mul_one,← he] using hh
  have hnonfull : ∀ x, ¬ (∀ s t, G.Adj x s → G.Adj x t → s≠t → MinimumCyclePair G x s t) := by
    intro x hfull
    have hh := hfull (x*f) (x*g)
      (hstep x f (Or.inr (Or.inl rfl)))
      (hstep x g (Or.inr (Or.inr rfl)))
      (fun he => hfg (mul_left_cancel he))
    apply hnotFG
    apply (minimumCyclePair_invariant G (left x) 1 f g).mp
    simpa only [hleft,mul_one] using hh
  intro u v p hpath hp
  exact hasGeodesicDeletion_of_three_involution_two_pair_data G hG hreg hVT hGirth
    m f g hm hf hg hmf hfg hgm hstep hall hcommon hMateEq hMF hnonfull p hpath hp

#print axioms hasGeodesicDeletion_of_three_involution_two_pair_source
end GillibertGeodesicDeletion
