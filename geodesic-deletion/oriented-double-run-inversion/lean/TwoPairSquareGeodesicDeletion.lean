import CanonicalTwoPairMatchingSelection
import SquareMatchingCentrality
import CentralMatchingHasGD
import CubicFactorComplement

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- The complete two-pair minimum-square-link branch, with the
central matching and every auxiliary property constructed internally. -/
theorem hasGeodesicDeletion_of_cubic_two_pair_square_source
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hreg : ∀ x, G.degree x = 3) (hg : G.girth = 4)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y)
    (u a b c : V) (hbc : b ≠ c)
    (hall : ∀ x, G.Adj u x → x = a ∨ x = b ∨ x = c)
    (hab : MinimumCyclePair G u a b) (hac : MinimumCyclePair G u a c)
    (hnot : ¬ MinimumCyclePair G u b c) : HasGeodesicDeletion G := by
  classical
  obtain ⟨f,hf,hi,heq,hclosed,hpairs,hnonfull⟩ :=
    canonical_two_pair_matching_selection G hVT u a b c hbc hall hab hac hnot
  let M : SimpleGraph V :=
    { Adj := fun x y => y = f x
      symm := ⟨by intro x y h; rw [h,hi x]⟩
      loopless := ⟨by intro x h; exact (hf x).ne h⟩ }
  have hMG : M ≤ G := by
    intro x y h
    change y = f x at h
    simpa only [h] using hf x
  have hdecomp : G = (G \ M) ⊔ M := by
    simpa only [sup_comm] using two_factor_complement_decomposition G M hMG
  have hMinv : ∀ (ψ : G ≃g G) x y, M.Adj (ψ x) (ψ y) ↔ M.Adj x y := by
    intro ψ x y
    change ψ y = f (ψ x) ↔ y = f x
    rw [heq ψ x]
    exact ψ.injective.eq_iff
  let φ : G ≃g G := matching_involution_square_link_aut G hg f hf hi hclosed hpairs
  have hφinv : Function.Involutive φ := by
    intro x
    change f (f x) = x
    exact hi x
  have hmate : ∀ x, M.Adj x (φ x) := by intro x; rfl
  have hunique : ∀ x y, M.Adj x y → y = φ x := by
    intro x y h
    exact h
  have hMF : ∀ x s t, M.Adj x s → (G \ M).Adj x t → MinimumCyclePair G x s t := by
    intro x s t hs ht
    change s = f x at hs
    have hh := hpairs x t ht.1 ht.2
    simpa only [hs] using hh
  intro x y p hpath hp
  exact hasGeodesicDeletion_of_central_matching_square_links G (G \ M) M hG hdecomp hreg hg
    hVT hMinv φ hφinv hmate hunique hMF hnonfull p hpath hp

#print axioms hasGeodesicDeletion_of_cubic_two_pair_square_source
end GillibertGeodesicDeletion
