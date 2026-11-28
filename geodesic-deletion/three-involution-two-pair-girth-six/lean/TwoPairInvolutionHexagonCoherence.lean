import TwoPairMixedInvolutionHexagonObstruction

namespace GillibertGeodesicDeletion
open SimpleGraph

private theorem rotate_three_closed_product {H : Type*} [Group H]
    (a b c : H) (h : a*b*c=1) : c*a*b=1 := by
  have hh := congrArg (fun z => c*z*c⁻¹) h
  simpa only [mul_assoc,mul_inv_cancel,mul_one,one_mul] using hh

/-- All eight choices are checked: an actual closed alternating hexagon
uses only one of the two involutive factor labels. No cycle hypothesis is
assumed for the extra factor-turn word used in the contradiction. -/
theorem alternating_involution_hexagon_factor_labels_coherent
    {H : Type*} [Group H] (G : SimpleGraph H) (hgirth : G.girth=6)
    (m f g : H) (hm : m*m=1) (hf : f*f=1) (hg : g*g=1)
    (hmf : m≠f) (hfg : f≠g) (hgm : g≠m)
    (hstep : ∀ x s, s=m ∨ s=f ∨ s=g → G.Adj x (x*s))
    (hcommon : ∀ x, MinimumCycleCommonNeighbour G x (x*m))
    (a b c : Bool)
    (hrel : m*(if a then f else g)*m*(if b then f else g)*m*(if c then f else g)=1) :
    a=b ∧ b=c := by
  have hstep' : ∀ x s, s=m ∨ s=g ∨ s=f → G.Adj x (x*s) := by
    intro x s hs
    exact hstep x s (by rcases hs with h | h | h <;> simp_all)
  have hbadfg : (m*f)*(m*f)*(m*g)=1 → False := by
    intro h
    apply mixed_involution_hexagon_impossible_of_common_matching_neighbour
      G hgirth m f g hm hf hg hmf hfg hgm hstep hcommon
    simpa only [mul_assoc] using h
  have hbadgf : (m*g)*(m*g)*(m*f)=1 → False := by
    intro h
    apply mixed_involution_hexagon_impossible_of_common_matching_neighbour
      G hgirth m g f hm hg hf hgm.symm hfg.symm hmf.symm hstep' hcommon
    simpa only [mul_assoc] using h
  cases a <;> cases b <;> cases c
  · exact ⟨rfl,rfl⟩
  · exact (hbadgf (by simpa [mul_assoc] using hrel)).elim
  · have hh : (m*g)*(m*f)*(m*g)=1 := by simpa [mul_assoc] using hrel
    exact (hbadgf (rotate_three_closed_product _ _ _ hh)).elim
  · have hh : (m*g)*(m*f)*(m*f)=1 := by simpa [mul_assoc] using hrel
    exact (hbadfg (rotate_three_closed_product _ _ _ (rotate_three_closed_product _ _ _ hh))).elim
  · have hh : (m*f)*(m*g)*(m*g)=1 := by simpa [mul_assoc] using hrel
    exact (hbadgf (rotate_three_closed_product _ _ _ (rotate_three_closed_product _ _ _ hh))).elim
  · have hh : (m*f)*(m*g)*(m*f)=1 := by simpa [mul_assoc] using hrel
    exact (hbadfg (rotate_three_closed_product _ _ _ hh)).elim
  · exact (hbadfg (by simpa [mul_assoc] using hrel)).elim
  · exact ⟨rfl,rfl⟩

#print axioms alternating_involution_hexagon_factor_labels_coherent
end GillibertGeodesicDeletion
