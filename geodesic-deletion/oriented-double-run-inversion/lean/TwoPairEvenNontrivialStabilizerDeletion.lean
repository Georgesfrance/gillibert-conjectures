import TwoPairEvenLocalSwapDeletion
import CubicMatchingLocalSwap
import CanonicalTwoPairMatchingSelection

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- Complete two-pair even-girth class with a genuinely nontrivial vertex
stabilizer. Matching, invariance and local movement are all derived. -/
theorem hasGeodesicDeletion_of_cubic_even_two_pair_source_nontrivial_stabilizer
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hreg : ∀ x, G.degree x = 3)
    (hVT : ∀ x y, ∃ τ : G ≃g G, τ x = y)
    (r : ℕ) (hr : 2 ≤ r) (hg : G.girth = 2*r)
    (u a b c : V) (hbc : b ≠ c)
    (hall : ∀ x, G.Adj u x → x=a ∨ x=b ∨ x=c)
    (hab : MinimumCyclePair G u a b) (hac : MinimumCyclePair G u a c)
    (hnot : ¬ MinimumCyclePair G u b c)
    (φ : G ≃g G) (v w : V) (hv : φ v = v) (hw : φ w ≠ w) :
    HasGeodesicDeletion G := by
  obtain ⟨m,hm,hi,heq,_,hMF,hnonfull⟩ := canonical_two_pair_matching_selection
    G hVT u a b c hbc hall hab hac hnot
  apply hasGeodesicDeletion_of_even_two_pair_matching_local_swap G hG hreg hVT r hr hg
    m hm hi heq hMF hnonfull
  intro x y hxy hne
  exact nontrivial_stabilizer_supplies_matching_local_swap G hG hreg hVT m hm heq
    φ v w hv hw x y hxy hne

#print axioms hasGeodesicDeletion_of_cubic_even_two_pair_source_nontrivial_stabilizer
end GillibertGeodesicDeletion
