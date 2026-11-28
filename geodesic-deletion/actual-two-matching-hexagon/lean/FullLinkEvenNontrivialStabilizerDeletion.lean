import FullLinkEvenLocalSwapDeletion
import CubicMatchingLocalSwap
import CubicInvariantMatchingDichotomy
import PairTransitiveGeodesicDeletion

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- Full minimum-cycle links, arbitrary even girth, and a nontrivial
vertex stabilizer. No matching or local-action data is supplied. -/
theorem hasGeodesicDeletion_of_full_even_links_nontrivial_stabilizer
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hreg : ∀ x, G.degree x=3)
    (hVT : ∀ x y, ∃ τ : G ≃g G, τ x=y)
    (r : ℕ) (hr : 2≤r) (hg : G.girth=2*r)
    (hall : ∀ u s t, G.Adj u s → G.Adj u t → s≠t → MinimumCyclePair G u s t)
    (φ : G ≃g G) (v0 w0 : V) (hv : φ v0=v0) (hw : φ w0≠w0) :
    HasGeodesicDeletion G := by
  classical
  intro u v p hpath hp
  rcases cubic_vertex_transitive_arc_or_invariant_matching G hreg hVT with hArc | ⟨M,hMG,hex,hMinv⟩
  · exact hasGeodesicDeletion_of_cubic_arc_transitive G hG hreg hArc p hpath hp
  · let m : V → V := fun x => Classical.choose (hex x)
    have hmM : ∀ x, M.Adj x (m x) := fun x => (Classical.choose_spec (hex x)).1
    have hunique : ∀ x y, M.Adj x y → y=m x := fun x => (Classical.choose_spec (hex x)).2
    have hm : ∀ x, G.Adj x (m x) := fun x => hMG (hmM x)
    have hi : Function.Involutive m := by
      intro x
      exact (hunique (m x) x (hmM x).symm).symm
    have heq : ∀ (τ : G ≃g G) x, m (τ x)=τ (m x) := by
      intro τ x
      exact (hunique (τ x) (τ (m x)) ((hMinv τ x (m x)).mpr (hmM x))).symm
    have hswap : ∀ x y, G.Adj x y → y≠m x → ∃ σ : G ≃g G, σ x=x ∧ σ y≠y := by
      intro x y hxy hne
      exact nontrivial_stabilizer_supplies_matching_local_swap G hG hreg hVT m hm heq
        φ v0 w0 hv hw x y hxy hne
    exact hasGeodesicDeletion_of_full_even_links_matching_local_swap G hG hreg hVT r hr hg
      m hm hi heq hswap hall p hpath hp

#print axioms hasGeodesicDeletion_of_full_even_links_nontrivial_stabilizer
end GillibertGeodesicDeletion
