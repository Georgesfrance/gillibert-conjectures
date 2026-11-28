import FullLinkCompleteMixedOrbitBypass
import CubicMatchingCompleteDartOrbit
import FFNoBypassStabilizer
import LocalBypass
import CubicFactorComplement

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- Full minimum-cycle links with an actual equivariant matching and
local movement admit deletion in every even girth, including odd r. -/
theorem hasGeodesicDeletion_of_full_even_links_matching_local_swap
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hreg : ∀ x, G.degree x=3)
    (hVT : ∀ x y, ∃ τ : G ≃g G, τ x=y)
    (r : ℕ) (hr : 2≤r) (hg : G.girth=2*r)
    (m : V → V) (hm : ∀ x, G.Adj x (m x)) (hi : Function.Involutive m)
    (heq : ∀ (σ : G ≃g G) x, m (σ x)=σ (m x))
    (hswap : ∀ x y, G.Adj x y → y≠m x → ∃ σ : G ≃g G, σ x=x ∧ σ y≠y)
    (hall : ∀ u s t, G.Adj u s → G.Adj u t → s≠t → MinimumCyclePair G u s t) :
    HasGeodesicDeletion G := by
  classical
  let M : SimpleGraph V :=
    { Adj := fun x y => y=m x
      symm := ⟨by intro x y h; rw [h,hi x]⟩
      loopless := ⟨by intro x h; exact (hm x).ne h⟩ }
  let F := G \ M
  have hMG : M≤G := by
    intro x y h
    change y=m x at h
    simpa only [h] using hm x
  have hMdeg : ∀ x, M.degree x=1 := by
    intro x
    exact degree_eq_one_iff_existsUnique_adj.mpr ⟨m x,rfl,fun _ h => h⟩
  have hMinv : ∀ (σ : G ≃g G) x y, M.Adj (σ x) (σ y) ↔ M.Adj x y := by
    intro σ x y
    change σ y=m (σ x) ↔ y=m x
    rw [heq σ x]
    exact σ.injective.eq_iff
  have hdecomp : G=F⊔M := by
    simpa only [sup_comm] using two_factor_complement_decomposition G M hMG
  have hdis : ∀ x y, M.Adj x y → ¬ F.Adj x y := by
    intro x y hM hF
    exact hF.2 hM
  have hcomplete (u t : V) (hut : F.Adj u t) :
      ∀ x y, F.Adj x y → NeighbourInAutomorphismOrbit G u t x y := by
    intro x y hxy
    exact matching_local_swap_gives_complete_nonmatching_dart_orbit G hreg hVT m hm heq
      hswap u t hut.1 hut.2 x y hxy.1 hxy.2
  apply hasGeodesicDeletion_of_local_bypass G hG
  intro u v p hp
  by_cases hMuOut : m u∉p.support
  · refine ⟨⟨m u,hMuOut⟩,?_⟩
    intro t hut
    by_cases he : t.val=m u
    · have ht : t=⟨m u,hMuOut⟩ := Subtype.ext he
      rw [ht]
    · have htF : F.Adj u t.val := ⟨hut,he⟩
      exact minimum_even_mixed_pair_bypass_of_complete_factor_orbit G F M
        hdecomp hdis hreg hMdeg hMinv r hr hg p hp (hm u) hut rfl htF
        (hall u (m u) t.val (hm u) hut (fun h => he h.symm)) (hcomplete u t.val htF)
        hMuOut t.property
  · have hMuMem : m u∈p.support := by
      by_contra hmem
      exact hMuOut hmem
    obtain ⟨i,hi',hip⟩ := Walk.mem_support_iff_exists_getVert.mp hMuMem
    have hd := geodesic_dist_getVert p hp 0 i (by omega) hip
    have hdi : G.dist u (m u)=i := by
      simpa only [Walk.getVert_zero,hi',Nat.dist_zero_left] using hd
    have hi1 : i=1 := by rw [SimpleGraph.dist_eq_one_iff_adj.mpr (hm u)] at hdi; omega
    have hfirst : p.getVert 1=m u := by simpa only [hi1] using hi'
    let N := G.neighborFinset u \ p.support.toFinset
    have hn : 0<N.card := by
      change 0<(G.neighborFinset u \ p.support.toFinset).card
      have hh := surviving_neighbours_card_ge_degree_sub_one p hp
      have hu3 := hreg u
      omega
    obtain ⟨s,hs⟩ := Finset.card_pos.mp hn
    have hus : G.Adj u s := (G.mem_neighborFinset u s).mp (Finset.mem_sdiff.mp hs).1
    have hsout : s∉p.support := fun h => (Finset.mem_sdiff.mp hs).2 (List.mem_toFinset.mpr h)
    refine ⟨⟨s,hsout⟩,?_⟩
    intro t hut
    by_cases hst : s=t.val
    · have ht : t=⟨s,hsout⟩ := Subtype.ext hst.symm
      rw [ht]
    · exact even_factor_pair_bypass_after_matching_first_edge G hreg r hr hg m hm hi heq
        hswap p hp hfirst hus hut hsout t.property (hall u s t.val hus hut hst)

#print axioms hasGeodesicDeletion_of_full_even_links_matching_local_swap
end GillibertGeodesicDeletion
