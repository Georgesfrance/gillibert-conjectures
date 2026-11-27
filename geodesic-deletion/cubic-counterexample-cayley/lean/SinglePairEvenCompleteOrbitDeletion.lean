import EvenHalfFactorPrefixExclusion
import EvenFactorHalfPrefixReduction
import CycleMixedOrbitSupply
import MixedCycleExistence
import SingleMinimumPairFirstEdge
import CubicFactorComplement
import GenericVTNoCutVertex

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- Complete single-pair branch in even girth when the canonical factor
darts form one orbit. All mixed-cycle supply and prefix data are derived. -/
theorem hasGeodesicDeletion_of_single_minimum_even_pair_complete_factor_orbits
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hreg : ∀ x, G.degree x = 3)
    (r : ℕ) (hr : 2 ≤ r) (hg : G.girth = 2*r)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y)
    (hSingle : HasSingleMinimumCyclePair G)
    (hcomplete : ∀ u t, (minimumCycleFactor G).Adj u t → ∀ x y,
      (minimumCycleFactor G).Adj x y → NeighbourInAutomorphismOrbit G u t x y) :
    HasGeodesicDeletion G := by
  classical
  let F := minimumCycleFactor G
  let M := G \ F
  have hFG : F ≤ G := minimumCycleFactor_le G
  have hFdeg : ∀ x, F.degree x = 2 := minimumCycleFactor_degree_two_of_single_pair G hSingle
  have hMdeg : ∀ x, M.degree x = 1 := cubic_two_factor_complement_degree_one G F hFG hreg hFdeg
  let : Nontrivial V := by
    obtain ⟨x⟩ := hG.nonempty
    obtain ⟨y,hxy,_⟩ := degree_eq_one_iff_existsUnique_adj.mp (hMdeg x)
    exact ⟨⟨x,y,hxy.1.ne⟩⟩
  have hdecomp : G = F ⊔ M := two_factor_complement_decomposition G F hFG
  have hdis : ∀ x y, M.Adj x y → ¬ F.Adj x y := two_factor_complement_disjoint G F
  have hFinv := minimumCycleFactor_invariant G
  have hMinv := two_factor_complement_invariant G F hFinv
  have hFmin : ∀ x (c : F.Walk x x), c.IsCycle → c.length = G.girth := by
    intro x c hc
    exact minimumCycleFactor_cycles_have_minimum_length G hSingle x c hc
  have hunique : ∀ x y z, M.Adj x y → M.Adj x z → y = z := by
    intro x y z hxy hxz
    obtain ⟨m,_,hm⟩ := degree_eq_one_iff_existsUnique_adj.mp (hMdeg x)
    exact (hm y hxy).trans (hm z hxz).symm
  let : Nonempty V := hG.nonempty
  have hMG : M ≤ G := by intro x y h; exact h.1
  have hFneigh : ∀ x, ∃ y, F.Adj x y := by
    intro x
    have hh : 0 < (F.neighborFinset x).card := by simp [hFdeg]
    obtain ⟨y,hy⟩ := Finset.card_pos.mp hh
    exact ⟨y,(F.mem_neighborFinset x y).mp hy⟩
  have hMneigh : ∀ x, ∃ y, M.Adj x y := by
    intro x
    obtain ⟨y,hy,_⟩ := degree_eq_one_iff_existsUnique_adj.mp (hMdeg x)
    exact ⟨y,hy⟩
  obtain ⟨h,w,d,hd,hdmixed,hdlen,hminimum⟩ := exists_minimum_cycle_using_matching
    G F M hFG hMG (fun x y hF hM => hdis x y hM hF) hFneigh hMneigh
  have all : ∀ n, ∀ {u v} (p : G.Walk u v), p.length = n → p.length = G.dist u v →
      (G.induce {z | z ∉ p.support}).Connected := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro u v p hn hp
      have hmin : ∀ {x y} (r : G.Walk x y), r.length = G.dist x y → r.length < p.length →
          (G.induce {z | z ∉ r.support}).Connected := by
        intro x y r hr hrl
        exact ih r.length (by omega) r rfl hr
      by_contra hbad
      cases p with
      | nil =>
        apply hbad
        have hs : {z | z ∉ (Walk.nil : G.Walk u u).support} = {z | z ≠ u} := by
          ext z
          simp
        rw [hs]
        exact connected_vertex_complement_of_vertex_transitive G hG hVT u
      | @cons u a v hua q =>
        have hq := SimpleGraph.length_eq_dist_of_subwalk hp (q.isSubwalk_cons hua)
        have htail := hmin q hq (by simp)
        have hfirstF : F.Adj u a := first_edge_canonical_factor_of_failed_geodesic_deletion
          G hreg hSingle r hr hg hua q hp htail hbad
        have hMF : ∀ s t (hsout : s ∉ (q.cons hua).support) (htout : t ∉ (q.cons hua).support),
            M.Adj u s → F.Adj u t →
            (G.induce {z | z ∉ (q.cons hua).support}).Reachable ⟨s,hsout⟩ ⟨t,htout⟩ := by
          intro s t hsout htout hMs hFt
          by_contra hno
          have hus := hMG hMs
          have hut := hFG hFt
          obtain ⟨b,hb,hblen⟩ := cycle_using_matching_supplies_complete_source_pair
            G F M hdecomp hMdeg hMinv hdis u s t hus hut hMs hFt
            (hcomplete u t hFt) d hd hdmixed
          have hhalf := complete_orbit_failed_mixed_bypass_has_half_factor_prefix G F M
            hdecomp hdis hreg hMdeg hMinv G.girth hFmin h hminimum (q.cons hua) hp
            hus hut hMs hFt (hcomplete u t hFt) hsout htout hno b hb (hblen.trans hdlen)
          have hNoHalf := minimum_bad_geodesic_no_even_half_factor_prefix_of_complete_orbits
            G F hG hFG hreg hFdeg hVT hFinv r hg hFmin hcomplete (q.cons hua) hp hmin hbad
          exact hNoHalf (by simpa only [hg] using hhalf)
        let N := G.neighborFinset u \ (q.cons hua).support.toFinset
        have hnN : 0 < N.card := by
          have hh := surviving_neighbours_card_ge_degree_sub_one (q.cons hua) hp
          have hd := hreg u
          change 0 < (G.neighborFinset u \ (q.cons hua).support.toFinset).card
          omega
        obtain ⟨s,hs⟩ := Finset.card_pos.mp hnN
        have hus : G.Adj u s := (G.mem_neighborFinset u s).mp (Finset.mem_sdiff.mp hs).1
        have hsout : s ∉ (q.cons hua).support := fun h =>
          (Finset.mem_sdiff.mp hs).2 (List.mem_toFinset.mpr h)
        have hlocal : ∀ y : {z | z ∉ (q.cons hua).support}, G.Adj u y.val →
            (G.induce {z | z ∉ (q.cons hua).support}).Reachable ⟨s,hsout⟩ y := by
          intro y hy
          by_cases hsy : s = y.val
          · have he : y = ⟨s,hsout⟩ := Subtype.ext hsy.symm
            rw [he]
          have hsdec : F.Adj u s ∨ M.Adj u s := by simpa only [hdecomp,SimpleGraph.sup_adj] using hus
          have hydec : F.Adj u y.val ∨ M.Adj u y.val := by simpa only [hdecomp,SimpleGraph.sup_adj] using hy
          rcases hsdec with hsF | hsM <;> rcases hydec with hyF | hyM
          · exact minimum_even_pair_bypass_of_single_pair G hreg hSingle r hr
              hg (q.cons hua) hp hus hy
              (canonical_factor_neighbour_pair_is_minimum G hSingle u s y.val hsF hyF hsy)
              hsout y.property
          · exact (hMF y.val s y.property hsout hyM hsF).symm
          · exact hMF s y.val hsout y.property hsM hyF
          · exact False.elim (hsy (hunique u s y.val hsM hyM))
        have hu : u ∉ q.support := ((Walk.cons_isPath_iff hua q).mp
          ((q.cons hua).isPath_of_length_eq_dist hp)).2
        have he : insert u {z | z ∉ (q.cons hua).support} = {z | z ∉ q.support} := by
          ext z
          simp only [Set.mem_insert_iff,Set.mem_ofPred,Walk.support_cons,List.mem_cons,not_or]
          constructor
          · rintro (rfl | ⟨_,hz⟩)
            · exact hu
            · exact hz
          · intro hz
            by_cases hzu : z = u
            · exact Or.inl hzu
            · exact Or.inr ⟨hzu,hz⟩
        apply hbad
        apply connected_induce_of_insert_bypass G {z | z ∉ (q.cons hua).support} u
          (by simp) ?_ ⟨s,hsout⟩ hlocal
        rw [he]
        exact htail
  intro u v p _ hp
  exact all p.length p rfl hp

#print axioms hasGeodesicDeletion_of_single_minimum_even_pair_complete_factor_orbits
end GillibertGeodesicDeletion
