import SquareMixedSourceDichotomy
import MutualSquareSourceExclusion
import SingleMinimumPairFirstEdge
import CubicFactorComplement
import GenericVTNoCutVertex

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- Complete single-pair branch in ordinary girth four, with the
canonical square factor and all mixed-cycle supply constructed. -/
theorem hasGeodesicDeletion_of_single_minimum_square_pair
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hreg : ∀ x, G.degree x = 3) (hg : G.girth = 4)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y)
    (hSingle : HasSingleMinimumCyclePair G) : HasGeodesicDeletion G := by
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
  have hFmin : ∀ x (c : F.Walk x x), c.IsCycle → c.length = 4 := by
    intro x c hc
    exact (minimumCycleFactor_cycles_have_minimum_length G hSingle x c hc).trans hg
  have hunique : ∀ x y z, M.Adj x y → M.Adj x z → y = z := by
    intro x y z hxy hxz
    obtain ⟨m,_,hm⟩ := degree_eq_one_iff_existsUnique_adj.mp (hMdeg x)
    exact (hm y hxy).trans (hm z hxz).symm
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
          G hreg hSingle 2 (by omega) (by omega) hua q hp htail hbad
        have hMF : ∀ s t (hsout : s ∉ (q.cons hua).support) (htout : t ∉ (q.cons hua).support),
            M.Adj u s → F.Adj u t →
            (G.induce {z | z ∉ (q.cons hua).support}).Reachable ⟨s,hsout⟩ ⟨t,htout⟩ := by
          intro s t hsout htout hMs hFt
          rcases minimum_bad_square_mixed_source_bypass_or_mutual G F M hG hdecomp hdis
            hreg hFdeg hMdeg hVT hFinv hMinv (by omega) hFmin (q.cons hua) hp hMs hFt
            hsout htout hmin hbad with hr | ⟨f,hf,heq,hmut,hft⟩
          · exact hr
          · exact False.elim (minimum_bad_geodesic_has_no_mutual_square_source G F hG hFG
              hreg hFdeg (by omega) hFmin hVT hFinv f hf heq hmut (q.cons hua) hp
              (by simpa using hfirstF) (by simpa only [hft] using htout) hmin hbad)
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
          · exact minimum_even_pair_bypass_of_single_pair G hreg hSingle 2 (by omega)
              (by omega) (q.cons hua) hp hus hy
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

#print axioms hasGeodesicDeletion_of_single_minimum_square_pair
end GillibertGeodesicDeletion
