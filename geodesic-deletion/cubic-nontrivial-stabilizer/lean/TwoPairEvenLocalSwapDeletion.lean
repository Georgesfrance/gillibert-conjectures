import EvenNonFullResidualBypass
import EndpointMatchingRestriction
import MatchingFactorComponent
import MatchingEdgeSwapAvoidance
import ReflectedPrefixUncrossing
import AutomorphismGeodesicDeletion
import CubicFactorComplement

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- Complete even-girth two-pair matching class with actual local
stabilizer movement. Matching and local-link data are explicit here. -/
theorem hasGeodesicDeletion_of_even_two_pair_matching_local_swap
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hreg : ∀ x, G.degree x = 3)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y)
    (r : ℕ) (hr : 2 ≤ r) (hg : G.girth = 2*r)
    (m : V → V) (hm : ∀ x, G.Adj x (m x)) (hi : Function.Involutive m)
    (heq : ∀ (φ : G ≃g G) x, m (φ x) = φ (m x))
    (hMF : ∀ x y, G.Adj x y → y ≠ m x → MinimumCyclePair G x (m x) y)
    (hnonfull : ∀ x, ¬ (∀ s t, G.Adj x s → G.Adj x t → s ≠ t → MinimumCyclePair G x s t))
    (hswap : ∀ x y, G.Adj x y → y ≠ m x →
      ∃ σ : G ≃g G, σ x = x ∧ σ y ≠ y) : HasGeodesicDeletion G := by
  classical
  let M : SimpleGraph V :=
    { Adj := fun x y => y = m x
      symm := ⟨by intro x y h; rw [h,hi x]⟩
      loopless := ⟨by intro x h; exact (hm x).ne h⟩ }
  have hMG : M ≤ G := by
    intro x y h
    change y = m x at h
    simpa only [h] using hm x
  have hMinv : ∀ (φ : G ≃g G) x y, M.Adj (φ x) (φ y) ↔ M.Adj x y := by
    intro φ x y
    change φ y = m (φ x) ↔ y = m x
    rw [heq φ x]
    exact φ.injective.eq_iff
  have hpairdel := connected_matching_factor_subset_complement G M hG hMG hreg hVT hMinv
    m (fun x => rfl) hi (fun _ _ h => h)
  have hdecomp : G = (G \ M) ⊔ M := by
    simpa only [sup_comm] using two_factor_complement_decomposition G M hMG
  have all : ∀ L, ∀ {u v} (p : G.Walk u v), p.length = L → p.length = G.dist u v →
      (G.induce {z | z ∉ p.support}).Connected := by
    intro L
    induction L using Nat.strong_induction_on with
    | h L ih =>
      intro u v p hL hp
      have hmin : ∀ {x y} (q : G.Walk x y), q.length = G.dist x y → q.length < p.length →
          (G.induce {z | z ∉ q.support}).Connected := by
        intro x y q hq hql
        exact ih q.length (by omega) q rfl hq
      by_contra hbad
      cases p with
      | nil =>
        apply hbad
        apply hpairdel u {z | z ∈ (Walk.nil : G.Walk u u).support}
        intro z hz
        exact Or.inl (by simpa using hz)
      | @cons u a v hua q =>
        have hq := SimpleGraph.length_eq_dist_of_subwalk hp (q.isSubwalk_cons hua)
        have htail := hmin q hq (by simp)
        have hMa : M.Adj u a := first_edge_matching_of_failed_geodesic_deletion G (G \ M) M
          hdecomp (hreg u) (m u) rfl (fun _ h => h)
          (by
            intro x y hx hy
            change x = m u at hx
            have hne : y ≠ m u := hy.2
            simpa only [hx] using hMF u y hy.1 hne)
          r hr hg (hnonfull u) hua q hp htail hbad
        have hfirst : a = m u := hMa
        cases q with
        | nil =>
          apply hbad
          apply hpairdel u {z | z ∈ (Walk.cons hua Walk.nil).support}
          intro z hz
          simp only [Walk.support_cons,Walk.support_nil,List.mem_cons,List.not_mem_nil,or_false] at hz
          rcases hz with he | he
          · exact Or.inl he
          · exact Or.inr (he.trans hfirst)
        | @cons a b v hab t =>
          have houtside : u ∉ (Walk.cons hab t).support :=
            ((Walk.cons_isPath_iff hua _).mp ((Walk.cons hua (Walk.cons hab t)).isPath_of_length_eq_dist hp)).2
          have hub : u ≠ b := by
            intro he
            exact houtside (by simpa only [he,Walk.getVert_cons_succ,Walk.getVert_zero] using
              (Walk.cons hab t).getVert_mem_support 1)
          obtain ⟨z,haz,hzu,hzb,_⟩ := even_third_neighbour_of_degree_three G a u b
            (hreg a) hua.symm hab hub
          have hma : m a = u := by rw [hfirst,hi u]
          have hpair : MinimumCyclePair G a u z := by
            simpa only [hma] using hMF a z haz (by simpa only [hma] using hzu)
          obtain ⟨y,huy,hy,hz,hreach⟩ := residual_minimum_even_cycle_bypass_across_first_edge G
            (hreg a) r hr hg (hnonfull a) hua (Walk.cons hab t) hp z haz
            (by simpa only [Walk.getVert_cons_succ,Walk.getVert_zero] using hzb) hpair
          have hym : y ≠ m u := by
            intro he
            apply hy
            have hya : y = a := he.trans hfirst.symm
            simp [hya]
          obtain ⟨σ,hσ,hσy⟩ := hswap u y huy hym
          obtain ⟨φ,hφ,hφm,hφavoid⟩ := matching_edge_swap_avoiding_vertex G hVT m hi heq u b y σ hσ hσy
          have hsource : φ u = a := hφ.trans hfirst.symm
          have hφa : φ a = u := by rw [hfirst]; exact hφm
          let P := Walk.cons hua (Walk.cons hab t)
          let Q : G.Walk a (φ v) := (P.map φ.toHom).copy hsource rfl
          have hQgeo : Q.length = G.dist a (φ v) := by
            simpa only [Q,Walk.length_copy,hsource] using automorphism_map_geodesic G φ P hp
          have hQlen : Q.length = P.length := by simp [Q]
          have hrev : ∀ i, i ≤ 1 → Q.getVert i = P.getVert (1-i) := by
            intro i hi
            have hh : i=0 ∨ i=1 := by omega
            rcases hh with rfl | rfl <;> simp [Q,P,hφa]
          have hbadQ : ¬ (G.induce {z | z ∉ Q.support}).Connected := by
            have hh := mt (connected_geodesic_complement_map_iff G φ P).mpr hbad
            have hs : {z | z ∉ Q.support} = {z | z ∉ (P.map φ.toHom).support} := by ext z; simp [Q]
            rw [hs]
            exact hh
          have hneq : Q.getVert (1+1) ≠ y := by simpa [Q,P] using hφavoid
          exact minimum_bad_geodesics_cannot_reverse_initial_arc G hreg P hp 1 (by omega) (by simp [P])
            hmin hbad Q hQgeo hQlen hrev hbadQ hy hz huy haz hreach hneq
  intro u v p _ hp
  exact all p.length p rfl hp

#print axioms hasGeodesicDeletion_of_even_two_pair_matching_local_swap
end GillibertGeodesicDeletion
