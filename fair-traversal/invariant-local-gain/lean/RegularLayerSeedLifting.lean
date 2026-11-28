import RegularLayerSeedExtension

/-!
Locally certified general layer lifting for invariant
weighted complete graphs. All published modules are unchanged.
-/

namespace GillibertFairTraversal.RegularLayerLifting

open SimpleGraph CompleteHeavyPath RegularLayerExtension

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (F J : SimpleGraph V) [DecidableRel F.Adj] [DecidableRel J.Adj]

omit [DecidableRel F.Adj] in
/-- At a supported endpoint, degree larger than the path length forces
an adjacent vertex outside the support. -/
theorem fresh_J_neighbour_of_degree_gt {f j : ℕ}
    (hJ : ∀ x, J.degree x = j) (hfj : f < j)
    {u v : V} (q : F.Walk u v) (hq : q.IsPath) (hlen : q.length = f) :
    ∃ x, x ∉ q.support ∧ J.Adj v x := by
  classical
  by_contra hnone
  have hs : J.neighborFinset v ⊆ q.support.toFinset.erase v := by
    intro x hx
    have hvx := (J.mem_neighborFinset v x).mp hx
    have hmem : x ∈ q.support := by
      by_contra hnot
      exact hnone ⟨x, hnot, hvx⟩
    exact Finset.mem_erase.mpr ⟨hvx.ne.symm, by simpa using hmem⟩
  have hc : (q.support.toFinset.erase v).card = f := by
    rw [Finset.card_erase_of_mem (by simp),
      List.toFinset_card_of_nodup hq.support_nodup, Walk.length_support, hlen]
    omega
  have hle := Finset.card_le_card hs
  rw [J.card_neighborFinset_eq_degree, hJ, hc] at hle
  omega

/-- Every chosen fresh vertex has a fresh F-neighbour in the critical case,
not just some unspecified pair of fresh vertices. -/
theorem fresh_F_neighbour_of_seed_degree_eq {f : ℕ}
    (hF : ∀ x, F.degree x = f) (hf : 1 ≤ f) {a b u v : V}
    {p : F.Walk a b} {q : F.Walk u v} (hq : IsSeedLongest F p q)
    (hlen : q.length = f) {x : V} (hx : x ∉ q.support) :
    ∃ y, y ∉ q.support ∧ F.Adj x y := by
  classical
  have huv : u ≠ v := by
    intro he
    have hnil := hq.2.1.nil_iff_eq.mpr he
    cases hnil
    simp only [Walk.length_nil] at hlen
    omega
  by_contra hnone
  have hs : F.neighborFinset x ⊆ (q.support.toFinset.erase u).erase v := by
    intro y hy
    have hxy : F.Adj x y := (F.mem_neighborFinset x y).mp hy
    have hymem : y ∈ q.support := by
      by_contra hyfresh
      exact hnone ⟨y, hyfresh, hxy⟩
    have hyu : y ≠ u := by
      intro he
      subst y
      exact hx (seed_longest_start_neighbours F hq hxy.symm)
    have hyv : y ≠ v := by
      intro he
      subst y
      exact hx (seed_longest_end_neighbours F hq hxy.symm)
    exact Finset.mem_erase.mpr ⟨hyv, Finset.mem_erase.mpr ⟨hyu, by simpa using hymem⟩⟩
  have hu : u ∈ q.support.toFinset := by simp
  have hv : v ∈ q.support.toFinset.erase u := by simp [huv.symm]
  have hc : ((q.support.toFinset.erase u).erase v).card = f - 1 := by
    rw [Finset.card_erase_of_mem hv, Finset.card_erase_of_mem hu,
      List.toFinset_card_of_nodup hq.2.1.support_nodup, Walk.length_support, hlen]
    omega
  have hle := Finset.card_le_card hs
  rw [F.card_neighborFinset_eq_degree, hF, hc] at hle
  omega

/-- Safely raise a seed into the NEXT regular layer, retaining it as an
actual subwalk and acquiring a degree-plus-one surplus in the old layer.
No arbitrary complete-graph join is used; the new path lies inside J. -/
theorem exists_lifted_seed {f j : ℕ}
    (hF : ∀ x, F.degree x = f) (hJ : ∀ x, J.degree x = j)
    (hf : 1 ≤ f) (hfj : f < j) (hFJ : F ≤ J)
    {a b : V} (p : F.Walk a b) (hp : p.IsPath) :
    ∃ (u v : V) (r : J.Walk u v), r.IsPath ∧
      (p.mapLe hFJ).IsSubwalk r ∧
      f + 1 ≤ (r.edges.filter fun e => e ∈ F.edgeSet).length := by
  classical
  obtain ⟨u, v, q, hq⟩ := exists_seed_longest F p hp
  have hqmap : (q.mapLe hFJ).IsPath := by
    apply Walk.IsPath.mk'
    simpa only [Walk.support_mapLe_eq_support] using hq.2.1.support_nodup
  have hsub : (p.mapLe hFJ).IsSubwalk (q.mapLe hFJ) :=
    hq.1.map (.ofLE hFJ)
  have hcountq : (q.edges.filter fun e => e ∈ F.edgeSet).length = q.length := by
    simpa only [heavyCount, Walk.edges_mapLe_eq_edges] using heavyCount_mapLe F q
  have hdeg := seed_longest_degree_le_length F hq
  rw [hF] at hdeg
  by_cases hlong : f + 1 ≤ q.length
  · refine ⟨u, v, q.mapLe hFJ, hqmap, hsub, ?_⟩
    simpa only [Walk.edges_mapLe_eq_edges, hcountq] using hlong
  have hlen : q.length = f := by omega
  obtain ⟨x, hx, hvx⟩ := fresh_J_neighbour_of_degree_gt F J hJ hfj q hq.2.1 hlen
  obtain ⟨y, hy, hxy⟩ := fresh_F_neighbour_of_seed_degree_eq F hF hf hq hlen hx
  have hxyJ : J.Adj x y := hFJ hxy
  let r := ((q.mapLe hFJ).concat hvx).concat hxyJ
  have hfirst : ((q.mapLe hFJ).concat hvx).IsPath :=
    hqmap.concat (by simpa only [Walk.support_mapLe_eq_support] using hx) hvx
  have hr : r.IsPath := by
    apply hfirst.concat _ hxyJ
    simp only [Walk.support_concat, List.mem_append, List.mem_singleton,
      Walk.support_mapLe_eq_support, not_or]
    exact ⟨hy, hxy.ne.symm⟩
  have hnotvx : ¬F.Adj v x := fun h => hx (seed_longest_end_neighbours F hq h)
  refine ⟨u, y, r, hr, (hsub.concat hvx).concat hxyJ, ?_⟩
  simp only [r, Walk.edges_concat, Walk.edges_mapLe_eq_edges]
  simp [hnotvx, hxy, hcountq, hlen]

end GillibertFairTraversal.RegularLayerLifting

#print axioms GillibertFairTraversal.RegularLayerLifting.exists_lifted_seed
