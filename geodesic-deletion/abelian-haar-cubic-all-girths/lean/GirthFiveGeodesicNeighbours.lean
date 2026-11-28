import OddGirthBypass

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- In ordinary girth at least five, a vertex outside a shortest walk
cannot have two distinct neighbours on the walk. No symmetry is assumed. -/
theorem shortest_walk_outside_neighbour_indices_unique_of_girth_ge_five
    {V : Type*} {G : SimpleGraph V} {u v x : V}
    (p : G.Walk u v) (hp : p.length = G.dist u v)
    (hg : 5 ≤ G.girth) (hx : x ∉ p.support)
    (i j : ℕ) (hi : i ≤ p.length) (hj : j ≤ p.length)
    (hai : G.Adj x (p.getVert i)) (haj : G.Adj x (p.getVert j)) : i = j := by
  classical
  wlog hij : i ≤ j generalizing i j
  · exact (this j i hj hi haj hai (by omega)).symm
  by_contra hne
  have hvne : p.getVert i ≠ p.getVert j := by
    intro he
    have h := geodesic_dist_getVert p hp i j hi hj
    rw [he, SimpleGraph.dist_self] at h
    rw [Nat.dist_eq_sub_of_le hij] at h
    exact hne (by omega)
  let q : G.Walk (p.getVert i) (p.getVert j) :=
    Walk.cons hai.symm (Walk.cons haj Walk.nil)
  have hq : q.IsPath := by
    simp [q, Walk.cons_isPath_iff, hvne, hai.ne.symm, haj.ne]
  have hd : j-i ≤ 2 := by
    have h := G.dist_le q
    rw [geodesic_dist_getVert p hp i j hi hj, Nat.dist_eq_sub_of_le hij] at h
    simpa [q] using h
  let t := (p.drop i).take (j-i)
  have hend : (p.drop i).getVert (j-i) = p.getVert j := by
    rw [Walk.drop_getVert, Nat.add_sub_of_le hij]
  let s : G.Walk (p.getVert i) (p.getVert j) := t.copy rfl hend
  have hsub := ((p.drop i).isSubwalk_take (j-i)).trans (p.isSubwalk_drop i)
  have hshort := SimpleGraph.length_eq_dist_of_subwalk hp hsub
  have hs : s.IsPath := by
    simpa [s] using t.isPath_of_length_eq_dist hshort
  have hslen : s.length = j-i := by
    simp [s, t, Walk.take_length, Walk.drop_length, Nat.min_eq_left (show j-i ≤ p.length-i by omega)]
  have heq : s = q := paths_eq_of_sum_length_lt_girth hs hq (by
    rw [hslen]
    simp only [q, Walk.length_cons, Walk.length_nil]
    omega)
  have hxs : x ∈ s.support := by rw [heq]; simp [q]
  have hxt : x ∈ t.support := by simpa [s] using hxs
  exact hx (hsub.support_subset hxt)

theorem shortest_walk_outside_neighbours_unique_of_girth_ge_five
    {V : Type*} {G : SimpleGraph V} {u v x y z : V}
    (p : G.Walk u v) (hp : p.length = G.dist u v)
    (hg : 5 ≤ G.girth) (hx : x ∉ p.support)
    (hy : y ∈ p.support) (hz : z ∈ p.support)
    (hxy : G.Adj x y) (hxz : G.Adj x z) : y = z := by
  obtain ⟨i,hi,hil⟩ := Walk.mem_support_iff_exists_getVert.mp hy
  obtain ⟨j,hj,hjl⟩ := Walk.mem_support_iff_exists_getVert.mp hz
  have hij := shortest_walk_outside_neighbour_indices_unique_of_girth_ge_five
    p hp hg hx i j hil hjl (by simpa [hi] using hxy) (by simpa [hj] using hxz)
  exact hi.symm.trans ((congrArg p.getVert hij).trans hj)

/-- The complement of a shortest walk has minimum degree at least two
when ordinary girth is at least five and ambient degree is at least three.
Stated as explicit surviving neighbours, avoiding hidden connectivity assumptions. -/
theorem two_surviving_neighbours_of_girth_ge_five
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v x : V}
    (p : G.Walk u v) (hp : p.length = G.dist u v)
    (hg : 5 ≤ G.girth) (hx : x ∉ p.support) (hdeg : 3 ≤ G.degree x) :
    ∃ a b, G.Adj x a ∧ G.Adj x b ∧ a ≠ b ∧ a ∉ p.support ∧ b ∉ p.support := by
  classical
  let S := (G.neighborFinset x).filter fun y => y ∈ p.support
  let T := (G.neighborFinset x).filter fun y => y ∉ p.support
  have hs : S.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha,has⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb,hbs⟩ := Finset.mem_filter.mp hb
    exact shortest_walk_outside_neighbours_unique_of_girth_ge_five p hp hg hx has hbs
      ((G.mem_neighborFinset x a).mp ha) ((G.mem_neighborFinset x b).mp hb)
  have hcount : S.card + T.card = G.degree x := by
    simpa only [S,T,SimpleGraph.card_neighborFinset_eq_degree] using
      (Finset.card_filter_add_card_filter_not (s := G.neighborFinset x)
        (fun y => y ∈ p.support))
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (show 1 < T.card by omega)
  obtain ⟨ha,has⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb,hbs⟩ := Finset.mem_filter.mp hb
  exact ⟨a,b,(G.mem_neighborFinset x a).mp ha,(G.mem_neighborFinset x b).mp hb,hab,has,hbs⟩

#print axioms two_surviving_neighbours_of_girth_ge_five
#print axioms shortest_walk_outside_neighbour_indices_unique_of_girth_ge_five
end GillibertGeodesicDeletion
