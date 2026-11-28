import Mathlib

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- Every subsegment of a shortest walk realizes the difference of its indices. -/
theorem geodesic_dist_getVert {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.length = G.dist u v)
    (i j : ℕ) (hi : i ≤ p.length) (hj : j ≤ p.length) :
    G.dist (p.getVert i) (p.getVert j) = Nat.dist i j := by
  wlog hij : i ≤ j generalizing i j
  · rw [SimpleGraph.dist_comm, Nat.dist_comm]
    exact this j i hj hi (by omega)
  have hsub := ((p.drop i).isSubwalk_take (j-i)).trans (p.isSubwalk_drop i)
  have hd := SimpleGraph.length_eq_dist_of_subwalk hp hsub
  have hdiff : j-i ≤ p.length-i := by omega
  simpa [Walk.take_length, Walk.drop_length, Nat.min_eq_left hdiff,
    Walk.drop_getVert, Nat.add_sub_of_le hij, Nat.dist_eq_sub_of_le hij] using hd.symm

/-- A finite set of natural indices with pairwise distance at most two has at most three members. -/
theorem card_le_three_of_index_diameter (s : Finset ℕ)
    (h : ∀ i ∈ s, ∀ j ∈ s, Nat.dist i j ≤ 2) : s.card ≤ 3 := by
  by_cases hs : s.Nonempty
  · let m := s.min' hs
    have hm : m ∈ s := Finset.min'_mem s hs
    have hsub : s ⊆ Finset.Icc m (m + 2) := by
      intro j hj
      have hlow : m ≤ j := Finset.min'_le s j hj
      have hd := h j hj m hm
      simp only [Nat.dist_comm j m, Nat.dist_eq_sub_of_le hlow] at hd
      exact Finset.mem_Icc.mpr ⟨hlow, by omega⟩
    have hc := Finset.card_le_card hsub
    simp only [Nat.card_Icc] at hc
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

/-- An isometrically indexed path has at most three neighbours of any fixed vertex.
The assumption is exactly the subpath-distance property of a geodesic.
No transitivity or finiteness of the ambient graph is required. -/
theorem neighbour_indices_card_le_three {V : Type*} (G : SimpleGraph V)
    {n : ℕ} (p : Fin n → V)
    (hmetric : ∀ i j, G.dist (p i) (p j) = Nat.dist i.val j.val) (x : V)
    (s : Finset (Fin n)) (hs : ∀ i ∈ s, G.Adj x (p i)) : s.card ≤ 3 := by
  classical
  have hindices : (s.image Fin.val).card ≤ 3 := by
    apply card_le_three_of_index_diameter
    intro a ha b hb
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    have hai : G.Adj x (p i) := hs i hi
    have haj : G.Adj x (p j) := hs j hj
    have hd := G.dist_le (Walk.cons hai.symm (Walk.cons haj Walk.nil))
    simpa [hmetric] using hd
  simpa only [Finset.card_image_of_injective s Fin.val_injective] using hindices

/-- Catalogue-compatible shortest-walk version of the three-neighbour bound. -/
theorem shortest_walk_neighbour_indices_card_le_three {V : Type*}
    {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (hp : p.length = G.dist u v) (x : V)
    (s : Finset (Fin (p.length+1)))
    (hs : ∀ i ∈ s, G.Adj x (p.getVert i.val)) : s.card ≤ 3 := by
  apply neighbour_indices_card_le_three G (fun i : Fin (p.length+1) => p.getVert i.val)
    (fun i j => geodesic_dist_getVert p hp i.val j.val (by omega) (by omega)) x s hs

/-- Deleting a geodesic cannot isolate a vertex of ambient degree at least four.
In fact every such vertex, on or off the path, has a neighbour outside its support. -/
theorem exists_neighbour_outside_of_degree_ge_four {V : Type*}
    {G : SimpleGraph V} [G.LocallyFinite] {u v : V} (p : G.Walk u v)
    (hp : p.length = G.dist u v) (x : V) (hx : 4 ≤ G.degree x) :
    ∃ y, G.Adj x y ∧ y ∉ p.support := by
  classical
  by_contra h
  have hall : ∀ y, G.Adj x y → y ∈ p.support := by
    intro y hy
    by_contra hnot
    exact h ⟨y, hy, hnot⟩
  let s : Finset (Fin (p.length+1)) := Finset.univ.filter fun i => G.Adj x (p.getVert i.val)
  have hs : s.card ≤ 3 := shortest_walk_neighbour_indices_card_le_three p hp x s (by
    intro i hi
    exact (Finset.mem_filter.mp hi).2)
  have hsub : G.neighborFinset x ⊆ s.image (fun i => p.getVert i.val) := by
    intro y hy
    have hadj := (G.mem_neighborFinset x y).mp hy
    obtain ⟨n, hn, hnle⟩ := Walk.mem_support_iff_exists_getVert.mp (hall y hadj)
    let i : Fin (p.length+1) := ⟨n, by omega⟩
    apply Finset.mem_image.mpr
    refine ⟨i, ?_, hn⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [i, hn] using hadj⟩
  have hc := (Finset.card_le_card hsub).trans (Finset.card_image_le)
  have : G.degree x ≤ 3 := hc.trans hs
  omega

#print axioms geodesic_dist_getVert
#print axioms card_le_three_of_index_diameter
#print axioms neighbour_indices_card_le_three
#print axioms shortest_walk_neighbour_indices_card_le_three
#print axioms exists_neighbour_outside_of_degree_ge_four
end GillibertGeodesicDeletion
