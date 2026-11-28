import GeodesicNeighbourBound
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- A shortest walk cannot contain all three vertices of a triangle. -/
theorem geodesic_triangle_has_survivor
    {V : Type*} {G : SimpleGraph V} {u v a b c : V}
    (p : G.Walk u v) (hp : p.length=G.dist u v)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) :
    a ∉ p.support ∨ b ∉ p.support ∨ c ∉ p.support := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨i,hi,hil⟩ := Walk.mem_support_iff_exists_getVert.mp hn.1
  obtain ⟨j,hj,hjl⟩ := Walk.mem_support_iff_exists_getVert.mp hn.2.1
  obtain ⟨k,hk,hkl⟩ := Walk.mem_support_iff_exists_getVert.mp hn.2.2
  have dij : Nat.dist i j=1 := by
    rw [← geodesic_dist_getVert p hp i j hil hjl,hi,hj]
    exact SimpleGraph.dist_eq_one_iff_adj.mpr hab
  have dik : Nat.dist i k=1 := by
    rw [← geodesic_dist_getVert p hp i k hil hkl,hi,hk]
    exact SimpleGraph.dist_eq_one_iff_adj.mpr hac
  have djk : Nat.dist j k=1 := by
    rw [← geodesic_dist_getVert p hp j k hjl hkl,hj,hk]
    exact SimpleGraph.dist_eq_one_iff_adj.mpr hbc
  simp only [Nat.dist] at dij dik djk
  omega

/-- Counting cyclic windows of size three gives at least three survivors
on a cycle of length at least seven. No shortest-path hypothesis is hidden:
the required window coverage is explicit. -/
theorem cyclic_window_coverage_card_ge_three
    {n : ℕ} [NeZero n] (hn : 7≤n) (T : Finset (ZMod n))
    (hcover : ∀ z : ZMod n,z∈T ∨ z+1∈T ∨ z+2∈T) :
    3≤T.card := by
  classical
  let U := T.image (fun z => z-1)
  let W := T.image (fun z => z-2)
  have hsub : (Finset.univ : Finset (ZMod n)) ⊆ T∪U∪W := by
    intro z _
    rcases hcover z with h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
    · apply Finset.mem_union_left
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨z+1,h,by simp⟩
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨z+2,h,by simp⟩
  have hcard := Finset.card_le_card hsub
  have hu : U.card≤T.card := Finset.card_image_le
  have hw : W.card≤T.card := Finset.card_image_le
  have htw := Finset.card_union_le (T∪U) W
  have htu := Finset.card_union_le T U
  have hncard : (Finset.univ : Finset (ZMod n)).card=n := by simp
  omega

/-- A gap between successive members of a periodically covered subset
has length at most three. This also applies to a wrap gap after lifting
cyclic coordinates to the integers. -/
theorem gap_le_three_of_window_coverage
    (P : ℤ→Prop) (hcover : ∀ z,P z ∨ P (z+1) ∨ P (z+2))
    (a b : ℤ) (hgap : ∀ z,a<z → z<b → ¬ P z) : b≤a+3 := by
  by_contra hn
  rcases hcover (a+1) with h | h | h
  · exact hgap (a+1) (by omega) (by omega) h
  · exact hgap (a+1+1) (by omega) (by omega) h
  · exact hgap (a+1+2) (by omega) (by omega) h

/-- Every cyclic three-window has a surviving vertex when unit and
double-unit steps are graph edges. -/
theorem cyclic_geodesic_window_has_survivor
    {n : ℕ} [NeZero n] (G : SimpleGraph (ZMod n))
    (hstep1 : ∀ z,G.Adj z (z+1))
    (hstep2 : ∀ z,G.Adj z (z+2))
    {u v : ZMod n} (p : G.Walk u v) (hp : p.length=G.dist u v)
    (z : ZMod n) :
    z∉p.support ∨ z+1∉p.support ∨ z+2∉p.support := by
  apply geodesic_triangle_has_survivor p hp (hstep1 z) (hstep2 z)
  convert hstep1 (z+1) using 1
  ring

/-- In particular at least three vertices remain, including at the
smallest possible Haar half-square order seven. -/
theorem cyclic_geodesic_survivors_card_ge_three
    {n : ℕ} [NeZero n] (hn : 7≤n) (G : SimpleGraph (ZMod n))
    (hstep1 : ∀ z,G.Adj z (z+1))
    (hstep2 : ∀ z,G.Adj z (z+2))
    {u v : ZMod n} (p : G.Walk u v) (hp : p.length=G.dist u v) :
    3≤(Finset.univ.filter (fun z => z∉p.support)).card := by
  classical
  apply cyclic_window_coverage_card_ge_three hn
  intro z
  simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using
    cyclic_geodesic_window_has_survivor G hstep1 hstep2 p hp z

/-- The final edge-removal step once a genuine spanning cycle is supplied. -/
theorem connected_delete_edge_of_spanning_cycle
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hcycle : G.IsHamiltonian) (x y : V) :
    (G.deleteEdges {s(x,y)}).Connected := by
  exact hcycle.connected.connected_delete_edge_of_not_isBridge
    (fun hb => hb.not_isHamiltonian hcycle)

#print axioms geodesic_triangle_has_survivor
#print axioms cyclic_window_coverage_card_ge_three
#print axioms gap_le_three_of_window_coverage
#print axioms cyclic_geodesic_window_has_survivor
#print axioms cyclic_geodesic_survivors_card_ge_three
#print axioms connected_delete_edge_of_spanning_cycle
end GillibertGeodesicDeletion
