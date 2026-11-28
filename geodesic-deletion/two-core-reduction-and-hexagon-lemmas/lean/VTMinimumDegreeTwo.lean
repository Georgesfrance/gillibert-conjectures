import GenericVTNoCutVertex

namespace GillibertGeodesicDeletion
open SimpleGraph

private theorem vtmin_neighbour_of_reachable_ne {V : Type*} {G : SimpleGraph V}
    {u v : V} (h : G.Reachable u v) (hne : u ≠ v) : ∃ a, G.Adj u a := by
  obtain ⟨p⟩ := h
  cases p with
  | nil => exact (hne rfl).elim
  | cons hua p => exact ⟨_,hua⟩

/-- Finite connected VT graphs with at least three vertices have two
distinct neighbours at every vertex. No geodesic-deletion hypothesis is used. -/
theorem two_distinct_neighbours_of_finite_connected_vertex_transitive
    {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.Connected)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y) (hcard : 3 ≤ Fintype.card V) (u : V) :
    ∃ a b, G.Adj u a ∧ G.Adj u b ∧ a ≠ b := by
  classical
  have hpos : 0 < (Finset.univ.erase u : Finset V).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ u),Finset.card_univ]
    omega
  obtain ⟨v,hv⟩ := Finset.card_pos.mp hpos
  have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
  let : Nontrivial V := ⟨⟨u,v,hvu.symm⟩⟩
  obtain ⟨a,hua⟩ := vtmin_neighbour_of_reachable_ne (hG.preconnected u v) hvu.symm
  have ha : a ∈ (Finset.univ.erase u : Finset V) :=
    Finset.mem_erase.mpr ⟨hua.ne.symm,Finset.mem_univ a⟩
  let S : Finset V := (Finset.univ.erase u).erase a
  have hScard : S.card = Fintype.card V - 2 := by
    dsimp [S]
    rw [Finset.card_erase_of_mem ha,Finset.card_erase_of_mem (Finset.mem_univ u),Finset.card_univ]
    omega
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have hwa : w ≠ a := (Finset.mem_erase.mp hw).1
  have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
  have hconn := connected_vertex_complement_of_vertex_transitive G hG hVT a
  let uu : {z | z ≠ a} := ⟨u,hua.ne⟩
  let ww : {z | z ≠ a} := ⟨w,hwa⟩
  have hne : uu ≠ ww := by
    intro he
    exact hwu (congrArg Subtype.val he).symm
  obtain ⟨b,hub⟩ := vtmin_neighbour_of_reachable_ne (hconn.preconnected uu ww) hne
  exact ⟨a,b.val,hua,hub,b.property.symm⟩

theorem degree_ge_two_of_finite_connected_vertex_transitive
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y)
    (hcard : 3 ≤ Fintype.card V) (u : V) : 2 ≤ G.degree u := by
  classical
  obtain ⟨a,b,hua,hub,hab⟩ :=
    two_distinct_neighbours_of_finite_connected_vertex_transitive G hG hVT hcard u
  have hsub : ({a,b} : Finset V) ⊆ G.neighborFinset u := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · simpa using hua
    · simpa using hub
  have hh := Finset.card_le_card hsub
  have htwo : ({a,b} : Finset V).card = 2 := by simp [hab]
  rw [htwo] at hh
  simpa only [SimpleGraph.card_neighborFinset_eq_degree] using hh

#print axioms two_distinct_neighbours_of_finite_connected_vertex_transitive
#print axioms degree_ge_two_of_finite_connected_vertex_transitive
end GillibertGeodesicDeletion
