import AutomorphismGeodesicDeletion
import GeodesicNeighbourBound

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- A finite nontrivial connected graph has a vertex whose deletion
leaves a connected nonempty graph: take a farthest vertex from a root. -/
theorem exists_connected_vertex_complement
    {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) (hG : G.Connected) :
    ∃ x, (G.induce {z | z ≠ x}).Connected := by
  classical
  obtain ⟨r⟩ := hG.nonempty
  obtain ⟨s,hs⟩ := exists_ne r
  obtain ⟨x,_,hmax⟩ := Finset.exists_max_image Finset.univ
    (fun x => G.dist r x) Finset.univ_nonempty
  have hpos : 0 < G.dist r s := hG.pos_dist_of_ne hs.symm
  have hxr : x ≠ r := by
    intro he
    have hh := hmax s (Finset.mem_univ s)
    rw [he,SimpleGraph.dist_self] at hh
    omega
  refine ⟨x,(SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨⟨r,hxr.symm⟩,?_⟩⟩
  intro w
  obtain ⟨p,hp⟩ := hG.exists_walk_length_eq_dist r w.val
  have havoid : ∀ z ∈ p.support, z ≠ x := by
    intro z hz hzx
    obtain ⟨i,hi,hile⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    have hd := geodesic_dist_getVert p hp 0 i (by omega) hile
    have hd' : G.dist r x = i := by
      simpa [hi,hzx,Nat.dist_eq_sub_of_le (Nat.zero_le i)] using hd
    have hh := hmax w.val (Finset.mem_univ w.val)
    have hiend : i = p.length := by omega
    have hxe : x = w.val := by simpa [hiend,hzx] using hi.symm
    exact w.property hxe.symm
  exact ⟨p.induce {z | z ≠ x} havoid⟩

/-- A finite connected nontrivial vertex-transitive graph has no cut
vertex, with nonemptiness retained in the conclusion. -/
theorem connected_vertex_complement_of_vertex_transitive
    {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) (hG : G.Connected)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y) :
    ∀ x, (G.induce {z | z ≠ x}).Connected := by
  classical
  obtain ⟨v,hv⟩ := exists_connected_vertex_complement G hG
  intro x
  obtain ⟨φ,hφ⟩ := hVT v x
  have hnil : (G.induce {z | z ∉ (Walk.nil : G.Walk v v).support}).Connected := by
    have he : {z | z ∉ (Walk.nil : G.Walk v v).support} = {z | z ≠ v} := by
      ext z
      change (z ∉ [v]) ↔ z ≠ v
      rw [List.mem_singleton]
    rw [he]
    exact hv
  have hh := (connected_geodesic_complement_map_iff G φ (Walk.nil : G.Walk v v)).mp hnil
  have he : {z | z ∉ ((Walk.nil : G.Walk v v).map φ.toHom).support} = {z | z ≠ x} := by
    ext z
    change (z ∉ [φ v]) ↔ z ≠ x
    rw [List.mem_singleton,hφ]
  rw [he] at hh
  exact hh

#print axioms connected_vertex_complement_of_vertex_transitive
end GillibertGeodesicDeletion
