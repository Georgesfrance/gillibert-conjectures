import CyclicPowerThreeRobustDeletion
import HamiltonianComplementIso

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- A supplied cyclic labelling of any finite vertex type gives the same
robust complement result as the explicit ZMod theorem. -/
theorem cyclic_cube_labelling_geodesic_complement_isHamiltonian
    {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} [NeZero n] (hn : 7 ≤ n) (G : SimpleGraph V)
    (E : ZMod n ≃ V)
    (hstep1 : ∀ z,G.Adj (E z) (E (z+1)))
    (hstep2 : ∀ z,G.Adj (E z) (E (z+2)))
    (hstep3 : ∀ z,G.Adj (E z) (E (z+3)))
    {a b : V} (p : G.Walk a b) (hp : p.length = G.dist a b) :
    (G.induce {z | z ∉ p.support}).IsHamiltonian := by
  classical
  let J : SimpleGraph (ZMod n) := G.comap E
  let φ : J ≃g G := { toEquiv := E, map_rel_iff' := by intro x y; rfl }
  let q := p.map φ.symm.toHom
  have hforward : J.dist (φ.symm.toHom a) (φ.symm.toHom b) ≤ q.length := J.dist_le q
  obtain ⟨r,hr⟩ := q.reachable.exists_walk_length_eq_dist
  have hback : G.dist a b ≤ J.dist (φ.symm.toHom a) (φ.symm.toHom b) := by
    have hh := G.dist_le (r.map φ.toHom)
    have ha : φ.toHom (φ.symm.toHom a)=a := φ.apply_symm_apply a
    have hb : φ.toHom (φ.symm.toHom b)=b := φ.apply_symm_apply b
    simpa only [Walk.length_map,hr,ha,hb] using hh
  have hlen : q.length = p.length := Walk.length_map _ _
  have hqgeo : q.length = J.dist (φ.symm.toHom a) (φ.symm.toHom b) := by omega
  have hJ : (J.induce {z | z ∉ q.support}).IsHamiltonian :=
    cyclic_power_three_geodesic_complement_isHamiltonian hn J hstep1 hstep2 hstep3 q hqgeo
  let e := walkComplementIso φ.symm p
  exact graph_isHamiltonian_of_bijective_hom e.symm.toHom e.symm.bijective hJ

theorem cyclic_cube_labelling_geodesic_complement_delete_edge_connected
    {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} [NeZero n] (hn : 7 ≤ n) (G : SimpleGraph V)
    (E : ZMod n ≃ V)
    (hstep1 : ∀ z,G.Adj (E z) (E (z+1)))
    (hstep2 : ∀ z,G.Adj (E z) (E (z+2)))
    (hstep3 : ∀ z,G.Adj (E z) (E (z+3)))
    {a b : V} (p : G.Walk a b) (hp : p.length = G.dist a b)
    (x y : {z | z ∉ p.support}) :
    ((G.induce {z | z ∉ p.support}).deleteEdges {s(x,y)}).Connected := by
  exact connected_delete_edge_of_spanning_cycle _
    (cyclic_cube_labelling_geodesic_complement_isHamiltonian hn G E hstep1 hstep2 hstep3 p hp) x y

#print axioms cyclic_cube_labelling_geodesic_complement_isHamiltonian
#print axioms cyclic_cube_labelling_geodesic_complement_delete_edge_connected
end GillibertGeodesicDeletion
