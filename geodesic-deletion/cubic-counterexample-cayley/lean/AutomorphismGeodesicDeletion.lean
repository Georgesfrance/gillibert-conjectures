import Mathlib

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- Deleting a walk and deleting its automorphic image have connected
complements simultaneously, including the nonemptiness requirement. -/
theorem connected_geodesic_complement_map_iff
    {V : Type*} (G : SimpleGraph V) (φ : G ≃g G)
    {u v : V} (p : G.Walk u v) :
    (G.induce {z | z ∉ p.support}).Connected ↔
      (G.induce {z | z ∉ (p.map φ.toHom).support}).Connected := by
  classical
  have hmem (z : V) : φ z ∈ (p.map φ.toHom).support ↔ z ∈ p.support := by
    simp [Walk.support_map,φ.injective.eq_iff]
  have hmeminv (z : V) : φ.symm z ∈ p.support ↔ z ∈ (p.map φ.toHom).support := by
    simpa using (hmem (φ.symm z)).symm
  let f : G.induce {z | z ∉ p.support} →g
      G.induce {z | z ∉ (p.map φ.toHom).support} :=
    { toFun := fun z => ⟨φ z.val,fun h => z.property ((hmem z.val).mp h)⟩
      map_rel' := by intro x y h; exact φ.toHom.map_adj h }
  let g : G.induce {z | z ∉ (p.map φ.toHom).support} →g
      G.induce {z | z ∉ p.support} :=
    { toFun := fun z => ⟨φ.symm z.val,fun h => z.property ((hmeminv z.val).mp h)⟩
      map_rel' := by intro x y h; exact φ.symm.toHom.map_adj h }
  have hf : Function.Surjective f := by
    intro z
    refine ⟨⟨φ.symm z.val,fun h => z.property ((hmeminv z.val).mp h)⟩,?_⟩
    apply Subtype.ext
    change φ (φ.symm z.val) = z.val
    simp
  have hg : Function.Surjective g := by
    intro z
    refine ⟨⟨φ z.val,fun h => z.property ((hmem z.val).mp h)⟩,?_⟩
    apply Subtype.ext
    change φ.symm (φ z.val) = z.val
    simp
  exact ⟨fun h => h.map f hf,fun h => h.map g hg⟩

/-- Actual graph automorphisms preserve the exact shortest-walk metric. -/
theorem automorphism_map_geodesic
    {V : Type*} (G : SimpleGraph V) (φ : G ≃g G)
    {u v : V} (p : G.Walk u v) (hp : p.length = G.dist u v) :
    (p.map φ.toHom).length = G.dist (φ u) (φ v) := by
  have hr : G.Reachable (φ u) (φ v) := ⟨p.map φ.toHom⟩
  obtain ⟨q,hq⟩ := hr.exists_walk_length_eq_dist
  have hb := G.dist_le (q.map φ.symm.toHom)
  change G.dist (φ.symm (φ u)) (φ.symm (φ v)) ≤ (q.map φ.symm.toHom).length at hb
  have hb' : G.dist u v ≤ q.length := by simpa using hb
  have hf := G.dist_le (p.map φ.toHom)
  change G.dist (φ u) (φ v) ≤ (p.map φ.toHom).length at hf
  simp only [Walk.length_map] at hf ⊢
  omega

#print axioms connected_geodesic_complement_map_iff
#print axioms automorphism_map_geodesic
end GillibertGeodesicDeletion
