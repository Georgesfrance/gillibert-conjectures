import CartesianScaffold

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- Geodesic Deletion transports across graph isomorphisms. -/
theorem hasGeodesicDeletion_of_iso
    {A B : Type*} {G : SimpleGraph A} {H : SimpleGraph B}
    (φ : G ≃g H) (hH : HasGeodesicDeletion H) : HasGeodesicDeletion G := by
  classical
  intro a b p hp hdist
  let q := p.map φ.toHom
  have hqpath : q.IsPath := hp.map φ.injective
  have hback : G.dist a b ≤ H.dist (φ a) (φ b) := by
    obtain ⟨r,hr⟩ := q.reachable.exists_walk_length_eq_dist
    have hh := G.dist_le (r.map φ.symm.toHom)
    simpa [hr] using hh
  have hqdist : q.length = H.dist (φ a) (φ b) := by
    have hh : H.dist (φ a) (φ b) ≤ q.length := by simpa using H.dist_le q
    have hlen : q.length = p.length := Walk.length_map _ _
    omega
  have hc := hH q hqpath hqdist
  let S : Set A := {z | z ∉ p.support}
  let T : Set B := {z | z ∉ q.support}
  have hto (x : S) : φ x.val ∈ T := by
    intro h
    rw [show q = p.map φ.toHom from rfl, Walk.support_map] at h
    obtain ⟨z,hz,heq⟩ := List.mem_map.mp h
    exact x.property (φ.injective heq ▸ hz)
  let f : H.induce T →g G.induce S :=
    { toFun := fun y => ⟨φ.symm y.val, by
        intro hy
        apply y.property
        rw [show q = p.map φ.toHom from rfl, Walk.support_map]
        exact List.mem_map.mpr ⟨φ.symm y.val,hy,by simp⟩⟩
      map_rel' := by
        intro x y hxy
        exact φ.symm.toHom.map_adj hxy }
  apply hc.map f
  intro x
  refine ⟨⟨φ x.val,hto x⟩,?_⟩
  apply Subtype.ext
  exact φ.symm_apply_apply x.val

theorem hasGeodesicDeletion_iso_iff
    {A B : Type*} {G : SimpleGraph A} {H : SimpleGraph B} (φ : G ≃g H) :
    HasGeodesicDeletion G ↔ HasGeodesicDeletion H :=
  ⟨hasGeodesicDeletion_of_iso φ.symm, hasGeodesicDeletion_of_iso φ⟩

#print axioms hasGeodesicDeletion_of_iso
end GillibertGeodesicDeletion
