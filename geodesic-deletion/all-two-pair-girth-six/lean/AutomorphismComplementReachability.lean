import AutomorphismGeodesicDeletion

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- Transport an actual avoiding route across an automorphism, allowing
the target walk to have endpoints copied by equality proofs. -/
theorem automorphism_transports_complement_reachability
    {V : Type*} (G : SimpleGraph V) (φ : G ≃g G)
    {u v a b x y : V} (p : G.Walk u v) (q : G.Walk a b)
    (hSupport : q.support=(p.map φ.toHom).support)
    (hx : x∉p.support) (hy : y∉p.support)
    (hReach : (G.induce {s | s∉p.support}).Reachable ⟨x,hx⟩ ⟨y,hy⟩) :
    ∃ hxφ : φ x∉q.support, ∃ hyφ : φ y∉q.support,
      (G.induce {s | s∉q.support}).Reachable ⟨φ x,hxφ⟩ ⟨φ y,hyφ⟩ := by
  classical
  have hmem (z : V) : φ z∈q.support ↔ z∈p.support := by
    rw [hSupport]
    simp [Walk.support_map,φ.injective.eq_iff]
  let f : (G.induce {s | s∉p.support}) →g (G.induce {s | s∉q.support}) :=
    { toFun := fun z => ⟨φ z.val,fun h => z.property ((hmem z.val).mp h)⟩
      map_rel' := by intro z w h; exact φ.toHom.map_adj h }
  exact ⟨fun h => hx ((hmem x).mp h),fun h => hy ((hmem y).mp h),hReach.map f⟩

#print axioms automorphism_transports_complement_reachability
end GillibertGeodesicDeletion
