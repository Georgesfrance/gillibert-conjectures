import EvenThetaRigidityOn

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- Membership in the automorphism orbit of a specified unordered
incident-neighbour pair, expressed by an actual inverse transport. -/
def PairInAutomorphismOrbit {V : Type*} (G : SimpleGraph V)
    (u s t v a b : V) : Prop :=
  ∃ φ : G ≃g G, φ v = u ∧
    ((φ a = s ∧ φ b = t) ∨ (φ a = t ∧ φ b = s))

/-- Rigidity at one pair transports to exactly its orbit. This does not
assume or conclude that all incident pairs lie in that orbit. -/
theorem even_cycle_pair_rigid_on_orbit_of_source
    {V : Type*} {G : SimpleGraph V} (r : ℕ) (u s t z : V)
    (hsource : ∀ c : G.Walk u u, c.IsCycle → c.length = 2*r →
      ((c.getVert 1 = s ∧ c.reverse.getVert 1 = t) ∨
       (c.getVert 1 = t ∧ c.reverse.getVert 1 = s)) → c.getVert r = z) :
    EvenCyclePairRigidOn G r (PairInAutomorphismOrbit G u s t) := by
  classical
  intro v c d hc hd hcl hdl horbit hfirst hlast
  obtain ⟨φ,hφv,hpair⟩ := horbit
  have hpaird :
      (φ (d.getVert 1) = s ∧ φ (d.getVert (d.length-1)) = t) ∨
      (φ (d.getVert 1) = t ∧ φ (d.getVert (d.length-1)) = s) := by
    simpa only [← hfirst,← hlast] using hpair
  subst u
  have hmc : (c.map φ.toHom).getVert r = z := by
    apply hsource (c.map φ.toHom) (hc.map φ.injective) (by simpa using hcl)
    simpa [Walk.reverse_map,Walk.getVert_map,Walk.getVert_reverse] using hpair
  have hmd : (d.map φ.toHom).getVert r = z := by
    apply hsource (d.map φ.toHom) (hd.map φ.injective) (by simpa using hdl)
    simpa [Walk.reverse_map,Walk.getVert_map,Walk.getVert_reverse] using hpaird
  apply φ.injective
  simpa using hmc.trans hmd.symm

#print axioms even_cycle_pair_rigid_on_orbit_of_source
end GillibertGeodesicDeletion
