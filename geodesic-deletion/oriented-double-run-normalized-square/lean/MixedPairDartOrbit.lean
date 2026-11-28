import NeighbourOrbitSelection
import PairOrbitRigidity

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- For an invariant matching, an unordered mixed pair has exactly the
orbit information of its cycle-neighbour dart. -/
theorem mixed_pair_orbit_iff_cycle_dart_orbit
    {V : Type*} (G F M : SimpleGraph V)
    (hMinv : ∀ (φ : G ≃g G) x y, M.Adj (φ x) (φ y) ↔ M.Adj x y)
    (hdis : ∀ x y, M.Adj x y → ¬ F.Adj x y)
    (hunique : ∀ x y z, M.Adj x y → M.Adj x z → y = z)
    (u s t x m f : V) (hus : M.Adj u s) (hut : F.Adj u t)
    (hxm : M.Adj x m) :
    PairInAutomorphismOrbit G u s t x m f ↔
      NeighbourInAutomorphismOrbit G u t x f := by
  constructor
  · rintro ⟨φ,hx,hpair⟩
    rcases hpair with ⟨hm,hf⟩ | ⟨hm,hf⟩
    · exact ⟨φ,hx,hf⟩
    · have hh := (hMinv φ x m).mpr hxm
      rw [hx,hm] at hh
      exact False.elim (hdis u t hh hut)
  · rintro ⟨φ,hx,hf⟩
    have hh := (hMinv φ x m).mpr hxm
    rw [hx] at hh
    exact ⟨φ,hx,Or.inl ⟨hunique u (φ m) s hh hus,hf⟩⟩

/-- An outgoing-only selected vertex of degree two has a matching edge
as its other selected edge. -/
theorem outgoing_boundary_supplies_matching_neighbour
    {V : Type*} (G F M H : SimpleGraph V) (σ : Equiv.Perm V)
    (hHG : H ≤ G)
    (hdecomp : ∀ x y, G.Adj x y → F.Adj x y ∨ M.Adj x y)
    (horient : ∀ x y, F.Adj x y ↔ y = σ x ∨ y = σ.symm x)
    (x : V) (hout : H.Adj x (σ x)) (hin : ¬ H.Adj x (σ.symm x))
    (hpair : ∃ a b, a ≠ b ∧ H.neighborSet x = {a,b}) :
    ∃ m, M.Adj x m ∧ H.Adj x m ∧ m ≠ σ x := by
  obtain ⟨a,b,hab,hN⟩ := hpair
  have hadj (y : V) : H.Adj x y ↔ y = a ∨ y = b := by
    change y ∈ H.neighborSet x ↔ _
    rw [hN]
    simp
  have pick (m : V) (hm : H.Adj x m) (hne : m ≠ σ x) :
      ∃ m, M.Adj x m ∧ H.Adj x m ∧ m ≠ σ x := by
    refine ⟨m,?_,hm,hne⟩
    rcases hdecomp x m (hHG hm) with hF | hM
    · rcases (horient x m).mp hF with he | he
      · exact False.elim (hne he)
      · exact False.elim (hin (he ▸ hm))
    · exact hM
  rcases (hadj _).mp hout with he | he
  · exact pick b ((hadj _).mpr (Or.inr rfl))
      (fun hh => hab (he.symm.trans hh.symm))
  · exact pick a ((hadj _).mpr (Or.inl rfl))
      (fun hh => hab (hh.trans he))

/-- Converts a balanced-counting outgoing witness into the actual
source mixed-pair orbit needed by the antipode-rigidity contradiction. -/
theorem outgoing_boundary_supplies_source_pair_orbit
    {V : Type*} (G F M H : SimpleGraph V) (σ : Equiv.Perm V)
    (hHG : H ≤ G)
    (hdecomp : ∀ x y, G.Adj x y → F.Adj x y ∨ M.Adj x y)
    (horient : ∀ x y, F.Adj x y ↔ y = σ x ∨ y = σ.symm x)
    (hMinv : ∀ (φ : G ≃g G) x y, M.Adj (φ x) (φ y) ↔ M.Adj x y)
    (hdis : ∀ x y, M.Adj x y → ¬ F.Adj x y)
    (hunique : ∀ x y z, M.Adj x y → M.Adj x z → y = z)
    (u s t : V) (hus : M.Adj u s) (hut : F.Adj u t)
    (horbit : ∀ x y, NeighbourInAutomorphismOrbit G u t x y ↔ y = σ x)
    (x : V) (hout : H.Adj x (σ x)) (hin : ¬ H.Adj x (σ.symm x))
    (hpair : ∃ a b, a ≠ b ∧ H.neighborSet x = {a,b}) :
    ∃ m, H.Adj x m ∧ m ≠ σ x ∧
      PairInAutomorphismOrbit G u s t x m (σ x) := by
  obtain ⟨m,hM,hH,hmne⟩ := outgoing_boundary_supplies_matching_neighbour
    G F M H σ hHG hdecomp horient x hout hin hpair
  refine ⟨m,hH,hmne,?_⟩
  apply (mixed_pair_orbit_iff_cycle_dart_orbit G F M hMinv hdis hunique
    u s t x m (σ x) hus hut hM).mpr
  exact (horbit x (σ x)).mpr rfl

#print axioms mixed_pair_orbit_iff_cycle_dart_orbit
#print axioms outgoing_boundary_supplies_matching_neighbour
#print axioms outgoing_boundary_supplies_source_pair_orbit
end GillibertGeodesicDeletion
