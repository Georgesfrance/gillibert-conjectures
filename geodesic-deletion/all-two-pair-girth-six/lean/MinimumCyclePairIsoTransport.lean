import MinimumCyclePairTransport

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- Minimum-cycle neighbour pairs transport across graph isomorphisms,
including isomorphisms between DIFFERENT vertex types. -/
theorem minimumCyclePair_iso_map
    {A B : Type*} {G : SimpleGraph A} {J : SimpleGraph B}
    (φ : G ≃g J) {u s t : A} (h : MinimumCyclePair G u s t) :
    MinimumCyclePair J (φ u) (φ s) (φ t) := by
  obtain ⟨hne,c,hc,hlen,hN⟩ := h
  refine ⟨φ.injective.ne hne,c.map φ.toHom,hc.map φ.injective,?_,?_⟩
  · simpa only [Walk.length_map,← φ.girth_eq] using hlen
  · have hmap : (c.map φ.toHom).toSubgraph.neighborSet (φ u) =
        φ '' c.toSubgraph.neighborSet u := by
      change (c.map φ.toHom).toSubgraph.neighborSet (φ.toHom u) = _
      rw [(hc.map φ.injective).neighborSet_toSubgraph_endpoint,hc.neighborSet_toSubgraph_endpoint]
      simp [Walk.snd,Walk.penultimate,Walk.getVert_map,Set.image_insert_eq,Set.image_singleton]
    rw [hmap,hN]
    simp [Set.image_insert_eq,Set.image_singleton]

theorem minimumCyclePair_iso_iff
    {A B : Type*} {G : SimpleGraph A} {J : SimpleGraph B}
    (φ : G ≃g J) (u s t : A) :
    MinimumCyclePair J (φ u) (φ s) (φ t) ↔ MinimumCyclePair G u s t := by
  constructor
  · intro h
    simpa using minimumCyclePair_iso_map φ.symm h
  · exact minimumCyclePair_iso_map φ

/-- A common minimum-cycle neighbour is equivalently present in every
actual minimum neighbour pair. This does not assume existence of a cycle. -/
theorem minimumCycleCommonNeighbour_iff_pair_membership
    {A : Type*} (G : SimpleGraph A) (u m : A) :
    MinimumCycleCommonNeighbour G u m ↔
      ∀ s t, MinimumCyclePair G u s t → m=s ∨ m=t := by
  constructor
  · intro h s t hp
    obtain ⟨_,c,hc,hlen,hN⟩ := hp
    have hh := h c hc hlen
    simpa only [hN,Set.mem_insert_iff,Set.mem_singleton_iff] using hh
  · intro h c hc hlen
    have hp : MinimumCyclePair G u c.snd c.penultimate :=
      ⟨hc.snd_ne_penultimate,c,hc,hlen,hc.neighborSet_toSubgraph_endpoint⟩
    rw [hc.neighborSet_toSubgraph_endpoint]
    exact h c.snd c.penultimate hp

theorem minimumCycleCommonNeighbour_iso_map
    {A B : Type*} {G : SimpleGraph A} {J : SimpleGraph B}
    (φ : G ≃g J) {u m : A} (h : MinimumCycleCommonNeighbour G u m) :
    MinimumCycleCommonNeighbour J (φ u) (φ m) := by
  apply (minimumCycleCommonNeighbour_iff_pair_membership J (φ u) (φ m)).mpr
  intro s t hp
  have hback : MinimumCyclePair G u (φ.symm s) (φ.symm t) := by
    simpa using minimumCyclePair_iso_map φ.symm hp
  rcases (minimumCycleCommonNeighbour_iff_pair_membership G u m).mp h
      (φ.symm s) (φ.symm t) hback with he | he
  · exact Or.inl (by simpa using congrArg φ he)
  · exact Or.inr (by simpa using congrArg φ he)

#print axioms minimumCyclePair_iso_map
#print axioms minimumCyclePair_iso_iff
#print axioms minimumCycleCommonNeighbour_iff_pair_membership
#print axioms minimumCycleCommonNeighbour_iso_map
end GillibertGeodesicDeletion
