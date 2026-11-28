import MinimumCycleFactor
import MinimumCycleLocalLink
import CycleNeighbourSelection

namespace GillibertGeodesicDeletion
open SimpleGraph

theorem minimum_cycle_neighborSet_map {V : Type*} {G : SimpleGraph V} {u : V}
    (c : G.Walk u u) (hc : c.IsCycle) (φ : G ≃g G) :
    (c.map φ.toHom).toSubgraph.neighborSet (φ u) = φ '' c.toSubgraph.neighborSet u := by
  change (c.map φ.toHom).toSubgraph.neighborSet (φ.toHom u) = _
  rw [(hc.map φ.injective).neighborSet_toSubgraph_endpoint,hc.neighborSet_toSubgraph_endpoint]
  simp [Walk.snd,Walk.penultimate,Walk.getVert_map,Set.image_insert_eq,Set.image_singleton]

theorem minimumCyclePair_map {V : Type*} (G : SimpleGraph V) (φ : G ≃g G)
    {u s t : V} (h : MinimumCyclePair G u s t) :
    MinimumCyclePair G (φ u) (φ s) (φ t) := by
  obtain ⟨hne,c,hc,hlen,hN⟩ := h
  refine ⟨φ.injective.ne hne,c.map φ.toHom,hc.map φ.injective,by simpa using hlen,?_⟩
  rw [minimum_cycle_neighborSet_map c hc φ,hN]
  simp [Set.image_insert_eq,Set.image_singleton]

theorem minimumCyclePair_invariant {V : Type*} (G : SimpleGraph V) (φ : G ≃g G)
    (u s t : V) : MinimumCyclePair G (φ u) (φ s) (φ t) ↔ MinimumCyclePair G u s t := by
  constructor
  · intro h
    simpa using minimumCyclePair_map G φ.symm h
  · exact minimumCyclePair_map G φ

def MinimumCycleCommonNeighbour {V : Type*} (G : SimpleGraph V) (u m : V) : Prop :=
  ∀ c : G.Walk u u, c.IsCycle → c.length=G.girth → m ∈ c.toSubgraph.neighborSet u

private theorem minimumCycleCommonNeighbour_pull {V : Type*} (G : SimpleGraph V)
    (φ : G ≃g G) (u m : V)
    (h : MinimumCycleCommonNeighbour G (φ u) (φ m)) : MinimumCycleCommonNeighbour G u m := by
  intro c hc hlen
  have hh := h (c.map φ.toHom) (hc.map φ.injective) (by simpa using hlen)
  rw [minimum_cycle_neighborSet_map c hc φ] at hh
  obtain ⟨z,hz,he⟩ := hh
  exact φ.injective he ▸ hz

theorem minimumCycleCommonNeighbour_invariant {V : Type*} (G : SimpleGraph V)
    (φ : G ≃g G) (u m : V) :
    MinimumCycleCommonNeighbour G (φ u) (φ m) ↔ MinimumCycleCommonNeighbour G u m := by
  constructor
  · exact minimumCycleCommonNeighbour_pull G φ u m
  · intro h
    have hh : MinimumCycleCommonNeighbour G (φ.symm (φ u)) (φ.symm (φ m)) := by simpa using h
    exact minimumCycleCommonNeighbour_pull G φ.symm (φ u) (φ m) hh

theorem equivariant_selection_of_unique_invariant_relation
    {V : Type*} [Fintype V] (G : SimpleGraph V) (P : V → V → Prop)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x=y)
    (hInv : ∀ (φ : G ≃g G) x y, P (φ x) (φ y) ↔ P x y)
    (u : V) (hsource : ∃! a, P u a) :
    ∃ f : V → V, (∀ x, P x (f x)) ∧
      (∀ (φ : G ≃g G) x, f (φ x)=φ (f x)) ∧ Function.Bijective f := by
  classical
  obtain ⟨a,ha,huniq⟩ := hsource
  have hex (x : V) : ∃! y, P x y := by
    obtain ⟨φ,hφ⟩ := hVT u x
    have hPa : P x (φ a) := by
      have hh := (hInv φ u a).mpr ha
      simpa only [hφ] using hh
    refine ⟨φ a,hPa,?_⟩
    intro y hy
    have hback : P u (φ.symm y) := by
      have hh := (hInv φ.symm x y).mpr hy
      have he : φ.symm x=u := by rw [← hφ]; simp
      simpa only [he] using hh
    exact φ.symm.injective (by simpa using huniq (φ.symm y) hback)
  let f := fun x => Classical.choose (hex x)
  have hf (x : V) : P x (f x) := (Classical.choose_spec (hex x)).1
  have hequiv (φ : G ≃g G) (x : V) : f (φ x)=φ (f x) := by
    have hh : P (φ x) (φ (f x)) := (hInv φ x (f x)).mpr (hf x)
    exact ((Classical.choose_spec (hex (φ x))).2 (φ (f x)) hh).symm
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨φ,hφ⟩ := hVT (f u) y
    exact ⟨φ u,(hequiv φ u).trans hφ⟩
  exact ⟨f,hf,hequiv,Finite.injective_iff_surjective.mpr hsurj,hsurj⟩

theorem unique_common_neighbour_of_two_minimum_pairs
    {V : Type*} (G : SimpleGraph V) (u a b c : V) (hbc : b ≠ c)
    (hall : ∀ x, G.Adj u x → x=a ∨ x=b ∨ x=c)
    (hab : MinimumCyclePair G u a b) (hac : MinimumCyclePair G u a c)
    (hnot : ¬ MinimumCyclePair G u b c) :
    ∃! m, MinimumCycleCommonNeighbour G u m := by
  have hallowed := minimumCyclePair_allowed_of_neighbour_triple G u a b c hall
  have hforce := two_pair_link_forces_middle (MinimumCyclePair G u) a b c
    (fun x y h => (minimumCyclePair_symm G u x y).mp h) hallowed hnot
  have ha : MinimumCycleCommonNeighbour G u a := by
    intro d hd hlen
    have hpair : MinimumCyclePair G u d.snd d.penultimate :=
      ⟨hd.snd_ne_penultimate,d,hd,hlen,hd.neighborSet_toSubgraph_endpoint⟩
    have hh := hforce d.snd d.penultimate hpair
    rw [hd.neighborSet_toSubgraph_endpoint]
    exact hh.elim (fun he => Or.inl he.symm) (fun he => Or.inr he.symm)
  refine ⟨a,ha,?_⟩
  intro m hm
  obtain ⟨_,C,hC,hCl,hCN⟩ := hab
  obtain ⟨_,D,hD,hDl,hDN⟩ := hac
  have hmC := hm C hC hCl
  have hmD := hm D hD hDl
  simp only [hCN,hDN,Set.mem_insert_iff,Set.mem_singleton_iff] at hmC hmD
  rcases hmC with he | he
  · exact he
  · rcases hmD with ht | ht
    · exact ht
    · exact False.elim (hbc (he.symm.trans ht))

#print axioms minimumCyclePair_invariant
#print axioms equivariant_selection_of_unique_invariant_relation
#print axioms unique_common_neighbour_of_two_minimum_pairs
end GillibertGeodesicDeletion
