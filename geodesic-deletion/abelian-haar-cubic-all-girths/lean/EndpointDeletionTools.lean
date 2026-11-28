import EvenPairTransport
import LocalBypass

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- If deleting a geodesic fails but its tail deletion is connected, the
two surviving neighbours at a cubic endpoint cannot already be joined. -/
theorem surviving_neighbours_not_reachable_of_failed_deletion
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {u a v s t : V} (hua : G.Adj u a) (q : G.Walk a v)
    (hp : (q.cons hua).length=G.dist u v) (hdeg : G.degree u=3)
    (hTail : (G.induce {z | z ∉ q.support}).Connected)
    (hbad : ¬ (G.induce {z | z ∉ (q.cons hua).support}).Connected)
    (hus : G.Adj u s) (hut : G.Adj u t) (hst : s ≠ t)
    (hsout : s ∉ (q.cons hua).support) (htout : t ∉ (q.cons hua).support) :
    ¬ (G.induce {z | z ∉ (q.cons hua).support}).Reachable ⟨s,hsout⟩ ⟨t,htout⟩ := by
  classical
  intro hreach
  let p := q.cons hua
  obtain ⟨c,huc,hcs,hct,hall⟩ := even_third_neighbour_of_degree_three G u s t hdeg hus hut hst
  have haP : a ∈ p.support := by simp [p]
  have hca : c=a := by
    rcases hall a hua with he | he | he
    · exact False.elim (hsout (he ▸ haP))
    · exact False.elim (htout (he ▸ haP))
    · exact he.symm
  have hlocal : ∀ y : {z | z ∉ p.support}, G.Adj u y.val →
      (G.induce {z | z ∉ p.support}).Reachable ⟨s,hsout⟩ y := by
    intro y hy
    rcases hall y.val hy with he | he | he
    · have he' : y=⟨s,hsout⟩ := Subtype.ext he
      rw [he']
    · have he' : y=⟨t,htout⟩ := Subtype.ext he
      rw [he']
      exact hreach
    · exact False.elim (y.property (he.trans hca ▸ haP))
  have hu : u ∉ q.support :=
    ((Walk.cons_isPath_iff hua q).mp ((q.cons hua).isPath_of_length_eq_dist hp)).2
  have heq : insert u {z | z ∉ p.support}={z | z ∉ q.support} := by
    ext z
    simp only [Set.mem_insert_iff,Set.mem_ofPred,p,Walk.support_cons,List.mem_cons,not_or]
    constructor
    · rintro (rfl | ⟨_,hz⟩)
      · exact hu
      · exact hz
    · intro hz
      by_cases hzu : z=u
      · exact Or.inl hzu
      · exact Or.inr ⟨hzu,hz⟩
  apply hbad
  apply connected_induce_of_insert_bypass G {z | z ∉ p.support} u (by simp [p]) ?_ ⟨s,hsout⟩ hlocal
  rw [heq]
  exact hTail

/-- Every component left after a geodesic deletion touches its first
endpoint when the tail complement is connected. The witness is expressed
as an actual surviving neighbour and a surviving walk to the given vertex. -/
theorem surviving_component_has_endpoint_neighbour
    {V : Type*} {G : SimpleGraph V} {u a v x : V}
    (hua : G.Adj u a) (q : G.Walk a v) (hp : (q.cons hua).length=G.dist u v)
    (hTail : (G.induce {z | z ∉ q.support}).Connected)
    (hxout : x ∉ (q.cons hua).support) :
    ∃ (s : V) (hsout : s ∉ (q.cons hua).support), G.Adj u s ∧
      (G.induce {z | z ∉ (q.cons hua).support}).Reachable ⟨s,hsout⟩ ⟨x,hxout⟩ := by
  have hu : u ∉ q.support :=
    ((Walk.cons_isPath_iff hua q).mp ((q.cons hua).isPath_of_length_eq_dist hp)).2
  have hxQ : x ∉ q.support := by intro hx; exact hxout (by simp [hx])
  let H := G.induce {z | z ∉ q.support}
  let uH : {z | z ∉ q.support} := ⟨u,hu⟩
  let xH : {z | z ∉ q.support} := ⟨x,hxQ⟩
  obtain ⟨r,hr⟩ := hTail.exists_isPath uH xH
  let φ : H →g G := { toFun := Subtype.val, map_rel' := by intro y z h; exact h }
  let R : G.Walk u x := r.map φ
  have hRpath : R.IsPath := hr.map (by intro y z h; exact Subtype.ext h)
  have hRnotQ : ∀ z ∈ R.support, z ∉ q.support := by
    intro z hz
    change z ∈ (r.map φ).support at hz
    rw [Walk.support_map] at hz
    obtain ⟨zH,_,rfl⟩ := List.mem_map.mp hz
    exact zH.property
  generalize hRR : R = RR at hRpath hRnotQ
  cases RR with
  | nil => exact False.elim (hxout (by simp))
  | @cons u s x hus T =>
    have huT : u ∉ T.support := ((Walk.cons_isPath_iff hus T).mp hRpath).2
    have hTout : ∀ z ∈ T.support, z ∉ (q.cons hua).support := by
      intro z hz
      have hzQ : z ∉ q.support := hRnotQ z (by simp [hz])
      have hzu : z ≠ u := by intro he; exact huT (he ▸ hz)
      simpa only [Walk.support_cons,List.mem_cons,not_or] using And.intro hzu hzQ
    refine ⟨s,hTout s T.start_mem_support,hus,?_⟩
    constructor
    exact T.induce {z | z ∉ (q.cons hua).support} hTout

/-- Minimal badness supplies the exact local endpoint obstruction. -/
theorem minimal_failed_deletion_neighbours_not_reachable
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v s t : V}
    (p : G.Walk u v) (hp : p.length=G.dist u v) (hpos : 0<p.length)
    (hdeg : G.degree u=3)
    (hmin : ∀ {x y} (r : G.Walk x y), r.length = G.dist x y → r.length < p.length →
      (G.induce {z|z∉r.support}).Connected)
    (hbad : ¬(G.induce {z|z∉p.support}).Connected)
    (hus:G.Adj u s) (hut:G.Adj u t) (hst:s≠t)
    (hs:s∉p.support) (ht:t∉p.support) :
    ¬(G.induce {z|z∉p.support}).Reachable ⟨s,hs⟩ ⟨t,ht⟩ := by
  cases p with
  | nil => simp at hpos
  | cons hua q =>
    have hq := SimpleGraph.length_eq_dist_of_subwalk hp (q.isSubwalk_cons hua)
    exact surviving_neighbours_not_reachable_of_failed_deletion G hua q hp hdeg
      (hmin q hq (by simp)) hbad hus hut hst hs ht

theorem minimal_failed_deletion_component_touches_endpoint
    {V : Type*} {G : SimpleGraph V} {u v x : V}
    (p : G.Walk u v) (hp : p.length=G.dist u v) (hpos : 0<p.length)
    (hmin : ∀ {a b} (r : G.Walk a b), r.length = G.dist a b → r.length < p.length →
      (G.induce {z|z∉r.support}).Connected)
    (hx:x∉p.support) :
    ∃s,∃hs:s∉p.support,G.Adj u s ∧
      (G.induce {z|z∉p.support}).Reachable ⟨x,hx⟩ ⟨s,hs⟩ := by
  cases p with
  | nil => simp at hpos
  | cons hua q =>
    have hq := SimpleGraph.length_eq_dist_of_subwalk hp (q.isSubwalk_cons hua)
    obtain ⟨s,hs,hus,hreach⟩ := surviving_component_has_endpoint_neighbour hua q hp
      (hmin q hq (by simp)) hx
    exact ⟨s,hs,hus,hreach.symm⟩
#print axioms minimal_failed_deletion_neighbours_not_reachable
#print axioms minimal_failed_deletion_component_touches_endpoint
#print axioms surviving_neighbours_not_reachable_of_failed_deletion
#print axioms surviving_component_has_endpoint_neighbour
end GillibertGeodesicDeletion
