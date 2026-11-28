import EvenPairTransport
import PairOrbitRigidity

namespace GillibertGeodesicDeletion
open SimpleGraph

private theorem cycle_pair_to_cons_concat
    {V : Type*} {G : SimpleGraph V} {u s t : V}
    (hus : G.Adj u s) (hut : G.Adj u t) (h : ℕ)
    (c : G.Walk u u) (hc : c.IsCycle) (hlen : c.length=h)
    (hpair : (c.getVert 1=s ∧ c.reverse.getVert 1=t) ∨
      (c.getVert 1=t ∧ c.reverse.getVert 1=s)) :
    ∃ q : G.Walk s t, ((q.cons hus).concat hut.symm).IsCycle ∧
      ((q.cons hus).concat hut.symm).length=h := by
  obtain ⟨a,b,hua,hub,q,hab,hceq⟩ := even_cycle_two_arc_decomposition c hc
  have hcf : c.getVert 1=a := by rw [hceq]; simp [Walk.concat_eq_append]
  have hcr : c.reverse.getVert 1=b := by
    rw [Walk.getVert_reverse]
    change c.penultimate=b
    rw [hceq]
    exact Walk.penultimate_concat (q.cons hua) hub.symm
  have hpair' : (a=s ∧ b=t) ∨ (a=t ∧ b=s) := by simpa only [hcf,hcr] using hpair
  have hbase : ((q.cons hua).concat hub.symm).IsCycle := hceq ▸ hc
  rcases hpair' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨q,hbase,by rw [← hceq]; exact hlen⟩
  · have hrev : ((q.reverse.cons hub).concat hua.symm).IsCycle := by
      simpa [Walk.reverse_concat,Walk.reverse_cons,Walk.concat_cons,Walk.concat_eq_append] using hbase.reverse
    refine ⟨q.reverse,hrev,?_⟩
    have hh : ((q.cons hua).concat hub.symm).length=h := by rw [← hceq]; exact hlen
    simpa only [Walk.length_concat,Walk.length_cons,Walk.length_reverse] using hh

/-- A cycle carrying an actual orbit representative of the source pair
supplies a same-length cycle through that source pair. No pair transitivity
of the ambient graph is assumed. -/
theorem cycle_through_pair_of_cycle_orbit_witness
    {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (u s t : V) (hus : G.Adj u s) (hut : G.Adj u t)
    {v : V} (c : G.Walk v v) (hc : c.IsCycle) (h : ℕ) (hlen : c.length=h)
    (x a b : V) (hxa : c.toSubgraph.Adj x a) (hxb : c.toSubgraph.Adj x b)
    (hab : a ≠ b) (horbit : PairInAutomorphismOrbit G u s t x a b) :
    ∃ q : G.Walk s t, ((q.cons hus).concat hut.symm).IsCycle ∧
      ((q.cons hus).concat hut.symm).length=h := by
  have hx : x ∈ c.support := c.mem_verts_toSubgraph.mp (c.toSubgraph.edge_vert hxa)
  let d := c.rotate x hx
  have hd : d.IsCycle := by simpa [d] using hc
  have hda : d.toSubgraph.Adj x a := by simpa [d,Walk.toSubgraph_rotate] using hxa
  have hdb : d.toSubgraph.Adj x b := by simpa [d,Walk.toSubgraph_rotate] using hxb
  have ha : a=d.snd ∨ a=d.penultimate := by
    have hh : a ∈ d.toSubgraph.neighborSet x := hda
    rw [hd.neighborSet_toSubgraph_endpoint] at hh
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hh
  have hb : b=d.snd ∨ b=d.penultimate := by
    have hh : b ∈ d.toSubgraph.neighborSet x := hdb
    rw [hd.neighborSet_toSubgraph_endpoint] at hh
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hh
  have hpairs : (d.snd=a ∧ d.penultimate=b) ∨ (d.snd=b ∧ d.penultimate=a) := by
    aesop
  obtain ⟨φ,hφx,hφpair⟩ := horbit
  have himages : (φ d.snd=s ∧ φ d.penultimate=t) ∨
      (φ d.snd=t ∧ φ d.penultimate=s) := by
    rcases hpairs with ⟨hs,ht⟩ | ⟨hs,ht⟩ <;> rcases hφpair with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> aesop
  subst u
  let e := d.map φ.toHom
  have he : e.IsCycle := hd.map φ.injective
  have hel : e.length=h := by simpa [e,d] using hlen
  have hepair : (e.getVert 1=s ∧ e.reverse.getVert 1=t) ∨
      (e.getVert 1=t ∧ e.reverse.getVert 1=s) := by
    simpa [e,Walk.getVert_map,Walk.reverse_map,Walk.getVert_reverse] using himages
  exact cycle_pair_to_cons_concat hus hut h e he hel hepair

#print axioms cycle_through_pair_of_cycle_orbit_witness
end GillibertGeodesicDeletion
