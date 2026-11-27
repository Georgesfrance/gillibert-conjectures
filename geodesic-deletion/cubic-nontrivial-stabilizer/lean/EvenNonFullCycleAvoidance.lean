import EvenNonFullLinkBypass

namespace GillibertGeodesicDeletion
open SimpleGraph

private theorem equal_arms_minimum_pair
    {V : Type*} {G : SimpleGraph V} {u z : V}
    (r : ℕ) (hr : 2 ≤ r) (hg : G.girth = 2*r)
    (a b : G.Walk u z) (ha : a.length = r) (hb : b.length = r)
    (hc : (a.append b.reverse).IsCycle) : MinimumCyclePair G u a.snd b.snd := by
  have han : ¬ a.Nil := by rw [← Walk.length_eq_zero_iff,ha]; omega
  have hbn : ¬ b.Nil := by rw [← Walk.length_eq_zero_iff,hb]; omega
  have hap : a.IsPath := hc.isPath_of_append_left (by simpa using hbn)
  have hbp : b.IsPath := by simpa using (hc.isPath_of_append_right han).reverse
  have hN : (a.append b.reverse).toSubgraph.neighborSet u = {a.snd,b.snd} := by
    rw [Walk.toSubgraph_append,Walk.toSubgraph_reverse,Subgraph.neighborSet_sup,
      hap.neighborSet_toSubgraph_startpoint han,hbp.neighborSet_toSubgraph_startpoint hbn]
    ext x
    simp [or_comm]
  have hne : a.snd ≠ b.snd := by
    intro he
    have hh := hc.ncard_neighborSet_toSubgraph_eq_two (a.append b.reverse).start_mem_support
    rw [hN,he] at hh
    simp at hh
  exact ⟨hne,a.append b.reverse,hc,by simp [ha,hb,hg,two_mul],hN⟩

/-- Any positive return to a minimum even cycle after leaving it through
the third neighbour forces the whole cubic minimum-cycle link to be full. -/
theorem positive_minimum_even_cycle_contact_forces_full_link
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (hdeg : G.degree u = 3) (r : ℕ) (hr : 2 ≤ r) (hg : G.girth = 2*r)
    (c : G.Walk u u) (hc : c.IsCycle) (hlen : c.length = 2*r)
    (p : G.Walk u v) (hp : p.length = G.dist u v)
    (hfirst : p.getVert 1 ∉ c.support)
    (i : ℕ) (hi : 0 < i) (hip : i ≤ p.length) (hmem : p.getVert i ∈ c.support) :
    ∀ a b, G.Adj u a → G.Adj u b → a ≠ b → MinimumCyclePair G u a b := by
  have hmin : c.length = G.girth := hlen.trans hg.symm
  obtain ⟨hir,hcontact⟩ := geodesic_contact_minimum_even_cycle c hc r hlen hmin p hp hfirst
    i (by omega) hip hmem
  have hrp : r ≤ p.length := by omega
  have hanti : c.getVert r = p.getVert r := by simpa only [hir] using hcontact.symm
  have havoid : ∀ j, 0 < j → j < r → p.getVert j ∉ c.support := by
    intro j hj hjr hm
    have hh := geodesic_contact_minimum_even_cycle c hc r hlen hmin p hp hfirst
      j (by omega) (by omega) hm
    omega
  obtain ⟨a,b,d,ha,hb,hd,hab,had,hbd⟩ := antipodal_prefix_supplies_three_equal_arms
    r hr c hc hlen p hp hrp hanti havoid
  have hN := thetaSpanningGraph_neighborSet_start r hr a b d ha hb hd hab had
  have hfull := thetaSpanningGraph_neighborSet_start_eq_ambient r hr a b d
    ha hb hd hab had hbd hdeg
  have hall : ∀ x, G.Adj u x → x=a.snd ∨ x=b.snd ∨ x=d.snd := by
    intro x hx
    have hm : x ∈ (thetaSpanningGraph a b d).neighborSet u := by rw [hfull]; exact hx
    simpa only [hN,Set.mem_insert_iff,Set.mem_singleton_iff] using hm
  exact all_minimum_pairs_at_of_three_pairs G u a.snd b.snd d.snd hall
    (equal_arms_minimum_pair r hr hg a b ha hb hab)
    (equal_arms_minimum_pair r hr hg a d ha hd had)
    (equal_arms_minimum_pair r hr hg b d hb hd hbd)

theorem minimum_even_cycle_geodesic_avoids_nonfull_source
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (hdeg : G.degree u = 3) (r : ℕ) (hr : 2 ≤ r) (hg : G.girth = 2*r)
    (hnotfull : ¬ (∀ a b, G.Adj u a → G.Adj u b → a ≠ b → MinimumCyclePair G u a b))
    (c : G.Walk u u) (hc : c.IsCycle) (hlen : c.length = 2*r)
    (p : G.Walk u v) (hp : p.length = G.dist u v)
    (hfirst : p.getVert 1 ∉ c.support) :
    ∀ i, 0 < i → i ≤ p.length → p.getVert i ∉ c.support := by
  intro i hi hip hmem
  exact hnotfull (positive_minimum_even_cycle_contact_forces_full_link G hdeg r hr hg
    c hc hlen p hp hfirst i hi hip hmem)

#print axioms positive_minimum_even_cycle_contact_forces_full_link
#print axioms minimum_even_cycle_geodesic_avoids_nonfull_source
end GillibertGeodesicDeletion
