import EvenPairTransport
import EvenGirthRigidity
import EvenGirthTheta

namespace GillibertGeodesicDeletion
open SimpleGraph

theorem source_even_antipode_of_no_bypass
    {V : Type*} {G : SimpleGraph V} {u v s t : V}
    (p : G.Walk u v) (hp : p.length = G.dist u v)
    (hus : G.Adj u s) (hut : G.Adj u t)
    (hsout : s ∉ p.support) (htout : t ∉ p.support)
    (hno : ¬ (G.induce {z | z ∉ p.support}).Reachable ⟨s,hsout⟩ ⟨t,htout⟩)
    (r : ℕ) (hg : G.girth = 2*r)
    (c : G.Walk u u) (hc : c.IsCycle) (hlen : c.length = 2*r)
    (hpair : (c.getVert 1 = s ∧ c.reverse.getVert 1 = t) ∨
      (c.getVert 1 = t ∧ c.reverse.getVert 1 = s)) :
    c.getVert r = p.getVert r := by
  classical
  obtain ⟨a,b,hua,hub,q,hab,hceq⟩ := even_cycle_two_arc_decomposition c hc
  have hcf : c.getVert 1 = a := by rw [hceq]; simp [Walk.concat_eq_append]
  have hcr : c.reverse.getVert 1 = b := by
    rw [Walk.getVert_reverse]
    change c.penultimate = b
    rw [hceq]
    exact Walk.penultimate_concat (q.cons hua) hub.symm
  have hpairs : (a=s ∧ b=t) ∨ (a=t ∧ b=s) := by
    simpa only [hcf,hcr] using hpair
  have hcyc : ((q.cons hua).concat hub.symm).IsCycle := hceq ▸ hc
  have hcl : ((q.cons hua).concat hub.symm).length = 2*r := by rw [← hceq]; exact hlen
  have hcm : ((q.cons hua).concat hub.symm).length = G.girth := hcl.trans hg.symm
  rcases hpairs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have h := minimum_even_cycle_antipode_of_no_bypass p hp hua hub hsout htout hno q hcyc r hcl hcm
    simpa only [← hceq] using h.2.1
  · have h := minimum_even_cycle_antipode_of_no_bypass p hp hua hub htout hsout
      (fun h => hno h.symm) q hcyc r hcl hcm
    simpa only [← hceq] using h.2.1

theorem pair_transitive_even_girth_neighbour_bypass
    {V : Type*} {G : SimpleGraph V}
    (hPair : IsNeighbourPairTransitive G) (r : ℕ) (hr : 2 ≤ r)
    (hg : G.girth = 2*r) {u v s t : V}
    (p : G.Walk u v) (hp : p.length = G.dist u v)
    (hus : G.Adj u s) (hut : G.Adj u t) (hst : s ≠ t)
    (hsout : s ∉ p.support) (htout : t ∉ p.support) :
    (G.induce {z | z ∉ p.support}).Reachable ⟨s,hsout⟩ ⟨t,htout⟩ := by
  classical
  by_contra hno
  have hacyc : ¬ G.IsAcyclic := by
    intro h
    have hz := h.girth_eq_zero
    omega
  obtain ⟨q,hc,hmin⟩ := minimum_cycle_through_neighbour_pair hPair hacyc u s t hus hut hst
  have hlen : ((q.cons hus).concat hut.symm).length = 2*r := hmin.trans hg
  have hR : EvenCyclePairRigid G r :=
    even_cycle_pair_rigid_of_source r hPair u s t (p.getVert r) hus hut hst
      (fun c hc hcl hpair => source_even_antipode_of_no_bypass
        p hp hus hut hsout htout hno r hg c hc hcl hpair)
  exact no_even_geodesic_bypass_contradicts_pair_rigidity
    p hp hus hut hsout htout hno q hc r hlen hmin hR

theorem hasGeodesicDeletion_of_neighbour_pair_transitive_even_girth
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hdeg : ∀ u, 2 ≤ G.degree u)
    (hPair : IsNeighbourPairTransitive G)
    (r : ℕ) (hr : 2 ≤ r) (hg : G.girth = 2*r) : HasGeodesicDeletion G := by
  classical
  apply hasGeodesicDeletion_of_local_bypass G hG
  intro u v p hp
  let N := G.neighborFinset u \ p.support.toFinset
  have hn : 0 < N.card := by
    change 0 < (G.neighborFinset u \ p.support.toFinset).card
    have hd := hdeg u
    have hc := surviving_neighbours_card_ge_degree_sub_one p hp
    omega
  obtain ⟨s,hs⟩ := Finset.card_pos.mp hn
  have hus : G.Adj u s := (G.mem_neighborFinset u s).mp (Finset.mem_sdiff.mp hs).1
  have hsout : s ∉ p.support := fun h => (Finset.mem_sdiff.mp hs).2 (List.mem_toFinset.mpr h)
  refine ⟨⟨s,hsout⟩,?_⟩
  intro t hut
  by_cases hst : s = t.val
  · subst s
    exact .refl _
  exact pair_transitive_even_girth_neighbour_bypass hPair r hr hg p hp hus hut hst hsout t.property

#print axioms source_even_antipode_of_no_bypass
#print axioms hasGeodesicDeletion_of_neighbour_pair_transitive_even_girth
end GillibertGeodesicDeletion
