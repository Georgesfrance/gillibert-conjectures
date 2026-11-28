import OddCycleLocalBypass

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- Assemble FF minimum-odd-cycle bypasses and MF bypasses into the
complete, nonempty geodesic-deletion conclusion. -/
theorem hasGeodesicDeletion_of_odd_factor_local_bypasses
    {V : Type*} [Fintype V] [DecidableEq V]
    (G F M : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hdeg : ∀ x, 2 ≤ G.degree x)
    (hdecomp : G = F ⊔ M)
    (hunique : ∀ x y z, M.Adj x y → M.Adj x z → y = z)
    (hFF : ∀ u s t, F.Adj u s → F.Adj u t → s ≠ t →
      ∃ (hus : G.Adj u s) (hut : G.Adj u t) (r : ℕ) (q : G.Walk s t),
        ((q.cons hus).concat hut.symm).IsCycle ∧
        ((q.cons hus).concat hut.symm).length = 2*r+1 ∧
        ((q.cons hus).concat hut.symm).length = G.girth)
    (hMF : ∀ {u v : V} (p : G.Walk u v), p.length = G.dist u v →
      ∀ s t (hsout : s ∉ p.support) (htout : t ∉ p.support),
        M.Adj u s → F.Adj u t →
        (G.induce {z | z ∉ p.support}).Reachable ⟨s,hsout⟩ ⟨t,htout⟩) :
    HasGeodesicDeletion G := by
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
  have hsout : s ∉ p.support := fun h =>
    (Finset.mem_sdiff.mp hs).2 (List.mem_toFinset.mpr h)
  refine ⟨⟨s,hsout⟩,?_⟩
  intro t hut
  by_cases hst : s = t.val
  · subst s
    exact .refl _
  have hsdec : F.Adj u s ∨ M.Adj u s := by simpa only [hdecomp,SimpleGraph.sup_adj] using hus
  have htdec : F.Adj u t.val ∨ M.Adj u t.val := by simpa only [hdecomp,SimpleGraph.sup_adj] using hut
  rcases hsdec with hsF | hsM <;> rcases htdec with htF | htM
  · obtain ⟨hus',hut',r,q,hc,hlen,hmin⟩ := hFF u s t.val hsF htF hst
    exact minimum_odd_cycle_neighbour_bypass p hp hus' hut' hsout t.property r q hc hlen hmin
  · exact (hMF p hp t.val s t.property hsout htM hsF).symm
  · exact hMF p hp s t.val hsout t.property hsM htF
  · exact False.elim (hst (hunique u s t.val hsM htM))

#print axioms hasGeodesicDeletion_of_odd_factor_local_bypasses
end GillibertGeodesicDeletion
