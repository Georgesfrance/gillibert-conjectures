import EvenNonFullLinkBypass
import EvenPairTransport
import LocalBypass

namespace GillibertGeodesicDeletion
open SimpleGraph

private theorem neighbour_on_geodesic_eq_first
    {V : Type*} {G : SimpleGraph V} {u v z : V}
    (p : G.Walk u v) (hp : p.length = G.dist u v)
    (hz : G.Adj u z) (hm : z ∈ p.support) : z = p.getVert 1 := by
  obtain ⟨i,hi,hile⟩ := Walk.mem_support_iff_exists_getVert.mp hm
  have hd := geodesic_dist_getVert p hp 0 i (by omega) hile
  have hdist : G.dist u z = i := by
    simpa [hi,Nat.dist_eq_sub_of_le (Nat.zero_le i)] using hd
  have hi1 : i = 1 := by rw [SimpleGraph.dist_eq_one_iff_adj.mpr hz] at hdist; omega
  simpa [hi1] using hi.symm

/-- In the nonfull-link matching case, a failed deletion with connected
tail complement must start along the matching. No symmetry is assumed. -/
theorem first_edge_matching_of_failed_geodesic_deletion
    {V : Type*} [Fintype V] [DecidableEq V]
    (G F M : SimpleGraph V) [DecidableRel G.Adj]
    (hdecomp : G = F ⊔ M)
    {u a v : V} (hdeg : G.degree u = 3)
    (m : V) (hum : M.Adj u m) (hunique : ∀ x, M.Adj u x → x = m)
    (hMF : ∀ x y, M.Adj u x → F.Adj u y → MinimumCyclePair G u x y)
    (r : ℕ) (hr : 2 ≤ r) (hg : G.girth = 2*r)
    (hnotfull : ¬ (∀ x y, G.Adj u x → G.Adj u y → x ≠ y → MinimumCyclePair G u x y))
    (hua : G.Adj u a) (q : G.Walk a v)
    (hp : (q.cons hua).length = G.dist u v)
    (hTail : (G.induce {z | z ∉ q.support}).Connected)
    (hbad : ¬ (G.induce {z | z ∉ (q.cons hua).support}).Connected) : M.Adj u a := by
  classical
  by_contra hna
  let p := q.cons hua
  have hma : m ≠ a := by intro he; exact hna (he ▸ hum)
  have hMG : M ≤ G := by intro x y hxy; rw [hdecomp]; exact Or.inr hxy
  have hmout : m ∉ p.support := by
    intro hm
    have he := neighbour_on_geodesic_eq_first p hp (hMG hum) hm
    exact hma (by simpa [p] using he)
  obtain ⟨t,hut,hta,htm,hall⟩ := even_third_neighbour_of_degree_three
    G u a m hdeg hua (hMG hum) hma.symm
  have htout : t ∉ p.support := by
    intro ht
    have he := neighbour_on_geodesic_eq_first p hp hut ht
    exact hta (by simpa [p] using he)
  have htF : F.Adj u t := by
    have hh := hut
    rw [hdecomp] at hh
    exact hh.elim id (fun h => False.elim (htm (hunique t h)))
  have hreach := minimum_even_cycle_pair_bypass_of_nonfull_source_link G hdeg r hr hg
    hnotfull p hp (hMG hum) hut (hMF m t hum htF) hmout htout
  have hlocal : ∀ y : {z | z ∉ p.support}, G.Adj u y.val →
      (G.induce {z | z ∉ p.support}).Reachable ⟨m,hmout⟩ y := by
    intro y hy
    rcases hall y.val hy with he | he | he
    · exact False.elim (y.property (he ▸ (by simp [p])))
    · have he' : y = ⟨m,hmout⟩ := Subtype.ext he
      rw [he']
    · have he' : y = ⟨t,htout⟩ := Subtype.ext he
      rw [he']
      exact hreach
  have hu : u ∉ q.support :=
    ((Walk.cons_isPath_iff hua q).mp (p.isPath_of_length_eq_dist hp)).2
  have he : insert u {z | z ∉ p.support} = {z | z ∉ q.support} := by
    ext z
    simp only [Set.mem_insert_iff,Set.mem_ofPred,p,Walk.support_cons,List.mem_cons,not_or]
    constructor
    · rintro (rfl | ⟨_,hz⟩)
      · exact hu
      · exact hz
    · intro hz
      by_cases hzu : z = u
      · exact Or.inl hzu
      · exact Or.inr ⟨hzu,hz⟩
  apply hbad
  apply connected_induce_of_insert_bypass G {z | z ∉ p.support} u
    (by simp [p]) ?_ ⟨m,hmout⟩ hlocal
  rw [he]
  exact hTail

#print axioms first_edge_matching_of_failed_geodesic_deletion
end GillibertGeodesicDeletion
