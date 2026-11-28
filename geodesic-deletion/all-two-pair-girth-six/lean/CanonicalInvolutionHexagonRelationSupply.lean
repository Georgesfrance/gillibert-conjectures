import TwoPairInvolutionHexagonCoherence

namespace GillibertGeodesicDeletion
open SimpleGraph

private theorem mul_involution_eq_one_forces_eq
    {H : Type*} [Group H] (s m : H) (hm : m*m=1) (h : s*m=1) : s=m := by
  have hh := congrArg (fun z => z*m) h
  simpa only [mul_assoc,hm,mul_one,one_mul] using hh

/-- Extract the alternating labels from an ACTUAL minimum cycle; matching
alternation is derived from its common-neighbour edges, not assumed. -/
theorem actual_involution_hexagon_supplies_coherent_relation
    {H : Type*} [Group H] (G : SimpleGraph H) (hgirth : G.girth=6)
    (m f g : H) (hm : m*m=1) (hf : f*f=1) (hg : g*g=1)
    (hmf : m≠f) (hfg : f≠g) (hgm : g≠m)
    (hstep : ∀ x s, s=m ∨ s=f ∨ s=g → G.Adj x (x*s))
    (hall : ∀ x y, G.Adj x y → y=x*m ∨ y=x*f ∨ y=x*g)
    (hcommon : ∀ x, MinimumCycleCommonNeighbour G x (x*m))
    (c : G.Walk 1 1) (hc : c.IsCycle) (hcl : c.length=6)
    (hc1 : c.getVert 1=m) (hc5 : c.getVert 5=f) :
    m*f*m*f*m*f=1 := by
  classical
  have hne (i j : ℕ) (hi : i<6) (hj : j<6) (hij : i≠j) :
      c.getVert i ≠ c.getVert j := by
    intro he
    apply hij
    exact hc.getVert_injOn' (by change i ≤ c.length-1; omega)
      (by change j ≤ c.length-1; omega) he
  have hN (i : ℕ) (hi : i≠0) (hil : i<6) :
      c.getVert i*m=c.getVert (i-1) ∨ c.getVert i*m=c.getVert (i+1) := by
    have hh := common_neighbour_selection_used_on_minimum_cycles G
      (fun x => x*m) hcommon 1 c hc (by omega) (c.getVert i) (c.getVert_mem_support i)
    change c.getVert i*m ∈ c.toSubgraph.neighborSet (c.getVert i) at hh
    rw [hc.neighborSet_toSubgraph_internal hi (by omega)] at hh
    exact hh
  obtain ⟨a,ha⟩ : ∃ a : Bool, c.getVert 2=m*(if a then f else g) := by
    have hh := hall (c.getVert 1) (c.getVert 2) (c.adj_getVert_succ (by omega))
    rcases hh with he | he | he
    · have he0 : c.getVert 2=c.getVert 0 := by simpa only [hc1,hm,Walk.getVert_zero] using he
      exact (hne 2 0 (by omega) (by omega) (by omega) he0).elim
    · exact ⟨true,by simpa [hc1] using he⟩
    · exact ⟨false,by simpa [hc1] using he⟩
  have h3 : c.getVert 3=c.getVert 2*m := by
    rcases hN 2 (by omega) (by omega) with he | he
    · have hs : (if a then f else g)*m=1 := by
        apply mul_left_cancel (a:=m)
        simpa only [ha,hc1,mul_assoc,mul_one] using he
      have hh := mul_involution_eq_one_forces_eq (if a then f else g) m hm hs
      cases a
      · exact (hgm (by simpa using hh)).elim
      · exact (hmf (by simpa using hh.symm)).elim
    · exact he.symm
  have h4 : c.getVert 4=f*m := by
    have he6 : c.getVert 6=(1:H) := by simpa only [← hcl] using c.getVert_length
    rcases hN 5 (by omega) (by omega) with he | he
    · simpa only [hc5] using he.symm
    · have hh : f*m=1 := by simpa only [hc5,he6] using he
      exact (hmf (mul_involution_eq_one_forces_eq f m hm hh).symm).elim
  obtain ⟨b,hb⟩ : ∃ b : Bool, c.getVert 4=c.getVert 3*(if b then f else g) := by
    have hh := hall (c.getVert 3) (c.getVert 4) (c.adj_getVert_succ (by omega))
    rcases hh with he | he | he
    · have he2 : c.getVert 4=c.getVert 2 := by
        simpa only [h3,mul_assoc,hm,mul_one] using he
      exact (hne 4 2 (by omega) (by omega) (by omega) he2).elim
    · exact ⟨true,by simpa using he⟩
    · exact ⟨false,by simpa using he⟩
  have hrel : m*(if a then f else g)*m*(if b then f else g)*m*f=1 := by
    calc
      _ = c.getVert 4*m*f := by rw [hb,h3,ha]
      _ = 1 := by rw [h4]; simp only [mul_assoc,hm,mul_one,hf]
  have hh := alternating_involution_hexagon_factor_labels_coherent G hgirth
    m f g hm hf hg hmf hfg hgm hstep hcommon a b true (by simpa using hrel)
  have hbtrue : b=true := hh.2
  have hatrue : a=true := hh.1.trans hbtrue
  simpa [hatrue,hbtrue] using hrel

#print axioms actual_involution_hexagon_supplies_coherent_relation
end GillibertGeodesicDeletion
