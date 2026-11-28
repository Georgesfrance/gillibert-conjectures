import ThreeInvolutionFactorTurnCycle
import NoOddTwoPairGlobal

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- No mixed involutive alternating hexagon can occur when right-matching
edges belong to EVERY minimum cycle at their incident vertex. The canonical
two-pair selection supplies exactly this common-neighbour property. -/
theorem mixed_involution_hexagon_impossible_of_common_matching_neighbour
    {H : Type*} [Group H] (G : SimpleGraph H) (hgirth : G.girth=6)
    (m f g : H) (hm : m*m=1) (hf : f*f=1) (hg : g*g=1)
    (hmf : m≠f) (hfg : f≠g) (hgm : g≠m)
    (hstep : ∀ x s, s=m ∨ s=f ∨ s=g → G.Adj x (x*s))
    (hcommon : ∀ x, MinimumCycleCommonNeighbour G x (x*m))
    (hrel : m*f*m*f*m*g=1) : False := by
  classical
  obtain ⟨c,hc,hcl,hc1,hc2,hc3⟩ :=
    mixed_involution_hexagon_supplies_actual_factor_turn_cycle G (by omega)
      m f g hm hf hg hmf hfg hgm hstep hrel
  have hused := common_neighbour_selection_used_on_minimum_cycles G
    (fun x => x*m) hcommon 1 c hc (by omega) (c.getVert 2) (c.getVert_mem_support 2)
  have hN := hc.neighborSet_toSubgraph_internal (show 2≠0 by decide)
    (show 2<c.length by omega)
  have hmem : c.getVert 2*m ∈ c.toSubgraph.neighborSet (c.getVert 2) := hused
  rw [hN] at hmem
  simp only [show 2-1=1 by decide, show 2+1=3 by decide,
    hc1,hc2,hc3,Set.mem_insert_iff,Set.mem_singleton_iff] at hmem
  rcases hmem with he | he
  · have hcancel (x : H) : m*(m*x)=x := by rw [← mul_assoc,hm,one_mul]
    have hh := congrArg (fun z => m*z*m) he
    have hfm : f=m := by
      simpa only [mul_assoc,hcancel,hm,mul_one,one_mul] using hh
    exact hmf hfm.symm
  · exact hgm (mul_left_cancel he).symm

#print axioms mixed_involution_hexagon_impossible_of_common_matching_neighbour
end GillibertGeodesicDeletion
