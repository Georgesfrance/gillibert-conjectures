import CanonicalInvolutionHexagonRelationSupply
import MinimumCyclePairSupply

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- A real minimum neighbour pair supplies its coherent group relation;
no labelled walk, cycle chart, alternation, or group relation is assumed. -/
theorem minimum_involution_pair_supplies_hexagon_relation
    {H : Type*} [Group H] (G : SimpleGraph H) (hgirth : G.girth=6)
    (m f g : H) (hm : m*m=1) (hf : f*f=1) (hg : g*g=1)
    (hmf : m≠f) (hfg : f≠g) (hgm : g≠m)
    (hstep : ∀ x s, s=m ∨ s=f ∨ s=g → G.Adj x (x*s))
    (hall : ∀ x y, G.Adj x y → y=x*m ∨ y=x*f ∨ y=x*g)
    (hcommon : ∀ x, MinimumCycleCommonNeighbour G x (x*m))
    (hpair : MinimumCyclePair G 1 m f) : m*f*m*f*m*f=1 := by
  classical
  have hum : G.Adj 1 m := by simpa using hstep 1 m (Or.inl rfl)
  have huf : G.Adj 1 f := by simpa using hstep 1 f (Or.inr (Or.inl rfl))
  obtain ⟨q,hc,hcl⟩ := minimumCyclePair_supplies_path G 1 m f hum huf hpair
  let c := (q.cons hum).concat huf.symm
  have hcycle : c.IsCycle := hc
  have hlen : c.length=6 := hcl.trans hgirth
  have hfirst : c.getVert 1=m := by simp [c,Walk.concat_eq_append]
  have hlast : c.getVert 5=f := by
    have hh : c.penultimate=f := Walk.penultimate_concat (q.cons hum) huf.symm
    change c.getVert (c.length-1)=f at hh
    simpa only [hlen] using hh
  exact actual_involution_hexagon_supplies_coherent_relation G hgirth m f g
    hm hf hg hmf hfg hgm hstep hall hcommon c hcycle hlen hfirst hlast

#print axioms minimum_involution_pair_supplies_hexagon_relation
end GillibertGeodesicDeletion
