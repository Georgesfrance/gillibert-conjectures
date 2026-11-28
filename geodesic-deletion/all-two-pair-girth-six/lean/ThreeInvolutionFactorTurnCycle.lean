import ReducedHexagonCycle
import ThreeInvolutionHexagonRelation

namespace GillibertGeodesicDeletion
open SimpleGraph

private theorem distinct_involution_steps_do_not_return
    {H : Type*} [Group H] (x s t : H) (hs : s*s=1) (hst : s≠t) :
    x ≠ x*s*t := by
  intro h
  have h0 : s*t=1 := mul_left_cancel (show x*(s*t)=x*1 by
    simpa only [mul_assoc,mul_one] using h.symm)
  have hh := congrArg (fun z => s*z) h0
  have ht : t=s := by
    simpa only [← mul_assoc,hs,one_mul,mul_one] using hh
  exact hst ht.symm

/-- The mixed relation produces an ACTUAL simple hexagon, with its two
consecutive factor steps displayed at indices one, two, three. The graph
need only contain right multiplication edges for the three generators. -/
theorem mixed_involution_hexagon_supplies_actual_factor_turn_cycle
    {H : Type*} [Group H] (G : SimpleGraph H) (hgirth : 4 ≤ G.girth)
    (m f g : H) (hm : m*m=1) (hf : f*f=1) (hg : g*g=1)
    (hmf : m≠f) (hfg : f≠g) (hgm : g≠m)
    (hstep : ∀ x s, s=m ∨ s=f ∨ s=g → G.Adj x (x*s))
    (hrel : m*f*m*f*m*g=1) :
    ∃ c : G.Walk 1 1, c.IsCycle ∧ c.length=6 ∧
      c.getVert 1=m ∧ c.getVert 2=m*f ∧ c.getVert 3=m*f*g := by
  have hw := mixed_involution_hexagon_supplies_factor_turn_relation m f g hm hf hg hrel
  have hclosed : m*f*g*m*f*g=1 := by simpa only [mul_assoc] using hw
  have h01 : G.Adj 1 m := by simpa using hstep 1 m (Or.inl rfl)
  have h12 := hstep m f (Or.inr (Or.inl rfl))
  have h23 := hstep (m*f) g (Or.inr (Or.inr rfl))
  have h34 := hstep (m*f*g) m (Or.inl rfl)
  have h45 := hstep (m*f*g*m) f (Or.inr (Or.inl rfl))
  have h50 : G.Adj (m*f*g*m*f) 1 := by
    simpa only [hclosed] using hstep (m*f*g*m*f) g (Or.inr (Or.inr rfl))
  have h02 : (1:H) ≠ m*f := by
    simpa only [one_mul] using distinct_involution_steps_do_not_return 1 m f hm hmf
  have h13 := distinct_involution_steps_do_not_return m f g hf hfg
  have h24 := distinct_involution_steps_do_not_return (m*f) g m hg hgm
  have h35 := distinct_involution_steps_do_not_return (m*f*g) m f hm hmf
  have h40 : m*f*g*m ≠ (1:H) := by
    simpa only [hclosed] using
      distinct_involution_steps_do_not_return (m*f*g*m) f g hf hfg
  have h51 : m*f*g*m*f ≠ m := by
    have ht := distinct_involution_steps_do_not_return (m*f*g*m*f) g m hg hgm
    have he : m*f*g*m*f*g*m=m := by rw [hclosed,one_mul]
    simpa only [he] using ht
  let c : G.Walk 1 1 := Walk.cons h01 (Walk.cons h12 (Walk.cons h23
    (Walk.cons h34 (Walk.cons h45 (Walk.cons h50 Walk.nil)))))
  refine ⟨c,?_,?_,?_,?_,?_⟩
  · exact reduced_hexagon_isCycle_of_girth_ge_four G hgirth h01 h12 h23 h34 h45 h50
      h02 h13 h24 h35 h40 h51
  all_goals simp [c]

#print axioms mixed_involution_hexagon_supplies_actual_factor_turn_cycle
end GillibertGeodesicDeletion
