import ReducedHexagonCycle

namespace GillibertGeodesicDeletion
open SimpleGraph

private theorem two_distinct_involution_steps_ne
    {H : Type*} [Group H] (x s t : H) (hs : s*s=1) (hst : s≠t) :
    x ≠ x*s*t := by
  intro he
  have hh : s*t=1 := mul_left_cancel (show x*(s*t)=x*1 by
    simpa only [mul_assoc,mul_one] using he.symm)
  have h := congrArg (fun z => s*z) hh
  have ht : t=s := by simpa only [← mul_assoc,hs,one_mul,mul_one] using h
  exact hst ht.symm

/-- Build the actual coherent hexagon, with BOTH incident neighbours
fixed explicitly. This permits a specified residual bypass. -/
theorem involution_hexagon_relation_supplies_actual_cycle
    {H : Type*} [Group H] (G : SimpleGraph H) (hgirth : 4 ≤ G.girth)
    (m f : H) (hm : m*m=1) (hf : f*f=1) (hmf : m≠f)
    (hstepm : ∀ x, G.Adj x (x*m)) (hstepf : ∀ x, G.Adj x (x*f))
    (hrel : m*f*m*f*m*f=1) :
    ∃ c : G.Walk 1 1, c.IsCycle ∧ c.length=6 ∧ c.getVert 1=m ∧
      c.getVert 2=m*f ∧ c.getVert 3=m*f*m ∧
      c.getVert 4=m*f*m*f ∧ c.getVert 5=f := by
  have h01 : G.Adj 1 m := by simpa using hstepm 1
  have h12 := hstepf m
  have h23 := hstepm (m*f)
  have h34 := hstepf (m*f*m)
  have h45 := hstepm (m*f*m*f)
  have h50 : G.Adj (m*f*m*f*m) 1 := by simpa only [hrel] using hstepf (m*f*m*f*m)
  have h02 : (1:H)≠m*f := by
    simpa only [one_mul] using two_distinct_involution_steps_ne 1 m f hm hmf
  have h13 := two_distinct_involution_steps_ne m f m hf hmf.symm
  have h24 := two_distinct_involution_steps_ne (m*f) m f hm hmf
  have h35 := two_distinct_involution_steps_ne (m*f*m) f m hf hmf.symm
  have h40 : m*f*m*f≠(1:H) := by
    simpa only [hrel] using two_distinct_involution_steps_ne (m*f*m*f) m f hm hmf
  have h51 : m*f*m*f*m≠m := by
    have ht := two_distinct_involution_steps_ne (m*f*m*f*m) f m hf hmf.symm
    have he : m*f*m*f*m*f*m=m := by rw [hrel,one_mul]
    simpa only [he] using ht
  have h5 : m*f*m*f*m=f := by
    have hh := congrArg (fun z => z*f) hrel
    simpa only [mul_assoc,hf,mul_one,one_mul] using hh
  let c : G.Walk 1 1 := Walk.cons h01 (Walk.cons h12 (Walk.cons h23
    (Walk.cons h34 (Walk.cons h45 (Walk.cons h50 Walk.nil)))))
  refine ⟨c,?_,?_,?_,?_,?_,?_,?_⟩
  · exact reduced_hexagon_isCycle_of_girth_ge_four G hgirth h01 h12 h23 h34 h45 h50
      h02 h13 h24 h35 h40 h51
  all_goals simp [c,h5]

#print axioms involution_hexagon_relation_supplies_actual_cycle
end GillibertGeodesicDeletion
