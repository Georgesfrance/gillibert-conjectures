import ReducedHexagonCycle

namespace GillibertGeodesicDeletion
open SimpleGraph

private theorem two_steps_ne_of_product_ne_one
    {H : Type*} [Group H] (x s t : H) (hst : s*t≠1) : x≠x*s*t := by
  intro he
  exact hst (mul_left_cancel (show x*(s*t)=x*1 by
    simpa only [mul_assoc,mul_one] using he.symm))

/-- An oriented coherent relation supplies an ACTUAL minimum hexagon
and the coordinates needed by the order-three rotation argument. -/
theorem oriented_hexagon_relation_supplies_actual_cycle
    {H : Type*} [Group H] (G : SimpleGraph H) (hGirth : 4≤G.girth)
    (m f : H) (hm : m*m=1) (hf : f*f≠1)
    (hstepm : ∀ x, G.Adj x (x*m)) (hstepf : ∀ x, G.Adj x (x*f))
    (hrel : m*f*m*f*m*f=1) :
    ∃ c : G.Walk 1 1, c.IsCycle ∧ c.length=6 ∧ c.getVert 1=m ∧
      c.getVert 2=m*f ∧ c.getVert 3=m*f*m ∧
      c.getVert 4=f⁻¹*m ∧ c.getVert 5=f⁻¹ := by
  have hmf : m*f≠1 := by
    intro he
    have hh := congrArg (fun z => m*z) he
    have hfm : f=m := by simpa only [← mul_assoc,hm,one_mul,mul_one] using hh
    exact hf (by rw [hfm,hm])
  have hfm : f*m≠1 := by
    intro he
    have hh := congrArg (fun z => z*m) he
    have hfm : f=m := by simpa only [mul_assoc,hm,mul_one,one_mul] using hh
    exact hf (by rw [hfm,hm])
  have h5 : m*f*m*f*m=f⁻¹ := by
    have hh := congrArg (fun z => z*f⁻¹) hrel
    simpa only [mul_assoc,mul_inv_cancel,mul_one,one_mul] using hh
  have h4 : m*f*m*f=f⁻¹*m := by
    have hh := congrArg (fun z => z*m) h5
    simpa only [mul_assoc,hm,mul_one] using hh
  have h01 : G.Adj 1 m := by simpa using hstepm 1
  have h12 := hstepf m
  have h23 := hstepm (m*f)
  have h34 := hstepf (m*f*m)
  have h45 := hstepm (m*f*m*f)
  have h50 : G.Adj (m*f*m*f*m) 1 := by simpa only [hrel] using hstepf (m*f*m*f*m)
  have h02 : (1:H)≠m*f := by simpa only [one_mul] using two_steps_ne_of_product_ne_one 1 m f hmf
  have h13 := two_steps_ne_of_product_ne_one m f m hfm
  have h24 := two_steps_ne_of_product_ne_one (m*f) m f hmf
  have h35 := two_steps_ne_of_product_ne_one (m*f*m) f m hfm
  have h40 : m*f*m*f≠(1:H) := by
    simpa only [hrel] using two_steps_ne_of_product_ne_one (m*f*m*f) m f hmf
  have h51 : m*f*m*f*m≠m := by
    have hh := two_steps_ne_of_product_ne_one (m*f*m*f*m) f m hfm
    have he : m*f*m*f*m*f*m=m := by rw [hrel,one_mul]
    simpa only [he] using hh
  let c : G.Walk 1 1 := Walk.cons h01 (Walk.cons h12 (Walk.cons h23
    (Walk.cons h34 (Walk.cons h45 (Walk.cons h50 Walk.nil)))))
  refine ⟨c,?_,rfl,rfl,rfl,rfl,?_,?_⟩
  · exact reduced_hexagon_isCycle_of_girth_ge_four G hGirth h01 h12 h23 h34 h45 h50
      h02 h13 h24 h35 h40 h51
  · exact h4
  · exact h5

#print axioms oriented_hexagon_relation_supplies_actual_cycle
end GillibertGeodesicDeletion
