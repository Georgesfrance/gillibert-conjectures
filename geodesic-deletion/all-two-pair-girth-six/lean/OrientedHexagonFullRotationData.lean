import OrientedHexagonRotationData

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- The same ACTUAL cycle has one global automorphism with all SIX
rotation coordinates proved. The earlier four-coordinate API is preserved. -/
theorem oriented_hexagon_supplies_full_rotation_data
    {H : Type*} [Group H] (G : SimpleGraph H) (hGirth : 4≤G.girth)
    (m f : H) (hm : m*m=1) (hf : f*f≠1)
    (hstep : ∀ x s, s=m ∨ s=f ∨ s=f⁻¹ → G.Adj x (x*s))
    (hall : ∀ x y, G.Adj x y → y=x*m ∨ y=x*f ∨ y=x*f⁻¹)
    (hrel : m*f*m*f*m*f=1) (u : H) :
    ∃ c : G.Walk u u, c.IsCycle ∧ c.length=6 ∧
      c.getVert 1=u*m ∧ c.getVert 2=u*m*f ∧ c.getVert 3=u*m*f*m ∧
      c.getVert 4=u*f⁻¹*m ∧ c.getVert 5=u*f⁻¹ ∧
      ∃ φ : G ≃g G, φ u=c.getVert 2 ∧ φ (c.getVert 1)=c.getVert 3 ∧
        φ (c.getVert 2)=c.getVert 4 ∧ φ (c.getVert 3)=c.getVert 5 ∧
        φ (c.getVert 4)=u ∧ φ (c.getVert 5)=c.getVert 1 := by
  obtain ⟨c,hc,hcl,hc1,hc2,hc3,hc4,hc5,_⟩ :=
    oriented_hexagon_supplies_actual_rotation_data G hGirth m f hm hf hstep hall hrel u
  let S : Set H := {m,f,f⁻¹}
  have hSteps : ∀ x s, s∈S → G.Adj x (x*s) := fun x s hs => hstep x s hs
  have hAll : ∀ x y, G.Adj x y → ∃ s∈S, y=x*s := by
    intro x y h
    rcases hall x y h with he | he | he
    · exact ⟨m,by simp [S],he⟩
    · exact ⟨f,by simp [S],he⟩
    · exact ⟨f⁻¹,by simp [S],he⟩
  have h5 : m*f*m*f*m=f⁻¹ := by
    have hh := congrArg (fun z => z*f⁻¹) hrel
    simpa only [mul_assoc,mul_inv_cancel,mul_one,one_mul] using hh
  have h4 : m*f*m*f=f⁻¹*m := by
    have hh := congrArg (fun z => z*m) h5
    simpa only [mul_assoc,hm,mul_one] using hh
  let φ := rightGeneratorLeftTranslationIso G S hSteps hAll (u*m*f*u⁻¹)
  refine ⟨c,hc,hcl,hc1,hc2,hc3,hc4,hc5,φ,?_,?_,?_,?_,?_,?_⟩
  · rw [hc2]; simp [φ,mul_assoc]
  · rw [hc1,hc3]; simp [φ,mul_assoc]
  · rw [hc2,hc4]
    change (u*m*f*u⁻¹)*(u*m*f)=u*f⁻¹*m
    have hh := congrArg (fun z => u*z) h4
    simpa only [mul_assoc,inv_mul_cancel_left] using hh
  · rw [hc3,hc5]
    change (u*m*f*u⁻¹)*(u*m*f*m)=u*f⁻¹
    have hh := congrArg (fun z => u*z) h5
    simpa only [mul_assoc,inv_mul_cancel_left] using hh
  · rw [hc4]; simp [φ,mul_assoc,hm]
  · rw [hc5,hc1]; simp [φ,mul_assoc]

#print axioms oriented_hexagon_supplies_full_rotation_data
end GillibertGeodesicDeletion
