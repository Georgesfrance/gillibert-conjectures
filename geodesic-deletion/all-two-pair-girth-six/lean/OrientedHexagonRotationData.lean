import OrientedHexagonActualCycle
import RightGeneratorLeftTranslations
import CycleCoordinateResidualBypass

namespace GillibertGeodesicDeletion
open SimpleGraph

private def orientedLeftIso {H : Type*} [Group H] (G : SimpleGraph H) (m f : H)
    (hstep : ∀ x s, s=m ∨ s=f ∨ s=f⁻¹ → G.Adj x (x*s))
    (hall : ∀ x y, G.Adj x y → y=x*m ∨ y=x*f ∨ y=x*f⁻¹) (k : H) : G ≃g G :=
  rightGeneratorLeftTranslationIso G {m,f,f⁻¹}
    (fun x s hs => hstep x s hs)
    (by
      intro x y h
      rcases hall x y h with he | he | he
      · exact ⟨m,by simp,he⟩
      · exact ⟨f,by simp,he⟩
      · exact ⟨f⁻¹,by simp,he⟩) k

private theorem orientedLeftIso_apply {H : Type*} [Group H] (G : SimpleGraph H) (m f : H)
    (hstep : ∀ x s, s=m ∨ s=f ∨ s=f⁻¹ → G.Adj x (x*s))
    (hall : ∀ x y, G.Adj x y → y=x*m ∨ y=x*f ∨ y=x*f⁻¹) (k x : H) :
    orientedLeftIso G m f hstep hall k x=k*x := rfl

theorem oriented_hexagon_supplies_actual_rotation_data
    {H : Type*} [Group H] (G : SimpleGraph H) (hGirth : 4≤G.girth)
    (m f : H) (hm : m*m=1) (hf : f*f≠1)
    (hstep : ∀ x s, s=m ∨ s=f ∨ s=f⁻¹ → G.Adj x (x*s))
    (hall : ∀ x y, G.Adj x y → y=x*m ∨ y=x*f ∨ y=x*f⁻¹)
    (hrel : m*f*m*f*m*f=1) (u : H) :
    ∃ c : G.Walk u u, c.IsCycle ∧ c.length=6 ∧
      c.getVert 1=u*m ∧ c.getVert 2=u*m*f ∧ c.getVert 3=u*m*f*m ∧
      c.getVert 4=u*f⁻¹*m ∧ c.getVert 5=u*f⁻¹ ∧
      ∃ φ : G ≃g G, φ u=c.getVert 2 ∧ φ (c.getVert 1)=c.getVert 3 ∧
        φ (c.getVert 2)=c.getVert 4 ∧ φ (c.getVert 3)=c.getVert 5 := by
  obtain ⟨c,hc,hcl,hc1,hc2,hc3,hc4,hc5⟩ := oriented_hexagon_relation_supplies_actual_cycle G hGirth
    m f hm hf (fun x => hstep x m (Or.inl rfl)) (fun x => hstep x f (Or.inr (Or.inl rfl))) hrel
  let left := orientedLeftIso G m f hstep hall u
  have hleft : left 1=u := by simp [left,orientedLeftIso_apply]
  let C : G.Walk u u := (c.map left.toHom).copy hleft hleft
  have hC : C.IsCycle := by simpa [C] using hc.map left.injective
  have hCl : C.length=6 := by simpa [C] using hcl
  have hcoords (i : ℕ) : C.getVert i=u*c.getVert i :=
    (Walk.getVert_copy (c.map left.toHom) i hleft hleft).trans (Walk.getVert_map left.toHom c i)
  have hC1 : C.getVert 1=u*m := by rw [hcoords,hc1]
  have hC2 : C.getVert 2=u*m*f := by rw [hcoords,hc2,mul_assoc]
  have hC3 : C.getVert 3=u*m*f*m := by rw [hcoords,hc3]; simp only [mul_assoc]
  have hC4 : C.getVert 4=u*f⁻¹*m := by rw [hcoords,hc4,mul_assoc]
  have hC5 : C.getVert 5=u*f⁻¹ := by rw [hcoords,hc5]
  have h5 : m*f*m*f*m=f⁻¹ := by
    have hh := congrArg (fun z => z*f⁻¹) hrel
    simpa only [mul_assoc,mul_inv_cancel,mul_one,one_mul] using hh
  have h4 : m*f*m*f=f⁻¹*m := by
    have hh := congrArg (fun z => z*m) h5
    simpa only [mul_assoc,hm,mul_one] using hh
  let φ := orientedLeftIso G m f hstep hall (u*m*f*u⁻¹)
  refine ⟨C,hC,hCl,hC1,hC2,hC3,hC4,hC5,φ,?_,?_,?_,?_⟩
  · rw [hC2]; simp [φ,orientedLeftIso_apply,mul_assoc]
  · rw [hC1,hC3]; simp [φ,orientedLeftIso_apply,mul_assoc]
  · rw [hC2,hC4]
    change (u*m*f*u⁻¹)*(u*m*f)=u*f⁻¹*m
    have hh := congrArg (fun z => u*z) h4
    simpa only [mul_assoc,inv_mul_cancel_left] using hh
  · rw [hC3,hC5]
    change (u*m*f*u⁻¹)*(u*m*f*m)=u*f⁻¹
    have hh := congrArg (fun z => u*z) h5
    simpa only [mul_assoc,inv_mul_cancel_left] using hh

theorem oriented_hexagon_supplies_specified_residual_bypass
    {H : Type*} [Group H] [Fintype H] [DecidableEq H]
    (G : SimpleGraph H) [DecidableRel G.Adj] (hGirth : G.girth=6)
    (hdeg : ∀ x, G.degree x=3)
    (m f : H) (hm : m*m=1) (hf : f*f≠1)
    (hstep : ∀ x s, s=m ∨ s=f ∨ s=f⁻¹ → G.Adj x (x*s))
    (hall : ∀ x y, G.Adj x y → y=x*m ∨ y=x*f ∨ y=x*f⁻¹)
    (hrel : m*f*m*f*m*f=1)
    (hnonfull : ∀ x, ¬ (∀ a b, G.Adj x a → G.Adj x b → a≠b → MinimumCyclePair G x a b))
    {u v : H} (hua : G.Adj u (u*m)) (q : G.Walk (u*m) v)
    (hp : (q.cons hua).length=G.dist u v) (hq1 : q.getVert 1=u*m*f) :
    ∃ hy : u*f∉(q.cons hua).support, ∃ hz : u*m*f⁻¹∉(q.cons hua).support,
      (G.induce {s | s∉(q.cons hua).support}).Reachable ⟨u*f,hy⟩ ⟨u*m*f⁻¹,hz⟩ := by
  classical
  obtain ⟨c,hc,hcl,hc1,hc2,_,_,hc5⟩ := oriented_hexagon_relation_supplies_actual_cycle G (by omega)
    m f hm hf (fun x => hstep x m (Or.inl rfl)) (fun x => hstep x f (Or.inr (Or.inl rfl))) hrel
  let left := orientedLeftIso G m f hstep hall (u*m)
  have hleft : left 1=u*m := by simp [left,orientedLeftIso_apply]
  let C : G.Walk (u*m) (u*m) := (c.map left.toHom).copy hleft hleft
  have hC : C.IsCycle := by simpa [C] using hc.map left.injective
  have hCl : C.length=6 := by simpa [C] using hcl
  have hcoords (i : ℕ) : C.getVert i=(u*m)*c.getVert i :=
    (Walk.getVert_copy (c.map left.toHom) i hleft hleft).trans (Walk.getVert_map left.toHom c i)
  have hC1 : C.getVert 1=u := by rw [hcoords,hc1]; simp only [mul_assoc,hm,mul_one]
  have hC2 : C.getVert 2=u*f := by
    rw [hcoords,hc2]
    calc
      (u*m)*(m*f) = u*((m*m)*f) := by simp only [mul_assoc]
      _ = u*f := by rw [hm,one_mul]
  have hCpen : C.penultimate=u*m*f⁻¹ := by
    change C.getVert (C.length-1)=u*m*f⁻¹
    rw [hCl]
    change C.getVert 5=u*m*f⁻¹
    rw [hcoords,hc5]
  have hzq : u*m*f⁻¹≠q.getVert 1 := by
    rw [hq1]
    intro he
    have hh : f⁻¹=f := mul_left_cancel he
    apply hf
    calc
      f*f = f*f⁻¹ := congrArg (fun z => f*z) hh.symm
      _ = 1 := mul_inv_cancel f
  exact far_endpoint_cycle_coordinates_supply_specified_residual_bypass G (hdeg (u*m)) 3 (by omega)
    (by omega) (hnonfull (u*m)) hua q hp hzq C hC (by omega) hC1 hC2 hCpen

#print axioms oriented_hexagon_supplies_actual_rotation_data
#print axioms oriented_hexagon_supplies_specified_residual_bypass
end GillibertGeodesicDeletion
