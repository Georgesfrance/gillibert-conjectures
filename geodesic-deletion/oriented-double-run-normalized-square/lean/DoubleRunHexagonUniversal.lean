import DoubleRunHexagonKernelAlgebra
import Mathlib.GroupTheory.PresentedGroup

namespace GillibertGeodesicDeletion

private def doubleRunFreeF : FreeGroup Bool := FreeGroup.of true
private def doubleRunFreeM : FreeGroup Bool := FreeGroup.of false

/-- A concrete universal presentation, not an assumed universal action. -/
def doubleRunRelators : Set (FreeGroup Bool) :=
  {doubleRunFreeM*doubleRunFreeM,
   doubleRunFreeM*(doubleRunFreeF*doubleRunFreeF)*doubleRunFreeM*
     (doubleRunFreeF*doubleRunFreeF)}

abbrev DoubleRunUniversal := PresentedGroup doubleRunRelators
def doubleRunUniversalF : DoubleRunUniversal := PresentedGroup.of true
def doubleRunUniversalM : DoubleRunUniversal := PresentedGroup.of false

theorem doubleRunUniversalM_square : doubleRunUniversalM*doubleRunUniversalM=1 := by
  have h := PresentedGroup.one_of_mem (rels := doubleRunRelators)
    (x := doubleRunFreeM*doubleRunFreeM) (by simp [doubleRunRelators])
  simpa only [map_mul,doubleRunFreeM,PresentedGroup.of,doubleRunUniversalM] using h

theorem doubleRunUniversal_relation :
    doubleRunUniversalM*(doubleRunUniversalF*doubleRunUniversalF)*doubleRunUniversalM=
      (doubleRunUniversalF*doubleRunUniversalF)⁻¹ := by
  have h := PresentedGroup.one_of_mem (rels := doubleRunRelators)
    (x := doubleRunFreeM*(doubleRunFreeF*doubleRunFreeF)*doubleRunFreeM*
      (doubleRunFreeF*doubleRunFreeF)) (by simp [doubleRunRelators])
  have h0 : (doubleRunUniversalM*(doubleRunUniversalF*doubleRunUniversalF)*doubleRunUniversalM)*
      (doubleRunUniversalF*doubleRunUniversalF)=1 := by
    simpa only [map_mul,doubleRunFreeM,doubleRunFreeF,PresentedGroup.of,
      doubleRunUniversalM,doubleRunUniversalF] using h
  have hh := congrArg (fun z => z*(doubleRunUniversalF*doubleRunUniversalF)⁻¹) h0
  simpa only [mul_assoc,mul_inv_cancel,mul_one,one_mul] using hh

/-- The evaluation map to any actual group satisfying the two displayed
relations is constructed from the presentation. Its kernel is a real
subgroup of this concrete universal group. -/
def doubleRunEvaluation {H : Type*} [Group H] (f m : H)
    (hm : m*m=1) (hr : m*(f*f)*m=(f*f)⁻¹) : DoubleRunUniversal →* H :=
  PresentedGroup.toGroup (f := fun b : Bool => if b then f else m) (by
    intro r hmem
    have hc : r=doubleRunFreeM*doubleRunFreeM ∨
      r=doubleRunFreeM*(doubleRunFreeF*doubleRunFreeF)*doubleRunFreeM*
        (doubleRunFreeF*doubleRunFreeF) := by
      simpa only [doubleRunRelators,Set.mem_insert_iff,Set.mem_singleton_iff] using hmem
    rcases hc with rfl | rfl
    · simpa [doubleRunFreeM] using hm
    · have hh : (m*(f*f)*m)*(f*f)=1 := by rw [hr,inv_mul_cancel]
      simpa [doubleRunFreeM,doubleRunFreeF] using hh)

@[simp] theorem doubleRunEvaluation_apply_F
    {H : Type*} [Group H] (f m : H) (hm : m*m=1) (hr : m*(f*f)*m=(f*f)⁻¹) :
    doubleRunEvaluation f m hm hr doubleRunUniversalF=f := by
  simp [doubleRunEvaluation,doubleRunUniversalF]

@[simp] theorem doubleRunEvaluation_apply_M
    {H : Type*} [Group H] (f m : H) (hm : m*m=1) (hr : m*(f*f)*m=(f*f)⁻¹) :
    doubleRunEvaluation f m hm hr doubleRunUniversalM=m := by
  simp [doubleRunEvaluation,doubleRunUniversalM]

theorem inverted_factor_satisfies_double_run
    {H : Type*} [Group H] (f m : H) (hm : m*m=1)
    (hr : m*(f*f)*m=(f*f)⁻¹) : m*(f⁻¹*f⁻¹)*m=(f⁻¹*f⁻¹)⁻¹ := by
  have hmi : m⁻¹=m := by
    calc
      m⁻¹=m⁻¹*1 := by simp
      _=m⁻¹*(m*m) := by rw [hm]
      _=m := by group
  have hh := congrArg Inv.inv hr
  simpa only [mul_inv_rev,inv_inv,hmi,mul_assoc] using hh

def doubleRunInverseHom : DoubleRunUniversal →* DoubleRunUniversal :=
  doubleRunEvaluation doubleRunUniversalF⁻¹ doubleRunUniversalM
    doubleRunUniversalM_square
    (inverted_factor_satisfies_double_run doubleRunUniversalF doubleRunUniversalM
      doubleRunUniversalM_square doubleRunUniversal_relation)

@[simp] theorem doubleRunInverseHom_apply_F :
    doubleRunInverseHom doubleRunUniversalF=doubleRunUniversalF⁻¹ := by
  simp [doubleRunInverseHom]

@[simp] theorem doubleRunInverseHom_apply_M :
    doubleRunInverseHom doubleRunUniversalM=doubleRunUniversalM := by
  simp [doubleRunInverseHom]

theorem doubleRunInverseHom_involutive : Function.Involutive doubleRunInverseHom := by
  have hh : doubleRunInverseHom.comp doubleRunInverseHom=
      MonoidHom.id DoubleRunUniversal := by
    apply PresentedGroup.ext
    intro b
    cases b
    · change doubleRunInverseHom (doubleRunInverseHom doubleRunUniversalM)=doubleRunUniversalM
      rw [doubleRunInverseHom_apply_M,doubleRunInverseHom_apply_M]
    · change doubleRunInverseHom (doubleRunInverseHom doubleRunUniversalF)=doubleRunUniversalF
      rw [doubleRunInverseHom_apply_F,map_inv,doubleRunInverseHom_apply_F,inv_inv]
  intro z
  exact DFunLike.congr_fun hh z

/-- The inversion symmetry is an ACTUAL automorphism of the universal
group. Descent to an actual graphical quotient still requires the kernel
containment argument; no such hypothesis is added to a graph theorem. -/
def doubleRunInverseAut : DoubleRunUniversal ≃* DoubleRunUniversal where
  toFun := doubleRunInverseHom
  invFun := doubleRunInverseHom
  left_inv := doubleRunInverseHom_involutive
  right_inv := doubleRunInverseHom_involutive
  map_mul' := doubleRunInverseHom.map_mul

#print axioms doubleRunUniversalM_square
#print axioms doubleRunUniversal_relation
#print axioms doubleRunEvaluation_apply_F
#print axioms doubleRunEvaluation_apply_M
#print axioms doubleRunInverseHom_involutive
#print axioms doubleRunInverseAut
end GillibertGeodesicDeletion
