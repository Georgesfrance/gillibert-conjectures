import CommutingDoubleRunAlgebra
import Mathlib.GroupTheory.PresentedGroup

namespace GillibertGeodesicDeletion

private def commutingFreeF : FreeGroup Bool := FreeGroup.of true
private def commutingFreeM : FreeGroup Bool := FreeGroup.of false

def commutingDoubleRunRelators : Set (FreeGroup Bool) :=
  {commutingFreeM*commutingFreeM,
   commutingFreeM*(commutingFreeF*commutingFreeF)*commutingFreeM*
     (commutingFreeF*commutingFreeF)⁻¹}

abbrev CommutingDoubleRunUniversal := PresentedGroup commutingDoubleRunRelators
def commutingUniversalF : CommutingDoubleRunUniversal := PresentedGroup.of true
def commutingUniversalM : CommutingDoubleRunUniversal := PresentedGroup.of false

theorem commutingUniversalM_square : commutingUniversalM*commutingUniversalM=1 := by
  have h := PresentedGroup.one_of_mem (rels := commutingDoubleRunRelators)
    (x := commutingFreeM*commutingFreeM) (by simp [commutingDoubleRunRelators])
  simpa only [map_mul,commutingFreeM,PresentedGroup.of,commutingUniversalM] using h

theorem commutingUniversal_relation :
    commutingUniversalM*(commutingUniversalF*commutingUniversalF)*commutingUniversalM=
      commutingUniversalF*commutingUniversalF := by
  have h := PresentedGroup.one_of_mem (rels := commutingDoubleRunRelators)
    (x := commutingFreeM*(commutingFreeF*commutingFreeF)*commutingFreeM*
      (commutingFreeF*commutingFreeF)⁻¹) (by simp [commutingDoubleRunRelators])
  have h0 : (commutingUniversalM*(commutingUniversalF*commutingUniversalF)*commutingUniversalM)*
      (commutingUniversalF*commutingUniversalF)⁻¹=1 := by
    simpa only [map_mul,map_inv,commutingFreeM,commutingFreeF,PresentedGroup.of,
      commutingUniversalM,commutingUniversalF] using h
  exact mul_inv_eq_one.mp h0

def commutingDoubleRunEvaluation {H : Type*} [Group H] (f m : H)
    (hm : m*m=1) (hr : m*(f*f)*m=f*f) : CommutingDoubleRunUniversal →* H :=
  PresentedGroup.toGroup (f := fun b : Bool => if b then f else m) (by
    intro r hmem
    have hc : r=commutingFreeM*commutingFreeM ∨
      r=commutingFreeM*(commutingFreeF*commutingFreeF)*commutingFreeM*
        (commutingFreeF*commutingFreeF)⁻¹ := by
      simpa only [commutingDoubleRunRelators,Set.mem_insert_iff,Set.mem_singleton_iff] using hmem
    rcases hc with rfl | rfl
    · simpa [commutingFreeM] using hm
    · have hh : (m*(f*f)*m)*(f*f)⁻¹=1 := by rw [hr,mul_inv_cancel]
      simpa [commutingFreeM,commutingFreeF] using hh)

@[simp] theorem commutingDoubleRunEvaluation_apply_F
    {H : Type*} [Group H] (f m : H) (hm : m*m=1) (hr : m*(f*f)*m=f*f) :
    commutingDoubleRunEvaluation f m hm hr commutingUniversalF=f := by
  simp [commutingDoubleRunEvaluation,commutingUniversalF]

@[simp] theorem commutingDoubleRunEvaluation_apply_M
    {H : Type*} [Group H] (f m : H) (hm : m*m=1) (hr : m*(f*f)*m=f*f) :
    commutingDoubleRunEvaluation f m hm hr commutingUniversalM=m := by
  simp [commutingDoubleRunEvaluation,commutingUniversalM]

theorem inverted_factor_satisfies_commuting_double_run
    {H : Type*} [Group H] (f m : H) (hm : m*m=1)
    (hr : m*(f*f)*m=f*f) : m*(f⁻¹*f⁻¹)*m=f⁻¹*f⁻¹ := by
  have hmi : m⁻¹=m := by
    calc
      m⁻¹=m⁻¹*1 := by simp
      _=m⁻¹*(m*m) := by rw [hm]
      _=m := by group
  simpa only [mul_inv_rev,hmi,mul_assoc] using congrArg Inv.inv hr

def commutingDoubleRunInverseHom : CommutingDoubleRunUniversal →* CommutingDoubleRunUniversal :=
  commutingDoubleRunEvaluation commutingUniversalF⁻¹ commutingUniversalM
    commutingUniversalM_square
    (inverted_factor_satisfies_commuting_double_run commutingUniversalF commutingUniversalM
      commutingUniversalM_square commutingUniversal_relation)

@[simp] theorem commutingDoubleRunInverseHom_apply_F :
    commutingDoubleRunInverseHom commutingUniversalF=commutingUniversalF⁻¹ := by
  simp [commutingDoubleRunInverseHom]

@[simp] theorem commutingDoubleRunInverseHom_apply_M :
    commutingDoubleRunInverseHom commutingUniversalM=commutingUniversalM := by
  simp [commutingDoubleRunInverseHom]

theorem commutingDoubleRunInverseHom_involutive : Function.Involutive commutingDoubleRunInverseHom := by
  have hh : commutingDoubleRunInverseHom.comp commutingDoubleRunInverseHom=
      MonoidHom.id CommutingDoubleRunUniversal := by
    apply PresentedGroup.ext
    intro b
    cases b
    · change commutingDoubleRunInverseHom (commutingDoubleRunInverseHom commutingUniversalM)=commutingUniversalM
      rw [commutingDoubleRunInverseHom_apply_M,commutingDoubleRunInverseHom_apply_M]
    · change commutingDoubleRunInverseHom (commutingDoubleRunInverseHom commutingUniversalF)=commutingUniversalF
      rw [commutingDoubleRunInverseHom_apply_F,map_inv,commutingDoubleRunInverseHom_apply_F,inv_inv]
  intro z
  exact DFunLike.congr_fun hh z

def commutingDoubleRunInverseAut : CommutingDoubleRunUniversal ≃* CommutingDoubleRunUniversal where
  toFun := commutingDoubleRunInverseHom
  invFun := commutingDoubleRunInverseHom
  left_inv := commutingDoubleRunInverseHom_involutive
  right_inv := commutingDoubleRunInverseHom_involutive
  map_mul' := commutingDoubleRunInverseHom.map_mul

#print axioms commutingUniversalM_square
#print axioms commutingUniversal_relation
#print axioms commutingDoubleRunEvaluation_apply_F
#print axioms commutingDoubleRunEvaluation_apply_M
#print axioms commutingDoubleRunInverseHom_involutive
#print axioms commutingDoubleRunInverseAut
end GillibertGeodesicDeletion
