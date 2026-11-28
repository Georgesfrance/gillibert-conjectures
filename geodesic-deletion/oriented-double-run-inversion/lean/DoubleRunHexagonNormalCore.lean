import DoubleRunHexagonCore
import DoubleRunHexagonUniversal
import Mathlib.Algebra.Group.Subgroup.Basic

namespace GillibertGeodesicDeletion

private theorem conjugate_mem_closure_pair
    {H : Type*} [Group H] (x z g : H)
    (hX : g*x*g⁻¹ ∈ Subgroup.closure ({x,z} : Set H))
    (hZ : g*z*g⁻¹ ∈ Subgroup.closure ({x,z} : Set H))
    {c : H} (hc : c ∈ Subgroup.closure ({x,z} : Set H)) :
    g*c*g⁻¹ ∈ Subgroup.closure ({x,z} : Set H) := by
  let C := Subgroup.closure ({x,z} : Set H)
  refine Subgroup.closure_induction
    (p := fun c _ => g*c*g⁻¹ ∈ C) ?_ ?_ ?_ ?_ hc
  · intro c hc
    have he : c=x ∨ c=z := by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hc
    rcases he with rfl | rfl
    · exact hX
    · exact hZ
  · simp only [mul_one,mul_inv_cancel]
    exact C.one_mem
  · intro a b _ _ ha hb
    have hh := C.mul_mem ha hb
    have he : (g*a*g⁻¹)*(g*b*g⁻¹)=g*(a*b)*g⁻¹ := by group
    rwa [he] at hh
  · intro a _ ha
    have hh := C.inv_mem ha
    have he : (g*a*g⁻¹)⁻¹=g*a⁻¹*g⁻¹ := by group
    rwa [he] at hh

private theorem mem_normalizer_closure_pair_of_generator_images
    {H : Type*} [Group H] (x z g : H)
    (hX : g*x*g⁻¹ ∈ Subgroup.closure ({x,z} : Set H))
    (hZ : g*z*g⁻¹ ∈ Subgroup.closure ({x,z} : Set H))
    (hiX : g⁻¹*x*(g⁻¹)⁻¹ ∈ Subgroup.closure ({x,z} : Set H))
    (hiZ : g⁻¹*z*(g⁻¹)⁻¹ ∈ Subgroup.closure ({x,z} : Set H)) :
    g ∈ Subgroup.normalizer (Subgroup.closure ({x,z} : Set H) : Set H) := by
  apply Subgroup.mem_normalizer_iff.mpr
  intro c
  constructor
  · exact conjugate_mem_closure_pair x z g hX hZ
  · intro hc
    have hh := conjugate_mem_closure_pair x z g⁻¹ hiX hiZ hc
    have he : g⁻¹*(g*c*g⁻¹)*(g⁻¹)⁻¹=c := by group
    rwa [he] at hh

private theorem backward_inverting_conjugation
    {H : Type*} [Group H] (g z : H) (h : g*z*g⁻¹=z⁻¹) :
    g⁻¹*z*g=z⁻¹ := by
  have hi : g*z⁻¹*g⁻¹=z := by
    simpa only [mul_inv_rev,inv_inv,mul_assoc] using congrArg Inv.inv h
  calc
    g⁻¹*z*g=g⁻¹*(g*z⁻¹*g⁻¹)*g := by rw [hi]
    _=z⁻¹ := by group

/-- Normality is derived from the two generators and their displayed
relation. No normal-core assumption is supplied. -/
theorem doubleRunSquareCore_normal_of_generated
    {H : Type*} [Group H] (f m : H) (hm : m*m=1)
    (hr : m*(f*f)*m=(f*f)⁻¹)
    (hgen : ∀ K : Subgroup H,f∈K → m∈K → ∀ u : H,u∈K) :
    (doubleRunSquareCore f m).Normal := by
  let x := f*f
  let y := f*m
  let z := y*y
  let C := Subgroup.closure ({x,z} : Set H)
  have hx : x∈C := Subgroup.subset_closure (by simp)
  have hz : z∈C := Subgroup.subset_closure (by simp)
  have hzi : z⁻¹∈C := C.inv_mem hz
  have hxi : x⁻¹∈C := C.inv_mem hx
  have hmi : m⁻¹=m := by
    calc
      m⁻¹=m⁻¹*1 := by simp
      _=m⁻¹*(m*m) := by rw [hm]
      _=m := by group
  have hYX : y*x*y⁻¹=x⁻¹ := double_run_mixed_step_inverts_factor_square f m hm hr
  have hFY : f*y*f⁻¹=x*y⁻¹ := double_run_factor_conjugates_mixed_step f m hm
  have hFX : f*x*f⁻¹=x := by dsimp [x]; group
  have hiFX : f⁻¹*x*f=x := by dsimp [x]; group
  have hFZ : f*z*f⁻¹=z⁻¹ := factor_conjugates_mixed_square_to_inverse f x y hYX hFY
  have hiFZ : f⁻¹*z*f=z⁻¹ := backward_inverting_conjugation f z hFZ
  have hMX : m*x*m⁻¹=x⁻¹ := by simpa only [hmi] using hr
  have hYZ : y*z*y⁻¹=z := by dsimp [z]; group
  have hMZ : m*z*m⁻¹=z⁻¹ := by
    calc
      m*z*m⁻¹=f⁻¹*(y*z*y⁻¹)*f := by dsimp [y]; group
      _=f⁻¹*z*f := by rw [hYZ]
      _=z⁻¹ := hiFZ
  have hfN : f ∈ Subgroup.normalizer (C : Set H) := by
    apply mem_normalizer_closure_pair_of_generator_images x z f
    · rw [hFX]; exact hx
    · rw [hFZ]; exact hzi
    · rw [inv_inv,hiFX]; exact hx
    · rw [inv_inv,hiFZ]; exact hzi
  have hmN : m ∈ Subgroup.normalizer (C : Set H) := by
    apply mem_normalizer_closure_pair_of_generator_images x z m
    · rw [hMX]; exact hxi
    · rw [hMZ]; exact hzi
    · rw [hmi]; rw [hMX]; exact hxi
    · rw [hmi]; rw [hMZ]; exact hzi
  have hall := hgen (Subgroup.normalizer (C : Set H)) hfN hmN
  change C.Normal
  apply Subgroup.normalizer_eq_top_iff.mp
  apply top_unique
  intro u _
  exact hall u

abbrev doubleRunUniversalCore : Subgroup DoubleRunUniversal :=
  doubleRunSquareCore doubleRunUniversalF doubleRunUniversalM

/-- The concrete universal group's core is genuinely normal; generation
is discharged by the actual PresentedGroup generators. -/
instance doubleRunUniversalCore_normal : doubleRunUniversalCore.Normal := by
  apply doubleRunSquareCore_normal_of_generated doubleRunUniversalF doubleRunUniversalM
    doubleRunUniversalM_square doubleRunUniversal_relation
  intro K hf hm u
  apply PresentedGroup.generated_by doubleRunRelators K _ u
  intro b
  cases b
  · exact hm
  · exact hf

#print axioms doubleRunSquareCore_normal_of_generated
#print axioms doubleRunUniversalCore_normal
end GillibertGeodesicDeletion
