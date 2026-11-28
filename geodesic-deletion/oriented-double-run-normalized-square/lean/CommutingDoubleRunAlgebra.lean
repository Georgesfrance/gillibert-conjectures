import DoubleRunHexagonCore

namespace GillibertGeodesicDeletion

private theorem inverse_of_involution {H : Type*} [Group H] (m : H)
    (hm : m*m=1) : m⁻¹=m := by
  calc
    m⁻¹=m⁻¹*1 := by simp
    _=m⁻¹*(m*m) := by rw [hm]
    _=m := by group

theorem commuting_double_run_matching_commutes_factor_square
    {H : Type*} [Group H] (f m : H) (hm : m*m=1)
    (hr : m*(f*f)*m=f*f) : Commute m (f*f) := by
  calc
    m*(f*f)=(m*(f*f)*m)*m := by rw [mul_assoc,hm,mul_one]
    _=(f*f)*m := by rw [hr]

theorem commuting_double_run_even_generators_commute
    {H : Type*} [Group H] (f m : H) (hm : m*m=1)
    (hr : m*(f*f)*m=f*f) : Commute (f*f) (f*m) := by
  have hF : Commute (f*f) f := by change (f*f)*f=f*(f*f); group
  have hM := (commuting_double_run_matching_commutes_factor_square f m hm hr).symm
  exact hF.mul_right hM

theorem commuting_double_run_matching_conjugates_mixed_step
    {H : Type*} [Group H] (f m : H) (hm : m*m=1)
    (hr : m*(f*f)*m=f*f) : m*(f*m)*m⁻¹=(f*f)*(f*m)⁻¹ := by
  have hMX := commuting_double_run_matching_commutes_factor_square f m hm hr
  calc
    m*(f*m)*m⁻¹=m*f := by group
    _=(m*(f*f))*f⁻¹ := by group
    _=((f*f)*m)*f⁻¹ := by rw [hMX.eq]
    _=(f*f)*(f*m)⁻¹ := by rw [mul_inv_rev,inverse_of_involution m hm]; group

theorem commuting_double_run_inverse_factor_conjugates_mixed_step
    {H : Type*} [Group H] (f m : H) (hm : m*m=1)
    (hr : m*(f*f)*m=f*f) : f⁻¹*(f*m)*f=(f*f)*(f*m)⁻¹ := by
  have hXY := commuting_double_run_even_generators_commute f m hm hr
  have hinner : (f*f)⁻¹*(f*m)*(f*f)=f*m := hXY.inv_mul_cancel
  calc
    f⁻¹*(f*m)*f=f*((f*f)⁻¹*(f*m)*(f*f))*f⁻¹ := by group
    _=f*(f*m)*f⁻¹ := by rw [hinner]
    _=(f*f)*(f*m)⁻¹ := double_run_factor_conjugates_mixed_step f m hm

def commutingDoubleRunCore {H : Type*} [Group H] (f m : H) : Subgroup H :=
  Subgroup.closure ({f*f,f*m} : Set H)

theorem commutingDoubleRunCore_elements_commute
    {H : Type*} [Group H] (f m : H) (hm : m*m=1)
    (hr : m*(f*f)*m=f*f)
    {a b : H} (ha : a∈commutingDoubleRunCore f m) (hb : b∈commutingDoubleRunCore f m) :
    Commute a b :=
  closure_commuting_pair_elements_commute (f*f) (f*m)
    (commuting_double_run_even_generators_commute f m hm hr) ha hb

/-- An actual collapse of the odd coset forces commuting graph
generators. It does NOT incorrectly assert (fm)^2=1. -/
theorem factor_mem_commutingDoubleRunCore_forces_generators_commute
    {H : Type*} [Group H] (f m : H) (hm : m*m=1)
    (hr : m*(f*f)*m=f*f) (hf : f∈commutingDoubleRunCore f m) : Commute m f := by
  have hy : f*m∈commutingDoubleRunCore f m := Subgroup.subset_closure (by simp)
  have hc : Commute f (f*m) := commutingDoubleRunCore_elements_commute f m hm hr hf hy
  have hconj : f*(f*m)*f⁻¹=f*m := by rw [hc.eq]; group
  have hFY := double_run_factor_conjugates_mixed_step f m hm
  have he : f*m=(f*f)*(f*m)⁻¹ := hconj.symm.trans hFY
  have hYY : (f*m)*(f*m)=f*f := by
    have hh := congrArg (fun z => z*(f*m)) he
    simpa only [mul_assoc,inv_mul_cancel,mul_one] using hh
  have h0 : m*f*m=f := by
    have hh := congrArg (fun z => f⁻¹*z) hYY
    simpa only [mul_assoc,inv_mul_cancel_left] using hh
  have hh := congrArg (fun z => z*m) h0
  change m*f=f*m
  simpa only [mul_assoc,hm,mul_one] using hh

#print axioms commuting_double_run_matching_commutes_factor_square
#print axioms commuting_double_run_even_generators_commute
#print axioms commuting_double_run_matching_conjugates_mixed_step
#print axioms commuting_double_run_inverse_factor_conjugates_mixed_step
#print axioms commutingDoubleRunCore_elements_commute
#print axioms factor_mem_commutingDoubleRunCore_forces_generators_commute
end GillibertGeodesicDeletion
