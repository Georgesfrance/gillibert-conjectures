import DoubleRunHexagonKernelAlgebra
import Mathlib.Algebra.Group.Subgroup.Lattice

namespace GillibertGeodesicDeletion

/-- Existence of power coordinates in a two-generator abelian subgroup
is DERIVED by subgroup closure induction; uniqueness is unnecessary. -/
theorem mem_closure_commuting_pair_has_power_expression
    {H : Type*} [Group H] (x z : H) (hXZ : Commute x z)
    {c : H} (hc : c ∈ Subgroup.closure ({x,z} : Set H)) :
    ∃ i j : ℤ,c=x^i*z^j := by
  refine Subgroup.closure_induction
    (k := ({x,z} : Set H)) (p := fun w _ => ∃ i j : ℤ,w=x^i*z^j)
    ?_ ?_ ?_ ?_ hc
  · intro w hw
    have he : w=x ∨ w=z := by
      simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hw
    rcases he with rfl | rfl
    · exact ⟨1,0,by simp⟩
    · exact ⟨0,1,by simp⟩
  · exact ⟨0,0,by simp⟩
  · intro a b _ _ ha hb
    obtain ⟨i,j,rfl⟩ := ha
    obtain ⟨k,l,rfl⟩ := hb
    refine ⟨i+k,j+l,?_⟩
    calc
      (x^i*z^j)*(x^k*z^l)=x^i*(z^j*x^k)*z^l := by group
      _=x^i*(x^k*z^j)*z^l := by rw [(hXZ.zpow_zpow k j).symm.eq]
      _=x^(i+k)*z^(j+l) := by rw [zpow_add,zpow_add]; group
  · intro a _ ha
    obtain ⟨i,j,rfl⟩ := ha
    refine ⟨-i,-j,?_⟩
    rw [mul_inv_rev,zpow_neg,zpow_neg]
    exact (hXZ.zpow_zpow i j).inv_left.inv_right.eq.symm

theorem closure_commuting_pair_elements_commute
    {H : Type*} [Group H] (x z : H) (hXZ : Commute x z)
    {a b : H} (ha : a ∈ Subgroup.closure ({x,z} : Set H))
    (hb : b ∈ Subgroup.closure ({x,z} : Set H)) : Commute a b := by
  obtain ⟨i,j,rfl⟩ := mem_closure_commuting_pair_has_power_expression x z hXZ ha
  obtain ⟨k,l,rfl⟩ := mem_closure_commuting_pair_has_power_expression x z hXZ hb
  apply Commute.mul_left
  · exact ((Commute.refl x).zpow_zpow i k).mul_right (hXZ.zpow_zpow i l)
  · exact (hXZ.symm.zpow_zpow j k).mul_right ((Commute.refl z).zpow_zpow j l)

def doubleRunSquareCore {H : Type*} [Group H] (f m : H) : Subgroup H :=
  Subgroup.closure ({f*f,(f*m)*(f*m)} : Set H)

theorem doubleRunSquareCore_elements_commute
    {H : Type*} [Group H] (f m : H) (hm : m*m=1)
    (hr : m*(f*f)*m=(f*f)⁻¹)
    {a b : H} (ha : a ∈ doubleRunSquareCore f m) (hb : b ∈ doubleRunSquareCore f m) :
    Commute a b := by
  have hXZ := inverter_square_commutes (f*f) (f*m)
    (double_run_mixed_step_inverts_factor_square f m hm hr)
  exact closure_commuting_pair_elements_commute (f*f) ((f*m)*(f*m)) hXZ ha hb

/-- Membership in the actual square core supplies the expression needed
by the delicate fC obstruction. No power-expression premise remains. -/
theorem factor_mem_doubleRunSquareCore_forces_mixed_square_one
    {H : Type*} [Group H] (f m : H) (hm : m*m=1)
    (hr : m*(f*f)*m=(f*f)⁻¹) (hf : f ∈ doubleRunSquareCore f m) :
    (f*m)*(f*m)=1 := by
  have hXZ := inverter_square_commutes (f*f) (f*m)
    (double_run_mixed_step_inverts_factor_square f m hm hr)
  obtain ⟨i,j,he⟩ := mem_closure_commuting_pair_has_power_expression
    (f*f) ((f*m)*(f*m)) hXZ hf
  exact double_run_factor_in_square_core_forces_mixed_square_one f m hm hr i j he

#print axioms mem_closure_commuting_pair_has_power_expression
#print axioms closure_commuting_pair_elements_commute
#print axioms doubleRunSquareCore_elements_commute
#print axioms factor_mem_doubleRunSquareCore_forces_mixed_square_one
end GillibertGeodesicDeletion
