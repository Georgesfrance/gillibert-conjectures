import DoubleRunHexagonCosetCover
import DoubleRunHexagonGirthObstructions

namespace GillibertGeodesicDeletion
open SimpleGraph

theorem map_doubleRunSquareCore_mem
    {U H : Type*} [Group U] [Group H] (q : U →* H) (f m : U)
    {c : U} (hc : c ∈ doubleRunSquareCore f m) :
    q c ∈ doubleRunSquareCore (q f) (q m) := by
  let T := doubleRunSquareCore (q f) (q m)
  have hle : doubleRunSquareCore f m ≤ T.comap q := by
    apply (Subgroup.closure_le (K := T.comap q)).mpr
    intro z hz
    have he : z=f*f ∨ z=(f*m)*(f*m) := by
      simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hz
    rcases he with rfl | rfl
    · change q (f*f)∈T
      rw [map_mul]
      exact Subgroup.subset_closure (by simp)
    · change q ((f*m)*(f*m))∈T
      simp only [map_mul]
      exact Subgroup.subset_closure (by simp)
  exact hle hc

private theorem right_factor_image_mem_core_of_kernel_product
    {U H : Type*} [Group U] [Group H] (q : U →* H) (f m c r u : U)
    (hc : c∈doubleRunSquareCore f m) (hu : u=c*r) (hku : q u=1) :
    q r∈doubleRunSquareCore (q f) (q m) := by
  let T := doubleRunSquareCore (q f) (q m)
  have hqc : q c∈T := map_doubleRunSquareCore_mem q f m hc
  have hprod : q c*q r=1 := by rw [← map_mul,← hu]; exact hku
  have he : q r=(q c)⁻¹ := by
    calc
      q r=(q c)⁻¹*(q c*q r) := by group
      _=(q c)⁻¹ := by rw [hprod,mul_one]
  rw [he]
  exact T.inv_mem hqc

/-- Kernel containment is DERIVED from the actual graph, not assumed.
The only graph inputs are actual generator edges and ordinary girth;
all three forbidden nontrivial cosets are eliminated internally. -/
theorem doubleRun_kernel_contained_core_of_actual_generator_girth
    {H : Type*} [Group H] (q : DoubleRunUniversal →* H)
    (G : SimpleGraph H) (hg : 5 ≤ G.girth)
    (hf : q doubleRunUniversalF*q doubleRunUniversalF≠1)
    (hF : ∀ u,G.Adj u (u*q doubleRunUniversalF))
    (hFi : ∀ u,G.Adj u (u*(q doubleRunUniversalF)⁻¹))
    (hM : ∀ u,G.Adj u (u*q doubleRunUniversalM)) :
    q.ker ≤ doubleRunUniversalCore := by
  let f := q doubleRunUniversalF
  let m := q doubleRunUniversalM
  let T := doubleRunSquareCore f m
  have hm : m*m=1 := by
    have hh := congrArg q doubleRunUniversalM_square
    simpa only [map_mul,map_one] using hh
  have hr : m*(f*f)*m=(f*f)⁻¹ := by
    have hh := congrArg q doubleRunUniversal_relation
    simpa only [map_mul,map_inv] using hh
  have hnoX := oriented_generator_girth_forbids_factor_fourth_power G hg f hf hF hFi
  have hnoY := oriented_generator_girth_forbids_mixed_square G hg f m hm hf hF hFi hM
  have hx : f*f∈T := Subgroup.subset_closure (by simp)
  intro u hku
  have hku' : q u=1 := MonoidHom.mem_ker.mp hku
  obtain ⟨c,hc,hcase⟩ := doubleRunUniversal_four_coset_cover u
  rcases hcase with he | he | he | he
  · rw [he]
    exact hc
  · have hfc : f∈T := right_factor_image_mem_core_of_kernel_product q
      doubleRunUniversalF doubleRunUniversalM c doubleRunUniversalF u hc he hku'
    exact (hnoY (factor_mem_doubleRunSquareCore_forces_mixed_square_one f m hm hr hfc)).elim
  · have hmc : m∈T := right_factor_image_mem_core_of_kernel_product q
      doubleRunUniversalF doubleRunUniversalM c doubleRunUniversalM u hc he hku'
    have hcomm : Commute m (f*f) := doubleRunSquareCore_elements_commute f m hm hr hmc hx
    have hmi : m⁻¹=m := by
      calc
        m⁻¹=m⁻¹*1 := by simp
        _=m⁻¹*(m*m) := by rw [hm]
        _=m := by group
    have hi : m*(f*f)*m⁻¹=(f*f)⁻¹ := by simpa only [hmi] using hr
    exact (hnoX (commuting_inverter_forces_square_one (f*f) m hcomm hi)).elim
  · have hyc : f*m∈T := by
      have hh := right_factor_image_mem_core_of_kernel_product q
        doubleRunUniversalF doubleRunUniversalM c
        (doubleRunUniversalF*doubleRunUniversalM) u hc he hku'
      simpa only [map_mul] using hh
    have hcomm : Commute (f*m) (f*f) := doubleRunSquareCore_elements_commute f m hm hr hyc hx
    have hi := double_run_mixed_step_inverts_factor_square f m hm hr
    exact (hnoX (commuting_inverter_forces_square_one (f*f) (f*m) hcomm hi)).elim

#print axioms map_doubleRunSquareCore_mem
#print axioms doubleRun_kernel_contained_core_of_actual_generator_girth
end GillibertGeodesicDeletion
