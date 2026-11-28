import CommutingDoubleRunUniversal
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

namespace GillibertGeodesicDeletion

private theorem conjugate_in_pair_closure
    {H : Type*} [Group H] (x y g : H)
    (hx : g*x*g⁻¹∈Subgroup.closure ({x,y} : Set H))
    (hy : g*y*g⁻¹∈Subgroup.closure ({x,y} : Set H))
    {c : H} (hc : c∈Subgroup.closure ({x,y} : Set H)) :
    g*c*g⁻¹∈Subgroup.closure ({x,y} : Set H) := by
  let C := Subgroup.closure ({x,y} : Set H)
  refine Subgroup.closure_induction (p := fun c _ => g*c*g⁻¹∈C) ?_ ?_ ?_ ?_ hc
  · intro c hc
    have he : c=x ∨ c=y := by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hc
    rcases he with rfl | rfl
    · exact hx
    · exact hy
  · simp only [mul_one,mul_inv_cancel]
    exact C.one_mem
  · intro c d _ _ hc hd
    have hh := C.mul_mem hc hd
    have he : (g*c*g⁻¹)*(g*d*g⁻¹)=g*(c*d)*g⁻¹ := by group
    rwa [he] at hh
  · intro c _ hc
    have hh := C.inv_mem hc
    have he : (g*c*g⁻¹)⁻¹=g*c⁻¹*g⁻¹ := by group
    rwa [he] at hh

private theorem normalize_pair_closure_of_generator_images
    {H : Type*} [Group H] (x y g : H)
    (hx : g*x*g⁻¹∈Subgroup.closure ({x,y} : Set H))
    (hy : g*y*g⁻¹∈Subgroup.closure ({x,y} : Set H))
    (hix : g⁻¹*x*(g⁻¹)⁻¹∈Subgroup.closure ({x,y} : Set H))
    (hiy : g⁻¹*y*(g⁻¹)⁻¹∈Subgroup.closure ({x,y} : Set H)) :
    g∈Subgroup.normalizer (Subgroup.closure ({x,y} : Set H) : Set H) := by
  apply Subgroup.mem_normalizer_iff.mpr
  intro c
  constructor
  · exact conjugate_in_pair_closure x y g hx hy
  · intro hc
    have hh := conjugate_in_pair_closure x y g⁻¹ hix hiy hc
    have he : g⁻¹*(g*c*g⁻¹)*(g⁻¹)⁻¹=c := by group
    rwa [he] at hh

abbrev commutingUniversalCore : Subgroup CommutingDoubleRunUniversal :=
  commutingDoubleRunCore commutingUniversalF commutingUniversalM

instance commutingUniversalCore_normal : commutingUniversalCore.Normal := by
  let f := commutingUniversalF
  let m := commutingUniversalM
  let x := f*f
  let y := f*m
  let C := commutingUniversalCore
  have hx : x∈C := Subgroup.subset_closure (Or.inl rfl)
  have hy : y∈C := Subgroup.subset_closure (Or.inr rfl)
  have hxyi : x*y⁻¹∈C := C.mul_mem hx (C.inv_mem hy)
  have hmi : m⁻¹=m := by
    calc
      m⁻¹=m⁻¹*1 := by simp
      _=m⁻¹*(m*m) := by rw [commutingUniversalM_square]
      _=m := by group
  have hFX : f*x*f⁻¹=x := by dsimp [x]; group
  have hiFX : f⁻¹*x*f=x := by dsimp [x]; group
  have hFY : f*y*f⁻¹=x*y⁻¹ :=
    double_run_factor_conjugates_mixed_step f m commutingUniversalM_square
  have hiFY : f⁻¹*y*f=x*y⁻¹ :=
    commuting_double_run_inverse_factor_conjugates_mixed_step f m
      commutingUniversalM_square commutingUniversal_relation
  have hMX : m*x*m⁻¹=x := by simpa only [hmi] using commutingUniversal_relation
  have hMY : m*y*m⁻¹=x*y⁻¹ :=
    commuting_double_run_matching_conjugates_mixed_step f m
      commutingUniversalM_square commutingUniversal_relation
  have hfN : f∈Subgroup.normalizer (C : Set CommutingDoubleRunUniversal) := by
    apply normalize_pair_closure_of_generator_images x y f
    · rw [hFX]; exact hx
    · rw [hFY]; exact hxyi
    · rw [inv_inv,hiFX]; exact hx
    · rw [inv_inv,hiFY]; exact hxyi
  have hmN : m∈Subgroup.normalizer (C : Set CommutingDoubleRunUniversal) := by
    apply normalize_pair_closure_of_generator_images x y m
    · rw [hMX]; exact hx
    · rw [hMY]; exact hxyi
    · rw [hmi]; rw [hMX]; exact hx
    · rw [hmi]; rw [hMY]; exact hxyi
  apply Subgroup.normalizer_eq_top_iff.mp
  apply top_unique
  intro u _
  apply PresentedGroup.generated_by commutingDoubleRunRelators
    (Subgroup.normalizer (C : Set CommutingDoubleRunUniversal)) _ u
  intro b
  cases b
  · exact hmN
  · exact hfN

private theorem inv_eq_self_of_square_one {H : Type*} [Group H] (a : H)
    (ha : a*a=1) : a⁻¹=a := by
  calc
    a⁻¹=a⁻¹*1 := by simp
    _=a⁻¹*(a*a) := by rw [ha]
    _=a := by group

theorem commutingUniversal_two_coset_cover (u : CommutingDoubleRunUniversal) :
    ∃ c∈commutingUniversalCore,u=c ∨ u=c*commutingUniversalF := by
  let C := commutingUniversalCore
  let q : CommutingDoubleRunUniversal →* CommutingDoubleRunUniversal ⧸ C := QuotientGroup.mk' C
  let a := q commutingUniversalF
  have hker : q.ker=C := QuotientGroup.ker_mk' C
  have hx : commutingUniversalF*commutingUniversalF∈C := Subgroup.subset_closure (by simp)
  have hy : commutingUniversalF*commutingUniversalM∈C := Subgroup.subset_closure (by simp)
  have ha : a*a=1 := by
    have hh : q (commutingUniversalF*commutingUniversalF)=1 :=
      MonoidHom.mem_ker.mp (by rw [hker]; exact hx)
    simpa only [map_mul,a] using hh
  have hfm : a*q commutingUniversalM=1 := by
    have hh : q (commutingUniversalF*commutingUniversalM)=1 :=
      MonoidHom.mem_ker.mp (by rw [hker]; exact hy)
    simpa only [map_mul,a] using hh
  have hM : q commutingUniversalM=a := by
    calc
      q commutingUniversalM=a⁻¹*(a*q commutingUniversalM) := by group
      _=a⁻¹ := by rw [hfm,mul_one]
      _=a := inv_eq_self_of_square_one a ha
  let T : Subgroup (CommutingDoubleRunUniversal ⧸ C) :=
    { carrier := {z | z=1 ∨ z=a}
      one_mem' := Or.inl rfl
      mul_mem' := by rintro x y (rfl | rfl) (rfl | rfl) <;> simp [ha]
      inv_mem' := by
        intro x hx
        rcases hx with hx | hx
        · rw [hx,inv_one]; exact Or.inl rfl
        · rw [hx]; exact Or.inr (inv_eq_self_of_square_one a ha) }
  have hu : q u∈T := by
    change u∈T.comap q
    apply PresentedGroup.generated_by commutingDoubleRunRelators (T.comap q) _ u
    intro b
    cases b
    · change q commutingUniversalM∈T
      rw [hM]
      exact Or.inr rfl
    · change a∈T
      exact Or.inr rfl
  have hcases : q u=1 ∨ q u=a := hu
  rcases hcases with he | he
  · refine ⟨u,?_,Or.inl rfl⟩
    change u∈C
    rw [← hker]
    exact MonoidHom.mem_ker.mpr he
  · let c := u*commutingUniversalF⁻¹
    have hc0 : q c=1 := by
      change q (u*commutingUniversalF⁻¹)=1
      rw [map_mul,map_inv,he]
      exact mul_inv_cancel a
    have hc : c∈C := by rw [← hker]; exact MonoidHom.mem_ker.mpr hc0
    refine ⟨c,hc,Or.inr ?_⟩
    dsimp [c]
    group

#print axioms commutingUniversalCore_normal
#print axioms commutingUniversal_two_coset_cover
end GillibertGeodesicDeletion
