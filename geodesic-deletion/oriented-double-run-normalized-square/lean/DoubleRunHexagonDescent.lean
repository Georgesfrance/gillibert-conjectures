import DoubleRunHexagonKernelContainment

namespace GillibertGeodesicDeletion

/-- An actual endomorphism descends through an actual surjection once
its kernel stability has been proved; the descended involution is built
explicitly, not supplied as a symmetry hypothesis. -/
theorem descend_involutive_endomorphism_of_surjective
    {U H : Type*} [Group U] [Group H] (q : U →* H)
    (hq : Function.Surjective q) (a : U →* U) (ha : Function.Involutive a)
    (hker : ∀ u : U,q u=1 → q (a u)=1) :
    ∃ e : H ≃* H,Function.Involutive e ∧ ∀ u : U,e (q u)=q (a u) := by
  classical
  let c : H → U := fun h => Classical.choose (hq h)
  have hc (h : H) : q (c h)=h := Classical.choose_spec (hq h)
  have hrespect (u v : U) (he : q u=q v) : q (a u)=q (a v) := by
    have h0 : q (u*v⁻¹)=1 := by rw [map_mul,map_inv,he,mul_inv_cancel]
    have h1 := hker (u*v⁻¹) h0
    have h2 : q (a u)*(q (a v))⁻¹=1 := by simpa only [map_mul,map_inv] using h1
    exact mul_inv_eq_one.mp h2
  let d : H → H := fun h => q (a (c h))
  have hd (u : U) : d (q u)=q (a u) := hrespect (c (q u)) u (hc (q u))
  have hdmul (h k : H) : d (h*k)=d h*d k := by
    calc
      d (h*k)=d (q (c h*c k)) := by rw [map_mul,hc,hc]
      _=q (a (c h*c k)) := hd _
      _=d h*d k := by simp only [map_mul,d]
  have hdd : Function.Involutive d := by
    intro h
    obtain ⟨u,rfl⟩ := hq h
    calc
      d (d (q u))=d (q (a u)) := congrArg d (hd u)
      _=q (a (a u)) := hd (a u)
      _=q u := congrArg q (ha u)
  let e : H ≃* H :=
    { toFun := d
      invFun := d
      left_inv := hdd
      right_inv := hdd
      map_mul' := hdmul }
  exact ⟨e,hdd,hd⟩

/-- On the actual core, universal inversion is exactly conjugation by
Y=fm. This identity is proved by subgroup closure induction. -/
theorem doubleRun_inverse_eq_conjugation_on_core
    {u : DoubleRunUniversal} (hu : u∈doubleRunUniversalCore) :
    doubleRunInverseHom u=(doubleRunUniversalF*doubleRunUniversalM)*u*
      (doubleRunUniversalF*doubleRunUniversalM)⁻¹ := by
  let f := doubleRunUniversalF
  let m := doubleRunUniversalM
  let x := f*f
  let y := f*m
  let z := y*y
  let a := doubleRunInverseHom
  have hAF : a f=f⁻¹ := doubleRunInverseHom_apply_F
  have hAM : a m=m := doubleRunInverseHom_apply_M
  have hYX : y*x*y⁻¹=x⁻¹ := double_run_mixed_step_inverts_factor_square f m
    doubleRunUniversalM_square doubleRunUniversal_relation
  have hYXinv : y*x⁻¹*y⁻¹=x := by
    simpa only [mul_inv_rev,inv_inv,mul_assoc] using congrArg Inv.inv hYX
  have hAX : a x=x⁻¹ := by
    dsimp only [x]
    rw [map_mul,hAF]
    group
  have hAY : a y=x⁻¹*y := by
    dsimp only [y]
    rw [map_mul,hAF,hAM]
    dsimp [x]
    group
  have hAZ : a z=z := by
    calc
      a z=(a y)*(a y) := a.map_mul y y
      _=(x⁻¹*y)*(x⁻¹*y) := by rw [hAY]
      _=x⁻¹*(y*x⁻¹*y⁻¹)*(y*y) := by group
      _=z := by rw [hYXinv]; dsimp [z]; group
  have hYZ : y*z*y⁻¹=z := by dsimp [z]; group
  refine Subgroup.closure_induction
    (p := fun c _ => a c=y*c*y⁻¹) ?_ ?_ ?_ ?_ hu
  · intro c hc
    have he : c=x ∨ c=z := by
      simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hc
    rcases he with rfl | rfl
    · exact hAX.trans hYX.symm
    · exact hAZ.trans hYZ.symm
  · simp
  · intro b c _ _ hb hc
    rw [map_mul,hb,hc]
    group
  · intro b _ hb
    rw [map_inv,hb]
    group

/-- The actual graphical girth constraints imply kernel stability.
There is no kernelcontained or automorphism premise here. -/
theorem doubleRun_graphical_kernel_stable
    {H : Type*} [Group H] (q : DoubleRunUniversal →* H)
    (G : SimpleGraph H) (hg : 5 ≤ G.girth)
    (hf : q doubleRunUniversalF*q doubleRunUniversalF≠1)
    (hF : ∀ u,G.Adj u (u*q doubleRunUniversalF))
    (hFi : ∀ u,G.Adj u (u*(q doubleRunUniversalF)⁻¹))
    (hM : ∀ u,G.Adj u (u*q doubleRunUniversalM))
    {u : DoubleRunUniversal} (hu : q u=1) : q (doubleRunInverseHom u)=1 := by
  have hC := doubleRun_kernel_contained_core_of_actual_generator_girth q G hg hf hF hFi hM
    (MonoidHom.mem_ker.mpr hu)
  rw [doubleRun_inverse_eq_conjugation_on_core hC,map_mul,map_mul,map_inv,hu]
  group

theorem doubleRun_graphical_surjective_quotient_has_inversion
    {H : Type*} [Group H] (q : DoubleRunUniversal →* H) (hq : Function.Surjective q)
    (G : SimpleGraph H) (hg : 5 ≤ G.girth)
    (hf : q doubleRunUniversalF*q doubleRunUniversalF≠1)
    (hF : ∀ u,G.Adj u (u*q doubleRunUniversalF))
    (hFi : ∀ u,G.Adj u (u*(q doubleRunUniversalF)⁻¹))
    (hM : ∀ u,G.Adj u (u*q doubleRunUniversalM)) :
    ∃ e : H ≃* H,e (q doubleRunUniversalF)=(q doubleRunUniversalF)⁻¹ ∧
      e (q doubleRunUniversalM)=q doubleRunUniversalM := by
  obtain ⟨e,_,he⟩ := descend_involutive_endomorphism_of_surjective q hq
    doubleRunInverseHom doubleRunInverseHom_involutive
    (fun u hu => doubleRun_graphical_kernel_stable q G hg hf hF hFi hM hu)
  refine ⟨e,?_,?_⟩
  · rw [he,doubleRunInverseHom_apply_F,map_inv]
  · rw [he,doubleRunInverseHom_apply_M]

#print axioms descend_involutive_endomorphism_of_surjective
#print axioms doubleRun_inverse_eq_conjugation_on_core
#print axioms doubleRun_graphical_kernel_stable
#print axioms doubleRun_graphical_surjective_quotient_has_inversion
end GillibertGeodesicDeletion
