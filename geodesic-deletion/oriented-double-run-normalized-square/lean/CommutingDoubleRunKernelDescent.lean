import CommutingDoubleRunCoreCosets
import DoubleRunHexagonDescent

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- Commutation creates two ACTUAL distinct two-edge graph paths.
The contradiction is a square, not the incorrect relation (fm)^2=1. -/
theorem actual_generator_girth_forbids_commuting_matching
    {H : Type*} [Group H] (G : SimpleGraph H) (hg : 5 ≤ G.girth)
    (f m : H) (hm : m*m=1) (hf : f*f≠1)
    (hF : ∀ u,G.Adj u (u*f)) (hM : ∀ u,G.Adj u (u*m)) : ¬ Commute m f := by
  intro hcomm
  have hfm : f≠m := by intro he; exact hf (by rw [he,hm])
  have huz : (1 : H)≠f*m := by
    intro he
    have hh := congrArg (fun z => z*m) he.symm
    have hfe : f=m := by simpa only [mul_assoc,hm,mul_one,one_mul] using hh
    exact hfm hfe
  have h1 : G.Adj 1 f := by simpa only [one_mul] using hF 1
  have h2 : G.Adj f (f*m) := hM f
  have h3 : G.Adj 1 m := by simpa only [one_mul] using hM 1
  have h4 : G.Adj m (f*m) := by rw [← hcomm.eq]; exact hF m
  let p := h2.toWalk.cons h1
  let q := h4.toWalk.cons h3
  have hp : p.IsPath := by simp [p,Walk.cons_isPath_iff,h1.ne,h2.ne,huz]
  have hq : q.IsPath := by simp [q,Walk.cons_isPath_iff,h3.ne,h4.ne,huz]
  have he : p=q := by
    by_contra hne
    obtain ⟨w,_,_,c,hc,hcl⟩ := hp.exists_isCycle_length_le_add_of_ne hq hne
    have hgc := G.girth_le_length hc
    simp only [p,q,Walk.length_cons,Walk.length_nil] at hcl
    omega
  exact hfm (congrArg (fun w => w.getVert 1) he)

theorem map_commutingDoubleRunCore_mem
    {U H : Type*} [Group U] [Group H] (q : U →* H) (f m : U)
    {c : U} (hc : c∈commutingDoubleRunCore f m) :
    q c∈commutingDoubleRunCore (q f) (q m) := by
  let T := commutingDoubleRunCore (q f) (q m)
  have hle : commutingDoubleRunCore f m≤T.comap q := by
    apply (Subgroup.closure_le (K := T.comap q)).mpr
    intro c hc
    have he : c=f*f ∨ c=f*m := by
      simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hc
    rcases he with rfl | rfl
    · change q (f*f)∈T
      rw [map_mul]
      exact Subgroup.subset_closure (by simp)
    · change q (f*m)∈T
      rw [map_mul]
      exact Subgroup.subset_closure (by simp)
  exact hle hc

/-- The two-coset cover and actual graphical no-square obstruction
DERIVE kernel containment; no kernel assumption is supplied. -/
theorem commutingDoubleRun_graphical_kernel_contained_core
    {H : Type*} [Group H] (q : CommutingDoubleRunUniversal →* H)
    (G : SimpleGraph H) (hg : 5 ≤ G.girth)
    (hf : q commutingUniversalF*q commutingUniversalF≠1)
    (hF : ∀ u,G.Adj u (u*q commutingUniversalF))
    (hM : ∀ u,G.Adj u (u*q commutingUniversalM)) :
    q.ker≤commutingUniversalCore := by
  let f := q commutingUniversalF
  let m := q commutingUniversalM
  let T := commutingDoubleRunCore f m
  have hm : m*m=1 := by
    have hh := congrArg q commutingUniversalM_square
    simpa only [map_mul,map_one] using hh
  have hr : m*(f*f)*m=f*f := by
    have hh := congrArg q commutingUniversal_relation
    simpa only [map_mul] using hh
  have hno := actual_generator_girth_forbids_commuting_matching G hg f m hm hf hF hM
  intro u hku
  have hku' : q u=1 := MonoidHom.mem_ker.mp hku
  obtain ⟨c,hc,he | he⟩ := commutingUniversal_two_coset_cover u
  · rw [he]
    exact hc
  · have hqc : q c∈T := map_commutingDoubleRunCore_mem q commutingUniversalF commutingUniversalM hc
    have hprod : q c*f=1 := by rw [← map_mul,← he]; exact hku'
    have hfe : f=(q c)⁻¹ := by
      calc
        f=(q c)⁻¹*(q c*f) := by group
        _=(q c)⁻¹ := by rw [hprod,mul_one]
    have hfc : f∈T := by rw [hfe]; exact T.inv_mem hqc
    exact (hno (factor_mem_commutingDoubleRunCore_forces_generators_commute f m hm hr hfc)).elim

/-- On the actual even core, universal inversion is conjugation by f
followed by group inversion. Product compatibility is proved using the
DERIVED abelianity of the core. -/
theorem commutingDoubleRun_inverse_eq_inverted_conjugation_on_core
    {u : CommutingDoubleRunUniversal} (hu : u∈commutingUniversalCore) :
    commutingDoubleRunInverseHom u=(commutingUniversalF*u*commutingUniversalF⁻¹)⁻¹ := by
  let f := commutingUniversalF
  let m := commutingUniversalM
  let x := f*f
  let y := f*m
  let a := commutingDoubleRunInverseHom
  have hAF : a f=f⁻¹ := commutingDoubleRunInverseHom_apply_F
  have hAM : a m=m := commutingDoubleRunInverseHom_apply_M
  have hXY : Commute x y := commuting_double_run_even_generators_commute f m
    commutingUniversalM_square commutingUniversal_relation
  have hAX : a x=x⁻¹ := by dsimp only [x]; rw [map_mul,hAF]; group
  have hAY : a y=x⁻¹*y := by dsimp only [y]; rw [map_mul,hAF,hAM]; dsimp [x]; group
  have hFX : f*x*f⁻¹=x := by dsimp [x]; group
  have hFY : f*y*f⁻¹=x*y⁻¹ :=
    double_run_factor_conjugates_mixed_step f m commutingUniversalM_square
  have hbaseX : a x=(f*x*f⁻¹)⁻¹ := by rw [hAX,hFX]
  have hbaseY : a y=(f*y*f⁻¹)⁻¹ := by
    calc
      a y=x⁻¹*y := hAY
      _=y*x⁻¹ := hXY.inv_left.eq
      _=(x*y⁻¹)⁻¹ := by
        have hh : (x*y⁻¹)⁻¹=y*x⁻¹ := by simpa only [inv_inv] using mul_inv_rev x y⁻¹
        exact hh.symm
      _=(f*y*f⁻¹)⁻¹ := congrArg Inv.inv hFY.symm
  refine Subgroup.closure_induction
    (p := fun c _ => a c=(f*c*f⁻¹)⁻¹) ?_ ?_ ?_ ?_ hu
  · intro c hc
    have he : c=x ∨ c=y := by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hc
    rcases he with rfl | rfl
    · exact hbaseX
    · exact hbaseY
  · simp
  · intro c d hc hd hAc hAd
    have hcd := closure_commuting_pair_elements_commute x y hXY hc hd
    have hconj := hcd.conj f
    calc
      a (c*d)=(a c)*(a d) := a.map_mul c d
      _=(f*c*f⁻¹)⁻¹*(f*d*f⁻¹)⁻¹ := by rw [hAc,hAd]
      _=(f*d*f⁻¹)⁻¹*(f*c*f⁻¹)⁻¹ := hconj.inv_left.inv_right.eq
      _=(f*(c*d)*f⁻¹)⁻¹ := by group
  · intro c _ hAc
    rw [map_inv,hAc]
    group

theorem commutingDoubleRun_graphical_kernel_stable
    {H : Type*} [Group H] (q : CommutingDoubleRunUniversal →* H)
    (G : SimpleGraph H) (hg : 5 ≤ G.girth)
    (hf : q commutingUniversalF*q commutingUniversalF≠1)
    (hF : ∀ u,G.Adj u (u*q commutingUniversalF))
    (hM : ∀ u,G.Adj u (u*q commutingUniversalM))
    {u : CommutingDoubleRunUniversal} (hu : q u=1) :
    q (commutingDoubleRunInverseHom u)=1 := by
  have hC := commutingDoubleRun_graphical_kernel_contained_core q G hg hf hF hM
    (MonoidHom.mem_ker.mpr hu)
  rw [commutingDoubleRun_inverse_eq_inverted_conjugation_on_core hC]
  simp only [map_inv,map_mul,hu,mul_one,mul_inv_cancel,inv_one]

theorem commutingDoubleRun_graphical_quotient_has_inversion
    {H : Type*} [Group H] (q : CommutingDoubleRunUniversal →* H) (hq : Function.Surjective q)
    (G : SimpleGraph H) (hg : 5 ≤ G.girth)
    (hf : q commutingUniversalF*q commutingUniversalF≠1)
    (hF : ∀ u,G.Adj u (u*q commutingUniversalF))
    (hM : ∀ u,G.Adj u (u*q commutingUniversalM)) :
    ∃ e : H ≃* H,e (q commutingUniversalF)=(q commutingUniversalF)⁻¹ ∧
      e (q commutingUniversalM)=q commutingUniversalM := by
  obtain ⟨e,_,he⟩ := descend_involutive_endomorphism_of_surjective q hq
    commutingDoubleRunInverseHom commutingDoubleRunInverseHom_involutive
    (fun u hu => commutingDoubleRun_graphical_kernel_stable q G hg hf hF hM hu)
  refine ⟨e,?_,?_⟩
  · rw [he,commutingDoubleRunInverseHom_apply_F,map_inv]
  · rw [he,commutingDoubleRunInverseHom_apply_M]

#print axioms actual_generator_girth_forbids_commuting_matching
#print axioms map_commutingDoubleRunCore_mem
#print axioms commutingDoubleRun_graphical_kernel_contained_core
#print axioms commutingDoubleRun_inverse_eq_inverted_conjugation_on_core
#print axioms commutingDoubleRun_graphical_kernel_stable
#print axioms commutingDoubleRun_graphical_quotient_has_inversion
end GillibertGeodesicDeletion
