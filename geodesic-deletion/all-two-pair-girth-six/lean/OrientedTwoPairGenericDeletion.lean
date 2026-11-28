import OrientedMinimumPairRelationSupply
import OrientedHexagonRotationData
import OrientedHexagonFullRotationData
import RotatableHexagonNoBadGeodesic
import EndpointMatchingRestriction
import MatchingFactorComponent
import CubicFactorComplement

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- The oriented girth-six branch with explicit canonical data. All
hexagons, rotations, avoiding routes and group relations are derived. -/
theorem hasGeodesicDeletion_of_oriented_two_pair_data
    {H : Type*} [Group H] [Fintype H] [DecidableEq H]
    (G : SimpleGraph H) [DecidableRel G.Adj]
    (hG : G.Connected) (hreg : ∀ x, G.degree x=3)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x=y) (hGirth : G.girth=6)
    (m f : H) (hm : m*m=1) (hf : f*f≠1)
    (hstep : ∀ x s, s=m ∨ s=f ∨ s=f⁻¹ → G.Adj x (x*s))
    (hall : ∀ x y, G.Adj x y → y=x*m ∨ y=x*f ∨ y=x*f⁻¹)
    (hcommon : ∀ x, MinimumCycleCommonNeighbour G x (x*m))
    (hMateEq : ∀ (φ : G ≃g G) x, φ x*m=φ (x*m))
    (hMF : ∀ x y, G.Adj x y → y≠x*m → MinimumCyclePair G x (x*m) y)
    (hnonfull : ∀ x, ¬ (∀ s t, G.Adj x s → G.Adj x t → s≠t → MinimumCyclePair G x s t)) :
    HasGeodesicDeletion G := by
  classical
  let μ : H → H := fun x => x*m
  have hμ : ∀ x, G.Adj x (μ x) := fun x => hstep x m (Or.inl rfl)
  have hi : Function.Involutive μ := by intro x; simp [μ,mul_assoc,hm]
  have heq : ∀ (φ : G ≃g G) x, μ (φ x)=φ (μ x) := hMateEq
  let M : SimpleGraph H :=
    { Adj := fun x y => y=μ x
      symm := ⟨by intro x y h; rw [h,hi x]⟩
      loopless := ⟨by intro x h; exact (hμ x).ne h⟩ }
  have hMG : M≤G := by intro x y h; change y=μ x at h; simpa only [h] using hμ x
  have hMinv : ∀ (φ : G ≃g G) x y, M.Adj (φ x) (φ y) ↔ M.Adj x y := by
    intro φ x y
    change φ y=μ (φ x) ↔ y=μ x
    rw [heq φ x]
    exact φ.injective.eq_iff
  have hpairdel := connected_matching_factor_subset_complement G M hG hMG hreg hVT hMinv
    μ (fun x => rfl) hi (fun _ _ h => h)
  have hdecomp : G=(G\M)⊔M := by
    simpa only [sup_comm] using two_factor_complement_decomposition G M hMG
  have all : ∀ L, ∀ {u v} (p : G.Walk u v), p.length=L → p.length=G.dist u v →
      (G.induce {z | z∉p.support}).Connected := by
    intro L
    induction L using Nat.strong_induction_on with
    | h L ih =>
      intro u v p hL hp
      have hmin : ∀ {x y} (q : G.Walk x y), q.length=G.dist x y → q.length<p.length →
          (G.induce {z | z∉q.support}).Connected := by
        intro x y q hq hql
        exact ih q.length (by omega) q rfl hq
      by_contra hbad
      cases p with
      | nil =>
        apply hbad
        apply hpairdel u {z | z∈(Walk.nil : G.Walk u u).support}
        intro z hz
        exact Or.inl (by simpa using hz)
      | @cons u a v hua q =>
        have hq := SimpleGraph.length_eq_dist_of_subwalk hp (q.isSubwalk_cons hua)
        have htail := hmin q hq (by simp)
        have hMa : M.Adj u a := first_edge_matching_of_failed_geodesic_deletion G (G\M) M
          hdecomp (hreg u) (μ u) rfl (fun _ h => h)
          (by intro x y hx hy; change x=μ u at hx; simpa only [hx] using hMF u y hy.1 hy.2)
          3 (by omega) (by omega) (hnonfull u) hua q hp htail hbad
        have hfirst : a=u*m := hMa
        cases q with
        | nil =>
          apply hbad
          apply hpairdel u {z | z∈(Walk.cons hua Walk.nil).support}
          intro z hz
          simp only [Walk.support_cons,Walk.support_nil,List.mem_cons,List.not_mem_nil,or_false] at hz
          rcases hz with he | he
          · exact Or.inl he
          · exact Or.inr (he.trans hfirst)
        | @cons a b v hab t =>
          have houtside : u∉(Walk.cons hab t).support :=
            ((Walk.cons_isPath_iff hua _).mp ((Walk.cons hua (Walk.cons hab t)).isPath_of_length_eq_dist hp)).2
          have hub : u≠b := by
            intro he
            exact houtside (by simpa only [he,Walk.getVert_cons_succ,Walk.getVert_zero] using
              (Walk.cons hab t).getVert_mem_support 1)
          have close (F : H) (hF : F*F≠1)
              (hstepF : ∀ x s, s=m ∨ s=F ∨ s=F⁻¹ → G.Adj x (x*s))
              (hallF : ∀ x y, G.Adj x y → y=x*m ∨ y=x*F ∨ y=x*F⁻¹)
              (hb : b=a*F) : False := by
            have hFm : F≠m := by intro he; exact hF (by rw [he,hm])
            have hpairF : MinimumCyclePair G 1 m F := by
              simpa only [one_mul] using hMF 1 F
                (by simpa using hstepF 1 F (Or.inr (Or.inl rfl))) (by simpa using hFm)
            have hrel := oriented_minimum_pair_supplies_hexagon_relation G hGirth m F hm hF hallF hcommon hpairF
            obtain ⟨c,hc,hcl,hc1,hc2,_,_,hc5,φ,hφ0,hφ1,hφ2,hφ3,_,hφ5⟩ :=
              oriented_hexagon_supplies_full_rotation_data G (by omega) m F hm hF hstepF hallF hrel u
            let P := Walk.cons hua (Walk.cons hab t)
            have hp1 : P.getVert 1=c.getVert 1 := by
              change a=c.getVert 1
              exact hfirst.trans hc1.symm
            have hp2 : P.getVert 2=c.getVert 2 := by
              simp only [P,Walk.getVert_cons_succ,Walk.getVert_zero]
              simpa only [hfirst,hc2] using hb
            let T : G.Walk (u*m) v := (Walk.cons hab t).copy hfirst rfl
            have hpT : (T.cons (hstepF u m (Or.inl rfl))).length=G.dist u v := by simpa [T] using hp
            have hTf : T.getVert 1=u*m*F := by simp [T,hb,hfirst]
            obtain ⟨hyT,hzT,hReachT⟩ := oriented_hexagon_supplies_specified_residual_bypass G hGirth hreg
              m F hm hF hstepF hallF hrel hnonfull (hstepF u m (Or.inl rfl)) T hpT hTf
            have hyP : u*F∉P.support := by simpa [P,T] using hyT
            have hzP : u*m*F⁻¹∉P.support := by simpa [P,T] using hzT
            have hTS : T.support=(Walk.cons hab t).support := Walk.support_copy (Walk.cons hab t) hfirst rfl
            have hs : (T.cons (hstepF u m (Or.inl rfl))).support=P.support := by
              rw [Walk.support_cons,hTS]
              rfl
            let inc : (G.induce {z | z∉(T.cons (hstepF u m (Or.inl rfl))).support}) →g
                (G.induce {z | z∉P.support}) :=
              { toFun := fun x => ⟨x.val,by rw [← hs]; exact x.property⟩
                map_rel' := by intro x y h; exact h }
            have hReachP : (G.induce {z | z∉P.support}).Reachable ⟨u*F,hyP⟩ ⟨u*m*F⁻¹,hzP⟩ :=
              hReachT.map inc
            have hAdjY : G.Adj u (u*F) := hstepF u F (Or.inr (Or.inl rfl))
            have hAdjZ : G.Adj (P.getVert 1) (u*m*F⁻¹) := by
              change G.Adj a (u*m*F⁻¹)
              simpa only [hfirst] using hstepF a F⁻¹ (Or.inr (Or.inr rfl))
            have hY5 : u*F≠c.getVert 5 := by
              rw [hc5]
              intro he
              have hh : F=F⁻¹ := mul_left_cancel he
              apply hF
              calc
                F*F = F*F⁻¹ := congrArg (fun z => F*z) hh
                _ = 1 := mul_inv_cancel F
            exact minimum_bad_geodesic_impossible_at_rotatable_hexagon G hreg c hc hcl φ hφ0 hφ1 hφ2 hφ3 hφ5
              P hp (by simp [P]) hp1 hp2 hmin hbad hAdjY hAdjZ hY5 hyP hzP hReachP
          rcases hall a b hab with he | he | he
          · have hbu : b=u := by simpa only [hfirst,mul_assoc,hm,mul_one] using he
            exact hub hbu.symm
          · exact close f hf hstep hall he
          · have hfInv : f⁻¹*f⁻¹≠1 := by
              intro h
              exact hf (by simpa only [mul_inv_rev,inv_inv,inv_one] using congrArg Inv.inv h)
            apply close f⁻¹ hfInv
            · intro x s hs
              rcases hs with he | he | he
              · exact hstep x s (Or.inl he)
              · exact hstep x s (Or.inr (Or.inr he))
              · exact hstep x s (Or.inr (Or.inl (by simpa only [inv_inv] using he)))
            · intro x y h
              rcases hall x y h with he | he | he
              · exact Or.inl he
              · exact Or.inr (Or.inr (by simpa only [inv_inv] using he))
              · exact Or.inr (Or.inl he)
            · exact he
  intro u v p _ hp
  exact all p.length p rfl hp

#print axioms hasGeodesicDeletion_of_oriented_two_pair_data
end GillibertGeodesicDeletion
