import SpecificInvolutionHexagonBypass
import EndpointMatchingRestriction
import MatchingFactorComponent
import ReflectedPrefixUncrossing
import AutomorphismGeodesicDeletion
import CubicFactorComplement

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- Generic three-involution branch. All link/matching hypotheses are
explicit here; a canonical source wrapper must derive them separately. -/
theorem hasGeodesicDeletion_of_three_involution_two_pair_data
    {H : Type*} [Group H] [Fintype H] [DecidableEq H]
    (G : SimpleGraph H) [DecidableRel G.Adj]
    (hG : G.Connected) (hreg : ∀ x, G.degree x=3)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x=y) (hGirth : G.girth=6)
    (m f g : H) (hm : m*m=1) (hf : f*f=1) (hg : g*g=1)
    (hmf : m≠f) (hfg : f≠g) (hgm : g≠m)
    (hstep : ∀ x s, s=m ∨ s=f ∨ s=g → G.Adj x (x*s))
    (hall : ∀ x y, G.Adj x y → y=x*m ∨ y=x*f ∨ y=x*g)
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
  let S : Set H := {m,f,g}
  have hSteps : ∀ x s, s∈S → G.Adj x (x*s) := by intro x s hs; exact hstep x s hs
  have hAll : ∀ x y, G.Adj x y → ∃ s∈S, y=x*s := by
    intro x y h
    rcases hall x y h with he | he | he
    · exact ⟨m,by simp [S],he⟩
    · exact ⟨f,by simp [S],he⟩
    · exact ⟨g,by simp [S],he⟩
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
          have close (F K : H) (hF : F*F=1) (hK : K*K=1)
              (hmF : m≠F) (hFK : F≠K) (hKm : K≠m)
              (hstepFK : ∀ x s, s=m ∨ s=F ∨ s=K → G.Adj x (x*s))
              (hallFK : ∀ x y, G.Adj x y → y=x*m ∨ y=x*F ∨ y=x*K)
              (hb : b=a*F) : False := by
            have hmcancel (x : H) : m*(m*x)=x := by rw [← mul_assoc,hm,one_mul]
            have hpairK : MinimumCyclePair G 1 m K := by
              simpa only [one_mul] using hMF 1 K
                (by simpa using hstepFK 1 K (Or.inr (Or.inr rfl))) (by simpa using hKm)
            let T : G.Walk (u*m) v := (Walk.cons hab t).copy hfirst rfl
            have hpT : (T.cons (hstepFK u m (Or.inl rfl))).length=G.dist u v := by simpa [T] using hp
            have hTf : T.getVert 1=(u*m)*F := by simp [T,hb,hfirst]
            obtain ⟨hy,hz,hreach⟩ := specific_involution_hexagon_residual_bypass G hGirth hreg
              m F K hm hF hK hmF hFK hKm hstepFK hallFK hcommon hnonfull hpairK
              (hstepFK u m (Or.inl rfl)) T hpT hTf
            let φ := rightGeneratorLeftTranslationIso G S hSteps hAll (u*m*u⁻¹)
            have hφu : φ u=a := by simp [φ,hfirst,mul_assoc]
            have hφa : φ a=u := by simp [φ,hfirst,mul_assoc,hm]
            have hφb : φ b=u*F := by simp [φ,hb,hfirst,mul_assoc,hmcancel]
            let P := Walk.cons hua (Walk.cons hab t)
            let Q : G.Walk a (φ v) := (P.map φ.toHom).copy hφu rfl
            have hQgeo : Q.length=G.dist a (φ v) := by
              simpa only [Q,Walk.length_copy,hφu] using automorphism_map_geodesic G φ P hp
            have hQlen : Q.length=P.length := by simp [Q]
            have hrev : ∀ i, i≤1 → Q.getVert i=P.getVert (1-i) := by
              intro i hi
              have hh : i=0 ∨ i=1 := by omega
              rcases hh with rfl | rfl <;> simp [Q,P,hφa]
            have hbadQ : ¬ (G.induce {z | z∉Q.support}).Connected := by
              have hh := mt (connected_geodesic_complement_map_iff G φ P).mpr hbad
              have hs : Q.support=(P.map φ.toHom).support :=
                Walk.support_copy (P.map φ.toHom) hφu rfl
              rw [hs]
              exact hh
            have hyP : u*K∉P.support := by simpa [P,T] using hy
            have hzP : (u*m)*K∉P.support := by simpa [P,T] using hz
            have hrP : (G.induce {z | z∉P.support}).Reachable ⟨u*K,hyP⟩ ⟨(u*m)*K,hzP⟩ := by
              have hTS : T.support=(Walk.cons hab t).support :=
                Walk.support_copy (Walk.cons hab t) hfirst rfl
              have hs : (T.cons (hstepFK u m (Or.inl rfl))).support=P.support := by
                rw [Walk.support_cons,hTS]
                rfl
              let inc : (G.induce {z | z∉(T.cons (hstepFK u m (Or.inl rfl))).support}) →g
                  (G.induce {z | z∉P.support}) :=
                { toFun := fun x => ⟨x.val,by rw [← hs]; exact x.property⟩
                  map_rel' := by intro x y h; exact h }
              exact hreach.map inc
            have hneq : Q.getVert (1+1)≠u*K := by
              simp only [Q,Walk.getVert_copy,Walk.getVert_map,P,Walk.getVert_cons_succ,Walk.getVert_zero]
              change φ b≠u*K
              rw [hφb]
              exact fun he => hFK (mul_left_cancel he)
            exact minimum_bad_geodesics_cannot_reverse_initial_arc G hreg P hp 1 (by omega) (by simp [P])
              hmin hbad Q hQgeo hQlen hrev hbadQ hyP hzP
              (hstepFK u K (Or.inr (Or.inr rfl)))
              (by simpa only [P,Walk.getVert_cons_succ,Walk.getVert_zero,hfirst] using hstepFK a K (Or.inr (Or.inr rfl))) hrP hneq
          rcases hall a b hab with he | he | he
          · have hbu : b=u := by simpa only [hfirst,mul_assoc,hm,mul_one] using he
            exact hub hbu.symm
          · exact close f g hf hg hmf hfg hgm hstep hall he
          · apply close g f hg hf hgm.symm hfg.symm hmf.symm
            · intro x s hs
              rcases hs with he | he | he
              · exact hstep x s (Or.inl he)
              · exact hstep x s (Or.inr (Or.inr he))
              · exact hstep x s (Or.inr (Or.inl he))
            · intro x y h
              rcases hall x y h with he | he | he
              · exact Or.inl he
              · exact Or.inr (Or.inr he)
              · exact Or.inr (Or.inl he)
            · exact he
  intro u v p _ hp
  exact all p.length p rfl hp

#print axioms hasGeodesicDeletion_of_three_involution_two_pair_data
end GillibertGeodesicDeletion
