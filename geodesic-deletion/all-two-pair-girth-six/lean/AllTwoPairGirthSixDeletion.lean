import OrientedTwoPairSourceDeletion
import TwoPairSixNoninvolutiveResidual
import SymmetricThreeGeneratorSplit
import CanonicalTwoPairMatchingSelection

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- All finite connected cubic VT graphs of girth six with an actual
two-pair source satisfy GD. No Cayley presentation is supplied as a hypothesis. -/
theorem hasGeodesicDeletion_of_cubic_two_pair_source_girth_six
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hreg : ∀ x,G.degree x=3)
    (hVT : ∀ x y,∃ φ : G ≃g G,φ x=y) (hGirth : G.girth=6)
    (u a b c : V) (hbc : b≠c)
    (hall : ∀ x,G.Adj u x → x=a ∨ x=b ∨ x=c)
    (hpairF : MinimumCyclePair G u a b)
    (hpairK : MinimumCyclePair G u a c)
    (hnot : ¬ MinimumCyclePair G u b c) : HasGeodesicDeletion G := by
  classical
  intro x y p hpath hp
  by_cases hgood : HasGeodesicDeletion G
  · exact hgood p hpath hp
  have hfree := cubic_counterexample_has_free_automorphism_action G hG hreg hVT hgood
  let J : SimpleGraph (G ≃g G) := SimpleGraph.mulCayley {φ : G ≃g G | G.Adj u (φ u)}
  let e : J ≃g G := free_transitive_action_cayley_iso G hVT hfree u
  have heval (φ : G ≃g G) : e φ=φ u := rfl
  let : Finite (G ≃g G) := Finite.of_injective
    (fun φ : G ≃g G => (φ : V → V)) DFunLike.coe_injective
  let : Fintype (G ≃g G) := Fintype.ofFinite _
  let S : Finset (G ≃g G) := Finset.univ.filter (fun φ => G.Adj u (φ u))
  have hmemS (φ : G ≃g G) : φ∈S ↔ G.Adj u (φ u) := by simp [S]
  let E : {φ : G ≃g G | G.Adj u (φ u)} ≃ ↥S :=
    { toFun := fun φ => ⟨φ.val,(hmemS φ.val).mpr φ.property⟩
      invFun := fun φ => ⟨φ.val,(hmemS φ.val).mp φ.property⟩
      left_inv := by intro φ; rfl
      right_inv := by intro φ; rfl }
  have hcardS : S.card=3 := by
    have hh : Nat.card ↥S=3 := (Nat.card_congr E).symm.trans
      ((free_cayley_generator_cardinality G hVT hfree u).trans (hreg u))
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using hh
  have hInv : ∀ φ∈S,φ⁻¹∈S := by
    intro φ hφ
    apply (hmemS φ⁻¹).mpr
    change G.Adj u (φ.symm u)
    have hh := φ.symm.map_rel_iff.mpr ((hmemS φ).mp hφ)
    simpa using hh.symm
  obtain ⟨F,hFadj,hFnon⟩ := two_pair_six_counterexample_has_noninvolutive_generator
    G hG hreg hVT hGirth u a b c hbc hall hpairF hpairK hnot hgood
  have hFS : F∈S := (hmemS F).mpr hFadj
  obtain ⟨m,_,hm2,hset,hmF,hmI,_⟩ :=
    symmetric_three_set_with_noninvolution_is_oriented S hcardS hInv F hFS hFnon
  obtain ⟨μ,hμ,hμmut,hμeq,_,hμMF,_⟩ := canonical_two_pair_matching_selection
    G hVT u a b c hbc hall hpairF hpairK hnot
  have hkeepF := hpairF
  have hkeepK := hpairK
  obtain ⟨_,C,hC,hCl,hCN⟩ := hkeepF
  obtain ⟨_,D,hD,hDl,hDN⟩ := hkeepK
  have hub : G.Adj u b := C.toSubgraph.adj_sub (by
    change b∈C.toSubgraph.neighborSet u
    rw [hCN]; simp)
  have huc : G.Adj u c := D.toSubgraph.adj_sub (by
    change c∈D.toSubgraph.neighborSet u
    rw [hDN]; simp)
  have hμa : μ u=a := by
    rcases hall (μ u) (hμ u) with he | he | he
    · exact he
    · have hh := hμMF u c huc (by rw [he]; exact hbc.symm)
      exact (hnot (by simpa only [he] using hh)).elim
    · have hh := hμMF u b hub (by rw [he]; exact hbc)
      have hcb : MinimumCyclePair G u c b := by simpa only [he] using hh
      exact (hnot ((minimumCyclePair_symm G u c b).mp hcb)).elim
  obtain ⟨M,hM⟩ := hVT u a
  have hM2 : M*M=1 := neighbour_automorphism_square_of_mutual_selection
    G hfree μ hμmut hμeq M u (hM.trans hμa.symm)
  have hMS : M∈S := (hmemS M).mpr (by simpa only [hM,hμa] using hμ u)
  have hMm : M=m := by
    rw [hset] at hMS
    simp only [Finset.mem_insert,Finset.mem_singleton] at hMS
    rcases hMS with he | he | he
    · exact he
    · exact (hFnon (by simpa only [he] using hM2)).elim
    · have hh : F⁻¹*F⁻¹=1 := by simpa only [he] using hM2
      exact (hFnon (by simpa only [mul_inv_rev,inv_inv,inv_one] using congrArg Inv.inv hh)).elim
  have hma : m u=a := by rw [← hMm]; exact hM
  have hstep : ∀ v s,s=m ∨ s=F ∨ s=F⁻¹ → J.Adj v (v*s) := by
    intro v s hs
    have hsS : s∈S := by
      rw [hset]
      simpa only [Finset.mem_insert,Finset.mem_singleton] using hs
    apply e.map_rel_iff.mp
    change G.Adj (v u) (v (s u))
    exact v.map_rel_iff.mpr ((hmemS s).mp hsS)
  have hAll : ∀ v w,J.Adj v w → w=v*m ∨ w=v*F ∨ w=v*F⁻¹ := by
    intro v w hvw
    have hGvw : G.Adj (v u) (w u) := e.map_rel_iff.mpr hvw
    have hback : G.Adj u ((v⁻¹*w) u) := by
      change G.Adj u (v.symm (w u))
      simpa using v.symm.map_rel_iff.mpr hGvw
    have hs := (hmemS (v⁻¹*w)).mpr hback
    rw [hset] at hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    have close (s : G ≃g G) (he : v⁻¹*w=s) : w=v*s := by
      simpa [mul_assoc] using congrArg (fun z => v*z) he
    rcases hs with he | he | he
    · exact Or.inl (close m he)
    · exact Or.inr (Or.inl (close F he))
    · exact Or.inr (Or.inr (close F⁻¹ he))
  have hFna : F u≠a := by
    intro he
    have hh : F=m := e.injective (he.trans hma.symm)
    exact hmF hh.symm
  have hIna : F⁻¹ u≠a := by
    intro he
    have hh : F⁻¹=m := e.injective (he.trans hma.symm)
    exact hmI hh.symm
  have hIadj : G.Adj u (F⁻¹ u) := (hmemS F⁻¹).mp (hInv F hFS)
  have hJpairF : MinimumCyclePair J 1 m F := by
    apply (minimumCyclePair_iso_iff e 1 m F).mp
    change MinimumCyclePair G u (m u) (F u)
    rw [hma]
    simpa only [hμa] using hμMF u (F u) hFadj (by simpa only [hμa] using hFna)
  have hJpairI : MinimumCyclePair J 1 m F⁻¹ := by
    apply (minimumCyclePair_iso_iff e 1 m F⁻¹).mp
    change MinimumCyclePair G u (m u) (F⁻¹ u)
    rw [hma]
    simpa only [hμa] using hμMF u (F⁻¹ u) hIadj (by simpa only [hμa] using hIna)
  have hcommonA : MinimumCycleCommonNeighbour G u a := by
    have hallowed := minimumCyclePair_allowed_of_neighbour_triple G u a b c hall
    have hforce := two_pair_link_forces_middle (MinimumCyclePair G u) a b c
      (fun v w h => (minimumCyclePair_symm G u v w).mp h) hallowed hnot
    intro d hd hdl
    have hh := hforce d.snd d.penultimate
      ⟨hd.snd_ne_penultimate,d,hd,hdl,hd.neighborSet_toSubgraph_endpoint⟩
    rw [hd.neighborSet_toSubgraph_endpoint]
    exact hh.elim (fun he => Or.inl he.symm) (fun he => Or.inr he.symm)
  have he1 : e (1 : G ≃g G)=u := rfl
  have hem : e m=a := hma
  have heu : e.symm u=1 := by rw [← he1]; exact e.symm_apply_apply 1
  have hea : e.symm a=m := by rw [← hem]; exact e.symm_apply_apply m
  have hJcommon : MinimumCycleCommonNeighbour J 1 m := by
    simpa only [heu,hea] using minimumCycleCommonNeighbour_iso_map e.symm hcommonA
  have hJnot : ¬ MinimumCyclePair J 1 F F⁻¹ := by
    intro hj
    rcases (minimumCycleCommonNeighbour_iff_pair_membership J 1 m).mp hJcommon F F⁻¹ hj with he | he
    · exact hmF he
    · exact hmI he
  have hJG : J.Connected := hG.map e.symm.toHom e.symm.surjective
  have hJreg : ∀ v,J.degree v=3 := fun v => (e.degree_eq v).symm.trans (hreg (e v))
  have hJgirth : J.girth=6 := e.girth_eq.trans hGirth
  have hGDJ : HasGeodesicDeletion J := hasGeodesicDeletion_of_oriented_two_pair_source J hJG hJreg hJgirth m F hm2 hFnon
    hstep hAll hJpairF hJpairI hJnot
  exact (hgood (hasGeodesicDeletion_of_iso e.symm hGDJ)).elim

#print axioms hasGeodesicDeletion_of_cubic_two_pair_source_girth_six
end GillibertGeodesicDeletion
