import ThreeInvolutionTwoPairSourceDeletion
import CubicCounterexampleCayleyReduction
import MinimumCyclePairIsoTransport
import GeodesicDeletionIso

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- A two-pair girth-six counterexample must have a NONINVOLUTIVE
generator in its canonical Cayley presentation on the FULL automorphism group. -/
theorem two_pair_six_counterexample_has_noninvolutive_generator
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hreg : ∀ x, G.degree x=3)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x=y) (hGirth : G.girth=6)
    (u a b c : V) (hbc : b≠c)
    (hall : ∀ x, G.Adj u x → x=a ∨ x=b ∨ x=c)
    (hpairF : MinimumCyclePair G u a b)
    (hpairK : MinimumCyclePair G u a c)
    (hnot : ¬ MinimumCyclePair G u b c)
    (hbad : ¬ HasGeodesicDeletion G) :
    ∃ φ : G ≃g G, G.Adj u (φ u) ∧ φ*φ≠1 := by
  classical
  by_contra hnone
  push Not at hnone
  have hfree := cubic_counterexample_has_free_automorphism_action G hG hreg hVT hbad
  let J : SimpleGraph (G ≃g G) :=
    SimpleGraph.mulCayley {φ : G ≃g G | G.Adj u (φ u)}
  let e : J ≃g G := free_transitive_action_cayley_iso G hVT hfree u
  have heval (φ : G ≃g G) : e φ=φ u := rfl
  let : Finite (G ≃g G) := Finite.of_injective
    (fun φ : G ≃g G => (φ : V → V)) DFunLike.coe_injective
  let : Fintype (G ≃g G) := Fintype.ofFinite _
  obtain ⟨M,hM⟩ := hVT u a
  obtain ⟨F,hF⟩ := hVT u b
  obtain ⟨K,hK⟩ := hVT u c
  have hpairFkeep := hpairF
  have hpairKkeep := hpairK
  obtain ⟨_,C,hC,hCl,hCN⟩ := hpairFkeep
  obtain ⟨_,D,hD,hDl,hDN⟩ := hpairKkeep
  have hua : G.Adj u a := C.toSubgraph.adj_sub (by
    change a ∈ C.toSubgraph.neighborSet u
    rw [hCN]; simp)
  have hub : G.Adj u b := C.toSubgraph.adj_sub (by
    change b ∈ C.toSubgraph.neighborSet u
    rw [hCN]; simp)
  have huc : G.Adj u c := D.toSubgraph.adj_sub (by
    change c ∈ D.toSubgraph.neighborSet u
    rw [hDN]; simp)
  have hMF : M≠F := by
    intro he
    apply hpairF.1
    rw [← hM,← hF,he]
  have hFK : F≠K := by
    intro he
    apply hbc
    rw [← hF,← hK,he]
  have hKM : K≠M := by
    intro he
    apply hpairK.1
    rw [← hM,← hK,he]
  have hstep : ∀ x s, s=M ∨ s=F ∨ s=K → J.Adj x (x*s) := by
    intro x s hs
    have hbase : G.Adj u (s u) := by
      rcases hs with he | he | he
      · simpa only [he,hM] using hua
      · simpa only [he,hF] using hub
      · simpa only [he,hK] using huc
    apply e.map_rel_iff.mp
    change G.Adj (x u) (x (s u))
    exact x.map_rel_iff.mpr hbase
  have hAll : ∀ x y, J.Adj x y → y=x*M ∨ y=x*F ∨ y=x*K := by
    intro x y hxy
    have hxyG : G.Adj (x u) (y u) := e.map_rel_iff.mpr hxy
    have hback : G.Adj u ((x⁻¹*y) u) := by
      change G.Adj u (x.symm (y u))
      simpa using x.symm.map_rel_iff.mpr hxyG
    have close (s : G ≃g G) (hs : (x⁻¹*y) u=s u) : y=x*s := by
      have hsame : x⁻¹*y=s := by
        apply e.injective
        exact hs
      have hh := congrArg (fun θ => x*θ) hsame
      simpa [mul_assoc] using hh
    rcases hall ((x⁻¹*y) u) hback with he | he | he
    · exact Or.inl (close M (he.trans hM.symm))
    · exact Or.inr (Or.inl (close F (he.trans hF.symm)))
    · exact Or.inr (Or.inr (close K (he.trans hK.symm)))
  have hJG : J.Connected := hG.map e.symm.toHom e.symm.surjective
  have hJreg : ∀ x, J.degree x=3 := fun x => (e.degree_eq x).symm.trans (hreg (e x))
  have hJgirth : J.girth=6 := e.girth_eq.trans hGirth
  have hJpairF : MinimumCyclePair J 1 M F := by
    apply (minimumCyclePair_iso_iff e 1 M F).mp
    simpa [heval,hM,hF] using hpairF
  have hJpairK : MinimumCyclePair J 1 M K := by
    apply (minimumCyclePair_iso_iff e 1 M K).mp
    simpa [heval,hM,hK] using hpairK
  have hJnot : ¬ MinimumCyclePair J 1 F K := by
    intro hj
    apply hnot
    simpa [heval,hF,hK] using minimumCyclePair_iso_map e hj
  have hMJ : M*M=1 := hnone M (by simpa only [hM] using hua)
  have hFJ : F*F=1 := hnone F (by simpa only [hF] using hub)
  have hKJ : K*K=1 := hnone K (by simpa only [hK] using huc)
  have hGDJ : HasGeodesicDeletion J :=
    hasGeodesicDeletion_of_three_involution_two_pair_source J hJG hJreg hJgirth
      M F K hMJ hFJ hKJ hMF hFK hKM hstep hAll hJpairF hJpairK hJnot
  exact hbad (hasGeodesicDeletion_of_iso e.symm hGDJ)

#print axioms two_pair_six_counterexample_has_noninvolutive_generator
end GillibertGeodesicDeletion
