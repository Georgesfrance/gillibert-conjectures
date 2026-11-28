import DoubleRunHexagonGraphDeletion
import CubicGirthFourGeodesicDeletion
import CubicOddGirthGeodesicDeletion

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- The complete oriented double-run inversion family, without any
girth restriction. Small girth uses the already checked general cubic
VT classes; the remaining case derives an actual nontrivial stabilizer
through the universal-kernel argument. -/
theorem hasGeodesicDeletion_of_oriented_double_run_inverting_square_all_girth
    {H : Type*} [Group H] [Fintype H] [DecidableEq H]
    (G : SimpleGraph H) [DecidableRel G.Adj]
    (hG : G.Connected) (hreg : ∀ u,G.degree u=3)
    (f m : H) (hm : m*m=1) (hf : f*f≠1)
    (hr : m*(f*f)*m=(f*f)⁻¹)
    (hAdj : ∀ u v,G.Adj u v ↔ v=u*m ∨ v=u*f ∨ v=u*f⁻¹) :
    HasGeodesicDeletion G := by
  classical
  let S : Set H := {m,f,f⁻¹}
  have hstep (u s : H) (hs : s∈S) : G.Adj u (u*s) := by
    have hc : s=m ∨ s=f ∨ s=f⁻¹ := by
      simpa only [S,Set.mem_insert_iff,Set.mem_singleton_iff] using hs
    rcases hc with he | he | he
    · rw [he]; exact (hAdj _ _).mpr (Or.inl rfl)
    · rw [he]; exact (hAdj _ _).mpr (Or.inr (Or.inl rfl))
    · rw [he]; exact (hAdj _ _).mpr (Or.inr (Or.inr rfl))
  have hall (u v : H) (h : G.Adj u v) : ∃ s∈S,v=u*s := by
    rcases (hAdj u v).mp h with he | he | he
    · exact ⟨m,by simp [S],he⟩
    · exact ⟨f,by simp [S],he⟩
    · exact ⟨f⁻¹,by simp [S],he⟩
  have hVT : ∀ u v,∃ φ : G ≃g G,φ u=v := by
    intro u v
    refine ⟨rightGeneratorLeftTranslationIso G S hstep hall (v*u⁻¹),?_⟩
    change (v*u⁻¹)*u=v
    group
  have hacyc : ¬ G.IsAcyclic := by
    let : Nontrivial H := SimpleGraph.nontrivial_of_degree_ne_zero
      (G := G) (v := 1) (by rw [hreg 1]; decide)
    intro ha
    have ht : G.IsTree := ⟨hG,ha⟩
    obtain ⟨u,hu⟩ := ht.exists_vert_degree_one_of_nontrivial
    have hh := hreg u
    omega
  have hthree : 3 ≤ G.girth := G.three_le_girth hacyc
  intro u v p hpath hdist
  by_cases hg : 5 ≤ G.girth
  · exact hasGeodesicDeletion_of_oriented_double_run_inverting_square G hG hreg hg f m hm hf hr hAdj
      p hpath hdist
  · have hsmall : G.girth=3 ∨ G.girth=4 := by omega
    rcases hsmall with hg3 | hg4
    · exact hasGeodesicDeletion_of_cubic_vertex_transitive_odd_girth G hG hreg hVT
        (by rw [hg3]; decide) p hpath hdist
    · exact hasGeodesicDeletion_of_cubic_vertex_transitive_girth_four G hG hreg hVT hg4 p hpath hdist

#print axioms hasGeodesicDeletion_of_oriented_double_run_inverting_square_all_girth
end GillibertGeodesicDeletion
