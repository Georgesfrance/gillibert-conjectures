import CommutingDoubleRunKernelDescent
import RightGeneratorLeftTranslations
import CubicNontrivialStabilizerDeletion

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- Surjectivity of the concrete universal evaluation is DERIVED from
walk connectedness and the exact generator adjacency of the actual graph. -/
theorem commutingDoubleRunEvaluation_surjective_of_connected_generator_graph
    {H : Type*} [Group H] (G : SimpleGraph H) (hG : G.Connected)
    (f m : H) (hm : m*m=1) (hr : m*(f*f)*m=f*f)
    (hAdj : ∀ u v,G.Adj u v ↔ v=u*m ∨ v=u*f ∨ v=u*f⁻¹) :
    Function.Surjective (commutingDoubleRunEvaluation f m hm hr) := by
  let q := commutingDoubleRunEvaluation f m hm hr
  have hfR : f∈q.range := ⟨commutingUniversalF,commutingDoubleRunEvaluation_apply_F f m hm hr⟩
  have hmR : m∈q.range := ⟨commutingUniversalM,commutingDoubleRunEvaluation_apply_M f m hm hr⟩
  have hfiR : f⁻¹∈q.range := q.range.inv_mem hfR
  have step {u v : H} (h : G.Adj u v) (hu : u∈q.range) : v∈q.range := by
    rcases (hAdj u v).mp h with he | he | he
    · rw [he]; exact q.range.mul_mem hu hmR
    · rw [he]; exact q.range.mul_mem hu hfR
    · rw [he]; exact q.range.mul_mem hu hfiR
  have transport {u v : H} (p : G.Walk u v) : u∈q.range → v∈q.range := by
    induction p with
    | nil => exact id
    | cons h p ih => exact fun hu => ih (step h hu)
  intro v
  obtain ⟨p⟩ := hG.preconnected 1 v
  exact transport p q.range.one_mem

/-- Complete commuting double-run branch. Kernel containment, kernel
stability, evaluation surjectivity, vertex transitivity and the actual
nontrivial vertex stabilizer are all DERIVED internally. -/
theorem hasGeodesicDeletion_of_oriented_double_run_commuting_square
    {H : Type*} [Group H] [Fintype H] [DecidableEq H]
    (G : SimpleGraph H) [DecidableRel G.Adj]
    (hG : G.Connected) (hreg : ∀ u,G.degree u=3) (hg : 5 ≤ G.girth)
    (f m : H) (hm : m*m=1) (hf : f*f≠1)
    (hr : m*(f*f)*m=f*f)
    (hAdj : ∀ u v,G.Adj u v ↔ v=u*m ∨ v=u*f ∨ v=u*f⁻¹) :
    HasGeodesicDeletion G := by
  classical
  let q := commutingDoubleRunEvaluation f m hm hr
  have hq : Function.Surjective q :=
    commutingDoubleRunEvaluation_surjective_of_connected_generator_graph G hG f m hm hr hAdj
  have hqF : q commutingUniversalF=f := commutingDoubleRunEvaluation_apply_F f m hm hr
  have hqM : q commutingUniversalM=m := commutingDoubleRunEvaluation_apply_M f m hm hr
  have hF (u : H) : G.Adj u (u*f) := (hAdj _ _).mpr (Or.inr (Or.inl rfl))
  have hFi (u : H) : G.Adj u (u*f⁻¹) := (hAdj _ _).mpr (Or.inr (Or.inr rfl))
  have hM (u : H) : G.Adj u (u*m) := (hAdj _ _).mpr (Or.inl rfl)
  obtain ⟨e,heF,heM⟩ := commutingDoubleRun_graphical_quotient_has_inversion q hq G hg
    (by simpa only [hqF] using hf)
    (by simpa only [hqF] using hF)
    (by simpa only [hqM] using hM)
  have hef : e f=f⁻¹ := by simpa only [hqF] using heF
  have hem : e m=m := by simpa only [hqM] using heM
  have hefi : e f⁻¹=f := by rw [map_inv,hef,inv_inv]
  let τ : G ≃g G :=
    { toEquiv := e.toEquiv
      map_rel_iff' := by
        intro u v
        change G.Adj (e u) (e v) ↔ G.Adj u v
        rw [hAdj,hAdj]
        constructor
        · rintro (h | h | h)
          · exact Or.inl (e.injective (by rw [map_mul,hem]; exact h))
          · exact Or.inr (Or.inr (e.injective (by rw [map_mul,hefi]; exact h)))
          · exact Or.inr (Or.inl (e.injective (by rw [map_mul,hef]; exact h)))
        · rintro (h | h | h)
          · exact Or.inl (by rw [h,map_mul,hem])
          · exact Or.inr (Or.inr (by rw [h,map_mul,hef]))
          · exact Or.inr (Or.inl (by rw [h,map_mul,hefi])) }
  let S : Set H := {m,f,f⁻¹}
  have hstep (u s : H) (hs : s∈S) : G.Adj u (u*s) := by
    have hc : s=m ∨ s=f ∨ s=f⁻¹ := by
      simpa only [S,Set.mem_insert_iff,Set.mem_singleton_iff] using hs
    rcases hc with he | he | he
    · rw [he]; exact hM u
    · rw [he]; exact hF u
    · rw [he]; exact hFi u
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
  have hfix : τ 1=1 := e.map_one
  have hmove : τ f≠f := by
    intro he
    have hfe : f⁻¹=f := hef.symm.trans he
    have hh := congrArg (fun z => f*z) hfe
    exact hf (by simpa only [mul_inv_cancel] using hh.symm)
  intro u v p hpath hdist
  exact hasGeodesicDeletion_of_cubic_nontrivial_vertex_stabilizer G hG hreg hVT τ 1 f hfix hmove
    p hpath hdist

#print axioms commutingDoubleRunEvaluation_surjective_of_connected_generator_graph
#print axioms hasGeodesicDeletion_of_oriented_double_run_commuting_square
end GillibertGeodesicDeletion
