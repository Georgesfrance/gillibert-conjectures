import CubicEquivariantNeighbour

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- An equivariant neighbour permutation in a cubic graph yields an
invariant perfect matching, even when that permutation is not mutual. -/
theorem invariant_matching_of_equivariant_cubic_neighbour
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ x, G.degree x = 3)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y)
    (f : V → V) (hf : ∀ x, G.Adj x (f x))
    (heq : ∀ (φ : G ≃g G) x, f (φ x) = φ (f x)) (hbij : Function.Bijective f) :
    ∃ M : SimpleGraph V, M ≤ G ∧ (∀ x, ∃! y, M.Adj x y) ∧
      ∀ (φ : G ≃g G) x y, M.Adj (φ x) (φ y) ↔ M.Adj x y := by
  classical
  by_cases hmut : Function.Involutive f
  · let M : SimpleGraph V :=
      { Adj := fun x y => y = f x
        symm := ⟨by intro x y h; rw [h,hmut x]⟩
        loopless := ⟨by intro x h; exact (hf x).ne h⟩ }
    refine ⟨M,?_,?_,?_⟩
    · intro x y h
      change y = f x at h
      simpa only [h] using hf x
    · intro x
      exact ⟨f x,rfl,fun y hy => hy⟩
    · intro φ x y
      change φ y = f (φ x) ↔ y = f x
      rw [heq φ x]
      exact φ.injective.eq_iff
  · change ¬ (∀ x, f (f x) = x) at hmut
    push Not at hmut
    obtain ⟨u,hu⟩ := hmut
    have hnonmut : ∀ x, f (f x) ≠ x := by
      intro x hx
      obtain ⟨φ,hφ⟩ := hVT u x
      apply hu
      apply φ.injective
      simpa only [← hφ,heq φ u,heq φ (f u)] using hx
    let M : SimpleGraph V :=
      { Adj := fun x y => G.Adj x y ∧ y ≠ f x ∧ f y ≠ x
        symm := ⟨by intro x y h; exact ⟨h.1.symm,h.2.2.symm,h.2.1.symm⟩⟩
        loopless := ⟨by intro x h; exact G.irrefl h.1⟩ }
    refine ⟨M,?_,?_,?_⟩
    · intro x y h
      exact h.1
    · intro x
      obtain ⟨a,ha⟩ := hbij.2 x
      have hxa : G.Adj x a := by simpa only [ha] using (hf a).symm
      have hfa : f x ≠ a := by
        intro he
        exact hnonmut x ((congrArg f he).trans ha)
      obtain ⟨m,hxm,hmf,hma,hall⟩ := even_third_neighbour_of_degree_three
        G x (f x) a (hreg x) (hf x) hxa hfa
      have hm : M.Adj x m := by
        refine ⟨hxm,hmf,?_⟩
        intro he
        exact hma (hbij.1 (he.trans ha.symm))
      refine ⟨m,hm,?_⟩
      intro y hy
      rcases hall y hy.1 with he | he | he
      · exact False.elim (hy.2.1 he)
      · exact False.elim (hy.2.2 (by simpa only [he] using ha))
      · exact he
    · intro φ x y
      change (G.Adj (φ x) (φ y) ∧ φ y ≠ f (φ x) ∧ f (φ y) ≠ φ x) ↔
        (G.Adj x y ∧ y ≠ f x ∧ f y ≠ x)
      simp only [heq φ x,heq φ y,φ.map_rel_iff,ne_eq,φ.injective.eq_iff]

/-- Cubic vertex transitivity alone gives the complete action dichotomy:
arc transitivity or an automorphism-invariant degree-one subgraph. -/
theorem cubic_vertex_transitive_arc_or_invariant_matching
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ x, G.degree x = 3)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y) :
    IsArcTransitive G ∨ ∃ M : SimpleGraph V, M ≤ G ∧ (∀ x, ∃! y, M.Adj x y) ∧
      ∀ (φ : G ≃g G) x y, M.Adj (φ x) (φ y) ↔ M.Adj x y := by
  rcases cubic_vertex_transitive_arc_or_equivariant_neighbour G hreg hVT with hArc | ⟨f,hf,heq,hbij⟩
  · exact Or.inl hArc
  · exact Or.inr (invariant_matching_of_equivariant_cubic_neighbour G hreg hVT f hf heq hbij)

#print axioms invariant_matching_of_equivariant_cubic_neighbour
#print axioms cubic_vertex_transitive_arc_or_invariant_matching
end GillibertGeodesicDeletion
