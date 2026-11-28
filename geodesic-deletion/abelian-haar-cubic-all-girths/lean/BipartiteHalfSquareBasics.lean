import CartesianScaffold

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- The left half-square of a graph on an explicit bipartition. -/
def leftBipartiteHalfSquare {A B : Type*} (G : SimpleGraph (A⊕B)) : SimpleGraph A where
  Adj a a' := a≠a' ∧ ∃ b : B, G.Adj (Sum.inl a) (Sum.inr b) ∧ G.Adj (Sum.inl a') (Sum.inr b)
  symm := ⟨by intro a a' h; obtain ⟨hne,b,h1,h2⟩ := h; exact ⟨hne.symm,b,h2,h1⟩⟩
  loopless := ⟨by intro a h; exact h.1 rfl⟩

theorem left_half_square_walk_lifts_double_length
    {A B : Type*} (G : SimpleGraph (A⊕B)) {a a' : A}
    (p : (leftBipartiteHalfSquare G).Walk a a') :
    ∃ q : G.Walk (Sum.inl a) (Sum.inl a'), q.length=2*p.length := by
  induction p with
  | nil => exact ⟨Walk.nil,rfl⟩
  | @cons a c a' hac p ih =>
    obtain ⟨b,hab,hcb⟩ := hac.2
    obtain ⟨q,hq⟩ := ih
    refine ⟨(q.cons hcb.symm).cons hab,?_⟩
    simp only [Walk.length_cons]
    omega

private theorem even_path_projects_to_left_half_square_aux
    {A B : Type*} (G : SimpleGraph (A⊕B))
    (hAA : ∀ a a', ¬ G.Adj (Sum.inl a) (Sum.inl a'))
    (hBB : ∀ b b', ¬ G.Adj (Sum.inr b) (Sum.inr b')) :
    ∀ k : ℕ, ∀ {u v : A⊕B} (p : G.Walk u v) {a a' : A},
      u=Sum.inl a → v=Sum.inl a' → p.IsPath → p.length=2*k →
      ∃ q : (leftBipartiteHalfSquare G).Walk a a', q.length=k ∧
        ∀ z, z∈q.support ↔ Sum.inl z∈p.support := by
  intro k
  induction k with
  | zero =>
    intro u v p a a' hu hv hp hlen
    cases p with
    | nil =>
      have haa : a=a' := Sum.inl.inj (hu.symm.trans hv)
      subst a'
      subst u
      refine ⟨Walk.nil,rfl,?_⟩
      intro z
      simp
    | cons h p => simp only [Walk.length_cons] at hlen; omega
  | succ k ih =>
    intro u v p a a' hu hv hp hlen
    cases p with
    | nil => simp only [Walk.length_nil] at hlen; omega
    | @cons u x v h1 p1 =>
      subst u
      cases x with
      | inl c => exact (hAA a c h1).elim
      | inr b =>
        cases p1 with
        | nil => cases hv
        | @cons _ y _ h2 p2 =>
          cases y with
          | inr b' => exact (hBB b b' h2).elim
          | inl c =>
            have hp1 := ((Walk.cons_isPath_iff h1 _).mp hp).1
            have hp2 := ((Walk.cons_isPath_iff h2 _).mp hp1).1
            have hnotstart := ((Walk.cons_isPath_iff h1 _).mp hp).2
            have hac : a≠c := by
              intro he
              apply hnotstart
              have hc : Sum.inl c∈(p2.cons h2).support := by simp
              simpa only [he] using hc
            have hlen2 : p2.length=2*k := by
              simp only [Walk.length_cons] at hlen
              omega
            obtain ⟨q,hql,hqs⟩ := ih p2 rfl hv hp2 hlen2
            have hhalf : (leftBipartiteHalfSquare G).Adj a c := ⟨hac,b,h1,h2.symm⟩
            refine ⟨q.cons hhalf,by simp only [Walk.length_cons,hql],?_⟩
            intro z
            simp only [Walk.support_cons,List.mem_cons]
            rw [hqs z]
            simp only [Sum.inl.injEq,Sum.inl_ne_inr,false_or]

/-- Projection has the EXACT surviving-left-vertex support, not only a
support inclusion. Its length is exactly half the original even path. -/
theorem even_path_projects_to_left_half_square
    {A B : Type*} (G : SimpleGraph (A⊕B))
    (hAA : ∀ a a', ¬ G.Adj (Sum.inl a) (Sum.inl a'))
    (hBB : ∀ b b', ¬ G.Adj (Sum.inr b) (Sum.inr b'))
    {a a' : A} (p : G.Walk (Sum.inl a) (Sum.inl a')) (hp : p.IsPath)
    (k : ℕ) (hlen : p.length=2*k) :
    ∃ q : (leftBipartiteHalfSquare G).Walk a a', q.length=k ∧
      ∀ z, z∈q.support ↔ Sum.inl z∈p.support :=
  even_path_projects_to_left_half_square_aux G hAA hBB k p rfl rfl hp hlen

/-- Every actual shortest even walk projects to an actual shortest
half-square walk; a shorter projected route would lift to a shorter route. -/
theorem even_geodesic_projects_to_left_half_square
    {A B : Type*} (G : SimpleGraph (A⊕B))
    (hAA : ∀ a a', ¬ G.Adj (Sum.inl a) (Sum.inl a'))
    (hBB : ∀ b b', ¬ G.Adj (Sum.inr b) (Sum.inr b'))
    {a a' : A} (p : G.Walk (Sum.inl a) (Sum.inl a'))
    (hp : p.length=G.dist (Sum.inl a) (Sum.inl a'))
    (k : ℕ) (hlen : p.length=2*k) :
    ∃ q : (leftBipartiteHalfSquare G).Walk a a', q.length=k ∧
      q.length=(leftBipartiteHalfSquare G).dist a a' ∧
      ∀ z, z∈q.support ↔ Sum.inl z∈p.support := by
  obtain ⟨q,hql,hqs⟩ := even_path_projects_to_left_half_square G hAA hBB p
    (p.isPath_of_length_eq_dist hp) k hlen
  have hforward := (leftBipartiteHalfSquare G).dist_le q
  obtain ⟨r,hr⟩ := q.reachable.exists_walk_length_eq_dist
  obtain ⟨R,hR⟩ := left_half_square_walk_lifts_double_length G r
  have hback := G.dist_le R
  have hdist : q.length=(leftBipartiteHalfSquare G).dist a a' := by
    rw [← hp,hlen,hR,hr] at hback
    omega
  exact ⟨q,hql,hdist,hqs⟩

#print axioms left_half_square_walk_lifts_double_length
#print axioms even_path_projects_to_left_half_square
#print axioms even_geodesic_projects_to_left_half_square
end GillibertGeodesicDeletion
