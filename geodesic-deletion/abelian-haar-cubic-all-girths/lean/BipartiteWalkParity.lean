import BipartiteHalfSquareBasics

namespace GillibertGeodesicDeletion
open SimpleGraph

def bipartiteVertexSide {A B : Type*} : A ⊕ B → Bool
  | .inl _ => false
  | .inr _ => true

/-- Parity follows from the actual absence of intrapart edges, for
every walk; it is not an additional premise in deletion theorems. -/
theorem bipartite_walk_length_mod_two
    {A B : Type*} (G : SimpleGraph (A ⊕ B))
    (hAA : ∀ a a', ¬ G.Adj (Sum.inl a) (Sum.inl a'))
    (hBB : ∀ b b', ¬ G.Adj (Sum.inr b) (Sum.inr b'))
    {u v : A ⊕ B} (p : G.Walk u v) :
    p.length%2=if bipartiteVertexSide u=bipartiteVertexSide v then 0 else 1 := by
  induction p with
  | nil => simp [bipartiteVertexSide]
  | @cons u w v h p ih =>
    simp only [Walk.length_cons]
    cases u <;> cases w <;> cases v <;>
      simp_all [bipartiteVertexSide] <;> omega

theorem left_left_walk_has_even_length
    {A B : Type*} (G : SimpleGraph (A ⊕ B))
    (hAA : ∀ a a', ¬ G.Adj (Sum.inl a) (Sum.inl a'))
    (hBB : ∀ b b', ¬ G.Adj (Sum.inr b) (Sum.inr b'))
    {a a' : A} (p : G.Walk (Sum.inl a) (Sum.inl a')) :
    ∃ k : ℕ,p.length=2*k := by
  have hm : p.length%2=0 := by
    simpa only [bipartiteVertexSide,ite_true] using bipartite_walk_length_mod_two G hAA hBB p
  exact ⟨p.length/2,by omega⟩

theorem right_right_walk_has_even_length
    {A B : Type*} (G : SimpleGraph (A ⊕ B))
    (hAA : ∀ a a', ¬ G.Adj (Sum.inl a) (Sum.inl a'))
    (hBB : ∀ b b', ¬ G.Adj (Sum.inr b) (Sum.inr b'))
    {b b' : B} (p : G.Walk (Sum.inr b) (Sum.inr b')) :
    ∃ k : ℕ,p.length=2*k := by
  have hm : p.length%2=0 := by
    simpa only [bipartiteVertexSide,ite_true] using bipartite_walk_length_mod_two G hAA hBB p
  exact ⟨p.length/2,by omega⟩

theorem right_left_walk_has_odd_length
    {A B : Type*} (G : SimpleGraph (A ⊕ B))
    (hAA : ∀ a a', ¬ G.Adj (Sum.inl a) (Sum.inl a'))
    (hBB : ∀ b b', ¬ G.Adj (Sum.inr b) (Sum.inr b'))
    {b : B} {a : A} (p : G.Walk (Sum.inr b) (Sum.inl a)) :
    ∃ k : ℕ,p.length=2*k+1 := by
  have hm : p.length%2=1 := by
    simpa [bipartiteVertexSide] using
      bipartite_walk_length_mod_two G hAA hBB p
  exact ⟨p.length/2,by omega⟩

theorem left_right_walk_has_odd_length
    {A B : Type*} (G : SimpleGraph (A ⊕ B))
    (hAA : ∀ a a', ¬ G.Adj (Sum.inl a) (Sum.inl a'))
    (hBB : ∀ b b', ¬ G.Adj (Sum.inr b) (Sum.inr b'))
    {a : A} {b : B} (p : G.Walk (Sum.inl a) (Sum.inr b)) :
    ∃ k : ℕ,p.length=2*k+1 := by
  have hm : p.length%2=1 := by
    simpa [bipartiteVertexSide] using
      bipartite_walk_length_mod_two G hAA hBB p
  exact ⟨p.length/2,by omega⟩

#print axioms bipartite_walk_length_mod_two
#print axioms left_left_walk_has_even_length
#print axioms right_right_walk_has_even_length
#print axioms right_left_walk_has_odd_length
#print axioms left_right_walk_has_odd_length
end GillibertGeodesicDeletion
