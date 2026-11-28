import BipartiteHalfSquareBasics

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- The left subsequence of an actual odd geodesic has exactly its left
support and is itself a shortest half-square walk. The initial right
endpoint is removed from the projection, not silently retained. -/
theorem odd_geodesic_cons_projects_to_left_half_square
    {A B : Type*} (G : SimpleGraph (A ⊕ B))
    (hAA : ∀ a a', ¬ G.Adj (Sum.inl a) (Sum.inl a'))
    (hBB : ∀ b b', ¬ G.Adj (Sum.inr b) (Sum.inr b'))
    {b : B} {a a' : A} (h : G.Adj (Sum.inr b) (Sum.inl a))
    (q : G.Walk (Sum.inl a) (Sum.inl a'))
    (hp : (q.cons h).length=G.dist (Sum.inr b) (Sum.inl a'))
    (k : ℕ) (hlen : (q.cons h).length=2*k+1) :
    ∃ r : (leftBipartiteHalfSquare G).Walk a a', r.length=k ∧
      r.length=(leftBipartiteHalfSquare G).dist a a' ∧
      ∀ z, z∈r.support ↔ Sum.inl z∈(q.cons h).support := by
  have hqgeo : q.length=G.dist (Sum.inl a) (Sum.inl a') := by
    obtain ⟨s,hs⟩ := q.reachable.exists_walk_length_eq_dist
    have hshort := G.dist_le (s.cons h)
    have hlong := G.dist_le q
    simp only [Walk.length_cons] at hp hshort
    omega
  have hqlen : q.length=2*k := by
    simp only [Walk.length_cons] at hlen
    omega
  obtain ⟨r,hrlen,hrgeo,hrsupport⟩ :=
    even_geodesic_projects_to_left_half_square G hAA hBB q hqgeo k hqlen
  refine ⟨r,hrlen,hrgeo,?_⟩
  intro z
  simpa only [Walk.support_cons,List.mem_cons,Sum.inl_ne_inr,false_or] using hrsupport z

#print axioms odd_geodesic_cons_projects_to_left_half_square
end GillibertGeodesicDeletion
