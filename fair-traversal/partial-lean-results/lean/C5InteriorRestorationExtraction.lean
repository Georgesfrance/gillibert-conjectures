import C5EndpointMatchingRestoration

namespace GillibertFairTraversal.C5InteriorRestorationExtraction
open SimpleGraph TriangleTraceability C5EndpointRestoration

/-- Extract an actual incoming edge at a noninitial visited vertex. -/
theorem walk_split_before_vertex
    {W : Type*} {G : SimpleGraph W} {a z f : W}
    (p : G.Walk a z) (hf : f ∈ p.support) (hne : f ≠ a) :
    ∃ u, ∃ q : G.Walk a u, ∃ r : G.Walk f z,
      ∃ h : G.Adj u f, p = q.append (Walk.cons h r) := by
  induction p with
  | nil => simp only [Walk.support_nil, List.mem_singleton] at hf; exact (hne hf).elim
  | @cons a b z hab p ih =>
    by_cases hbf : b = f
    · subst b
      exact ⟨a, Walk.nil, p, hab, rfl⟩
    · have hft : f ∈ p.support := by
        simpa only [Walk.support_cons, List.mem_cons, or_iff_right hne] using hf
      obtain ⟨u,q,r,h,he⟩ := ih hft (Ne.symm hbf)
      exact ⟨u, Walk.cons hab q, r, h, by rw [he]; rfl⟩

/-- Restore a matching edge from the endpoint to any visited vertex whose
selected incident edges are internal. The split is derived, not supplied. -/
theorem matching_restoration_at_visited_vertex
    {W V : Type*} [DecidableEq V] {G : SimpleGraph W} {a z f : W}
    (color : W → V) (p : G.Walk a z) (hp : p.IsPath)
    (hf : f ∈ p.support) (haf : G.Adj a f)
    (hjoin : color a ≠ color f)
    (hselected : ∀ u, s(u,f) ∈ p.edges → color u = color f) :
    ∃ u, ∃ q : G.Walk u z, q.IsPath ∧
      (∀ x, x ∈ q.support ↔ x ∈ p.support) ∧
      crossingCount color q = crossingCount color p + 1 := by
  have hne : f ≠ a := by intro h; subst f; exact hjoin rfl
  obtain ⟨u,q,r,h,he⟩ := walk_split_before_vertex p hf hne
  have hedge : s(u,f) ∈ p.edges := by
    rw [he, Walk.edges_append, Walk.edges_cons]
    simp
  have hcut := hselected u hedge
  obtain ⟨s,hs,hss,hcount⟩ := matching_restoration_inside_path color q r h haf
    (he ▸ hp) hcut hjoin
  exact ⟨u,s,hs,by simpa only [← he] using hss,by simpa only [← he] using hcount⟩

#print axioms walk_split_before_vertex
#print axioms matching_restoration_at_visited_vertex
end GillibertFairTraversal.C5InteriorRestorationExtraction
