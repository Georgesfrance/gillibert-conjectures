import MixedCycleContact

namespace GillibertGeodesicDeletion
open SimpleGraph

private theorem consecutive_edge_mem_walk_edges {V : Type*} {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) (i : ℕ) (hi : i < p.length) :
    s(p.getVert i,p.getVert (i+1)) ∈ p.edges := by
  induction p generalizing i with
  | nil => simp at hi
  | cons h p ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [Walk.getVert_cons_succ,Walk.edges_cons,List.mem_cons]
      exact Or.inr (ih i (by simpa using hi))

private theorem path_plus_closing_edge_isCycle {V : Type*} {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) (hp : p.IsPath) (hl : 2 ≤ p.length)
    (hvu : G.Adj v u) : (p.append hvu.toWalk).IsCycle := by
  apply hp.isCycle_append hvu.isPath_toWalk _ (Or.inl (by omega))
  have hnot : u ∉ p.support.tail := by
    have hh := hp.support_nodup
    rw [← p.cons_tail_support,List.nodup_cons] at hh
    exact hh.1
  simpa using hnot

/-- If two disjoint spanning edge colours each occur at every vertex of
an ambient finite graph, a cycle using the second colour exists. No
vertex transitivity, regularity or oddness is needed. -/
theorem exists_cycle_using_matching_of_two_spanning_subgraphs
    {V : Type*} [Fintype V] [Nonempty V]
    (G F M : SimpleGraph V) (hFG : F ≤ G) (hMG : M ≤ G)
    (hdisj : ∀ x y, F.Adj x y → ¬ M.Adj x y)
    (hF : ∀ v, ∃ f, F.Adj v f) (hM : ∀ v, ∃ m, M.Adj v m) :
    ∃ u, ∃ c : G.Walk u u, c.IsCycle ∧ WalkUsesMatching M c := by
  classical
  obtain ⟨u,v,p,hp,hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  have hmem (x : V) (hx : G.Adj v x) : x ∈ p.support := by
    by_contra hnot
    have hh := hmax u x (p.concat hx) (hp.concat hnot hx)
    simp only [Walk.length_concat] at hh
    omega
  obtain ⟨m,hvm⟩ := hM v
  obtain ⟨f,hvf⟩ := hF v
  have hfm : f ≠ m := by intro he; exact hdisj v f hvf (he ▸ hvm)
  obtain ⟨i,hi,hile⟩ := Walk.mem_support_iff_exists_getVert.mp (hmem m (hMG hvm))
  obtain ⟨j,hj,hjle⟩ := Walk.mem_support_iff_exists_getVert.mp (hmem f (hFG hvf))
  have hilt : i < p.length := by
    by_contra hh
    have hie : i=p.length := by omega
    have hmv : m=v := by simpa [hie] using hi.symm
    exact hvm.ne hmv.symm
  have hjlt : j < p.length := by
    by_contra hh
    have hje : j=p.length := by omega
    have hfv : f=v := by simpa [hje] using hj.symm
    exact hvf.ne hfv.symm
  by_cases hiearly : i+1 < p.length
  · have hclose : G.Adj v (p.getVert i) := by simpa only [hi] using hMG hvm
    let e := hclose.toWalk
    have hcycle : ((p.drop i).append e).IsCycle :=
      path_plus_closing_edge_isCycle (p.drop i) (hp.drop i)
        (by simp [Walk.drop_length]; omega) hclose
    refine ⟨p.getVert i,(p.drop i).append e,hcycle,?_⟩
    refine ⟨s(v,p.getVert i),?_,?_⟩
    · simp [Walk.edges_append,e]
    · change M.Adj v (p.getVert i)
      simpa only [hi] using hvm
  · have hiedge : i+1=p.length := by omega
    have hij : i ≠ j := by
      intro he
      exact hfm (hj.symm.trans (he ▸ hi))
    have hjearly : j+1 < p.length := by omega
    have hclose : G.Adj v (p.getVert j) := by simpa only [hj] using hFG hvf
    let e := hclose.toWalk
    have hcycle : ((p.drop j).append e).IsCycle :=
      path_plus_closing_edge_isCycle (p.drop j) (hp.drop j)
        (by simp [Walk.drop_length]; omega) hclose
    let k := i-j
    have hklt : k < (p.drop j).length := by simp [k,Walk.drop_length]; omega
    have hget0 : (p.drop j).getVert k = m := by
      rw [Walk.drop_getVert]
      have he : j+k=i := by dsimp [k]; omega
      simpa only [he] using hi
    have hget1 : (p.drop j).getVert (k+1) = v := by
      rw [Walk.drop_getVert]
      have he : j+(k+1)=p.length := by dsimp [k]; omega
      simp [he]
    refine ⟨p.getVert j,(p.drop j).append e,hcycle,?_⟩
    refine ⟨s((p.drop j).getVert k,(p.drop j).getVert (k+1)),?_,?_⟩
    · rw [Walk.edges_append]
      exact List.mem_append.mpr (Or.inl (consecutive_edge_mem_walk_edges (p.drop j) k hklt))
    · change M.Adj ((p.drop j).getVert k) ((p.drop j).getVert (k+1))
      rw [hget0,hget1]
      exact hvm.symm

/-- The mixed minimum is attained in finite graphs with two disjoint
spanning subgraphs. This is a kernel-checked existence theorem. -/
theorem exists_minimum_cycle_using_matching
    {V : Type*} [Fintype V] [Nonempty V]
    (G F M : SimpleGraph V) (hFG : F ≤ G) (hMG : M ≤ G)
    (hdisj : ∀ x y, F.Adj x y → ¬ M.Adj x y)
    (hF : ∀ v, ∃ f, F.Adj v f) (hM : ∀ v, ∃ m, M.Adj v m) :
    ∃ h u, ∃ c : G.Walk u u, c.IsCycle ∧ WalkUsesMatching M c ∧ c.length=h ∧
      ∀ (w : V) (d : G.Walk w w), d.IsCycle → WalkUsesMatching M d → h ≤ d.length := by
  classical
  obtain ⟨u,c,hc,hm⟩ := exists_cycle_using_matching_of_two_spanning_subgraphs G F M hFG hMG hdisj hF hM
  have hex : ∃ n, ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ WalkUsesMatching M c ∧ c.length=n :=
    ⟨c.length,u,c,hc,hm,rfl⟩
  obtain ⟨v,d,hd,hdm,hlen⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex,v,d,hd,hdm,hlen,?_⟩
  intro w e he hem
  exact Nat.find_min' hex ⟨w,e,he,hem,rfl⟩

#print axioms exists_cycle_using_matching_of_two_spanning_subgraphs
#print axioms exists_minimum_cycle_using_matching
end GillibertGeodesicDeletion
