import Mathlib

namespace GillibertFairTraversal.TriangleTraceability
open SimpleGraph
variable {W V : Type*} [DecidableEq W] [DecidableEq V] {G : SimpleGraph W}

def crossingCount (f : W → V) {a b : W} (p : G.Walk a b) : ℕ :=
  (p.edges.filter fun e => ¬ (e.map f).IsDiag).length

theorem rotation_support_perm {a w u b : W} (q : G.Walk a w)
    (r : G.Walk u b) (hwu : G.Adj w u) (hau : G.Adj a u) :
    (q.reverse.append (Walk.cons hau r)).support.Perm
      (q.append (Walk.cons hwu r)).support := by
  simp only [Walk.support_append, Walk.support_cons, List.tail_cons, Walk.support_reverse]
  exact (List.reverse_perm q.support).append (List.Perm.refl r.support)

/-- The actual Pósa rotation, preserving the full Hamiltonian-path predicate. -/
theorem rotation_isHamiltonian {a w u b : W} (q : G.Walk a w)
    (r : G.Walk u b) (hwu : G.Adj w u) (hau : G.Adj a u)
    (hp : (q.append (Walk.cons hwu r)).IsHamiltonian) :
    (q.reverse.append (Walk.cons hau r)).IsHamiltonian := by
  intro v
  exact ((rotation_support_perm q r hwu hau).count_eq v).trans (hp v)

theorem crossingCount_append (f : W → V) {a b c : W}
    (p : G.Walk a b) (q : G.Walk b c) :
    crossingCount f (p.append q) = crossingCount f p + crossingCount f q := by
  simp [crossingCount, Walk.edges_append, List.filter_append]

theorem crossingCount_reverse (f : W → V) {a b : W} (p : G.Walk a b) :
    crossingCount f p.reverse = crossingCount f p := by
  simp [crossingCount, Walk.edges_reverse, List.filter_reverse]

/-- Adding an edge within the endpoint block and removing a crossing edge
strictly reduces the number of block transitions. -/
theorem rotation_crossingCount_decreases (f : W → V) {a w u b : W}
    (q : G.Walk a w) (r : G.Walk u b)
    (hwu : G.Adj w u) (hau : G.Adj a u)
    (hcross : f w ≠ f u) (hsame : f a = f u) :
    crossingCount f (q.reverse.append (Walk.cons hau r)) + 1 =
      crossingCount f (q.append (Walk.cons hwu r)) := by
  rw [crossingCount_append, crossingCount_append, crossingCount_reverse]
  simp [crossingCount, Walk.edges_cons, hcross, hsame]
  omega

#print axioms rotation_isHamiltonian
#print axioms rotation_crossingCount_decreases

/-- Choose a globally transition-minimal actual Hamiltonian path. -/
theorem exists_crossingCount_minimal (f : W → V)
    (hex : ∃ a b : W, ∃ p : G.Walk a b, p.IsHamiltonian) :
    ∃ a b : W, ∃ p : G.Walk a b, p.IsHamiltonian ∧
      ∀ c d : W, ∀ s : G.Walk c d, s.IsHamiltonian →
        crossingCount f p ≤ crossingCount f s := by
  classical
  let Q : ℕ → Prop := fun n => ∃ a b : W, ∃ p : G.Walk a b,
    p.IsHamiltonian ∧ crossingCount f p = n
  have hQ : ∃ n, Q n := by
    obtain ⟨a,b,p,hp⟩ := hex
    exact ⟨crossingCount f p,a,b,p,hp,rfl⟩
  obtain ⟨a,b,p,hp,hcount⟩ := Nat.find_spec hQ
  refine ⟨a,b,p,hp,?_⟩
  intro c d s hs
  rw [hcount]
  exact Nat.find_min' hQ ⟨c,d,s,hs,rfl⟩

/-- In a minimum-transition Hamiltonian path through clique blocks, no
crossing edge can enter the initial endpoint's block. This is the precise
normalization needed before contracting triangle blocks. -/
theorem minimal_no_reentry_endpoint_block (f : W → V)
    (hclique : ∀ x y : W, f x = f y → x ≠ y → G.Adj x y)
    {a w u b : W} (q : G.Walk a w) (r : G.Walk u b)
    (hwu : G.Adj w u)
    (hp : (q.append (Walk.cons hwu r)).IsHamiltonian)
    (hmin : ∀ c d : W, ∀ s : G.Walk c d, s.IsHamiltonian →
      crossingCount f (q.append (Walk.cons hwu r)) ≤ crossingCount f s)
    (hu : f a = f u) : f w = f u := by
  have hne : a ≠ u := by
    intro heq
    subst u
    have hq : 0 < q.support.count a := List.count_pos_iff.mpr q.start_mem_support
    have hr : 0 < r.support.count a := List.count_pos_iff.mpr r.start_mem_support
    have hc := hp a
    simp only [Walk.support_append, Walk.support_cons, List.tail_cons,
      List.count_append] at hc
    omega
  by_contra hcross
  have hau := hclique a u hu hne
  have hrot := rotation_isHamiltonian q r hwu hau hp
  have hle := hmin w b (q.reverse.append (Walk.cons hau r)) hrot
  have hdrop := rotation_crossingCount_decreases f q r hwu hau hcross hu
  omega

#print axioms exists_crossingCount_minimal
#print axioms minimal_no_reentry_endpoint_block

/-- An internal Hamiltonian-path vertex cannot use two different external
neighbors when every vertex has at most one neighbor outside its block. -/
theorem internal_vertex_has_block_neighbor (f : W → V)
    (hunique : ∀ v x y : W, G.Adj v x → G.Adj v y →
      f v ≠ f x → f v ≠ f y → x = y)
    {a x u y b : W} (q : G.Walk a x) (r : G.Walk y b)
    (hxu : G.Adj x u) (huy : G.Adj u y)
    (hp : (q.append (Walk.cons hxu (Walk.cons huy r))).IsHamiltonian) :
    f x = f u ∨ f y = f u := by
  by_contra h
  push_neg at h
  have heq := hunique u x y hxu.symm huy (Ne.symm h.1) (Ne.symm h.2)
  subst y
  have hq : 0 < q.support.count x := List.count_pos_iff.mpr q.end_mem_support
  have hr : 0 < r.support.count x := List.count_pos_iff.mpr r.start_mem_support
  have hc := hp x
  simp only [Walk.support_append, Walk.support_cons, List.tail_cons,
    List.count_append, List.count_cons] at hc
  omega

/-- Any walk from outside a block into it contains an oriented entering edge. -/
theorem exists_entering_edge (f : W → V) (z : V) {a b : W}
    (p : G.Walk a b) (ha : f a ≠ z) (hb : f b = z) :
    ∃ x y : W, ∃ q : G.Walk a x, ∃ r : G.Walk y b,
      ∃ hxy : G.Adj x y, p = q.append (Walk.cons hxy r) ∧ f x ≠ z ∧ f y = z := by
  induction p with
  | nil => exact (ha hb).elim
  | @cons a v b h p ih =>
    by_cases hv : f v = z
    · exact ⟨a,v,.nil,p,h,rfl,ha,hv⟩
    · obtain ⟨x,y,q,r,hxy,hp,hx,hy⟩ := ih hv hb
      exact ⟨x,y,.cons h q,r,hxy,by simp [hp],hx,hy⟩

/-- A transition-minimal Hamiltonian path starts along its clique block,
provided that block has at least one other vertex. -/
theorem minimal_first_edge_stays_in_block (f : W → V)
    (hclique : ∀ x y : W, f x = f y → x ≠ y → G.Adj x y)
    {a v b : W} (h : G.Adj a v) (p : G.Walk v b)
    (hp : (Walk.cons h p).IsHamiltonian)
    (hmin : ∀ c d : W, ∀ s : G.Walk c d, s.IsHamiltonian →
      crossingCount f (Walk.cons h p) ≤ crossingCount f s)
    (hother : ∃ u : W, u ≠ a ∧ f u = f a) : f a = f v := by
  by_contra hcross
  obtain ⟨u,hua,hu⟩ := hother
  have huP : u ∈ p.support := by
    have hm := hp.mem_support u
    simp only [Walk.support_cons, List.mem_cons] at hm
    exact hm.resolve_left hua
  let t := p.takeUntil u huP
  have hx : f v ≠ f a := Ne.symm hcross
  obtain ⟨x,y,q,r,hxy,ht,hx,hy⟩ := exists_entering_edge f (f a) t hx hu
  let tail := p.dropUntil u huP
  have hdecomp : (Walk.cons h p) = (Walk.cons h q).append (Walk.cons hxy (r.append tail)) := by
    have hs := p.take_spec huP
    rw [← hs]
    change Walk.cons h (t.append tail) = _
    rw [ht]
    simp only [Walk.cons_append]
    rw [← Walk.append_assoc]
    rfl
  have heq := minimal_no_reentry_endpoint_block f hclique (Walk.cons h q)
    (r.append tail) hxy (hdecomp ▸ hp) (by simpa only [← hdecomp] using hmin) hy.symm
  exact hx (heq.trans hy)

#print axioms internal_vertex_has_block_neighbor
#print axioms minimal_first_edge_stays_in_block

theorem hamiltonian_reverse {a b : W} {p : G.Walk a b} (hp : p.IsHamiltonian) :
    p.reverse.IsHamiltonian := by
  intro x
  simpa only [Walk.support_reverse, List.count_reverse] using hp x

theorem minimal_first_indices (f : W → V)
    (hclique : ∀ x y : W, f x = f y → x ≠ y → G.Adj x y)
    (hother : ∀ a : W, ∃ u : W, u ≠ a ∧ f u = f a)
    {a b : W} (p : G.Walk a b) (hp : p.IsHamiltonian)
    (hmin : ∀ c d : W, ∀ s : G.Walk c d, s.IsHamiltonian →
      crossingCount f p ≤ crossingCount f s) (hlen : 0 < p.length) :
    f (p.getVert 0) = f (p.getVert 1) := by
  cases p with
  | nil => simp at hlen
  | @cons a v b h p =>
    simpa using minimal_first_edge_stays_in_block f hclique h p hp hmin (hother a)

/-- All vertices of a globally minimal path have a consecutive neighbor
inside their block. This includes both global endpoints. -/
theorem minimal_indices_have_block_neighbor (f : W → V)
    (hclique : ∀ x y : W, f x = f y → x ≠ y → G.Adj x y)
    (hunique : ∀ v x y : W, G.Adj v x → G.Adj v y →
      f v ≠ f x → f v ≠ f y → x = y)
    (hother : ∀ a : W, ∃ u : W, u ≠ a ∧ f u = f a)
    {a b : W} (p : G.Walk a b) (hp : p.IsHamiltonian)
    (hmin : ∀ c d : W, ∀ s : G.Walk c d, s.IsHamiltonian →
      crossingCount f p ≤ crossingCount f s) (hlen : 0 < p.length)
    (i : ℕ) (hi : i ≤ p.length) :
    (0 < i ∧ f (p.getVert (i-1)) = f (p.getVert i)) ∨
    (i < p.length ∧ f (p.getVert (i+1)) = f (p.getVert i)) := by
  by_cases hiz : i = 0
  · subst i
    exact Or.inr ⟨hlen,(minimal_first_indices f hclique hother p hp hmin hlen).symm⟩
  by_cases hie : i = p.length
  · subst i
    have hrmin : ∀ c d : W, ∀ s : G.Walk c d, s.IsHamiltonian →
        crossingCount f p.reverse ≤ crossingCount f s := by
      intro c d s hs
      simpa only [crossingCount_reverse] using hmin d c s.reverse (hamiltonian_reverse hs)
    have hf := minimal_first_indices f hclique hother p.reverse
      (hamiltonian_reverse hp) hrmin (by simpa using hlen)
    simp only [Walk.getVert_reverse, Nat.sub_zero] at hf
    exact Or.inl ⟨hlen,hf.symm⟩
  have hip : 0 < i := by omega
  have hil : i < p.length := by omega
  by_cases hleft : f (p.getVert (i-1)) = f (p.getVert i)
  · exact Or.inl ⟨hip,hleft⟩
  right
  refine ⟨hil,?_⟩
  by_contra hright
  have hprev := p.adj_getVert_succ (i := i-1) (by omega)
  have hnext := p.adj_getVert_succ hil
  have heq := hunique (p.getVert i) (p.getVert (i-1)) (p.getVert (i+1))
    (by simpa only [Nat.sub_add_cancel hip] using hprev.symm)
    hnext (Ne.symm hleft) (Ne.symm hright)
  have hindex := hp.isPath.getVert_injOn (by simp only [Set.mem_setOf_eq]; omega)
    (by simp only [Set.mem_setOf_eq]; omega) heq
  omega

#print axioms minimal_indices_have_block_neighbor
end GillibertFairTraversal.TriangleTraceability



