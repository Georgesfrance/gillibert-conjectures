import EulerLineGraphWalk

namespace GillibertFairTraversal.LineGraphEuler
open SimpleGraph

def pairCount {α : Type*} (R : α → α → Prop) [DecidableRel R] : List α → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: l => if R a b then pairCount R (b :: l) + 1 else pairCount R (b :: l)

variable {V : Type} [DecidableEq V] {B : SimpleGraph V}

def interiorCount (A : Set V) [DecidablePred (fun v => v ∈ A)] {a b : V} (p : B.Walk a b) : ℕ :=
  (p.support.tail.dropLast).countP (fun v => decide (v ∈ A))

theorem pairCount_walk_edges {W : Type*} {G : SimpleGraph W}
    (R : Sym2 W → Prop) [DecidablePred R] {a b : W} (p : G.Walk a b) :
    pairCount (fun u v => R s(u,v)) p.support = p.edges.countP (fun e => decide (R e)) := by
  induction p with
  | nil => simp [pairCount]
  | @cons a v b h p ih =>
    cases p with
    | nil => simp [pairCount]
    | @cons v w b h' p =>
      simp only [Walk.support_cons, Walk.edges_cons, pairCount, List.countP_cons] at ih ⊢
      split <;> simp_all

/-- Identify the centre of a line-graph edge from any known common vertex. -/
theorem shared_vertex_unique (A : Set V) {e f : B.edgeSet} {v : V}
    (hne : e ≠ f) (hev : v ∈ e.val) (hfv : v ∈ f.val) :
    (∃ u ∈ A, u ∈ e.val ∧ u ∈ f.val) ↔ v ∈ A := by
  constructor
  · rintro ⟨u,hu,hue,huf⟩
    by_cases h : u = v
    · exact h ▸ hu
    · exact (hne (Subtype.ext (Sym2.eq_of_ne_mem h hue hev huf hfv))).elim
  · intro hv
    exact ⟨v,hv,hev,hfv⟩

/-- Exact transition count of the lifted line-graph path. No endpoint or
length formula is assumed: every counted edge is tied to its actual centre. -/
theorem edgeSupport_pairCount (A : Set V) [DecidablePred (fun v => v ∈ A)]
    (R : Sym2 B.edgeSet → Prop) [DecidablePred R]
    (hcenter : ∀ (e f : B.edgeSet) (v : V), e ≠ f → v ∈ e.val → v ∈ f.val →
      (R s(e,f) ↔ v ∈ A))
    {a b : V} (p : B.Walk a b) (hp : p.IsTrail) :
    pairCount (fun e f => R s(e,f)) (edgeSupport p) = interiorCount A p := by
  revert hp
  induction p with
  | nil => intro _; simp [pairCount,interiorCount]
  | @cons a v b h p ih =>
    intro hp
    have ht : p.IsTrail := ⟨by simpa only [Walk.edges_cons,List.tail_cons] using hp.edges_nodup.tail⟩
    cases p with
    | nil => simp [pairCount,interiorCount]
    | @cons v w b h' p =>
      have hne : edgeOfAdj h ≠ edgeOfAdj h' := by
        intro heq
        have hn := hp.edges_nodup
        simp only [Walk.edges_cons, List.nodup_cons] at hn
        have heq' : s(a,v) = s(v,w) := congrArg Subtype.val heq
        exact hn.1 (by rw [heq']; simp)
      have hc := hcenter (edgeOfAdj h) (edgeOfAdj h') v hne (by simp [edgeOfAdj]) (by simp [edgeOfAdj])
      simp only [edgeSupport_cons,pairCount]
      simp only [hc]
      have hih := ih ht
      simp only [edgeSupport_cons] at hih
      rw [hih]
      by_cases hv : v ∈ A <;>
        simp [interiorCount,hv,Walk.support_cons,
          List.dropLast_cons_of_ne_nil p.support_ne_nil]

/-- Adjacent vertices of a bipartite walk supply complementary A-counts
on support.dropLast and support.tail. -/
theorem bipartite_adjacent_counts (A : Set V) [DecidablePred (fun v => v ∈ A)]
    (hbip : ∀ {u v : V}, B.Adj u v → (u ∈ A ↔ v ∉ A))
    {a b : V} (p : B.Walk a b) :
    p.support.dropLast.countP (fun v => decide (v ∈ A)) +
      p.support.tail.countP (fun v => decide (v ∈ A)) = p.length := by
  induction p with
  | nil => simp
  | @cons a v b h p ih =>
    have hs : p.support = v :: p.support.tail := by cases p <;> rfl
    have hcount : p.support.countP (fun v => decide (v ∈ A)) =
        (if v ∈ A then 1 else 0) + p.support.tail.countP (fun v => decide (v ∈ A)) := by
      have hc := congrArg (fun l : List V => l.countP (fun v => decide (v ∈ A))) hs
      simp only [List.countP_cons,decide_eq_true_eq] at hc
      by_cases hv : v ∈ A
      · simpa only [if_pos hv,Nat.add_comm] using hc
      · simpa only [if_neg hv,Nat.zero_add,Nat.add_zero] using hc
    simp only [Walk.support_cons, Walk.length_cons, List.tail_cons]
    rw [List.dropLast_cons_of_ne_nil p.support_ne_nil]
    simp only [List.countP_cons]
    rw [hcount]
    have hc := hbip h
    by_cases ha : a ∈ A <;> by_cases hv : v ∈ A <;> simp [ha,hv] at hc ⊢ <;> omega

theorem euler_shift_isEulerian {a v : V} (h : B.Adj a v) (q : B.Walk v a)
    (hp : (Walk.cons h q).IsEulerian) : (q.concat h).IsEulerian := by
  intro e he
  have hc := hp e he
  have hperm : (q.concat h).edges.Perm (Walk.cons h q).edges := by
    simp only [Walk.edges_concat,Walk.edges_cons,List.concat_eq_append]
    change (q.edges ++ [s(a,v)]).Perm ([s(a,v)] ++ q.edges)
    exact List.perm_append_comm
  exact (hperm.count_eq e).trans hc

theorem complementary_euler_line_counts (A : Set V) [DecidablePred (fun v => v ∈ A)]
    (hbip : ∀ {u v : V}, B.Adj u v → (u ∈ A ↔ v ∉ A))
    {a v : V} (h : B.Adj a v) (q : B.Walk v a) :
    interiorCount A (Walk.cons h q) + interiorCount A (q.concat h) = q.length := by
  have hs : q.support = v :: q.support.tail := by cases q <;> rfl
  have hc := bipartite_adjacent_counts A hbip q
  have hshift : interiorCount A (q.concat h) =
      q.support.tail.countP (fun v => decide (v ∈ A)) := by
    simp only [interiorCount,Walk.support_concat]
    rw [hs]
    simp
  change q.support.dropLast.countP (fun v => decide (v ∈ A)) + interiorCount A (q.concat h) = _
  rw [hshift]
  exact hc

#print axioms edgeSupport_pairCount
#print axioms complementary_euler_line_counts
end GillibertFairTraversal.LineGraphEuler
