import CubicTruncationTraceability

namespace GillibertFairTraversal.TriangleTraceability
open SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj]

theorem crossingCount_eq_blockTransitions {W U : Type*} [DecidableEq W] [DecidableEq U]
    {G : SimpleGraph W} (f : W → U) {a b : W} (p : G.Walk a b) :
    crossingCount f p = blockTransitions f p := by
  exact (blockTransitions_eq_filtered_length f p).symm

theorem rotation_crossingCount_increases {W U : Type*} [DecidableEq W] [DecidableEq U]
    {G : SimpleGraph W} (f : W → U) {a w u b : W}
    (q : G.Walk a w) (r : G.Walk u b)
    (hwu : G.Adj w u) (hau : G.Adj a u)
    (hsame : f w = f u) (hcross : f a ≠ f u) :
    crossingCount f (q.reverse.append (Walk.cons hau r)) =
      crossingCount f (q.append (Walk.cons hwu r)) + 1 := by
  rw [crossingCount_append, crossingCount_append, crossingCount_reverse]
  simp [crossingCount, Walk.edges_cons, hcross, hsame]
  omega

theorem hamiltonian_split_at_nonstart {W : Type*} [DecidableEq W]
    {G : SimpleGraph W} {a b u : W} (p : G.Walk a b)
    (hp : p.IsHamiltonian) (hu : a ≠ u) :
    ∃ w : W, ∃ q : G.Walk a w, ∃ r : G.Walk u b,
      ∃ hwu : G.Adj w u, p = q.append (Walk.cons hwu r) := by
  have hum := hp.mem_support u
  let t := p.takeUntil u hum
  have ht : ¬ t.Nil := by
    intro h
    exact hu (Walk.Nil.eq h)
  let q := t.dropLast
  let r := p.dropUntil u hum
  have hwu := t.adj_penultimate ht
  refine ⟨t.penultimate,q,r,hwu,?_⟩
  have hc := t.concat_dropLast hwu
  have hs := p.take_spec hum
  change t.append r = p at hs
  calc
    p = t.append r := hs.symm
    _ = (q.concat hwu).append r := congrArg (fun s : G.Walk a u => s.append r) hc.symm
    _ = q.append (Walk.cons hwu r) := by
      simp only [Walk.concat_eq_append, ← Walk.append_assoc, Walk.cons_nil_append]

theorem minimal_partner_predecessor_internal (hreg : ∀ v, H.degree v = 3)
    {a w b : H.Dart} (q : (cliqueTruncation H).Walk a w)
    (r : (cliqueTruncation H).Walk a.symm b)
    (hwu : (cliqueTruncation H).Adj w a.symm)
    (hp : (q.append (Walk.cons hwu r)).IsHamiltonian)
    (hmin : ∀ c d : H.Dart, ∀ s : (cliqueTruncation H).Walk c d, s.IsHamiltonian →
      crossingCount (fun a : H.Dart => a.fst) (q.append (Walk.cons hwu r)) ≤
      crossingCount (fun a : H.Dart => a.fst) s) :
    w.fst = a.symm.fst := by
  classical
  rcases hwu with ⟨h,_⟩ | h
  · exact h
  · have hw : a = w := by simpa using congrArg Dart.symm h
    have hq : q.IsPath := hp.isPath.of_append_left
    have hnil : q.Nil := hq.nil_iff_eq.mpr hw
    cases hnil
    have hfirst := minimal_first_edge_stays_in_block (fun a : H.Dart => a.fst)
      (fun x y heq hne => Or.inl ⟨heq,hne⟩) (Or.inr (by simp)) r hp hmin
      (cubic_dart_other H hreg a)
    exact (a.fst_ne_snd hfirst).elim

theorem cubic_minimal_path_transition_count (hreg : ∀ v, H.degree v = 3)
    {a b : H.Dart} (p : (cliqueTruncation H).Walk a b) (hp : p.IsHamiltonian)
    (hmin : ∀ c d : H.Dart, ∀ s : (cliqueTruncation H).Walk c d, s.IsHamiltonian →
      crossingCount (fun a : H.Dart => a.fst) p ≤ crossingCount (fun a : H.Dart => a.fst) s) :
    crossingCount (fun a : H.Dart => a.fst) p = Fintype.card V - 1 := by
  classical
  let f : H.Dart → V := fun a => a.fst
  have hlen := cubic_hamiltonian_length_pos H hreg p hp
  have hn := minimal_indices_have_block_neighbor f
    (fun x y heq hne => Or.inl ⟨heq,hne⟩)
    (truncation_unique_external_neighbor H) (cubic_dart_other H hreg) p hp hmin hlen
  have hinterval : ∀ i j k : ℕ, i ≤ j → j ≤ k → k ≤ p.length →
      f (p.getVert i) = f (p.getVert k) → f (p.getVert j) = f (p.getVert i) := by
    intro i j k hij hjk hk heq
    apply triangle_colour_interval (fun t => f (p.getVert t)) (p.length+1)
      (cubic_path_fiber_indices_le_three H hreg p hp) ?_ i j k hij hjk (by omega) heq
    intro t ht
    rcases hn t (by omega) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by omega,h.2⟩
  have hmap : ∀ {a b : H.Dart}, (cliqueTruncation H).Adj a b →
      f a = f b ∨ H.Adj (f a) (f b) := fun h => cliqueTruncation_projection H h
  have hsurj : Function.Surjective f := cliqueTruncation_fst_surjective H 3 (by decide) hreg
  have hproj := projectedWalk_isHamiltonian_of_intervals f hsurj hmap p hp hinterval
  rw [crossingCount_eq_blockTransitions]
  exact (projectedWalk_length f hmap p).symm.trans hproj.length_eq

/-- The two genuine Hamiltonian paths needed for the exact two-orbit balance.
Their external matching edge counts are N-1 and N. -/
theorem traceable_cubic_truncation_has_two_balance_paths
    (hreg : ∀ v, H.degree v = 3)
    (hex : ∃ a b : H.Dart, ∃ p : (cliqueTruncation H).Walk a b, p.IsHamiltonian) :
    ∃ a₀ b₀ a₁ b₁ : H.Dart,
      ∃ p₀ : (cliqueTruncation H).Walk a₀ b₀,
      ∃ p₁ : (cliqueTruncation H).Walk a₁ b₁,
      p₀.IsHamiltonian ∧ p₁.IsHamiltonian ∧
      blockTransitions (fun a : H.Dart => a.fst) p₀ = Fintype.card V - 1 ∧
      blockTransitions (fun a : H.Dart => a.fst) p₁ = Fintype.card V := by
  classical
  obtain ⟨a,b,p,hp,hmin⟩ := exists_crossingCount_minimal (fun a : H.Dart => a.fst) hex
  have hc := cubic_minimal_path_transition_count H hreg p hp hmin
  obtain ⟨w,q,r,hwu,heq⟩ := hamiltonian_split_at_nonstart p hp (Ne.symm a.symm_ne)
  have hp' : (q.append (Walk.cons hwu r)).IsHamiltonian := heq ▸ hp
  have hm' : ∀ c d : H.Dart, ∀ s : (cliqueTruncation H).Walk c d, s.IsHamiltonian →
      crossingCount (fun a : H.Dart => a.fst) (q.append (Walk.cons hwu r)) ≤
      crossingCount (fun a : H.Dart => a.fst) s := by simpa only [← heq] using hmin
  have hint := minimal_partner_predecessor_internal H hreg q r hwu hp' hm'
  have hau : (cliqueTruncation H).Adj a a.symm := Or.inr rfl
  let p₁ := q.reverse.append (Walk.cons hau r)
  have hp₁ : p₁.IsHamiltonian := rotation_isHamiltonian q r hwu hau hp'
  have hinc := rotation_crossingCount_increases (fun a : H.Dart => a.fst)
    q r hwu hau hint a.fst_ne_snd
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨a.fst⟩
  refine ⟨a,b,w,b,p,p₁,hp,hp₁,?_,?_⟩
  · simpa only [crossingCount_eq_blockTransitions] using hc
  · rw [← crossingCount_eq_blockTransitions]
    dsimp [p₁]
    rw [hinc, ← heq, hc]
    omega

#print axioms traceable_cubic_truncation_has_two_balance_paths
end GillibertFairTraversal.TriangleTraceability
