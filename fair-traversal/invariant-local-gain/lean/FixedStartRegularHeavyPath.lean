import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Lean.Elab.Tactic.Omega

/-!
Locally compiled successfully with Lean 4.33.1; see the paired check log.

The intended application is the ordinary two-weight local clique lemma:
a proper regular heavy graph admits a spanning complete-graph path from
any prescribed port with at least degree + 1 heavy edges. The first
subproblem is a long fixed-start path in a connected noncomplete regular
graph. No claim concerning the full Fair Traversal catalogue is made.

Mathlib already provides the analogous *global* maximum path lemma.
Here the starting vertex must remain fixed through terminal rotations.
-/

namespace GillibertFairTraversal.FixedStartHeavyPath

open SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- Maximality among paths with one prescribed starting vertex. -/
def IsFixedStartLongest {u v : V} (p : G.Walk u v) : Prop :=
  p.IsPath ∧ ∀ (w : V) (q : G.Walk u w), q.IsPath → q.length ≤ p.length

/-- Minimal-import copy of the independently verified extraction helper.
The frozen C5 module has an unnecessarily large import chain for this task. -/
theorem split_before_noninitial_vertex {u z w : V}
    (p : G.Walk u z) (hw : w ∈ p.support) (hne : w ≠ u) :
    ∃ a, ∃ A : G.Walk u a, ∃ R : G.Walk w z,
      ∃ h : G.Adj a w, p = A.append (Walk.cons h R) := by
  induction p with
  | nil =>
      simp only [Walk.support_nil, List.mem_singleton] at hw
      exact (hne hw).elim
  | @cons a b z hab p ih =>
      by_cases hbw : b = w
      · subst b
        exact ⟨a, Walk.nil, p, hab, rfl⟩
      · have hwt : w ∈ p.support := by
          simpa only [Walk.support_cons, List.mem_cons, or_iff_right hne] using hw
        obtain ⟨a, A, R, h, he⟩ := ih hwt (Ne.symm hbw)
        exact ⟨a, Walk.cons hab A, R, h, by rw [he]; rfl⟩

/-- Fixed-start version of Mathlib's global maximum path existence lemma. -/
theorem exists_fixedStartLongest [Finite G.edgeSet] (u : V) :
    ∃ (v : V) (p : G.Walk u v), IsFixedStartLongest G p := by
  classical
  let := Fintype.ofFinite G.edgeSet
  let s : Set ℕ := {n | ∃ (v : V) (p : G.Walk u v), p.IsPath ∧ p.length = n}
  have hs : s.Finite := Set.Finite.subset (Set.finite_le_nat G.edgeFinset.card)
    fun n ⟨_, _, hp, hn⟩ ↦ hn ▸ hp.isTrail.length_le_card_edgeFinset
  obtain ⟨_, ⟨⟨v, p, hp, _⟩, hn⟩⟩ :=
    hs.exists_maximal ⟨0, ⟨u, Walk.nil, by simp⟩⟩
  refine ⟨v, p, hp, fun w q hq ↦ ?_⟩
  have := hn ⟨w, q, hq, Eq.refl q.length⟩
  omega

/-- A longest path from a fixed start has no unused neighbour at its end. -/
theorem endpoint_neighbours_mem_support {u v : V} {p : G.Walk u v}
    (hp : IsFixedStartLongest G p) {w : V} (hvw : G.Adj v w) :
    w ∈ p.support := by
  by_contra hw
  have hq := hp.1.concat hw hvw
  have hle := hp.2 w (p.concat hvw) hq
  simp only [Walk.length_concat] at hle
  omega

/-- Terminal Pósa rotation at an explicitly split edge. The start stays fixed. -/
def terminalRotation {u a b z : V} (A : G.Walk u a) (R : G.Walk b z)
    (haz : G.Adj a z) : G.Walk u b :=
  A.append (Walk.cons haz R.reverse)

theorem terminalRotation_isPath {u a b z : V}
    (A : G.Walk u a) (R : G.Walk b z) (hab : G.Adj a b) (haz : G.Adj a z)
    (hp : (A.append (Walk.cons hab R)).IsPath) :
    (terminalRotation G A R haz).IsPath := by
  have hn : (A.support ++ R.support).Nodup := by
    simpa only [Walk.support_append, Walk.support_cons, List.tail_cons]
      using hp.support_nodup
  obtain ⟨ha, hr, hdisj⟩ := List.nodup_append.mp hn
  apply Walk.IsPath.mk'
  simp only [terminalRotation, Walk.support_append, Walk.support_cons,
    List.tail_cons, Walk.support_reverse]
  apply List.nodup_append.mpr
  refine ⟨ha, by simpa using hr, ?_⟩
  intro x hx y hy he
  exact hdisj x hx y (List.mem_reverse.mp hy) he

theorem terminalRotation_length {u a b z : V}
    (A : G.Walk u a) (R : G.Walk b z) (hab : G.Adj a b) (haz : G.Adj a z) :
    (terminalRotation G A R haz).length = (A.append (Walk.cons hab R)).length := by
  simp [terminalRotation, Nat.add_comm, Nat.add_left_comm]

theorem terminalRotation_support {u a b z : V}
    (A : G.Walk u a) (R : G.Walk b z) (hab : G.Adj a b) (haz : G.Adj a z)
    (x : V) :
    x ∈ (terminalRotation G A R haz).support ↔
      x ∈ (A.append (Walk.cons hab R)).support := by
  simp [terminalRotation, Walk.support_append]

theorem terminalRotation_longest {u a b z : V}
    (A : G.Walk u a) (R : G.Walk b z) (hab : G.Adj a b) (haz : G.Adj a z)
    (hp : IsFixedStartLongest G (A.append (Walk.cons hab R))) :
    IsFixedStartLongest G (terminalRotation G A R haz) := by
  refine ⟨terminalRotation_isPath G A R hab haz hp.1, ?_⟩
  intro w q hq
  rw [terminalRotation_length G A R hab haz]
  exact hp.2 w q hq

section Finite

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- The endpoint degree is bounded by the length of a fixed-start longest path. -/
theorem endpoint_degree_le_length {u v : V} {p : G.Walk u v}
    (hp : IsFixedStartLongest G p) : G.degree v ≤ p.length := by
  classical
  have hs : G.neighborFinset v ⊆ p.support.toFinset.erase v := by
    intro w hw
    have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hw
    exact Finset.mem_erase.mpr ⟨hvw.ne.symm, by
      simpa using endpoint_neighbours_mem_support G hp hvw⟩
  have hcard : (p.support.toFinset.erase v).card = p.length := by
    rw [Finset.card_erase_of_mem (by simp),
      List.toFinset_card_of_nodup hp.1.support_nodup, Walk.length_support]
    omega
  calc
    G.degree v = (G.neighborFinset v).card := rfl
    _ ≤ (p.support.toFinset.erase v).card := Finset.card_le_card hs
    _ = p.length := hcard

/-- In the equality case every other supported vertex is an endpoint neighbour. -/
theorem endpoint_adj_of_mem_of_degree_eq_length {u v : V} {p : G.Walk u v}
    (hp : IsFixedStartLongest G p) (hdeg : G.degree v = p.length)
    {w : V} (hw : w ∈ p.support) (hvw : w ≠ v) : G.Adj v w := by
  classical
  have hs : G.neighborFinset v ⊆ p.support.toFinset.erase v := by
    intro x hx
    have hvx : G.Adj v x := (G.mem_neighborFinset v x).mp hx
    exact Finset.mem_erase.mpr ⟨hvx.ne.symm, by
      simpa using endpoint_neighbours_mem_support G hp hvx⟩
  have hcard : (p.support.toFinset.erase v).card = (G.neighborFinset v).card := by
    rw [Finset.card_erase_of_mem (by simp),
      List.toFinset_card_of_nodup hp.1.support_nodup, Walk.length_support,
      G.card_neighborFinset_eq_degree, hdeg]
    omega
  have heq : G.neighborFinset v = p.support.toFinset.erase v :=
    Finset.eq_of_subset_of_card_le hs hcard.le
  apply (G.mem_neighborFinset v w).mp
  rw [heq]
  exact Finset.mem_erase.mpr ⟨hvw, by simpa using hw⟩

/-- In the degree-equality case every supported vertex except the prescribed
start is reachable as an endpoint by one genuine terminal rotation. -/
theorem expose_noninitial_vertex {u z : V} {p : G.Walk u z}
    (hp : IsFixedStartLongest G p) (hdeg : G.degree z = p.length)
    {w : V} (hw : w ∈ p.support) (hne : w ≠ u) :
    ∃ q : G.Walk u w, IsFixedStartLongest G q ∧
      ∀ x, x ∈ q.support ↔ x ∈ p.support := by
  obtain ⟨a, A, R, h, he⟩ := split_before_noninitial_vertex G p hw hne
  have hpath : (A.append (Walk.cons h R)).IsPath := he ▸ hp.1
  have hn : (A.support ++ R.support).Nodup := by
    simpa only [Walk.support_append, Walk.support_cons, List.tail_cons]
      using hpath.support_nodup
  have hadisz : a ≠ z :=
    (List.nodup_append.mp hn).2.2 a A.end_mem_support z R.end_mem_support
  have ha : a ∈ p.support := by
    rw [he]
    simp only [Walk.support_append, Walk.support_cons, List.tail_cons,
      List.mem_append]
    exact Or.inl A.end_mem_support
  have haz : G.Adj a z :=
    (endpoint_adj_of_mem_of_degree_eq_length G hp hdeg ha hadisz).symm
  refine ⟨terminalRotation G A R haz, ?_, ?_⟩
  · exact terminalRotation_longest G A R h haz (he ▸ hp)
  · intro x
    rw [terminalRotation_support G A R h haz, ← he]

/-- A degree-length equality case in a regular graph forces the support
of a fixed-start longest path to be an entire complete component. -/
theorem equality_case_support_clique_closed {k : ℕ}
    (hreg : ∀ v, G.degree v = k) {u z : V} {p : G.Walk u z}
    (hp : IsFixedStartLongest G p) (hlen : p.length = k) :
    (∀ a ∈ p.support, ∀ b ∈ p.support, a ≠ b → G.Adj a b) ∧
      (∀ a ∈ p.support, ∀ b, G.Adj a b → b ∈ p.support) := by
  have hdeg : G.degree z = p.length := (hreg z).trans hlen.symm
  have hsat : ∀ a ∈ p.support, a ≠ u →
      ∀ b ∈ p.support, b ≠ a → G.Adj a b := by
    intro a ha hau b hb hba
    obtain ⟨q, hq, hsupp⟩ := expose_noninitial_vertex G hp hdeg ha hau
    have hq_len : q.length = p.length :=
      Nat.le_antisymm (hp.2 a q hq.1) (hq.2 z p hp.1)
    apply endpoint_adj_of_mem_of_degree_eq_length G hq
      ((hreg a).trans (hlen.symm.trans hq_len.symm))
    · exact (hsupp b).mpr hb
    · exact hba
  have hclique : ∀ a ∈ p.support, ∀ b ∈ p.support, a ≠ b → G.Adj a b := by
    intro a ha b hb hab
    by_cases hau : a = u
    · have hbu : b ≠ u := by simpa [hau] using hab.symm
      exact (hsat b hb hbu a ha hab).symm
    · exact hsat a ha hau b hb hab.symm
  refine ⟨hclique, ?_⟩
  intro a ha b hab
  have hsub : p.support.toFinset.erase a ⊆ G.neighborFinset a := by
    intro x hx
    obtain ⟨hxa, hx⟩ := Finset.mem_erase.mp hx
    apply (G.mem_neighborFinset a x).mpr
    exact hclique a ha x (by simpa using hx) hxa.symm
  have hcard : (p.support.toFinset.erase a).card = (G.neighborFinset a).card := by
    rw [Finset.card_erase_of_mem (by simpa using ha),
      List.toFinset_card_of_nodup hp.1.support_nodup, Walk.length_support,
      G.card_neighborFinset_eq_degree, hreg, hlen]
    omega
  have heq : p.support.toFinset.erase a = G.neighborFinset a :=
    Finset.eq_of_subset_of_card_le hsub hcard.ge
  have hb : b ∈ p.support.toFinset.erase a := by
    rw [heq]
    exact (G.mem_neighborFinset a b).mpr hab
  simpa using (Finset.mem_erase.mp hb).2

/-- Connected noncomplete finite regular graphs have a path of length at
least degree + 1 beginning at any prescribed vertex. -/
theorem exists_long_path_from_regular_connected_noncomplete {k : ℕ}
    (hreg : ∀ v, G.degree v = k) (hconn : G.Connected) (hproper : G ≠ ⊤)
    (u : V) :
    ∃ (z : V) (p : G.Walk u z), p.IsPath ∧ k + 1 ≤ p.length := by
  obtain ⟨z, p, hp⟩ := exists_fixedStartLongest G u
  have hk : k ≤ p.length := by
    rw [← hreg z]
    exact endpoint_degree_le_length G hp
  by_cases hlong : k + 1 ≤ p.length
  · exact ⟨z, p, hp.1, hlong⟩
  have hlen : p.length = k := by omega
  obtain ⟨hclique, hclosed⟩ := equality_case_support_clique_closed G hreg hp hlen
  have hwalk : ∀ {a b : V} (q : G.Walk a b),
      a ∈ p.support → b ∈ p.support := by
    intro a b q
    induction q with
    | nil => exact id
    | @cons a b c hab q ih =>
        intro ha
        exact ih (hclosed a ha b hab)
  have hfull : ∀ w, w ∈ p.support := by
    intro w
    obtain ⟨q⟩ := hconn.preconnected u w
    exact hwalk q p.start_mem_support
  have htop : G = ⊤ := by
    ext a b
    simp only [SimpleGraph.top_adj]
    exact ⟨fun h ↦ h.ne, fun h ↦ hclique a (hfull a) b (hfull b) h⟩
  exact (hproper htop).elim

end Finite

/-
Proof architecture used above:

For a longest fixed-start path p of length k in a k-regular graph, the
terminal vertex is adjacent to all other vertices of p. Splitting p at
an edge a--b, add a--terminal and reverse the suffix to expose b without
changing the prescribed start. Every vertex except the start therefore
becomes a terminal vertex of another longest path. Applying the lemma
above saturates its k neighbours inside the support; this forces the
start's k neighbours there too. Connectedness then makes the graph K_(k+1),
contradicting the noncomplete hypothesis.
-/

end GillibertFairTraversal.FixedStartHeavyPath

#print axioms GillibertFairTraversal.FixedStartHeavyPath.exists_long_path_from_regular_connected_noncomplete
#print axioms GillibertFairTraversal.FixedStartHeavyPath.terminalRotation_isPath
