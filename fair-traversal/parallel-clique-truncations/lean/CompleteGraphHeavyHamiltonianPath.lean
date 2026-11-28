import FixedStartRegularHeavyPath
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
Locally certified with Lean 4.33.1; see complete-heavy-hamiltonian-check.log.
The frozen fixed-start regular-path module is imported without modification.
-/

namespace GillibertFairTraversal.CompleteHeavyPath

open SimpleGraph FixedStartHeavyPath

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Number of heavy graph edges in an actual complete-graph walk. -/
def heavyCount {u v : V} (p : (⊤ : SimpleGraph V).Walk u v) : ℕ :=
  (p.edges.filter fun e => e ∈ G.edgeSet).length

omit [Fintype V] [DecidableEq V] in
theorem heavyCount_append {u v w : V}
    (p : (⊤ : SimpleGraph V).Walk u v) (q : (⊤ : SimpleGraph V).Walk v w) :
    heavyCount G (p.append q) = heavyCount G p + heavyCount G q := by
  simp [heavyCount, Walk.edges_append, List.filter_append]

omit [Fintype V] [DecidableEq V] in
theorem heavyCount_concat_le {u v w : V}
    (p : (⊤ : SimpleGraph V).Walk u v) (h : (⊤ : SimpleGraph V).Adj v w) :
    heavyCount G p ≤ heavyCount G (p.concat h) := by
  simp [heavyCount, Walk.edges_concat, List.filter_append]

omit [Fintype V] [DecidableEq V] in
theorem heavyCount_concat_heavy {u v w : V}
    (p : (⊤ : SimpleGraph V).Walk u v) (h : (⊤ : SimpleGraph V).Adj v w)
    (hG : G.Adj v w) :
    heavyCount G (p.concat h) = heavyCount G p + 1 := by
  simp [heavyCount, Walk.edges_concat, List.filter_append, hG]

omit [Fintype V] [DecidableEq V] in
theorem heavyCount_mapLe {u v : V} (p : G.Walk u v) :
    heavyCount G (p.mapLe le_top) = p.length := by
  rw [heavyCount, Walk.edges_mapLe_eq_edges,
    List.filter_eq_self.mpr (fun e he => by simpa using p.edges_subset_edgeSet he),
    Walk.length_edges]

/-- Any heavy-count lower bound already attained by a simple complete-graph
path from u is also attained by a genuine Hamiltonian path from u. -/
theorem extend_heavy_seed {u z : V} (p : (⊤ : SimpleGraph V).Walk u z)
    (hp : p.IsPath) {m : ℕ} (hm : m ≤ heavyCount G p) :
    ∃ (v : V) (q : (⊤ : SimpleGraph V).Walk u v),
      q.IsHamiltonian ∧ m ≤ heavyCount G q := by
  classical
  let K : SimpleGraph V := ⊤
  let s : Set ℕ := {n | ∃ (v : V) (q : K.Walk u v),
    q.IsPath ∧ m ≤ heavyCount G q ∧ q.length = n}
  have hs : s.Finite := Set.Finite.subset (Set.finite_le_nat K.edgeFinset.card)
    fun n ⟨_, _, hq, _, hn⟩ ↦ hn ▸ hq.isTrail.length_le_card_edgeFinset
  obtain ⟨_, ⟨⟨v, q, hq, hcount, _⟩, hmax⟩⟩ :=
    hs.exists_maximal ⟨p.length, ⟨z, p, hp, hm, rfl⟩⟩
  have hfull : ∀ w, w ∈ q.support := by
    intro w
    by_contra hw
    have hvw : v ≠ w := by
      intro he
      exact hw (he ▸ q.end_mem_support)
    have hadj : K.Adj v w := hvw
    have hqp := hq.concat hw hadj
    have hqc : m ≤ heavyCount G (q.concat hadj) :=
      hcount.trans (heavyCount_concat_le G q hadj)
    have hle := hmax ⟨w, q.concat hadj, hqp, hqc, rfl⟩
    simp only [Walk.length_concat] at hle
    omega
  exact ⟨v, q, hq.isHamiltonian_of_mem hfull, hcount⟩

/-- A proper nonzero regular heavy graph admits a genuine Hamiltonian path
of the complete graph from any prescribed port, with at least k+1 heavy edges. -/
theorem regular_heavy_hamiltonian_from {k : ℕ}
    (hreg : ∀ v, G.degree v = k) (hk : 1 ≤ k)
    (hproper : k + 1 < Fintype.card V) (u : V) :
    ∃ (v : V) (p : (⊤ : SimpleGraph V).Walk u v),
      p.IsHamiltonian ∧ k + 1 ≤ heavyCount G p := by
  classical
  obtain ⟨z, p, hp⟩ := exists_fixedStartLongest G u
  have hmap : (p.mapLe (show G ≤ ⊤ from le_top)).IsPath := by
    apply Walk.IsPath.mk'
    simpa only [Walk.support_mapLe_eq_support] using hp.1.support_nodup
  by_cases hlong : k + 1 ≤ p.length
  · apply extend_heavy_seed G (p.mapLe le_top) hmap
    simpa only [heavyCount_mapLe] using hlong
  have hlen : p.length = k := by
    have hdeg := endpoint_degree_le_length G hp
    rw [hreg] at hdeg
    omega
  obtain ⟨_, hclosed⟩ := equality_case_support_clique_closed G hreg hp hlen
  have hex : ∃ w, w ∉ p.support := by
    by_contra hnone
    have hfull : ∀ w, w ∈ p.support := by
      intro w
      by_contra hw
      exact hnone ⟨w, hw⟩
    have hcard := (hp.1.isHamiltonian_of_mem hfull).length_eq
    omega
  obtain ⟨w, hw⟩ := hex
  have hwdeg : 0 < G.degree w := by rw [hreg]; omega
  obtain ⟨x, hwx⟩ := (G.degree_pos_iff_exists_adj w).mp hwdeg
  have hx : x ∉ p.support := by
    intro hx
    exact hw (hclosed x hx w hwx.symm)
  have hzw : (⊤ : SimpleGraph V).Adj z w := by
    exact fun he => hw (he ▸ p.end_mem_support)
  have hwxTop : (⊤ : SimpleGraph V).Adj w x := hwx.ne
  let seed := ((p.mapLe (show G ≤ ⊤ from le_top)).concat hzw).concat hwxTop
  have hfirst : ((p.mapLe (show G ≤ ⊤ from le_top)).concat hzw).IsPath :=
    hmap.concat (by simpa only [Walk.support_mapLe_eq_support] using hw) hzw
  have hseed : seed.IsPath := by
    apply hfirst.concat _ hwxTop
    simp only [Walk.support_concat, List.mem_append, List.mem_singleton,
      Walk.support_mapLe_eq_support, not_or]
    exact ⟨hx, hwx.ne.symm⟩
  have hcount : k + 1 ≤ heavyCount G seed := by
    rw [show heavyCount G seed =
      heavyCount G ((p.mapLe (show G ≤ ⊤ from le_top)).concat hzw) + 1 from
        heavyCount_concat_heavy G _ hwxTop hwx]
    have hle := heavyCount_concat_le G (p.mapLe (show G ≤ ⊤ from le_top)) hzw
    rw [heavyCount_mapLe, hlen] at hle
    omega
  exact extend_heavy_seed G seed hseed hcount

end GillibertFairTraversal.CompleteHeavyPath

#print axioms GillibertFairTraversal.CompleteHeavyPath.regular_heavy_hamiltonian_from
#print axioms GillibertFairTraversal.CompleteHeavyPath.extend_heavy_seed
