import RegularLayerSeedLifting

/-!
Finite-chain induction locally certified with Lean 4.33.1; see paired check log.
The one-step lifting modules are frozen for independent parent review.
This is the next required step toward the full invariant local gain.
-/

namespace GillibertFairTraversal.RegularLayerChain

open SimpleGraph CompleteHeavyPath RegularLayerExtension RegularLayerLifting

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Count an arbitrary regular layer's edges in a walk of any supergraph. -/
def layerCount (H : SimpleGraph V) [DecidableRel H.Adj]
    {K : SimpleGraph V} {a b : V} (p : K.Walk a b) : ℕ :=
  (p.edges.filter fun e => e ∈ H.edgeSet).length

omit [Fintype V] [DecidableEq V] in
theorem layerCount_mapLe (H : SimpleGraph V) [DecidableRel H.Adj]
    {K L : SimpleGraph V} (hKL : K ≤ L) {a b : V} (p : K.Walk a b) :
    layerCount H (p.mapLe hKL) = layerCount H p := by
  simp only [layerCount, Walk.edges_mapLe_eq_edges]

omit [Fintype V] [DecidableEq V] in
/-- Actual subwalk preservation preserves every earlier layer count. -/
theorem layerCount_le_of_subwalk (H : SimpleGraph V) [DecidableRel H.Adj]
    {K : SimpleGraph V} {a b u v : V} {p : K.Walk a b} {q : K.Walk u v}
    (h : p.IsSubwalk q) : layerCount H p ≤ layerCount H q := by
  exact (h.edges_isInfix.sublist.filter (fun e => decide (e ∈ H.edgeSet))).length_le

/-- The finite chain is lifted at the SEED stage, never by feeding a completed
HP with arbitrary outside-layer edges into the next lifting step. -/
theorem exists_regular_chain_seed (n : ℕ) (u₀ : V) :
    ∀ (Gs : ℕ → SimpleGraph V) (degrees : ℕ → ℕ)
      [_hdec : ∀ i, DecidableRel (Gs i).Adj],
      (∀ i ≤ n, ∀ v, (Gs i).degree v = degrees i) →
      (∀ i ≤ n, 1 ≤ degrees i) →
      (∀ i < n, Gs i ≤ Gs (i + 1)) →
      (∀ i < n, degrees i < degrees (i + 1)) →
      ∃ (a b : V) (p : (Gs n).Walk a b), p.IsPath ∧
        ∀ i < n, degrees i + 1 ≤ layerCount (Gs i) p := by
  induction n with
  | zero =>
      intro Gs degrees hdec hreg hpos hinc hstrict
      refine ⟨u₀, u₀, Walk.nil, Walk.IsPath.nil, ?_⟩
      intro i hi
      omega
  | succ n ih =>
      intro Gs degrees hdec hreg hpos hinc hstrict
      obtain ⟨a, b, p, hp, hcounts⟩ := ih Gs degrees
        (fun i hi => hreg i (by omega))
        (fun i hi => hpos i (by omega))
        (fun i hi => hinc i (by omega))
        (fun i hi => hstrict i (by omega))
      obtain ⟨u, v, r, hr, hsub, hnew⟩ := exists_lifted_seed (Gs n) (Gs (n + 1))
        (hreg n (by omega)) (hreg (n + 1) (by omega))
        (hpos n (by omega)) (hstrict n (by omega)) (hinc n (by omega)) p hp
      refine ⟨u, v, r, hr, ?_⟩
      intro i hi
      by_cases hin : i = n
      · subst i
        exact hnew
      · have hi' : i < n := by omega
        have hle := layerCount_le_of_subwalk (Gs i) hsub
        rw [layerCount_mapLe] at hle
        exact (hcounts i hi').trans hle

/-- Complete the final seed only after all regular-layer surpluses are acquired. -/
theorem exists_hamiltonian_chain_surplus
    (n : ℕ) (u₀ : V) (Gs : ℕ → SimpleGraph V) (degrees : ℕ → ℕ)
    [hdec : ∀ i, DecidableRel (Gs i).Adj]
    (hreg : ∀ i ≤ n, ∀ v, (Gs i).degree v = degrees i)
    (hpos : ∀ i ≤ n, 1 ≤ degrees i)
    (hinc : ∀ i < n, Gs i ≤ Gs (i + 1))
    (hstrict : ∀ i < n, degrees i < degrees (i + 1))
    (htop : Gs n = ⊤) :
    ∃ (a b : V) (p : (⊤ : SimpleGraph V).Walk a b), p.IsHamiltonian ∧
      ∀ i < n, degrees i + 1 ≤ layerCount (Gs i) p := by
  obtain ⟨a, b, p, hp, hcounts⟩ :=
    exists_regular_chain_seed n u₀ Gs degrees hreg hpos hinc hstrict
  have hGtop : Gs n ≤ (⊤ : SimpleGraph V) := htop.le
  let q := p.mapLe hGtop
  have hq : q.IsPath := by
    apply Walk.IsPath.mk'
    simpa only [q, Walk.support_mapLe_eq_support] using hp.support_nodup
  obtain ⟨u, v, r, hr, hsub, _⟩ :=
    complete_extension_preserving_seed (⊤ : SimpleGraph V) q hq
  refine ⟨u, v, r, hr, ?_⟩
  intro i hi
  have hle := layerCount_le_of_subwalk (Gs i) hsub
  simp only [q, layerCount_mapLe] at hle
  exact (hcounts i hi).trans hle

end GillibertFairTraversal.RegularLayerChain

#print axioms GillibertFairTraversal.RegularLayerChain.exists_hamiltonian_chain_surplus
