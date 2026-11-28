import FiniteWeightLevels
import RegularLayerWeightedGain

/-!
Locally certified intrinsic general invariant free-end gain.
See the paired clean Lean 4.33.1 check log. Published dependencies remain frozen.
The final statement uses all pairs of actual edge weights rather than a
chosen max'/min' expression; taking maximizing/minimizing edges gives range.
-/

namespace GillibertFairTraversal.IntrinsicInvariantGain

open SimpleGraph TwoValueFreeGain IntrinsicTwoValueGain InvariantThresholds
open FiniteWeightLevels RegularLayerWeightedGain

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem sum_indicator_eq_degree (H : SimpleGraph V) [DecidableRel H.Adj] (u : V) :
    (∑ v ∈ Finset.univ.erase u, if H.Adj u v then (1 : ℝ) else 0) =
      (H.degree u : ℝ) := by
  classical
  have hf : (Finset.univ.erase u).filter (fun v => H.Adj u v) = H.neighborFinset u := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
      and_true, SimpleGraph.mem_neighborFinset]
    exact ⟨fun h => h.2, fun h => ⟨h.ne.symm, h⟩⟩
  rw [← Finset.sum_filter, hf]
  simp

/-- The same intrinsic decomposition identifies the actual common row sum. -/
theorem rowWeight_eq_regular_layers
    (n : ℕ) (Gs : ℕ → SimpleGraph V) [hdec : ∀ i, DecidableRel (Gs i).Adj]
    (c : ℕ → ℝ) (lo : ℝ) (w : Sym2 V → ℝ)
    (hrep : ∀ a b, a ≠ b → w s(a,b) = lo +
      ∑ i ∈ Finset.range n, c i * (if (Gs i).Adj a b then 1 else 0)) (u : V) :
    rowWeight w u = lo * ((Fintype.card V - 1 : ℕ) : ℝ) +
      ∑ i ∈ Finset.range n, c i * ((Gs i).degree u : ℝ) := by
  classical
  have hr : ∀ v ∈ Finset.univ.erase u,
      w s(u,v) = lo + ∑ i ∈ Finset.range n,
        c i * (if (Gs i).Adj u v then 1 else 0) := by
    intro v hv
    exact hrep u v (Finset.mem_erase.mp hv).1.symm
  unfold rowWeight
  rw [Finset.sum_congr rfl hr, Finset.sum_add_distrib, Finset.sum_comm]
  simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u),
    Finset.card_univ, nsmul_eq_mul]
  rw [mul_comm lo]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.mul_sum, sum_indicator_eq_degree]

def completeIso (e : V ≃ V) : (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph V) where
  toEquiv := e
  map_rel_iff' := by
    intro a b
    change e a ≠ e b ↔ a ≠ b
    exact e.injective.ne_iff

omit [Fintype V] [DecidableEq V] in
theorem walkWeight_map_equiv
    (w : Sym2 V → ℝ) (e : V ≃ V)
    (he : ∀ a b, a ≠ b → w s(e a,e b) = w s(a,b))
    {a b : V} (p : (⊤ : SimpleGraph V).Walk a b) :
    walkWeight w (p.map (completeIso e).toHom) = walkWeight w p := by
  induction p with
  | nil => simp [walkWeight]
  | @cons a b z hab p ih =>
      simp only [Walk.map_cons, walkWeight_cons]
      change w s(e a,e b) + walkWeight w (p.map (completeIso e).toHom) =
        w s(a,b) + walkWeight w p
      rw [he a b hab, ih]

omit [Fintype V] [DecidableEq V] in
theorem walkWeight_copy (w : Sym2 V → ℝ) {a b a' b' : V}
    (p : (⊤ : SimpleGraph V).Walk a b) (ha : a = a') (hb : b = b') :
    walkWeight w (p.copy ha hb) = walkWeight w p := by
  cases ha
  cases hb
  rfl

omit [Fintype V] in
theorem hamiltonian_copy {a b a' b' : V}
    (p : (⊤ : SimpleGraph V).Walk a b) (hp : p.IsHamiltonian)
    (ha : a = a') (hb : b = b') : (p.copy ha hb).IsHamiltonian := by
  cases ha
  cases hb
  exact hp

/-- Intrinsic local weighted gain from every prescribed port. No threshold
graphs, regular degrees, sorted values, or layer coefficients are inputs.
The bound holds simultaneously for EVERY ordered pair of actual edge weights. -/
theorem exists_invariant_hamiltonian_free_gain [Nontrivial V]
    (w : Sym2 V → ℝ) (htrans : WeightTransitive w) (u : V) :
    ∃ (v : V) (p : (⊤ : SimpleGraph V).Walk u v), p.IsHamiltonian ∧
      ∀ a b c d, a ≠ b → c ≠ d →
        rowWeight w u + (w s(a,b) - w s(c,d)) ≤ walkWeight w p := by
  classical
  obtain ⟨u', huu'⟩ := exists_ne u
  obtain ⟨L⟩ := exists_descending_values w u u' huu'.symm
  let Gs := L.graph
  let degrees := fun i => (L.graph i).degree u
  have hreg : ∀ i ≤ L.n, ∀ v, (Gs i).degree v = degrees i := by
    intro i hi v
    exact L.graph_regular htrans u i v
  have hpos : ∀ i ≤ L.n, 1 ≤ degrees i := by
    intro i hi
    exact L.graph_degree_pos htrans u i hi
  have hinc : ∀ i < L.n, Gs i ≤ Gs (i + 1) := by
    intro i hi
    exact L.graph_mono i hi
  have hstrict : ∀ i < L.n, degrees i < degrees (i + 1) := by
    intro i hi
    exact L.graph_degree_strict htrans u i hi
  have hcoeff : ∀ i < L.n, 0 ≤ L.increment i :=
    fun i hi => (L.increment_pos i hi).le
  have hrep := L.weight_representation
  obtain ⟨a₀, b₀, q, hq, hgain⟩ := exists_weighted_hamiltonian_regular_layer_gain
    L.n u Gs degrees hreg hpos hinc hstrict L.graph_top L.increment hcoeff
    (L.value L.n) w hrep
  have hrow := rowWeight_eq_regular_layers L.n Gs L.increment (L.value L.n) w hrep u
  change rowWeight w u = L.value L.n * ((Fintype.card V - 1 : ℕ) : ℝ) +
    ∑ i ∈ Finset.range L.n, L.increment i * (degrees i : ℝ) at hrow
  rw [← hrow, L.sum_increments] at hgain
  obtain ⟨e, hea, he⟩ := htrans a₀ u
  let p : (⊤ : SimpleGraph V).Walk u (e b₀) :=
    (q.map (completeIso e).toHom).copy hea rfl
  have hp : p.IsHamiltonian := by
    have hm : (q.map (completeIso e).toHom).IsHamiltonian :=
      hq.map (completeIso e).toHom e.bijective
    exact hamiltonian_copy (q.map (completeIso e).toHom) hm hea rfl
  have hweight : walkWeight w p = walkWeight w q := by
    exact (walkWeight_copy w (q.map (completeIso e).toHom) hea rfl).trans
      (walkWeight_map_equiv w e he q)
  refine ⟨e b₀, p, hp, ?_⟩
  intro a b c d hab hcd
  obtain ⟨i, hi, hwi⟩ := L.covers a b hab
  obtain ⟨j, hj, hwj⟩ := L.covers c d hcd
  have hmax : w s(a,b) ≤ L.value 0 := by
    rw [hwi]
    by_cases hz : i = 0
    · subst i
      exact le_rfl
    · exact (L.strict 0 i (by omega) hi).le
  have hmin : L.value L.n ≤ w s(c,d) := by
    rw [hwj]
    by_cases hz : j = L.n
    · subst j
      exact le_rfl
    · exact (L.strict j L.n (by omega) le_rfl).le
  rw [hweight]
  linarith

end GillibertFairTraversal.IntrinsicInvariantGain

#print axioms GillibertFairTraversal.IntrinsicInvariantGain.exists_invariant_hamiltonian_free_gain
