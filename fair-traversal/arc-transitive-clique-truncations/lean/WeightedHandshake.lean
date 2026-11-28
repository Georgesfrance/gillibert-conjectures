import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! SOURCE ONLY until checked. Weighted degree-sum formula, with each
actual undirected edge counted by its two genuine oriented darts. -/

namespace GillibertFairTraversal
open SimpleGraph

theorem weighted_handshake
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) :
    (∑ v : V, ∑ n : G.neighborSet v, w s(v,n.val)) =
      2 * (∑ e : G.edgeSet, w e.val) := by
  classical
  let E : G.Dart ≃ (Σ v : V, G.neighborSet v) :=
    { toFun := fun d => ⟨d.fst,⟨d.snd,d.adj⟩⟩
      invFun := fun s => ⟨(s.1,s.2.val),s.2.property⟩
      left_inv := by intro d; cases d; rfl
      right_inv := by intro s; rcases s with ⟨v,⟨u,hu⟩⟩; rfl }
  have hD : (∑ d : G.Dart, w d.edge) = ∑ v : V, ∑ n : G.neighborSet v, w s(v,n.val) := by
    calc
      _ = ∑ s : (Σ v : V, G.neighborSet v), w s(s.1,s.2.val) := by
        apply Fintype.sum_equiv E
        intro d
        rfl
      _ = _ := Fintype.sum_sigma _
  have hmap : ∀ d ∈ (Finset.univ : Finset G.Dart), d.edge ∈ G.edgeFinset := by
    intro d _
    simpa only [SimpleGraph.mem_edgeFinset] using d.edge_mem
  have hf := Finset.sum_fiberwise_of_maps_to'
    (s := (Finset.univ : Finset G.Dart)) (t := G.edgeFinset) (g := Dart.edge) hmap w
  have hsub : (∑ e ∈ G.edgeFinset, w e) = ∑ e : G.edgeSet, w e.val :=
    Finset.sum_subtype G.edgeFinset (fun e => by simp only [SimpleGraph.mem_edgeFinset]) w
  have hE : (∑ d : G.Dart, w d.edge) = 2 * (∑ e : G.edgeSet, w e.val) := by
    calc
      _ = ∑ e ∈ G.edgeFinset, ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.edge = e), w e := hf.symm
      _ = ∑ e ∈ G.edgeFinset, 2 * w e := by
        apply Finset.sum_congr rfl
        intro e he
        rw [Finset.sum_const, G.dart_edge_fiber_card e (by simpa only [SimpleGraph.mem_edgeFinset] using he)]
        simp [nsmul_eq_mul]
      _ = 2 * (∑ e ∈ G.edgeFinset, w e) := by rw [Finset.mul_sum]
      _ = _ := by rw [hsub]
  exact hD.symm.trans hE

#print axioms weighted_handshake
end GillibertFairTraversal
