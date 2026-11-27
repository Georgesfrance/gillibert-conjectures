import TruncationReduction
import TriangleTraceabilityRotation
import TriangleBlockIntervals

namespace GillibertFairTraversal.TriangleTraceability
open SimpleGraph Finset
variable {V : Type} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj]

theorem cubic_dart_fiber_card (hreg : ∀ v, H.degree v = 3) (v : V) :
    (Finset.univ.filter fun a : H.Dart => a.fst = v).card = 3 := by
  classical
  calc
    _ = Fintype.card {a : H.Dart // a.fst = v} := by
      simp [Fintype.card_subtype]
    _ = Fintype.card (H.neighborSet v) := Fintype.card_congr (dartFiberEquiv H v)
    _ = H.degree v := SimpleGraph.card_neighborSet_eq_degree H v
    _ = 3 := hreg v

theorem cubic_dart_other (hreg : ∀ v, H.degree v = 3) (a : H.Dart) :
    ∃ u : H.Dart, u ≠ a ∧ u.fst = a.fst := by
  classical
  let T := Finset.univ.filter fun u : H.Dart => u.fst = a.fst
  have ht : T.card = 3 := cubic_dart_fiber_card H hreg a.fst
  by_contra h
  have hsub : T ⊆ {a} := by
    intro u hu
    simp only [Finset.mem_singleton]
    by_contra hne
    exact h ⟨u,hne,(Finset.mem_filter.mp hu).2⟩
  have hc := Finset.card_le_card hsub
  simp only [Finset.card_singleton] at hc
  omega

theorem truncation_unique_external_neighbor (a x y : H.Dart)
    (hx : (cliqueTruncation H).Adj a x) (hy : (cliqueTruncation H).Adj a y)
    (hax : a.fst ≠ x.fst) (hay : a.fst ≠ y.fst) : x = y := by
  have heqx : x = a.symm := by
    rcases hx with ⟨h,_⟩ | h
    · exact (hax h).elim
    · exact h
  have heqy : y = a.symm := by
    rcases hy with ⟨h,_⟩ | h
    · exact (hay h).elim
    · exact h
  exact heqx.trans heqy.symm

theorem cubic_path_fiber_indices_le_three (hreg : ∀ v, H.degree v = 3)
    {a b : H.Dart} (p : (cliqueTruncation H).Walk a b) (hp : p.IsHamiltonian)
    (v : V) :
    ((Finset.range (p.length+1)).filter fun i => (p.getVert i).fst = v).card ≤ 3 := by
  classical
  let S := (Finset.range (p.length+1)).filter fun i => (p.getVert i).fst = v
  let T := Finset.univ.filter fun a : H.Dart => a.fst = v
  have hinj : Set.InjOn p.getVert S := by
    intro i hi j hj heq
    have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    exact hp.isPath.getVert_injOn (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) heq
  have hsub : S.image p.getVert ⊆ T := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (Finset.mem_filter.mp hi).2
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at hc
  exact hc.trans_eq (cubic_dart_fiber_card H hreg v)

theorem cubic_hamiltonian_length_pos (hreg : ∀ v, H.degree v = 3)
    {a b : H.Dart} (p : (cliqueTruncation H).Walk a b) (hp : p.IsHamiltonian) :
    0 < p.length := by
  classical
  have hc := Finset.card_le_card (Finset.filter_subset
    (fun u : H.Dart => u.fst = a.fst) Finset.univ)
  rw [cubic_dart_fiber_card H hreg a.fst, Finset.card_univ] at hc
  have hl := hp.length_eq
  omega

#print axioms cubic_path_fiber_indices_le_three
#print axioms cubic_hamiltonian_length_pos

/-- Every traceable cubic clique truncation has an actual Hamiltonian path
which visits each triangle in one contiguous interval. -/
theorem traceable_cubic_truncation_has_interval_path
    (hreg : ∀ v, H.degree v = 3)
    (hex : ∃ a b : H.Dart, ∃ p : (cliqueTruncation H).Walk a b, p.IsHamiltonian) :
    ∃ a b : H.Dart, ∃ p : (cliqueTruncation H).Walk a b,
      p.IsHamiltonian ∧ ∀ i j k : ℕ, i ≤ j → j ≤ k → k ≤ p.length →
        (p.getVert i).fst = (p.getVert k).fst →
        (p.getVert j).fst = (p.getVert i).fst := by
  classical
  obtain ⟨a,b,p,hp,hmin⟩ := exists_crossingCount_minimal (fun a : H.Dart => a.fst) hex
  refine ⟨a,b,p,hp,?_⟩
  have hlen := cubic_hamiltonian_length_pos H hreg p hp
  have hn := minimal_indices_have_block_neighbor (fun a : H.Dart => a.fst)
    (fun x y heq hne => Or.inl ⟨heq,hne⟩)
    (truncation_unique_external_neighbor H) (cubic_dart_other H hreg) p hp hmin hlen
  intro i j k hij hjk hk heq
  apply triangle_colour_interval (fun t => (p.getVert t).fst) (p.length+1)
    (cubic_path_fiber_indices_le_three H hreg p hp) ?_ i j k hij hjk (by omega) heq
  intro t ht
  rcases hn t (by omega) with h | h
  · exact Or.inl h
  · exact Or.inr ⟨by omega,h.2⟩

#print axioms traceable_cubic_truncation_has_interval_path
end GillibertFairTraversal.TriangleTraceability
