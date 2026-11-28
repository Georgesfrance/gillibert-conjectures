import TriangleTruncationInstantiation
import TriangleBlockProjection

namespace GillibertFairTraversal
open SimpleGraph

/-- For every finite simple cubic base graph, a Hamiltonian path in its
clique truncation yields a genuine Hamiltonian path in the base graph.
No vertex transitivity or Fair hypothesis is assumed. -/
theorem traceable_cubic_cliqueTruncation_implies_hasHamiltonianPath
    {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hreg : ∀ v : V, H.degree v = 3)
    (htrace : ∃ a b : H.Dart, ∃ p : (cliqueTruncation H).Walk a b,
      p.IsHamiltonian) :
    ∃ a b : V, ∃ p : H.Walk a b, p.IsHamiltonian := by
  classical
  obtain ⟨a,b,p,hp,hinterval⟩ :=
    TriangleTraceability.traceable_cubic_truncation_has_interval_path H hreg htrace
  let f : H.Dart → V := fun a => a.fst
  have hmap : ∀ {a b : H.Dart}, (cliqueTruncation H).Adj a b →
      f a = f b ∨ H.Adj (f a) (f b) := fun h => cliqueTruncation_projection H h
  have hsurj : Function.Surjective f := cliqueTruncation_fst_surjective H 3 (by decide) hreg
  exact ⟨f a,f b,projectedWalk f hmap p,
    TriangleTraceability.projectedWalk_isHamiltonian_of_intervals
      f hsurj hmap p hp hinterval⟩

/-- The normalization also supplies a Hamiltonian path using exactly N-1
external matching edges, where N is the order of the cubic base graph. -/
theorem traceable_cubic_cliqueTruncation_has_minimal_transition_path
    {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hreg : ∀ v : V, H.degree v = 3)
    (htrace : ∃ a b : H.Dart, ∃ p : (cliqueTruncation H).Walk a b,
      p.IsHamiltonian) :
    ∃ a b : H.Dart, ∃ p : (cliqueTruncation H).Walk a b,
      p.IsHamiltonian ∧ blockTransitions (fun a : H.Dart => a.fst) p = Fintype.card V - 1 := by
  classical
  obtain ⟨a,b,p,hp,hinterval⟩ :=
    TriangleTraceability.traceable_cubic_truncation_has_interval_path H hreg htrace
  let f : H.Dart → V := fun a => a.fst
  have hmap : ∀ {a b : H.Dart}, (cliqueTruncation H).Adj a b →
      f a = f b ∨ H.Adj (f a) (f b) := fun h => cliqueTruncation_projection H h
  have hsurj : Function.Surjective f := cliqueTruncation_fst_surjective H 3 (by decide) hreg
  have hprojected := TriangleTraceability.projectedWalk_isHamiltonian_of_intervals
    f hsurj hmap p hp hinterval
  refine ⟨a,b,p,hp,?_⟩
  exact (projectedWalk_length f hmap p).symm.trans hprojected.length_eq

#print axioms traceable_cubic_cliqueTruncation_implies_hasHamiltonianPath
#print axioms traceable_cubic_cliqueTruncation_has_minimal_transition_path
end GillibertFairTraversal
