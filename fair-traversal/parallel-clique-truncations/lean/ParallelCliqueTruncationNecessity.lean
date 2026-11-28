import ParallelCliqueTruncationBasics

namespace GillibertFairTraversal
open SimpleGraph

def parallelExternalMatching {V : Type} (H : SimpleGraph V) (m : ℕ) :
    SimpleGraph (ParallelPort H m) where
  Adj a b := b=parallelMate H m a
  symm := ⟨by
    intro a b h
    rw [h,parallelMate_mate]⟩
  loopless := ⟨by
    intro a h
    exact parallelMate_fst_ne H m a (congrArg (fun b => b.1.fst) h).symm⟩

instance parallelExternalMatchingAdjDecidable {V : Type} [DecidableEq V]
    (H : SimpleGraph V) (m : ℕ) : DecidableRel (parallelExternalMatching H m).Adj :=
  fun a b => inferInstanceAs (Decidable (b=parallelMate H m a))

theorem parallelExternalMatching_degree
    {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (m : ℕ) (a : ParallelPort H m) :
    (parallelExternalMatching H m).degree a=1 := by
  classical
  have hs : (parallelExternalMatching H m).neighborFinset a={parallelMate H m a} := by
    ext b
    rw [SimpleGraph.mem_neighborFinset,Finset.mem_singleton]
    rfl
  rw [← SimpleGraph.card_neighborFinset_eq_degree,hs,Finset.card_singleton]

theorem parallelCliqueTruncation_projection {V : Type} (H : SimpleGraph V) (m : ℕ)
    {a b : ParallelPort H m} (h : (parallelCliqueTruncation H m).Adj a b) :
    a.1.fst=b.1.fst ∨ H.Adj a.1.fst b.1.fst := by
  rcases h with h | h
  · exact Or.inl h.1
  · subst b
    exact Or.inr a.1.adj

theorem parallelCliqueTruncation_card_edges
    {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (m r : ℕ) (hreg : ∀ v,H.degree v=r) :
    (parallelCliqueTruncation H m).edgeFinset.card=(r*m)*
      ((parallelCliqueTruncation H m).edgeFinset.filter
        fun e => crossesBlocks (fun a : ParallelPort H m => a.1.fst) e).card := by
  classical
  have hext : ((parallelCliqueTruncation H m).edgeFinset.filter
      fun e => crossesBlocks (fun a : ParallelPort H m => a.1.fst) e)=
        (parallelExternalMatching H m).edgeFinset := by
    ext e
    refine Sym2.ind (fun a b => ?_) e
    simp only [Finset.mem_filter,SimpleGraph.mem_edgeFinset]
    change (((a.1.fst=b.1.fst ∧ a≠b) ∨ b=parallelMate H m a) ∧
      ¬a.1.fst=b.1.fst) ↔ b=parallelMate H m a
    constructor
    · rintro ⟨h,hn⟩
      rcases h with ⟨he,_⟩ | he
      · exact (hn he).elim
      · exact he
    · intro h
      refine ⟨Or.inr h,?_⟩
      subst b
      exact a.1.fst_ne_snd
  rw [hext]
  have ht := (parallelCliqueTruncation H m).sum_degrees_eq_twice_card_edges
  simp only [parallelCliqueTruncation_degree H m r hreg,Finset.sum_const,
    Finset.card_univ,smul_eq_mul] at ht
  have hm := (parallelExternalMatching H m).sum_degrees_eq_twice_card_edges
  simp only [parallelExternalMatching_degree,Finset.sum_const,Finset.card_univ,
    smul_eq_mul,Nat.mul_one] at hm
  rw [hm] at ht
  nlinarith

theorem parallelCliqueTruncation_fst_surjective
    {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (m r : ℕ) (hm : 0 < m) (hr : 0 < r)
    (hreg : ∀ v,H.degree v=r) :
    Function.Surjective (fun a : ParallelPort H m => a.1.fst) := by
  intro v
  obtain ⟨a,ha⟩ := cliqueTruncation_fst_surjective H r hr hreg v
  exact ⟨(a,⟨0,hm⟩),ha⟩

theorem fair_parallelCliqueTruncation_implies_hasHamiltonianPath
    {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (m r : ℕ) (hm : 0 < m) (hr : 0 < r)
    (hreg : ∀ v,H.degree v=r) (hfair : Fair (parallelCliqueTruncation H m)) :
    ∃ a b : V,∃ p : H.Walk a b,p.IsHamiltonian := by
  classical
  apply fair_projection_hasHamiltonianPath (parallelCliqueTruncation H m) H
    (fun a : ParallelPort H m => a.1.fst)
    (parallelCliqueTruncation_fst_surjective H m r hm hr hreg)
    (fun h => parallelCliqueTruncation_projection H m h)
    (r*m) (parallelPort_card H m r hreg)
    (parallelCliqueTruncation_card_edges H m r hreg)
  exact hfair

#print axioms parallelExternalMatching_degree
#print axioms parallelCliqueTruncation_card_edges
#print axioms parallelCliqueTruncation_fst_surjective
#print axioms fair_parallelCliqueTruncation_implies_hasHamiltonianPath
end GillibertFairTraversal
