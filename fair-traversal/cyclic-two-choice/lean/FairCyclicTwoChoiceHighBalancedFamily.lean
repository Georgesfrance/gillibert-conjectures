import FairCyclicTwoChoiceHighProfiles
import FairFiniteBranchCountBounds
import FairFiniteOrthantBalancedCounts
import Mathlib.Tactic.Choose
import Mathlib.Data.Fintype.BigOperators

/-! SOURCE ONLY. Select actual HIGH walks for every sign and branch,
then mix their derived rim differences. No paths or profiles are inputs. -/
namespace GillibertFairTraversal.CyclicTwoChoice
open SimpleGraph
open scoped BigOperators

theorem exists_high_balanced_finite_family
    (c mu : ℕ) [NeZero c] [NeZero mu]
    (hc : 3 ≤ c) (hmu : 2 ≤ mu)
    (alpha beta : ZMod c → ZMod mu)
    (hunits : ∀ v, IsUnit (beta v-alpha v)) :
    ∃ (I : Type) (hI : Fintype I)
      (a b : I → Vertex c mu)
      (P : ∀ i, (graph c mu alpha beta).Walk (a i) (b i))
      (w : I → ℕ) (D : ℕ),
      letI := hI
      0 < D ∧ (∀ i, (P i).IsHamiltonian) ∧
      (∑ i : I, w i) = D*c ∧
      (∀ v, (∑ i : I, w i *
        (walkSeedEdges (graph c mu alpha beta) (P i) ∩
          edgeClass c mu alpha beta (v,0)).card) = D*c*mu) ∧
      (∀ v, (∑ i : I, w i *
        (walkSeedEdges (graph c mu alpha beta) (P i) ∩
          edgeClass c mu alpha beta (v,1)).card) =
        ∑ i : I, w i *
          (walkSeedEdges (graph c mu alpha beta) (P i) ∩
            edgeClass c mu alpha beta (v,2)).card) ∧
      (∀ v, (∑ i : I, w i *
        (walkSeedEdges (graph c mu alpha beta) (P i) ∩
          edgeClass c mu alpha beta (v,1)).card) +
        (∑ i : I, w i *
          (walkSeedEdges (graph c mu alpha beta) (P i) ∩
            edgeClass c mu alpha beta (v,2)).card) = D*(c*mu-1)) := by
  classical
  have hex (s : ZMod c → Bool) (j : ZMod c) :=
    exists_actual_high_with_profiles c mu hc hmu alpha beta s j hunits
  choose a b P hP hM hR hS using hex
  let C (s : ZMod c → Bool) (j v : ZMod c) (k : Fin 3) : ℕ :=
    (walkSeedEdges (graph c mu alpha beta) (P s j) ∩
      edgeClass c mu alpha beta (v,k)).card
  let A (s : ZMod c → Bool) (v : ZMod c) := ∑ j : ZMod c, C s j v 1
  let B (s : ZMod c → Bool) (v : ZMod c) := ∑ j : ZMod c, C s j v 2
  have hcard : Fintype.card (ZMod c) = c := by simp
  have hbounds (s : ZMod c → Bool) (v : ZMod c) :
      A s v+B s v=c*mu-1 ∧
        (s v=false → B s v < A s v) ∧
        (s v=true → A s v < B s v) := by
    have hs : C s v v 1+C s v v 2=mu-1 := hS s v
    cases hsv : s v
    · have hoff : ∀ j : ZMod c, j ≠ v → C s j v 1=mu ∧ C s j v 2=0 := by
        intro j hj
        have hh := hR s j v (Ne.symm hj)
        simpa [C,rimClassTag,hsv] using hh
      have hh := branch_counts_total_and_dominance mu hmu (by simpa [hcard] using hc)
        (fun j => C s j v 1) (fun j => C s j v 2) v hs hoff
      refine ⟨by simpa only [A,B,hcard] using hh.1,?_,?_⟩
      · intro _; exact hh.2
      · intro ht; simp at ht
    · have hoff : ∀ j : ZMod c, j ≠ v → C s j v 2=mu ∧ C s j v 1=0 := by
        intro j hj
        have hh := hR s j v (Ne.symm hj)
        simpa [C,rimClassTag,hsv] using hh
      have hh := branch_counts_total_and_dominance mu hmu (by simpa [hcard] using hc)
        (fun j => C s j v 2) (fun j => C s j v 1) v (by omega) hoff
      refine ⟨by simpa only [A,B,hcard,add_comm] using hh.1,?_,?_⟩
      · intro hf; simp at hf
      · intro _; exact hh.2
  obtain ⟨J,hJ,s,n,D,hD,hn,heq,htotal⟩ := exists_natural_balanced_counts A B (c*mu-1)
    (fun s v => (hbounds s v).1)
    (fun s v => (hbounds s v).2.1)
    (fun s v => (hbounds s v).2.2)
  let : Fintype J := hJ
  let Q : ∀ z : J × ZMod c,
      (graph c mu alpha beta).Walk (a (s z.1) z.2) (b (s z.1) z.2) :=
    fun z => P (s z.1) z.2
  refine ⟨J × ZMod c,inferInstance,(fun z => a (s z.1) z.2),
    (fun z => b (s z.1) z.2),Q,(fun z => n z.1),D,hD,?_,?_,?_,?_,?_⟩
  · intro z; exact hP (s z.1) z.2
  · simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,
      smul_eq_mul,hcard]
    rw [← Finset.mul_sum,hn]
    ring
  · intro v
    simp only [Q,Fintype.sum_prod_type,hM,Finset.sum_const,Finset.card_univ,
      smul_eq_mul,hcard]
    rw [← Finset.mul_sum,← Finset.sum_mul,hn]
    ring
  · intro v
    change (∑ z : J × ZMod c, n z.1*C (s z.1) z.2 v 1) =
      ∑ z : J × ZMod c, n z.1*C (s z.1) z.2 v 2
    simpa only [Fintype.sum_prod_type,← Finset.mul_sum,A,B] using heq v
  · intro v
    change (∑ z : J × ZMod c, n z.1*C (s z.1) z.2 v 1) +
      (∑ z : J × ZMod c, n z.1*C (s z.1) z.2 v 2) = D*(c*mu-1)
    simpa only [Fintype.sum_prod_type,← Finset.mul_sum,A,B] using htotal v

#print axioms exists_high_balanced_finite_family
end GillibertFairTraversal.CyclicTwoChoice
