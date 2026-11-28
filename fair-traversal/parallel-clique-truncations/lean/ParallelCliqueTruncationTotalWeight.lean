import WeightedHandshake
import ParallelCliqueTruncationWeightedPorts

namespace GillibertFairTraversal
open SimpleGraph ParallelWeightedPorts IntrinsicTwoValueGain
open CompleteWeightReindexing DeletedPortResidualMean

/- Draft: the intermediate row and matching data will be derived from
actual invariance in the graph-level theorem. -/
theorem parallel_truncation_neighbor_weight_eq
    {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (m : ℕ)
    (w : Sym2 (ParallelPort H m) → ℝ) (D beta : ℝ)
    (hrows : ∀ v, ∀ a : Fibre H m v, rowWeight (fibreWeight H m w v) a=D)
    (hexternal : ∀ a : ParallelPort H m, w s(a,parallelMate H m a)=beta)
    (a : ParallelPort H m) :
    (∑ b : (parallelCliqueTruncation H m).neighborSet a, w s(a,b.val))=D+beta := by
  classical
  let F : Finset (ParallelPort H m) := Finset.univ.filter fun b => b.1.fst=a.1.fst
  have ha : a ∈ F := by simp [F]
  have hnot : parallelMate H m a ∉ F.erase a := by
    intro h
    have he := (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2
    exact parallelMate_fst_ne H m a he
  have hset : (parallelCliqueTruncation H m).neighborFinset a =
      insert (parallelMate H m a) (F.erase a) := by
    ext b
    rw [SimpleGraph.mem_neighborFinset]
    change ((a.1.fst=b.1.fst ∧ a≠b) ∨ b=parallelMate H m a) ↔ _
    simp only [Finset.mem_insert,Finset.mem_erase,F,Finset.mem_filter,
      Finset.mem_univ,true_and]
    aesop
  have hfull : (∑ b ∈ F, w s(a,b)) =
      ∑ b : Fibre H m a.1.fst, w s(a,b.val) :=
    Finset.sum_subtype F (fun b => by
      simp only [F,Finset.mem_filter,Finset.mem_univ,true_and]) _
  have hlocal := rowWeight_add_diag (fibreWeight H m w a.1.fst)
    (⟨a,rfl⟩ : Fibre H m a.1.fst)
  rw [hrows] at hlocal
  simp only [fibreWeight,pullbackWeight,Sym2.map_mk] at hlocal
  rw [← hfull] at hlocal
  have herase := Finset.sum_erase_add F (fun b => w s(a,b)) ha
  have hrest : (∑ b ∈ F.erase a, w s(a,b))=D := by linarith
  have hn : (∑ b ∈ (parallelCliqueTruncation H m).neighborFinset a, w s(a,b)) =
      ∑ b : (parallelCliqueTruncation H m).neighborSet a, w s(a,b.val) :=
    Finset.sum_subtype _ (fun b => by rw [SimpleGraph.mem_neighborFinset]; rfl) _
  rw [← hn,hset,Finset.sum_insert hnot,hexternal,hrest]
  ring

theorem parallel_truncation_total_weight_eq
    {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (m r : ℕ) (hreg : ∀ v,H.degree v=r)
    (w : Sym2 (ParallelPort H m) → ℝ) (D beta : ℝ)
    (hrows : ∀ v, ∀ a : Fibre H m v, rowWeight (fibreWeight H m w v) a=D)
    (hexternal : ∀ a : ParallelPort H m, w s(a,parallelMate H m a)=beta) :
    2*(∑ e : (parallelCliqueTruncation H m).edgeSet,w e.val)=
      (Fintype.card V : ℝ)*((r*m : ℕ) : ℝ)*(D+beta) := by
  have hh := weighted_handshake (parallelCliqueTruncation H m) w
  simp_rw [parallel_truncation_neighbor_weight_eq H m w D beta hrows hexternal] at hh
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    parallelPort_card H m r hreg,Nat.cast_mul] at hh
  calc
    _ = ((r*m : ℕ) : ℝ)*(Fintype.card V : ℝ)*(D+beta) := hh.symm
    _ = _ := by ring

#print axioms parallel_truncation_neighbor_weight_eq
#print axioms parallel_truncation_total_weight_eq
end GillibertFairTraversal
