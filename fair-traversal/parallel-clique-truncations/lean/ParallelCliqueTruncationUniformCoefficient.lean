import ParallelCliqueTruncationTotalWeight

namespace GillibertFairTraversal
open SimpleGraph ParallelWeightedPorts IntrinsicTwoValueGain
open CompleteWeightReindexing

/- Draft exact counting bridge; this is not a new Fair theorem. -/
theorem parallel_truncation_edge_count
    {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (m r : ℕ) (hreg : ∀ v,H.degree v=r)
    (hh : 1≤r*m) :
    2*(Fintype.card (parallelCliqueTruncation H m).edgeSet : ℝ)=
      (Fintype.card V : ℝ)*((r*m : ℕ) : ℝ)*((r*m : ℕ) : ℝ) := by
  have hones : ∀ v,∀ x : Fibre H m v,
      rowWeight (fibreWeight H m (fun _ => (1 : ℝ)) v) x=
        ((r*m-1 : ℕ) : ℝ) := by
    intro v x
    simp [rowWeight,fibreWeight,pullbackWeight,card_fibre H m hreg]
  have hc := parallel_truncation_total_weight_eq H m r hreg (fun _ => (1 : ℝ))
    ((r*m-1 : ℕ) : ℝ) 1 hones (fun _ => rfl)
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
    Nat.cast_sub hh,Nat.cast_one,sub_add_cancel] using hc

theorem parallel_truncation_uniform_weight_formula
    {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (m r : ℕ) (hreg : ∀ v,H.degree v=r)
    (hN : 0<Fintype.card V) (hh : 1≤r*m)
    (w : Sym2 (ParallelPort H m) → ℝ) (D beta : ℝ)
    (hrows : ∀ v,∀ a : Fibre H m v,rowWeight (fibreWeight H m w v) a=D)
    (hexternal : ∀ a : ParallelPort H m,w s(a,parallelMate H m a)=beta) :
    (((Fintype.card (ParallelPort H m)-1 : ℕ) : ℝ)/
      (Fintype.card (parallelCliqueTruncation H m).edgeSet : ℝ))*
        (∑ e : (parallelCliqueTruncation H m).edgeSet,w e.val)=
      ((Fintype.card V : ℝ)*((r*m : ℕ) : ℝ)-1)*(D+beta)/((r*m : ℕ) : ℝ) := by
  have htotal := parallel_truncation_total_weight_eq H m r hreg w D beta hrows hexternal
  have hedgeCount := parallel_truncation_edge_count H m r hreg hh
  have hNr : (0 : ℝ)<Fintype.card V := by exact_mod_cast hN
  have hhr : (0 : ℝ)<((r*m : ℕ) : ℝ) := by
    exact_mod_cast (show 0<r*m by omega)
  have hM : Fintype.card (ParallelPort H m)=(r*m)*Fintype.card V :=
    parallelPort_card H m r hreg
  have hMone : 1≤Fintype.card (ParallelPort H m) := by rw [hM]; nlinarith
  have hMr : (Fintype.card (ParallelPort H m) : ℝ)=
      (Fintype.card V : ℝ)*((r*m : ℕ) : ℝ) := by rw [hM,Nat.cast_mul]; ring
  have hmrepr : (Fintype.card (parallelCliqueTruncation H m).edgeSet : ℝ)=
      (Fintype.card V : ℝ)*((r*m : ℕ) : ℝ)*((r*m : ℕ) : ℝ)/2 := by
    linarith [hedgeCount]
  have hsumrepr : (∑ e : (parallelCliqueTruncation H m).edgeSet,w e.val)=
      (Fintype.card V : ℝ)*((r*m : ℕ) : ℝ)*(D+beta)/2 := by
    linarith [htotal]
  rw [Nat.cast_sub hMone,Nat.cast_one,hMr,hmrepr,hsumrepr]
  field_simp [ne_of_gt hNr,ne_of_gt hhr]

#print axioms parallel_truncation_edge_count
#print axioms parallel_truncation_uniform_weight_formula
end GillibertFairTraversal
