import Mathlib.Tactic

namespace GillibertFairTraversal.PathSequences
variable {I : Type} [Fintype I] (R : I → I → Prop) [DecidableRel R]

/-- Earlier indices of a sequence, listed from most recent to oldest.
The final index is supplied separately. -/
def History (I : Type) : ℕ → Type
  | 0 => Unit
  | n+1 => I × History I n

instance historyFintype (n : ℕ) : Fintype (History I n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih => exact inferInstanceAs (Fintype (I × History I n))

def valid : (n : ℕ) → I → History I n → Bool
  | 0,_,_ => true
  | n+1,j,s => decide (R s.1 j) && valid n s.1 s.2

def score (visit : I → ℕ) (join : I → I → ℕ) : (n : ℕ) → I → History I n → ℕ
  | 0,j,_ => visit j
  | n+1,j,s => score visit join n s.1 s.2 + join s.1 j + visit j

theorem completions (D : ℕ) (hin : ∀ j,(∑ i : I, if R i j then 1 else 0)=D)
    (n : ℕ) (j : I) :
    (∑ s : History I n, if valid R n j s then 1 else 0) = D^n := by
  induction n generalizing j with
  | zero => change (∑ _ : Unit, (1:ℕ)) = _; simp
  | succ n ih =>
    change (∑ s : I × History I n, if decide (R s.1 j) && valid R n s.1 s.2 then 1 else 0) = _
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ i : I, (if R i j then 1 else 0) * D^n := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : R i j <;> simp [h,ih]
      _ = _ := by rw [← Finset.sum_mul,hin]; exact Nat.mul_comm _ _ |>.trans (Nat.pow_succ _ _).symm

def total (visit : I → ℕ) (join : I → I → ℕ) (n : ℕ) :=
  ∑ j : I,∑ s : History I n, if valid R n j s then score visit join n j s else 0

private theorem step (visit : I → ℕ) (join : I → I → ℕ) (D n : ℕ)
    (hin : ∀ j,(∑ i : I, if R i j then 1 else 0)=D) (i j : I) :
    (∑ s : History I n, if decide (R i j) && valid R n i s then
      score visit join n i s+join i j+visit j else 0) =
    (if R i j then 1 else 0) *
      ((∑ s : History I n, if valid R n i s then score visit join n i s else 0)
        +D^n*(join i j+visit j)) := by
  by_cases h : R i j
  · simp only [h, decide_true, Bool.true_and, if_true, one_mul]
    rw [← completions R D hin n i, Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    split <;> simp_all [Nat.add_assoc]
  · simp [h]

theorem total_succ (visit : I → ℕ) (join : I → I → ℕ) (D n : ℕ)
    (hin : ∀ j,(∑ i : I, if R i j then 1 else 0)=D)
    (hout : ∀ i,(∑ j : I, if R i j then 1 else 0)=D) :
    total R visit join (n+1) = D*total R visit join n +
      D^n*((∑ j : I, ∑ i : I, if R i j then join i j else 0)+D*(∑ j : I,visit j)) := by
  let A := fun i => ∑ s : History I n, if valid R n i s then score visit join n i s else 0
  let w := fun i j => if R i j then 1 else 0
  change (∑ j : I, ∑ s : I × History I n, if decide (R s.1 j) && valid R n s.1 s.2 then
    score visit join n s.1 s.2+join s.1 j+visit j else 0) = _
  simp_rw [Fintype.sum_prod_type,step R visit join D n hin]
  change (∑ j : I, ∑ i : I,w i j*(A i+D^n*(join i j+visit j)))=_
  have dist (i j : I) : w i j*(A i+D^n*(join i j+visit j)) =
      w i j*A i+D^n*(if R i j then join i j else 0)+D^n*(w i j*visit j) := by
    by_cases h : R i j <;> simp [w,h] <;> ring
  simp_rw [dist,Finset.sum_add_distrib,← Finset.mul_sum]
  have first : (∑ j : I,∑ i : I,w i j*A i)=D*total R visit join n := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,w,hout,← Finset.mul_sum,total,A]
  have last : (∑ j : I, ∑ i : I,w i j*visit j)=D*∑ j : I,visit j := by
    simp only [← Finset.sum_mul,w,hin,← Finset.mul_sum]
  rw [first,last]
  ring

theorem total_zero (visit : I → ℕ) (join : I → I → ℕ) :
    total R visit join 0 = ∑ j : I, visit j := by
  unfold total
  apply Finset.sum_congr rfl
  intro j _
  change (∑ _ : Unit, visit j) = _
  simp

theorem total_exact (visit : I → ℕ) (join : I → I → ℕ) (D : ℕ)
    (hin : ∀ j,(∑ i : I, if R i j then 1 else 0)=D)
    (hout : ∀ i,(∑ j : I, if R i j then 1 else 0)=D)
    (A B : ℕ) (hA : (∑ j : I,visit j)=A)
    (hB : (∑ j : I, ∑ i : I,if R i j then join i j else 0)=B) (n : ℕ) :
    total R visit join (n+1)=(n+2)*D^(n+1)*A+(n+1)*D^n*B := by
  induction n with
  | zero => rw [total_succ _ _ _ _ _ hin hout,total_zero,hA,hB]; simp; ring
  | succ n ih => rw [total_succ _ _ _ _ _ hin hout,ih,hA,hB]; simp only [pow_succ]; ring

#print axioms total_exact

#print axioms completions
#print axioms total_succ
end GillibertFairTraversal.PathSequences