import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

/-! Lean-verified. Arithmetic for the actual cyclic-voltage LOW/HIGH
families. No paths or coverage facts are asserted by this module. -/
namespace GillibertFairTraversal

/-- The common endpoint count identity follows from the two genuine
family counting identities. -/
theorem cyclic_bundle_endpoint_relation
    (n delta r k t : ℕ) (hn : 2 ≤ n)
    (hfamily : 2*r*(n-1)=n*delta*k)
    (hendpoint : delta*k+t=2*r) : t*(n-1)=delta*k := by
  have hnsub : n-1+1=n := by omega
  have hm := congrArg (fun x : ℕ => x*(n-1)) hendpoint
  nlinarith

/-- Strict positivity and exact integral equality of both edge cover
counts. A multiplies HIGH, B multiplies LOW, as in the ordinary proof. -/
theorem cyclic_bundle_positive_balance
    (n delta p r k t : ℕ) (hn : 2 ≤ n) (hd : 1 ≤ delta)
    (hdn : delta ≤ n-1) (hp : 3 ≤ p) (hk : 0 < k)
    (hfamily : 2*r*(n-1)=n*delta*k)
    (hendpoint : delta*k+t=2*r) :
    let A := 2*r*(p-1)-2*k
    let B := 2*p*k-(p-1)*t
    0 < A ∧ 0 < B ∧
      B*(2*r*(p-1))+A*((p-1)*t)=B*(2*k)+A*(2*p*k) ∧
      0 < B*(2*k)+A*(2*p*k) := by
  dsimp only
  have hnsub : n-1+1=n := by omega
  have hpsub : p-1+1=p := by omega
  have hp2 : 2 ≤ p-1 := by omega
  have hdp : 2 ≤ delta*(p-1) := by nlinarith
  have hbig : 2*(n-1) < n*delta*(p-1) := by
    have hm := Nat.mul_le_mul_left n hdp
    nlinarith
  have hbigk := Nat.mul_lt_mul_of_pos_right hbig hk
  have hfamilyP := congrArg (fun x : ℕ => x*(p-1)) hfamily
  have hAstrict : 2*k < 2*r*(p-1) := by
    by_contra h
    have hle : 2*r*(p-1) ≤ 2*k := by omega
    have hm := Nat.mul_le_mul_right (n-1) hle
    nlinarith
  have ht := cyclic_bundle_endpoint_relation n delta r k t hn hfamily hendpoint
  have htk : t ≤ k := by
    by_contra h
    have hkt : k < t := by omega
    have hm := Nat.mul_lt_mul_of_pos_right hkt (show 0 < n-1 by omega)
    have hdK := Nat.mul_le_mul_right k hdn
    nlinarith
  have hBstrict : (p-1)*t < 2*p*k := by
    have hm := Nat.mul_le_mul_left (p-1) htk
    have hpK := Nat.mul_lt_mul_of_pos_right (show p-1 < 2*p by omega) hk
    nlinarith
  let A := 2*r*(p-1)-2*k
  let B := 2*p*k-(p-1)*t
  have hA : 0 < A := Nat.sub_pos_of_lt hAstrict
  have hB : 0 < B := Nat.sub_pos_of_lt hBstrict
  have hAE : 2*k+A=2*r*(p-1) := by dsimp [A]; omega
  have hBE : (p-1)*t+B=2*p*k := by dsimp [B]; omega
  refine ⟨hA,hB,?_,?_⟩
  · change B*(2*r*(p-1))+A*((p-1)*t)=B*(2*k)+A*(2*p*k)
    calc
      _ = B*(2*k+A)+A*((p-1)*t) := by rw [hAE]
      _ = B*(2*k)+A*((p-1)*t+B) := by ring
      _ = _ := by rw [hBE]
  · have hfirst : 0 < B*(2*k) := Nat.mul_pos hB (by omega)
    change 0 < B*(2*k)+A*(2*p*k)
    omega

#print axioms cyclic_bundle_endpoint_relation
#print axioms cyclic_bundle_positive_balance
end GillibertFairTraversal