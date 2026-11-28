import Mathlib.Data.Nat.Basic
import Lean.Elab.Tactic.Omega

namespace GillibertFairTraversal.CyclicVoltage

theorem successor_quotient_remainder (k p : ℕ) (hp : 2 ≤ p) :
    (k % p + 1 < p ∧ (k+1)/p=k/p ∧ (k+1)%p=k%p+1) ∨
    (k % p + 1 = p ∧ (k+1)/p=k/p+1 ∧ (k+1)%p=0) := by
  have hpos : 0 < p := by omega
  have hrem := Nat.mod_lt k hpos
  have hdivone : 1/p=0 := Nat.div_eq_of_lt (by omega)
  have hmodone : 1%p=1 := Nat.mod_eq_of_lt (by omega)
  by_cases hinner : k%p+1 < p
  · refine Or.inl ⟨hinner,?_,?_⟩
    · rw [Nat.add_div hpos,hdivone,hmodone,if_neg (by omega)]
      omega
    · rw [Nat.add_mod,hmodone,Nat.mod_eq_of_lt hinner]
  · have hwrap : k%p+1=p := by omega
    refine Or.inr ⟨hwrap,?_,?_⟩
    · rw [Nat.add_div hpos,hdivone,hmodone,if_pos (by omega)]
    · rw [Nat.add_mod,hmodone,hwrap,Nat.mod_self]

theorem quotient_lt_of_index_lt (k n p : ℕ) (hp : 0 < p)
    (hk : k < n*p) : k/p < n :=
  (Nat.div_lt_iff_lt_mul hp).2 hk

#print axioms successor_quotient_remainder
#print axioms quotient_lt_of_index_lt
end GillibertFairTraversal.CyclicVoltage
