import ArbitraryPortWeightedPaths

/-!
Verified: the singleton's actual row provides the charging inequality
after normalizing internal edge weights into [0,R]. No bound on external
weights and no base-size threshold occur here.
-/

namespace GillibertFairTraversal.ConstantRowTwoPortBound

open IntrinsicTwoValueGain

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem row_le_two_ports_and_range (w : Sym2 V → ℝ) (R : ℝ)
    (s r t : V) (hrs : r ≠ s) (hts : t ≠ s) (hrt : r ≠ t)
    (hupper : ∀ x, x ≠ s → w s(s,x) ≤ R) :
    rowWeight w s ≤ w s(s,r)+w s(s,t)+((Fintype.card V-3 : ℕ) : ℝ)*R := by
  classical
  let S := Finset.univ.erase s
  let U := (S.erase r).erase t
  have hr : r ∈ S := by simp only [S,Finset.mem_erase,Finset.mem_univ,and_true]; exact hrs
  have ht : t ∈ S.erase r := by
    simp only [S,Finset.mem_erase,Finset.mem_univ,and_true]
    exact ⟨hrt.symm,hts⟩
  have hcard : U.card = Fintype.card V-3 := by
    simp only [U,Finset.card_erase_of_mem ht,Finset.card_erase_of_mem hr,S,
      Finset.card_erase_of_mem (Finset.mem_univ s),Finset.card_univ]
    omega
  have hsplit : rowWeight w s = w s(s,r)+w s(s,t)+∑ x ∈ U, w s(s,x) := by
    have h1 := Finset.sum_erase_add S (fun x => w s(s,x)) hr
    have h2 := Finset.sum_erase_add (S.erase r) (fun x => w s(s,x)) ht
    change (∑ x ∈ S,w s(s,x)) = _
    change (∑ x ∈ S.erase r,w s(s,x))+w s(s,r) = ∑ x ∈ S,w s(s,x) at h1
    change (∑ x ∈ U,w s(s,x))+w s(s,t) = ∑ x ∈ S.erase r,w s(s,x) at h2
    linarith
  have hsum : (∑ x ∈ U,w s(s,x)) ≤ ((Fintype.card V-3 : ℕ) : ℝ)*R := by
    calc
      _ ≤ ∑ _x ∈ U,R := by
        apply Finset.sum_le_sum
        intro x hx
        have hxs : x ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
        exact hupper x (Finset.mem_erase.mp hxs).1
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, hcard]
  rw [hsplit]
  linarith

omit [Fintype V] [DecidableEq V] in
theorem two_port_sum_nonnegative (w : Sym2 V → ℝ) (s r t : V)
    (hrs : r ≠ s) (hts : t ≠ s)
    (hlower : ∀ x, x ≠ s → 0 ≤ w s(s,x)) :
    0 ≤ w s(s,r)+w s(s,t) := add_nonneg (hlower r hrs) (hlower t hts)

end GillibertFairTraversal.ConstantRowTwoPortBound

#print axioms GillibertFairTraversal.ConstantRowTwoPortBound.row_le_two_ports_and_range
#print axioms GillibertFairTraversal.ConstantRowTwoPortBound.two_port_sum_nonnegative
