import TruncationHighBaseGeometry

/-!
Verified concrete HIGH ordering of a base Hamiltonian enumeration.
For n base vertices and pivot index j, the visits are
  singleton, j-1, j-2, ..., 0, j, j+1, ..., n-1.
The pivot's singleton and residual are distinct labels. This gives the
actual ordering permutation needed to assemble the chosen HIGH blocks.
-/

namespace GillibertFairTraversal.TruncationHighIndexOrder

/-- The initial singleton is none, and all subsequent labels denote the
unique full or residual visit of one original base vertex. -/
def highIndex {n j : ℕ} (hj : j < n) (i : Fin (n+1)) : Option (Fin n) :=
  if hzero : i.val = 0 then none
  else if hleft : i.val ≤ j then some ⟨j-i.val, by omega⟩
  else some ⟨i.val-1, by have := i.isLt; omega⟩

def highIndexInv {n j : ℕ} (hj : j < n) (tag : Option (Fin n)) : Fin (n+1) :=
  match tag with
  | none => ⟨0,by omega⟩
  | some v => if hv : v.val < j then ⟨j-v.val,by omega⟩
      else ⟨v.val+1,by have := v.isLt; omega⟩

theorem highIndex_left_inv {n j : ℕ} (hj : j < n) (i : Fin (n+1)) :
    highIndexInv hj (highIndex hj i) = i := by
  apply Fin.ext
  unfold highIndex
  split_ifs with hz hl
  · simpa only [highIndexInv] using hz.symm
  · have hlt : j-i.val < j := by omega
    simp only [highIndexInv, hlt, dite_true]
    omega
  · have hge : ¬ i.val-1 < j := by omega
    simp only [highIndexInv, hge, dite_false]
    omega

theorem highIndex_right_inv {n j : ℕ} (hj : j < n) (tag : Option (Fin n)) :
    highIndex hj (highIndexInv hj tag) = tag := by
  cases tag with
  | none => simp [highIndexInv,highIndex]
  | some v =>
    by_cases hv : v.val < j
    · have hz : j-v.val ≠ 0 := by omega
      have hl : j-v.val ≤ j := by omega
      simp only [highIndexInv,hv,highIndex,hz,hl,dite_true,dite_false]
      congr 1
      apply Fin.ext
      simp only
      omega
    · have hz : v.val+1 ≠ 0 := by omega
      have hl : ¬ v.val+1 ≤ j := by omega
      simp only [highIndexInv,hv,highIndex,hz,hl,dite_false]
      congr 1

def highIndexEquiv {n j : ℕ} (hj : j < n) : Fin (n+1) ≃ Option (Fin n) where
  toFun := highIndex hj
  invFun := highIndexInv hj
  left_inv := highIndex_left_inv hj
  right_inv := highIndex_right_inv hj

end GillibertFairTraversal.TruncationHighIndexOrder

#print axioms GillibertFairTraversal.TruncationHighIndexOrder.highIndexEquiv
