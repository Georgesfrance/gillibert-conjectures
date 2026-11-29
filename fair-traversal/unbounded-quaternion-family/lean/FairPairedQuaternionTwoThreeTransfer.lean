import FairPairedQuaternionFiniteQuotient

namespace GillibertFairTraversal.QuaternionTwoThree
open PairedPrimeRouting PairedPhysicalLift CyclicLift QuaternionPrimitive

abbrev size (r s : Nat) := 2^(r+2)*3^(s+1)
theorem size_pos (r s : Nat) : 0<size r s :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
theorem size_multiple (r s : Nat) : size r s = 12*(2^r*3^s) := by
  simp only [size,Nat.pow_succ]; grind

theorem seed_of_small_return (r s j : Nat) (w : String) (A B C : Nat)
    (chart : ChartFor (j%2) w)
    (letters : List.ofFn (fun k => (letter48 w k).val)=digits w)
    (counts : profile (RowWord 1 w)=[A,B,C]) (cut : (letter48 w 47).val=1)
    (small : let v := (digits w).foldl (step 12 (j%12) false) origin
      v.1=0 ∧ v.2.2=false ∧ (v.2.1=6 ∨ v.2.1=30)) :
    let m := size r s
    SeedProfile m j (size_pos r s) (openWord m w) (A*m) (B*m-1) (C*m) := by
  intro m
  have hm : 0<m := size_pos r s
  have e : m=12*(2^r*3^s) := size_multiple r s
  have support : m ∣ 6^(r+2+(s+1)) := by
    rw [Nat.pow_add]
    exact Nat.mul_dvd_mul ((Nat.pow_dvd_pow_iff (n:=r+2) (by omega)).2 (by decide : 2 ∣ 6))
      ((Nat.pow_dvd_pow_iff (n:=s+1) (by omega)).2 (by decide : 3 ∣ 6))
  apply QuaternionFiniteQuotient.lift_seed_of_quotient 6 m _ j (by decide) hm (by omega)
    ⟨2*(2^r*3^s),by omega⟩ support false (by dsimp; omega) w A B C chart letters counts cut
  let v := (digits w).foldl (step 12 (j%12) false) origin
  obtain ⟨row,side,height⟩ := small
  change v.2.1=6 ∨ v.2.1=30 at height
  rcases height with h|h
  · exact ⟨1,Prod.ext row (Prod.ext h side),by decide⟩
  · exact ⟨5,Prod.ext row (Prod.ext h side),by decide⟩

#print axioms seed_of_small_return
end GillibertFairTraversal.QuaternionTwoThree