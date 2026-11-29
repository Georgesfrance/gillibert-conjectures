import Init

namespace GillibertFairTraversal.QuaternionOddIntegration

theorem odd_profile_mix (m : Nat) (hm : 0<m) :
    let low := 12*m-1
    let high := 6*m+1
    let common := low*(18*m)+high*(12*m)
    0<low ∧ 0<high ∧ 0<common ∧
      low*(12*m-1)+high*(24*m-1)=common := by
  dsimp only
  have hpos : 0<(12*m-1)*(18*m) := Nat.mul_pos (by omega) (by omega)
  refine ⟨by omega,by omega,by omega,?_⟩
  apply Int.ofNat_inj.mp
  simp only [Int.natCast_add,Int.natCast_mul,
    Int.natCast_sub (show 1≤12*m by omega),Int.natCast_sub (show 1≤24*m by omega),
    Int.natCast_add,Int.natCast_mul,Int.natCast_one]
  grind

#print axioms odd_profile_mix
end GillibertFairTraversal.QuaternionOddIntegration
