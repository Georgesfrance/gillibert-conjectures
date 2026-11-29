import FairPairedQuaternionFamilyCore

namespace GillibertFairTraversal.QuaternionPrimitive
open PairedPrimeRouting PairedPhysicalLift QuaternionTours

theorem quaternion_even_seed (m k : Nat) (hm : 0<m) (hodd : m%2=1)
    (hc : Nat.Coprime m (1+3*k)) (high : Bool) :
    SeedProfile m (2*k) hm (openWord m (word high))
      ((if high then 12 else 21)*m) ((if high then 24 else 6)*m-1)
      ((if high then 12 else 21)*m) := by
  obtain ⟨p,hi,hs,he⟩ := quaternion_tour_open_path m k hm hodd hc high
  apply lift_seed m (2*k) hm (word high) _ _ _ p hi hs he
  apply open_profile (word high) (if high then 12 else 21) (if high then 24 else 6)
    (if high then 12 else 21) m hm
  · cases high <;> decide
  · cases high <;> decide

theorem quaternion_even_natural_mix (m : Nat) (hm : 0<m) :
    let high := 15*m+1
    let low := 12*m-1
    let common := high*(12*m)+low*(21*m)
    0<high ∧ 0<low ∧ 0<common ∧
      high*(24*m-1)+low*(6*m-1)=common := by
  dsimp only
  have pos : 0<(15*m+1)*(12*m) := Nat.mul_pos (by omega) (by omega)
  refine ⟨by omega,by omega,by omega,?_⟩
  apply Int.ofNat_inj.mp
  simp only [Int.natCast_add,Int.natCast_mul,
    Int.natCast_sub (show 1≤12*m by omega),Int.natCast_sub (show 1≤24*m by omega),
    Int.natCast_sub (show 1≤6*m by omega),Int.natCast_one]
  grind

/-- For q=2m with m odd, the two actual quaternion tours yield positive
uniform incidence by Hamilton paths on every physical edge. -/
theorem even_quaternion_uniform_family (m k : Nat) (hm : 0<m) (hodd : m%2=1)
    (hc : Nat.Coprime m (1+3*k)) : UniformFamily m (2*k) hm := by
  have high := quaternion_even_seed m k hm hodd hc true
  have low := quaternion_even_seed m k hm hodd hc false
  have mix := quaternion_even_natural_mix m hm
  dsimp only at mix
  apply uniform_family_of_two_seeds m (2*k) hm (openWord m (word true)) (openWord m (word false))
    (12*m) (24*m-1) (12*m) (21*m) (6*m-1) (21*m) high low
    (15*m+1) (12*m-1) ((15*m+1)*(12*m)+(12*m-1)*(21*m))
    mix.1 mix.2.1 mix.2.2.1 rfl mix.2.2.2 rfl

#print axioms quaternion_even_seed
#print axioms quaternion_even_natural_mix
#print axioms even_quaternion_uniform_family
end GillibertFairTraversal.QuaternionPrimitive
