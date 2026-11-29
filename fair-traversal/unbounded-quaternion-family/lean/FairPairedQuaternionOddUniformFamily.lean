import FairPairedQuaternionFamilyCore
import FairPairedQuaternionOddOpenPath
import FairPairedQuaternionOddProfileMix

namespace GillibertFairTraversal.QuaternionOddIntegration
open PairedPrimeRouting PairedPhysicalLift CyclicLift QuaternionPrimitive

theorem quaternion_odd_seed (m k : Nat) (hm : 0<m) (hodd : m%2=1)
    (hc : Nat.Coprime m (5+6*k)) (high : Bool) :
    QuaternionPrimitive.SeedProfile m (2*k+1) hm (openWord m (QuaternionOddTours.word high))
      ((if high then 12 else 18)*m) ((if high then 24 else 12)*m-1)
      ((if high then 12 else 18)*m) := by
  obtain ⟨p,hi,hs,he⟩ := quaternion_odd_tour_open_path m k hm hodd hc high
  apply QuaternionPrimitive.lift_seed m (2*k+1) hm (QuaternionOddTours.word high) _ _ _ p hi hs he
  apply QuaternionPrimitive.open_profile (QuaternionOddTours.word high)
    (if high then 12 else 18) (if high then 24 else 12) (if high then 12 else 18) m hm
  · cases high <;> decide
  · cases high <;> decide

/-- Two constructed quaternion Hamilton words, replayed from every actual
start, give uniform positive coverage of each individual physical edge. -/
theorem odd_quaternion_uniform_family (m k : Nat) (hm : 0<m) (hodd : m%2=1)
    (hc : Nat.Coprime m (5+6*k)) :
    QuaternionPrimitive.UniformFamily m (2*k+1) hm := by
  have low := quaternion_odd_seed m k hm hodd hc false
  have high := quaternion_odd_seed m k hm hodd hc true
  change QuaternionPrimitive.SeedProfile m (2*k+1) hm
    (openWord m (QuaternionOddTours.word false)) (18*m) (12*m-1) (18*m) at low
  change QuaternionPrimitive.SeedProfile m (2*k+1) hm
    (openWord m (QuaternionOddTours.word true)) (12*m) (24*m-1) (12*m) at high
  have mix := odd_profile_mix m hm
  apply QuaternionPrimitive.uniform_family_of_two_seeds m (2*k+1) hm
    (openWord m (QuaternionOddTours.word false)) (openWord m (QuaternionOddTours.word true))
    (18*m) (12*m-1) (18*m) (12*m) (24*m-1) (12*m) low high
    (12*m-1) (6*m+1) ((12*m-1)*(18*m)+(6*m+1)*(12*m)) mix.1 mix.2.1 mix.2.2.1
  · rfl
  · exact mix.2.2.2
  · rfl

#print axioms quaternion_odd_seed
#print axioms odd_quaternion_uniform_family
end GillibertFairTraversal.QuaternionOddIntegration
