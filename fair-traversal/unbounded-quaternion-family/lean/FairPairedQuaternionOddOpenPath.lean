import FairPairedQuaternionOpenPath
import FairPairedQuaternionOddTours

namespace GillibertFairTraversal.PairedPhysicalLift
open PairedPrimeRouting CyclicLift

/-- The two odd-parameter quaternion words lift to actual Hamilton paths.
The checked generic lifting theorem supplies the primitive-cycle argument. -/
theorem quaternion_odd_tour_open_path (m k : Nat) (hm : 0<m) (hodd : m%2=1)
    (hc : Nat.Coprime m (5+6*k)) (high : Bool) :
    ∃ p : Fin (m*48) → Physical (2*m),
      (∀ i r,p i=p r → i=r) ∧ (∀ z,∃ i,p i=z) ∧
      (∀ (i : Fin (m*48)) (h : i.val+1<m*48),physicalStep (2*m) (2*k+1) (by omega) true
        (p i) (letter48 (QuaternionOddTours.word high) (fmod 48 i.val (by decide)))=p ⟨i.val+1,h⟩) := by
  have letters : List.ofFn (fun i => (letter48 (QuaternionOddTours.word high) i).val)=
      digits (QuaternionOddTours.word high) := by cases high <;> decide
  have chart : ∃ base : Fin 48 → Physical 2,
      base 0=decode48 0 ∧ (∀ i k,base i=base k → i=k) ∧ (∀ v,∃ i,base i=v) ∧
      ∀ i,physicalStep 2 ((2*k+1)%2) (by decide) true (base i)
        (letter48 (QuaternionOddTours.word high) i)=base (next48 i) := by
    simpa only [show (2*k+1)%2=1 by omega] using QuaternionOddTours.chart high
  exact quaternion_primitive_tour_open_path (QuaternionOddTours.word high) m (2*k+1) _ hm hodd
    (QuaternionOddTours.primitive_return m k hodd hc high) chart letters
    (QuaternionOddTours.physical_return m k hm high)

#print axioms quaternion_odd_tour_open_path
end GillibertFairTraversal.PairedPhysicalLift
