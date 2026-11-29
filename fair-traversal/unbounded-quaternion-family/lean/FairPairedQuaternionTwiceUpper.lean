import FairPairedQuaternionEvenSixAlternateData
import FairPairedQuaternionSplitBaseSeeds

namespace GillibertFairTraversal.QuaternionTwiceUpper
open PairedPrimeRouting PairedPhysicalLift CyclicLift QuaternionPrimitive

theorem alternate_seed (m j : Nat) (hm : 0<m) (heven : m%2=0) (hj : j%2=0)
    (hc : Nat.Coprime m (3+10*j)) :
    SeedProfile m j hm (openWord m QuaternionEvenSixAlternate.w) (10*m) (18*m-1) (20*m) := by
  have chart : ChartFor (j%2) QuaternionEvenSixAlternate.w := by
    rw [hj]
    exact QuaternionEvenTwoThreeTours.chart 1
  have letters : List.ofFn (fun k => (letter48 QuaternionEvenSixAlternate.w k).val)=
      digits QuaternionEvenSixAlternate.w := by decide
  obtain ⟨p,hi,hs,he⟩ := QuaternionSplitBase.quaternion_tour_open_path_of_residue
    QuaternionEvenSixAlternate.w m j (3+10*j) hm heven hc chart letters
    (QuaternionEvenSixAlternate.physical_return m j hm)
  exact lift_seed m j hm QuaternionEvenSixAlternate.w _ _ _ p hi hs he
    (open_profile QuaternionEvenSixAlternate.w 10 18 20 m hm (by decide) (by decide))

#print axioms alternate_seed
end GillibertFairTraversal.QuaternionTwiceUpper
