import FairPairedQuaternionTripleBaseBalance
import FairPairedQuaternionTripleBaseLift
import FairPairedQuaternionAllEven

namespace GillibertFairTraversal.QuaternionTripleBase
open PairedPrimeRouting PairedPhysicalLift QuaternionPrimitive

theorem uniform_for_every_odd_cofactor (L j : Nat) (odd : L%2=1) :
    UniformFamily (3*L) j (by omega) := by
  by_cases even : j%2=0
  · have om : (3*L)%2=1 := by omega
    simpa only [show 2*(j/2)=j by omega] using QuaternionConstantTours.all_even_parameters (3*L) (j/2) om
  have hL : 0<L := by omega
  apply uniform_of_seeds L j hL
  intro k
  let i := which j k
  have phaseJ : j%6=phase i := (phase_of_which j (by omega) k).symm
  obtain ⟨u,hu,ret⟩ := primitive_return L j odd i
  obtain ⟨p,hi,hs,he⟩ := triple_base_lifted_path L j u hL odd i phaseJ hu ret
  exact seed_of_indexed_path L j hL i p hi hs he

theorem uniform_all_odd_multiples_of_three (m j : Nat) (odd : m%2=1) (mult : 3 ∣ m) :
    UniformFamily m j (by omega) := by
  obtain ⟨L,rfl⟩ := mult
  exact uniform_for_every_odd_cofactor L j (by omega)

#print axioms uniform_for_every_odd_cofactor
#print axioms uniform_all_odd_multiples_of_three
end GillibertFairTraversal.QuaternionTripleBase