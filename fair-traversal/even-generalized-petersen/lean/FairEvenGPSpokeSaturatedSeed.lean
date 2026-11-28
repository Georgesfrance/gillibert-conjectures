import FairEvenGPSpokeSaturatedPath
import FairEvenGPEdgeClasses
import FairEvenGPOrbitAssembly

namespace GillibertFairTraversal.EvenGP
open SimpleGraph

/-- The actual quartet Hamilton path contains every spoke. Therefore its
intersection with the actual spoke edge class has the full class size. -/
theorem exists_spoke_saturated_hamiltonian_path_seed
    (m k : ℕ) (hm : 2 ≤ m) [NeZero (2*m)]
    (hk0 : 0<k) (hkn : k<2*m) (hodd : Odd k) :
    ∃ (a b : Bool × ZMod (2*m)) (q : (graph m k).Walk a b),
      q.IsHamiltonian ∧ ((walkSeedEdges (graph m k) q) ∩ spokes m k).card=2*m := by
  classical
  obtain ⟨a,b,q,hq,hcontains⟩ :=
    exists_spoke_saturated_hamiltonian_path m k hm hk0 hkn hodd
  refine ⟨a,b,q,hq,?_⟩
  calc
    _ = (spokes m k).card := seed_inter_card_of_containment (graph m k) q (spokes m k) (by
      intro e he
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
      exact hcontains i)
    _ = 2*m := spokes_card m k

#print axioms exists_spoke_saturated_hamiltonian_path_seed
end GillibertFairTraversal.EvenGP
