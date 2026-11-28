import FairEvenGPSquareFairness
open GillibertFairTraversal
#check @GillibertFairTraversal.EvenGP.fair_even_generalized_petersen_of_square
#print axioms GillibertFairTraversal.EvenGP.fair_even_generalized_petersen_of_square
example (m k : ℕ) (hm : 2 ≤ m) (hk0 : 0 < k) (hkn : k < 2*m)
    (hsq : (k : ZMod (2*m))^2=1 ∨ (k : ZMod (2*m))^2= -1) :
    letI : NeZero (2*m) := ⟨by omega⟩
    Fair (EvenGP.graph m k) :=
  EvenGP.fair_even_generalized_petersen_of_square m k hm hk0 hkn hsq
