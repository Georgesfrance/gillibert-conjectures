import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card

namespace GillibertGeodesicDeletion

/-- Codes 0,1,2 denote m,f,f^-1 respectively. -/
def orientedFactorLetter (s : Bool) : Fin 3 := if s then 1 else 2

def orientedHexagonNoBack (L : Fin 6 → Fin 3) : Prop :=
  ∀ i : Fin 6,¬ ((L i=0 ∧ L (i+1)=0) ∨
    (L i=1 ∧ L (i+1)=2) ∨ (L i=2 ∧ L (i+1)=1))

def oneThreeHexagonPattern (s t : Bool) (i : Fin 6) : Fin 3 :=
  if i=0 ∨ i=2 then 0 else if i=1 then orientedFactorLetter s else orientedFactorLetter t

def twoTwoHexagonPattern (s t : Bool) (i : Fin 6) : Fin 3 :=
  if i=0 ∨ i=3 then 0 else if i=1 ∨ i=2 then orientedFactorLetter s else orientedFactorLetter t

/- An exhaustive FINITE mathematical statement, intended for kernel
decide rather than native_decide. It classifies only the two-m subcase;
there is no assumed global classification of six-letter relators. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem two_matching_hexagon_codes_have_rotated_run_pattern
    (L : Fin 6 → Fin 3) (hNB : orientedHexagonNoBack L)
    (hM : (Finset.univ.filter (fun i => L i=0)).card=2) :
    ∃ r : Fin 6,∃ s t : Bool,
      (∀ i : Fin 6,L (r+i)=oneThreeHexagonPattern s t i) ∨
      (∀ i : Fin 6,L (r+i)=twoTwoHexagonPattern s t i) := by
  unfold orientedHexagonNoBack at hNB
  revert L
  decide

#print axioms two_matching_hexagon_codes_have_rotated_run_pattern
end GillibertGeodesicDeletion
