import FairGeneralizedPetersenGraph

namespace GillibertFairTraversal.GeneralizedPetersen.NormLift

/-- Record signed outer and inner displacements before reducing modulo n. -/
structure Position where
  inner : Bool
  outerSum : ℤ
  innerSum : ℤ
deriving DecidableEq

def advance (p : Position) (c : Char) : Position :=
  if c == 's' then { p with inner := !p.inner }
  else
    let delta : ℤ := if c == '+' then 1 else -1
    if p.inner then { p with innerSum := p.innerSum + delta }
    else { p with outerSum := p.outerSum + delta }

def vertex (n k : ℕ) (p : Position) : Bool × ZMod n :=
  (p.inner, (p.outerSum : ZMod n) + k * (p.innerSum : ZMod n))

def states (word : String) : List Position :=
  word.toList.scanl advance ⟨false, 0, 0⟩

/-- Finite Hamilton-cycle certificate on the actual GP graph, including
the two signed displacements needed to determine the order in each lift. -/
def Seed (n k : ℕ) (word : String) (spokes : ℕ) (a b : ℤ) : Prop :=
  let trace := (states word).map (vertex n k)
  trace.dropLast.length = 2*n ∧ trace.dropLast.Nodup ∧
  trace.head? = trace.getLast? ∧
  ((trace.zip (trace.drop 1)).all fun e => decide ((graph n k).Adj e.1 e.2)) = true ∧
  word.toList.count 's' = spokes ∧ (states word).getLast? = some ⟨false, a, b⟩

theorem seed17 :
    Seed 17 4 "s+s+s++s++s++s+s+s+s-s++s++s++s-s+" 14 10 6 := by
  unfold Seed
  decide

theorem seed25 :
    Seed 25 7 "s+s+s+s++s+s--s+s++s+s+s+s-s+s+s+s-s++++s-s+s+s+s-" 22 2 14 := by
  unfold Seed
  decide +kernel

/-- The integer identity forces common divisors of the voltage and the
cover modulus to divide the Gaussian norm. -/
theorem dvd_norm_of_dvd_voltage {g a b k : ℤ}
    (hv : g ∣ a + b*k) (hk : g ∣ k^2+1) : g ∣ a^2 + b^2 := by
  obtain ⟨v, hv⟩ := hv
  obtain ⟨w, hw⟩ := hk
  use v*(a-b*k) + b^2*w
  calc
    a^2+b^2 = (a+b*k)*(a-b*k) + b^2*(k^2+1) := by ring
    _ = g*(v*(a-b*k) + b^2*w) := by rw [hv, hw]; ring

#print axioms seed17
#print axioms seed25
#print axioms dvd_norm_of_dvd_voltage

end GillibertFairTraversal.GeneralizedPetersen.NormLift
