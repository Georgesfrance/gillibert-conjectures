import FairPairedQuaternionSingleTwoUniform

namespace GillibertFairTraversal.QuaternionSingleTwo
open QuaternionPrimitive

private theorem coprime_from_remainder (n j v u : Nat) (odd : n%2=1)
    (cong : n ∣ v*j+u) (i : Fin 7) (k : Nat)
    (power : ((v:Int)*A i-(u:Int)*B i).natAbs=2^k) : Nat.Coprime n (lin i j).natAbs := by
  let d := Nat.gcd n (lin i j).natAbs
  have dn : d ∣ n := Nat.gcd_dvd_left _ _
  have dl : (d:Int) ∣ lin i j := Int.natAbs_dvd_natAbs.mp (Nat.gcd_dvd_right _ _)
  have ds : d ∣ v*j+u := Nat.dvd_trans dn cong
  obtain ⟨x,hx⟩ := dl
  obtain ⟨y,hy⟩ := ds
  have hy' : (v:Int)*j+u=(d:Int)*y := by exact_mod_cast hy
  have dd : (d:Int) ∣ (v:Int)*A i-(u:Int)*B i := by
    refine ⟨(v:Int)*x-B i*y,?_⟩
    unfold lin at hx
    grind only
  have dw := Int.natAbs_dvd_natAbs.mpr dd
  rw [power] at dw
  have cn : Nat.Coprime 2 n := by change Nat.gcd 2 n=1; rw [Nat.gcd_rec,odd]; simp
  have one := Nat.dvd_gcd dn dw
  rw [cn.symm.pow_right k] at one
  exact Nat.eq_one_of_dvd_one one

private theorem phase_pair (j : Nat) (g : Fin 5) (r : Nat) (hj : j%4=r)
    (cert : ∀ b, (lin (pair g b) r+2*twist (pair g b))%4=2) :
    ∀ b,(lin (pair g b) j+2*twist (pair g b))%4=2 := by
  intro b
  let i := pair g b
  have h : (j:Int)=(r:Int)+4*((j/4:Nat):Int) := by
    have h := Nat.mod_add_div j 4
    rw [hj] at h
    exact_mod_cast h.symm
  have e : lin i j+2*twist i=(lin i r+2*twist i)+4*(B i*((j/4:Nat):Int)) := by
    unfold lin
    conv => lhs; rw [h]
    grind only
  rw [e,Int.add_mul_emod_self_left]
  exact cert b

/-- Each row specifies v,u, a pair of cycles, and the two exponents witnessing
that both residual voltages have absolute value a power of two. -/
private def row (i : Fin 7) : Nat × Nat × Fin 5 × Nat × Nat :=
  ([(2,1,1,1,2),(3,1,1,3,1),(8,5,1,1,5),(29,11,1,6,1),(72,43,1,1,8),(1,1,2,2,3),(21,13,2,2,6)] : List (Nat × Nat × Fin 5 × Nat × Nat))[i.val]!

private theorem from_row (n j : Nat) (odd : n%2=1) (hj : j%2=1) (i : Fin 7)
    (dvd : n ∣ (row i).1*j+(row i).2.1) (phase : (row i).2.2.1=1 ∨ j%4=3) :
    UniformFamily (2*n) j (by omega) := by
  let g := (row i).2.2.1
  apply uniform_composite_criterion n j odd hj g
  intro b
  constructor
  · rcases (show j%4=1 ∨ j%4=3 by omega) with h|h
    · apply phase_pair j g 1 h _ b
      have hg : g=1 := phase.resolve_right (by omega)
      rw [hg]; decide
    · apply phase_pair j g 3 h _ b
      exact (by decide : ∀ i : Fin 7,∀ b,(lin (pair (row i).2.2.1 b) 3+2*twist (pair (row i).2.2.1 b))%4=2) i
  · apply coprime_from_remainder n j _ _ odd dvd _ (if b then (row i).2.2.2.1 else (row i).2.2.2.2)
    exact (by decide : ∀ (i : Fin 7) (b : Bool),
      let z := row i
      let t := pair z.2.2.1 b
      ((z.1:Int)*A t-(z.2.1:Int)*B t).natAbs=2^(if b then z.2.2.2.1 else z.2.2.2.2)) i b

theorem uniform_of_odd_congruences (n j : Nat) (odd : n%2=1) (hj : j%2=1)
    (h : n ∣ 2*j+1 ∨ n ∣ 3*j+1 ∨ n ∣ 8*j+5 ∨ n ∣ 29*j+11 ∨ n ∣ 72*j+43 ∨
      (j%4=3 ∧ (n ∣ j+1 ∨ n ∣ 21*j+13))) :
    UniformFamily (2*n) j (by omega) := by
  rcases h with h|h|h|h|h|⟨phase,h|h⟩
  · exact from_row n j odd hj 0 h (Or.inl rfl)
  · exact from_row n j odd hj 1 h (Or.inl rfl)
  · exact from_row n j odd hj 2 h (Or.inl rfl)
  · exact from_row n j odd hj 3 h (Or.inl rfl)
  · exact from_row n j odd hj 4 h (Or.inl rfl)
  · exact from_row n j odd hj 5 (by change n ∣ 1*j+1; simpa using h) (Or.inr phase)
  · exact from_row n j odd hj 6 h (Or.inr phase)
#print axioms uniform_of_odd_congruences
end GillibertFairTraversal.QuaternionSingleTwo