import FairPairedQuaternionEvenC2
import FairPairedQuaternionTwiceUpper
import FairPairedQuaternionEvenMUniformFamily

namespace GillibertFairTraversal.QuaternionTwiceMix
open PairedPrimeRouting PairedPhysicalLift CyclicLift QuaternionPrimitive QuaternionEvenIntegration
set_option linter.unusedSimpArgs false

theorem weights (m d : Nat) (hm3 : 2≤m) (hd : d≤2*m) (phase alt : Bool) :
    let u := if alt then 10*m else 2*m
    let v := if phase then 14*m-2 else 14*m
    let F := 12*m+2-3*d
    let a := F*u
    let b := F*v
    let z := if alt then (if phase then 72*m*m-30*m+2 else 72*m*m+6*m) else (if phase then 48*m*m-22*m+2 else 48*m*m-10*m)
    let EA := if alt then 10*m else 14*m
    let EC := if alt then 20*m else 16*m
    let K := a*(22*m-1)+b*EA+z*(18*m)+z*(18*m-d)
    0<a ∧ 0<b ∧ 0<z ∧ 0<K ∧
      a*(if phase then 18*m-1 else 18*m+1)+b*(18*m-1)+z*(12*m+d-1)+z*(12*m+d-1)=K ∧
      a*(if phase then 8*m+1 else 8*m-1)+b*EC+z*(18*m-d)+z*(18*m)=K := by
  have hsq : m≤m*m := Nat.le_mul_self m
  have h48 : 48*m*m=48*(m*m) := Nat.mul_assoc _ _ _
  have h72 : 72*m*m=72*(m*m) := Nat.mul_assoc _ _ _
  dsimp only
  cases phase <;> cases alt <;> simp only [Bool.false_eq_true,if_false,if_true]
  all_goals
    have hp : 0<(12*m+2-3*d)*(2*m)*(22*m-1) := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have hp' : 0<(12*m+2-3*d)*(10*m)*(22*m-1) := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    refine ⟨Nat.mul_pos (by omega) (by omega),Nat.mul_pos (by omega) (by omega),by omega,by omega,?_,?_⟩
  all_goals
    apply Int.ofNat_inj.mp
    simp only [Int.natCast_add,Int.natCast_mul,
      Int.natCast_sub (show 3*d≤12*m+2 by omega),Int.natCast_sub (show 2≤14*m by omega),
      Int.natCast_sub (show 1≤22*m by omega),Int.natCast_sub (show 1≤18*m by omega),
      Int.natCast_sub (show d≤18*m by omega),Int.natCast_sub (show 1≤12*m+d by omega),
      Int.natCast_sub (show 1≤8*m by omega),Int.natCast_sub (show 30*m≤72*m*m by omega),
      Int.natCast_sub (show 22*m≤48*m*m by omega),Int.natCast_sub (show 10*m≤48*m*m by omega),
      Int.natCast_add,Int.natCast_mul,Int.natCast_one]
    grind

theorem family_of_upper_seeds (m j : Nat) (hm : 0<m) (hm3 : 2≤m) (heven : m%2=0)
    (phase alt : Bool) (wC wE : List (Fin 3))
    (Cseed : SeedProfile m j hm wC (22*m-1) (if phase then 18*m-1 else 18*m+1) (if phase then 8*m+1 else 8*m-1))
    (Eseed : SeedProfile m j hm wE (if alt then 10*m else 14*m)
      (18*m-1) (if alt then 20*m else 16*m)) : UniformFamily m j hm := by
  let d := Nat.gcd (2*m) (2+3*j)
  have hd : d≤2*m := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)
  have hB := QuaternionEvenIntegration.quaternion_low_seed m j (by omega) (by omega) false
  have hM := QuaternionEvenIntegration.quaternion_low_seed m j (by omega) (by omega) true
  dsimp only at hB hM
  have Bseed : QuaternionPrimitive.SeedProfile m j (by omega) (typedB m j false)
      (18*m) (12*m+d-1) (18*m-d) := by
    simpa only [if_false,Bool.false_eq_true,show 18*m=18*m by omega,
      show 12*m+d-1=12*m+d-1 by rfl] using hB
  have Mseed : QuaternionPrimitive.SeedProfile m j (by omega) (typedB m j true)
      (18*m-d) (12*m+d-1) (18*m) := by
    simpa only [if_true,show 18*m=18*m by omega,show 12*m+d-1=12*m+d-1 by rfl] using hM
  let u := if alt then 10*m else 2*m
  let v := if phase then 14*m-2 else 14*m
  let F := 12*m+2-3*d
  let a := F*u
  let b := F*v
  let z := if alt then (if phase then 72*m*m-30*m+2 else 72*m*m+6*m) else (if phase then 48*m*m-22*m+2 else 48*m*m-10*m)
  let EA := if alt then 10*m else 14*m
  let EB := 18*m-1
  let EC := if alt then 20*m else 16*m
  let K := a*(22*m-1)+b*EA+z*(18*m)+z*(18*m-d)
  let family : List (Nat × List (Fin 3)) :=
    [(a,wC),(b,wE),(z,typedB m j false),(z,typedB m j true)]
  have mix := weights m d hm3 hd phase alt
  change 0<a ∧ 0<b ∧ 0<z ∧ 0<K ∧ _=K ∧ _=K at mix
  have balanced (c : Fin 3) : (family.map (fun z => z.1*z.2.count c)).sum=K := by
    have cases : c=0 ∨ c=1 ∨ c=2 := by
      rcases (show c.val=0 ∨ c.val=1 ∨ c.val=2 by omega) with h|h|h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    rcases cases with rfl|rfl|rfl
    all_goals simp only [family,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
      Cseed.2.1,Cseed.2.2.1,Cseed.2.2.2,Eseed.2.1,Eseed.2.2.1,Eseed.2.2.2,
      Bseed.2.1,Bseed.2.2.1,Bseed.2.2.2,Mseed.2.1,Mseed.2.2.1,Mseed.2.2.2,←Nat.add_assoc]
    · rfl
    · exact mix.2.2.2.2.1
    · exact mix.2.2.2.2.2
  have full := quaternion_family_incidence m j (by omega) family K balanced (by
    intro z hz
    simp only [family,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact Cseed.1
    · exact Eseed.1
    · exact Bseed.1
    · exact Mseed.1)
  refine ⟨family,2*K,by have := mix.2.2.2.1; omega,by simp [family],?_,full.1,full.2⟩
  intro z hz
  simp only [family,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact mix.1
  · exact mix.2.1
  · exact mix.2.2.1
  · exact mix.2.2.1

#print axioms weights
#print axioms family_of_upper_seeds
end GillibertFairTraversal.QuaternionTwiceMix
