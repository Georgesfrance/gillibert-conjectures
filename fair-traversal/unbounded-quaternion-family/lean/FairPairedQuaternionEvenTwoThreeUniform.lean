import FairPairedQuaternionEvenTwoThreeTours
import FairPairedQuaternionEvenMUniformFamily

namespace GillibertFairTraversal.QuaternionEvenTwoThreeTours
open PairedPrimeRouting PairedPhysicalLift CyclicLift QuaternionPrimitive QuaternionEvenIntegration

theorem weights (m d : Nat) (hm : 0<m) (hd : d≤2*m) :
    let a := 12*m+2-3*d
    let b := 6*m-2
    let K := a*(20*m)+a*(10*m)+b*(18*m)+b*(18*m-d)
    0<a ∧ 0<b ∧ 0<K ∧
      a*(18*m-1)+a*(18*m-1)+b*(12*m+d-1)+b*(12*m+d-1)=K ∧
      a*(10*m)+a*(20*m)+b*(18*m-d)+b*(18*m)=K := by
  dsimp only
  have hp : 0<(12*m+2-3*d)*(20*m) := Nat.mul_pos (by omega) (by omega)
  refine ⟨by omega,by omega,by omega,?_,?_⟩
  all_goals
    apply Int.ofNat_inj.mp
    simp only [Int.natCast_add,Int.natCast_mul,
      Int.natCast_sub (show 3*d≤12*m+2 by omega),Int.natCast_sub (show 2≤6*m by omega),
      Int.natCast_sub (show 1≤18*m by omega),Int.natCast_sub (show d≤18*m by omega),
      Int.natCast_sub (show 1≤12*m+d by omega),Int.natCast_add,Int.natCast_mul,Int.natCast_one]
    grind

theorem uniform_family (r s j : Nat) (heven : j%2=0) (hthree : j%3≠0) :
    QuaternionPrimitive.UniformFamily (QuaternionTwoThree.size r s) j (QuaternionTwoThree.size_pos r s) := by
  let m := QuaternionTwoThree.size r s
  have hm : 0<m := QuaternionTwoThree.size_pos r s
  have size : m=12*(2^r*3^s) := QuaternionTwoThree.size_multiple r s
  have hmeven : m%2=0 := by omega
  let d := Nat.gcd (2*m) (2+3*j)
  have hd : d≤2*m := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)
  have Cseed : SeedProfile m j hm (openWord m (word 0)) (20*m) (18*m-1) (10*m) := lifted_seeds r s j heven hthree 0
  have Eseed : SeedProfile m j hm (openWord m (word 1)) (10*m) (18*m-1) (20*m) := lifted_seeds r s j heven hthree 1
  have Bseed : SeedProfile m j hm (typedB m j false) (18*m) (12*m+d-1) (18*m-d) := by
    simpa only [Bool.false_eq_true,if_false] using quaternion_low_seed m j hm hmeven false
  have Mseed : SeedProfile m j hm (typedB m j true) (18*m-d) (12*m+d-1) (18*m) := by
    simpa only [if_true] using quaternion_low_seed m j hm hmeven true
  let a := 12*m+2-3*d
  let b := 6*m-2
  let K := a*(20*m)+a*(10*m)+b*(18*m)+b*(18*m-d)
  let family : List (Nat × List (Fin 3)) :=
    [(a,openWord m (word 0)),(a,openWord m (word 1)),(b,typedB m j false),(b,typedB m j true)]
  have mix := weights m d hm hd
  change 0<a ∧ 0<b ∧ 0<K ∧ _=K ∧ _=K at mix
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
    · exact mix.2.2.2.1
    · exact mix.2.2.2.2
  have full := quaternion_family_incidence m j (by omega) family K balanced (by
    intro z hz
    simp only [family,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact Cseed.1
    · exact Eseed.1
    · exact Bseed.1
    · exact Mseed.1)
  refine ⟨family,2*K,by have := mix.2.2.1; omega,by simp [family],?_,full.1,full.2⟩
  intro z hz
  simp only [family,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact mix.1
  · exact mix.1
  · exact mix.2.1
  · exact mix.2.1

#print axioms weights
#print axioms uniform_family
end GillibertFairTraversal.QuaternionEvenTwoThreeTours
