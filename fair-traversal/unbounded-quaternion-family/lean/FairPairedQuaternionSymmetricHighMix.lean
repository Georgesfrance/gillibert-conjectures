import FairPairedQuaternionEvenTwoThreeUniform

namespace GillibertFairTraversal.QuaternionSymmetricHighMix
open PairedPrimeRouting PairedPhysicalLift CyclicLift QuaternionPrimitive QuaternionEvenIntegration

theorem family_of_two_highs (m j : Nat) (hm : 0<m) (hmeven : m%2=0) (u v : List (Fin 3))
    (Cseed : SeedProfile m j hm u (20*m) (18*m-1) (10*m))
    (Eseed : SeedProfile m j hm v (10*m) (18*m-1) (20*m)) : UniformFamily m j hm := by
  let d := Nat.gcd (2*m) (2+3*j)
  have hd : d≤2*m := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)
  have Bseed : SeedProfile m j hm (typedB m j false) (18*m) (12*m+d-1) (18*m-d) := by
    simpa only [Bool.false_eq_true,if_false] using quaternion_low_seed m j hm hmeven false
  have Mseed : SeedProfile m j hm (typedB m j true) (18*m-d) (12*m+d-1) (18*m) := by
    simpa only [if_true] using quaternion_low_seed m j hm hmeven true
  let a := 12*m+2-3*d
  let b := 6*m-2
  let K := a*(20*m)+a*(10*m)+b*(18*m)+b*(18*m-d)
  let family : List (Nat × List (Fin 3)) :=
    [(a,u),(a,v),(b,typedB m j false),(b,typedB m j true)]
  have mix := QuaternionEvenTwoThreeTours.weights m d hm hd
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

#print axioms family_of_two_highs
end GillibertFairTraversal.QuaternionSymmetricHighMix
