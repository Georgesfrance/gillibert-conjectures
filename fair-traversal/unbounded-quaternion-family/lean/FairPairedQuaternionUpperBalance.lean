import FairPairedQuaternionEvenMUniformFamily

namespace GillibertFairTraversal.QuaternionUpperBalance
open PairedPrimeRouting PairedPhysicalLift CyclicLift QuaternionPrimitive QuaternionEvenIntegration

def countAt (family : List (Nat × List (Fin 3))) (c : Fin 3) :=
  (family.map (fun z => z.1*z.2.count c)).sum

private theorem scale (k : Nat) (family : List (Nat × List (Fin 3))) (c : Fin 3) :
    countAt (family.map (fun z => (k*z.1,z.2))) c=k*countAt family c := by
  induction family with
  | nil => simp [countAt]
  | cons a l ih =>
    simp only [countAt,List.map_cons,List.sum_cons,Nat.mul_add,←Nat.mul_assoc] at ih ⊢
    rw [ih]

/-- For every even fibre size the two complementary lower Hamilton paths
complete any positive collection of upper paths with equal outer-colour
counts and an excess of middle-colour edges. -/
theorem uniform_of_upper_collection (m j : Nat) (hm : 0<m) (even : m%2=0)
    (upper : List (Nat × List (Fin 3)))
    (positive : ∀ z ∈ upper,0<z.1)
    (spans : ∀ z ∈ upper,∃ s,(z.2.scanl (physicalStep (2*m) j (by omega) true) s).Nodup ∧
      ∀ x,x∈z.2.scanl (physicalStep (2*m) j (by omega) true) s)
    (outer : countAt upper 0=countAt upper 2) (excess : countAt upper 0<countAt upper 1) :
    UniformFamily m j hm := by
  let d := Nat.gcd (2*m) (2+3*j)
  have hd : d≤2*m := Nat.gcd_le_left _ (by omega)
  let a := 12*m+2-3*d
  let b := countAt upper 1-countAt upper 0
  have pa : 0<a := by dsimp only [a]; omega
  have pb : 0<b := Nat.sub_pos_of_lt excess
  let U := upper.map (fun z => (a*z.1,z.2))
  let v := typedB m j false
  let w := typedB m j true
  have hv : SeedProfile m j hm v (18*m) (12*m+d-1) (18*m-d) := quaternion_low_seed m j hm even false
  have hw : SeedProfile m j hm w (18*m-d) (12*m+d-1) (18*m) := quaternion_low_seed m j hm even true
  let family := U++[(b,v),(b,w)]
  let K := a*countAt upper 0+b*(18*m)+b*(18*m-d)
  have scaleU (c : Fin 3) : countAt U c=a*countAt upper c := scale _ _ _
  have formula (c : Fin 3) : countAt family c=a*countAt upper c+b*v.count c+b*w.count c := by
    have spl : countAt family c=countAt U c+(b*v.count c+b*w.count c) := by
      simp [family,countAt]
    rw [spl,scaleU,Nat.add_assoc]
  have bal (c : Fin 3) : countAt family c=K := by
    rw [formula]
    have cs := (by decide : ∀ k : Fin 3,k=0 ∨ k=1 ∨ k=2) c
    rcases cs with rfl|rfl|rfl
    · rw [hv.2.1,hw.2.1]
    · rw [hv.2.2.1,hw.2.2.1]
      have sum : countAt upper 1=countAt upper 0+b := by dsimp only [b]; omega
      have gap : a+2*(12*m+d-1)=18*m+(18*m-d) := by dsimp only [a]; omega
      dsimp only [K]
      rw [sum]
      grind only
    · dsimp only [K]
      rw [hv.2.2.2,hw.2.2.2,←outer]
      omega
  have members (z : Nat × List (Fin 3)) (hz : z∈family) :
      (∃ t∈upper,z=(a*t.1,t.2)) ∨ z=(b,v) ∨ z=(b,w) := by
    simpa only [family,U,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,
      or_false,eq_comm (a:=z)] using hz
  have full := quaternion_family_incidence m j hm family K bal (by
    intro z hz
    rcases members z hz with ⟨t,ht,rfl⟩|rfl|rfl
    · exact spans t ht
    · exact hv.1
    · exact hw.1)
  have pos : 0<b*(18*m) := Nat.mul_pos pb (by omega)
  refine ⟨family,2*K,by dsimp only [K]; omega,by simp [family],?_,full.1,full.2⟩
  intro z hz
  rcases members z hz with ⟨t,ht,rfl⟩|rfl|rfl
  · exact Nat.mul_pos pa (positive t ht)
  · exact pb
  · exact pb

#print axioms uniform_of_upper_collection
end GillibertFairTraversal.QuaternionUpperBalance