import FairPairedQuaternionSplitBaseTours
import FairPairedQuaternionFamilyCore

namespace GillibertFairTraversal.PairedPhysicalLift.QuaternionSplitBase
open PairedPrimeRouting CyclicLift QuaternionPrimitive

theorem quaternion_E_seed (m j : Nat) (hm : 0<m) (heven : m%2=0)
    (hc : Nat.Coprime m (3+8*j)) :
    QuaternionPrimitive.SeedProfile m j hm (openWord m E) (14*m) (18*m-1) (16*m) := by
  obtain ⟨p,hi,hs,he⟩ := quaternion_E_open_path m j hm heven hc
  apply QuaternionPrimitive.lift_seed m j hm E _ _ _ p hi hs he
  simpa only [openWord,PairedPrimitive.openWord,List.map_map,Function.comp_def,EPathWord]
    using E_path_profile m hm

theorem quaternion_C_seed (m j : Nat) (hm : 0<m) (heven : m%2=0)
    (hj : j%2=0) (hc : Nat.Coprime m (3+m/2)) :
    QuaternionPrimitive.SeedProfile m j hm (openWord m C) (22*m) (18*m) (8*m-1) := by
  obtain ⟨p,hi,hs,he⟩ := quaternion_C_open_path m j hm heven hj hc
  apply QuaternionPrimitive.lift_seed m j hm C _ _ _ p hi hs he
  simpa only [openWord,PairedPrimitive.openWord,List.map_map,Function.comp_def,CPathWord]
    using C_path_profile m hm

/-- The upper half of the four-word construction for even m. The remaining
inputs here are genuine lower Hamilton seeds, not a final Fair premise. -/
theorem quaternion_uniform_family_of_B_pair (m j d : Nat) (hm : 0<m) (heven : m%2=0)
    (hd : 0<d) (hdm : d≤2*m) (hj : j%2=0)
    (hC : Nat.Coprime m (3+m/2)) (hE : Nat.Coprime m (3+8*j))
    (low mirror : List (Fin 3))
    (hB : QuaternionPrimitive.SeedProfile m j hm low (18*m) (12*m+d-1) (18*m-d))
    (hM : QuaternionPrimitive.SeedProfile m j hm mirror (18*m-d) (12*m+d-1) (18*m)) :
    QuaternionPrimitive.UniformFamily m j hm := by
  have Cseed := quaternion_C_seed m j hm heven hj hC
  have Eseed := quaternion_E_seed m j hm heven hE
  obtain ⟨c,e,b,k,pc,pe,pb,pk,eq0,eq1,eq2⟩ := PairedPrimitive.four_seed_weights m d hm hd hdm
  let family : List (Nat × List (Fin 3)) := [(c,openWord m C),(e,openWord m E),(b,low),(b,mirror)]
  have balanced (a : Fin 3) : (family.map (fun z => z.1*z.2.count a)).sum=k := by
    have cases : a=0 ∨ a=1 ∨ a=2 := by
      rcases (show a.val=0 ∨ a.val=1 ∨ a.val=2 by omega) with h|h|h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    rcases cases with rfl|rfl|rfl
    all_goals simp only [family,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
      Cseed.2.1,Cseed.2.2.1,Cseed.2.2.2,Eseed.2.1,Eseed.2.2.1,Eseed.2.2.2,
      hB.2.1,hB.2.2.1,hB.2.2.2,hM.2.1,hM.2.2.1,hM.2.2.2]
    · simpa only [Nat.add_assoc] using eq0
    · simpa only [Nat.add_assoc] using eq1
    · simpa only [Nat.add_assoc] using eq2
  have full := QuaternionPrimitive.quaternion_family_incidence m j hm family k balanced (by
    intro z hz
    simp only [family,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact Cseed.1
    · exact Eseed.1
    · exact hB.1
    · exact hM.1)
  refine ⟨family,2*k,by omega,by simp [family],?_,full.1,full.2⟩
  intro z hz
  simp only [family,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact pc
  · exact pe
  · exact pb
  · exact pb

#print axioms quaternion_E_seed
#print axioms quaternion_C_seed
#print axioms quaternion_uniform_family_of_B_pair
end GillibertFairTraversal.PairedPhysicalLift.QuaternionSplitBase
