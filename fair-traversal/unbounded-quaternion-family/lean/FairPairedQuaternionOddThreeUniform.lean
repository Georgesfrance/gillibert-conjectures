import FairPairedQuaternionOddThreeTours

namespace GillibertFairTraversal.PairedPrimeRouting.QuaternionOddThree
open QuaternionPrimitive

theorem weights_balance (m : Nat) (hm : 0<m) :
    let x := 9*m+3
    let y := 3*m+5
    let z := 24*m-8
    0<x ∧ 0<y ∧ 0<z ∧
      x*(13*m)+y*(17*m)+z*(17*m)=
        x*(18*m-1)+y*(18*m-1)+z*(15*m-1) ∧
      x*(13*m)+y*(17*m)+z*(17*m)=
        x*(17*m)+y*(13*m)+z*(16*m) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  dsimp
  refine ⟨by omega,by omega,by omega,?_,?_⟩ <;> simp [Nat.mul_succ] <;> grind

theorem odd_three_uniform_family (m j : Nat) (odd : m%2=1) (hj : j%2=1) (hc : Nat.Coprime m (3*j)) :
    QuaternionPrimitive.UniformFamily m j (by omega) := by
  have hm : 0<m := by omega
  let w (i : Fin 3) := openWord m (word i)
  have s0 : SeedProfile m j hm (w 0) (13*m) (18*m-1) (17*m) := by
    obtain ⟨p,hi,hs,he⟩ := hamiltonian_paths m j odd hj hc 0
    apply lift_seed m j hm (word 0) _ _ _ p hi hs he
    exact open_profile (word 0) 13 18 17 m hm (by decide) (by decide)
  have s1 : SeedProfile m j hm (w 1) (17*m) (18*m-1) (13*m) := by
    obtain ⟨p,hi,hs,he⟩ := hamiltonian_paths m j odd hj hc 1
    apply lift_seed m j hm (word 1) _ _ _ p hi hs he
    exact open_profile (word 1) 17 18 13 m hm (by decide) (by decide)
  have s2 : SeedProfile m j hm (w 2) (17*m) (15*m-1) (16*m) := by
    obtain ⟨p,hi,hs,he⟩ := hamiltonian_paths m j odd hj hc 2
    apply lift_seed m j hm (word 2) _ _ _ p hi hs he
    exact open_profile (word 2) 17 15 16 m hm (by decide) (by decide)
  let x := 9*m+3
  let y := 3*m+5
  let z := 24*m-8
  let K := x*(13*m)+y*(17*m)+z*(17*m)
  let fam := [(x,w 0),(y,w 1),(z,w 2)]
  obtain ⟨hx,hy,hz,ht,hr⟩ := weights_balance m hm
  have balance (a : Fin 3) : (fam.map (fun t => t.1*t.2.count a)).sum=K := by
    have cases3 : a=0 ∨ a=1 ∨ a=2 := by
      rcases (show a.val=0 ∨ a.val=1 ∨ a.val=2 by omega) with h|h|h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    rcases cases3 with rfl|rfl|rfl
    all_goals simp only [fam,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
      s0.2.1,s0.2.2.1,s0.2.2.2,s1.2.1,s1.2.2.1,s1.2.2.2,s2.2.1,s2.2.2.1,s2.2.2.2,←Nat.add_assoc]
    · rfl
    · exact ht.symm
    · exact hr.symm
  have full := quaternion_family_incidence m j hm fam K balance (by
    intro t h
    simp only [fam,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact s0.1
    · exact s1.1
    · exact s2.1)
  have pos : 0<x*(13*m) := Nat.mul_pos hx (by omega)
  refine ⟨fam,2*K,by dsimp only [K]; omega,by simp [fam],?_,full.1,full.2⟩
  intro t h
  simp only [fam,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact hx
  · exact hy
  · exact hz

#print axioms weights_balance
#print axioms odd_three_uniform_family
end GillibertFairTraversal.PairedPrimeRouting.QuaternionOddThree
