import FairPairedQuaternionFamilyCore
import FairPairedQuaternionUnitPaths

namespace GillibertFairTraversal.PairedPrimeRouting.QuaternionUnitTours
open QuaternionPrimitive

/-- Fair edge coverage in the physical quaternion graph for three primitive tours at odd parameter. -/
theorem odd_uniform_family (m k : Nat) (odd : m%2=1) (ha : Nat.Coprime m (1+4*k)) (hb : Nat.Coprime m (2+3*k)) :
    QuaternionPrimitive.UniformFamily m (2*k+1) (by omega) := by
  have hm : 0<m := by omega
  let w (i : Fin 3) := openWord m (word i)
  have s0 : SeedProfile m (2*k+1) hm (w 0) (16*m) (18*m-1) (14*m) := by
    obtain ⟨p,hi,hs,he⟩ := odd_hamiltonian_paths m k odd ha hb 0
    apply lift_seed m (2*k+1) hm (word 0) _ _ _ p hi hs he
    exact open_profile (word 0) 16 18 14 m hm (by decide) (by decide)
  have s1 : SeedProfile m (2*k+1) hm (w 1) (14*m) (15*m-1) (19*m) := by
    obtain ⟨p,hi,hs,he⟩ := odd_hamiltonian_paths m k odd ha hb 1
    apply lift_seed m (2*k+1) hm (word 1) _ _ _ p hi hs he
    exact open_profile (word 1) 14 15 19 m hm (by decide) (by decide)
  have s2 : SeedProfile m (2*k+1) hm (w 2) (17*m) (15*m-1) (16*m) := by
    obtain ⟨p,hi,hs,he⟩ := odd_hamiltonian_paths m k odd ha hb 2
    apply lift_seed m (2*k+1) hm (word 2) _ _ _ p hi hs he
    exact open_profile (word 2) 17 15 16 m hm (by decide) (by decide)
  let x := 9*m+6
  let y := 6*m+1
  let z := 12*m-7
  let K := x*(16*m)+y*(14*m)+z*(17*m)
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
  have full := quaternion_family_incidence m (2*k+1) hm fam K balance (by
    intro t h
    simp only [fam,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact s0.1
    · exact s1.1
    · exact s2.1)
  have pos : 0<x*(16*m) := Nat.mul_pos hx (by omega)
  refine ⟨fam,2*K,by dsimp only [K]; omega,by simp [fam],?_,full.1,full.2⟩
  intro t h
  simp only [fam,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact hx
  · exact hy
  · exact hz

theorem uniform_family (m : Nat) (odd : m%2=1) :
    QuaternionPrimitive.UniformFamily m 1 (by omega) := by
  apply odd_uniform_family m 0 odd (by simp)
  change Nat.gcd m 2=1
  rw [Nat.gcd_comm,Nat.gcd_rec,odd]
  decide

#print axioms uniform_family
#print axioms odd_uniform_family
end GillibertFairTraversal.PairedPrimeRouting.QuaternionUnitTours
