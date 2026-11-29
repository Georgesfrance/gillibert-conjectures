import FairPairedQuaternionFamilyCore
import FairPairedQuaternionConstantPaths

namespace GillibertFairTraversal.PairedPrimeRouting.QuaternionConstantTours
open QuaternionPrimitive

/-- Fair edge coverage in the physical quaternion graph for three primitive tours at even parameter. -/
private theorem outer_path (m k : Nat) (odd : m%2=1) (a : Fin 3) (outer : a≠1) :
    ∃ p : Fin (m*48) → Physical (2*m),
      (∀ i r,p i=p r → i=r) ∧ (∀ z,∃ i,p i=z) ∧
      ∀ (i : Fin (m*48)) (h : i.val+1<m*48),physicalStep (2*m) (2*k) (by omega) true
        (p i) (letter48 (word a) (CyclicLift.fmod 48 i.val (by decide)))=p ⟨i.val+1,h⟩ := by
  have prim : Nat.Coprime m (displacement m a) := by
    unfold displacement
    split
    · change Nat.gcd m (1+4*m)=1
      simp
    · try simp only [outer,if_false]
      apply Nat.Coprime.coprime_dvd_right (Nat.dvd_mul_left _ 2)
      rw [show 2*((1+7*m)/2)=1+7*m by omega]
      change Nat.gcd m (1+7*m)=1
      simp
  have letters : ∀ b : Fin 3, List.ofFn (fun i => (letter48 (word b) i).val)=digits (word b) := by decide
  apply PairedPhysicalLift.quaternion_primitive_tour_open_path (word a) m (2*k) _ (by omega)
    odd prim _ (letters a) (physical_return m k (by omega) odd a)
  simpa only [Nat.mul_mod_right] using chart a

theorem uniform_of_middle_seed (m k : Nat) (odd : m%2=1) (middle : List (Fin 3))
    (seed : SeedProfile m (2*k) (by omega) middle (15*m) (15*m-1) (18*m)) :
    QuaternionPrimitive.UniformFamily m (2*k) (by omega) := by
  have hm : 0<m := by omega
  let w (i : Fin 3) := openWord m (word i)
  have s0 : SeedProfile m (2*k) hm (w 0) (16*m) (18*m-1) (14*m) := by
    obtain ⟨p,hi,hs,he⟩ := outer_path m k odd 0 (by decide)
    apply lift_seed m (2*k) hm (word 0) _ _ _ p hi hs he
    exact open_profile (word 0) 16 18 14 m hm (by decide) (by decide)
  have s1 := seed
  have s2 : SeedProfile m (2*k) hm (w 2) (17*m) (15*m-1) (16*m) := by
    obtain ⟨p,hi,hs,he⟩ := outer_path m k odd 2 (by decide)
    apply lift_seed m (2*k) hm (word 2) _ _ _ p hi hs he
    exact open_profile (word 2) 17 15 16 m hm (by decide) (by decide)
  let x := 6*m+4
  let y := 6*m+1
  let z := 6*m-5
  let K := x*(16*m)+y*(15*m)+z*(17*m)
  let fam := [(x,w 0),(y,middle),(z,w 2)]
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
  have full := quaternion_family_incidence m (2*k) hm fam K balance (by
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

theorem uniform_family (m k : Nat) (odd : m%2=1) (hc : Nat.Coprime m 3) :
    QuaternionPrimitive.UniformFamily m (2*k) (by omega) := by
  apply uniform_of_middle_seed m k odd (openWord m (word 1))
  obtain ⟨p,hi,hs,he⟩ := hamiltonian_paths m k odd hc 1
  apply lift_seed m (2*k) (by omega) (word 1) _ _ _ p hi hs he
  exact open_profile (word 1) 15 15 18 m (by omega) (by decide) (by decide)

#print axioms uniform_of_middle_seed
#print axioms uniform_family
end GillibertFairTraversal.PairedPrimeRouting.QuaternionConstantTours
