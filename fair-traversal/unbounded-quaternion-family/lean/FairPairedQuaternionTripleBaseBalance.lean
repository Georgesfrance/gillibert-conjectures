import FairPairedQuaternionTripleBaseProfiles
import FairPairedQuaternionConstantUniform

namespace GillibertFairTraversal.QuaternionTripleBase
open PairedPrimeRouting PairedPhysicalLift CyclicLift QuaternionPrimitive

def which (j : Nat) (k : Fin 3) := Fin.ofNat 9 (3*((j%6)/2)+k.val)
theorem phase_of_which (j : Nat) (odd : j%2=1) (k : Fin 3) : phase (which j k)=j%6 := by
  exact (by decide : ∀ r : Fin 6,r.val%2=1 → ∀ k,phase (Fin.ofNat 9 (3*(r.val/2)+k.val))=r.val)
    ⟨j%6,by omega⟩ (by change j%6%2=1; omega) k

theorem uniform_of_seeds (L j : Nat) (hL : 0<L)
    (seed : ∀ k : Fin 3,let t := which j k
      SeedProfile (3*L) j (by omega) (opened L t) (colours t 0*L) (colours t 1*L-1) (colours t 2*L)) :
    UniformFamily (3*L) j (by omega) := by
  let m := 3*L
  have hm : 0<m := by dsimp [m]; omega
  let w := fun k => opened L (which j k)
  have fact : ∀ r : Fin 6,let t := fun k : Fin 3 => Fin.ofNat 9 (3*(r.val/2)+k.val)
    [colours (t 0) 0,colours (t 0) 1,colours (t 0) 2,colours (t 1) 0,colours (t 1) 1,colours (t 1) 2,
      colours (t 2) 0,colours (t 2) 1,colours (t 2) 2]=[48,54,42,45,45,54,51,45,48] := by decide
  have f := fact ⟨j%6,by omega⟩
  change [colours (which j 0) 0,colours (which j 0) 1,colours (which j 0) 2,
      colours (which j 1) 0,colours (which j 1) 1,colours (which j 1) 2,
      colours (which j 2) 0,colours (which j 2) 1,colours (which j 2) 2]=_ at f
  simp only [List.cons.injEq,and_true] at f
  obtain ⟨a,b,c,d,e,f,g,h,i⟩ := f
  have s0 : SeedProfile m j hm (w 0) (16*m) (18*m-1) (14*m) := by
    simpa only [a,b,c,m,←Nat.mul_assoc] using seed 0
  have s1 : SeedProfile m j hm (w 1) (15*m) (15*m-1) (18*m) := by
    simpa only [d,e,f,m,←Nat.mul_assoc] using seed 1
  have s2 : SeedProfile m j hm (w 2) (17*m) (15*m-1) (16*m) := by
    simpa only [g,h,i,m,←Nat.mul_assoc] using seed 2
  let x := 6*m+4
  let y := 6*m+1
  let z := 6*m-5
  let K := x*(16*m)+y*(15*m)+z*(17*m)
  let fam := [(x,w 0),(y,w 1),(z,w 2)]
  obtain ⟨hx,hy,hz,ht,hr⟩ := QuaternionConstantTours.weights_balance m hm
  have balance (c : Fin 3) : (fam.map (fun t => t.1*t.2.count c)).sum=K := by
    rcases (by decide : ∀ v : Fin 3,v=0 ∨ v=1 ∨ v=2) c with rfl|rfl|rfl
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
  have pos : 0<x*(16*m) := Nat.mul_pos hx (by omega)
  refine ⟨fam,2*K,by dsimp only [K]; omega,by simp [fam],?_,full.1,full.2⟩
  intro t h
  simp only [fam,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact hx
  · exact hy
  · exact hz

#print axioms uniform_of_seeds
end GillibertFairTraversal.QuaternionTripleBase