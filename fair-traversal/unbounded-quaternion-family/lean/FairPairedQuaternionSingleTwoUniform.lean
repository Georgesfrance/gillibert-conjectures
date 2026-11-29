import FairPairedQuaternionCompositeSeeds
import FairPairedQuaternionSingleTwoSeeds
import FairPairedQuaternionSingleTwoChoice
import FairPairedQuaternionUpperBalance

namespace GillibertFairTraversal.QuaternionSingleTwo
open PairedPrimeRouting PairedPhysicalLift CyclicLift QuaternionPrimitive QuaternionUpperBalance

private def x (g : Fin 5) := counts (pair g false) 2-counts (pair g false) 0
private def y (g : Fin 5) := counts (pair g true) 0-counts (pair g true) 2

private theorem balance (m : Nat) (hm : 0<m) (g : Fin 5) :
    let f := fun c : Fin 3 => x g*(counts (pair g true) c*m-(if c=1 then 1 else 0))+
      y g*(counts (pair g false) c*m-(if c=1 then 1 else 0))
    f 0=f 2 ∧ f 0<f 1 := by
  have h := (by decide : ∀ k : Fin 5,k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4) g
  rcases h with rfl|rfl|rfl|rfl|rfl
  · change 10*(18*m)+9*(10*m)=10*(9*m)+9*(20*m) ∧ 10*(18*m)+9*(10*m)<10*(21*m-1)+9*(18*m-1)
    constructor <;> omega
  · change 2*(16*m)+2*(14*m)=2*(14*m)+2*(16*m) ∧ 2*(16*m)+2*(14*m)<2*(18*m-1)+2*(18*m-1)
    constructor <;> omega
  · change 5*(16*m)+2*(14*m)=5*(14*m)+2*(19*m) ∧ 5*(16*m)+2*(14*m)<5*(18*m-1)+2*(15*m-1)
    constructor <;> omega
  · change 2*(20*m)+7*(14*m)=2*(13*m)+7*(16*m) ∧ 2*(20*m)+7*(14*m)<2*(15*m-1)+7*(18*m-1)
    constructor <;> omega
  · change 10*(22*m)+17*(10*m)=10*(5*m)+17*(20*m) ∧ 10*(22*m)+17*(10*m)<10*(21*m-1)+17*(18*m-1)
    constructor <;> omega

private theorem uniform_of_seeds (m j : Nat) (hm : 0<m) (even : m%2=0) (g : Fin 5)
    (w : Bool → List (Fin 3))
    (h : ∀ b,SeedProfile m j hm (w b) (counts (pair g b) 0*m)
      (counts (pair g b) 1*m-1) (counts (pair g b) 2*m)) :
    UniformFamily m j hm := by
  let upper := [(x g,w true),(y g,w false)]
  have pos := (by decide : ∀ k : Fin 5,0<x k ∧ 0<y k) g
  apply uniform_of_upper_collection m j hm even upper
  · intro z hz
    simp only [upper,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    · exact pos.1
    · exact pos.2
  · intro z hz
    simp only [upper,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    · exact (h true).1
    · exact (h false).1
  · change x g*((w true).count 0)+y g*((w false).count 0)+0=_
    simp [upper,countAt,(h true).2.1,(h false).2.1,(h true).2.2.2,(h false).2.2.2]
    exact (balance m hm g).1
  · simpa [upper,countAt,(h true).2.1,(h false).2.1,(h true).2.2.1,(h false).2.2.1] using (balance m hm g).2

theorem uniform_odd_parameter (p s j : Nat) (prime : QuaternionPrimePowers.Prime p)
    (odd : p%2=1) (hj : j%2=1) (good : p≠3 ∨ j%3≠0) :
    UniformFamily (size p s) j (size_pos p s (by have := prime.1; omega)) := by
  obtain ⟨g,ok⟩ := select_pair p j prime odd hj good
  let m := size p s
  have hm : 0<m := size_pos p s (by have := prime.1; omega)
  let w := fun b => openWord m (word (pair g b))
  have h (b : Bool) := seed p s j prime odd hj (pair g b) (ok b).1 (ok b).2
  exact uniform_of_seeds m j hm (by dsimp [m,size]; omega) g w h

theorem uniform_composite_criterion (n j : Nat) (odd : n%2=1) (hj : j%2=1) (g : Fin 5)
    (ok : ∀ b, let i := pair g b
      (lin i j+2*twist i)%4=2 ∧ Nat.Coprime n (lin i j).natAbs) :
    UniformFamily (2*n) j (by omega) := by
  apply uniform_of_seeds (2*n) j (by omega) (by omega) g (fun b => openWord (2*n) (word (pair g b)))
  intro b
  let i := pair g b
  obtain ⟨l,c,k,v,t⟩ := dataFacts i
  exact seed_coprime n j odd _ _ _ _ _ _ _ (hj ▸ chart i) l c k v t (ok b).1 (ok b).2

#print axioms uniform_composite_criterion
#print axioms uniform_odd_parameter
end GillibertFairTraversal.QuaternionSingleTwo