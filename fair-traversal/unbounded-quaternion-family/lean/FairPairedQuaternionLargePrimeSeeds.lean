import FairPairedQuaternionLargePrimeCharts
import FairPairedQuaternionSplitBaseSeeds
import FairPairedQuaternionPrimePowers

namespace GillibertFairTraversal.QuaternionLargePrime
open PairedPrimeRouting PairedPhysicalLift CyclicLift QuaternionPrimitive UniformVoltage
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

theorem seed_from_trace (p r s j : Nat) (prime : QuaternionPrimePowers.Prime p)
    (w : String) (red green blue : Nat) (aa bb hh : Int)
    (chart : ChartFor (j%2) w)
    (letters : List.ofFn (fun k => (letter48 w k).val)=digits w)
    (counts : profile (RowWord 1 w)=[red,green,blue]) (last : (letter48 w 47).val=1)
    (valid : (digits w).all (· <3)=true)
    (trace : (digits w).foldl (traceStep true) traceOrigin=⟨0,3*aa,bb,hh,false⟩)
    (par : (aa+bb*(j:Int))%4=2) (hp : ¬ (p:Int) ∣ aa+bb*(j:Int)) :
    let m := size p r s
    SeedProfile m j (size_pos p r s (by have := prime.1; omega)) (openWord m w)
      (red*m) (green*m-1) (blue*m) := by
  intro m
  have hm : 0<m := size_pos p r s (by have := prime.1; omega)
  have em : m=4*p*(2^r*p^s) := size_eq p r s
  have mf : (m:Int)%4=0 := by
    rw [em]; push_cast; simp [Int.mul_assoc]
  let a := aa+bb*(j:Int)
  let z := a+(m:Int)*hh
  have z4 : z%4=2 := by simp [z,Int.add_emod,Int.mul_emod,mf,a,par]
  let u := ((z/2)%(m:Int)).toNat
  have um : (u:Int)=z/2%(m:Int) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  let q := z/2/(m:Int)
  have eq : a=2*(u:Int)+(m:Int)*(2*q-hh) := by
    have e := Int.emod_add_mul_ediv (z/2) (m:Int)
    change z/2%(m:Int)+(m:Int)*q=z/2 at e
    rw [←um] at e
    have zz : 2*(z/2)=z := by omega
    dsimp only [z] at zz
    grind
  have uodd : u%2=1 := by
    have e := congrArg (fun x : Int => x%4) eq
    change a%4=(2*(u:Int)+(m:Int)*(2*q-hh))%4 at e
    rw [Int.add_emod (2*(u:Int)),Int.mul_emod (m:Int),mf] at e
    change a%4=2 at par
    omega
  have cp : Nat.Coprime p u := by
    apply QuaternionPrimePowers.coprime_of_nondivisor prime
    rintro ⟨v,ev⟩
    apply hp
    refine ⟨2*(v:Int)+4*((2^r*p^s:Nat):Int)*(2*q-hh),?_⟩
    change a=_
    rw [eq,ev,em]
    push_cast
    grind
  have c2 : Nat.Coprime 2 u := by change Nat.gcd 2 u=1; rw [Nat.gcd_rec,uodd]; simp
  have cop : Nat.Coprime m u := (c2.pow_left _).mul_left (cp.pow_left _)
  have fold := trace_fold_decodes m j hm true (digits w)
    (fun c hc => of_decide_eq_true (List.all_eq_true.mp valid c hc)) traceOrigin
  rw [trace] at fold
  have ret : (digits w).foldl (step (2*m) j true) origin=(0,(6*u)%(6*m),false) := by
    have zero : UniformVoltage.decode m (expand m j traceOrigin)=origin := rfl
    rw [←zero,←fold]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rfl
    rotate_left
    · rfl
    change ((3*aa+3*(j:Int)*bb+3*(m:Int)*hh)%(6*(m:Int))).toNat=(6*u)%(6*m)
    have height : 3*aa+3*(j:Int)*bb+3*(m:Int)*hh=6*(z/2) := by
      have h : 2*(z/2)=z := by omega
      calc
        _ = 3*z := by dsimp only [z,a]; simp only [Int.mul_add,←Int.mul_assoc]; grind only
        _ = _ := by omega
    rw [height,Int.mul_emod_mul_of_pos _ _ (by decide : (0:Int)<6),←um]
    have ult : u<m := by have lt := Int.emod_lt_of_pos (z/2) (by omega : 0<(m:Int)); omega
    rw [Nat.mod_eq_of_lt (by omega)]
    exact congrArg Int.toNat (Int.natCast_mul 6 u).symm
  obtain ⟨path,hi,hs,he⟩ := QuaternionSplitBase.quaternion_tour_open_path_of_residue w m j u hm
    (by omega) cop chart letters ret
  exact lift_seed m j hm w _ _ _ path hi hs he (open_profile _ _ _ _ m hm counts last)

theorem seed (p r s j : Nat) (prime : QuaternionPrimePowers.Prime p) (hj : j%2=1) (i : Fin 9)
    (par : linear i j%4=2) (hp : ¬ (p:Int) ∣ linear i j) :
    let m := size p r s
    SeedProfile m j (size_pos p r s (by have := prime.1; omega)) (openWord m (word i))
      (colourCount i 0*m) (colourCount i 1*m-1) (colourCount i 2*m) := by
  obtain ⟨l,c,k,v,t⟩ := dataFacts i
  exact seed_from_trace p r s j prime _ _ _ _ _ _ _ (hj ▸ chart i) l c k v t par hp

#print axioms seed_from_trace
#print axioms seed
end GillibertFairTraversal.QuaternionLargePrime