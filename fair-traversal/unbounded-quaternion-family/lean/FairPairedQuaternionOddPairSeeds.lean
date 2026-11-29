import FairPairedQuaternionOddPairCharts
import FairPairedQuaternionSplitBaseSeeds
import FairPairedQuaternionPrimePowers

namespace GillibertFairTraversal.QuaternionOddPairTours
open PairedPrimeRouting PairedPhysicalLift CyclicLift QuaternionPrimitive UniformVoltage
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

theorem seed_coprime (m j : Nat) (odd : m%2=1)
    (w : String) (red green blue : Nat) (aa bb hh : Int)
    (chart : ChartFor (j%2) w)
    (letters : List.ofFn (fun k => (letter48 w k).val)=digits w)
    (counts : profile (RowWord 1 w)=[red,green,blue]) (last : (letter48 w 47).val=1)
    (valid : (digits w).all (· <3)=true)
    (trace : (digits w).foldl (traceStep true) traceOrigin=⟨0,3*aa,bb,hh,false⟩)
    (par : (aa+bb*(j:Int)+(m:Int)*hh)%2=0) (hp : Nat.Coprime m (aa+bb*(j:Int)).natAbs) :
    SeedProfile m j (by omega) (openWord m w)
      (red*m) (green*m-1) (blue*m) := by
  have hm : 0<m := by omega
  let a := aa+bb*(j:Int)
  let z := a+(m:Int)*hh
  have z2 : z%2=0 := par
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
  have cop : Nat.Coprime m u := by
    let d := Nat.gcd m u
    have dm : d ∣ m := Nat.gcd_dvd_left _ _
    have du : d ∣ u := Nat.gcd_dvd_right _ _
    have da : (d:Int) ∣ a := by
      obtain ⟨x,hx⟩ := dm
      obtain ⟨y,hy⟩ := du
      refine ⟨2*(y:Int)+(x:Int)*(2*q-hh),?_⟩
      rw [eq,hx,hy]
      push_cast
      grind only
    have dv := Nat.dvd_gcd dm (Int.natAbs_dvd_natAbs.mpr da)
    change d ∣ Nat.gcd m (aa+bb*(j:Int)).natAbs at dv
    rw [hp] at dv
    exact Nat.eq_one_of_dvd_one dv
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
  obtain ⟨path,hi,hs,he⟩ := quaternion_primitive_tour_open_path w m j u hm
    odd cop chart letters ret
  exact lift_seed m j hm w _ _ _ path hi hs he (open_profile _ _ _ _ m hm counts last)


#print axioms seed_coprime
end GillibertFairTraversal.QuaternionOddPairTours
