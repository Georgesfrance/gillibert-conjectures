import FairPairedQuaternionTripleBaseCharts

namespace GillibertFairTraversal.QuaternionTripleBase
open PairedPrimeRouting PairedPhysicalLift CyclicLift QuaternionPrimitive UniformVoltage

theorem primitive_return (L j : Nat) (odd : L%2=1) (i : Fin 9) :
    ∃ u : Nat,Nat.Coprime L u ∧
      (word i).foldl (step (2*(3*L)) j true) origin=(0,(18*u)%(18*L),false) := by
  let a := cc i / 9
  let z := a+(L:Int)*half i
  have data := (by decide : ∀ i : Fin 9,cc i=9*(cc i/9) ∧
      ((cc i/9)+half i)%2=0 ∧ 0<(cc i/9).natAbs ∧ (cc i/9).natAbs≤2) i
  have par : z%2=0 := by
    have e : (L:Int)=1+2*((L/2:Nat):Int) := by
      have e := Nat.mod_add_div L 2
      rw [odd] at e
      exact_mod_cast e.symm
    have h : z=(a+half i)+2*((L/2:Nat)*half i) := by
      dsimp only [z]; rw [e]; grind only
    rw [h,Int.add_mul_emod_self_left]; exact data.2.1
  let u := ((z/2)%(L:Int)).toNat
  have lp : 0<L := by omega
  have um : (u:Int)=z/2%(L:Int) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  let q := z/2/(L:Int)
  have eq : a=2*(u:Int)+(L:Int)*(2*q-half i) := by
    have e := Int.emod_add_mul_ediv (z/2) (L:Int)
    change z/2%(L:Int)+(L:Int)*q=z/2 at e
    rw [←um] at e
    have zz : 2*(z/2)=z := by omega
    dsimp only [z] at zz
    grind only
  have cop : Nat.Coprime L u := by
    let d := Nat.gcd L u
    have dl : d ∣ L := Nat.gcd_dvd_left _ _
    have du : d ∣ u := Nat.gcd_dvd_right _ _
    have da : (d:Int) ∣ a := by
      obtain ⟨x,hx⟩ := dl
      obtain ⟨y,hy⟩ := du
      refine ⟨2*(y:Int)+(x:Int)*(2*q-half i),?_⟩
      rw [eq,hx,hy]
      push_cast
      grind only
    have ddiv : d ∣ a.natAbs := Int.natAbs_dvd_natAbs.mpr da
    have le := Nat.le_of_dvd data.2.2.1 ddiv
    have poss := data.2.2.2
    change d≤a.natAbs at le
    change a.natAbs≤2 at poss
    have dp := Nat.pos_of_dvd_of_pos dl lp
    change d=1
    by_cases h : d=2
    · rw [h] at dl; have := Nat.mod_eq_zero_of_dvd dl; omega
    · omega
  refine ⟨u,cop,?_⟩
  have fold := trace_fold_decodes (3*L) j (by omega) true (word i) (by
    intro c hc
    change c ∈ List.ofFn _ at hc
    obtain ⟨k,h⟩ := List.mem_ofFn.mp hc
    exact h ▸ (letter i k).isLt) traceOrigin
  rw [(dataFacts i).1] at fold
  have zero : UniformVoltage.decode (3*L) (expand (3*L) j traceOrigin)=origin := rfl
  rw [←zero,←fold]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rfl
  rotate_left
  · rfl
  change ((cc i+3*(j:Int)*0+3*((3*L:Nat):Int)*half i)%(6*((3*L:Nat):Int))).toNat=(18*u)%(18*L)
  have height : cc i+3*(j:Int)*0+3*((3*L:Nat):Int)*half i=18*(z/2) := by
    have zz : 2*(z/2)=z := by omega
    have ea : cc i=9*a := data.1
    dsimp only [z] at zz
    push_cast
    grind only
  rw [height,show 6*((3*L:Nat):Int)=18*(L:Int) by push_cast; grind only,
    Int.mul_emod_mul_of_pos _ _ (by decide : (0:Int)<18),←um]
  have ult : u<L := by have lt := Int.emod_lt_of_pos (z/2) (by omega : 0<(L:Int)); omega
  rw [Nat.mod_eq_of_lt (by omega)]
  exact congrArg Int.toNat (Int.natCast_mul 18 u).symm

#print axioms primitive_return
end GillibertFairTraversal.QuaternionTripleBase