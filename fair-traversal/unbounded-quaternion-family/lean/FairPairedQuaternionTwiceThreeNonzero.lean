import FairPairedQuaternionSymmetricHighMix
import FairPairedQuaternionFiniteQuotient

namespace GillibertFairTraversal.QuaternionTwiceThreeNonzero
open PairedPrimeRouting PairedPhysicalLift CyclicLift QuaternionPrimitive QuaternionEvenTwoThreeTours

theorem three_power_odd (e : Nat) : 3^e%2=1 := by
  induction e with
  | zero => rfl
  | succ n ih => rw [Nat.pow_succ,Nat.mul_mod,ih]

set_option maxRecDepth 20000 in
theorem small_returns : ∀ (i : Fin 2) (k : Fin 12),k.val%2=0 → k.val%3≠0 →
    ∃ t : Fin 6,(digits (word i)).foldl (step 12 k.val true) origin=(0,6*t.val,false) ∧ Nat.Coprime 6 t.val := by decide

theorem seeds (e j : Nat) (hj : j%2=0) (hthree : j%3≠0) (i : Fin 2) :
    SeedProfile (6*3^e) j (by have := Nat.pow_pos (by decide : 0<3) (n:=e); omega)
      (openWord (6*3^e) (word i)) (A i*(6*3^e)) (18*(6*3^e)-1) (Cnt i*(6*3^e)) := by
  let m := 6*3^e
  have hm : 0<m := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have odd := three_power_odd e
  have div : 6∣m := ⟨3^e,rfl⟩
  have support : m∣6^(e+1) := by
    refine ⟨2^e,?_⟩
    have hpow : 6^e=2^e*3^e := Nat.mul_pow 2 3 e
    rw [Nat.pow_succ,hpow]
    dsimp only [m]
    grind
  have central : (if true then 3*(2*m)/2 else 0)%(3*(2*6))=
      (if true then 3*(2*6)/2 else 0)%(3*(2*6)) := by
    dsimp only [m]
    change (3*(2*(6*3^e))/2)%36=18
    omega
  have ch : ChartFor (j%2) (word i) := by rw [hj];exact chart i
  have letters : ∀ i : Fin 2,List.ofFn (fun k => (letter48 (word i) k).val)=digits (word i) := by decide
  have counts : ∀ i : Fin 2,profile (RowWord 1 (word i))=[A i,18,Cnt i] := by decide
  have cut : ∀ i : Fin 2,(letter48 (word i) 47).val=1 := by decide
  apply QuaternionFiniteQuotient.lift_seed_of_quotient 6 m (e+1) j (by decide) hm (by dsimp only [m];omega)
    div support true central (word i) _ _ _ ch (letters i) (counts i) (cut i)
  obtain ⟨t,ht,hcop⟩ := small_returns i ⟨j%12,Nat.mod_lt _ (by decide)⟩
    (by change (j%12)%2=0;omega) (by change (j%12)%3≠0;omega)
  exact ⟨t.val,ht,hcop⟩

theorem uniform_family (e j : Nat) (hj : j%2=0) (hthree : j%3≠0) :
    UniformFamily (6*3^e) j (by have := Nat.pow_pos (by decide : 0<3) (n:=e);omega) := by
  have hm : 0<6*3^e := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  exact QuaternionSymmetricHighMix.family_of_two_highs _ j hm (by omega) _ _
    (seeds e j hj hthree 0) (seeds e j hj hthree 1)

#print axioms seeds
#print axioms uniform_family
end GillibertFairTraversal.QuaternionTwiceThreeNonzero
