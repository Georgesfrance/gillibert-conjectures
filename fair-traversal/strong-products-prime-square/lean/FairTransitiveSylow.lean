import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.GroupAction.Transitive
import Mathlib.Data.Set.Card

namespace GillibertFairTraversal
open MulAction

/-- Every Sylow p-subgroup acts transitively on a transitive set of size p^k. -/
theorem sylow_pretransitive_of_prime_power {p k : ℕ} [hp : Fact p.Prime]
    {G X : Type*} [Group G] [Finite G] [Finite X] [MulAction G X]
    [IsPretransitive G X] (order : Nat.card X=p^k) (P : Sylow p G) :
    IsPretransitive P X := by
  classical
  have pos : 0<Nat.card X := order ▸ pow_pos hp.out.pos _
  let x : X := Classical.choice (Nat.card_pos_iff.mp pos).1
  let H := stabilizer G x
  let S := stabilizer P x
  let inc : S →* H :=
    { toFun := fun a=>⟨a.val.val,a.property⟩
      map_one' := rfl
      map_mul' := fun _ _=>rfl }
  have dv : Nat.card S ∣ Nat.card H :=
    Subgroup.card_dvd_of_injective inc (fun _ _ h=>Subtype.ext (Subtype.ext (congrArg (fun a : H=>(a.val : G)) h)))
  obtain ⟨j,hj⟩ := (P.isPGroup'.to_subgroup S).exists_card_eq
  have hg : p^k*Nat.card H=Nat.card G := by
    rw [←order,←index_stabilizer_of_transitive G x]
    exact H.index_mul_card
  have powdvd : p^(k+j) ∣ Nat.card G := by
    rw [←hg,pow_add,←hj]
    exact Nat.mul_dvd_mul_left _ dv
  have large := Nat.le_of_dvd (Nat.card_pos (α:=P)) (P.pow_dvd_card_of_pow_dvd_card powdvd)
  rw [pow_add,←hj,←S.index_mul_card] at large
  have bound : p^k≤S.index := Nat.le_of_mul_le_mul_right large Nat.card_pos
  apply (isPretransitive_iff_orbit_eq_univ (G:=P) x).mpr
  apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
  simpa only [Set.ncard_univ,←index_stabilizer,order] using bound

#print axioms sylow_pretransitive_of_prime_power
end GillibertFairTraversal
