import Mathlib.GroupTheory.PGroup
import Mathlib.Tactic

namespace GillibertFairTraversal.PrimeSquareBlocks
open MulAction Subgroup

theorem exists_central_blocks (p : ℕ) [Fact p.Prime] (P X : Type*) [Group P] [Finite P]
    [Finite X] [MulAction P X] [FaithfulSMul P X] [MulAction.IsPretransitive P X]
    (pg : IsPGroup p P) (card : Nat.card X=p^2) :
    ∃ z : P, z∈Subgroup.center P ∧ orderOf z=p ∧
      (∀ x : X, Nat.card (MulAction.orbit (Subgroup.zpowers z) x)=p) ∧
      Nat.card (Quotient (MulAction.orbitRel (Subgroup.zpowers z) X))=p := by
  classical
  have hp := Fact.out (p:=p.Prime)
  have hX : 1 < Nat.card X := by rw [card]; nlinarith [hp.one_lt]
  let : Nonempty X := Finite.card_pos_iff.mp (by omega)
  let x₀ : X := Classical.arbitrary X
  have surj : Function.Surjective (fun g : P => g • x₀) := fun y => exists_smul_eq P x₀ y
  have cP := Nat.card_le_card_of_surjective _ surj
  let : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  let : Nontrivial (Subgroup.center P) := pg.center_nontrivial
  have cg := pg.of_injective (Subgroup.center P).subtype Subtype.val_injective
  obtain ⟨k,hk,ck⟩ := cg.nontrivial_iff_card.mp inferInstance
  obtain ⟨w,hw⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.center P) p
    (ck ▸ dvd_pow_self _ (Nat.ne_of_gt hk))
  let z : P := w.val
  have hz : orderOf z=p := (Subgroup.orderOf_coe w).trans hw
  let Z := Subgroup.zpowers z
  have cent : Z ≤ Subgroup.center P := Subgroup.zpowers_le.mpr w.prop
  have orbitSize (x : X) : Nat.card (orbit Z x)=p := by
    let f (g : Z) : orbit Z x := ⟨g • x,⟨g,rfl⟩⟩
    have bij : Function.Bijective f := by
      constructor
      · intro g h eq
        have eqx : g.val • x=h.val • x := congrArg Subtype.val eq
        apply Subtype.ext
        apply eq_of_smul_eq_smul (α := X)
        intro y
        obtain ⟨a,rfl⟩ := exists_smul_eq P x y
        calc
          g.val • (a • x) = a • (g.val • x) := by
            rw [← mul_smul, ← mul_smul, (Subgroup.mem_center_iff.mp (cent g.prop) a)]
          _ = a • (h.val • x) := congrArg (a • ·) eqx
          _ = h.val • (a • x) := by
            rw [← mul_smul, ← mul_smul, (Subgroup.mem_center_iff.mp (cent h.prop) a)]
      · rintro ⟨y,g,rfl⟩
        exact ⟨g,rfl⟩
    exact (Nat.card_congr (Equiv.ofBijective f bij)).symm.trans ((Nat.card_zpowers z).trans hz)
  refine ⟨z,w.prop,hz,orbitSize,?_⟩
  let Q := Quotient (MulAction.orbitRel Z X)
  let : Fintype Q := Fintype.ofFinite _
  have count := Nat.card_congr (MulAction.selfEquivSigmaOrbits Z X)
  rw [Nat.card_sigma] at count
  simp only [orbitSize,Finset.sum_const,Finset.card_univ,smul_eq_mul] at count
  change Nat.card Q=p
  rw [Nat.card_eq_fintype_card]
  change Nat.card X=Fintype.card Q*p at count
  rw [card,pow_two] at count
  exact Nat.eq_of_mul_eq_mul_right hp.pos count.symm

#print axioms exists_central_blocks
end GillibertFairTraversal.PrimeSquareBlocks