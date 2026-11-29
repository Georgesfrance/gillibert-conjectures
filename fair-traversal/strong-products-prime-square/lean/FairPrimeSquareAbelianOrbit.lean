import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.GroupAction.Transitive
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Data.Set.Card
import Mathlib.Tactic

namespace GillibertFairTraversal.PrimeSquare
open MulAction

/-- An orbit of p points under a central cyclic subgroup can be enlarged using
one additional generator. Its new size is a power of p strictly above p. -/
theorem abelian_transitive_of_central_orbit
    (p : ℕ) [hp : Fact p.Prime] {P X : Type*} [Group P] [Finite P] [Finite X]
    [MulAction P X] [IsPretransitive P X] (pg : IsPGroup p P)
    (size : Nat.card X=p^2) (x : X) (z : P) (central : z ∈ Subgroup.center P)
    (hz : Nat.card (orbit (Subgroup.zpowers z) x)=p) :
    ∃ K : Subgroup P, IsMulCommutative K ∧ IsPretransitive K X := by
  classical
  let A := orbit (Subgroup.zpowers z) x
  have ca : A.ncard=p := hz
  have large : A.ncard < (Set.univ : Set X).ncard := by
    rw [ca,Set.ncard_univ,size]
    have hp2 := hp.out.two_le
    nlinarith
  obtain ⟨y,_,hy⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard large
  obtain ⟨g,hg⟩ := exists_smul_eq P x y
  let K := Subgroup.closure ({z,g} : Set P)
  have zk : z ∈ K := Subgroup.subset_closure (by simp)
  have gk : g ∈ K := Subgroup.subset_closure (by simp)
  have ab : IsMulCommutative K := by
    apply Subgroup.isMulCommutative_closure
    intro a ha b hb
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · rfl
    · exact (Subgroup.mem_center_iff.mp central _).symm
    · exact Subgroup.mem_center_iff.mp central _
    · rfl
  let B := orbit K x
  have absub : A ⊆ B := by
    rintro w ⟨j,hj⟩
    exact ⟨⟨j.val,Subgroup.zpowers_le_of_mem zk j.property⟩,hj⟩
  have yb : y ∈ B := ⟨⟨g,gk⟩,hg⟩
  have lt : p < B.ncard := by
    rw [←ca]
    exact Set.ncard_lt_ncard (lt_of_le_of_ne absub (fun eq => hy (eq ▸ yb)))
  obtain ⟨k,hk⟩ := (pg.to_subgroup K).card_orbit x
  change B.ncard=p^k at hk
  have le := Set.ncard_le_ncard (Set.subset_univ B)
  rw [Set.ncard_univ,size] at le
  have k2 : 2 ≤ k := by
    by_contra! hk2
    interval_cases k <;> simp_all
  have hi := Nat.pow_le_pow_right hp.out.pos k2
  have eq : B=Set.univ := by
    by_contra ne
    have strict := Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr ne)
    rw [Set.ncard_univ,size,hk] at strict
    omega
  exact ⟨K,ab,(isPretransitive_iff_orbit_eq_univ (G := K) x).mpr eq⟩

#print axioms abelian_transitive_of_central_orbit
end GillibertFairTraversal.PrimeSquare