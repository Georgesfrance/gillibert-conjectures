import FairDihedralRimCycleOrder
import FairDihedralTwoCycleEdgeClasses
import FairCutCycleDeletedPredicateCount
import FairWalkSeedRawClassCount

namespace GillibertFairTraversal.DihedralTwoCycle
open SimpleGraph
open CyclicVoltage OddGPCRT
noncomputable section

variable (m : ℕ) [NeZero m] (hm : 2 ≤ m) (A B : ZMod m) (hAB : IsUnit (B-A))

def rawRimClass (b c : Bool) : Finset (Sym2 (Vertex m)) :=
  (rimClass m A B b c).image Subtype.val

def layerRimPredicate (b b' c' : Bool) (e : Sym2 (DihedralGroup m)) : Prop :=
  e.map (fun h => (b,h)) ∈ rawRimClass m A B b' c'

local instance layerRimPredicate_decidable (b b' c' : Bool) :
    DecidablePred (layerRimPredicate m A B b b' c') :=
  fun _ => Classical.propDecidable _

include hm hAB

theorem raw_rimEdge_iff (b c b' c' : Bool) (i : ZMod m) :
    (rimEdge m A B b c i).val ∈ rawRimClass m A B b' c' ↔ b=b' ∧ c=c' := by
  exact (typed_edge_mem_image_iff (graph m A B) _ _).trans
    (rimEdge_mem_rimClass_iff m A B hm hAB b c b' c' i)

theorem cycleEdge_even (b c : Bool) (j : Fin m) :
    (cyclicEnumerationEdge (by omega)
      (rimCycleOrder m (reflectionIndex A B b c) (rimUnit m A B hAB b c))
      (finProdFinEquiv (j,(0 : Fin 2)))).map (fun h => (b,h))=
      (rimEdge m A B b c ((rimUnit m A B hAB b c : ZMod m)*(j.val : ZMod m))).val := by
  have hj := j.isLt
  have hnext : cyclicNextIndex (by omega) (finProdFinEquiv (j,(0 : Fin 2)))=
      finProdFinEquiv (j,(1 : Fin 2)) := by
    apply Fin.ext
    change (cyclicNextIndex (by omega) (finProdFinEquiv (j,(0 : Fin 2)))).val=1+2*j.val
    simp only [cyclicNextIndex]
    split_ifs <;> simp_all <;> omega
  simp only [cyclicEnumerationEdge,hnext,Sym2.map_mk,rimCycleOrder_even,rimCycleOrder_odd]
  rfl

theorem cycleEdge_odd (b c : Bool) (j : Fin m) :
    (cyclicEnumerationEdge (by omega)
      (rimCycleOrder m (reflectionIndex A B b c) (rimUnit m A B hAB b c))
      (finProdFinEquiv (j,(1 : Fin 2)))).map (fun h => (b,h))=
      (rimEdge m A B b (!c)
        ((rimUnit m A B hAB b c : ZMod m)*((j.val+1 : ℕ) : ZMod m))).val := by
  let u := rimUnit m A B hAB b c
  let z : ZMod m := (u : ZMod m)*((j.val+1 : ℕ) : ZMod m)
  have hnext : rimCycleOrder m (reflectionIndex A B b c) u
      (cyclicNextIndex (by omega) (finProdFinEquiv (j,(1 : Fin 2))))=
      DihedralGroup.r z := by
    by_cases hj : j.val+1 < m
    · have he : cyclicNextIndex (by omega) (finProdFinEquiv (j,(1 : Fin 2)))=
          finProdFinEquiv ((⟨j.val+1,hj⟩ : Fin m),(0 : Fin 2)) := by
        apply Fin.ext
        simp only [cyclicNextIndex]
        split_ifs <;> simp_all <;> omega
      rw [he,rimCycleOrder_even]
    · have hjlast : j.val+1=m := by have := j.isLt; omega
      have he : cyclicNextIndex (by omega) (finProdFinEquiv (j,(1 : Fin 2)))=
          (⟨0,by omega⟩ : Fin (m*2)) := by
        apply Fin.ext
        simp only [cyclicNextIndex]
        split_ifs <;> simp_all <;> omega
      rw [he,rimCycleOrder_first m hm]
      simp only [z,hjlast,ZMod.natCast_self,mul_zero]
  have hcoord : reflectionIndex A B b (!c)-z=
      reflectionIndex A B b c-(u : ZMod m)*(j.val : ZMod m) := by
    dsimp [z,u]
    rw [Nat.cast_add,Nat.cast_one,rimUnit_val]
    ring
  change s((b,rimCycleOrder m (reflectionIndex A B b c) u (finProdFinEquiv (j,1))),
    (b,rimCycleOrder m (reflectionIndex A B b c) u
      (cyclicNextIndex (by omega) (finProdFinEquiv (j,1)))))=
      (rimEdge m A B b (!c) z).val
  rw [rimCycleOrder_odd,hnext]
  change s((b,DihedralGroup.sr (reflectionIndex A B b c-(u : ZMod m)*(j.val : ZMod m))),
      (b,DihedralGroup.r z))=
    s((b,DihedralGroup.r z),(b,DihedralGroup.sr (reflectionIndex A B b (!c)-z)))
  rw [hcoord]
  exact Sym2.eq_swap

theorem finite_cycle_phase_count (r : Fin 2) :
    (Finset.univ.filter fun i : Fin (m*2) => i.val%2=r.val).card=m := by
  classical
  calc
    _ = (Finset.univ : Finset (Fin m)).card := by
      refine Finset.card_bij (fun i _ => (finProdFinEquiv.symm i).1) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_univ _
      · intro i hi j hj he
        have hi2 : (finProdFinEquiv.symm i).2=r := Fin.ext (Finset.mem_filter.mp hi).2
        have hj2 : (finProdFinEquiv.symm j).2=r := Fin.ext (Finset.mem_filter.mp hj).2
        apply finProdFinEquiv.symm.injective
        exact Prod.ext he (hi2.trans hj2.symm)
      · intro j hj
        refine ⟨finProdFinEquiv (j,r),?_,?_⟩
        · apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _,?_⟩
          exact congrArg (fun z : Fin m × Fin 2 => z.2.val)
            (finProdFinEquiv.symm_apply_apply (j,r))
        · exact congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (j,r))
    _ = m := by simp

theorem cyclic_rim_predicate_iff (b c b' c' : Bool) (i : Fin (m*2)) :
    layerRimPredicate m A B b b' c'
      (cyclicEnumerationEdge (by omega)
        (rimCycleOrder m (reflectionIndex A B b c) (rimUnit m A B hAB b c)) i) ↔
      b=b' ∧ (if i.val%2=0 then c else !c)=c' := by
  let j := (finProdFinEquiv.symm i).1
  let r := (finProdFinEquiv.symm i).2
  have hi : finProdFinEquiv (j,r)=i := finProdFinEquiv.apply_symm_apply i
  have hmod : (finProdFinEquiv (j,r)).val%2=r.val :=
    congrArg (fun z : Fin m × Fin 2 => z.2.val)
      (finProdFinEquiv.symm_apply_apply (j,r))
  rw [← hi]
  rw [hmod]
  by_cases hz : r.val=0
  · have hr : r=(0 : Fin 2) := Fin.ext hz
    rw [hr]
    change _ ↔ b=b' ∧ (if 0=0 then c else !c)=c'
    simp only [if_pos rfl,ite_true]
    dsimp only [layerRimPredicate]
    rw [cycleEdge_even m hm A B hAB b c j]
    exact raw_rimEdge_iff m hm A B hAB b c b' c' _
  · have hr : r=(1 : Fin 2) := Fin.ext (by have := r.isLt; omega)
    rw [hr]
    change _ ↔ b=b' ∧ (if 1=0 then c else !c)=c'
    simp only [if_neg (by decide : ¬(1 : ℕ)=0)]
    dsimp only [layerRimPredicate]
    rw [cycleEdge_odd m hm A B hAB b c j]
    exact raw_rimEdge_iff m hm A B hAB b (!c) b' c' _

theorem cyclic_rim_predicate_count (b c b' c' : Bool) :
    (Finset.univ.filter fun i : Fin (m*2) =>
      layerRimPredicate m A B b b' c'
        (cyclicEnumerationEdge (by omega)
          (rimCycleOrder m (reflectionIndex A B b c) (rimUnit m A B hAB b c)) i)).card=
      if b=b' then m else 0 := by
  classical
  have hset : (Finset.univ.filter fun i : Fin (m*2) =>
      layerRimPredicate m A B b b' c'
        (cyclicEnumerationEdge (by omega)
          (rimCycleOrder m (reflectionIndex A B b c) (rimUnit m A B hAB b c)) i))=
      (Finset.univ.filter fun i : Fin (m*2) => b=b' ∧ (if i.val%2=0 then c else !c)=c') := by
    apply Finset.filter_congr
    intro i _
    exact cyclic_rim_predicate_iff m hm A B hAB b c b' c' i
  rw [hset]
  by_cases hb : b=b'
  · rw [if_pos hb]
    let r : Fin 2 := if c=c' then 0 else 1
    have hiff (i : Fin (m*2)) :
        (b=b' ∧ (if i.val%2=0 then c else !c)=c') ↔ i.val%2=r.val := by
      have hmod := Nat.mod_lt i.val (by decide : 0 < 2)
      cases c <;> cases c' <;> simp [hb,r] <;> omega
    simp only [hiff]
    exact finite_cycle_phase_count m hm A B hAB r
  · simp [hb]

theorem cut_rim_predicate_count (b c b' c' : Bool) :
    (Finset.univ.filter fun j : Fin (m*2-1) =>
      layerRimPredicate m A B b b' c'
        (consecutiveEdge (rimCutOrder m hm A B hAB b c) j)).card+
      (if b=b' ∧ c=c' then 1 else 0)=(if b=b' then m else 0) := by
  classical
  have hh := cutCycleOrder_predicate_count_with_deleted (by omega : 2 ≤ m*2)
    (rimCycleOrder m (reflectionIndex A B b c) (rimUnit m A B hAB b c))
    (layerRimPredicate m A B b b' c')
  have hcut : layerRimPredicate m A B b b' c'
      s(rimCycleOrder m (reflectionIndex A B b c) (rimUnit m A B hAB b c) ⟨0,by omega⟩,
        rimCycleOrder m (reflectionIndex A B b c) (rimUnit m A B hAB b c) ⟨1,by omega⟩) ↔
      b=b' ∧ c=c' := by
    rw [rimCycleOrder_first m hm,rimCycleOrder_second m hm]
    have he : s((b,DihedralGroup.r 0),(b,DihedralGroup.sr (reflectionIndex A B b c)))=
        (rimEdge m A B b c 0).val := by simp [rimEdge,r_mul_rimGenerator,rimGenerator]
    change s((b,DihedralGroup.r 0),(b,DihedralGroup.sr (reflectionIndex A B b c))) ∈
      rawRimClass m A B b' c' ↔ _
    rw [he]
    exact raw_rimEdge_iff m hm A B hAB b c b' c' 0
  simp only [hcut,cyclic_rim_predicate_count m hm A B hAB] at hh
  convert hh using 1
  congr 1

#print axioms finite_cycle_phase_count
#print axioms cyclic_rim_predicate_count
#print axioms cut_rim_predicate_count
end
end GillibertFairTraversal.DihedralTwoCycle
