import FairCyclicVoltageHighProjection
import FairCyclicVoltageLowCounts
import FairCyclicVoltagePathReverse

namespace GillibertFairTraversal.CyclicVoltage
open SimpleGraph

/- SOURCE ONLY: actual vertical seed counts, then q/reverse cancellation
of the parity imbalance. No vertical coverage count is supplied. -/
theorem highConsecutiveEdge_vertical_iff {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {p : ℕ} [NeZero p]
    (α : V → V → ZMod p) {u v : V} (q : H.Walk u v)
    (hq : q.IsHamiltonian) (hn : 2 ≤ q.support.length)
    (k : ℕ) (hk : k+1 < p*q.support.length) (x : V) :
    (s(highVertexOrder α q hq ⟨k,by omega⟩,
      highVertexOrder α q hq ⟨k+1,hk⟩)).map Prod.fst=s(x,x) ↔
      k%q.support.length+1=q.support.length ∧
        (if (k/q.support.length)%2=0 then v else u)=x := by
  simp only [Sym2.map_mk,highVertexOrder_fst α q hq hn]
  let n := q.support.length
  have hlen : n=q.length+1 := Walk.length_support q
  by_cases hinside : k%n+1 < n
  · have hne : q.getVert (highColumnNat n k)≠q.getVert (highColumnNat n (k+1)) := by
      intro heq
      let i : Fin n := ⟨highColumnNat n k,highColumnNat_lt n k hn⟩
      let j : Fin n := ⟨highColumnNat n (k+1),highColumnNat_lt n (k+1) hn⟩
      have hh : i=j := hq.getVertEquiv.injective heq
      exact highColumnNat_inside_ne n k hn hinside (congrArg Fin.val hh)
    constructor
    · intro he
      rcases Sym2.eq_iff.mp he with h | h <;> exact (hne (h.1.trans h.2.symm)).elim
    · intro h
      change k%n+1=n ∧ _ at h
      omega
  · have hlast : k%n+1=n := by
      have hh := Nat.mod_lt k (by omega : 0 < n)
      omega
    have hstay := highColumnNat_boundary_stays n k hn hlast
    have hpoint : q.getVert (highColumnNat n k)=
        (if (k/n)%2=0 then v else u) := by
      rw [highColumnNat_boundary_value n k hn hlast]
      by_cases h : (k/n)%2=0
      · rw [if_pos h,if_pos h]
        have hh : n-1=q.length := by omega
        rw [hh,Walk.getVert_length]
      · rw [if_neg h,if_neg h,Walk.getVert_zero]
    change s(q.getVert (highColumnNat n k),q.getVert (highColumnNat n (k+1)))=s(x,x) ↔
      k%n+1=n ∧ (if (k/n)%2=0 then v else u)=x
    rw [hstay,hpoint]
    simp only [Sym2.eq_iff,and_self,or_self,hlast,true_and]

theorem highLift_vertical_seed_count {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) (p : ℕ) [NeZero p] (hp : 3 ≤ p)
    (α : V → V → ZMod p)
    (hα : ∀ u v, H.Adj u v → α v u = -α u v)
    {u v : V} (q : H.Walk u v) (hq : q.IsHamiltonian)
    (hn : 2 ≤ q.support.length) (x : V) :
    (((highLift H p hp α hα q hq hn).2.2.edges.toFinset).filter
      fun e => e.map Prod.fst=s(x,x)).card=
      (Finset.univ.filter fun r : Fin (p-1) => (if r.val%2=0 then v else u)=x).card := by
  classical
  have hh := enumerationWalk_filtered_edge_count (bundle H p α hα)
    (Nat.mul_pos (by omega) (by omega)) (highVertexOrder α q hq)
    (highVertexOrder_consecutive H p hp α hα q hq hn) (fun e => e.map Prod.fst=s(x,x))
  apply hh.trans
  have hset : (Finset.univ.filter fun k : Fin (p*q.support.length-1) =>
      (consecutiveEdge (highVertexOrder α q hq) k).map Prod.fst=s(x,x))=
      (Finset.univ.filter fun k : Fin (p*q.support.length-1) =>
        k.val%q.support.length+1=q.support.length ∧
          (if (k.val/q.support.length)%2=0 then v else u)=x) := by
    apply Finset.filter_congr
    intro k _
    exact highConsecutiveEdge_vertical_iff α q hq hn k.val (by omega) x
  rw [hset]
  exact block_boundary_index_count p q.support.length hn
    (fun r => (if r%2=0 then v else u)=x)

theorem endpoint_parity_count_pair {V I : Type*} [DecidableEq V] [Fintype I]
    (P : I → Prop) [DecidablePred P] (u v x : V) (huv : u≠v) :
    (Finset.univ.filter fun r => (if P r then v else u)=x).card+
      (Finset.univ.filter fun r => (if P r then u else v)=x).card=
      Fintype.card I*((if x=u then 1 else 0)+(if x=v then 1 else 0)) := by
  classical
  by_cases hxu : x=u
  · subst x
    have h1 : (Finset.univ.filter fun r : I => (if P r then v else u)=u)=
        (Finset.univ.filter fun r : I => ¬P r) := by
      apply Finset.filter_congr
      intro r _
      by_cases h : P r <;> simp [h,huv.symm]
    have h2 : (Finset.univ.filter fun r : I => (if P r then u else v)=u)=
        (Finset.univ.filter P) := by
      apply Finset.filter_congr
      intro r _
      by_cases h : P r <;> simp [h,huv.symm]
    rw [h1,h2]
    simpa [huv,Nat.add_comm] using
      (Finset.card_filter_add_card_filter_not (s := Finset.univ) P)
  · by_cases hxv : x=v
    · subst x
      have h1 : (Finset.univ.filter fun r : I => (if P r then v else u)=v)=
          (Finset.univ.filter P) := by
        apply Finset.filter_congr
        intro r _
        by_cases h : P r <;> simp [h,huv]
      have h2 : (Finset.univ.filter fun r : I => (if P r then u else v)=v)=
          (Finset.univ.filter fun r : I => ¬P r) := by
        apply Finset.filter_congr
        intro r _
        by_cases h : P r <;> simp [h,huv]
      rw [h1,h2]
      simpa [huv.symm] using (Finset.card_filter_add_card_filter_not (s := Finset.univ) P)
    · have h1 : (Finset.univ.filter fun r : I => (if P r then v else u)=x)=∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro r _
        by_cases h : P r <;> simp [h,Ne.symm hxu,Ne.symm hxv]
      have h2 : (Finset.univ.filter fun r : I => (if P r then u else v)=x)=∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro r _
        by_cases h : P r <;> simp [h,Ne.symm hxu,Ne.symm hxv]
      simp [h1,h2,hxu,hxv]

theorem highLift_vertical_seed_count_pair_reverse {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) (p : ℕ) [NeZero p] (hp : 3 ≤ p)
    (α : V → V → ZMod p)
    (hα : ∀ u v, H.Adj u v → α v u = -α u v)
    {u v : V} (q : H.Walk u v) (hq : q.IsHamiltonian)
    (hn : 2 ≤ q.support.length) (x : V) :
    (((highLift H p hp α hα q hq hn).2.2.edges.toFinset).filter
      fun e => e.map Prod.fst=s(x,x)).card+
    (((highLift H p hp α hα q.reverse (base_reverse_isHamiltonian q hq)
      (by simpa only [base_reverse_support_length] using hn)).2.2.edges.toFinset).filter
      fun e => e.map Prod.fst=s(x,x)).card=
        (p-1)*((if x=u then 1 else 0)+(if x=v then 1 else 0)) := by
  classical
  have hlen := Walk.length_support q
  have huv : u≠v := by
    intro heq
    let i : Fin q.support.length := ⟨0,by omega⟩
    let j : Fin q.support.length := ⟨q.length,by omega⟩
    have hh : hq.getVertEquiv i=hq.getVertEquiv j := by
      change q.getVert 0=q.getVert q.length
      simpa only [Walk.getVert_zero,Walk.getVert_length] using heq
    have hv := congrArg Fin.val (hq.getVertEquiv.injective hh)
    change 0=q.length at hv
    omega
  rw [highLift_vertical_seed_count,highLift_vertical_seed_count]
  simpa only [Fintype.card_fin] using
    endpoint_parity_count_pair (fun r : Fin (p-1) => r.val%2=0) u v x huv

#print axioms highLift_vertical_seed_count
#print axioms highLift_vertical_seed_count_pair_reverse
end GillibertFairTraversal.CyclicVoltage
