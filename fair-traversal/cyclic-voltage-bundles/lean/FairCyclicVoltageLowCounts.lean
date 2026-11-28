import FairCyclicVoltageLowLift
import FairCyclicVoltageEnumerationCounts
import Mathlib.Tactic.Linarith

/-! Lean-verified. LOW edge classes are read from the actual enumeration
of the actual LOW Hamiltonian walk. No seed counts are supplied. -/
namespace GillibertFairTraversal.CyclicVoltage
open SimpleGraph

theorem lowVertexOrder_fst {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {p : ℕ} [NeZero p] (hp : 3 ≤ p)
    (α : V → V → ZMod p) {u v : V} (q : H.Walk u v)
    (hq : q.IsHamiltonian) (phase : ZMod p)
    (k : Fin (q.support.length*p)) :
    (lowVertexOrder α q hq phase k).1=q.getVert (k.val/p) := by
  have hp0 : 0 < p := by omega
  let i : Fin q.support.length :=
    ⟨k.val/p,quotient_lt_of_index_lt k.val q.support.length p hp0 k.isLt⟩
  let r : Fin p := ⟨k.val%p,Nat.mod_lt k.val hp0⟩
  have heq : finProdFinEquiv (i,r)=k := by
    apply Fin.ext
    exact Nat.mod_add_div k.val p
  have hv := lowVertexOrder_apply α q hq phase i r
  rw [heq] at hv
  exact congrArg Prod.fst hv

theorem lowConsecutiveEdge_projection {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {p : ℕ} [NeZero p] (hp : 3 ≤ p)
    (α : V → V → ZMod p) {u v : V} (q : H.Walk u v)
    (hq : q.IsHamiltonian) (phase : ZMod p)
    (k : ℕ) (hk : k+1 < q.support.length*p) :
    (s(lowVertexOrder α q hq phase ⟨k,by omega⟩,
       lowVertexOrder α q hq phase ⟨k+1,hk⟩)).map Prod.fst=
      s(q.getVert (k/p),q.getVert ((k+1)/p)) := by
  simp only [Sym2.map_mk,lowVertexOrder_fst hp]

theorem lowConsecutiveEdge_vertical_iff {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {p : ℕ} [NeZero p] (hp : 3 ≤ p)
    (α : V → V → ZMod p) {u v : V} (q : H.Walk u v)
    (hq : q.IsHamiltonian) (phase : ZMod p)
    (k : ℕ) (hk : k+1 < q.support.length*p) (x : V) :
    (s(lowVertexOrder α q hq phase ⟨k,by omega⟩,
       lowVertexOrder α q hq phase ⟨k+1,hk⟩)).map Prod.fst=s(x,x) ↔
      k%p+1 < p ∧ q.getVert (k/p)=x := by
  rw [lowConsecutiveEdge_projection hp]
  rcases successor_quotient_remainder k p (by omega) with
    ⟨hinside,hdiv,hrem⟩ | ⟨hwrap,hdiv,hrem⟩
  · rw [hdiv]
    constructor
    · intro he
      refine ⟨hinside,?_⟩
      have hh : q.getVert (k/p) ∈ s(x,x) := he ▸ (by simp)
      simpa only [Sym2.mem_iff,or_self] using hh
    · rintro ⟨_,hx⟩
      rw [hx]
  · have hi : k/p < q.length := by
      have hh := quotient_lt_of_index_lt (k+1) q.support.length p (by omega) hk
      rw [hdiv,Walk.length_support] at hh
      omega
    have hne := (q.adj_getVert_succ hi).ne
    constructor
    · intro he
      rw [hdiv] at he
      have h1 : q.getVert (k/p) = x := by
        have hh : q.getVert (k/p) ∈ s(x,x) := he ▸ (by simp)
        simpa only [Sym2.mem_iff,or_self] using hh
      have h2 : q.getVert (k/p+1) = x := by
        have hh : q.getVert (k/p+1) ∈ s(x,x) := he ▸ (by simp)
        simpa only [Sym2.mem_iff,or_self] using hh
      exact (hne (h1.trans h2.symm)).elim
    · intro h
      omega

theorem lowConsecutiveEdge_external_iff {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) {p : ℕ} [NeZero p] (hp : 3 ≤ p)
    (α : V → V → ZMod p) {u v : V} (q : H.Walk u v)
    (hq : q.IsHamiltonian) (phase : ZMod p)
    (k : ℕ) (hk : k+1 < q.support.length*p) (e : H.edgeSet) :
    (s(lowVertexOrder α q hq phase ⟨k,by omega⟩,
       lowVertexOrder α q hq phase ⟨k+1,hk⟩)).map Prod.fst=e.val ↔
      k%p+1=p ∧ s(q.getVert (k/p),q.getVert (k/p+1))=e.val := by
  rw [lowConsecutiveEdge_projection hp]
  rcases successor_quotient_remainder k p (by omega) with
    ⟨hinside,hdiv,hrem⟩ | ⟨hwrap,hdiv,hrem⟩
  · have hdiag : ∀ x : V,s(x,x) ≠ e.val := by
      intro x he
      have hh := e.property
      rw [← he] at hh
      have hloop : H.Adj x x := H.mem_edgeSet.mp hh
      exact H.loopless.irrefl x hloop
    rw [hdiv]
    constructor
    · intro he
      exact (hdiag _ he).elim
    · rintro ⟨h,_⟩
      omega
  · rw [hdiv]
    exact ⟨fun h => ⟨hwrap,h⟩,fun h => h.2⟩

/-- Arithmetic for the unique quotient/remainder coordinates of a step. -/
theorem block_index_div_mod (i r p : ℕ) (hp : 0 < p) (hr : r < p) :
    (i*p+r)/p=i ∧ (i*p+r)%p=r := by
  have hd : (i*p+r)/p=i := by
    rw [Nat.add_comm,Nat.add_mul_div_right r i hp,Nat.div_eq_of_lt hr,zero_add]
  refine ⟨hd,?_⟩
  have hm := Nat.mod_add_div (i*p+r) p
  rw [hd] at hm
  nlinarith

/-- Exactly p-1 inside-block steps have any prescribed block index. -/
theorem block_inside_index_count (n p : ℕ) (hp : 2 ≤ p) (i : Fin n) :
    (Finset.univ.filter fun k : Fin (n*p-1) =>
      k.val/p=i.val ∧ k.val%p+1 < p).card=p-1 := by
  classical
  let f (r : Fin (p-1)) : Fin (n*p-1) := ⟨i.val*p+r.val,by
    have hi : i.val+1 ≤ n := by omega
    have hm := Nat.mul_le_mul_right p hi
    have hr : r.val+1 < p := by omega
    have hbound : i.val*p+r.val+1 < n*p := by nlinarith
    omega⟩
  have hf (r : Fin (p-1)) : (f r).val/p=i.val ∧ (f r).val%p=r.val :=
    block_index_div_mod i.val r.val p (by omega) (by omega)
  have hcard : (Finset.univ : Finset (Fin (p-1))).card=
      (Finset.univ.filter fun k : Fin (n*p-1) => k.val/p=i.val ∧ k.val%p+1 < p).card := by
    apply Finset.card_bij (fun r _ => f r)
    · intro r _
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,(hf r).1,?_⟩
      rw [(hf r).2]
      omega
    · intro r _ t _ h
      apply Fin.ext
      have hh := congrArg Fin.val h
      change i.val*p+r.val=i.val*p+t.val at hh
      omega
    · intro k hk
      obtain ⟨_,hdiv,hrem⟩ := Finset.mem_filter.mp hk
      let r : Fin (p-1) := ⟨k.val%p,by omega⟩
      refine ⟨r,Finset.mem_univ _,?_⟩
      apply Fin.ext
      change i.val*p+k.val%p=k.val
      have hh := Nat.mod_add_div k.val p
      rw [hdiv] at hh
      nlinarith
  simpa only [Finset.card_univ,Fintype.card_fin] using hcard.symm

/-- Boundary steps are in genuine bijection with the n-1 base steps. -/
theorem block_boundary_index_count (n p : ℕ) (hp : 2 ≤ p)
    (P : ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun k : Fin (n*p-1) => k.val%p+1=p ∧ P (k.val/p)).card=
      (Finset.univ.filter fun i : Fin (n-1) => P i.val).card := by
  classical
  let f (i : Fin (n-1)) : Fin (n*p-1) := ⟨i.val*p+(p-1),by
    have hi : i.val+1 < n := by omega
    have hm := Nat.mul_lt_mul_of_pos_right hi (show 0 < p by omega)
    have hs : p-1+1=p := by omega
    have hbound : i.val*p+(p-1)+1 < n*p := by nlinarith
    omega⟩
  have hf (i : Fin (n-1)) : (f i).val/p=i.val ∧ (f i).val%p=p-1 :=
    block_index_div_mod i.val (p-1) p (by omega) (by omega)
  have hcard : (Finset.univ.filter fun i : Fin (n-1) => P i.val).card=
      (Finset.univ.filter fun k : Fin (n*p-1) => k.val%p+1=p ∧ P (k.val/p)).card := by
    apply Finset.card_bij (fun i _ => f i)
    · intro i hi
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_,?_⟩
      · rw [(hf i).2]
        omega
      · rw [(hf i).1]
        exact (Finset.mem_filter.mp hi).2
    · intro i _ j _ h
      apply Fin.ext
      have hh := congrArg (fun k : Fin (n*p-1) => k.val/p) h
      simpa only [(hf i).1,(hf j).1] using hh
    · intro k hk
      obtain ⟨_,hwrap,hP⟩ := Finset.mem_filter.mp hk
      have hk' : k.val+1 < n*p := by omega
      have hdiv : (k.val+1)/p=k.val/p+1 := by
        rcases successor_quotient_remainder k.val p hp with h | h
        · omega
        · exact h.2.1
      have hi : k.val/p < n-1 := by
        have hh := quotient_lt_of_index_lt (k.val+1) n p (by omega) hk'
        rw [hdiv] at hh
        omega
      let i : Fin (n-1) := ⟨k.val/p,hi⟩
      refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hP⟩,?_⟩
      apply Fin.ext
      change (k.val/p)*p+(p-1)=k.val
      have hh := Nat.mod_add_div k.val p
      have hr : k.val%p=p-1 := by omega
      rw [hr] at hh
      nlinarith
  exact hcard.symm

theorem low_vertical_index_count {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {p : ℕ} [NeZero p] (hp : 3 ≤ p)
    (α : V → V → ZMod p) {u v : V} (q : H.Walk u v)
    (hq : q.IsHamiltonian) (phase : ZMod p) (x : V) :
    (Finset.univ.filter fun k : Fin (q.support.length*p-1) =>
      (consecutiveEdge (lowVertexOrder α q hq phase) k).map Prod.fst=s(x,x)).card=p-1 := by
  classical
  let i : Fin q.support.length := hq.getVertEquiv.symm x
  have hi : q.getVert i.val=x := hq.getVertEquiv.apply_symm_apply x
  have hiff (k : Fin (q.support.length*p-1)) :
      (consecutiveEdge (lowVertexOrder α q hq phase) k).map Prod.fst=s(x,x) ↔
        k.val/p=i.val ∧ k.val%p+1 < p := by
    rw [show (consecutiveEdge (lowVertexOrder α q hq phase) k).map Prod.fst=s(x,x) ↔
      k.val%p+1 < p ∧ q.getVert (k.val/p)=x from
        lowConsecutiveEdge_vertical_iff hp α q hq phase k.val (by omega) x]
    constructor
    · rintro ⟨hrem,hx⟩
      have hqbound := quotient_lt_of_index_lt k.val q.support.length p (by omega) (by omega)
      have heq : (⟨k.val/p,hqbound⟩ : Fin q.support.length)=i :=
        hq.getVertEquiv.injective (hx.trans hi.symm)
      exact ⟨congrArg Fin.val heq,hrem⟩
    · rintro ⟨heq,hrem⟩
      exact ⟨hrem,by rw [heq]; exact hi⟩
  have heq : (Finset.univ.filter fun k : Fin (q.support.length*p-1) =>
      (consecutiveEdge (lowVertexOrder α q hq phase) k).map Prod.fst=s(x,x))=
      (Finset.univ.filter fun k : Fin (q.support.length*p-1) =>
        k.val/p=i.val ∧ k.val%p+1 < p) := by
    apply Finset.filter_congr
    intro k _
    exact hiff k
  rw [heq]
  exact block_inside_index_count q.support.length p (by omega) i

theorem lowLift_vertical_seed_count {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) {p : ℕ} [NeZero p] (hp : 3 ≤ p)
    (α : V → V → ZMod p)
    (hα : ∀ u v,H.Adj u v → α v u = -α u v)
    {u v : V} (q : H.Walk u v) (hq : q.IsHamiltonian) (phase : ZMod p) (x : V) :
    (((lowLift H p hp α hα q hq phase).2.2.edges.toFinset).filter
      fun e => e.map Prod.fst=s(x,x)).card=p-1 := by
  classical
  have hh := enumerationWalk_filtered_edge_count (bundle H p α hα)
    (Nat.mul_pos (by simp [Walk.length_support]) (by omega))
    (lowVertexOrder α q hq phase) (lowVertexOrder_consecutive H p hp α hα q hq phase)
    (fun e => e.map Prod.fst=s(x,x))
  exact hh.trans (low_vertical_index_count hp α q hq phase x)

theorem low_external_index_count {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) {p : ℕ} [NeZero p] (hp : 3 ≤ p)
    (α : V → V → ZMod p) {u v : V} (q : H.Walk u v)
    (hq : q.IsHamiltonian) (phase : ZMod p) (e : H.edgeSet) :
    (Finset.univ.filter fun k : Fin (q.support.length*p-1) =>
      (consecutiveEdge (lowVertexOrder α q hq phase) k).map Prod.fst=e.val).card=
        if e.val∈q.edges then 1 else 0 := by
  classical
  have hiff (k : Fin (q.support.length*p-1)) :
      (consecutiveEdge (lowVertexOrder α q hq phase) k).map Prod.fst=e.val ↔
      k.val%p+1=p ∧ s(q.getVert (k.val/p),q.getVert (k.val/p+1))=e.val :=
    lowConsecutiveEdge_external_iff H hp α q hq phase k.val (by omega) e
  have heq : (Finset.univ.filter fun k : Fin (q.support.length*p-1) =>
      (consecutiveEdge (lowVertexOrder α q hq phase) k).map Prod.fst=e.val)=
      (Finset.univ.filter fun k : Fin (q.support.length*p-1) =>
        k.val%p+1=p ∧ s(q.getVert (k.val/p),q.getVert (k.val/p+1))=e.val) := by
    apply Finset.filter_congr
    intro k _
    exact hiff k
  rw [heq,block_boundary_index_count q.support.length p (by omega)
    (fun j => s(q.getVert j,q.getVert (j+1))=e.val)]
  calc
    _ = (Finset.univ.filter fun i : Fin (q.support.length-1) =>
        consecutiveEdge hq.getVertEquiv i=e.val).card := by
      congr 1
    _ = _ := base_path_step_fiber_count q hq e.val

theorem lowLift_external_seed_count {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) {p : ℕ} [NeZero p] (hp : 3 ≤ p)
    (α : V → V → ZMod p)
    (hα : ∀ u v,H.Adj u v → α v u = -α u v)
    {u v : V} (q : H.Walk u v) (hq : q.IsHamiltonian) (phase : ZMod p) (e : H.edgeSet) :
    (((lowLift H p hp α hα q hq phase).2.2.edges.toFinset).filter
      fun f => f.map Prod.fst=e.val).card=if e.val∈q.edges then 1 else 0 := by
  classical
  have hh := enumerationWalk_filtered_edge_count (bundle H p α hα)
    (Nat.mul_pos (by simp [Walk.length_support]) (by omega))
    (lowVertexOrder α q hq phase) (lowVertexOrder_consecutive H p hp α hα q hq phase)
    (fun f => f.map Prod.fst=e.val)
  exact hh.trans (low_external_index_count H hp α q hq phase e)

#print axioms lowLift_vertical_seed_count
#print axioms lowLift_external_seed_count

end GillibertFairTraversal.CyclicVoltage