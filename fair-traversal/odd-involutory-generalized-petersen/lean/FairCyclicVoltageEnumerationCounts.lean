import FairCyclicVoltageEnumerationEdges
import Mathlib.Data.Finset.Card

namespace GillibertFairTraversal.CyclicVoltage
open SimpleGraph

/- SOURCE ONLY. Shared bridge from ACTUAL walk edges to finite index
counts, for both LOW and HIGH. No coverage value is assumed. -/
def consecutiveEdge {W : Type*} {N : ℕ} (e : Fin N ≃ W) (i : Fin (N-1)) : Sym2 W :=
  s(e ⟨i.val,by omega⟩,e ⟨i.val+1,by omega⟩)

theorem consecutiveEdge_injective {W : Type*} {N : ℕ} (e : Fin N ≃ W) :
    Function.Injective (consecutiveEdge e) := by
  intro i j hij
  change s(e ⟨i.val,by omega⟩,e ⟨i.val+1,by omega⟩)=
    s(e ⟨j.val,by omega⟩,e ⟨j.val+1,by omega⟩) at hij
  rcases Sym2.eq_iff.mp hij with ⟨hfirst,_⟩ | ⟨hcross,hcross'⟩
  · apply Fin.ext
    exact congrArg (fun z : Fin N => z.val) (e.injective hfirst)
  · have h1 := congrArg Fin.val (e.injective hcross)
    have h2 := congrArg Fin.val (e.injective hcross')
    change i.val=j.val+1 at h1
    change i.val+1=j.val at h2
    omega

theorem enumerationWalk_edges_toFinset {W : Type*} [DecidableEq W]
    (K : SimpleGraph W) {N : ℕ} (hN : 0 < N) (e : Fin N ≃ W)
    (hadj : ∀ (i : ℕ) (hi : i+1 < N),
      K.Adj (e ⟨i,by omega⟩) (e ⟨i+1,hi⟩)) :
    (enumerationWalk K hN e hadj).2.2.edges.toFinset=
      Finset.univ.image (consecutiveEdge e) := by
  ext z
  refine Sym2.ind (fun x y => ?_) z
  simp only [List.mem_toFinset,Finset.mem_image,Finset.mem_univ,true_and]
  rw [enumerationWalk_mk_mem_edges_iff]
  constructor
  · rintro ⟨i,hi,he⟩
    exact ⟨⟨i,by omega⟩,he⟩
  · rintro ⟨i,he⟩
    exact ⟨i.val,by omega,he⟩

theorem enumerationWalk_filtered_edge_count {W : Type*} [DecidableEq W]
    (K : SimpleGraph W) {N : ℕ} (hN : 0 < N) (e : Fin N ≃ W)
    (hadj : ∀ (i : ℕ) (hi : i+1 < N),
      K.Adj (e ⟨i,by omega⟩) (e ⟨i+1,hi⟩))
    (P : Sym2 W → Prop) [DecidablePred P] :
    ((enumerationWalk K hN e hadj).2.2.edges.toFinset.filter P).card=
      (Finset.univ.filter (fun i : Fin (N-1) => P (consecutiveEdge e i))).card := by
  rw [enumerationWalk_edges_toFinset,Finset.filter_image,
    Finset.card_image_of_injective _ (consecutiveEdge_injective e)]

theorem injective_fiber_card {I Y : Type*} [Fintype I] [DecidableEq I]
    [DecidableEq Y] (f : I → Y) (hf : Function.Injective f) (b : Y) :
    (Finset.univ.filter (fun i => f i=b)).card=if ∃ i, f i=b then 1 else 0 := by
  classical
  by_cases h : ∃ i, f i=b
  · obtain ⟨i,hi⟩ := h
    have hset : Finset.univ.filter (fun j => f j=b)={i} := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      exact ⟨fun hj => hf (hj.trans hi.symm),fun hj => hj ▸ hi⟩
    rw [if_pos ⟨i,hi⟩,hset,Finset.card_singleton]
  · rw [if_neg h]
    have hset : Finset.univ.filter (fun i => f i=b)=∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro i _ hi
      exact h ⟨i,hi⟩
    rw [hset,Finset.card_empty]

theorem base_path_step_fiber_count {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {u v : V} (q : H.Walk u v) (hq : q.IsHamiltonian)
    (b : Sym2 V) :
    (Finset.univ.filter (fun i : Fin (q.support.length-1) =>
      consecutiveEdge hq.getVertEquiv i=b)).card=if b∈q.edges then 1 else 0 := by
  classical
  rw [injective_fiber_card _ (consecutiveEdge_injective hq.getVertEquiv)]
  have hiff : (∃ i : Fin (q.support.length-1),consecutiveEdge hq.getVertEquiv i=b) ↔
      b∈q.edges := by
    refine Sym2.ind (fun x y => ?_) b
    rw [Walk.mk_mem_edges_iff_exists]
    constructor
    · rintro ⟨i,hi⟩
      refine ⟨i.val,?_,hi⟩
      have hh := i.isLt
      have hlen := Walk.length_support q
      omega
    · rintro ⟨i,hi,he⟩
      refine ⟨⟨i,?_⟩,he⟩
      have hlen := Walk.length_support q
      omega
  simp only [hiff]

#print axioms consecutiveEdge_injective
#print axioms enumerationWalk_edges_toFinset
#print axioms enumerationWalk_filtered_edge_count
#print axioms base_path_step_fiber_count
end GillibertFairTraversal.CyclicVoltage
