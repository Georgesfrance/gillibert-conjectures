import FairCyclicVoltageEnumerationEdges
import Mathlib.Data.List.Chain
import Mathlib.Data.List.TakeDrop

/-! SOURCE ONLY. Generic list construction uses actual support/adjacency. -/
namespace GillibertFairTraversal
open SimpleGraph

noncomputable def walkFromList {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (l : List V) (hne : l≠[]) (hc : l.IsChain G.Adj) :
    Σ a : V,Σ b : V,G.Walk a b :=
  ⟨l.head hne,l.getLast hne,Walk.ofSupport l hne hc⟩

theorem walkFromList_support {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (l : List V) (hne : l≠[]) (hc : l.IsChain G.Adj) :
    (walkFromList G l hne hc).2.2.support=l := by
  simp [walkFromList,Walk.support_ofSupport]

theorem walkFromList_isHamiltonian {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (l : List V) (hne : l≠[]) (hc : l.IsChain G.Adj)
    (hnodup : l.Nodup) (hcover : ∀ v,v∈l) :
    (walkFromList G l hne hc).2.2.IsHamiltonian := by
  intro v
  rw [walkFromList_support]
  exact List.count_eq_one_of_mem hnodup (hcover v)

theorem ofFn_consecutive_factor {V : Type*} {N : ℕ} (f : Fin N → V)
    (j : ℕ) (hj : j+1<N) :
    ∃ a b : List V,List.ofFn f=a++f ⟨j,by omega⟩::f ⟨j+1,hj⟩::b := by
  let l := List.ofFn f
  refine ⟨l.take j,l.drop (j+2),?_⟩
  have h₀ := List.drop_eq_getElem_cons (by simp only [l,List.length_ofFn]; omega : j<l.length)
  have h₁ := List.drop_eq_getElem_cons (by simpa only [l,List.length_ofFn] using hj : j+1<l.length)
  have hh := List.take_append_drop j l
  rw [h₀,h₁] at hh
  simpa [l] using hh.symm

theorem flatten_block_factor {V : Type*} {N : ℕ} (f : Fin N → List V) (j : Fin N) :
    ∃ a b : List V,(List.ofFn f).flatten=a++f j++b := by
  let l := List.ofFn f
  refine ⟨(l.take j.val).flatten,(l.drop (j.val+1)).flatten,?_⟩
  have hh := List.take_append_drop j.val l
  rw [List.drop_eq_getElem_cons (by simpa [l] using j.isLt)] at hh
  have hf := congrArg List.flatten hh
  simpa [l,List.flatten_append,List.flatten_cons,List.append_assoc] using hf.symm

theorem walkFromList_edge_of_factor {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (l : List V) (hne : l≠[]) (hc : l.IsChain G.Adj)
    (a b : List V) (x y : V) (hf : l=a++x::y::b) :
    s(x,y)∈(walkFromList G l hne hc).2.2.edges := by
  let p := (walkFromList G l hne hc).2.2
  have hs : p.support=l := walkFromList_support G l hne hc
  have hl : p.length+1=l.length := by
    have hh := congrArg List.length hs
    simpa only [Walk.length_support] using hh
  have hl' : p.length+1=a.length+(b.length+1+1) := by
    simpa only [hf,List.length_append,List.length_cons] using hl
  have ha : a.length < p.length := by omega
  have hb : a.length+1 <= p.length := by omega
  change s(x,y) ∈ p.edges
  rw [Walk.mk_mem_edges_iff_exists]
  refine ⟨a.length,ha,?_⟩
  rw [Walk.getVert_eq_support_getElem _ ha.le,
    Walk.getVert_eq_support_getElem _ hb]
  simp [hs,hf]

#print axioms walkFromList_isHamiltonian
#print axioms walkFromList_edge_of_factor
end GillibertFairTraversal
