import FairOrientedPathTransitions
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

namespace GillibertFairTraversal.IndependentCopies
set_option backward.isDefEq.respectTransparency false
open SimpleGraph PathSequences PermutationBundle
variable {V C : Type} {G : SimpleGraph V}

/-- Each base edge joins every pair of copies of its endpoints. -/
def graph (G : SimpleGraph V) (C : Type) : SimpleGraph (C × V) where
  Adj z w := G.Adj z.2 w.2
  symm.symm := fun _ _ h => h.symm
  loopless.irrefl := fun _ h => h.ne rfl

def layer (G : SimpleGraph V) (c : C) : G →g graph G C where
  toFun x := (c,x)
  map_rel' := fun h => h

def forget (G : SimpleGraph V) (C : Type) : graph G C →g G where
  toFun := Prod.snd
  map_rel' := fun h => h

private theorem forget_layer (c : C) {u v : V} (q : G.Walk u v) :
    ((q.map (layer G c)).map (forget G C)).edges=q.edges := by
  induction q with
  | nil => rfl
  | cons h q ih => simp only [Walk.map_cons,Walk.edges_cons,ih]; rfl

private theorem count_layer [DecidableEq C] [DecidableEq V] (c z : C) (x : V) (l : List V) :
    (l.map (fun v => (c,v))).count (z,x) = if c=z then l.count x else 0 := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases hc : c=z <;> by_cases ha : a=x <;> simp_all [Prod.ext_iff]

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {d : ℕ}
variable (P : Family G d)
private theorem ham (i : Idx P) : (path P i).IsHamiltonian := by
  obtain ⟨f,i⟩ := i
  cases f
  · exact P.ham i
  · intro x
    change (P.path i).reverse.support.count x = _
    simpa using P.ham i x

/-- Realize the history by traversing an entire path on each successive
layer. The last edge joining consecutive layers uses the actual adjacency
certified by validity. The projection counts include those joining edges. -/
theorem realize [DecidableEq C] (paint : ℕ → C) (n : ℕ) (j : Idx P)
    (s : History (Idx P) n) (ok : valid (allowed P) n j s=true) :
    ∃ a, ∃ q : (graph G C).Walk a (paint n,finish P j),
    (∀ z x, q.support.count (z,x) = ∑ k ∈ Finset.range (n+1), if paint k=z then 1 else 0) ∧
    ∀ x y,(q.map (forget G C)).edges.count s(x,y) =
      score (fun i => (path P i).edges.count s(x,y)) (gapUse P x y) n j s := by
  induction n generalizing j with
  | zero =>
    refine ⟨_,(path P j).map (layer G (paint 0)),?_,fun x y => ?_⟩
    · intro z x
      rw [Walk.support_map]
      change ((path P j).support.map (fun v => (paint 0,v))).count _ = _
      rw [count_layer,ham P j x]
      simp only [Nat.zero_add,Finset.range_one,Finset.sum_singleton]
    · rw [forget_layer]; rfl
  | succ n ih =>
    obtain ⟨i,s⟩ := s
    have hv : allowed P i j ∧ valid (allowed P) n i s=true := by
      simpa [valid] using ok
    obtain ⟨a,q,hcount,hscore⟩ := ih i s hv.2
    let between : (graph G C).Adj (paint n,finish P i) (paint (n+1),start P j) := hv.1
    let tail := (path P j).map (layer G (paint (n+1)))
    refine ⟨a,q.append (.cons between tail),?_,?_⟩
    · intro z x
      rw [Walk.support_append,Walk.support_cons,List.tail_cons,List.count_append,hcount]
      simp only [tail,Walk.support_map]
      change _ + ((path P j).support.map (fun v => (paint (n+1),v))).count _ = _
      rw [count_layer,ham P j x]
      exact (Finset.sum_range_succ _ _).symm
    · intro x y
      simp only [Walk.map_append,Walk.map_cons,Walk.edges_append,Walk.edges_cons,List.count_append,
        List.count_cons,hscore,tail,forget_layer,score]
      change _ + (_ + (if (s(finish P i,start P j)==s(x,y)) then 1 else 0)) = _
      simp only [gapUse,beq_iff_eq]
      omega

theorem exists_hamiltonian_of_valid (n : ℕ) (j : Idx P) (s : History (Idx P) n)
    (ok : valid (allowed P) n j s=true) :
    ∃ a b, ∃ q : (graph G (Fin (n+1))).Walk a b, q.IsHamiltonian ∧
      ∀ x y,(q.map (forget G _)).edges.count s(x,y) =
        score (fun i => (path P i).edges.count s(x,y)) (gapUse P x y) n j s := by
  obtain ⟨a,q,hc,he⟩ := realize P (fun k => Fin.ofNat (n+1) k) n j s ok
  refine ⟨a,_,q,?_,he⟩
  rintro ⟨z,x⟩
  have eq : (∑ k ∈ Finset.range (n+1), if Fin.ofNat (n+1) k=z then 1 else 0 : ℕ) = 1 := by
    rw [Finset.sum_eq_single z.val]
    · simp [Fin.ofNat, Nat.mod_eq_of_lt z.isLt]
    · intro k hk hne
      have hk' := Finset.mem_range.mp hk
      have h : Fin.ofNat (n+1) k ≠ z := by
        intro hh
        apply hne
        simpa [Fin.ofNat,Nat.mod_eq_of_lt hk'] using congrArg Fin.val hh
      exact if_neg h
    · simp [z.isLt]
  have h := (hc z x).trans eq
  convert h using 1
  simp only [List.count_eq_countP]
  congr 1
  funext a
  simp

#print axioms exists_hamiltonian_of_valid
end GillibertFairTraversal.IndependentCopies