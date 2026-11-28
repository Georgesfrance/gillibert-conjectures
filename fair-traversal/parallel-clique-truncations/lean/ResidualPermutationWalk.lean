import CompleteWalkWeightOfSupport
import PermutationEndpointAverage
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin

/-!
Locally certified actual endpoint-fixed residual Hamiltonian walks. The residual
port type is Option (Option I): none is r, some none is t, and some (some i)
are the m+1 middle ports. The deleted port s is not in this residual type.
-/

namespace GillibertFairTraversal.ResidualPermutationWalk

open SimpleGraph TwoValueFreeGain PermutationEndpointAverage

variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev Ports (I : Type*) := Option (Option I)

def sequenceList (m : ℕ) (e : Fin (m + 1) ≃ I) (σ : Equiv.Perm I) : List (Ports I) :=
  none :: (List.ofFn (fun j : Fin (m + 1) => some (some (σ (e j))))) ++ [some none]

omit [Fintype I] [DecidableEq I] in
theorem sequenceList_nodup (m : ℕ) (e : Fin (m + 1) ≃ I) (σ : Equiv.Perm I) :
    (sequenceList m e σ).Nodup := by
  have hinj : Function.Injective (fun j : Fin (m + 1) =>
      (some (some (σ (e j))) : Ports I)) := by
    intro i j h
    exact e.injective (σ.injective (Option.some.inj (Option.some.inj h)))
  have hmid := List.nodup_ofFn.mpr hinj
  apply List.nodup_cons.mpr
  constructor
  · simp [List.mem_ofFn]
  · apply List.nodup_append.mpr
    refine ⟨hmid, by simp, ?_⟩
    intro x hx y hy hxy
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    simp only [List.mem_singleton] at hy
    have hbad := hxy.trans hy
    simp at hbad

omit [Fintype I] [DecidableEq I] in
theorem sequenceList_mem (m : ℕ) (e : Fin (m + 1) ≃ I) (σ : Equiv.Perm I)
    (x : Ports I) : x ∈ sequenceList m e σ := by
  cases x with
  | none => simp [sequenceList]
  | some x =>
      cases x with
      | none => simp [sequenceList]
      | some i =>
          have heq : σ (e (e.symm (σ.symm i))) = i :=
            (congrArg σ (e.apply_symm_apply (σ.symm i))).trans (σ.apply_symm_apply i)
          have hm : some (some i) ∈ List.ofFn
              (fun j : Fin (m + 1) => (some (some (σ (e j))) : Ports I)) :=
            List.mem_ofFn.mpr ⟨e.symm (σ.symm i), congrArg (fun x => some (some x)) heq⟩
          exact List.mem_cons_of_mem _ (List.mem_append_left _ hm)

omit [Fintype I] [DecidableEq I] in
theorem sequenceList_chain (m : ℕ) (e : Fin (m + 1) ≃ I) (σ : Equiv.Perm I) :
    (sequenceList m e σ).IsChain (⊤ : SimpleGraph (Ports I)).Adj :=
  (sequenceList_nodup m e σ).isChain

noncomputable def sequenceWalk (m : ℕ) (e : Fin (m + 1) ≃ I) (σ : Equiv.Perm I) :
    (⊤ : SimpleGraph (Ports I)).Walk none (some none) :=
  (Walk.ofSupport (sequenceList m e σ) (by simp [sequenceList])
    (sequenceList_chain m e σ)).copy (by simp [sequenceList]) (by simp [sequenceList])

omit [Fintype I] [DecidableEq I] in
theorem sequenceWalk_support (m : ℕ) (e : Fin (m + 1) ≃ I) (σ : Equiv.Perm I) :
    (sequenceWalk m e σ).support = sequenceList m e σ := by
  simp only [sequenceWalk, Walk.support_copy, Walk.support_ofSupport]

omit [Fintype I] in
theorem sequenceWalk_hamiltonian (m : ℕ) (e : Fin (m + 1) ≃ I) (σ : Equiv.Perm I) :
    (sequenceWalk m e σ).IsHamiltonian := by
  have hp : (sequenceWalk m e σ).IsPath := by
    apply Walk.IsPath.mk'
    rw [sequenceWalk_support]
    exact sequenceList_nodup m e σ
  apply hp.isHamiltonian_of_mem
  intro x
  rw [sequenceWalk_support]
  exact sequenceList_mem m e σ x

def listCost {R : Type*} (f : R → R → ℝ) : List R → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: l => f a b + listCost f (b :: l)

theorem listCost_eq_zip {R : Type*} (f : R → R → ℝ) (l : List R) :
    listCost f l = ((l.zip l.tail).map (fun ab => f ab.1 ab.2)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      cases l with
      | nil => rfl
      | cons b l => simpa only [listCost, List.tail_cons, List.zip_cons_cons,
          List.map_cons, List.sum_cons] using congrArg (fun z => f a b + z) ih

/-- Consecutive-edge formula for a fixed nonempty middle enumeration. -/
theorem listCost_endpoints_ofFn {R : Type*} (f : R → R → ℝ) (m : ℕ) :
    ∀ (v : Fin (m + 1) → R) (r t : R),
      listCost f (r :: List.ofFn v ++ [t]) = f r (v 0) + f (v (Fin.last m)) t +
        ∑ j : Fin m, f (v j.castSucc) (v j.succ) := by
  induction m with
  | zero => intro v r t; simp [List.ofFn_succ, listCost]
  | succ m ih =>
      intro v r t
      rw [List.ofFn_succ]
      change f r (v 0) +
        listCost f (v 0 :: List.ofFn (fun j : Fin (m + 1) => v j.succ) ++ [t]) = _
      rw [ih, Fin.sum_univ_succ]
      have hlast : (Fin.last m).succ = Fin.last (m + 1) := rfl
      have hzero : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
      have hshift (j : Fin m) : j.castSucc.succ = j.succ.castSucc := rfl
      simp only [hlast, hzero, hshift]
      ring

theorem walkWeight_copy {R : Type*} (w : Sym2 R → ℝ) {a b a' b' : R}
    (p : (⊤ : SimpleGraph R).Walk a b) (ha : a = a') (hb : b = b') :
    walkWeight w (p.copy ha hb) = walkWeight w p := by
  cases ha
  cases hb
  rfl

omit [Fintype I] [DecidableEq I] in
/-- The permutation cost is the weight of a genuine Hamiltonian walk
with the prescribed two residual endpoints, not merely a degree pattern. -/
theorem sequenceWalk_weight (m : ℕ) (e : Fin (m + 1) ≃ I) (σ : Equiv.Perm I)
    (w : Sym2 (Ports I) → ℝ) :
    walkWeight w (sequenceWalk m e σ) = permutationCost m e
      (fun i => w s(none,some (some i)))
      (fun i => w s(some (some i),some none))
      (fun i j => w s(some (some i),some (some j))) σ := by
  rw [sequenceWalk, walkWeight_copy, complete_walkWeight_ofSupport]
  rw [← listCost_eq_zip (fun a b : Ports I => w s(a,b)) (sequenceList m e σ)]
  exact listCost_endpoints_ofFn (fun a b => w s(a,b)) m
    (fun j => some (some (σ (e j)))) none (some none)

end GillibertFairTraversal.ResidualPermutationWalk

#print axioms GillibertFairTraversal.ResidualPermutationWalk.sequenceWalk_hamiltonian
#print axioms GillibertFairTraversal.ResidualPermutationWalk.sequenceWalk_weight
