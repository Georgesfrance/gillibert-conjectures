import FairDihedralTwoCycleHighOrder
import FairCyclicVoltageEnumerationEdges
import FairCyclicVoltageIndexStep

/-! SOURCE ONLY: actual HIGH walks; no compilation claimed. -/
namespace GillibertFairTraversal.DihedralTwoCycle
open SimpleGraph CyclicVoltage

theorem high_matching_adj (m : ℕ) (A B : ZMod m) (b : Bool) (h : DihedralGroup m) :
    (graph m A B).Adj (!b,h) (b,h) := by
  cases b
  · exact (spoke_adj m A B h).symm
  · exact spoke_adj m A B h

theorem high_inside_adj (m : ℕ) (A B : ZMod m) (b c : Bool)
    (e : Fin m ≃ ZMod m) (i : Fin m) (j : Fin 4) (hj : j.val+1 < 4) :
    (graph m A B).Adj
      (highVertexOrder m A B b c e (finProdFinEquiv (i,j)))
      (highVertexOrder m A B b c e (finProdFinEquiv (i,⟨j.val+1,hj⟩))) := by
  fin_cases j
  · simpa [highCode] using high_matching_adj m A B b (DihedralGroup.r (e i))
  · simpa [highCode] using rim_adj_r m A B b c (e i)
  · simpa [highCode] using (high_matching_adj m A B b
      (DihedralGroup.sr (reflectionIndex A B b c-e i))).symm
  · norm_num at hj

def HighSteps (m : ℕ) (A B : ZMod m) (b c : Bool) (e : Fin m ≃ ZMod m) : Prop :=
  ∀ i (hi : i+1 < m),
    e ⟨i+1,hi⟩ = e ⟨i,by omega⟩+highStep A B b c false ∨
    e ⟨i+1,hi⟩ = e ⟨i,by omega⟩+highStep A B b c true

theorem highVertexOrder_consecutive (m : ℕ) (A B : ZMod m) (b c : Bool)
    (e : Fin m ≃ ZMod m) (he : HighSteps m A B b c e)
    (t : ℕ) (ht : t+1 < m*4) :
    (graph m A B).Adj (highVertexOrder m A B b c e ⟨t,by omega⟩)
      (highVertexOrder m A B b c e ⟨t+1,ht⟩) := by
  let i : Fin m := ⟨t/4,quotient_lt_of_index_lt t m 4 (by decide) (by omega)⟩
  let r : Fin 4 := ⟨t%4,Nat.mod_lt t (by decide)⟩
  have hindex : finProdFinEquiv (i,r)=(⟨t,by omega⟩ : Fin (m*4)) := by
    apply Fin.ext
    exact Nat.mod_add_div t 4
  rcases successor_quotient_remainder t 4 (by decide) with
    ⟨hinside,hdiv,hrem⟩ | ⟨hlast,hdiv,hrem⟩
  · let r' : Fin 4 := ⟨r.val+1,hinside⟩
    have hnext : finProdFinEquiv (i,r')=(⟨t+1,ht⟩ : Fin (m*4)) := by
      apply Fin.ext
      change (t%4+1)+4*(t/4)=t+1
      have hh := Nat.mod_add_div t 4
      omega
    rw [← hindex,← hnext]
    exact high_inside_adj m A B b c e i r hinside
  · have hi' : t/4+1 < m := by
      rw [← hdiv]
      exact quotient_lt_of_index_lt (t+1) m 4 (by decide) ht
    let i' : Fin m := ⟨i.val+1,hi'⟩
    have hr : r=(3 : Fin 4) := by apply Fin.ext; change t%4=3; omega
    have hnext : finProdFinEquiv (i',(0 : Fin 4))=(⟨t+1,ht⟩ : Fin (m*4)) := by
      apply Fin.ext
      change 0+4*(t/4+1)=t+1
      have hh := Nat.mod_add_div t 4
      omega
    rw [← hindex,hr,← hnext]
    simp only [highVertexOrder_quartet]
    change (graph m A B).Adj
      (!b,DihedralGroup.sr (reflectionIndex A B b c-e i))
      (!b,DihedralGroup.r (e i'))
    rcases he i.val hi' with ha | hb
    · rw [show e i'=e i+highStep A B b c false from ha]
      exact high_bridge_adj m A B b c false _
    · rw [show e i'=e i+highStep A B b c true from hb]
      exact high_bridge_adj m A B b c true _

noncomputable def highLift (m : ℕ) (hm : 2 ≤ m) (A B : ZMod m) (b c : Bool)
    (e : Fin m ≃ ZMod m) (he : HighSteps m A B b c e) :
    Σ x : Vertex m, Σ y : Vertex m, (graph m A B).Walk x y :=
  enumerationWalk (graph m A B) (by omega : 0 < m*4)
    (highVertexOrder m A B b c e) (highVertexOrder_consecutive m A B b c e he)

theorem highLift_isHamiltonian (m : ℕ) (hm : 2 ≤ m) (A B : ZMod m) (b c : Bool)
    (e : Fin m ≃ ZMod m) (he : HighSteps m A B b c e) :
    (highLift m hm A B b c e he).2.2.IsHamiltonian :=
  enumerationWalk_isHamiltonian (graph m A B) _ _ _

theorem exists_high_hamiltonian_path (m : ℕ) (hm : 2 ≤ m) (A B : ZMod m)
    (hAB : IsUnit (B-A)) (b c : Bool) :
    ∃ (x : Vertex m) (y : Vertex m), ∃ q : (graph m A B).Walk x y, q.IsHamiltonian := by
  obtain ⟨e,he⟩ := exists_high_base_order m hm A B hAB b c
  exact ⟨_,_,(highLift m hm A B b c e he).2.2,
    highLift_isHamiltonian m hm A B b c e he⟩

#print axioms highVertexOrder_consecutive
#print axioms highLift_isHamiltonian
#print axioms exists_high_hamiltonian_path
end GillibertFairTraversal.DihedralTwoCycle
