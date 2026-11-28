import FairDihedralTwoCycleHighLift

/-! SOURCE ONLY: concrete edges in the actual HIGH Hamiltonian walk. -/
namespace GillibertFairTraversal.DihedralTwoCycle
open SimpleGraph CyclicVoltage

theorem highLift_quartet_edge (m : ℕ) (hm : 2 ≤ m) (A B : ZMod m) (b c : Bool)
    (e : Fin m ≃ ZMod m) (he : HighSteps m A B b c e)
    (i : Fin m) (j : Fin 4) (hj : j.val+1 < 4) :
    s(highVertexOrder m A B b c e (finProdFinEquiv (i,j)),
      highVertexOrder m A B b c e (finProdFinEquiv (i,⟨j.val+1,hj⟩))) ∈
      (highLift m hm A B b c e he).2.2.edges := by
  apply (enumerationWalk_mk_mem_edges_iff (graph m A B) _ _ _ _ _).mpr
  have hi := i.isLt
  refine ⟨4*i.val+j.val,by omega,?_⟩
  have h0 : (⟨4*i.val+j.val,by omega⟩ : Fin (m*4)) =
      finProdFinEquiv (i,j) := by
    apply Fin.ext
    change 4*i.val+j.val=j.val+4*i.val
    omega
  have h1 : (⟨4*i.val+j.val+1,by omega⟩ : Fin (m*4)) =
      finProdFinEquiv (i,⟨j.val+1,hj⟩) := by
    apply Fin.ext
    change 4*i.val+j.val+1=j.val+1+4*i.val
    omega
  rw [h0,h1]

theorem highLift_contains_spokes (m : ℕ) (hm : 2 ≤ m) (A B : ZMod m) (b c : Bool)
    (e : Fin m ≃ ZMod m) (he : HighSteps m A B b c e) (h : DihedralGroup m) :
    s((false,h),(true,h)) ∈ (highLift m hm A B b c e he).2.2.edges := by
  cases h with
  | r i =>
      have hh := highLift_quartet_edge m hm A B b c e he
        (e.symm i) (0 : Fin 4) (by decide)
      cases b <;> simpa [highCode,Sym2.eq_swap] using hh
  | sr i =>
      have hh := highLift_quartet_edge m hm A B b c e he
        (e.symm (reflectionIndex A B b c-i)) (2 : Fin 4) (by decide)
      cases b <;> simpa [highCode,Sym2.eq_swap] using hh

theorem highLift_contains_selected_rim (m : ℕ) (hm : 2 ≤ m) (A B : ZMod m)
    (b c : Bool) (e : Fin m ≃ ZMod m) (he : HighSteps m A B b c e) (i : ZMod m) :
    (rimEdge m A B b c i).val ∈ (highLift m hm A B b c e he).2.2.edges := by
  have hh := highLift_quartet_edge m hm A B b c e he
    (e.symm i) (1 : Fin 4) (by decide)
  simpa [highCode,rimEdge] using hh

#print axioms highLift_quartet_edge
#print axioms highLift_contains_spokes
#print axioms highLift_contains_selected_rim
end GillibertFairTraversal.DihedralTwoCycle
