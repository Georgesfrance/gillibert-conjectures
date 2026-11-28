import FairDihedralTwoCycleHighCoverage
import FairDihedralTwoCycleEdgeClasses
import AutEdgeAction

/-! SOURCE ONLY. Actual coverage gives exact intersection counts. -/
namespace GillibertFairTraversal.DihedralTwoCycle
open SimpleGraph

theorem highLift_spokes_subset (m : ℕ) [NeZero m] (hm : 2 ≤ m) (A B : ZMod m)
    (b c : Bool) (e : Fin m ≃ ZMod m) (he : HighSteps m A B b c e) :
    spokes m A B ⊆ walkSeedEdges (graph m A B) (highLift m hm A B b c e he).2.2 := by
  intro f hf
  obtain ⟨h,_,rfl⟩ := Finset.mem_image.mp hf
  simp only [walkSeedEdges,Finset.mem_filter,Finset.mem_univ,true_and]
  exact highLift_contains_spokes m hm A B b c e he h

theorem highLift_selected_rim_subset (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (A B : ZMod m) (b c : Bool) (e : Fin m ≃ ZMod m)
    (he : HighSteps m A B b c e) :
    rimClass m A B b c ⊆
      walkSeedEdges (graph m A B) (highLift m hm A B b c e he).2.2 := by
  intro f hf
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
  simp only [walkSeedEdges,Finset.mem_filter,Finset.mem_univ,true_and]
  exact highLift_contains_selected_rim m hm A B b c e he i

theorem highLift_spoke_count (m : ℕ) [NeZero m] (hm : 2 ≤ m) (A B : ZMod m)
    (b c : Bool) (e : Fin m ≃ ZMod m) (he : HighSteps m A B b c e) :
    ((walkSeedEdges (graph m A B) (highLift m hm A B b c e he).2.2) ∩
      spokes m A B).card = 2*m := by
  rw [Finset.inter_eq_right.mpr (highLift_spokes_subset m hm A B b c e he)]
  exact spokes_card m A B

theorem highLift_selected_rim_count (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (A B : ZMod m) (b c : Bool) (e : Fin m ≃ ZMod m)
    (he : HighSteps m A B b c e) :
    ((walkSeedEdges (graph m A B) (highLift m hm A B b c e he).2.2) ∩
      rimClass m A B b c).card = m := by
  rw [Finset.inter_eq_right.mpr (highLift_selected_rim_subset m hm A B b c e he)]
  exact rimClass_card m A B b c

theorem high_dominant_step_selected (m : ℕ) (A B : ZMod m) (b c : Bool)
    (e : Fin m ≃ ZMod m) (t : ℕ) (ht : t+1 < m*4)
    (hx : (highVertexOrder m A B b c e ⟨t,by omega⟩).1=b)
    (hy : (highVertexOrder m A B b c e ⟨t+1,ht⟩).1=b) :
    ∃ i : ZMod m,
      s(highVertexOrder m A B b c e ⟨t,by omega⟩,
        highVertexOrder m A B b c e ⟨t+1,ht⟩)=(rimEdge m A B b c i).val := by
  let i : Fin m := ⟨t/4,CyclicVoltage.quotient_lt_of_index_lt t m 4
    (by decide) (by omega)⟩
  let j : Fin 4 := ⟨t%4,Nat.mod_lt t (by decide)⟩
  have hindex : finProdFinEquiv (i,j)=(⟨t,by omega⟩ : Fin (m*4)) := by
    apply Fin.ext
    exact Nat.mod_add_div t 4
  rcases CyclicVoltage.successor_quotient_remainder t 4 (by decide) with
    ⟨hinside,hdiv,hrem⟩ | ⟨hlast,hdiv,hrem⟩
  · let j' : Fin 4 := ⟨j.val+1,hinside⟩
    have hnext : finProdFinEquiv (i,j')=(⟨t+1,ht⟩ : Fin (m*4)) := by
      apply Fin.ext
      change (t%4+1)+4*(t/4)=t+1
      have hh := Nat.mod_add_div t 4
      omega
    rw [← hindex] at hx
    rw [← hnext] at hy
    rw [← hindex,← hnext]
    have hcases : j.val=0 ∨ j.val=1 ∨ j.val=2 := by
      have hjbound : j.val+1<4 := hinside
      omega
    rcases hcases with hj | hj | hj
    · have hj₀ : j=(0 : Fin 4) := Fin.ext hj
      rw [hj₀] at hx
      cases b <;> simp [highCode] at hx
    · have hj₁ : j=(1 : Fin 4) := Fin.ext hj
      have hj₂ : j'=(2 : Fin 4) := by apply Fin.ext; change j.val+1=2; omega
      refine ⟨e i,?_⟩
      rw [hj₁,hj₂]
      simp [highCode,rimEdge]
    · have hj₃ : j'=(3 : Fin 4) := by apply Fin.ext; change j.val+1=3; omega
      rw [hj₃] at hy
      cases b <;> simp [highCode] at hy
  · have hj : j=(3 : Fin 4) := by apply Fin.ext; change t%4=3; omega
    rw [← hindex,hj] at hx
    cases b <;> simp [highCode] at hx

theorem highLift_opposite_rim_count (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (A B : ZMod m) (hAB : IsUnit (B-A)) (b c : Bool)
    (e : Fin m ≃ ZMod m) (he : HighSteps m A B b c e) :
    ((walkSeedEdges (graph m A B) (highLift m hm A B b c e he).2.2) ∩
      rimClass m A B b (!c)).card = 0 := by
  apply Finset.card_eq_zero.mpr
  ext f
  apply iff_of_false ?_ (by simp)
  intro hf
  obtain ⟨hfwalk,hfrim⟩ := Finset.mem_inter.mp hf
  have hfedges : f.val ∈ (highLift m hm A B b c e he).2.2.edges :=
    (Finset.mem_filter.mp hfwalk).2
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hfrim
  let x : Vertex m := (b,DihedralGroup.r j)
  let y : Vertex m := (b,DihedralGroup.r j*rimGenerator A B b (!c))
  have hfxy : s(x,y)=f.val := congrArg Subtype.val hj
  rw [← hfxy] at hfedges
  obtain ⟨t,ht,hedge⟩ :=
    (CyclicVoltage.enumerationWalk_mk_mem_edges_iff (graph m A B) _ _ _ x y).mp hfedges
  have hval : s(highVertexOrder m A B b c e ⟨t,by omega⟩,
      highVertexOrder m A B b c e ⟨t+1,ht⟩)=f.val := hedge.trans hfxy
  let f' : (graph m A B).edgeSet :=
    ⟨s(highVertexOrder m A B b c e ⟨t,by omega⟩,
        highVertexOrder m A B b c e ⟨t+1,ht⟩),
      highVertexOrder_consecutive m A B b c e he t ht⟩
  have hff : f'=f := Subtype.ext hval
  have hmem : f' ∈ rimClass m A B b (!c) := hff ▸ hfrim
  have hb := (mk_mem_rimClass_iff m A B b (!c) _ _
    (highVertexOrder_consecutive m A B b c e he t ht)).mp hmem
  obtain ⟨i,hi⟩ := high_dominant_step_selected m A B b c e t ht hb.1 hb.2.1
  have hselected : f'=rimEdge m A B b c i := Subtype.ext hi
  rw [hselected] at hmem
  have hcc := ((rimEdge_mem_rimClass_iff m A B hm hAB b c b (!c) i).mp hmem).2
  cases c <;> simp at hcc

#print axioms highLift_spoke_count
#print axioms highLift_selected_rim_count
#print axioms high_dominant_step_selected
#print axioms highLift_opposite_rim_count
end GillibertFairTraversal.DihedralTwoCycle
