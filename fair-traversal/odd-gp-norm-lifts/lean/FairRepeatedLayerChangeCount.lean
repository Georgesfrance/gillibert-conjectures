import Mathlib

/-! SOURCE ONLY. Exact finite counting of layer changes in repeated
closed layer lists. No graph, Hamilton path, or incidence value is
assumed. The final Fin-indexed predicate matches the output of
enumerationWalk_filtered_edge_count after projecting edges to Bool. -/

namespace GillibertFairTraversal.RepeatedLayerChange
open SimpleGraph

def layerAt {m : ℕ} (hm : 0 < m) (f : Fin m → Bool) (j : ℕ) : Bool :=
  f ⟨j % m,Nat.mod_lt j hm⟩

def baseChanges {m : ℕ} (f : Fin m → Bool) : Finset (Fin (m-1)) :=
  Finset.univ.filter fun i =>
    f ⟨i.val,by omega⟩ ≠ f ⟨i.val+1,by omega⟩

def repeatedChanges {m : ℕ} (hm : 0 < m) (f : Fin m → Bool) (r : ℕ) :
    Finset (Fin (r*m-1)) :=
  Finset.univ.filter fun j => layerAt hm f j.val ≠ layerAt hm f (j.val+1)

def repeatedLayers {m : ℕ} (hm : 0 < m) (f : Fin m → Bool) (r : ℕ) :
    Fin (r*m) → Bool := fun j => layerAt hm f j.val

theorem layerAt_block {m : ℕ} (hm : 0 < m) (f : Fin m → Bool)
    (q i : ℕ) (hi : i < m) :
    layerAt hm f (q*m+i) = f ⟨i,hi⟩ := by
  apply congrArg f
  apply Fin.ext
  simp only [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hi]

theorem block_change_iff {m : ℕ} (hm : 0 < m) (f : Fin m → Bool)
    (q : ℕ) (i : Fin (m-1)) :
    (layerAt hm f (q*m+i.val) ≠ layerAt hm f (q*m+i.val+1)) ↔
      f ⟨i.val,by omega⟩ ≠ f ⟨i.val+1,by omega⟩ := by
  rw [show q*m+i.val+1=q*m+(i.val+1) by omega]
  rw [layerAt_block hm f q i.val (by omega),
    layerAt_block hm f q (i.val+1) (by omega)]

/-- A closed layer list has no transition at a block boundary. -/
theorem remainder_lt_of_change {m : ℕ} (hm : 0 < m) (f : Fin m → Bool)
    (hclosed : f ⟨0,hm⟩ = f ⟨m-1,by omega⟩)
    (j : ℕ) (hj : layerAt hm f j ≠ layerAt hm f (j+1)) :
    j % m < m-1 := by
  have hrem := Nat.mod_lt j hm
  by_contra h
  have hlast : j%m=m-1 := by omega
  have hboundary : j%m+1=m := by omega
  have heq : j+1=(j/m+1)*m := by
    have hdecomp := Nat.mod_add_div j m
    nlinarith
  have hnext : (j+1)%m=0 := by rw [heq]; simp
  have hprev : layerAt hm f j = f ⟨m-1,by omega⟩ :=
    congrArg f (Fin.ext hlast)
  have hend : layerAt hm f (j+1) = f ⟨0,hm⟩ :=
    congrArg f (Fin.ext hnext)
  exact hj (hprev.trans (hclosed.symm.trans hend.symm))

def blockStep {m r : ℕ} (q : Fin r) (i : Fin (m-1)) : Fin (r*m-1) :=
  ⟨q.val*m+i.val,by
    have hq : q.val+1 ≤ r := by omega
    have hmul := Nat.mul_le_mul_right m hq
    have hi : i.val+1 < m := by omega
    have hbound : q.val*m+i.val+1 < r*m := by nlinarith
    omega⟩

/-- Each real change occurs in exactly one block at a nonboundary index. -/
theorem repeated_change_count {m : ℕ} (hm : 0 < m) (f : Fin m → Bool)
    (hclosed : f ⟨0,hm⟩ = f ⟨m-1,by omega⟩) (r : ℕ) :
    (repeatedChanges hm f r).card = r*(baseChanges f).card := by
  classical
  have hcard : ((Finset.univ : Finset (Fin r)).product (baseChanges f)).card =
      (repeatedChanges hm f r).card := by
    refine Finset.card_bij (fun z _ => blockStep z.1 z.2) ?_ ?_ ?_
    · intro z hz
      have hi := (Finset.mem_filter.mp (Finset.mem_product.mp hz).2).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      change layerAt hm f (z.1.val*m+z.2.val) ≠
        layerAt hm f (z.1.val*m+z.2.val+1)
      exact (block_change_iff hm f z.1.val z.2).mpr hi
    · intro z _ w _ he
      have hval := congrArg Fin.val he
      change z.1.val*m+z.2.val=w.1.val*m+w.2.val at hval
      have hz : z.2.val < m := by have := z.2.isLt; omega
      have hw : w.2.val < m := by have := w.2.isLt; omega
      have hrem := congrArg (fun a : ℕ => a%m) hval
      simp only [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hz,
        Nat.mod_eq_of_lt hw] at hrem
      have hsecond : z.2=w.2 := Fin.ext hrem
      have hmul : z.1.val*m=w.1.val*m := by omega
      have hfirst : z.1=w.1 := Fin.ext (Nat.eq_of_mul_eq_mul_right hm hmul)
      exact Prod.ext hfirst hsecond
    · intro j hj
      have hchange := (Finset.mem_filter.mp hj).2
      have hrem := remainder_lt_of_change hm f hclosed j.val hchange
      let q : Fin r := ⟨j.val/m,(Nat.div_lt_iff_lt_mul hm).mpr (by
        have := j.isLt
        omega)⟩
      let i : Fin (m-1) := ⟨j.val%m,hrem⟩
      have hval : q.val*m+i.val=j.val := by
        have hdecomp := Nat.mod_add_div j.val m
        dsimp [q,i]
        nlinarith
      have he : blockStep q i=j := Fin.ext hval
      refine ⟨(q,i),?_,he⟩
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
      apply (block_change_iff hm f q.val i).mp
      rw [hval]
      exact hchange
  rw [Finset.product_eq_sprod,Finset.card_product,Finset.card_univ,Fintype.card_fin] at hcard
  exact hcard.symm

theorem repeated_layers_change_count {m : ℕ} (hm : 0 < m) (f : Fin m → Bool)
    (hclosed : f ⟨0,hm⟩ = f ⟨m-1,by omega⟩) (r : ℕ) :
    (baseChanges (repeatedLayers hm f r)).card = r*(baseChanges f).card := by
  change (repeatedChanges hm f r).card = r*(baseChanges f).card
  exact repeated_change_count hm f hclosed r

theorem bool_spoke_iff (a b : Bool) : s(a,b)=s(false,true) ↔ a≠b := by
  cases a <;> cases b <;> decide

/-- Directly usable after enumerationWalk_filtered_edge_count. -/
theorem repeated_spoke_count {m : ℕ} (hm : 0 < m) (f : Fin m → Bool)
    (hclosed : f ⟨0,hm⟩ = f ⟨m-1,by omega⟩) (r : ℕ) :
    (Finset.univ.filter fun j : Fin (r*m-1) =>
      s(layerAt hm f j.val,layerAt hm f (j.val+1))=s(false,true)).card =
      r*(baseChanges f).card := by
  simpa only [bool_spoke_iff,repeatedChanges] using repeated_change_count hm f hclosed r

#print axioms remainder_lt_of_change
#print axioms repeated_change_count
#print axioms repeated_layers_change_count
#print axioms repeated_spoke_count

end GillibertFairTraversal.RepeatedLayerChange
