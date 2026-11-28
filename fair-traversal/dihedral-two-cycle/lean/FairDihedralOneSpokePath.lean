import FairDihedralRimCycleOrder
import FairCyclicVoltageEnumerationCounts

/-! SOURCE ONLY. LOW_c reverses the outer cycle cut at color c,
crosses the actual spoke at r0, then traverses the inner cut cycle. -/
namespace GillibertFairTraversal.DihedralTwoCycle
open SimpleGraph
open CyclicVoltage OddGPCRT

def reverseOrder {W : Type*} {N : ℕ} (e : Fin N ≃ W) : Fin N ≃ W :=
  ({ toFun := Fin.rev, invFun := Fin.rev,
     left_inv := by intro i; simp,
     right_inv := by intro i; simp } : Fin N ≃ Fin N) |>.trans e

theorem reverseOrder_first {W : Type*} {N : ℕ} (hN : 0 < N) (e : Fin N ≃ W) :
    reverseOrder e ⟨0,hN⟩=e ⟨N-1,by omega⟩ := by
  change e (Fin.rev ⟨0,hN⟩)=e ⟨N-1,by omega⟩
  rfl

theorem reverseOrder_last {W : Type*} {N : ℕ} (hN : 0 < N) (e : Fin N ≃ W) :
    reverseOrder e ⟨N-1,by omega⟩=e ⟨0,hN⟩ := by
  change e (Fin.rev ⟨N-1,by omega⟩)=e ⟨0,hN⟩
  congr 1
  apply Fin.ext
  change N-(N-1+1)=0
  omega

theorem reverseOrder_consecutive {W : Type*} {N : ℕ} (G : SimpleGraph W)
    (e : Fin N ≃ W)
    (he : ∀ k (hk : k+1 < N),G.Adj (e ⟨k,by omega⟩) (e ⟨k+1,hk⟩))
    (k : ℕ) (hk : k+1 < N) :
    G.Adj (reverseOrder e ⟨k,by omega⟩) (reverseOrder e ⟨k+1,hk⟩) := by
  let j := N-(k+2)
  have hj : j+1 < N := by dsimp [j]; omega
  have hi0 : Fin.rev (⟨k,by omega⟩ : Fin N)=⟨j+1,hj⟩ := by
    apply Fin.ext
    change N-(k+1)=j+1
    dsimp [j]
    omega
  have hi1 : Fin.rev (⟨k+1,hk⟩ : Fin N)=⟨j,by omega⟩ := by
    apply Fin.ext
    rfl
  change G.Adj (e (Fin.rev ⟨k,by omega⟩)) (e (Fin.rev ⟨k+1,hk⟩))
  rw [hi0,hi1]
  exact (he j hj).symm

noncomputable def lowLayerOrder (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (A B : ZMod m) (hAB : IsUnit (B-A)) (c b : Bool) :
    Fin (m*2) ≃ DihedralGroup m :=
  if b then rimCutOrder m hm A B hAB true c
  else reverseOrder (rimCutOrder m hm A B hAB false c)

noncomputable def lowLayerShear (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (A B : ZMod m) (hAB : IsUnit (B-A)) (c : Bool) :
    (Bool × Fin (m*2)) ≃ Vertex m where
  toFun x := (x.1,lowLayerOrder m hm A B hAB c x.1 x.2)
  invFun x := (x.1,(lowLayerOrder m hm A B hAB c x.1).symm x.2)
  left_inv := by rintro ⟨b,i⟩; simp
  right_inv := by rintro ⟨b,i⟩; simp

def lowBlockIndex (m : ℕ) (b : Fin 2) (i : Fin (m*2)) : Fin (m*4) :=
  finCongr (by omega : 2*(m*2)=m*4) (finProdFinEquiv (b,i))

noncomputable def lowVertexOrder (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (A B : ZMod m) (hAB : IsUnit (B-A)) (c : Bool) : Fin (m*4) ≃ Vertex m :=
  (finCongr (by omega : m*4=2*(m*2))).trans
    ((finProdFinEquiv.symm : Fin (2*(m*2)) ≃ Fin 2 × Fin (m*2)).trans
      ((Equiv.prodCongr rimKindCode (Equiv.refl _)).trans
        (lowLayerShear m hm A B hAB c)))

theorem lowVertexOrder_apply (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (A B : ZMod m) (hAB : IsUnit (B-A)) (c : Bool)
    (b : Fin 2) (i : Fin (m*2)) :
    lowVertexOrder m hm A B hAB c (lowBlockIndex m b i)=
      (rimKindCode b,lowLayerOrder m hm A B hAB c (rimKindCode b) i) := by
  simp only [lowVertexOrder,lowBlockIndex,Equiv.trans_apply]
  have hi : finCongr (by omega : m*4=2*(m*2))
      (finCongr (by omega : 2*(m*2)=m*4) (finProdFinEquiv (b,i)))=
        finProdFinEquiv (b,i) := by apply Fin.ext; rfl
  rw [hi,Equiv.symm_apply_apply]
  rfl

theorem lowLayerOrder_consecutive (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (A B : ZMod m) (hAB : IsUnit (B-A)) (c b : Bool)
    (k : ℕ) (hk : k+1 < m*2) :
    (graph m A B).Adj (b,lowLayerOrder m hm A B hAB c b ⟨k,by omega⟩)
      (b,lowLayerOrder m hm A B hAB c b ⟨k+1,hk⟩) := by
  cases b
  · let G := (graph m A B).comap (fun h : DihedralGroup m => (false,h))
    exact reverseOrder_consecutive G (rimCutOrder m hm A B hAB false c)
      (rimCutOrder_consecutive m hm A B hAB false c) k hk
  · exact rimCutOrder_consecutive m hm A B hAB true c k hk

theorem lowLayerOrder_outer_last (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (A B : ZMod m) (hAB : IsUnit (B-A)) (c : Bool) :
    lowLayerOrder m hm A B hAB c false ⟨m*2-1,by omega⟩=DihedralGroup.r 0 := by
  change reverseOrder (rimCutOrder m hm A B hAB false c) ⟨m*2-1,by omega⟩= _
  rw [reverseOrder_last (by omega),rimCutOrder_first]

theorem lowLayerOrder_inner_first (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (A B : ZMod m) (hAB : IsUnit (B-A)) (c : Bool) :
    lowLayerOrder m hm A B hAB c true ⟨0,by omega⟩=DihedralGroup.r 0 :=
  rimCutOrder_first m hm A B hAB true c

theorem lowVertexOrder_consecutive (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (A B : ZMod m) (hAB : IsUnit (B-A)) (c : Bool)
    (t : ℕ) (ht : t+1 < m*4) :
    (graph m A B).Adj (lowVertexOrder m hm A B hAB c ⟨t,by omega⟩)
      (lowVertexOrder m hm A B hAB c ⟨t+1,ht⟩) := by
  let N := m*2
  let b : Fin 2 := ⟨t/N,quotient_lt_of_index_lt t 2 N (by omega) (by dsimp [N]; omega)⟩
  let i : Fin (m*2) := ⟨t%N,Nat.mod_lt t (by omega)⟩
  have hindex : lowBlockIndex m b i=(⟨t,by omega⟩ : Fin (m*4)) := by
    apply Fin.ext
    exact Nat.mod_add_div t N
  rcases successor_quotient_remainder t N (by dsimp [N]; omega) with hs | hs
  · let i' : Fin (m*2) := ⟨i.val+1,hs.1⟩
    have hnext : lowBlockIndex m b i'=(⟨t+1,ht⟩ : Fin (m*4)) := by
      apply Fin.ext
      change (t%N+1)+N*(t/N)=t+1
      have hh := Nat.mod_add_div t N
      omega
    rw [← hindex,← hnext,lowVertexOrder_apply,lowVertexOrder_apply]
    exact lowLayerOrder_consecutive m hm A B hAB c (rimKindCode b) i.val hs.1
  · have hq : t/N=0 := by
      have hq' : t/N+1 < 2 := by
        rw [← hs.2.1]
        exact quotient_lt_of_index_lt (t+1) 2 N (by omega) (by dsimp [N]; omega)
      have hz : t/N < 1 := Nat.lt_of_succ_lt_succ hq'
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hz)
    have hb : b=0 := by apply Fin.ext; exact hq
    have hi : i.val=m*2-1 := by change t%N=N-1; omega
    have hboundary : t+1=N := by
      have hh := Nat.mod_add_div t N
      rw [hq,Nat.mul_zero,Nat.add_zero] at hh
      omega
    have hnext : lowBlockIndex m (1 : Fin 2) (0 : Fin (m*2))=
        (⟨t+1,ht⟩ : Fin (m*4)) := by
      apply Fin.ext
      change 0+(m*2)*1=t+1
      simp only [zero_add,Nat.mul_one]
      exact hboundary.symm
    have hi' : i=(⟨m*2-1,by omega⟩ : Fin (m*2)) := Fin.ext hi
    rw [← hindex,hb,hi',← hnext,lowVertexOrder_apply,lowVertexOrder_apply]
    change (graph m A B).Adj
      (false,lowLayerOrder m hm A B hAB c false ⟨m*2-1,by omega⟩)
      (true,lowLayerOrder m hm A B hAB c true ⟨0,by omega⟩)
    rw [lowLayerOrder_outer_last,lowLayerOrder_inner_first]
    exact spoke_adj m A B _

noncomputable def lowWalk (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (A B : ZMod m) (hAB : IsUnit (B-A)) (c : Bool) :
    Σ x : Vertex m,Σ y : Vertex m,(graph m A B).Walk x y :=
  enumerationWalk (graph m A B) (by omega : 0 < m*4) (lowVertexOrder m hm A B hAB c)
    (lowVertexOrder_consecutive m hm A B hAB c)

theorem lowWalk_isHamiltonian (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (A B : ZMod m) (hAB : IsUnit (B-A)) (c : Bool) :
    (lowWalk m hm A B hAB c).2.2.IsHamiltonian :=
  enumerationWalk_isHamiltonian _ _ _ _

theorem lowVertexOrder_layer (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (A B : ZMod m) (hAB : IsUnit (B-A)) (c : Bool) (t : Fin (m*4)) :
    (lowVertexOrder m hm A B hAB c t).1=decide (m*2 ≤ t.val) := by
  classical
  let N := m*2
  have hN : 0 < N := by dsimp [N]; omega
  let b : Fin 2 := ⟨t.val/N,quotient_lt_of_index_lt t.val 2 N hN
    (by have := t.isLt; dsimp [N]; omega)⟩
  let i : Fin (m*2) := ⟨t.val%N,Nat.mod_lt t.val hN⟩
  have hindex : lowBlockIndex m b i=t := by
    apply Fin.ext
    exact Nat.mod_add_div t.val N
  have hleft := congrArg Prod.fst (lowVertexOrder_apply m hm A B hAB c b i)
  rw [hindex] at hleft
  rw [hleft]
  change decide (b.val=1)=decide (m*2 ≤ t.val)
  have hb := b.isLt
  change t.val/N < 2 at hb
  have hdiv : 1 ≤ t.val/N ↔ N ≤ t.val := by
    simpa only [one_mul] using (Nat.le_div_iff_mul_le hN : 1 ≤ t.val/N ↔ 1*N ≤ t.val)
  have hiff : b.val=1 ↔ m*2 ≤ t.val := by
    change t.val/N=1 ↔ m*2 ≤ t.val
    change 1 ≤ t.val/N ↔ m*2 ≤ t.val at hdiv
    omega
  by_cases h : b.val=1
  · simp [h,hiff.mp h]
  · have hh : ¬m*2 ≤ t.val := fun hh => h (hiff.mpr hh)
    simp [h,hh]

theorem low_spoke_projection_iff {H : Type*} (x y : Bool × H) :
    s(x,y).map Prod.fst=s(false,true) ↔ x.1≠y.1 := by
  rcases x with ⟨b,x⟩
  rcases y with ⟨c,y⟩
  cases b <;> cases c <;> simp

theorem lowVertexOrder_spoke_step_iff (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (A B : ZMod m) (hAB : IsUnit (B-A)) (c : Bool) (t : ℕ) (ht : t+1 < m*4) :
    s(lowVertexOrder m hm A B hAB c ⟨t,by omega⟩,
      lowVertexOrder m hm A B hAB c ⟨t+1,ht⟩).map Prod.fst=s(false,true) ↔ t+1=m*2 := by
  rw [low_spoke_projection_iff,lowVertexOrder_layer,lowVertexOrder_layer]
  by_cases h0 : m*2 ≤ t <;> by_cases h1 : m*2 ≤ t+1 <;>
    simp [h0,h1] <;> omega

theorem lowWalk_spoke_count (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (A B : ZMod m) (hAB : IsUnit (B-A)) (c : Bool) :
    (((lowWalk m hm A B hAB c).2.2.edges.toFinset).filter
      fun e => e.map Prod.fst=s(false,true)).card=1 := by
  classical
  rw [show (((lowWalk m hm A B hAB c).2.2.edges.toFinset).filter
      fun e => e.map Prod.fst=s(false,true)).card=
      (Finset.univ.filter fun i : Fin (m*4-1) =>
        (consecutiveEdge (lowVertexOrder m hm A B hAB c) i).map Prod.fst=s(false,true)).card from
        enumerationWalk_filtered_edge_count (graph m A B) _ _ _ _]
  let j : Fin (m*4-1) := ⟨m*2-1,by omega⟩
  have hset : (Finset.univ.filter fun i : Fin (m*4-1) =>
      (consecutiveEdge (lowVertexOrder m hm A B hAB c) i).map Prod.fst=s(false,true))={j} := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    rw [show (consecutiveEdge (lowVertexOrder m hm A B hAB c) i).map Prod.fst=s(false,true) ↔
      i.val+1=m*2 from lowVertexOrder_spoke_step_iff m hm A B hAB c i.val (by omega)]
    constructor
    · intro h
      apply Fin.ext
      change i.val=m*2-1
      omega
    · intro h
      subst i
      dsimp [j]
      omega
  rw [hset,Finset.card_singleton]

theorem exists_one_spoke_hamiltonian_path (m : ℕ) (hm : 2 ≤ m)
    (A B : ZMod m) (hAB : IsUnit (B-A)) (c : Bool) :
    ∃ x y : Vertex m,∃ q : (graph m A B).Walk x y,
      q.IsHamiltonian ∧ (q.edges.toFinset.filter
        fun e => e.map Prod.fst=s(false,true)).card=1 := by
  have : NeZero m := ⟨by omega⟩
  let q := lowWalk m hm A B hAB c
  exact ⟨q.1,q.2.1,q.2.2,lowWalk_isHamiltonian m hm A B hAB c,
    lowWalk_spoke_count m hm A B hAB c⟩

#print axioms rimCutOrder_consecutive
#print axioms lowVertexOrder_consecutive
#print axioms lowWalk_isHamiltonian
#print axioms lowWalk_spoke_count
#print axioms exists_one_spoke_hamiltonian_path
end GillibertFairTraversal.DihedralTwoCycle
