import FairEvenGPGraph
import FairEvenGPEdgeClasses
import FairCyclicVoltageEnumerationCounts
import FairCyclicVoltageIndexStep
import Mathlib.Logic.Equiv.Fin.Basic

/-! SOURCE ONLY until separately checked. The LOW path is constructed,
not assumed: outer ring in natural order, one spoke, then the inner ring
with unit step. All published cyclic sources and gelled HIGH sources stay
unchanged. -/
namespace GillibertFairTraversal.EvenGP
open SimpleGraph
open CyclicVoltage

def lowSideCode : Fin 2 ≃ Bool where
  toFun i := decide (i.val=1)
  invFun b := if b then 1 else 0
  left_inv i := by fin_cases i <;> rfl
  right_inv b := by cases b <;> rfl

def innerAffineEquiv (m : ℕ) (u : (ZMod (2*m))ˣ) :
    ZMod (2*m) ≃ ZMod (2*m) where
  toFun x := ((2*m-1 : ℕ) : ZMod (2*m))+(u : ZMod (2*m))*x
  invFun x := ((u⁻¹ : (ZMod (2*m))ˣ) : ZMod (2*m))*
    (x-((2*m-1 : ℕ) : ZMod (2*m)))
  left_inv x := by simp [← mul_assoc]
  right_inv x := by simp [← mul_assoc]

def lowLayerShear (m : ℕ) (u : (ZMod (2*m))ˣ) :
    (Bool × ZMod (2*m)) ≃ (Bool × ZMod (2*m)) where
  toFun x := (x.1,if x.1 then innerAffineEquiv m u x.2 else x.2)
  invFun x := (x.1,if x.1 then (innerAffineEquiv m u).symm x.2 else x.2)
  left_inv x := by rcases x with ⟨s,t⟩; cases s <;> simp
  right_inv x := by rcases x with ⟨s,t⟩; cases s <;> simp

def lowBlockIndex (m : ℕ) (s : Fin 2) (i : Fin (2*m)) : Fin (m*4) :=
  finCongr (by omega : 2*(2*m)=m*4) (finProdFinEquiv (s,i))

def oneSpokeVertexOrder (m : ℕ) [NeZero (2*m)] (u : (ZMod (2*m))ˣ) :
    Fin (m*4) ≃ Bool × ZMod (2*m) :=
  (finCongr (by omega : m*4=2*(2*m))).trans
    ((finProdFinEquiv.symm : Fin (2*(2*m)) ≃ Fin 2 × Fin (2*m)).trans
      ((Equiv.prodCongr lowSideCode (ZMod.finEquiv (2*m)).toEquiv).trans
        (lowLayerShear m u)))

theorem oneSpokeVertexOrder_apply (m : ℕ) [NeZero (2*m)]
    (u : (ZMod (2*m))ˣ) (s : Fin 2) (i : Fin (2*m)) :
    oneSpokeVertexOrder m u (lowBlockIndex m s i)=
      (lowSideCode s,if lowSideCode s then
        ((2*m-1 : ℕ) : ZMod (2*m))+(u : ZMod (2*m))*(i.val : ZMod (2*m))
        else (i.val : ZMod (2*m))) := by
  simp only [oneSpokeVertexOrder,lowBlockIndex,Equiv.trans_apply]
  have hi : finCongr (by omega : m*4=2*(2*m))
      (finCongr (by omega : 2*(2*m)=m*4) (finProdFinEquiv (s,i)))=
        finProdFinEquiv (s,i) := by apply Fin.ext; rfl
  rw [hi,Equiv.symm_apply_apply]
  change (lowLayerShear m u) (lowSideCode s,ZMod.finEquiv (2*m) i)=_
  rw [residue_fin_eq_natCast]
  rfl

theorem oneSpokeVertexOrder_consecutive (m k : ℕ) [NeZero (2*m)]
    (hm : 2 ≤ m) (u : (ZMod (2*m))ˣ) (hu : (u : ZMod (2*m))=(k : ZMod (2*m)))
    (t : ℕ) (ht : t+1 < m*4) :
    (graph m k).Adj (oneSpokeVertexOrder m u ⟨t,by omega⟩)
      (oneSpokeVertexOrder m u ⟨t+1,ht⟩) := by
  let n := 2*m
  have hn : 2 ≤ n := by dsimp [n]; omega
  let s : Fin 2 := ⟨t/n,quotient_lt_of_index_lt t 2 n (by omega) (by dsimp [n]; omega)⟩
  let i : Fin (2*m) := ⟨t%n,Nat.mod_lt t (by omega)⟩
  have hindex : lowBlockIndex m s i=(⟨t,by omega⟩ : Fin (m*4)) := by
    apply Fin.ext
    exact Nat.mod_add_div t n
  rcases successor_quotient_remainder t n hn with
    ⟨hinside,hdiv,hrem⟩ | ⟨hlast,hdiv,hrem⟩
  · let i' : Fin (2*m) := ⟨i.val+1,hinside⟩
    have hnext : lowBlockIndex m s i'=(⟨t+1,ht⟩ : Fin (m*4)) := by
      apply Fin.ext
      change (t%n+1)+n*(t/n)=t+1
      have hh := Nat.mod_add_div t n
      omega
    rw [← hindex,← hnext,oneSpokeVertexOrder_apply,oneSpokeVertexOrder_apply]
    cases hside : lowSideCode s
    · change (graph m k).Adj (false,(i.val : ZMod (2*m)))
        (false,(i'.val : ZMod (2*m)))
      simpa [i',Nat.cast_add] using
        outer_adj m k hm (i.val : ZMod (2*m))
    · change (graph m k).Adj
        (true,((2*m-1 : ℕ) : ZMod (2*m))+(u : ZMod (2*m))*(i.val : ZMod (2*m)))
        (true,((2*m-1 : ℕ) : ZMod (2*m))+(u : ZMod (2*m))*(i'.val : ZMod (2*m)))
      have hk : (k : ZMod (2*m)) ≠ 0 := by
        intro hzero
        have hunitzero : (u : ZMod (2*m))=0 := hu.trans hzero
        have h10 : (1 : ZMod (2*m))=0 := by
          calc
            1 = ((u⁻¹ : (ZMod (2*m))ˣ) : ZMod (2*m))*(u : ZMod (2*m)) := by simp
            _ = 0 := by rw [hunitzero,mul_zero]
        exact cyclic_one_ne_zero (2*m) (by omega) h10
      have hphase : ((2*m-1 : ℕ) : ZMod (2*m))+
          (u : ZMod (2*m))*(i'.val : ZMod (2*m))=
          (((2*m-1 : ℕ) : ZMod (2*m))+(u : ZMod (2*m))*(i.val : ZMod (2*m)))+
            (k : ZMod (2*m)) := by
        dsimp only [i']
        rw [Nat.cast_add,Nat.cast_one,← hu]
        ring
      simpa only [hphase] using
        inner_adj m k hk (((2*m-1 : ℕ) : ZMod (2*m))+(u : ZMod (2*m))*(i.val : ZMod (2*m)))
  · have hs' : t/n+1<2 := by
      rw [← hdiv]
      exact quotient_lt_of_index_lt (t+1) 2 n (by omega) (by dsimp [n]; omega)
    have hquo : t/n=0 :=
      Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ hs'))
    have hs0 : s=(0 : Fin 2) := by apply Fin.ext; exact hquo
    have hiLast : i.val=2*m-1 := by
      change t%n=n-1
      omega
    have hboundary : t+1=n := by
      have hh := Nat.mod_add_div t n
      rw [hquo,Nat.mul_zero,Nat.add_zero] at hh
      omega
    have hnext : lowBlockIndex m (1 : Fin 2) (0 : Fin (2*m))=
        (⟨t+1,ht⟩ : Fin (m*4)) := by
      apply Fin.ext
      change 0+(2*m)*1=t+1
      simp only [zero_add,Nat.mul_one]
      exact hboundary.symm
    rw [← hindex,hs0,← hnext,oneSpokeVertexOrder_apply,oneSpokeVertexOrder_apply]
    simpa [lowSideCode,hiLast] using spoke_adj m k (((2*m-1 : ℕ) : ZMod (2*m)))

noncomputable def oneSpokePath (m k : ℕ) [NeZero (2*m)] (hm : 2 ≤ m)
    (u : (ZMod (2*m))ˣ) (hu : (u : ZMod (2*m))=(k : ZMod (2*m))) :
    Σ a : Bool × ZMod (2*m),Σ b : Bool × ZMod (2*m),(graph m k).Walk a b :=
  enumerationWalk (graph m k) (by omega : 0 < m*4) (oneSpokeVertexOrder m u)
    (oneSpokeVertexOrder_consecutive m k hm u hu)

theorem oneSpokePath_isHamiltonian (m k : ℕ) [NeZero (2*m)] (hm : 2 ≤ m)
    (u : (ZMod (2*m))ˣ) (hu : (u : ZMod (2*m))=(k : ZMod (2*m))) :
    (oneSpokePath m k hm u hu).2.2.IsHamiltonian :=
  enumerationWalk_isHamiltonian (graph m k) _ _ _

theorem oneSpokeVertexOrder_layer (m : ℕ) [NeZero (2*m)] (hm : 2 ≤ m)
    (u : (ZMod (2*m))ˣ) (t : Fin (m*4)) :
    (oneSpokeVertexOrder m u t).1=decide (2*m ≤ t.val) := by
  classical
  let n := 2*m
  have hn : 0 < n := by dsimp [n]; omega
  let s : Fin 2 := ⟨t.val/n,quotient_lt_of_index_lt t.val 2 n hn (by have := t.isLt; dsimp [n]; omega)⟩
  let i : Fin (2*m) := ⟨t.val%n,Nat.mod_lt t.val hn⟩
  have hindex : lowBlockIndex m s i=t := by
    apply Fin.ext
    exact Nat.mod_add_div t.val n
  have hleft := congrArg Prod.fst (oneSpokeVertexOrder_apply m u s i)
  rw [hindex] at hleft
  rw [hleft]
  change decide (s.val=1)=decide (2*m ≤ t.val)
  have hq := s.isLt
  change t.val/n<2 at hq
  have hdiv : 1 ≤ t.val/n ↔ n ≤ t.val := by
    simpa only [one_mul] using (Nat.le_div_iff_mul_le hn : 1 ≤ t.val/n ↔ 1*n ≤ t.val)
  have hiff : s.val=1 ↔ 2*m ≤ t.val := by
    change t.val/n=1 ↔ 2*m ≤ t.val
    change 1 ≤ t.val/n ↔ 2*m ≤ t.val at hdiv
    omega
  by_cases hs : s.val=1
  · have ht := hiff.mp hs
    simp [hs,ht]
  · have ht : ¬(2*m ≤ t.val) := fun ht => hs (hiff.mpr ht)
    simp [hs,ht]

theorem sym2_spoke_projection_iff (m : ℕ) (x y : Bool × ZMod (2*m)) :
    (s(x,y)).map Prod.fst=s(false,true) ↔ x.1≠y.1 := by
  rcases x with ⟨s,x⟩
  rcases y with ⟨t,y⟩
  cases s <;> cases t <;> simp

theorem oneSpokeVertexOrder_spoke_step_iff (m : ℕ) [NeZero (2*m)]
    (hm : 2 ≤ m) (u : (ZMod (2*m))ˣ) (t : ℕ) (ht : t+1 < m*4) :
    (s(oneSpokeVertexOrder m u ⟨t,by omega⟩,
      oneSpokeVertexOrder m u ⟨t+1,ht⟩)).map Prod.fst=s(false,true) ↔ t+1=2*m := by
  rw [sym2_spoke_projection_iff,oneSpokeVertexOrder_layer m hm,
    oneSpokeVertexOrder_layer m hm]
  by_cases h0 : 2*m ≤ t <;> by_cases h1 : 2*m ≤ t+1 <;>
    simp [h0,h1] <;> omega

theorem oneSpokePath_spoke_count (m k : ℕ) [NeZero (2*m)] (hm : 2 ≤ m)
    (u : (ZMod (2*m))ˣ) (hu : (u : ZMod (2*m))=(k : ZMod (2*m))) :
    (((oneSpokePath m k hm u hu).2.2.edges.toFinset).filter
      fun e => e.map Prod.fst=s(false,true)).card=1 := by
  classical
  rw [show (((oneSpokePath m k hm u hu).2.2.edges.toFinset).filter
      fun e => e.map Prod.fst=s(false,true)).card=
      (Finset.univ.filter fun i : Fin (m*4-1) =>
        (consecutiveEdge (oneSpokeVertexOrder m u) i).map Prod.fst=s(false,true)).card from
        enumerationWalk_filtered_edge_count (graph m k) _ _ _ _]
  let j : Fin (m*4-1) := ⟨2*m-1,by omega⟩
  have hset : (Finset.univ.filter fun i : Fin (m*4-1) =>
      (consecutiveEdge (oneSpokeVertexOrder m u) i).map Prod.fst=s(false,true))={j} := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    rw [show (consecutiveEdge (oneSpokeVertexOrder m u) i).map Prod.fst=s(false,true) ↔
        i.val+1=2*m from oneSpokeVertexOrder_spoke_step_iff m hm u i.val (by omega)]
    constructor
    · intro h
      apply Fin.ext
      change i.val=2*m-1
      omega
    · intro h
      subst i
      dsimp [j]
      omega
  rw [hset,Finset.card_singleton]

theorem mem_spokes_iff_projection (m k : ℕ) [NeZero (2*m)]
    (e : (graph m k).edgeSet) :
    e ∈ spokes m k ↔ e.val.map Prod.fst=s(false,true) := by
  rcases e with ⟨e,he⟩
  induction e using Sym2.ind with
  | _ x y =>
    exact (mk_mem_spokes_iff m k x y he).trans (sym2_spoke_projection_iff m x y).symm

theorem walkSeed_spoke_count_eq_projection (m k : ℕ) [NeZero (2*m)]
    {a b : Bool × ZMod (2*m)} (q : (graph m k).Walk a b) :
    ((walkSeedEdges (graph m k) q) ∩ spokes m k).card=
      (q.edges.toFinset.filter fun e => e.map Prod.fst=s(false,true)).card := by
  classical
  apply Finset.card_bij (fun e _ => e.val)
  · intro e he
    obtain ⟨hs,ht⟩ := Finset.mem_inter.mp he
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ?_,?_⟩
    · simpa only [walkSeedEdges,Finset.mem_filter,Finset.mem_univ,true_and] using hs
    · exact (mem_spokes_iff_projection m k e).mp ht
  · intro e he f hf h
    exact Subtype.ext h
  · intro e he
    obtain ⟨hm,hproj⟩ := Finset.mem_filter.mp he
    have hmem := List.mem_toFinset.mp hm
    let f : (graph m k).edgeSet := ⟨e,q.edges_subset_edgeSet hmem⟩
    refine ⟨f,Finset.mem_inter.mpr ⟨?_,?_⟩,rfl⟩
    · simpa only [walkSeedEdges,Finset.mem_filter,Finset.mem_univ,true_and] using hmem
    · exact (mem_spokes_iff_projection m k f).mpr hproj

theorem oneSpokePath_seed_spoke_count (m k : ℕ) [NeZero (2*m)] (hm : 2 ≤ m)
    (u : (ZMod (2*m))ˣ) (hu : (u : ZMod (2*m))=(k : ZMod (2*m))) :
    ((walkSeedEdges (graph m k) (oneSpokePath m k hm u hu).2.2) ∩ spokes m k).card=1 := by
  rw [walkSeed_spoke_count_eq_projection,oneSpokePath_spoke_count]

theorem exists_one_spoke_hamiltonian_path (m k : ℕ) (hm : 2 ≤ m)
    (hk : IsUnit (k : ZMod (2*m))) :
    ∃ (a b : Bool × ZMod (2*m)) (q : (graph m k).Walk a b),q.IsHamiltonian ∧
      (q.edges.toFinset.filter fun e => e.map Prod.fst=s(false,true)).card=1 := by
  classical
  have : NeZero (2*m) := ⟨by omega⟩
  obtain ⟨u,hu⟩ := hk
  let q := oneSpokePath m k hm u hu
  exact ⟨q.1,q.2.1,q.2.2,oneSpokePath_isHamiltonian m k hm u hu,
    oneSpokePath_spoke_count m k hm u hu⟩

theorem exists_one_spoke_hamiltonian_path_seed (m k : ℕ) (hm : 2 ≤ m)
    [NeZero (2*m)] (hk : IsUnit (k : ZMod (2*m))) :
    ∃ (a b : Bool × ZMod (2*m)) (q : (graph m k).Walk a b),q.IsHamiltonian ∧
      ((walkSeedEdges (graph m k) q) ∩ spokes m k).card=1 := by
  obtain ⟨u,hu⟩ := hk
  let q := oneSpokePath m k hm u hu
  exact ⟨q.1,q.2.1,q.2.2,oneSpokePath_isHamiltonian m k hm u hu,
    oneSpokePath_seed_spoke_count m k hm u hu⟩

#print axioms innerAffineEquiv
#print axioms oneSpokeVertexOrder_consecutive
#print axioms oneSpokePath_isHamiltonian
#print axioms oneSpokePath_spoke_count
#print axioms oneSpokePath_seed_spoke_count
#print axioms exists_one_spoke_hamiltonian_path
#print axioms exists_one_spoke_hamiltonian_path_seed
end GillibertFairTraversal.EvenGP
