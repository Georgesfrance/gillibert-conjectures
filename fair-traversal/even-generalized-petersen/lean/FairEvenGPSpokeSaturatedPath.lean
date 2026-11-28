import FairEvenGPQuartetOrder
import FairCyclicTwoGeneratorOrder
import FairCyclicVoltageEnumerationEdges
import FairCyclicVoltageIndexStep

/-! Source-only until checked. All paths below are constructed from an
actual bijective two-generator vertex order, then actual GP edges. The
final existence theorem takes no Hamiltonian path or order as a premise. -/
namespace GillibertFairTraversal.EvenGP
open SimpleGraph
open CyclicVoltage

theorem quartet_inside_adj (m k : ℕ) [NeZero m] (hm : 2 ≤ m)
    (e : Fin m ≃ ZMod m) (i : Fin m) (r : Fin 4) (hr : r.val+1<4) :
    (graph m k).Adj (quartetVertexOrder m e (finProdFinEquiv (i,r)))
      (quartetVertexOrder m e (finProdFinEquiv (i,⟨r.val+1,hr⟩))) := by
  fin_cases r
  · simpa using (spoke_adj m k (doubleLabel m (e i))).symm
  · simpa using outer_adj m k hm (doubleLabel m (e i))
  · simpa using spoke_adj m k (doubleLabel m (e i)+1)
  · norm_num at hr

theorem quartet_join_a (m k : ℕ) [NeZero m] (hm : 2 ≤ m)
    (hk0 : 0 < k) (hkn : k<2*m) (hodd : Odd k) (x : ZMod m) :
    (graph m k).Adj (true,doubleLabel m x+1)
      (true,doubleLabel m (x+(((k+1)/2 : ℕ) : ZMod m))) := by
  have ha := (two_half_steps m k hm hk0 hkn hodd).1
  have he : doubleLabel m (x+(((k+1)/2 : ℕ) : ZMod m))=
      doubleLabel m x+1+(k : ZMod (2*m)) := by
    rw [doubleLabel_add,doubleLabel_natCast,ha,Nat.cast_add,Nat.cast_one]
    ring
  rw [he]
  exact inner_adj m k (inner_step_ne_zero m k hm hk0 hkn) _

theorem quartet_join_b (m k : ℕ) [NeZero m] (hm : 2 ≤ m)
    (hk0 : 0 < k) (hkn : k<2*m) (hodd : Odd k) (x : ZMod m) :
    (graph m k).Adj (true,doubleLabel m x+1)
      (true,doubleLabel m (x+(((2*m+1-k)/2 : ℕ) : ZMod m))) := by
  have hb := (two_half_steps m k hm hk0 hkn hodd).2
  have he : doubleLabel m (x+(((2*m+1-k)/2 : ℕ) : ZMod m))+
      (k : ZMod (2*m))=doubleLabel m x+1 := by
    calc
      _ = doubleLabel m x+((2*((2*m+1-k)/2)+k : ℕ) : ZMod (2*m)) := by
        rw [doubleLabel_add,doubleLabel_natCast,Nat.cast_add]
        ring
      _ = _ := by rw [hb,Nat.cast_add,ZMod.natCast_self,Nat.cast_one,zero_add]
  rw [← he]
  exact (inner_adj m k (inner_step_ne_zero m k hm hk0 hkn) _).symm

theorem quartetVertexOrder_consecutive (m k : ℕ) [NeZero m]
    (hm : 2 ≤ m) (hk0 : 0 < k) (hkn : k<2*m) (hodd : Odd k)
    (e : Fin m ≃ ZMod m)
    (he : ∀ i (hi : i+1 < m),
      e ⟨i+1,hi⟩=e ⟨i,by omega⟩+(((k+1)/2 : ℕ) : ZMod m) ∨
      e ⟨i+1,hi⟩=e ⟨i,by omega⟩+(((2*m+1-k)/2 : ℕ) : ZMod m))
    (t : ℕ) (ht : t+1< m*4) :
    (graph m k).Adj (quartetVertexOrder m e ⟨t,by omega⟩)
      (quartetVertexOrder m e ⟨t+1,ht⟩) := by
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
    exact quartet_inside_adj m k hm e i r hinside
  · have hi' : t/4+1< m := by
      rw [← hdiv]
      exact quotient_lt_of_index_lt (t+1) m 4 (by decide) ht
    let i' : Fin m := ⟨i.val+1,hi'⟩
    have hr : r=(3 : Fin 4) := by apply Fin.ext; change t%4=3; omega
    have hnext : finProdFinEquiv (i',(0 : Fin 4))=(⟨t+1,ht⟩ : Fin (m*4)) := by
      apply Fin.ext
      change 0+4*(t/4+1)=t+1
      have hh := Nat.mod_add_div t 4
      omega
    rw [← hindex,hr,← hnext,quartetVertexOrder_three,quartetVertexOrder_zero]
    rcases he i.val hi' with ha | hb
    · rw [show e i'=e i+(((k+1)/2 : ℕ) : ZMod m) from ha]
      exact quartet_join_a m k hm hk0 hkn hodd _
    · rw [show e i'=e i+(((2*m+1-k)/2 : ℕ) : ZMod m) from hb]
      exact quartet_join_b m k hm hk0 hkn hodd _

noncomputable def spokeSaturatedPath (m k : ℕ) [NeZero m]
    (hm : 2 ≤ m) (hk0 : 0 < k) (hkn : k<2*m) (hodd : Odd k)
    (e : Fin m ≃ ZMod m)
    (he : ∀ i (hi : i+1 < m),
      e ⟨i+1,hi⟩=e ⟨i,by omega⟩+(((k+1)/2 : ℕ) : ZMod m) ∨
      e ⟨i+1,hi⟩=e ⟨i,by omega⟩+(((2*m+1-k)/2 : ℕ) : ZMod m)) :
    Σ a : Bool × ZMod (2*m), Σ b : Bool × ZMod (2*m),(graph m k).Walk a b :=
  enumerationWalk (graph m k) (by omega : 0< m*4) (quartetVertexOrder m e)
    (quartetVertexOrder_consecutive m k hm hk0 hkn hodd e he)

theorem spokeSaturatedPath_isHamiltonian (m k : ℕ) [NeZero m]
    (hm : 2 ≤ m) (hk0 : 0 < k) (hkn : k<2*m) (hodd : Odd k)
    (e : Fin m ≃ ZMod m)
    (he : ∀ i (hi : i+1 < m),
      e ⟨i+1,hi⟩=e ⟨i,by omega⟩+(((k+1)/2 : ℕ) : ZMod m) ∨
      e ⟨i+1,hi⟩=e ⟨i,by omega⟩+(((2*m+1-k)/2 : ℕ) : ZMod m)) :
    (spokeSaturatedPath m k hm hk0 hkn hodd e he).2.2.IsHamiltonian :=
  enumerationWalk_isHamiltonian (graph m k) _ _ _

theorem spokeSaturatedPath_contains_spokes (m k : ℕ) [NeZero m]
    (hm : 2 ≤ m) (hk0 : 0 < k) (hkn : k<2*m) (hodd : Odd k)
    (e : Fin m ≃ ZMod m)
    (he : ∀ i (hi : i+1 < m),
      e ⟨i+1,hi⟩=e ⟨i,by omega⟩+(((k+1)/2 : ℕ) : ZMod m) ∨
      e ⟨i+1,hi⟩=e ⟨i,by omega⟩+(((2*m+1-k)/2 : ℕ) : ZMod m))
    (x : ZMod (2*m)) :
    s((false,x),(true,x)) ∈
      (spokeSaturatedPath m k hm hk0 hkn hodd e he).2.2.edges := by
  apply (enumerationWalk_mk_mem_edges_iff (graph m k) _ _ _ _ _).mpr
  let z := (parityResidueEquiv m).symm x
  let i : Fin m := e.symm z.1
  have hx : x=doubleLabel m (e i)+(z.2.val : ZMod (2*m)) := by
    have hz := (parityResidueEquiv m).apply_symm_apply x
    rw [parityResidueEquiv_apply] at hz
    simpa only [i,Equiv.apply_symm_apply] using hz.symm
  have hi : i.val< m := i.isLt
  have hspan : i.val*4+3< m*4 := by omega
  have hget (r : Fin 4) :
      quartetVertexOrder m e ⟨i.val*4+r.val,by omega⟩=
        quartetVertexOrder m e (finProdFinEquiv (i,r)) := by
    congr 1
    apply Fin.ext
    change i.val*4+r.val=r.val+4*i.val
    omega
  have hr : z.2=0 ∨ z.2=1 := by
    have hh := z.2.isLt
    have hcases : z.2.val=0 ∨ z.2.val=1 := by omega
    rcases hcases with h | h
    · left; apply Fin.ext; exact h
    · right; apply Fin.ext; exact h
  have hget0 := hget (0 : Fin 4)
  have hget1 := hget (1 : Fin 4)
  have hget2 := hget (2 : Fin 4)
  have hget3 := hget (3 : Fin 4)
  norm_num at hget0 hget1 hget2 hget3
  rcases hr with hr | hr
  · have hx0 : x=doubleLabel m (e i) := by simpa only [hr,Fin.val_zero,Nat.cast_zero,add_zero] using hx
    refine ⟨i.val*4,by omega,?_⟩
    rw [hget0,hget1,hx0]
    exact Sym2.eq_swap
  · have hx1 : x=doubleLabel m (e i)+1 := by simpa only [hr,Fin.val_one,Nat.cast_one] using hx
    refine ⟨i.val*4+2,by omega,?_⟩
    rw [hget2,hget3,hx1]

theorem exists_spoke_saturated_hamiltonian_path
    (m k : ℕ) (hm : 2 ≤ m) (hk0 : 0<k) (hkn : k<2*m) (hodd : Odd k) :
    ∃ (a b : Bool × ZMod (2*m)) (q : (graph m k).Walk a b),
      q.IsHamiltonian ∧ ∀ x : ZMod (2*m),s((false,x),(true,x))∈q.edges := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨e,he⟩ := CyclicTwoGenerator.exists_two_generator_order m hm
    (((k+1)/2 : ℕ) : ZMod m) (((2*m+1-k)/2 : ℕ) : ZMod m)
    (half_steps_sum m k hm hk0 hkn hodd)
  let q := spokeSaturatedPath m k hm hk0 hkn hodd e he
  exact ⟨q.1,q.2.1,q.2.2,
    spokeSaturatedPath_isHamiltonian m k hm hk0 hkn hodd e he,
    spokeSaturatedPath_contains_spokes m k hm hk0 hkn hodd e he⟩

#print axioms quartet_inside_adj
#print axioms quartetVertexOrder_consecutive
#print axioms spokeSaturatedPath_isHamiltonian
#print axioms spokeSaturatedPath_contains_spokes
#print axioms exists_spoke_saturated_hamiltonian_path
end GillibertFairTraversal.EvenGP
