import Mathlib
import FairCyclicVoltageResidueStep

/-! Source under construction, not yet Lean-verified. Generalized Petersen
graphs: false labels the outer u ring, true labels the inner v ring. -/
namespace GillibertFairTraversal.EvenGP
open SimpleGraph

def graph (m k : ℕ) : SimpleGraph (Bool × ZMod (2*m)) where
  Adj x y := x ≠ y ∧
    ((x.1 = y.1 ∧
      ((x.1 = false ∧ (y.2=x.2+1 ∨ x.2=y.2+1)) ∨
       (x.1 = true ∧ (y.2=x.2+(k : ZMod (2*m)) ∨ x.2=y.2+(k : ZMod (2*m)))))) ∨
      (x.1 ≠ y.1 ∧ x.2=y.2))
  symm := ⟨by
    intro x y h
    refine ⟨h.1.symm,?_⟩
    rcases h.2 with ⟨hs,ho | hi⟩ | ⟨hs,ht⟩
    · exact Or.inl ⟨hs.symm,Or.inl ⟨hs ▸ ho.1,ho.2.symm⟩⟩
    · exact Or.inl ⟨hs.symm,Or.inr ⟨hs ▸ hi.1,hi.2.symm⟩⟩
    · exact Or.inr ⟨hs.symm,ht.symm⟩⟩
  loopless := ⟨by intro x h; exact h.1 rfl⟩

instance (m k : ℕ) : DecidableRel (graph m k).Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧
    ((x.1 = y.1 ∧
      ((x.1 = false ∧ (y.2=x.2+1 ∨ x.2=y.2+1)) ∨
       (x.1 = true ∧ (y.2=x.2+(k : ZMod (2*m)) ∨ x.2=y.2+(k : ZMod (2*m)))))) ∨
      (x.1 ≠ y.1 ∧ x.2=y.2))))

theorem spoke_adj (m k : ℕ) (x : ZMod (2*m)) :
    (graph m k).Adj (false,x) (true,x) := by
  refine ⟨by simp,Or.inr ⟨by simp,rfl⟩⟩

theorem outer_adj (m k : ℕ) (hm : 2 ≤ m) (x : ZMod (2*m)) :
    (graph m k).Adj (false,x) (false,x+1) := by
  have hone : (1 : ZMod (2*m)) ≠ 0 :=
    CyclicVoltage.cyclic_one_ne_zero (2*m) (by omega)
  have hne : (false,x) ≠ (false,x+1) := by
    intro h
    have hs := congrArg Prod.snd h
    have hz : (1 : ZMod (2*m))=0 := by
      apply add_left_cancel (a := x)
      simpa using hs.symm
    exact hone hz
  exact ⟨hne,Or.inl ⟨rfl,Or.inl ⟨rfl,Or.inl rfl⟩⟩⟩

theorem inner_adj (m k : ℕ) (hk : (k : ZMod (2*m)) ≠ 0)
    (x : ZMod (2*m)) :
    (graph m k).Adj (true,x) (true,x+(k : ZMod (2*m))) := by
  have hne : (true,x) ≠ (true,x+(k : ZMod (2*m))) := by
    intro h
    have hs := congrArg Prod.snd h
    have hz : (k : ZMod (2*m))=0 := by
      apply add_left_cancel (a := x)
      simpa using hs.symm
    exact hk hz
  exact ⟨hne,Or.inl ⟨rfl,Or.inr ⟨rfl,Or.inl rfl⟩⟩⟩

theorem inner_step_ne_zero (m k : ℕ) (_hm : 2 ≤ m)
    (hk0 : 0 < k) (hkn : k < 2*m) : (k : ZMod (2*m)) ≠ 0 := by
  intro h
  have hh := congrArg ZMod.val h
  simp only [ZMod.val_natCast,ZMod.val_zero,Nat.mod_eq_of_lt hkn] at hh
  omega

def doubleLabel (m : ℕ) (x : ZMod m) : ZMod (2*m) :=
  ((2*x.val : ℕ) : ZMod (2*m))

theorem doubleLabel_natCast (m : ℕ) (r : ℕ) :
    doubleLabel m (r : ZMod m)=((2*r : ℕ) : ZMod (2*m)) := by
  by_cases hm : m=0
  · subst m
    simp [doubleLabel]
  · have : NeZero m := ⟨hm⟩
    unfold doubleLabel
    rw [ZMod.val_natCast]
    have hd := Nat.mod_add_div r m
    have he : 2*r=2*(r%m)+(r/m)*(2*m) := by nlinarith
    have hz : (((r/m)*(2*m) : ℕ) : ZMod (2*m))=0 := by
      rw [Nat.cast_mul,ZMod.natCast_self,mul_zero]
    calc
      _ = ((2*(r%m)+(r/m)*(2*m) : ℕ) : ZMod (2*m)) := by
        rw [Nat.cast_add,hz,add_zero]
      _ = _ := by rw [← he]

theorem doubleLabel_add (m : ℕ) [NeZero m] (x y : ZMod m) :
    doubleLabel m (x+y)=doubleLabel m x+doubleLabel m y := by
  calc
    _ = doubleLabel m ((x.val+y.val : ℕ) : ZMod m) := by simp
    _ = ((2*(x.val+y.val) : ℕ) : ZMod (2*m)) := doubleLabel_natCast m _
    _ = _ := by simp only [doubleLabel,Nat.cast_mul,Nat.cast_add]; ring

theorem two_half_steps (m k : ℕ) (_hm : 2 ≤ m)
    (_hk0 : 0 < k) (hkn : k < 2*m) (hodd : Odd k) :
    2*((k+1)/2)=k+1 ∧ 2*((2*m+1-k)/2)+k=2*m+1 := by
  obtain ⟨q,hq⟩ := hodd
  omega

theorem half_steps_sum (m k : ℕ) (hm : 2 ≤ m)
    (hk0 : 0 < k) (hkn : k < 2*m) (hodd : Odd k) :
    (((k+1)/2 : ℕ) : ZMod m)+(((2*m+1-k)/2 : ℕ) : ZMod m)=1 := by
  obtain ⟨ha,hb⟩ := two_half_steps m k hm hk0 hkn hodd
  have hs : (k+1)/2+(2*m+1-k)/2=m+1 := by omega
  rw [← Nat.cast_add,hs,Nat.cast_add,ZMod.natCast_self,zero_add,Nat.cast_one]

#print axioms spoke_adj
#print axioms outer_adj
#print axioms inner_adj
#print axioms doubleLabel_natCast
#print axioms doubleLabel_add
#print axioms half_steps_sum
end GillibertFairTraversal.EvenGP
