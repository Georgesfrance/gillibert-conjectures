import FairOddGPCRTSegments
import Mathlib.Logic.Equiv.Fin.Basic

/-! SOURCE ONLY, not checked. Actual equivalences onto the two-residue
and three-residue bands. No coprimality, Hamiltonian path, or profile is
assumed. Odd s supplies genuine units 2 and 4, including the case s=1. -/
namespace GillibertFairTraversal.OddGPCRT
open SimpleGraph

def twoUnit (s : ℕ) (hs : Odd s) : (ZMod s)ˣ where
  val := 2
  inv := (((s+1)/2 : ℕ) : ZMod s)
  val_inv := by
    have he : 2*((s+1)/2)=s+1 := by obtain ⟨a,ha⟩ := hs; omega
    calc
      _ = ((2*((s+1)/2) : ℕ) : ZMod s) := by simp
      _ = 1 := by rw [he,Nat.cast_add,ZMod.natCast_self,Nat.cast_one,zero_add]
  inv_val := by
    have he : 2*((s+1)/2)=s+1 := by obtain ⟨a,ha⟩ := hs; omega
    calc
      _ = ((2*((s+1)/2) : ℕ) : ZMod s) := by simp [mul_comm]
      _ = 1 := by rw [he,Nat.cast_add,ZMod.natCast_self,Nat.cast_one,zero_add]

@[simp] theorem twoUnit_val (s : ℕ) (hs : Odd s) :
    (twoUnit s hs : ZMod s)=2 := rfl

def fourUnit (s : ℕ) (hs : Odd s) : (ZMod s)ˣ := twoUnit s hs*twoUnit s hs

@[simp] theorem fourUnit_val (s : ℕ) (hs : Odd s) :
    (fourUnit s hs : ZMod s)=4 := by simp [fourUnit]; ring

def affineEquiv {s : ℕ} (c : ZMod s) (u : (ZMod s)ˣ) : ZMod s ≃ ZMod s where
  toFun t := c+(u : ZMod s)*t
  invFun y := ((u⁻¹ : (ZMod s)ˣ) : ZMod s)*(y-c)
  left_inv t := by simp [← mul_assoc]
  right_inv y := by simp [← mul_assoc]

def coordinateShear {I : Type*} {s : ℕ} (e : I → ZMod s ≃ ZMod s) :
    (I × ZMod s) ≃ (I × ZMod s) where
  toFun x := (x.1,e x.1 x.2)
  invFun x := (x.1,(e x.1).symm x.2)
  left_inv x := by simp
  right_inv x := by simp

abbrev Band (r s : ℕ) (P : ZMod r → Prop) := {v : Vertex r s // P v.2.1}

def bandProductEquiv (r s : ℕ) (P : ZMod r → Prop) :
    (Bool × ({x : ZMod r // P x} × ZMod s)) ≃ Band r s P where
  toFun x := ⟨(x.1,(x.2.1.val,x.2.2)),x.2.1.property⟩
  invFun x := (x.val.1,(⟨x.val.2.1,x.property⟩,x.val.2.2))
  left_inv _x := rfl
  right_inv _x := rfl

theorem residue_ne_add_one (r : ℕ) (hr : 3 ≤ r) (a : ZMod r) : a≠a+1 := by
  intro he
  apply CyclicVoltage.cyclic_one_ne_zero r hr
  apply add_left_cancel (a := a)
  simpa using he.symm

def pairFirstEquiv (r : ℕ) (hr : 3 ≤ r) (a : ZMod r) :
    Fin 2 ≃ {x : ZMod r // x=a ∨ x=a+1} where
  toFun i := if i.val=0 then ⟨a,Or.inl rfl⟩ else ⟨a+1,Or.inr rfl⟩
  invFun x := if x.val=a then 0 else 1
  left_inv i := by
    have hne := residue_ne_add_one r hr a
    fin_cases i <;> simp [hne.symm]
  right_inv x := by
    have hne := residue_ne_add_one r hr a
    rcases x with ⟨x,hx⟩
    rcases hx with hx | hx
    · subst x; apply Subtype.ext; simp
    · subst x; apply Subtype.ext; simp [hne.symm]

def pairCode : Fin 4 ≃ Bool × Fin 2 where
  toFun j := ![(false,0),(false,1),(true,1),(true,0)] j
  invFun x := if x.1 then (if x.2=0 then 3 else 2) else (if x.2=0 then 0 else 1)
  left_inv j := by fin_cases j <;> rfl
  right_inv x := by rcases x with ⟨b,i⟩; cases b <;> fin_cases i <;> rfl

def pairBandEquiv (r s : ℕ) (hr : 3 ≤ r) (a : ZMod r) :
    (Fin 4 × ZMod s) ≃ Band r s (fun x => x=a ∨ x=a+1) :=
  (Equiv.prodCongr pairCode (Equiv.refl _)).trans
    ((Equiv.prodAssoc _ _ _).trans
      ((Equiv.prodCongr (Equiv.refl _)
        (Equiv.prodCongr (pairFirstEquiv r hr a) (Equiv.refl _))).trans
          (bandProductEquiv r s _)))

def pairOffset (j : Fin 4) : ℕ := ![0,1,1,2] j

def pairCycleEquiv (r s : ℕ) (hr : 3 ≤ r) (hs : Odd s)
    (a : ZMod r) (c : ZMod s) :
    (ZMod s × Fin 4) ≃ Band r s (fun x => x=a ∨ x=a+1) :=
  (Equiv.prodComm _ _).trans
    ((coordinateShear fun j : Fin 4 =>
      affineEquiv (c+(pairOffset j : ZMod s)) (twoUnit s hs)).trans
        (pairBandEquiv r s hr a))

theorem pairCycleEquiv_apply (r s : ℕ) (hr : 3 ≤ r) (hs : Odd s)
    (a : ZMod r) (c t : ZMod s) (j : Fin 4) :
    (pairCycleEquiv r s hr hs a c (t,j)).val=pairCycleVertex a c t j := by
  fin_cases j <;>
    simp [pairCycleEquiv,coordinateShear,affineEquiv,pairBandEquiv,pairFirstEquiv,
      bandProductEquiv,pairCode,pairOffset,pairCycleVertex,pairSegment] <;> ring

theorem triple_residues_distinct (r : ℕ) (hr : 3 ≤ r) :
    (0 : ZMod r)≠1 ∧ (0 : ZMod r)≠-1 ∧ (1 : ZMod r)≠-1 := by
  have h1 := CyclicVoltage.cyclic_one_ne_zero r hr
  have h2 : (2 : ZMod r)≠0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_two_eq_two_mod,ZMod.val_zero,Nat.mod_eq_of_lt (by omega : 2 < r)] at hv
    omega
  refine ⟨h1.symm,?_,?_⟩
  · intro h
    have hn := congrArg Neg.neg h
    apply h1
    simpa using hn.symm
  · intro h
    apply h2
    linear_combination h

def tripleFirstEquiv (r : ℕ) (hr : 3 ≤ r) :
    Fin 3 ≃ {x : ZMod r // x=0 ∨ x=1 ∨ x=-1} where
  toFun i := if i.val=0 then ⟨0,Or.inl rfl⟩
    else if i.val=1 then ⟨1,Or.inr (Or.inl rfl)⟩ else ⟨-1,Or.inr (Or.inr rfl)⟩
  invFun x := if x.val=0 then 0 else if x.val=1 then 1 else 2
  left_inv i := by
    obtain ⟨h01,h0n,h1n⟩ := triple_residues_distinct r hr
    fin_cases i <;> simp [h01.symm,h0n.symm,h1n.symm]
  right_inv x := by
    obtain ⟨h01,h0n,h1n⟩ := triple_residues_distinct r hr
    rcases x with ⟨x,hx⟩
    rcases hx with hx | hx | hx
    · subst x; apply Subtype.ext; simp
    · subst x; apply Subtype.ext; simp [h01.symm]
    · subst x; apply Subtype.ext; simp [h0n.symm,h1n.symm]

def tripleCode : Fin 6 ≃ Bool × Fin 3 where
  toFun j := ![(false,0),(false,1),(true,1),(true,0),(true,2),(false,2)] j
  invFun x := if x.1 then (if x.2=0 then 3 else if x.2=1 then 2 else 4)
    else (if x.2=0 then 0 else if x.2=1 then 1 else 5)
  left_inv j := by fin_cases j <;> rfl
  right_inv x := by rcases x with ⟨b,i⟩; cases b <;> fin_cases i <;> rfl

def tripleBandEquiv (r s : ℕ) (hr : 3 ≤ r) :
    (Fin 6 × ZMod s) ≃ Band r s (fun x => x=0 ∨ x=1 ∨ x=-1) :=
  (Equiv.prodCongr tripleCode (Equiv.refl _)).trans
    ((Equiv.prodAssoc _ _ _).trans
      ((Equiv.prodCongr (Equiv.refl _)
        (Equiv.prodCongr (tripleFirstEquiv r hr) (Equiv.refl _))).trans
          (bandProductEquiv r s _)))

def tripleOffset (j : Fin 6) : ℕ := ![0,1,1,2,3,3] j

def tripleCycleEquiv (r s : ℕ) (hr : 3 ≤ r) (hs : Odd s) (c : ZMod s) :
    (ZMod s × Fin 6) ≃ Band r s (fun x => x=0 ∨ x=1 ∨ x=-1) :=
  (Equiv.prodComm _ _).trans
    ((coordinateShear fun j : Fin 6 =>
      affineEquiv (c+(tripleOffset j : ZMod s)) (fourUnit s hs)).trans
        (tripleBandEquiv r s hr))

theorem tripleCycleEquiv_apply (r s : ℕ) (hr : 3 ≤ r) (hs : Odd s)
    (c t : ZMod s) (j : Fin 6) :
    (tripleCycleEquiv r s hr hs c (t,j)).val=tripleCycleVertex r s c t j := by
  fin_cases j <;>
    simp [tripleCycleEquiv,coordinateShear,affineEquiv,tripleBandEquiv,tripleFirstEquiv,
      bandProductEquiv,tripleCode,tripleOffset,tripleCycleVertex,tripleSegment] <;> ring

def pairCycleOrder (r s : ℕ) (hr : 3 ≤ r) (hs0 : 0 < s) (hs : Odd s)
    (a : ZMod r) (c : ZMod s) :
    Fin (s*4) ≃ Band r s (fun x => x=a ∨ x=a+1) := by
  have : NeZero s := ⟨by omega⟩
  exact (finProdFinEquiv.symm : Fin (s*4) ≃ Fin s × Fin 4) |>.trans
    (Equiv.prodCongr (ZMod.finEquiv s).toEquiv (Equiv.refl _)) |>.trans
    (pairCycleEquiv r s hr hs a c)

def tripleCycleOrder (r s : ℕ) (hr : 3 ≤ r) (hs0 : 0 < s) (hs : Odd s)
    (c : ZMod s) :
    Fin (s*6) ≃ Band r s (fun x => x=0 ∨ x=1 ∨ x=-1) := by
  have : NeZero s := ⟨by omega⟩
  exact (finProdFinEquiv.symm : Fin (s*6) ≃ Fin s × Fin 6) |>.trans
    (Equiv.prodCongr (ZMod.finEquiv s).toEquiv (Equiv.refl _)) |>.trans
    (tripleCycleEquiv r s hr hs c)

theorem pairCycleOrder_apply (r s : ℕ) (hr : 3 ≤ r) (hs0 : 0 < s) (hs : Odd s)
    (a : ZMod r) (c : ZMod s) (i : Fin s) (j : Fin 4) :
    (pairCycleOrder r s hr hs0 hs a c (finProdFinEquiv (i,j))).val=
      pairCycleVertex a c (i.val : ZMod s) j := by
  have : NeZero s := ⟨by omega⟩
  simp only [pairCycleOrder,Equiv.trans_apply,Equiv.symm_apply_apply]
  change (pairCycleEquiv r s hr hs a c (ZMod.finEquiv s i,j)).val=_
  rw [pairCycleEquiv_apply,CyclicVoltage.residue_fin_eq_natCast]

theorem tripleCycleOrder_apply (r s : ℕ) (hr : 3 ≤ r) (hs0 : 0 < s) (hs : Odd s)
    (c : ZMod s) (i : Fin s) (j : Fin 6) :
    (tripleCycleOrder r s hr hs0 hs c (finProdFinEquiv (i,j))).val=
      tripleCycleVertex r s c (i.val : ZMod s) j := by
  have : NeZero s := ⟨by omega⟩
  simp only [tripleCycleOrder,Equiv.trans_apply,Equiv.symm_apply_apply]
  change (tripleCycleEquiv r s hr hs c (ZMod.finEquiv s i,j)).val=_
  rw [tripleCycleEquiv_apply,CyclicVoltage.residue_fin_eq_natCast]

#print axioms twoUnit
#print axioms fourUnit
#print axioms pairCycleEquiv
#print axioms tripleCycleEquiv
#print axioms pairCycleEquiv_apply
#print axioms tripleCycleEquiv_apply
#print axioms pairCycleOrder
#print axioms tripleCycleOrder
#print axioms pairCycleOrder_apply
#print axioms tripleCycleOrder_apply
end GillibertFairTraversal.OddGPCRT
