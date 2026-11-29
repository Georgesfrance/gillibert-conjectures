import FairPairedUniformVoltage
import FairPairedPhysicalProjection

namespace GillibertFairTraversal.PairedPrimeRouting.QuaternionTranslation
open UniformVoltage

def residue (h : Int) : Fin 3 :=
  ⟨(h%3).toNat,by have := Int.emod_lt_of_pos h (by decide : (0:Int)<3); omega⟩

def axisMap (p : Fin 3) (f : Bool) (x : Nat) : Nat :=
  if x=0 then 0 else 1+((p.val+(if f then 3-(x-1)%3 else (x-1)%3))%3)

def rowMap (r : Fin 4) (p : Fin 3) (f : Bool) (x : Nat) : Nat := r.val ^^^ axisMap p f x

/-- Sign of multiplication of two positive quaternion basis elements.
The zero label is the identity basis element. -/
def basisNeg (x y : Nat) : Bool :=
  x != 0 && y != 0 && (x == y || y != 1+x%3)

def correction (r : Fin 4) (p : Fin 3) (f : Bool) (x : Nat) : Bool :=
  (f && x != 0) != basisNeg r.val (axisMap p f x)

def bit (b : Bool) : Int := if b then 1 else 0

def affine (m : Nat) (r : Fin 4) (p : Int) (f : Bool) (v : RawVertex) : RawVertex :=
  (rowMap r (residue p) f v.1,
    p+(if f then -v.2.1 else v.2.1)+3*m*bit (correction r (residue p) f v.1),f != v.2.2)

theorem row_edge : ∀ (r : Fin 4) (p : Fin 3) (f : Bool) (x : Fin 4) (h : Fin 3),
    rowMap r p f (x.val ^^^ (1+h.val))=
      rowMap r p f x.val ^^^ (1+(p.val+(if f then 3-h.val else h.val))%3) := by decide

theorem row_bijection : ∀ (r : Fin 4) (p : Fin 3) (f : Bool),
    (∀ x : Fin 4,rowMap r p f x.val<4) ∧
    (∀ x y : Fin 4,rowMap r p f x.val=rowMap r p f y.val → x=y) ∧
    (∀ y : Fin 4,∃ x : Fin 4,rowMap r p f x.val=y.val) := by decide

/-- Associativity of quaternion signs, including the signed reflection.
It is checked only on the finite basis, independently of m and j. -/
theorem sign_cocycle : ∀ (r : Fin 4) (p : Fin 3) (f : Bool) (x : Fin 4) (h : Fin 3) (b : Bool),
    ((if f then -bit (b != basisNeg x.val (1+h.val)) else bit (b != basisNeg x.val (1+h.val)))+
      bit (correction r p f (x.val ^^^ (1+h.val)))-bit (correction r p f x.val)-
      bit ((f != b) != basisNeg (rowMap r p f x.val)
        (1+(p.val+(if f then 3-h.val else h.val))%3)))%2=0 := by decide

theorem affine_phase (m : Nat) (p h : Int) (f k : Bool) :
    (residue (p+(if f then -h else h)+3*m*bit k)).val=
      ((residue p).val+(if f then 3-(residue h).val else (residue h).val))%3 := by
  cases f <;> cases k <;> simp [residue,bit] <;> omega

theorem half_turn_congruence (m : Nat) (p h inc : Int) (f b k₀ k₁ n₀ n₁ : Bool)
    (he : ((if f then -bit n₀ else bit n₀)+bit k₁-bit k₀-bit n₁)%2=0) :
    (p+(if f then -(h+3*m*bit n₀+(if b then -inc else inc))
        else h+3*m*bit n₀+(if b then -inc else inc))+3*m*bit k₁)%(6*m : Int)=
      (p+(if f then -h else h)+3*m*bit k₀+3*m*bit n₁+
        (if f != b then -inc else inc))%(6*m : Int) := by
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  have hd :
      (p+(if f then -(h+3*m*bit n₀+(if b then -inc else inc))
          else h+3*m*bit n₀+(if b then -inc else inc))+3*m*bit k₁)-
      (p+(if f then -h else h)+3*m*bit k₀+3*m*bit n₁+
        (if f != b then -inc else inc))=
        (3*m : Int)*((if f then -bit n₀ else bit n₀)+bit k₁-bit k₀-bit n₁) := by
    cases f <;> cases b <;> simp only [Bool.false_eq_true,if_false,if_true,Bool.bne_false,
      Bool.bne_true,Bool.not_false,Bool.not_true] <;> grind
  rw [hd]
  obtain ⟨z,hz⟩ := Int.dvd_of_emod_eq_zero he
  apply Int.emod_eq_zero_of_dvd
  refine ⟨z,?_⟩
  rw [hz]
  grind

#print axioms sign_cocycle
#print axioms row_bijection
#print axioms half_turn_congruence
end GillibertFairTraversal.PairedPrimeRouting.QuaternionTranslation
