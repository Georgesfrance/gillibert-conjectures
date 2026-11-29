import FairActualSkewCoverCycle
namespace GillibertFairTraversal.CyclicLift

def intTranslate (m : Nat) (hm : 0 < m) (v : Int) (x : Fin m) : Fin m :=
  ⟨(((x.val : Int)+v)%(m : Int)).toNat,by
    have hh := Int.emod_lt_of_pos ((x.val : Int)+v) (by omega : (0 : Int)<m)
    have hn := Int.emod_nonneg ((x.val : Int)+v) (by omega : Not ((m : Int) = 0))
    omega⟩

theorem intTranslate_val (m : Nat) (hm : 0 < m) (v : Int) (x : Fin m) :
    ((intTranslate m hm v x).val : Int)=((x.val : Int)+v)%(m : Int) := by
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega : Not ((m : Int) = 0)))

theorem intTranslate_comp (m : Nat) (hm : 0 < m) (u v : Int) (x : Fin m) :
    intTranslate m hm u (intTranslate m hm v x)=intTranslate m hm (v+u) x := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [intTranslate_val,intTranslate_val,intTranslate_val,Int.emod_add_emod]
  congr 1
  omega

theorem intTranslate_zero (m : Nat) (hm : 0 < m) (x : Fin m) : intTranslate m hm 0 x=x := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [intTranslate_val,Int.add_zero,Int.emod_eq_of_lt (by omega) (by have := x.isLt; omega)]

theorem intTranslate_injective (m : Nat) (hm : 0 < m) (v : Int) :
    forall x y,intTranslate m hm v x=intTranslate m hm v y -> x=y := by
  intro x y h
  have hh := congrArg (intTranslate m hm (-v)) h
  simpa only [intTranslate_comp,Int.add_right_neg,intTranslate_zero] using hh

theorem intTranslate_surjective (m : Nat) (hm : 0 < m) (v : Int) :
    forall y,exists x,intTranslate m hm v x=y := by
  intro y
  refine ⟨intTranslate m hm (-v) y,?_⟩
  rw [intTranslate_comp,Int.add_left_neg,intTranslate_zero]

theorem intTranslate_nat (m : Nat) (hm : 0 < m) (v : Nat) (x : Fin m) :
    intTranslate m hm (v : Int) x=addMod m hm x v := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [intTranslate_val]
  change ((x.val : Int)+(v : Int))%(m : Int)=(((x.val+v)%m : Nat) : Int)
  rw [<-Int.natCast_add,Int.natCast_emod]

abbrev LinearForm := Prod Int Int
def evalForm (a : LinearForm) (j : Int) : Int := a.1+a.2*j
def addForm (a b : LinearForm) : LinearForm := (a.1+b.1,a.2+b.2)

theorem evalForm_add (a b : LinearForm) (j : Int) :
    evalForm (addForm a b) j=evalForm a j+evalForm b j := by
  simp only [evalForm,addForm,Int.add_mul]
  omega

def prefixForm {B C : Type} {b : Nat} (hb : 0 < b)
    (base : Fin b -> B) (letter : Fin b -> C) (coeff : B -> C -> LinearForm) : Nat -> LinearForm
  | 0 => (0,0)
  | n+1 => addForm (prefixForm hb base letter coeff n) (coeff (base (fmod b n hb)) (letter (fmod b n hb)))

theorem prefixLift_intTranslate {B C : Type} {m b : Nat} (hm : 0 < m) (hb : 0 < b)
    (base : Fin b -> B) (letter : Fin b -> C) (coeff : B -> C -> LinearForm) (j : Int)
    (n : Nat) (x : Fin m) :
    prefixLift hb base letter (fun z c => intTranslate m hm (evalForm (coeff z c) j)) n x =
    intTranslate m hm (evalForm (prefixForm hb base letter coeff n) j) x := by
  induction n with
  | zero => simpa only [prefixLift,prefixForm,evalForm,Int.zero_mul,Int.add_zero] using (intTranslate_zero m hm x).symm
  | succ n ih =>
    rw [prefixLift,ih,intTranslate_comp,prefixForm,evalForm_add]

#print axioms intTranslate_comp
#print axioms intTranslate_injective
#print axioms intTranslate_surjective
#print axioms prefixLift_intTranslate
end GillibertFairTraversal.CyclicLift
