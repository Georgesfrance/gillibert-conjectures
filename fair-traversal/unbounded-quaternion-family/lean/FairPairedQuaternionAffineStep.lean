import FairPairedQuaternionAffine

namespace GillibertFairTraversal.PairedPrimeRouting.QuaternionTranslation
open UniformVoltage

theorem rawStep_two (m j x : Nat) (h : Int) (b : Bool) :
    rawStep m j true (x,h,b) 2=
      (x ^^^ (1+(residue h).val),
        h+3*m*bit (b != basisNeg x (1+(residue h).val))+(if b then -(3*(j : Int)) else 3*j),!b) := by
  have hy : (1+(residue h).val != 0)=true := by simp
  have hn : basisNeg x (1+(residue h).val)=
      (x != 0 && (x == 1+(residue h).val || 1+(residue h).val != 1+x%3)) := by
    simp only [basisNeg,hy,Bool.and_true]
  unfold rawStep
  change (x ^^^ (1+(residue h).val),
    h+(if b != (x != 0 && (x == 1+(residue h).val || 1+(residue h).val != 1+x%3)) then (3*(m : Int)) else 0)+
      (if b then -(3*(j : Int)) else 3*j),!b)=_
  rw [←hn]
  cases (b != basisNeg x (1+(residue h).val)) <;> simp [bit]

theorem affine_step_decodes (m j : Nat) (r : Fin 4) (p : Int) (f : Bool)
    (v : RawVertex) (hx : v.1<4) (c : Nat) :
    decode m (affine m r p f (rawStep m j true v c))=
      decode m (rawStep m j true (affine m r p f v) c) := by
  obtain ⟨x,h,b⟩ := v
  by_cases hc : c=2
  · subst c
    rw [rawStep_two]
    change decode m (affine m r p f
      (x ^^^ (1+(residue h).val),
        h+3*m*bit (b != basisNeg x (1+(residue h).val))+(if b then -(3*(j : Int)) else 3*j),!b))=
      decode m (rawStep m j true
        (rowMap r (residue p) f x,p+(if f then -h else h)+3*m*bit (correction r (residue p) f x),f != b) 2)
    rw [rawStep_two]
    have hp := affine_phase m p h f (correction r (residue p) f x)
    have hr := row_edge r (residue p) f ⟨x,hx⟩ (residue h)
    have hs := sign_cocycle r (residue p) f ⟨x,hx⟩ (residue h) b
    have hm := half_turn_congruence m p h (3*j) f b
      (correction r (residue p) f x) (correction r (residue p) f (x ^^^ (1+(residue h).val)))
      (b != basisNeg x (1+(residue h).val))
      ((f != b) != basisNeg (rowMap r (residue p) f x)
        (1+((residue p).val+(if f then 3-(residue h).val else (residue h).val))%3)) hs
    apply Prod.ext
    · change rowMap r (residue p) f (x ^^^ (1+(residue h).val))=
        rowMap r (residue p) f x ^^^
          (1+(residue (p+(if f then -h else h)+3*m*bit (correction r (residue p) f x))).val)
      rw [hp]
      exact hr
    · apply Prod.ext
      · change ((p+(if f then -(h+3*m*bit (b != basisNeg x (1+(residue h).val))+
              (if b then -(3*(j : Int)) else 3*j)) else
              h+3*m*bit (b != basisNeg x (1+(residue h).val))+(if b then -(3*(j : Int)) else 3*j))+
              3*m*bit (correction r (residue p) f (x ^^^ (1+(residue h).val))))%(6*m : Int)).toNat=
          ((p+(if f then -h else h)+3*m*bit (correction r (residue p) f x)+
            3*m*bit ((f != b) != basisNeg (rowMap r (residue p) f x)
              (1+(residue (p+(if f then -h else h)+3*m*bit (correction r (residue p) f x))).val))+
            (if f != b then -(3*(j : Int)) else 3*j))%(6*m : Int)).toNat
        rw [hp]
        exact congrArg Int.toNat hm
      · cases f <;> cases b <;> rfl
  · have hcb : (c == 2)=false := by simp [hc]
    cases f <;> cases b <;> simp [affine,rawStep,hcb,decode] <;> congr 2 <;> omega

#print axioms rawStep_two
#print axioms affine_step_decodes
end GillibertFairTraversal.PairedPrimeRouting.QuaternionTranslation
