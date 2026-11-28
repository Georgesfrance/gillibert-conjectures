import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Tactic.Group

namespace GillibertGeodesicDeletion

def orientedFactorValue {H : Type*} [Group H] (f : H) (s : Bool) : H :=
  if s then f else f⁻¹

def orientedHexLetterValue {H : Type*} [Group H] (f m : H) (i : Fin 3) : H :=
  if i=0 then m else if i=1 then f else f⁻¹

private theorem inverse_of_involution {H : Type*} [Group H] (m : H)
    (hm : m*m=1) : m⁻¹=m := by
  calc
    m⁻¹=m⁻¹*1 := by simp
    _=m⁻¹*(m*m) := by rw [hm]
    _=m := by group

private theorem prefix_of_product_one {H : Type*} [Group H] (a b : H)
    (h : a*b=1) : a=b⁻¹ := by
  have hh := congrArg (fun z => z*b⁻¹) h
  simpa only [mul_assoc,mul_inv_cancel,mul_one,one_mul] using hh

/-- Signed group-word arithmetic for the 1+3 pattern. This lemma will
be applied to a word DERIVED from the actual cycle, not assumed in the
final graphical theorem. -/
theorem two_matching_one_three_word_supplies_relation
    {H : Type*} [Group H] (f m : H) (hm : m*m=1) (s t : Bool)
    (hword : m*orientedFactorValue f s*m*orientedFactorValue f t*
      orientedFactorValue f t*orientedFactorValue f t=1) :
    m*f*m=f^3 ∨ m*f*m=(f^3)⁻¹ := by
  let a := orientedFactorValue f s
  let b := orientedFactorValue f t
  have hp : (m*a*m)*(b^3)=1 := by
    simpa only [a,b,pow_succ,pow_zero,mul_one,one_mul,mul_assoc] using hword
  have hpre : m*a*m=(b^3)⁻¹ := prefix_of_product_one _ _ hp
  have hmi := inverse_of_involution m hm
  cases s
  · change m*f⁻¹*m=(b^3)⁻¹ at hpre
    have hh := congrArg Inv.inv hpre
    have hrel : m*f*m=b^3 := by
      simpa only [mul_inv_rev,inv_inv,hmi,mul_assoc] using hh
    cases t
    · right
      calc
        m*f*m=b^3 := hrel
        _=(f^3)⁻¹ := by dsimp [b,orientedFactorValue]; group
    · left
      exact hrel
  · change m*f*m=(b^3)⁻¹ at hpre
    cases t
    · left
      calc
        m*f*m=(b^3)⁻¹ := hpre
        _=f^3 := by dsimp [b,orientedFactorValue]; group
    · right
      exact hpre

/-- Signed group-word arithmetic for the 2+2 pattern; the result is
exactly the normalized union already proved geometrically. -/
theorem two_matching_two_two_word_supplies_relation
    {H : Type*} [Group H] (f m : H) (hm : m*m=1) (s t : Bool)
    (hword : m*orientedFactorValue f s*orientedFactorValue f s*m*
      orientedFactorValue f t*orientedFactorValue f t=1) :
    m*(f*f)*m=f*f ∨ m*(f*f)*m=(f*f)⁻¹ := by
  let a := orientedFactorValue f s
  let b := orientedFactorValue f t
  have hp : (m*(a*a)*m)*(b*b)=1 := by simpa only [mul_assoc] using hword
  have hpre : m*(a*a)*m=(b*b)⁻¹ := prefix_of_product_one _ _ hp
  have hmi := inverse_of_involution m hm
  cases s
  · change m*(f⁻¹*f⁻¹)*m=(b*b)⁻¹ at hpre
    have hh := congrArg Inv.inv hpre
    have hrel : m*(f*f)*m=b*b := by
      simpa only [mul_inv_rev,inv_inv,hmi,mul_assoc] using hh
    cases t
    · right
      calc
        m*(f*f)*m=b*b := hrel
        _=(f*f)⁻¹ := by dsimp [b,orientedFactorValue]; group
    · left
      exact hrel
  · change m*(f*f)*m=(b*b)⁻¹ at hpre
    cases t
    · left
      calc
        m*(f*f)*m=(b*b)⁻¹ := hpre
        _=f*f := by dsimp [b,orientedFactorValue]; group; simp [pow_two]
    · right
      exact hpre

#print axioms two_matching_one_three_word_supplies_relation
#print axioms two_matching_two_two_word_supplies_relation
end GillibertGeodesicDeletion
