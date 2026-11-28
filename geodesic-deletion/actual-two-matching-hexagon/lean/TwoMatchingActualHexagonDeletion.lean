import ActualOrientedHexagonLetters
import OneThreeDoubleRunSquareReduction
import OrientedDoubleRunSquareNormalizedDeletion

namespace GillibertGeodesicDeletion
open SimpleGraph

def orientedSixProduct {H : Type*} [Group H] (g : Fin 6 → H) : H :=
  g 0*g 1*g 2*g 3*g 4*g 5

private theorem cyclic_six_edges_telescope
    {H : Type*} [Group H] (v g : Fin 6 → H)
    (he : ∀ i : Fin 6,v (i+1)=v i*g i) : orientedSixProduct g=1 := by
  have h0 : v 1=v 0*g 0 := he 0
  have h1 : v 2=v 1*g 1 := he 1
  have h2 : v 3=v 2*g 2 := he 2
  have h3 : v 4=v 3*g 3 := he 3
  have h4 : v 5=v 4*g 4 := he 4
  have h5 : v 0=v 5*g 5 := he 5
  have hh : v 0*orientedSixProduct g=v 0 := by
    calc
      v 0*orientedSixProduct g=((((v 0*g 0)*g 1)*g 2)*g 3)*g 4*g 5 := by
        dsimp [orientedSixProduct]
        group
      _=v 5*g 5 := by rw [← h0,← h1,← h2,← h3,← h4]
      _=v 0 := h5.symm
  exact mul_left_cancel (by simpa only [mul_one] using hh : v 0*orientedSixProduct g=v 0*1)

private theorem rotated_six_edges_telescope
    {H : Type*} [Group H] (v : Fin 6 → H) (L : Fin 6 → Fin 3) (f m : H)
    (he : ∀ i : Fin 6,v (i+1)=v i*orientedHexLetterValue f m (L i)) (r : Fin 6) :
    orientedSixProduct (fun i : Fin 6 => orientedHexLetterValue f m (L (r+i)))=1 := by
  apply cyclic_six_edges_telescope (fun i : Fin 6 => v (r+i))
  intro i
  simpa only [add_assoc] using he (r+i)

@[simp] private theorem letter_value_zero {H : Type*} [Group H] (f m : H) :
    orientedHexLetterValue f m 0=m := rfl

@[simp] private theorem letter_value_factor {H : Type*} [Group H] (f m : H) (s : Bool) :
    orientedHexLetterValue f m (orientedFactorLetter s)=orientedFactorValue f s := by
  cases s <;> rfl

private theorem one_three_pattern_product_relation
    {H : Type*} [Group H] (f m : H) (hm : m*m=1)
    (L : Fin 6 → Fin 3) (r : Fin 6) (s t : Bool)
    (hpattern : ∀ i : Fin 6,L (r+i)=oneThreeHexagonPattern s t i)
    (hp : orientedSixProduct (fun i : Fin 6 => orientedHexLetterValue f m (L (r+i)))=1) :
    m*f*m=f^3 ∨ m*f*m=(f^3)⁻¹ := by
  have hfun : (fun i : Fin 6 => orientedHexLetterValue f m (L (r+i)))=
      (fun i : Fin 6 => orientedHexLetterValue f m (oneThreeHexagonPattern s t i)) := by
    funext i
    rw [hpattern i]
  rw [hfun] at hp
  apply two_matching_one_three_word_supplies_relation f m hm s t
  simpa [orientedSixProduct,oneThreeHexagonPattern] using hp

private theorem two_two_pattern_product_relation
    {H : Type*} [Group H] (f m : H) (hm : m*m=1)
    (L : Fin 6 → Fin 3) (r : Fin 6) (s t : Bool)
    (hpattern : ∀ i : Fin 6,L (r+i)=twoTwoHexagonPattern s t i)
    (hp : orientedSixProduct (fun i : Fin 6 => orientedHexLetterValue f m (L (r+i)))=1) :
    m*(f*f)*m=f*f ∨ m*(f*f)*m=(f*f)⁻¹ := by
  have hfun : (fun i : Fin 6 => orientedHexLetterValue f m (L (r+i)))=
      (fun i : Fin 6 => orientedHexLetterValue f m (twoTwoHexagonPattern s t i)) := by
    funext i
    rw [hpattern i]
  rw [hfun] at hp
  apply two_matching_two_two_word_supplies_relation f m hm s t
  simpa [orientedSixProduct,twoTwoHexagonPattern] using hp

/-- The normalized relation is DERIVED from an ACTUAL simple hexagon
with exactly two matching edges. No relator, sign, rotation, run split or
classification premise is supplied; minimal girth is not needed. -/
theorem actual_two_matching_hexagon_forces_normalized_square_relation
    {H : Type*} [Group H] [DecidableEq H] (G : SimpleGraph H)
    (f m : H) (hm : m*m=1)
    (hAdj : ∀ a b,G.Adj a b ↔ b=a*m ∨ b=a*f ∨ b=a*f⁻¹)
    {u : H} (c : G.Walk u u) (hc : c.IsCycle) (hlen : c.length=6)
    (hM : (actualHexagonMatchingSteps c m).card=2) :
    m*(f*f)*m=f*f ∨ m*(f*f)*m=(f*f)⁻¹ := by
  obtain ⟨v,L,_,hNB,hcount,hedge⟩ :=
    actual_two_matching_hexagon_supplies_letter_data G f m hm hAdj c hc hlen hM
  obtain ⟨r,s,t,hpattern | hpattern⟩ :=
    two_matching_hexagon_codes_have_rotated_run_pattern L hNB hcount
  · have hprod := rotated_six_edges_telescope v L f m hedge r
    have hrel := one_three_pattern_product_relation f m hm L r s t hpattern hprod
    exact one_three_double_run_supplies_normalized_square_relation f m hm hrel
  · have hprod := rotated_six_edges_telescope v L f m hedge r
    exact two_two_pattern_product_relation f m hm L r s t hpattern hprod

/-- Complete graphical raccord from the actual two-m hexagon. The
original graph need not be supplied with any algebraic relator at all. -/
theorem hasGeodesicDeletion_of_actual_two_matching_hexagon
    {H : Type*} [Group H] [Fintype H] [DecidableEq H]
    (G : SimpleGraph H) [DecidableRel G.Adj]
    (hG : G.Connected) (hreg : ∀ a,G.degree a=3)
    (f m : H) (hm : m*m=1) (hf : f*f≠1)
    (hAdj : ∀ a b,G.Adj a b ↔ b=a*m ∨ b=a*f ∨ b=a*f⁻¹)
    {u : H} (c : G.Walk u u) (hc : c.IsCycle) (hlen : c.length=6)
    (hM : (actualHexagonMatchingSteps c m).card=2) :
    HasGeodesicDeletion G := by
  intro a b p hpath hdist
  exact hasGeodesicDeletion_of_oriented_double_run_square_normalized G hG hreg f m hm hf
    (actual_two_matching_hexagon_forces_normalized_square_relation G f m hm hAdj c hc hlen hM)
    hAdj p hpath hdist

#print axioms actual_two_matching_hexagon_forces_normalized_square_relation
#print axioms hasGeodesicDeletion_of_actual_two_matching_hexagon
end GillibertGeodesicDeletion
