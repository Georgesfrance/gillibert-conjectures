import Mathlib

namespace GillibertFairTraversal

/-- Positions on disjoint base cycles may have different cycle voltages.
Repeating each position through a full fibre enumerates all lifted
vertices, provided the base positions are distinct and the sizes match. -/
theorem bijective_cycle_fibre_enumeration
    {I P A B : Type*} [Fintype I] [Fintype P] [Fintype A]
    [AddCommGroup A] [AddCommGroup B] (r : ℕ) (π : A →+ B)
    (phase : I → P) (start displacement : I → A)
    (hbase : Function.Injective (fun i => (phase i, π (start i))))
    (hzero : ∀ i, π (displacement i) = 0)
    (horder : ∀ i, addOrderOf (displacement i) = r)
    (hsize : r * Fintype.card I = Fintype.card P * Fintype.card A) :
    Function.Bijective (fun z : Fin r × I =>
      (phase z.2, z.1.val • displacement z.2 + start z.2)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · rintro ⟨s,i⟩ ⟨t,j⟩ heq
    have hp : phase i = phase j := congrArg Prod.fst heq
    have hx : s.val • displacement i + start i = t.val • displacement j + start j :=
      congrArg Prod.snd heq
    have hb : π (start i) = π (start j) := by
      simpa only [map_add, map_nsmul, hzero, nsmul_zero, zero_add] using congrArg π hx
    have hij : i = j := hbase (Prod.ext hp hb)
    subst j
    have hs : s.val < orderOf (Multiplicative.ofAdd (displacement i)) := by
      change s.val < addOrderOf (displacement i)
      simpa only [horder] using s.isLt
    have ht : t.val < orderOf (Multiplicative.ofAdd (displacement i)) := by
      change t.val < addOrderOf (displacement i)
      simpa only [horder] using t.isLt
    have he : (Multiplicative.ofAdd (displacement i)) ^ s.val =
        (Multiplicative.ofAdd (displacement i)) ^ t.val :=
      congrArg Multiplicative.ofAdd (add_right_cancel hx)
    exact Prod.ext (Fin.ext (pow_injOn_Iio_orderOf hs ht he)) rfl
  · simpa only [Fintype.card_prod, Fintype.card_fin] using hsize

#print axioms bijective_cycle_fibre_enumeration

end GillibertFairTraversal
