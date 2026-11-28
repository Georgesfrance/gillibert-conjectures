import Mathlib.Data.Finset.Sort
import Lean.Elab.Tactic.Omega

namespace GillibertGeodesicDeletion

/-- The increasing enumeration of a finite ordered set has no member
strictly between two consecutive enumeration indices. -/
theorem ordered_finset_consecutive_no_between
    {A : Type*} [LinearOrder A] (T : Finset A)
    (i j : Fin T.card) (hij : j.val=i.val+1) (z : A)
    (hleft : T.orderEmbOfFin rfl i<z)
    (hright : z<T.orderEmbOfFin rfl j) : z∉T := by
  intro hz
  let e := T.orderIsoOfFin rfl
  let k := e.symm ⟨z,hz⟩
  have hek : T.orderEmbOfFin rfl k=z := by
    exact congrArg Subtype.val (e.apply_symm_apply ⟨z,hz⟩)
  have hik : i<k := (T.orderEmbOfFin rfl).lt_iff_lt.mp (by simpa only [hek] using hleft)
  have hkj : k<j := (T.orderEmbOfFin rfl).lt_iff_lt.mp (by simpa only [hek] using hright)
  have hik' : i.val<k.val := hik
  have hkj' : k.val<j.val := hkj
  omega

/-- A finite increasing enumeration bounds every member by its first
and last entries, including the wrap-gap endpoints. -/
theorem ordered_finset_member_bounds
    {A : Type*} [LinearOrder A] (T : Finset A) (hT : 0<T.card)
    (z : A) (hz : z∈T) :
    T.orderEmbOfFin rfl ⟨0,hT⟩≤z ∧
      z≤T.orderEmbOfFin rfl ⟨T.card-1,by omega⟩ := by
  let e := T.orderIsoOfFin rfl
  let k := e.symm ⟨z,hz⟩
  have hek : T.orderEmbOfFin rfl k=z := by
    exact congrArg Subtype.val (e.apply_symm_apply ⟨z,hz⟩)
  constructor
  · rw [← hek]
    exact (T.orderEmbOfFin rfl).monotone (by exact Nat.zero_le k.val)
  · rw [← hek]
    apply (T.orderEmbOfFin rfl).monotone
    change k.val≤T.card-1
    have hk := k.isLt
    omega

/-- If a clockwise wrap gap has length more than three, its next three
residue positions all lie outside the interval from the first to last
survivor. This is the arithmetic step used before window coverage. -/
theorem cyclic_wrap_window_outside_interval
    (n lo hi d : ℕ) (hn : 7≤n) (hhi : hi<n)
    (hgap : 3<n+lo-hi) (hd1 : 1≤d) (hd3 : d≤3) :
    (hi+d)%n<lo ∨ hi<(hi+d)%n := by
  by_cases hlt : hi+d<n
  · rw [Nat.mod_eq_of_lt hlt]
    exact Or.inr (by omega)
  · have hle : n≤hi+d := by omega
    have hbound : hi+d-n<n := by omega
    rw [Nat.mod_eq_sub_mod hle,Nat.mod_eq_of_lt hbound]
    exact Or.inl (by omega)

#print axioms ordered_finset_consecutive_no_between
#print axioms ordered_finset_member_bounds
#print axioms cyclic_wrap_window_outside_interval
end GillibertGeodesicDeletion
