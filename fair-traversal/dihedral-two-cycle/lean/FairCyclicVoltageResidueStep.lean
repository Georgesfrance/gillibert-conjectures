import FairCyclicVoltageGraph
import Lean.Elab.Tactic.Omega

namespace GillibertFairTraversal.CyclicVoltage

/- Source-only arithmetic raccord. The genuine Fair construction will
derive all nondegeneracy from p>=3; it will not assume vertical edges. -/
theorem residue_fin_eq_natCast (p : ℕ) [NeZero p] (r : Fin p) :
    ZMod.finEquiv p r=(r.val : ZMod p) := by
  cases p with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ p =>
    apply Fin.ext
    change r.val=r.val%(p+1)
    exact (Nat.mod_eq_of_lt r.isLt).symm

theorem cyclic_one_ne_zero (p : ℕ) (hp : 3 ≤ p) : (1 : ZMod p) ≠ 0 := by
  let : NeZero p := ⟨by omega⟩
  have hFin : (1 : Fin p) ≠ 0 := by
    intro h
    have hh := congrArg Fin.val h
    change 1%p=0 at hh
    rw [Nat.mod_eq_of_lt (by omega : 1 < p)] at hh
    omega
  intro h
  apply hFin
  apply (ZMod.finEquiv p).injective
  simpa only [map_one,map_zero] using h

theorem residue_successor_no_wrap (p : ℕ) [NeZero p] (hp : 3 ≤ p)
    (r : Fin p) (hr : r.val+1 < p) :
    ZMod.finEquiv p (⟨r.val+1,hr⟩ : Fin p)=ZMod.finEquiv p r+1 := by
  have heq : (⟨r.val+1,hr⟩ : Fin p)=r+1 := by
    apply Fin.ext
    change r.val+1=(r.val+(1%p))%p
    rw [Nat.mod_eq_of_lt (by omega : 1 < p),Nat.mod_eq_of_lt hr]
  rw [heq,map_add,map_one]

theorem residue_last_eq_neg_one (p : ℕ) [NeZero p] (hp : 3 ≤ p)
    (r : Fin p) (hr : r.val+1=p) : ZMod.finEquiv p r = -1 := by
  have heq : r+1=(0 : Fin p) := by
    apply Fin.ext
    change (r.val+(1%p))%p=0
    rw [Nat.mod_eq_of_lt (by omega : 1 < p),hr,Nat.mod_self]
  have hh := congrArg (ZMod.finEquiv p) heq
  simp only [map_add,map_one,map_zero] at hh
  exact eq_neg_iff_add_eq_zero.mpr hh

theorem vertical_edge_of_three_le {V : Type*} (H : SimpleGraph V) (p : ℕ)
    (α : V → V → ZMod p)
    (hα : ∀ u v, H.Adj u v → α v u = -α u v)
    (hp : 3 ≤ p) (u : V) (s : ZMod p) :
    (bundle H p α hα).Adj (u,s) (u,s+1) :=
  vertical_edge_of_one_ne_zero H p α hα (cyclic_one_ne_zero p hp) u s

#print axioms residue_fin_eq_natCast
#print axioms cyclic_one_ne_zero
#print axioms residue_successor_no_wrap
#print axioms residue_last_eq_neg_one
#print axioms vertical_edge_of_three_le
end GillibertFairTraversal.CyclicVoltage
