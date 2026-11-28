import FairFiniteCoverCycleEnumeration
import FairCyclicVoltageIndexStep
import FairCyclicVoltageEnumerationWalk

namespace GillibertFairTraversal.PeriodicCover
open SimpleGraph

attribute [local instance] Classical.decEq

/-- The actual vertex reached at time j, using a base period of m positions. -/
def position {P A : Type*} [AddCommGroup A] (m : ℕ)
    (layer : ℕ → P) (cell : ℕ → A) (δ : A) (j : ℕ) : P × A :=
  (layer (j%m), (j/m) • δ + cell (j%m))

theorem exists_hamiltonian_periodic_cover
    {P A B : Type} [Fintype P] [Fintype A] [AddCommGroup A] [AddCommGroup B]
    (G : SimpleGraph (P × A)) (π : A →+ B) (m r : ℕ) (hm : 2 ≤ m) (hr : 0 < r)
    (layer : ℕ → P) (cell : ℕ → A) (δ : A)
    (hbase : Function.Injective (fun i : Fin m => (layer i.val, π (cell i.val))))
    (hzero : π δ = 0) (horder : addOrderOf δ = r)
    (hcard : r*m = Fintype.card P * Fintype.card A)
    (htranslate : ∀ (c : A) (x y : P × A), G.Adj x y →
      G.Adj (x.1,c+x.2) (y.1,c+y.2))
    (hinside : ∀ j : ℕ, j+1 < m →
      G.Adj (layer j,cell j) (layer (j+1),cell (j+1)))
    (hseam : G.Adj (layer (m-1),cell (m-1)) (layer 0,δ+cell 0)) :
    ∃ a b, ∃ p : G.Walk a b, p.IsHamiltonian ∧
      p.support = List.ofFn (fun j : Fin (r*m) => position m layer cell δ j.val) := by
  classical
  have hm0 : 0 < m := by omega
  let f := fun j : Fin (r*m) => position m layer cell δ j.val
  have hblock := bijective_cycle_fibre_enumeration r π (fun i : Fin m => layer i.val)
    (fun i : Fin m => cell i.val) (fun _ : Fin m => δ) hbase
    (fun _ => hzero) (fun _ => horder) (by simpa only [Fintype.card_fin] using hcard)
  have hf : Function.Injective f := by
    intro i j he
    let ij (t : Fin (r*m)) : Fin r × Fin m :=
      (⟨t.val/m,(Nat.div_lt_iff_lt_mul hm0).mpr t.isLt⟩,⟨t.val%m,Nat.mod_lt _ hm0⟩)
    have hp : ij i = ij j := hblock.injective he
    have hd : i.val/m = j.val/m := congrArg (fun z : Fin r × Fin m => z.1.val) hp
    have hl : i.val%m = j.val%m := congrArg (fun z : Fin r × Fin m => z.2.val) hp
    apply Fin.ext
    calc
      i.val = i.val%m + m*(i.val/m) := (Nat.mod_add_div _ _).symm
      _ = j.val%m + m*(j.val/m) := by rw [hd,hl]
      _ = j.val := Nat.mod_add_div _ _
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf, by simpa only [Fintype.card_prod,Fintype.card_fin] using hcard⟩)
  have hadj (j : ℕ) (hj : j+1 < r*m) :
      G.Adj (e ⟨j,by omega⟩) (e ⟨j+1,hj⟩) := by
    change G.Adj (position m layer cell δ j) (position m layer cell δ (j+1))
    rcases CyclicVoltage.successor_quotient_remainder j m hm with
      ⟨hi,hd,hl⟩ | ⟨ht,hd,hl⟩
    · simpa only [position,hd,hl] using
        htranslate ((j/m) • δ) _ _ (hinside (j%m) hi)
    · have ht' : j%m = m-1 := by omega
      simpa only [position,hd,hl,ht',succ_nsmul,add_assoc] using
        htranslate ((j/m) • δ) _ _ hseam
  have hlen := Nat.mul_pos hr hm0
  let p := CyclicVoltage.enumerationWalk G hlen e hadj
  exact ⟨p.1,p.2.1,p.2.2,CyclicVoltage.enumerationWalk_isHamiltonian G hlen e hadj,
    CyclicVoltage.enumerationWalk_support G hlen e hadj⟩

#print axioms exists_hamiltonian_periodic_cover
end GillibertFairTraversal.PeriodicCover
