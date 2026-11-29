import FairPairedQuaternionThreeFactorCharts

namespace GillibertFairTraversal.QuaternionThreeFactorCharts
open QuaternionPrimePowers
set_option maxRecDepth 10000

def evenRow (g : Fin 4) : Fin 10 := Fin.ofNat 10 (g.val+6)
def ea (g : Fin 4) (i : Fin 3) : Int := if g=0 then 2 else A (idx (evenRow g) i)
def eb (g : Fin 4) (i : Fin 3) : Int := if g=0 then 3 else B (idx (evenRow g) i)
def evenBad (p j : Nat) (g : Fin 4) := ∃ i,(p:Int) ∣ ea g i+eb g i*(j:Int)
private instance (p j : Nat) (g : Fin 4) : Decidable (evenBad p j g) := by unfold evenBad; infer_instance

private theorem reduce_even (j : Nat) (g : Fin 4) (h : evenBad 3 j g) : evenBad 3 (j%3) g := by
  obtain ⟨i,x,hx⟩ := h
  have eq : (j:Int)=(j%3:Nat)+3*(j/3:Nat) := by exact_mod_cast (Nat.mod_add_div j 3).symm
  rw [eq] at hx
  exact ⟨i,x-eb g i*(j/3:Nat),by grind only⟩

private theorem unique_even {p j : Nat} (hp : Prime p) (op : p%2=1) {g h : Fin 4}
    (bg : evenBad p j g) (bh : evenBad p j h) : g=h := by
  by_cases p3 : p=3
  · subst p
    exact (by decide : ∀ n : Fin 3,∀ g h,evenBad 3 n.val g → evenBad 3 n.val h → g=h)
      ⟨j%3,by omega⟩ g h (reduce_even j g bg) (reduce_even j h bh)
  have pp := hp.1
  have large : 2<p := by omega
  have nonconst (g : Fin 4) (i : Fin 3) (dv : (p:Int) ∣ ea g i+eb g i*(j:Int)) : eb g i≠0 := by
    intro z
    rw [z,Int.zero_mul,Int.add_zero] at dv
    have b := (by decide : ∀ g i,eb g i=0 → 0<(ea g i).natAbs ∧ (ea g i).natAbs≤2) g i z
    have dd : p ∣ (ea g i).natAbs := Int.natAbs_dvd_natAbs.mpr dv
    have := Nat.le_of_dvd b.1 dd
    omega
  apply Classical.byContradiction
  intro ne
  obtain ⟨i,hi⟩ := bg
  obtain ⟨k,hk⟩ := bh
  have bi := nonconst g i hi
  have bk := nonconst h k hk
  obtain ⟨x,hx⟩ := hi
  obtain ⟨y,hy⟩ := hk
  let d := (ea g i*eb h k-ea h k*eb g i).natAbs
  have dv : (p:Int) ∣ ea g i*eb h k-ea h k*eb g i := ⟨x*eb h k-y*eb g i,by grind only⟩
  have dd : p ∣ d := Int.natAbs_dvd_natAbs.mpr dv
  have bounds := (by decide : ∀ g h i k,g≠h → eb g i≠0 → eb h k≠0 →
    let v := (ea g i*eb h k-ea h k*eb g i).natAbs
    0<v ∧ v≤32 ∧ v ∣ 288) g h i k ne bi bk
  change 0<d ∧ d≤32 ∧ d ∣ 288 at bounds
  have bound := Nat.le_of_dvd bounds.1 dd
  have small := (by decide : ∀ t : Fin 33,2<t.val → t.val%2=1 → t.val≠3 → t.val∣288 →
    ∃ f : Fin 33,1<f.val ∧ f.val<t.val ∧ f.val ∣ t.val) ⟨p,by omega⟩ large op p3 (Nat.dvd_trans dd bounds.2.2)
  obtain ⟨f,lo,hi,fac⟩ := small
  change f.val<p at hi
  rcases hp.2 _ fac with e|e <;> omega

theorem three_even_choice (p q r j : Nat) (hp : Prime p) (hq : Prime q) (hr : Prime r)
    (op : p%2=1) (oq : q%2=1) (orr : r%2=1) :
    ∃ g : Fin 4,¬evenBad p j g ∧ ¬evenBad q j g ∧ ¬evenBad r j g := by
  have one (t : Nat) (ht : Prime t) (ot : t%2=1) : ∃ i : Fin 4,∀ g,evenBad t j g → g=i := by
    by_cases ex : ∃ g,evenBad t j g
    · obtain ⟨i,hi⟩ := ex
      exact ⟨i,fun g h => unique_even ht ot h hi⟩
    · exact ⟨0,fun g h => False.elim (ex ⟨g,h⟩)⟩
  obtain ⟨x,bx⟩ := one p hp op
  obtain ⟨y,by'⟩ := one q hq oq
  obtain ⟨z,bz⟩ := one r hr orr
  obtain ⟨g,nx,ny,nz⟩ := (by decide : ∀ x y z : Fin 4,∃ g : Fin 4,g≠x ∧ g≠y ∧ g≠z) x y z
  exact ⟨g,fun u => nx (bx g u),fun u => ny (by' g u),fun u => nz (bz g u)⟩

#print axioms three_even_choice
end GillibertFairTraversal.QuaternionThreeFactorCharts