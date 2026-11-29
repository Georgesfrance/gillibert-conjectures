import FairPairedQuaternionThreeFactorCharts

namespace GillibertFairTraversal.QuaternionThreeFactorCharts
open QuaternionPrimePowers
set_option maxRecDepth 14000
set_option maxHeartbeats 1600000

def up (g : Fin 7) : Fin 10 := ⟨g.val,by omega⟩

def bad (p j : Nat) (g : Fin 7) := ∃ i : Fin 3, let t := idx (up g) i
  (p:Int) ∣ A t+B t*(j:Int)

private def dets : List Nat := [1,2,3,4,5,6,8,9,10,11,12,14,15,18,20,26,32,36,38,45]

private theorem nonconstant {p j : Nat} (large : 19<p) (t : Fin 22)
    (h : (p:Int) ∣ A t+B t*(j:Int)) : B t≠0 := by
  intro e
  rw [e,Int.zero_mul,Int.add_zero] at h
  have bounds := (by decide : ∀ t : Fin 22,B t=0 → 0<(A t).natAbs ∧ (A t).natAbs≤2) t e
  have dv : p ∣ (A t).natAbs := Int.natAbs_dvd_natAbs.mpr h
  have := Nat.le_of_dvd bounds.1 dv
  omega

theorem unique_bad {p j : Nat} (prime : Prime p) (large : 19<p) {g h : Fin 7}
    (bg : bad p j g) (bh : bad p j h) : g=h := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨i,ei⟩ := bg
  obtain ⟨k,ek⟩ := bh
  let u := idx (up g) i
  let v := idx (up h) k
  have bu := nonconstant large u ei
  have bv := nonconstant large v ek
  obtain ⟨x,hx⟩ := ei
  obtain ⟨y,hy⟩ := ek
  change A u+B u*(j:Int)=(p:Int)*x at hx
  change A v+B v*(j:Int)=(p:Int)*y at hy
  have dv : (p:Int) ∣ A u*B v-A v*B u := ⟨x*B v-y*B u,by grind only⟩
  let d := (A u*B v-A v*B u).natAbs
  have dd : p ∣ d := Int.natAbs_dvd_natAbs.mpr dv
  have listed : d∈dets := (by decide : ∀ (g h : Fin 7) (i k : Fin 3),
      let u := idx (up g) i
      let v := idx (up h) k
      g≠h → B u≠0 → B v≠0 → (A u*B v-A v*B u).natAbs∈dets) g h i k ne bu bv
  have dr := List.all_eq_true.mp (by decide : dets.all (fun n => decide (0<n ∧ n<46))=true) d listed
  have range : 0<d ∧ d<46 := of_decide_eq_true dr
  have bound := Nat.le_of_dvd range.1 dd
  have cert : ∀ p d : Fin 46,19<p.val → d.val∈dets → p.val ∣ d.val →
      ∃ f : Fin 46,1<f.val ∧ f.val<p.val ∧ f.val ∣ p.val := by decide
  obtain ⟨f,lo,hi,hf⟩ := cert ⟨p,by omega⟩ ⟨d,range.2⟩ large listed dd
  change f.val<p at hi
  rcases prime.2 _ hf with eq|eq <;> omega


private def mask (c : Fin 15) : Nat := ([76,20,96,1,18,48,66,40,38,81,96,4,82,9,112] : List Nat)[c.val]!
private def tag (c : Fin 15) : Nat := ([0,0,0,0,0,0,0,0,5,5,5,7,7,7,7] : List Nat)[c.val]!
private def primeTag (p : Nat) := if p=5 then 5 else if p=7 then 7 else 0
private def hit (c : Fin 15) (g : Fin 7) := (mask c).testBit g.val
private instance (p j : Nat) (g : Fin 7) : Decidable (bad p j g) := by unfold bad; infer_instance

private theorem reduce_root (p j : Nat) (g : Fin 7) (h : bad p j g) : bad p (j%p) g := by
  obtain ⟨i,x,hx⟩ := h
  let t := idx (up g) i
  change A t+B t*(j:Int)=(p:Int)*x at hx
  have eq : (j:Int)=(j%p:Nat)+(p:Int)*(j/p:Nat) := by exact_mod_cast (Nat.mod_add_div j p).symm
  refine ⟨i,x-B t*(j/p:Nat),?_⟩
  change A t+B t*(j%p:Nat)=_
  rw [eq] at hx
  grind only

private def Covers (p j : Nat) (c : Fin 15) : Prop :=
  tag c=primeTag p ∧ ∀ g,bad p j g → hit c g=true
private instance (p j : Nat) (c : Fin 15) : Decidable (Covers p j c) := by unfold Covers; infer_instance

private theorem cover_exists (p j : Nat) (hp : Prime p) (ho : p%2=1) : ∃ c,Covers p j c := by
  by_cases large : 19<p
  · have tz : primeTag p=0 := by simp [primeTag,show p≠5 by omega,show p≠7 by omega]
    by_cases ex : ∃ g,bad p j g
    · obtain ⟨g,b⟩ := ex
      obtain ⟨c,t,h⟩ := (by decide : ∀ g : Fin 7,∃ c : Fin 15,tag c=0 ∧ hit c g=true) g
      exact ⟨c,t.trans tz.symm,fun k bk => (unique_bad hp large b bk) ▸ h⟩
    · exact ⟨0,tz.symm,fun g bg => False.elim (ex ⟨g,bg⟩)⟩
  have small : ∃ c,Covers p (j%p) c := by
    have pp := hp.1
    have n9 : p≠9 := by rintro rfl; rcases hp.2 3 (by decide) with e|e <;> contradiction
    have n15 : p≠15 := by rintro rfl; rcases hp.2 3 (by decide) with e|e <;> contradiction
    rcases (show p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (by decide : ∀ n : Fin 3,∃ c,Covers 3 n.val c) ⟨j%3,by omega⟩
    · exact (by decide : ∀ n : Fin 5,∃ c,Covers 5 n.val c) ⟨j%5,by omega⟩
    · exact (by decide : ∀ n : Fin 7,∃ c,Covers 7 n.val c) ⟨j%7,by omega⟩
    · exact (by decide : ∀ n : Fin 11,∃ c,Covers 11 n.val c) ⟨j%11,by omega⟩
    · exact (by decide : ∀ n : Fin 13,∃ c,Covers 13 n.val c) ⟨j%13,by omega⟩
    · exact (by decide : ∀ n : Fin 17,∃ c,Covers 17 n.val c) ⟨j%17,by omega⟩
    · exact (by decide : ∀ n : Fin 19,∃ c,Covers 19 n.val c) ⟨j%19,by omega⟩
  obtain ⟨c,t,h⟩ := small
  exact ⟨c,t,fun g bg => h g (reduce_root p j g bg)⟩

private noncomputable def ticket (j p : Nat) (hp : Prime p) (ho : p%2=1) : Fin 15 :=
  Classical.choose (cover_exists p j hp ho)
private def compat (a b : Fin 15) : Prop := tag a=0 ∨ tag a≠tag b ∨ a=b
private instance (a b : Fin 15) : Decidable (compat a b) := by unfold compat; infer_instance
private theorem compat_ticket {j p q : Nat} (hp : Prime p) (hq : Prime q) (op : p%2=1) (oq : q%2=1) :
    compat (ticket j p hp op) (ticket j q hq oq) := by
  have t := (Classical.choose_spec (cover_exists p j hp op)).1
  have u := (Classical.choose_spec (cover_exists q j hq oq)).1
  change tag (ticket j p hp op)=primeTag p at t
  change tag (ticket j q hq oq)=primeTag q at u
  by_cases eq : p=q
  · subst q; exact Or.inr (Or.inr rfl)
  unfold compat
  rw [t,u]
  by_cases a : p=5 <;> by_cases b : p=7 <;> by_cases c : q=5 <;> by_cases d : q=7 <;> simp_all [primeTag]

theorem three_odd_choice (p q r j : Nat) (hp : Prime p) (hq : Prime q) (hr : Prime r)
    (op : p%2=1) (oq : q%2=1) (orr : r%2=1) :
    ∃ g : Fin 7,¬bad p j g ∧ ¬bad q j g ∧ ¬bad r j g := by
  let x := ticket j p hp op
  let y := ticket j q hq oq
  let z := ticket j r hr orr
  have finite : ∀ x y z : Fin 15,compat x y → compat x z → compat y z →
      ∃ g : Fin 7,hit x g=false ∧ hit y g=false ∧ hit z g=false := by decide
  obtain ⟨g,nx,ny,nz⟩ := finite x y z (compat_ticket hp hq op oq) (compat_ticket hp hr op orr) (compat_ticket hq hr oq orr)
  exact ⟨g,fun b => Bool.noConfusion (nx.symm.trans ((Classical.choose_spec (cover_exists p j hp op)).2 g b)),
    fun b => Bool.noConfusion (ny.symm.trans ((Classical.choose_spec (cover_exists q j hq oq)).2 g b)),
    fun b => Bool.noConfusion (nz.symm.trans ((Classical.choose_spec (cover_exists r j hr orr)).2 g b))⟩

#print axioms three_odd_choice
end GillibertFairTraversal.QuaternionThreeFactorCharts