import FairCyclicVoltageLowLift

namespace GillibertFairTraversal.CyclicVoltage
open SimpleGraph

/- SOURCE ONLY: HIGH consists of actual alternating lifted sheets.
The base order>=2 assumption follows from the intended Fair base. -/
theorem highVertexOrder_consecutive {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) (p : ℕ) [NeZero p] (hp : 3 ≤ p)
    (α : V → V → ZMod p)
    (hα : ∀ u v, H.Adj u v → α v u = -α u v)
    {u v : V} (q : H.Walk u v) (hq : q.IsHamiltonian)
    (hn : 2 ≤ q.support.length) (k : ℕ) (hk : k+1 < p*q.support.length) :
    (bundle H p α hα).Adj
      (highVertexOrder α q hq ⟨k,by omega⟩)
      (highVertexOrder α q hq ⟨k+1,hk⟩) := by
  let n := q.support.length
  have hkN : k+1 < p*n := hk
  have hn0 : 0 < n := by omega
  let r : Fin p := ⟨k/n,quotient_lt_of_index_lt k p n hn0 (by omega)⟩
  let i : Fin n := ⟨k%n,Nat.mod_lt k hn0⟩
  have hindex : finProdFinEquiv (r,i)=(⟨k,by omega⟩ : Fin (p*n)) := by
    apply Fin.ext
    exact Nat.mod_add_div k n
  have hleft := highVertexOrder_apply α q hq r i
  rw [hindex] at hleft
  rcases successor_quotient_remainder k n hn with
    ⟨hinside,hdiv,hrem⟩ | ⟨hlast,hdiv,hrem⟩
  · let i' : Fin n := ⟨i.val+1,hinside⟩
    have hnext : finProdFinEquiv (r,i')=(⟨k+1,hk⟩ : Fin (p*n)) := by
      apply Fin.ext
      change (k%n+1)+n*(k/n)=k+1
      have hh := Nat.mod_add_div k n
      omega
    have hright := highVertexOrder_apply α q hq r i'
    rw [hnext] at hright
    rw [hleft,hright]
    by_cases heven : r.val%2=0
    · simp only [if_pos heven]
      have hirun : i.val < q.length := by
        have hlen : n=q.length+1 := Walk.length_support q
        change k%n < q.length
        omega
      exact lifted_horizontal_edge H p α hα q i.val hirun (ZMod.finEquiv p r)
    · simp only [if_neg heven]
      have hrev : (Fin.rev i).val=(Fin.rev i').val+1 := by
        simp only [Fin.val_rev]
        dsimp [i,i']
        omega
      have hrun : (Fin.rev i').val < q.length := by
        have hh : (Fin.rev i).val < q.length+1 := by
          calc
            (Fin.rev i).val < n := (Fin.rev i).isLt
            _ = q.length+1 := Walk.length_support q
        omega
      have he := lifted_horizontal_edge H p α hα q (Fin.rev i').val hrun (ZMod.finEquiv p r)
      simpa only [← hrev] using he.symm
  · have hr' : k/n+1 < p := by
      rw [← hdiv]
      exact quotient_lt_of_index_lt (k+1) p n hn0 hk
    let r' : Fin p := ⟨r.val+1,hr'⟩
    let i' : Fin n := ⟨0,hn0⟩
    have hnext : finProdFinEquiv (r',i')=(⟨k+1,hk⟩ : Fin (p*n)) := by
      apply Fin.ext
      change 0+n*(k/n+1)=k+1
      rw [zero_add,Nat.mul_add,Nat.mul_one]
      have hh := Nat.mod_add_div k n
      omega
    have hright := highVertexOrder_apply α q hq r' i'
    rw [hnext] at hright
    rw [hleft,hright]
    have hcol : (if r.val%2=0 then i else Fin.rev i)=
        (if r'.val%2=0 then i' else Fin.rev i') := by
      by_cases heven : r.val%2=0
      · have hodd : r'.val%2≠0 := by
          change (r.val+1)%2≠0
          omega
        rw [if_pos heven,if_neg hodd]
        apply Fin.ext
        simp only [Fin.val_rev]
        change k%n=n-1-0
        omega
      · have heven' : r'.val%2=0 := by
          have hh := Nat.mod_lt r.val (by decide : 0 < 2)
          change (r.val+1)%2=0
          omega
        rw [if_neg heven,if_pos heven']
        apply Fin.ext
        simp only [Fin.val_rev]
        change n-(k%n+1)=0
        omega
    rw [hcol]
    have hphase :
        pathPhase α q (if r'.val%2=0 then i' else Fin.rev i').val+ZMod.finEquiv p r'=
        (pathPhase α q (if r'.val%2=0 then i' else Fin.rev i').val+ZMod.finEquiv p r)+1 := by
      rw [residue_successor_no_wrap p hp r hr']
      abel
    rw [hphase]
    exact vertical_edge_of_three_le H p α hα hp _ _

noncomputable def highLift {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) (p : ℕ) [NeZero p] (hp : 3 ≤ p)
    (α : V → V → ZMod p)
    (hα : ∀ u v, H.Adj u v → α v u = -α u v)
    {u v : V} (q : H.Walk u v) (hq : q.IsHamiltonian)
    (hn : 2 ≤ q.support.length) :
    Σ a : V × ZMod p, Σ b : V × ZMod p, (bundle H p α hα).Walk a b :=
  enumerationWalk (bundle H p α hα)
    (Nat.mul_pos (by omega) (by omega))
    (highVertexOrder α q hq)
    (highVertexOrder_consecutive H p hp α hα q hq hn)

theorem highLift_isHamiltonian {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) (p : ℕ) [NeZero p] (hp : 3 ≤ p)
    (α : V → V → ZMod p)
    (hα : ∀ u v, H.Adj u v → α v u = -α u v)
    {u v : V} (q : H.Walk u v) (hq : q.IsHamiltonian)
    (hn : 2 ≤ q.support.length) :
    (highLift H p hp α hα q hq hn).2.2.IsHamiltonian :=
  enumerationWalk_isHamiltonian (bundle H p α hα) _ _ _

#print axioms highVertexOrder_consecutive
#print axioms highLift_isHamiltonian
end GillibertFairTraversal.CyclicVoltage
