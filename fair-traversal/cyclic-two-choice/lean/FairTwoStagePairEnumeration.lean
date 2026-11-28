import FairCyclicVoltageIndexStep
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! SOURCE ONLY. Generic arithmetic for a constant-size open paired
block enumeration. This supplies no graph/path existence hypothesis. -/
namespace GillibertFairTraversal

def pairedBlockIndex {A B : ℕ} (q : Fin A) (i : Fin B) (r : Fin 2) : Fin (A*(B*2)) :=
  finProdFinEquiv (q,finProdFinEquiv (i,r))

theorem pairedBlock_consecutive {V : Type*} (G : SimpleGraph V)
    (A B : ℕ) (hB : 2 ≤ B) (e : Fin (A*(B*2)) ≃ V)
    (hpair : ∀ q i,G.Adj (e (pairedBlockIndex q i 0)) (e (pairedBlockIndex q i 1)))
    (hphase : ∀ q (i : ℕ) (hi : i+1<B),
      G.Adj (e (pairedBlockIndex q (⟨i,by omega⟩ : Fin B) 1))
        (e (pairedBlockIndex q (⟨i+1,hi⟩ : Fin B) 0)))
    (hblock : ∀ (q : ℕ) (hq : q+1<A),
      G.Adj (e (pairedBlockIndex (⟨q,by omega⟩ : Fin A) (⟨B-1,by omega⟩ : Fin B) 1))
        (e (pairedBlockIndex (⟨q+1,hq⟩ : Fin A) (⟨0,by omega⟩ : Fin B) 0)))
    (t : ℕ) (ht : t+1<A*(B*2)) : G.Adj (e ⟨t,by omega⟩) (e ⟨t+1,ht⟩) := by
  have htot : A*(B*2)=(A*B)*2 := by ring
  let p := t/2
  have hp : p<A*B := CyclicVoltage.quotient_lt_of_index_lt t (A*B) 2 (by decide)
    (by rw [← htot]; omega)
  let q : Fin A := ⟨p/B,CyclicVoltage.quotient_lt_of_index_lt p A B (by omega) hp⟩
  let i : Fin B := ⟨p%B,Nat.mod_lt _ (by omega)⟩
  let r : Fin 2 := ⟨t%2,Nat.mod_lt _ (by decide)⟩
  have hrepr : pairedBlockIndex q i r=(⟨t,by omega⟩ : Fin (A*(B*2))) := by
    apply Fin.ext
    change (t%2+2*(p%B))+(B*2)*(p/B)=t
    have h₀ := Nat.mod_add_div t 2
    have h₁ := Nat.mod_add_div p B
    dsimp [p] at *
    nlinarith
  have hv := congrArg Fin.val hrepr
  change (r.val+2*i.val)+(B*2)*q.val=t at hv
  have hr : r.val=0 ∨ r.val=1 := by have hh := r.isLt; omega
  rcases hr with hr | hr
  · have hr₀ : r=(0 : Fin 2) := Fin.ext hr
    have hnext : pairedBlockIndex q i (1 : Fin 2)=(⟨t+1,ht⟩ : Fin (A*(B*2))) := by
      apply Fin.ext
      change (1+2*i.val)+(B*2)*q.val=t+1
      omega
    rw [← hrepr,hr₀,← hnext]
    exact hpair q i
  · have hr₁ : r=(1 : Fin 2) := Fin.ext hr
    rcases CyclicVoltage.successor_quotient_remainder p B (by omega) with
      ⟨hinside,hdiv,hrem⟩ | ⟨hlast,hdiv,hrem⟩
    · let i' : Fin B := ⟨i.val+1,hinside⟩
      have hnext : pairedBlockIndex q i' (0 : Fin 2)=(⟨t+1,ht⟩ : Fin (A*(B*2))) := by
        apply Fin.ext
        change (0+2*(i.val+1))+(B*2)*q.val=t+1
        omega
      rw [← hrepr,hr₁,← hnext]
      exact hphase q i.val hinside
    · have hi : i=(⟨B-1,by omega⟩ : Fin B) := by
        apply Fin.ext
        change p%B=B-1
        omega
      have hpnext : (t+1)/2=p+1 := by
        have hh := Nat.mod_add_div t 2
        change t%2=1 at hr
        dsimp [p]
        omega
      have hpn : p+1<A*B := by
        rw [← hpnext]
        exact CyclicVoltage.quotient_lt_of_index_lt (t+1) (A*B) 2 (by decide) (by rw [← htot]; exact ht)
      have hq : q.val+1<A := by
        have hh := CyclicVoltage.quotient_lt_of_index_lt (p+1) A B (by omega) hpn
        change p/B+1<A
        omega
      let q' : Fin A := ⟨q.val+1,hq⟩
      let izero : Fin B := ⟨0,by omega⟩
      have hnext : pairedBlockIndex q' izero (0 : Fin 2)=(⟨t+1,ht⟩ : Fin (A*(B*2))) := by
        apply Fin.ext
        change (0+2*0)+(B*2)*(q.val+1)=t+1
        have hiv : i.val+1=B := hlast
        nlinarith
      rw [← hrepr,hr₁,hi,← hnext]
      exact hblock q.val hq

#print axioms pairedBlock_consecutive
end GillibertFairTraversal
