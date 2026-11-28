import FairCyclicTwoChoiceMacroEdges
import FairCyclicVoltageEnumerationEdges
import FairCyclicVoltageIndexStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! SOURCE ONLY. The HIGH constructs its actual order and actual walk.
No vertex transitivity, path, partition or profile is supplied. -/
namespace GillibertFairTraversal.CyclicTwoChoice
open SimpleGraph CyclicVoltage

def macroIndex {c mu : ℕ} (q : Fin mu) (i : Fin c) (r : Fin 2) : Fin (mu*(c*2)) :=
  finProdFinEquiv (q,finProdFinEquiv (i,r))

theorem macroVertexOrder_consecutive (c mu : ℕ) [NeZero c] (hc : 3 ≤ c)
    (alpha beta : ZMod c → ZMod mu) (choice : ZMod c → Bool) (branch : ZMod c)
    (e : Fin mu ≃ ZMod mu) (he : BaseSteps alpha beta choice branch e)
    (t : ℕ) (ht : t+1<mu*(c*2)) :
    (graph c mu alpha beta).Adj
      (macroVertexOrder c mu alpha beta choice branch e ⟨t,by omega⟩)
      (macroVertexOrder c mu alpha beta choice branch e ⟨t+1,ht⟩) := by
  have htot : mu*(c*2)=(mu*c)*2 := by ring
  let p := t/2
  have hp : p<mu*c := quotient_lt_of_index_lt t (mu*c) 2 (by decide)
    (by rw [← htot]; omega)
  let q : Fin mu := ⟨p/c,quotient_lt_of_index_lt p mu c (by omega) hp⟩
  let i : Fin c := ⟨p%c,Nat.mod_lt _ (by omega)⟩
  let r : Fin 2 := ⟨t%2,Nat.mod_lt _ (by decide)⟩
  have hrepr : macroIndex q i r=(⟨t,by omega⟩ : Fin (mu*(c*2))) := by
    apply Fin.ext
    change (t%2+2*(p%c))+(c*2)*(p/c)=t
    have h₀ := Nat.mod_add_div t 2
    have h₁ := Nat.mod_add_div p c
    dsimp [p] at *
    nlinarith
  have hv := congrArg Fin.val hrepr
  change (r.val+2*i.val)+(c*2)*q.val=t at hv
  have hr : r.val=0 ∨ r.val=1 := by have hh := r.isLt; omega
  rcases hr with hr | hr
  · have hr₀ : r=(0 : Fin 2) := Fin.ext hr
    have hnext : macroIndex q i (1 : Fin 2)=(⟨t+1,ht⟩ : Fin (mu*(c*2))) := by
      apply Fin.ext
      change (1+2*i.val)+(c*2)*q.val=t+1
      omega
    rw [← hrepr,hr₀,← hnext]
    exact macro_matching_edge c mu alpha beta choice branch e q i
  · have hr₁ : r=(1 : Fin 2) := Fin.ext hr
    rcases successor_quotient_remainder p c (by omega) with
      ⟨hinside,hdiv,hrem⟩ | ⟨hlast,hdiv,hrem⟩
    · let i' : Fin c := ⟨i.val+1,hinside⟩
      have hnext : macroIndex q i' (0 : Fin 2)=(⟨t+1,ht⟩ : Fin (mu*(c*2))) := by
        apply Fin.ext
        change (0+2*(i.val+1))+(c*2)*q.val=t+1
        omega
      rw [← hrepr,hr₁,← hnext]
      exact macro_fixed_edge c mu alpha beta choice branch e q i.val hinside
    · have hi : i=(⟨c-1,by omega⟩ : Fin c) := by
        apply Fin.ext
        change p%c=c-1
        omega
      have hpnext : (t+1)/2=p+1 := by
        have hh := Nat.mod_add_div t 2
        change t%2=1 at hr
        dsimp [p]
        omega
      have hpn : p+1<mu*c := by
        rw [← hpnext]
        exact quotient_lt_of_index_lt (t+1) (mu*c) 2 (by decide) (by rw [← htot]; exact ht)
      have hq : q.val+1<mu := by
        have hh := quotient_lt_of_index_lt (p+1) mu c (by omega) hpn
        change p/c+1<mu
        omega
      let q' : Fin mu := ⟨q.val+1,hq⟩
      let izero : Fin c := ⟨0,by omega⟩
      have hnext : macroIndex q' izero (0 : Fin 2)=(⟨t+1,ht⟩ : Fin (mu*(c*2))) := by
        apply Fin.ext
        change (0+2*0)+(c*2)*(q.val+1)=t+1
        have hiv : i.val+1=c := hlast
        nlinarith
      rw [← hrepr,hr₁,hi,← hnext]
      exact macro_branch_edge c mu alpha beta choice branch e he q.val hq

noncomputable def openMacroWalk (c mu : ℕ) [NeZero c] (hc : 3 ≤ c) (hmu : 2 ≤ mu)
    (alpha beta : ZMod c → ZMod mu) (choice : ZMod c → Bool) (branch : ZMod c)
    (e : Fin mu ≃ ZMod mu) (he : BaseSteps alpha beta choice branch e) :
    Σ a : Vertex c mu,Σ b : Vertex c mu,(graph c mu alpha beta).Walk a b :=
  enumerationWalk (graph c mu alpha beta)
    (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by decide)) : 0<mu*(c*2))
    (macroVertexOrder c mu alpha beta choice branch e)
    (macroVertexOrder_consecutive c mu hc alpha beta choice branch e he)

theorem openMacroWalk_isHamiltonian (c mu : ℕ) [NeZero c] (hc : 3 ≤ c) (hmu : 2 ≤ mu)
    (alpha beta : ZMod c → ZMod mu) (choice : ZMod c → Bool) (branch : ZMod c)
    (e : Fin mu ≃ ZMod mu) (he : BaseSteps alpha beta choice branch e) :
    (openMacroWalk c mu hc hmu alpha beta choice branch e he).2.2.IsHamiltonian :=
  enumerationWalk_isHamiltonian _ _ _ _

theorem openMacroWalk_contains_matching (c mu : ℕ) [NeZero c] (hc : 3 ≤ c) (hmu : 2 ≤ mu)
    (alpha beta : ZMod c → ZMod mu) (choice : ZMod c → Bool) (branch : ZMod c)
    (e : Fin mu ≃ ZMod mu) (he : BaseSteps alpha beta choice branch e)
    (j : ZMod c) (x : ZMod mu) :
    s(rightPort (j-1) x,leftPort j x)∈
      (openMacroWalk c mu hc hmu alpha beta choice branch e he).2.2.edges := by
  let i : Fin c := (ZMod.finEquiv c).symm (j-branch-1)
  have hi : blockAt branch i.val=j := by
    have hh := (ZMod.finEquiv c).apply_symm_apply (j-branch-1)
    rw [residue_fin_eq_natCast] at hh
    dsimp [blockAt]
    rw [show (i.val : ZMod c)=j-branch-1 from hh]
    abel
  let q : Fin mu := e.symm (x-macroPrefix alpha beta choice branch i.val)
  have hx : e q+macroPrefix alpha beta choice branch i.val=x := by
    simp [q]
  let k₀ := macroIndex q i (0 : Fin 2)
  let k₁ := macroIndex q i (1 : Fin 2)
  have hk : k₀.val+1=k₁.val := by
    dsimp [k₀,k₁,macroIndex,finProdFinEquiv]
    ring
  apply (enumerationWalk_mk_mem_edges_iff (graph c mu alpha beta) _ _ _ _ _).mpr
  refine ⟨k₀.val,by rw [hk]; exact k₁.isLt,?_⟩
  have h₀ : (⟨k₀.val,by omega⟩ : Fin (mu*(c*2)))=k₀ := Fin.ext rfl
  have h₁ : (⟨k₀.val+1,by rw [hk]; exact k₁.isLt⟩ : Fin (mu*(c*2)))=k₁ := Fin.ext hk
  rw [h₀,h₁]
  change s(macroVertexOrder c mu alpha beta choice branch e (macroIndex q i 0),
    macroVertexOrder c mu alpha beta choice branch e (macroIndex q i 1))=_
  dsimp only [macroIndex]
  rw [macroVertexOrder_even,macroVertexOrder_odd,hx,hi]
  have hb : branch+(i.val : ZMod c)=j-1 := by
    have hh := hi
    unfold blockAt at hh
    calc
      branch+(i.val : ZMod c)=(branch+1+(i.val : ZMod c))-1 := by abel
      _ = j-1 := congrArg (fun z : ZMod c => z-1) hh
  rw [hb]

theorem exists_actual_all_matching_high (c mu : ℕ) (hc : 3 ≤ c) (hmu : 2 ≤ mu)
    (alpha beta : ZMod c → ZMod mu) (choice : ZMod c → Bool) (branch : ZMod c)
    (hunit : IsUnit (beta branch-alpha branch)) :
    ∃ (a b : Vertex c mu),∃ P : (graph c mu alpha beta).Walk a b,
      P.IsHamiltonian ∧ ∀ j x,s(rightPort (j-1) x,leftPort j x)∈P.edges := by
  letI : NeZero c := ⟨by omega⟩
  obtain ⟨e,he⟩ := exists_macro_base_order c mu hmu alpha beta choice branch hunit
  exact ⟨_,_,(openMacroWalk c mu hc hmu alpha beta choice branch e he).2.2,
    openMacroWalk_isHamiltonian c mu hc hmu alpha beta choice branch e he,
    openMacroWalk_contains_matching c mu hc hmu alpha beta choice branch e he⟩

#print axioms macroVertexOrder_consecutive
#print axioms openMacroWalk_isHamiltonian
#print axioms openMacroWalk_contains_matching
#print axioms exists_actual_all_matching_high
end GillibertFairTraversal.CyclicTwoChoice
