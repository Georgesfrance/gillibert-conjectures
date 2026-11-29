import FairPairedQuaternionConstantTours
import FairPairedCanonicalComponentProjection

namespace GillibertFairTraversal.PairedPhysicalLift.QuaternionThree
open PairedPrimeRouting CyclicLift
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

abbrev tour := QuaternionConstantTours.word 1
def base (i : Fin 48) : Physical 2 := decode48 (Fin.ofNat 48
  (code 2 (((digits tour).take i.val).foldl (step 2 0 true) origin)))

theorem base_facts : base 0=decode48 0 ∧ (∀ i j,base i=base j → i=j) ∧
    (∀ z,∃ i,base i=z) ∧ ∀ i,physicalStep 2 0 (by decide) true (base i)
      (letter48 tour i)=base (next48 i) := by
  have cert : base 0=decode48 0 ∧ (∀ i j,base i=base j → i=j) ∧
      (∀ z : Fin 48,∃ i,base i=decode48 z) ∧ ∀ i,physicalStep 2 0 (by decide) true (base i)
        (letter48 tour i)=base (next48 i) := by decide
  exact ⟨cert.1,cert.2.1,fun z => by simpa only [decode_encode48] using cert.2.2.1 (encode48 z),cert.2.2.2⟩

def quotient (k : Fin 3) (x : Fin 3 × Fin 48) : Physical 6 :=
  physicalPrefix 6 (2*k.val) (by decide) true (by decide : 0<48) (letter48 tour)
    (assemble (base 0) x.1) x.2.val

theorem quotient_eq (k : Fin 3) (x : Fin 3 × Fin 48) :
    quotient k x=quotientComponentChart (by decide : 0<3) (by decide : 0<48)
      (2*k.val) true base (letter48 tour) x := by
  have hs : ∀ i,physicalStep 2 ((2*k.val)%2) (by decide) true (base i) (letter48 tour i)=
      base (fmod 48 (i.val+1) (by decide)) := by
    rw [Nat.mul_mod_right]
    exact fun i => (base_facts.2.2.2 i).trans (congrArg base (Fin.ext rfl))
  have h := quotientComponentChart_as_prefix (by decide : 0<3) (by decide : 0<48)
    (2*k.val) true true (by decide) base (letter48 tour) hs x.1 x.2
  rw [show 2*k.val%6=2*k.val by have := k.isLt; omega] at h
  change physicalPrefix 6 (2*k.val) (by decide) true (by decide : 0<48) (letter48 tour)
      (assemble (base ⟨0,by decide⟩) x.1) x.2.val =
    quotientComponentChart (by decide : 0<3) (by decide : 0<48) (2*k.val) true base (letter48 tour) (x.1,x.2)
  exact h.symm

def owner (k r : Fin 3) : Fin 3 :=
  if k=0 then r else if r=0 then 0 else if r=1 then 2 else 1
def port (k r : Fin 3) : Fin 48 :=
  Fin.ofNat 48 (if k=0 then [10,20,24][r.val]! else if k=1 then [2,10,34][r.val]! else [9,45,31][r.val]!)
def backward (k r : Fin 3) : Bool := k != 2 && r != 1
def orient {n : Nat} (b : Bool) (s : Fin n) := if b then s.rev else s
def qv (k : Fin 3) (x : Fin 3 × Fin 48) := quotient k (owner k x.1,orient (backward k x.1) x.2)
def entryIndex (k r : Fin 3) := orient (backward k r) (port k r)
def entry (k r : Fin 3) := qv k (r,entryIndex k r)
def exit (k r : Fin 3) := qv k (r,intTranslate 48 (by decide) (-1) (entryIndex k r))
def bridge (k r : Fin 3) : Fin 3 := if k=2 then (if r=0 then 2 else 0) else (if r=0 then 0 else 2)
def cycleLetter (k r : Fin 3) (i : Fin 48) :=
  letter48 tour (if backward k r then (next48 i).rev else i)

theorem owner_permutation (k : Fin 3) :
    (∀ r s,owner k r=owner k s → r=s) ∧ (∀ s,∃ r,owner k r=s) := by
  have cert : ∀ k : Fin 3,(∀ r s,owner k r=owner k s → r=s) ∧ (∀ s,∃ r,owner k r=s) := by decide
  exact cert k

theorem orient_involutive {n : Nat} (b : Bool) (s : Fin n) : orient b (orient b s)=s := by
  cases b <;> simp [orient]

theorem qv_injective (k : Fin 3) : ∀ x y,qv k x=qv k y → x=y := by
  intro x y h
  change quotient k _=quotient k _ at h
  rw [quotient_eq,quotient_eq] at h
  have hh := quotientComponentChart_injective (by decide : 0<3) (by decide : 0<48)
    (2*k.val) true base (letter48 tour) base_facts.2.1 _ _ h
  have hr := (owner_permutation k).1 _ _ (congrArg Prod.fst hh)
  obtain ⟨r,s⟩ := x
  obtain ⟨r',s'⟩ := y
  dsimp only at hr
  subst r'
  have hs := congrArg Prod.snd hh
  have eqs := (orient_involutive (backward k r) s).symm.trans
    ((congrArg (orient (backward k r)) hs).trans (orient_involutive (backward k r) s'))
  exact congrArg (fun t : Fin 48 => (r,t)) eqs

theorem quotient_joins : ∀ (k r : Fin 3) (hr : r.val+1<3),
    physicalStep 6 (2*k.val) (by decide) true (exit k r) (bridge k r)=entry k ⟨r.val+1,hr⟩ := by decide

theorem quotient_cuts (k r : Fin 3) (s : Fin 48) (h : qv k (r,s)=entry k r) :
    qv k (r,intTranslate 48 (by decide) (-1) s)=exit k r := by
  have hh : s=entryIndex k r := congrArg Prod.snd (qv_injective k _ _ h)
  rw [hh]
  rfl

#print axioms base_facts
#print axioms owner_permutation
#print axioms qv_injective
#print axioms quotient_joins
end GillibertFairTraversal.PairedPhysicalLift.QuaternionThree
