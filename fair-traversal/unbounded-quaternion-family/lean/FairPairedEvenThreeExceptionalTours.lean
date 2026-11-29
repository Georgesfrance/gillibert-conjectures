import FairPairedSplitBaseCanonicalRoute
import FairPairedUniformVoltage
import FairPairedRotatedWordCounts

namespace GillibertFairTraversal.PairedPrimeRouting.EvenThreeExceptional
open PairedPhysicalLift CyclicLift QuaternionRoute QuaternionMixedRoute UniformVoltage
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

def word (i : Fin 3) : String :=
  if i=0 then "012101012121010121210101010101212101012121010121"
  else if i=1 then "012121012021012121012021212021212021212021212021"
  else E

def pos (w : Fin 3) (i : Fin 48) : Fin 48 :=
  Fin.ofNat 48 (code 2 (((digits (word w)).take i.val).foldl (step 2 1 false) origin))
def base (w : Fin 3) (i : Fin 48) := decode48 (pos w i)

theorem base_facts (w : Fin 3) :
    base w 0=decode48 0 ∧ (∀ i k,base w i=base w k → i=k) ∧
    (∀ z,∃ i,base w i=z) ∧ ∀ i,
      physicalStep 2 1 (by decide) false (base w i) (letter48 (word w) i)=base w (next48 i) := by
  have cert : ∀ w : Fin 3,pos w 0=0 ∧
      (∀ i k,pos w i=pos w k → i=k) ∧ (∀ z,∃ i,pos w i=z) ∧
      ∀ i,physicalStep 2 1 (by decide) false (decode48 (pos w i)) (letter48 (word w) i)=
        decode48 (pos w (next48 i)) := by decide
  obtain ⟨h0,hi,hs,he⟩ := cert w
  refine ⟨congrArg decode48 h0,?_,?_,he⟩
  · intro i k h
    exact hi i k (by simpa only [base,encode_decode48] using congrArg encode48 h)
  · intro z
    obtain ⟨i,h⟩ := hs (encode48 z)
    exact ⟨i,(congrArg decode48 h).trans (decode_encode48 z)⟩

def baseCount (w : Fin 3) (c : Fin 3) :=
  (if w=0 then [14,24,10] else if w=1 then [10,18,20] else [14,18,16])[c.val]!

theorem rotated_counts : ∀ w b a c,(rotatedLabels (word w) b a).count c=baseCount w c := by
  intro w b a c
  rw [rotatedLabels_count]
  have h : ∀ w c,((List.finRange 48).map (letter48 (word w))).count c=baseCount w c := by decide
  exact h w c
theorem valid_digits : ∀ w : Fin 3,(digits (word w)).all (· < 3)=true := by decide
theorem letters : ∀ w : Fin 3,List.ofFn (fun i => (letter48 (word w) i).val)=digits (word w) := by decide
theorem traces : ∀ w : Fin 3,(digits (word w)).foldl (traceStep true) traceOrigin=
    if w=0 then ⟨0,24,10,5,false⟩ else if w=1 then ⟨0,18,20,10,false⟩ else ⟨0,18,16,8,false⟩ := by decide

theorem physical_returns (m j : Nat) (hm : 0<m) (even : m%2=0) (w : Fin 3) :
    (digits (word w)).foldl (step (2*m) j true) origin=
      (0,(6*(if w=0 then 4+5*j+5*(m/2) else if w=1 then 3+10*j+5*m else 3+8*j+4*m))%(6*m),false) := by
  have h := trace_fold_decodes m j hm true (digits (word w))
    (fun c hc => of_decide_eq_true (List.all_eq_true.mp (valid_digits w) c hc)) traceOrigin
  rw [traces] at h
  have start : UniformVoltage.decode m (expand m j traceOrigin)=origin := by
    simp [UniformVoltage.decode,expand,traceOrigin,origin]
  rw [start] at h
  rw [←h]
  have reduceHeight (z : Int) (n : Nat) (e : z=(n:Int)) :
      (z%(6*m:Int)).toNat=n%(6*m) := by
    rw [e]
    exact congrArg Int.toNat (Int.natCast_emod n (6*m)).symm
  have em : 2*(m/2)=m := by omega
  by_cases a : w=0 <;> by_cases b : w=1 <;>
    simp only [a,b,show (1:Fin 3)≠0 by decide,show (0:Fin 3)≠1 by decide,
      if_true,if_false,expand,UniformVoltage.decode] <;>
    first | rfl | congr 2 <;> apply reduceHeight <;> simp only [Int.natCast_mul,Int.natCast_add] <;> omega

def positivePort (r : Fin 2) : Fin 48 := if r=0 then 0 else 10
def positiveBack (_ : Fin 2) := false
def positiveJoin (_ : Fin 2) : Fin 3 := 0

def negativeOwner (w : Bool) (r : Fin 3) : Fin 3 :=
  if w then r else if r=0 then 0 else if r=1 then 2 else 1
def negativePort (w : Bool) (r : Fin 3) : Fin 48 :=
  if w then (if r=0 then 0 else if r=1 then 6 else 36)
  else (if r=0 then 3 else if r=1 then 19 else 37)
def negativeBack (w : Bool) (r : Fin 3) : Bool := if w then decide (r≠1) else decide (r=1)
def negativeJoin (_ : Bool) (r : Fin 3) : Fin 3 := if r=0 then 2 else 0
def negativeWord (w : Bool) : Fin 3 := if w then 1 else 2

theorem positive_chords : ∀ (k : Fin 2) (r : Fin 2) (hr : r.val+1<2),
    physicalStep 4 (2*k.val+1) (by decide) true
      (mixedQuotient (by decide) true (2*k.val+1) (base 0) (word 0) id positiveBack
        (r,intTranslate 48 (by decide) (-1) (startIndex positiveBack positivePort r)))
      (positiveJoin r)=
      mixedQuotient (by decide) true (2*k.val+1) (base 0) (word 0) id positiveBack
        (⟨r.val+1,hr⟩,startIndex positiveBack positivePort ⟨r.val+1,hr⟩) := by decide

theorem negative_chords : ∀ (w : Bool) (r : Fin 3) (hr : r.val+1<3),
    physicalStep 6 3 (by decide) false
      (mixedQuotient (by decide) false 3 (base (negativeWord w)) (word (negativeWord w))
        (negativeOwner w) (negativeBack w)
        (r,intTranslate 48 (by decide) (-1) (startIndex (negativeBack w) (negativePort w) r)))
      (negativeJoin w r)=
      mixedQuotient (by decide) false 3 (base (negativeWord w)) (word (negativeWord w))
        (negativeOwner w) (negativeBack w)
        (⟨r.val+1,hr⟩,startIndex (negativeBack w) (negativePort w) ⟨r.val+1,hr⟩) := by decide

theorem positive_counts :
    (∀ c : Fin 3,cutSum (by decide : 0<2) (orientedLabel (word 0) positiveBack)
      (startIndex positiveBack positivePort) 2 c=(if c=1 then 2 else 0)) ∧
    (∀ c : Fin 3,joinSum positiveJoin 1 c=(if c=0 then 1 else 0)) := by decide

theorem negative_counts : ∀ w : Bool,
    (∀ c : Fin 3,cutSum (by decide : 0<3) (orientedLabel (word (negativeWord w)) (negativeBack w))
      (startIndex (negativeBack w) (negativePort w)) 3 c=1) ∧
    (∀ c : Fin 3,joinSum (negativeJoin w) 2 c=(if c=1 then 0 else 1)) ∧
    (∀ r s,negativeOwner w r=negativeOwner w s → r=s) ∧ (∀ s,∃ r,negativeOwner w r=s) := by decide

#print axioms base_facts
#print axioms rotated_counts
#print axioms physical_returns
#print axioms positive_chords
#print axioms negative_chords
#print axioms positive_counts
#print axioms negative_counts
end GillibertFairTraversal.PairedPrimeRouting.EvenThreeExceptional
