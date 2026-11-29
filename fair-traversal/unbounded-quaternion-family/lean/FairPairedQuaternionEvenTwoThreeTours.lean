import FairPairedQuaternionTwoThreeTransfer

namespace GillibertFairTraversal.QuaternionEvenTwoThreeTours
open PairedPrimeRouting PairedPhysicalLift CyclicLift QuaternionPrimitive
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

def word (i : Fin 2) :=
  if i=0 then "010101012102010102010102012121020101020101020121"
  else "010120212120212120210121212121012021212021212021"

private def pos (i : Fin 2) (k : Fin 48) := Fin.ofNat 48
  (code 2 (((digits (word i)).take k.val).foldl (step 2 0 false) origin))

theorem chart (i : Fin 2) : ChartFor 0 (word i) := by
  have cert : ∀ b : Fin 2, pos b 0=0 ∧ (∀ i j,pos b i=pos b j → i=j) ∧
      (∀ z,∃ i,pos b i=z) ∧ ∀ i,physicalStep 2 0 (by decide) false
      (decode48 (pos b i)) (letter48 (word b) i)=decode48 (pos b (next48 i)) := by decide
  obtain ⟨h0,hi,hs,he⟩ := cert i
  refine ⟨fun k => decode48 (pos i k),congrArg decode48 h0,?_,?_,he⟩
  · intro a b h
    apply hi
    simpa only [encode_decode48] using congrArg encode48 h
  · intro z
    obtain ⟨k,h⟩ := hs (encode48 z)
    exact ⟨k,(congrArg decode48 h).trans (decode_encode48 z)⟩

def A (i : Fin 2) := if i=0 then 20 else 10
def B (_ : Fin 2) := 18
def Cnt (i : Fin 2) := if i=0 then 10 else 20

theorem small_return (j : Nat) (heven : j%2=0) (hthree : j%3≠0) (i : Fin 2) :
    let v := (digits (word i)).foldl (step 12 (j%12) false) origin
    v.1=0 ∧ v.2.2=false ∧ (v.2.1=6 ∨ v.2.1=30) := by
  have cert : ∀ (i : Fin 2) (k : Fin 12),k.val%2=0 → k.val%3≠0 →
      let v := (digits (word i)).foldl (step 12 k.val false) origin
      v.1=0 ∧ v.2.2=false ∧ (v.2.1=6 ∨ v.2.1=30) := by decide
  exact cert i ⟨j%12,Nat.mod_lt _ (by decide)⟩
    (by change (j%12)%2=0; omega) (by change (j%12)%3≠0; omega)

theorem lifted_seeds (r s j : Nat) (heven : j%2=0) (hthree : j%3≠0) (i : Fin 2) :
    let m := QuaternionTwoThree.size r s
    QuaternionPrimitive.SeedProfile m j (QuaternionTwoThree.size_pos r s) (QuaternionPrimitive.openWord m (word i))
      (A i*m) (B i*m-1) (Cnt i*m) := by
  have ch : ChartFor (j%2) (word i) := by rw [heven]; exact chart i
  have letters : ∀ i : Fin 2,List.ofFn (fun k => (letter48 (word i) k).val)=digits (word i) := by decide
  have counts : ∀ i : Fin 2,profile (RowWord 1 (word i))=[A i,B i,Cnt i] := by decide
  have cut : ∀ i : Fin 2,(letter48 (word i) 47).val=1 := by decide
  exact QuaternionTwoThree.seed_of_small_return r s j (word i) _ _ _ ch (letters i) (counts i) (cut i)
    (small_return j heven hthree i)

#print axioms chart
#print axioms small_return
#print axioms lifted_seeds
end GillibertFairTraversal.QuaternionEvenTwoThreeTours
