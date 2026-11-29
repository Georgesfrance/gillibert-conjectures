import FairPairedQuaternionLargePrimeChoice
import FairPairedQuaternionSplitBaseSeeds
import FairPairedQuaternionPrimePowers

namespace GillibertFairTraversal.QuaternionLargePrime
open PairedPrimeRouting PairedPhysicalLift CyclicLift QuaternionPrimitive UniformVoltage
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

def size (p r s : Nat) := 2^(r+2)*p^(s+1)
theorem size_pos (p r s : Nat) (hp : 0<p) : 0<size p r s :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos hp)
theorem size_eq (p r s : Nat) : size p r s=4*p*(2^r*p^s) := by
  simp only [size,Nat.pow_succ]; grind

private def order (i : Fin 9) : Nat := [0x2caa689d44d24503ce34c5d6566964beeb6caea6588e28607de75c6da2481c61440c2040,
  0x2e89d44d24628d03ecad866aa4a25a6c81cc5dc75656695e7e4beeb4e3461440e0842040,
  0x2caa689d45669647de7565dc6da2481cc346144beeb4e3ecaea6588d04628600c20524c0,
  0x2caa689e65544d24628607de964beeb6caea6588d03ce34c5d675c6da2481c61440c2040,
  0x2e89d44d24628607e4beeb4e34c5d656695e75c6da6588d03ecaeaa4a2481c61440c2040,
  0x2caa689d456695e7565dc6da2481cc34616eb4e3ecaea6588d04628607e4bc40c20524c0,
  0x2caa689e65544d24628607e495e7565dc6c825a66aad88d03ecb4e34c1c616ebc40c2040,
  0x2caa689e65544d24503ecb4e3461cc5d675c6c825a66aad88e28607de964bee1440c2040,
  0x2e8a4a25a66aad88d03ecb4e34c5d65669d44d24628607e495e75c6c81c616ebc40c2040][i.val]!
private def pos (i : Fin 9) (k : Fin 48) := Fin.ofNat 48 (((order i) >>> (6*k.val))%64)
private def checkChart (i : Fin 9) : Prop := pos i 0=0 ∧
    (∀ a b,pos i a=pos i b → a=b) ∧ (∀ z,∃ a,pos i a=z) ∧
    ∀ k,physicalStep 2 1 (by decide) false (decode48 (pos i k)) (letter48 (word i) k)=decode48 (pos i (next48 k))
private instance (i : Fin 9) : Decidable (checkChart i) := by unfold checkChart; infer_instance
private theorem check0 : checkChart 0 := by decide
private theorem check1 : checkChart 1 := by decide
private theorem check2 : checkChart 2 := by decide
private theorem check3 : checkChart 3 := by decide
private theorem check4 : checkChart 4 := by decide
private theorem check5 : checkChart 5 := by decide
private theorem check6 : checkChart 6 := by decide
private theorem check7 : checkChart 7 := by decide
private theorem check8 : checkChart 8 := by decide

theorem chart (i : Fin 9) : ChartFor 1 (word i) := by
  have cert : checkChart i := by
    have cs := (by decide : ∀ k : Fin 9,k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8) i
    rcases cs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check0
    · exact check1
    · exact check2
    · exact check3
    · exact check4
    · exact check5
    · exact check6
    · exact check7
    · exact check8
  obtain ⟨h0,hi,hs,he⟩ := cert
  refine ⟨fun k => decode48 (pos i k),congrArg decode48 h0,?_,?_,he⟩
  · intro a b h
    apply hi
    simpa only [encode_decode48] using congrArg encode48 h
  · intro z
    obtain ⟨k,h⟩ := hs (encode48 z)
    exact ⟨k,(congrArg decode48 h).trans (decode_encode48 z)⟩

theorem dataFacts : ∀ i : Fin 9,
    List.ofFn (fun k => (letter48 (word i) k).val)=digits (word i) ∧
    profile (RowWord 1 (word i))=[colourCount i 0,colourCount i 1,colourCount i 2] ∧
    (letter48 (word i) 47).val=1 ∧ (digits (word i)).all (· <3)=true ∧
    (digits (word i)).foldl (traceStep true) traceOrigin=⟨0,3*A i,B i,halfTurn i,false⟩ := by decide

#print axioms chart
#print axioms dataFacts
end GillibertFairTraversal.QuaternionLargePrime