import FairPairedQuaternionFamilyCore
import FairPairedQuaternionSplitBaseSeeds
import FairPairedQuaternionPrimePowers

namespace GillibertFairTraversal.QuaternionOddPairTours
open PairedPrimeRouting PairedPhysicalLift CyclicLift QuaternionPrimitive UniformVoltage
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

def word (i : Fin 9) := ["010102120202101021201210102012101021212010121021",
  "010201210102102021010202120120102010201021021201",
  "010212012121020212021212012020210212012102102021",
  "010101010120102101010101012010210101010101201021",
  "010201021021020210102021201012102010201021021201",
  "012021202120120102121202120120120201212020102121",
  "010101010201012120101012010120202101020101210201",
  "010201021021020210102021201012102010201021021201",
  "020202012120212102021212102120121212020121202121"][i.val]!
def phase (i : Fin 9) : Nat := if i.val<3 then 0 else 1
def counts (i : Fin 9) (c : Fin 3) := ([[16,18,14],[19,15,14],[14,15,19],[21,21,6],[19,15,14],[14,15,19],[20,18,10],[19,15,14],[12,15,21]] : List (List Nat))[i.val]![c.val]!
def A (i : Fin 9) : Int := ([-2,1,1,5,-1,1,4,-1,1] : List Int)[i.val]!
def B (i : Fin 9) : Int := ([0,0,-3,6,0,3,2,0,-1] : List Int)[i.val]!
def twist (i : Fin 9) : Int := ([8,7,9,3,7,8,6,7,10] : List Int)[i.val]!
def ChartFor (j : Nat) (w : String) := ∃ base : Fin 48 → Physical 2,
  base 0=decode48 0 ∧ (∀ i k,base i=base k → i=k) ∧ (∀ v,∃ i,base i=v) ∧
    ∀ i,physicalStep 2 j (by decide) true (base i) (letter48 w i)=base (next48 i)
private def order (i : Fin 9) : Nat := [0x2e8a6a7e08628d03ecad865a6dc4524c61c824abe495e7565cc34e9e6554b6e1440c2040,
  0x2cabe46588d04524c61c825a6dc756554b6e144a689e695e7eaaec3ce34c5e28600c2040,
  0x2e8a441464d245c6da24abeeb545669ce34c1c88625d675e9646588d03ecaea7e00c2040,
  0x2eebe49588e28607de75c6da66aaecb4e34c5d65544d24503e69e8a4a2481c61440c2040,
  0x2caa6a6588d65cc3461c82608624524d456cade7e49669e8144beeb4e3d075c6da0c2040,
  0x2eeb4e3d04628d656caea6589669d44d21c86da0c4be47de75c5cc346168a4a260842040,
  0x2caa689d44d245075c6da66aade7e4beeb6c5565cc34e3e69588e28602481c61440c2040,
  0x2caa6a6588d65cc3461c82608624524d456cade7e49669e8144beeb4e3d075c6da0c2040,
  0x2eeb4e3e69588e245075eaec5565dc6c824aa6a65a0c28607e4bc41689d44d21c634c040][i.val]!
private def pos (i : Fin 9) (k : Fin 48) := Fin.ofNat 48 (((order i) >>> (6*k.val))%64)
private def checkChart (i : Fin 9) : Prop := pos i 0=0 ∧
    (∀ a b,pos i a=pos i b → a=b) ∧ (∀ z,∃ a,pos i a=z) ∧
    ∀ k,physicalStep 2 (phase i) (by decide) true (decode48 (pos i k)) (letter48 (word i) k)=decode48 (pos i (next48 k))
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
theorem chart (i : Fin 9) : ChartFor (phase i) (word i) := by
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
    profile (RowWord 1 (word i))=[counts i 0,counts i 1,counts i 2] ∧
    (letter48 (word i) 47).val=1 ∧ (digits (word i)).all (· <3)=true ∧
    (digits (word i)).foldl (traceStep true) traceOrigin=⟨0,3*A i,B i,twist i,false⟩ := by decide

#print axioms chart
#print axioms dataFacts
end GillibertFairTraversal.QuaternionOddPairTours
