import FairPairedQuaternionFamilyCore
import FairPairedQuaternionSplitBaseSeeds
import FairPairedQuaternionPrimePowers

namespace GillibertFairTraversal.QuaternionThreeFactorCharts
open PairedPrimeRouting PairedPhysicalLift CyclicLift QuaternionPrimitive UniformVoltage
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

def word (i : Fin 22) := ["012120201212010212012121212121021201021210202121",
  "010202101021202020212010120201012102120102120121",
  "010101010120102120101202010121010202101021201021",
  "010201021021020210102021201012102010201021021201",
  "021201212121212102120121212121210212012121212121",
  "010212021202101212010201210210212101021212120121",
  "010102101212010201020121010212021012012010121201",
  "010212121021012120102020102121012021210120102121",
  "010212121021210202012120212101202121212121202121",
  "010102021010201012020202101020101202010101201021",
  "010101010120102101010101012010210101010101201021",
  "012021202120120102121202120120120201212020102121",
  "020202012120212102021212102120121212020121202121",
  "010101010201012120101012010120202101020101210201",
  "010102120202101021201210102012101021212010121021",
  "010201210102102021010202120120102010201021021201",
  "010212012121020212021212012020210212012102102021",
  "010202101021202020212010120201012102120102120121",
  "010121020201212101021012021201210120212021012121",
  "010102120121010121012010121010201210101212101021",
  "012021212012121012121021202121201202021212012121",
  "010101012010121010121021201021202101201020201021"][i.val]!
def phase (i : Fin 22) : Nat := if i.val<14 then 1 else 0
def counts (i : Fin 22) (c : Fin 3) := ([[11,18,19],[17,15,16],[19,18,11],[19,15,14],[6,21,21],[13,18,17],[17,18,13],[14,18,16],[10,18,20],[21,15,12],[21,21,6],[14,15,19],[12,15,21],[20,18,10],[16,18,14],[19,15,14],[14,15,19],[17,15,16],[14,18,16],[16,21,11],[10,18,20],[18,18,12]] : List (List Nat))[i.val]![c.val]!
def A (i : Fin 22) : Int := ([2,1,2,-1,5,0,0,2,4,-1,5,1,1,4,-2,1,1,1,4,-1,0,0] : List Int)[i.val]!
def B (i : Fin 22) : Int := ([3,0,3,0,9,-9,-9,10,10,-4,6,3,-1,2,0,0,-3,0,4,-1,2,8] : List Int)[i.val]!
def twist (i : Fin 22) : Int := ([11,9,7,7,10,9,7,8,10,7,3,8,10,6,8,7,9,9,8,5,10,6] : List Int)[i.val]!
def idx (g : Fin 10) (i : Fin 3) : Fin 22 := Fin.ofNat _ (([[0,1,2],[1,3,4],[1,5,6],[1,7,3],[1,8,9],[1,10,11],[1,12,13],[14,15,16],[17,18,19],[20,15,21]] : List (List Nat))[g.val]![i.val]!)
def ChartFor (j : Nat) (w : String) := ∃ base : Fin 48 → Physical 2,
  base 0=decode48 0 ∧ (∀ i k,base i=base k → i=k) ∧ (∀ v,∃ i,base i=v) ∧
    ∀ i,physicalStep 2 j (by decide) true (base i) (letter48 w i)=base (next48 i)
private def order (i : Fin 22) : Nat := [0x2eeb4e3e69e814634c5d68d8964bc40da66aa4a2607deaec5544d21c86dc750462842040,
  0x2eeb6c5568e286024aa689d44d245075c5cc34e3e695866aade7e4bc41461c86da0c2040,
  0x2eebe49588d65cc34eb6c5544d24628607deaea65a6dc7503e69e8a4a2481c61440c2040,
  0x2caa6a6588d65cc3461c82608624524d456cade7e49669e8144beeb4e3d075c6da0c2040,
  0x2eeb4e3461689d44d21c86da66aa4a2607e4bc40c28624503e69588d656cade75c5cc040,
  0x2eeb6c5568d89663ce34c5dc6c824aa689d44d21c6144be47e086245075eaea65a0c2040,
  0x2caa6a65a6dc7503ceb6ebe47deaec5544d24628602481c634c5d68d89669e81440c2040,
  0x2eeb4e3d04628607e4bc41689e69588d65cc3461d24d456cade75c6c824aa6a65a0c2040,
  0x2eeb4e3e69588d656cade7504628607e4bc41689d44d21c634c5dc6c824aa6a65a0c2040,
  0x2eebe49588e28607deaea65a6dc7504524d49e63ceb6c5565cc3461c824aa681440c2040,
  0x2eebe49588e28607de75c6da66aaecb4e34c5d65544d24503e69e8a4a2481c61440c2040,
  0x2eeb4e3d04628d656caea6589669d44d21c86da0c4be47de75c5cc346168a4a260842040,
  0x2eeb4e3e69588e245075eaec5565dc6c824aa6a65a0c28607e4bc41689d44d21c634c040,
  0x2caa689d44d245075c6da66aade7e4beeb6c5565cc34e3e69588e28602481c61440c2040,
  0x2e8a6a7e08628d03ecad865a6dc4524c61c824abe495e7565cc34e9e6554b6e1440c2040,
  0x2cabe46588d04524c61c825a6dc756554b6e144a689e695e7eaaec3ce34c5e28600c2040,
  0x2e8a441464d245c6da24abeeb545669ce34c1c88625d675e9646588d03ecaea7e00c2040,
  0x2e89e655675c6da24abeeb544d24508e25cc34e3ecad866495e7eaa441461c88600c2040,
  0x2e89ce34c5e28d03ecb544d245c6da24abee1461c88607de756566964658aeaa440c2040,
  0x2e8a6aaec3d08d865a6dc4524c61c824abe49669ce34c5e28607de756554b6e1440c2040,
  0x2e89ce34c1c88625d675c4524c616eb5456695e7e00c4a6aaec3d08d8664bca25a6c2040,
  0x2e8a6aad86649669ce34c5e28d03ecb6ebca25a6dc4524d455675e7e08481c61440c2040][i.val]!
private def pos (i : Fin 22) (k : Fin 48) := Fin.ofNat 48 (((order i) >>> (6*k.val))%64)
private def checkChart (i : Fin 22) : Prop := pos i 0=0 ∧
    (∀ a b,pos i a=pos i b → a=b) ∧ (∀ z,∃ a,pos i a=z) ∧
    ∀ k,physicalStep 2 (phase i) (by decide) true (decode48 (pos i k)) (letter48 (word i) k)=decode48 (pos i (next48 k))
private instance (i : Fin 22) : Decidable (checkChart i) := by unfold checkChart; infer_instance
private theorem check0 : checkChart 0 := by decide
private theorem check1 : checkChart 1 := by decide
private theorem check2 : checkChart 2 := by decide
private theorem check3 : checkChart 3 := by decide
private theorem check4 : checkChart 4 := by decide
private theorem check5 : checkChart 5 := by decide
private theorem check6 : checkChart 6 := by decide
private theorem check7 : checkChart 7 := by decide
private theorem check8 : checkChart 8 := by decide
private theorem check9 : checkChart 9 := by decide
private theorem check10 : checkChart 10 := by decide
private theorem check11 : checkChart 11 := by decide
private theorem check12 : checkChart 12 := by decide
private theorem check13 : checkChart 13 := by decide
private theorem check14 : checkChart 14 := by decide
private theorem check15 : checkChart 15 := by decide
private theorem check16 : checkChart 16 := by decide
private theorem check17 : checkChart 17 := by decide
private theorem check18 : checkChart 18 := by decide
private theorem check19 : checkChart 19 := by decide
private theorem check20 : checkChart 20 := by decide
private theorem check21 : checkChart 21 := by decide
theorem chart (i : Fin 22) : ChartFor (phase i) (word i) := by
  have cert : checkChart i := by
    have cs := (by decide : ∀ k : Fin 22,k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21) i
    rcases cs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check0
    · exact check1
    · exact check2
    · exact check3
    · exact check4
    · exact check5
    · exact check6
    · exact check7
    · exact check8
    · exact check9
    · exact check10
    · exact check11
    · exact check12
    · exact check13
    · exact check14
    · exact check15
    · exact check16
    · exact check17
    · exact check18
    · exact check19
    · exact check20
    · exact check21
  obtain ⟨h0,hi,hs,he⟩ := cert
  refine ⟨fun k => decode48 (pos i k),congrArg decode48 h0,?_,?_,he⟩
  · intro a b h
    apply hi
    simpa only [encode_decode48] using congrArg encode48 h
  · intro z
    obtain ⟨k,h⟩ := hs (encode48 z)
    exact ⟨k,(congrArg decode48 h).trans (decode_encode48 z)⟩

private def Facts (i : Fin 22) : Prop :=
    List.ofFn (fun k => (letter48 (word i) k).val)=digits (word i) ∧
    profile (RowWord 1 (word i))=[counts i 0,counts i 1,counts i 2] ∧
    (letter48 (word i) 47).val=1 ∧ (digits (word i)).all (· <3)=true ∧
    (digits (word i)).foldl (traceStep true) traceOrigin=⟨0,3*A i,B i,twist i,false⟩
private instance (i : Fin 22) : Decidable (Facts i) := by unfold Facts; infer_instance
private theorem facts0 : Facts 0 := by decide
private theorem facts1 : Facts 1 := by decide
private theorem facts2 : Facts 2 := by decide
private theorem facts3 : Facts 3 := by decide
private theorem facts4 : Facts 4 := by decide
private theorem facts5 : Facts 5 := by decide
private theorem facts6 : Facts 6 := by decide
private theorem facts7 : Facts 7 := by decide
private theorem facts8 : Facts 8 := by decide
private theorem facts9 : Facts 9 := by decide
private theorem facts10 : Facts 10 := by decide
private theorem facts11 : Facts 11 := by decide
private theorem facts12 : Facts 12 := by decide
private theorem facts13 : Facts 13 := by decide
private theorem facts14 : Facts 14 := by decide
private theorem facts15 : Facts 15 := by decide
private theorem facts16 : Facts 16 := by decide
private theorem facts17 : Facts 17 := by decide
private theorem facts18 : Facts 18 := by decide
private theorem facts19 : Facts 19 := by decide
private theorem facts20 : Facts 20 := by decide
private theorem facts21 : Facts 21 := by decide
theorem dataFacts (i : Fin 22) : 
    List.ofFn (fun k => (letter48 (word i) k).val)=digits (word i) ∧
    profile (RowWord 1 (word i))=[counts i 0,counts i 1,counts i 2] ∧
    (letter48 (word i) 47).val=1 ∧ (digits (word i)).all (· <3)=true ∧
    (digits (word i)).foldl (traceStep true) traceOrigin=⟨0,3*A i,B i,twist i,false⟩ := by
  have cs := (by decide : ∀ k : Fin 22,k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21) i
  rcases cs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact facts0
  · exact facts1
  · exact facts2
  · exact facts3
  · exact facts4
  · exact facts5
  · exact facts6
  · exact facts7
  · exact facts8
  · exact facts9
  · exact facts10
  · exact facts11
  · exact facts12
  · exact facts13
  · exact facts14
  · exact facts15
  · exact facts16
  · exact facts17
  · exact facts18
  · exact facts19
  · exact facts20
  · exact facts21

#print axioms chart
#print axioms dataFacts
end GillibertFairTraversal.QuaternionThreeFactorCharts