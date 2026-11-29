import FairPairedQuaternionArbitraryCut
import FairPairedQuaternionSplitBaseSeeds
import FairPairedQuaternionPrimePowers

namespace GillibertFairTraversal.QuaternionBoundaryCut
open PairedPrimeRouting PairedPhysicalLift CyclicLift QuaternionPrimitive UniformVoltage
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

def word (i : Fin 2) := if i=0 then "210101012101210201010102010121012021202121202120" else "021202102012021020120212021202102012021020120212"
private def order (i : Fin 2) : Nat := if i=0 then 0x524628d03ecad866aa4a2e89e695e75c6da2481c61440c28607e4beeb4e34c5d65544c0 else 0x4d49e65565dc75e9647e08420c4bee14634c1c86da24a2e8a6a658aecb4e3d08e2452040
private def pos (i : Fin 2) (k : Fin 48) := Fin.ofNat 48 (((order i) >>> (6*k.val))%64)
private def checkChart (i : Fin 2) : Prop := pos i 0=0 ∧
    (∀ a b,pos i a=pos i b → a=b) ∧ (∀ z,∃ a,pos i a=z) ∧
    ∀ k,physicalStep 2 1 (by decide) false (decode48 (pos i k)) (letter48 (word i) k)=decode48 (pos i (next48 k))
private instance (i : Fin 2) : Decidable (checkChart i) := by unfold checkChart; infer_instance
private theorem check0 : checkChart 0 := by decide
private theorem check1 : checkChart 1 := by decide
theorem chart (i : Fin 2) : ChartFor 1 (word i) := by
  have cs := (by decide : ∀ i : Fin 2,i=0 ∨ i=1) i
  have cert : checkChart i := cs.elim (fun h => h ▸ check0) (fun h => h ▸ check1)
  obtain ⟨h0,hi,hs,he⟩ := cert
  refine ⟨fun k => decode48 (pos i k),congrArg decode48 h0,?_,?_,he⟩
  · intro a b h
    apply hi
    simpa only [encode_decode48] using congrArg encode48 h
  · intro z
    obtain ⟨k,h⟩ := hs (encode48 z)
    exact ⟨k,(congrArg decode48 h).trans (decode_encode48 z)⟩

def red (_ : Fin 2) := 16
def green (i : Fin 2) := if i=0 then 18 else 12
def blue (i : Fin 2) := if i=0 then 14 else 20
def cut (i : Fin 2) := if i=0 then 0 else 2
def a (i : Fin 2) : Int := if i=0 then 6 else -4
def b (i : Fin 2) : Int := if i=0 then 10 else -12
def ht (i : Fin 2) : Int := if i=0 then 7 else 9

theorem dataFacts : ∀ i : Fin 2,
    List.ofFn (fun k => (letter48 (word i) k).val)=digits (word i) ∧
    profile (RowWord 1 (word i))=[red i,green i,blue i] ∧
    (letter48 (word i) 47).val=cut i ∧ (digits (word i)).all (· <3)=true ∧
    (digits (word i)).foldl (traceStep true) traceOrigin=⟨0,3*a i,b i,ht i,false⟩ := by decide

#print axioms chart
#print axioms dataFacts
end GillibertFairTraversal.QuaternionBoundaryCut