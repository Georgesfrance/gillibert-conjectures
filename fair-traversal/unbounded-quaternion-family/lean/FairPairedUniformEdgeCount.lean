import FairMatchingWordEdgeCount
import FairPairedPhysicalBaseCharts
import FairCyclicCoverLift

namespace GillibertFairTraversal.PairedPrimeRouting
open CyclicLift

def startAt {m : Nat} (i : Fin (m*48)) : Physical (2*m) :=
  let z := CyclicLift.decode (by decide : 0<48) i
  assemble (decode48 z.2) z.1

private def startIndex {m : Nat} (x : Physical (2*m)) :=
  flatten (fibre x,encode48 (physicalProject (by decide : 0<2) x))

private theorem index_start {m : Nat} (i : Fin (m*48)) : startIndex (startAt i)=i := by
  simp only [startIndex,startAt,(physical_fibre_coordinates m).2 _ _ |>.1,
    (physical_fibre_coordinates m).2 _ _ |>.2,encode_decode48]
  exact flatten_decode (by decide : 0<48) i

private theorem start_index {m : Nat} (x : Physical (2*m)) : startAt (startIndex x)=x := by
  simp only [startIndex,startAt,decode_flatten,decode_encode48,(physical_fibre_coordinates m).1]

def physicalStarts (m : Nat) := (List.finRange (m*48)).map startAt

theorem physicalStarts_once (m : Nat) (x : Physical (2*m)) :
    @List.count _ instBEqOfDecidableEq x (physicalStarts m)=1 := by
  letI : BEq (Physical (2*m)) := instBEqOfDecidableEq
  have hn : (physicalStarts m).Nodup := (List.nodup_finRange _).map startAt (by
    intro a b hab heq
    apply hab
    simpa only [index_start] using congrArg startIndex heq)
  have hx : x ∈ physicalStarts m := List.mem_map.mpr
    ⟨startIndex x,List.mem_finRange _,start_index x⟩
  simp [hn.count,hx]

theorem split_edge_count (m j : Nat) (hm : 0<m) (x : Physical (2*m)) (a : Fin 3)
    (w : List (Fin 3)) :
    let action := physicalStep (2*m) j (by omega) false
    ((physicalStarts m).map (MatchingWord.hits action x (action x a) w)).sum=2*w.count a := by
  dsimp only
  apply MatchingWord.every_edge_count
  · exact physical_colours_involutive (by omega) j false (by simp)
  · intro z c h
    have eqb := congrArg (fun t : Physical (2*m) => t.val.2.2) h
    change (!z.val.2.2)=z.val.2.2 at eqb
    cases z.val.2.2 <;> simp_all
  · intro z c b h
    have proj := (bounded_physical_cover (q:=2*m) (q₀:=2) ⟨m,rfl⟩ (by omega)
      (by decide) j false false rfl).2.1 z
    have eqn := (proj c).symm.trans ((congrArg (physicalProject (by decide : 0<2)) h).trans (proj b))
    have finite : ∀ (k : Fin 2) (i : Fin 48) (s t : Fin 3),
        physicalStep 2 k.val (by decide) false (decode48 i) s =
        physicalStep 2 k.val (by decide) false (decode48 i) t → s=t := by decide
    have hk := finite ⟨j%2,by omega⟩ (encode48 (physicalProject (by decide) z)) c b
    rw [decode_encode48] at hk
    exact hk eqn
  · exact physicalStarts_once m

#print axioms physicalStarts_once
#print axioms split_edge_count

theorem split_weighted_uniformity (m j : Nat) (hm : 0<m)
    (family : List (Nat × List (Fin 3))) (k : Nat)
    (balanced : ∀ a : Fin 3, (family.map (fun z => z.1*z.2.count a)).sum=k)
    (x : Physical (2*m)) (a : Fin 3) :
    let action := physicalStep (2*m) j (by omega) false
    (family.map (fun z => z.1*((physicalStarts m).map
      (MatchingWord.hits action x (action x a) z.2)).sum)).sum = 2*k := by
  dsimp only
  rw [←balanced a]
  clear balanced
  induction family with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]
    have head := split_edge_count m j hm x a z.2
    dsimp only at head
    rw [head,Nat.mul_left_comm z.1 2]

#print axioms split_weighted_uniformity
end GillibertFairTraversal.PairedPrimeRouting
