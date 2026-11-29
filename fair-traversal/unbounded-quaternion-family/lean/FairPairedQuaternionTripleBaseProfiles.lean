import FairPairedQuaternionTripleBaseReturn

namespace GillibertFairTraversal.QuaternionTripleBase
open MatchingWord PairedPrimeRouting PairedPhysicalLift CyclicLift QuaternionPrimitive
def opened (L : Nat) (i : Fin 9) := (List.range (L*144-1)).map (fun k => letter i (fmod 144 k (by decide)))
private def rowWord (L : Nat) (i : Fin 9) := (List.range (L*144)).map fun k => (letter i (fmod 144 k (by decide))).val

private theorem profile_opened (L : Nat) (hL : 0<L) (i : Fin 9) :
    profile ((opened L i).map Fin.val)=[colours i 0*L,colours i 1*L-1,colours i 2*L] := by
  have base : rowWord 1 i=word i := by
    apply List.ext_getElem
    · simp only [rowWord,word,List.length_map,List.length_range,List.length_ofFn,Nat.one_mul]
    · intro k h1 h2
      simp only [rowWord,List.getElem_map,List.getElem_range,word,List.getElem_ofFn]
      congr 2
      apply Fin.ext
      exact Nat.mod_eq_of_lt (by simpa only [word,List.length_ofFn] using h2)
  have next (n : Nat) : rowWord (n+1) i=rowWord n i++rowWord 1 i := by
    unfold rowWord
    rw [Nat.succ_mul,List.range_add,List.map_append,List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    apply congrArg (fun a => (letter i a).val)
    apply Fin.ext
    change (n*144+k)%144=k%144
    simp
  have prof (n : Nat) : profile (rowWord n i)=[n*colours i 0,n*colours i 1,n*colours i 2] := by
    induction n with
    | zero => simp [rowWord,profile]
    | succ n ih =>
      have b := (dataFacts i).2.1
      rw [←base] at b
      rw [next]
      simp only [profile,List.cons.injEq,List.count_append,Nat.succ_mul,and_true] at ih b ⊢
      exact ⟨by omega,by omega,by omega⟩
  have wrap : fmod 144 (L*144-1) (by decide)=(143 : Fin 144) := Fin.ext (by
    change (L*144-1)%144=143; omega)
  have split : rowWord L i=(opened L i).map Fin.val++[1] := by
    unfold rowWord opened
    conv => lhs; rw [show L*144=(L*144-1)+1 by omega,List.range_succ,List.map_append]
    simp only [List.map_cons,List.map_nil,wrap,(dataFacts i).2.2,List.map_map,Function.comp_def]
  have h := prof L
  rw [split] at h
  simp only [profile,List.count_append,List.cons.injEq,and_true] at h ⊢
  simp at h
  rw [Nat.mul_comm (colours i 0),Nat.mul_comm (colours i 1),Nat.mul_comm (colours i 2)]
  exact ⟨h.1,by omega,h.2.2⟩

theorem seed_of_indexed_path (L j : Nat) (hL : 0<L) (i : Fin 9)
    (p : Fin (L*144) → Physical (2*(3*L))) (hi : ∀ a b,p a=p b → a=b)
    (hs : ∀ x,∃ k,p k=x)
    (he : ∀ (k : Fin (L*144)) (h : k.val+1<L*144),
      physicalStep (2*(3*L)) j (by omega) true (p k) (letter i (fmod 144 k.val (by decide)))=
        p ⟨k.val+1,h⟩) :
    SeedProfile (3*L) j (by omega) (opened L i) (colours i 0*L) (colours i 1*L-1) (colours i 2*L) := by
  let w := opened L i
  have hw : w.length=L*144-1 := by simp [w,opened]
  have hlen : w.length+1=L*144 := by omega
  refine ⟨⟨p ⟨0,by omega⟩,indexed_seed_replay (by omega) _ w hlen p hi hs ?_⟩,?_⟩
  · intro k hk
    have bound : k+1<L*144 := by omega
    simpa only [w,opened,List.getElem_map,List.getElem_range] using he ⟨k,by omega⟩ bound
  · have prof := profile_opened L hL i
    simp only [profile,List.cons.injEq,and_true] at prof
    exact ⟨(PairedPrimitive.value_count w 0).symm.trans prof.1,
      (PairedPrimitive.value_count w 1).symm.trans prof.2.1,
      (PairedPrimitive.value_count w 2).symm.trans prof.2.2⟩

#print axioms seed_of_indexed_path
end GillibertFairTraversal.QuaternionTripleBase