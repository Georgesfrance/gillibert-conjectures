import FairPairedECycles

namespace GillibertFairTraversal.PairedPhysicalLift
open PairedPrimeRouting CyclicLift

def EPathWord (m : Nat) :=
  (List.range (m*48-1)).map fun k => (letter48 E (fmod 48 k (by decide))).val

theorem E_path_profile (m : Nat) (hm : 0<m) :
    profile (EPathWord m) = [14*m,18*m-1,16*m] := by
  have wrap : fmod 48 (m*48-1) (by decide) = (47 : Fin 48) := Fin.ext (by
    change (m*48-1)%48=47
    omega)
  have last : (letter48 E (47 : Fin 48)).val = 1 := by decide
  have split : ERowWord m = EPathWord m ++ [1] := by
    unfold ERowWord EPathWord
    conv => lhs; rw [show m*48=(m*48-1)+1 by omega,List.range_succ,List.map_append]
    simp only [List.map_cons,List.map_nil,wrap,last]
  have h := E_row_profile m
  rw [split] at h
  simp only [profile,List.count_append,List.cons.injEq,and_true] at h ⊢
  simp at h
  exact ⟨by omega,by omega,by omega⟩

/-- A bijection by positions, with the actual colour at each step of the
open path and its three exact multiplicities. -/
theorem physical_E_open_path (m j : Nat) (hm : 0<m)
    (hc : Nat.Coprime m (3+8*j)) (quat : Bool)
    (central : (if quat then 3*(2*m)/2 else 0)%6=0) :
    ∃ p : Fin (m*48) → Physical (2*m),
      (∀ i k, p i=p k → i=k) ∧ (∀ z, ∃ i, p i=z) ∧
      (∀ (i : Fin (m*48)) (h : i.val+1<m*48), physicalStep (2*m) j (by omega) quat
        (p i) (letter48 E (fmod 48 i.val (by decide))) = p ⟨i.val+1,h⟩) ∧
      profile (EPathWord m) = [14*m,18*m-1,16*m] := by
  have hh := physical_E_labelled_cycles (d:=1) (L:=m) (u:=3+8*j) (by decide) hm j
    (by simp) hc quat (by simpa only [Nat.one_mul] using central)
  let P (n : Nat) := ∀ hn : 0<n, ∃ p : Fin (m*48) → Physical (2*n),
    (∀ i k, p i=p k → i=k) ∧ (∀ z, ∃ i, p i=z) ∧
    (∀ (i : Fin (m*48)) (h : i.val+1<m*48), physicalStep (2*n) j (by omega) quat
      (p i) (letter48 E (fmod 48 i.val (by decide))) = p ⟨i.val+1,h⟩) ∧
    profile (EPathWord m) = [14*m,18*m-1,16*m]
  suffices small : P (1*m) from (Eq.mp (congrArg P (Nat.one_mul m)) small) hm
  intro _
  obtain ⟨_,v,hi,hs,_,_,he⟩ := hh
  refine ⟨fun k => v (0,k),fun i k h => congrArg Prod.snd (hi (0,i) (0,k) h),
    ?_,?_,E_path_profile m hm⟩
  · intro z
    obtain ⟨⟨r,i⟩,hr⟩ := hs z
    have hz : r=0 := Fin.ext (by omega)
    exact ⟨i,hz ▸ hr⟩
  · intro i h
    have next : intTranslate (m*48) (by omega) 1 i = addMod (m*48) (by omega) i 1 :=
      intTranslate_nat (m*48) (by omega) 1 i
    have ix : intTranslate (m*48) (by omega) 1 i = ⟨i.val+1,h⟩ :=
      next.trans (Fin.ext (Nat.mod_eq_of_lt h))
    exact ix ▸ he 0 i

#print axioms E_path_profile
#print axioms physical_E_open_path
end GillibertFairTraversal.PairedPhysicalLift
