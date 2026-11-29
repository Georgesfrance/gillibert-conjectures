import FairPairedCanonicalRouteTransfer

namespace GillibertFairTraversal.QuaternionRoute
open PairedPrimeRouting CyclicLift

def rotateIndex (b : Bool) (a s : Fin 48) : Fin 48 :=
  if b then (next48 (fmod 48 (s.val+a.val) (by decide))).rev
  else fmod 48 (s.val+a.val) (by decide)

theorem rotateIndex_injective (b : Bool) (a : Fin 48) :
    ∀ s t,rotateIndex b a s=rotateIndex b a t → s=t := by
  intro s t h
  apply Fin.ext
  cases b
  · have hh := congrArg Fin.val h
    change (s.val+a.val)%48=(t.val+a.val)%48 at hh
    have := s.isLt; have := t.isLt; omega
  · have hh := congrArg (fun z : Fin 48 => z.rev.val) h
    change (((next48 (fmod 48 (s.val+a.val) (by decide))).rev).rev).val=
      (((next48 (fmod 48 (t.val+a.val) (by decide))).rev).rev).val at hh
    simp only [Fin.rev_rev] at hh
    change ((s.val+a.val)%48+1)%48=((t.val+a.val)%48+1)%48 at hh
    have := s.isLt; have := t.isLt; omega

theorem rotateIndex_surjective (b : Bool) (a : Fin 48) :
    ∀ y,∃ s,rotateIndex b a s=y := by
  intro y
  cases b
  · refine ⟨fmod 48 (48+y.val-a.val) (by decide),Fin.ext ?_⟩
    change (((48+y.val-a.val)%48)+a.val)%48=y.val
    have := a.isLt; have := y.isLt; omega
  · refine ⟨fmod 48 (96+y.rev.val-1-a.val) (by decide),?_⟩
    apply Fin.rev_inj.mp
    apply Fin.ext
    change (((next48 (fmod 48 (((96+y.rev.val-1-a.val)%48)+a.val) (by decide))).rev).rev).val=y.rev.val
    simp only [Fin.rev_rev]
    change ((((96+y.rev.val-1-a.val)%48)+a.val)%48+1)%48=y.rev.val
    have := a.isLt; have := y.rev.isLt; omega

theorem rotatedLabels_count (w : String) (b : Bool) (a : Fin 48) (c : Fin 3) :
    (rotatedLabels w b a).count c=((List.finRange 48).map (letter48 w)).count c := by
  have perm : ((List.finRange 48).map (rotateIndex b a)).Perm (List.finRange 48) := by
    apply (List.perm_ext_iff_of_nodup
      ((List.nodup_finRange _).map _ (fun _ _ hn he => hn (rotateIndex_injective b a _ _ he)))
      (List.nodup_finRange _)).2
    intro y
    constructor
    · intro _; exact List.mem_finRange y
    · intro _
      obtain ⟨s,hs⟩ := rotateIndex_surjective b a y
      exact List.mem_map.mpr ⟨s,List.mem_finRange _,hs⟩
  have eqn : rotatedLabels w b a=((List.finRange 48).map (rotateIndex b a)).map (letter48 w) := by
    apply List.ext_getElem
    · simp [rotatedLabels]
    · intro i h₁ h₂
      simp only [rotatedLabels,List.getElem_map,List.getElem_range,List.getElem_finRange]
      rfl
  rw [eqn]
  exact (perm.map (letter48 w)).count_eq c

#print axioms rotatedLabels_count
end GillibertFairTraversal.QuaternionRoute
