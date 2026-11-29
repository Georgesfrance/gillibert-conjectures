import FairPairedSignedPrimitiveTourPath

namespace GillibertFairTraversal.PairedPhysicalLift.QuaternionSplitBase
open PairedPrimeRouting CyclicLift
set_option maxRecDepth 4000
set_option maxHeartbeats 800000

/-- Lift any checked 48-tour with a primitive actual fibre return, then open
its final edge. The word labels are retained at every actual physical step. -/
theorem quaternion_tour_open_path_of_residue (w : String) (m j u : Nat) (hm : 0<m) (heven : m%2=0)
    (hc : Nat.Coprime m u) (hchart : ChartFor (j%2) w)
    (hletters : List.ofFn (fun i => (letter48 w i).val)=digits w)
    (hreturn : (digits w).foldl (step (2*m) j true) origin =
      (0,(6*u)%(6*m),false)) :
    exists p : Fin (m*48) -> Physical (2*m),
      (forall i k,p i=p k -> i=k) /\ (forall z,exists i,p i=z) /\
      (forall (i : Fin (m*48)) (h : i.val+1<m*48),physicalStep (2*m) j (by omega) true
        (p i) (letter48 w (fmod 48 i.val (by decide)))=p ⟨i.val+1,h⟩) := by
  obtain ⟨base,hzero,hi,hs,he⟩ := hchart
  have central : (if true then 3*(2*(1*m))/2 else 0)%6=(if false then 3 else 0)%6 := by
    change (3*(2*(1*m))/2)%6=0
    have e : 3*(2*(1*m))/2=3*m := by omega
    rw [e]
    omega
  have hret : fibre (physicalPrefix (2*(1*m)) j (by omega) true (by decide : 0<48) (letter48 w)
      (assemble (base 0) ⟨0,by omega⟩) 48)=fmod (1*m) (1*u) (by omega) := by
    apply Fin.ext
    change (physicalPrefix (2*(1*m)) j (by omega) true (by decide : 0<48) (letter48 w)
      (assemble (base 0) ⟨0,by omega⟩) 48).val.2.1/6=(1*u)%(1*m)
    rw [physicalPrefix_eq_word_fold,hletters,hzero]
    have start : (assemble (decode48 0) (⟨0,by omega⟩ : Fin (1*m))).val=origin := rfl
    have hr : (digits w).foldl (step (2*(1*m)) j true) origin =
        (0,(6*u)%(6*(1*m)),false) := by simpa only [Nat.one_mul] using hreturn
    rw [start,hr]
    change (6*u)%(6*(1*m))/6=(1*u)%(1*m)
    rw [Nat.mod_mul_right_div_self,Nat.mul_comm 6 u,Nat.mul_div_cancel _ (by decide : 0<6)]
    simp only [Nat.one_mul]
  have hstep : forall i,physicalStep 2 (j%2) (by decide) false (base i) (letter48 w i)=
      base (fmod 48 (i.val+1) (by decide)) := by
    intro i
    rw [he]
    exact congrArg base (Fin.ext rfl)
  obtain ⟨v,hinj,honto,hadj,hproj⟩ := physical_nonprimitive_components (d:=1) (L:=m) (u:=u)
    (by decide) hm (by decide : 0<48) hc j true false central base (letter48 w) hi hs hstep hret
  have labelled := fun r => label_at_cycle_index (by omega : 0<1*m) hm j true central w base he
    (fun k => v (r,k)) (hadj r) (hproj r)
  let P (n : Nat) := forall hn : 0<n,exists p : Fin (m*48) -> Physical (2*n),
    (forall i k,p i=p k -> i=k) /\ (forall z,exists i,p i=z) /\
    (forall (i : Fin (m*48)) (h : i.val+1<m*48),physicalStep (2*n) j (by omega) true
      (p i) (letter48 w (fmod 48 i.val (by decide)))=p ⟨i.val+1,h⟩)
  suffices small : P (1*m) from (Eq.mp (congrArg P (Nat.one_mul m)) small) hm
  intro _
  refine ⟨fun k => v (0,k),fun i k h => congrArg Prod.snd (hinj (0,i) (0,k) h),?_,?_⟩
  · intro z
    obtain ⟨⟨r,i⟩,hr⟩ := honto z
    have hz : r=0 := Fin.ext (by omega)
    exact ⟨i,hz ▸ hr⟩
  · intro i h
    have next : intTranslate (m*48) (by omega) 1 i=addMod (m*48) (by omega) i 1 :=
      intTranslate_nat (m*48) (by omega) 1 i
    have ix : intTranslate (m*48) (by omega) 1 i=⟨i.val+1,h⟩ :=
      next.trans (Fin.ext (Nat.mod_eq_of_lt h))
    exact ix ▸ labelled 0 i

#print axioms quaternion_tour_open_path_of_residue
end GillibertFairTraversal.PairedPhysicalLift.QuaternionSplitBase
