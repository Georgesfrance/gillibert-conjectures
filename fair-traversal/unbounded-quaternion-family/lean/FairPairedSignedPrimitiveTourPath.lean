import FairPairedPhysicalNonprimitiveCycles
import FairPairedEdgeLabels

namespace GillibertFairTraversal.PairedPhysicalLift
open PairedPrimeRouting CyclicLift
set_option maxRecDepth 4000
set_option maxHeartbeats 800000

/-- Lift any checked 48-tour with a primitive actual fibre return, then open
its final edge. The word labels are retained at every actual physical step. -/
theorem physical_tour_open_path_of_residue (w : String) (m j u : Nat) (hm : 0<m)
    (hc : Nat.Coprime m u) (hchart : ChartFor (j%2) w)
    (hletters : List.ofFn (fun i => (letter48 w i).val)=digits w)
    (hreturn : (digits w).foldl (step (2*m) j false) origin =
      (0,(6*u)%(6*m),false)) :
    exists p : Fin (m*48) -> Physical (2*m),
      (forall i k,p i=p k -> i=k) /\ (forall z,exists i,p i=z) /\
      (forall (i : Fin (m*48)) (h : i.val+1<m*48),physicalStep (2*m) j (by omega) false
        (p i) (letter48 w (fmod 48 i.val (by decide)))=p ⟨i.val+1,h⟩) := by
  obtain ⟨base,hzero,hi,hs,he⟩ := hchart
  have hret : fibre (physicalPrefix (2*(1*m)) j (by omega) false (by decide : 0<48) (letter48 w)
      (assemble (base 0) ⟨0,by omega⟩) 48)=fmod (1*m) (1*u) (by omega) := by
    apply Fin.ext
    change (physicalPrefix (2*(1*m)) j (by omega) false (by decide : 0<48) (letter48 w)
      (assemble (base 0) ⟨0,by omega⟩) 48).val.2.1/6=(1*u)%(1*m)
    rw [physicalPrefix_eq_word_fold,hletters,hzero]
    have start : (assemble (decode48 0) (⟨0,by omega⟩ : Fin (1*m))).val=origin := rfl
    have hr : (digits w).foldl (step (2*(1*m)) j false) origin =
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
    (by decide) hm (by decide : 0<48) hc j false false rfl base (letter48 w) hi hs hstep hret
  have labelled := fun r => label_at_cycle_index (by omega : 0<1*m) hm j false rfl w base he
    (fun k => v (r,k)) (hadj r) (hproj r)
  let P (n : Nat) := forall hn : 0<n,exists p : Fin (m*48) -> Physical (2*n),
    (forall i k,p i=p k -> i=k) /\ (forall z,exists i,p i=z) /\
    (forall (i : Fin (m*48)) (h : i.val+1<m*48),physicalStep (2*n) j (by omega) false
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

theorem coprime_signed_residue (m : Nat) (hm : 0<m) (v : Int)
    (hc : Nat.Coprime m v.natAbs) : Nat.Coprime m (v%(m:Int)).toNat := by
  have hn : 0≤v%(m:Int) := Int.emod_nonneg _ (by omega)
  have hcast : (((v%(m:Int)).toNat : Nat) : Int)=v%(m:Int) := Int.toNat_of_nonneg hn
  have eqn : Int.gcd (m:Int) (v%(m:Int))=Int.gcd (m:Int) v := by
    apply Int.gcd_right_eq_iff.mpr
    intro c hd
    simp only [Int.dvd_iff_emod_eq_zero]
    rw [Int.emod_emod_of_dvd v hd]
  rw [←hcast] at eqn
  simpa only [Int.gcd_eq_natAbs_gcd_natAbs,Int.natAbs_natCast] using eqn.trans hc

theorem signed_return_normalization (m : Nat) (hm : 0<m) (v : Int) :
    ((6*v)%(6*(m:Int))).toNat=(6*(v%(m:Int)).toNat)%(6*m) := by
  have hn : 0≤v%(m:Int) := Int.emod_nonneg _ (by omega)
  have hl := Int.emod_lt_of_pos v (by omega : (0:Int)<m)
  have hc : (((v%(m:Int)).toNat : Nat) : Int)=v%(m:Int) := Int.toNat_of_nonneg hn
  rw [Int.mul_emod_mul_of_pos _ _ (by decide : (0:Int)<6)]
  have hp : 0≤6*(v%(m:Int)) := by omega
  apply Int.ofNat_inj.mp
  rw [Int.toNat_of_nonneg hp,Int.natCast_emod,Int.natCast_mul,hc]
  exact (Int.emod_eq_of_lt hp (by simp only [Int.natCast_mul]; omega)).symm

/-- Arbitrary parity and signed primitive voltage, with actual physical labels. -/
theorem physical_signed_primitive_tour_open_path (w : String) (m j : Nat) (v : Int)
    (hm : 0<m) (hc : Nat.Coprime m v.natAbs) (hchart : ChartFor (j%2) w)
    (hletters : List.ofFn (fun i => (letter48 w i).val)=digits w)
    (hreturn : (digits w).foldl (step (2*m) j false) origin =
      (0,((6*v)%(6*(m:Int))).toNat,false)) :
    exists p : Fin (m*48) -> Physical (2*m),
      (forall i k,p i=p k -> i=k) ∧ (forall z,exists i,p i=z) ∧
      (forall (i : Fin (m*48)) (h : i.val+1<m*48),physicalStep (2*m) j (by omega) false
        (p i) (letter48 w (fmod 48 i.val (by decide)))=p ⟨i.val+1,h⟩) := by
  apply physical_tour_open_path_of_residue w m j (v%(m:Int)).toNat hm
    (coprime_signed_residue m hm v hc) hchart hletters
  rw [hreturn,signed_return_normalization m hm v]

#print axioms physical_tour_open_path_of_residue
#print axioms coprime_signed_residue
#print axioms signed_return_normalization
#print axioms physical_signed_primitive_tour_open_path
end GillibertFairTraversal.PairedPhysicalLift
