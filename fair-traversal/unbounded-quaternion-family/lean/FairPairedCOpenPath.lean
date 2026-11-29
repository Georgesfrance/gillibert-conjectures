import FairPairedPhysicalNonprimitiveCycles
import FairPairedEdgeLabels
import FairPairedUniformVoltage

namespace GillibertFairTraversal.PairedPhysicalLift
open PairedPrimeRouting CyclicLift

/-- The actual split C factor. Its fibre voltage is 3, independently of j.
The even-j condition is needed for the actual 48-vertex base chart. -/
theorem physical_C_labelled_cycles {d L u : Nat} (hd : 0<d) (hL : 0<L) (j : Nat)
    (heven : j%2=0) (hu : 3=d*u) (hc : Nat.Coprime L u) :
    exists base : Fin 48 -> Physical 2, exists v : Prod (Fin d) (Fin (L*48)) -> Physical (2*(d*L)),
      (forall x y,v x=v y -> x=y) /\
      (forall z,exists x,v x=z) /\
      (forall r k,PhysicalAdj (2*(d*L)) j (Nat.mul_pos (by decide : 0<2) (Nat.mul_pos hd hL)) false
        (v (r,k)) (v (r,intTranslate (L*48) (Nat.mul_pos hL (by decide)) 1 k))) /\
      (forall r k,physicalProject (by decide : 0<2) (v (r,k))=base (fmod 48 k.val (by decide))) /\
      (forall r k,physicalStep (2*(d*L)) j (Nat.mul_pos (by decide : 0<2) (Nat.mul_pos hd hL)) false
        (v (r,k)) (letter48 C (fmod 48 k.val (by decide)))=
        v (r,intTranslate (L*48) (Nat.mul_pos hL (by decide)) 1 k)) := by
  have hchart : ChartFor (j%2) C := by
    rw [heven]
    exact six_physical_base_charts.1
  obtain ⟨base,hzero,hi,hs,he⟩ := hchart
  have hm := Nat.mul_pos hd hL
  have hq := Nat.mul_pos (by decide : 0<2) hm
  have hletters : List.ofFn (fun i => (letter48 C i).val)=digits C := by decide
  have hret : fibre (physicalPrefix (2*(d*L)) j hq false (by decide : 0<48) (letter48 C)
      (assemble (base 0) ⟨0,hm⟩) 48)=fmod (d*L) (d*u) hm := by
    apply Fin.ext
    change (physicalPrefix (2*(d*L)) j hq false (by decide : 0<48) (letter48 C)
      (assemble (base 0) ⟨0,hm⟩) 48).val.2.1/6=(d*u)%(d*L)
    rw [physicalPrefix_eq_word_fold,hletters,hzero]
    have start : (assemble (decode48 0) (⟨0,hm⟩ : Fin (d*L))).val=origin := rfl
    rw [start,UniformVoltage.physical_C_voltage]
    change ((18 : Int)%(6*(d*L) : Nat)).toNat/6=(d*u)%(d*L)
    have hmod := congrArg Int.toNat (Int.natCast_emod 18 (6*(d*L))).symm
    change ((↑(18 : Nat) : Int)%↑(6*(d*L) : Nat)).toNat/6=_
    rw [hmod]
    change (6*3)%(6*(d*L))/6=_
    rw [Nat.mod_mul_right_div_self,Nat.mul_comm 6 3,Nat.mul_div_cancel _ (by decide : 0<6),hu]
    exact hm
  have hstep : forall i,physicalStep 2 (j%2) (by decide) false (base i) (letter48 C i)=
      base (fmod 48 (i.val+1) (by decide)) := by
    intro i
    rw [he]
    exact congrArg base (Fin.ext rfl)
  obtain ⟨v,hinj,honto,hadj,hproj⟩ := physical_nonprimitive_components hd hL
    (by decide : 0<48) hc j false false rfl base (letter48 C) hi hs hstep hret
  exact ⟨base,v,hinj,honto,hadj,hproj,fun r => label_at_cycle_index hm hL j false rfl
    C base he (fun k => v (r,k)) (hadj r) (hproj r)⟩

def CRowWord (L : Nat) := (List.range (L*48)).map fun k =>
  (letter48 C (fmod 48 k (by decide))).val

theorem C_row_profile (L : Nat) : profile (CRowWord L)=[L*22,L*18,L*8] := by
  have next (n : Nat) : CRowWord (n+1)=CRowWord n++CRowWord 1 := by
    unfold CRowWord
    rw [Nat.succ_mul,List.range_add,List.map_append,List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    apply congrArg (fun i => (letter48 C i).val)
    apply Fin.ext
    change (n*48+k)%48=k%48
    simp
  have base : profile (CRowWord 1)=[22,18,8] := by decide
  induction L with
  | zero => rfl
  | succ n ih =>
    rw [next]
    simp only [profile,List.cons.injEq,List.count_append,Nat.succ_mul,and_true] at ih base ⊢
    exact ⟨by omega,by omega,by omega⟩

def CPathWord (m : Nat) :=
  (List.range (m*48-1)).map fun k => (letter48 C (fmod 48 k (by decide))).val

theorem C_path_profile (m : Nat) (hm : 0<m) :
    profile (CPathWord m)=[22*m,18*m,8*m-1] := by
  have wrap : fmod 48 (m*48-1) (by decide)=(47 : Fin 48) := Fin.ext (by
    change (m*48-1)%48=47
    omega)
  have last : (letter48 C (47 : Fin 48)).val=2 := by decide
  have split : CRowWord m=CPathWord m++[2] := by
    unfold CRowWord CPathWord
    conv => lhs; rw [show m*48=(m*48-1)+1 by omega,List.range_succ,List.map_append]
    simp only [List.map_cons,List.map_nil,wrap,last]
  have h := C_row_profile m
  rw [split] at h
  simp only [profile,List.count_append,List.cons.injEq,and_true] at h ⊢
  simp at h
  exact ⟨by omega,by omega,by omega⟩

/-- An actual physical Hamilton path with exact step labels and profile.
It is obtained by opening the final M edge of the primitive C lift. -/
theorem physical_C_open_path (m j : Nat) (hm : 0<m)
    (hc : Nat.Coprime m 3) (heven : j%2=0) :
    exists p : Fin (m*48) -> Physical (2*m),
      (forall i k,p i=p k -> i=k) /\ (forall z,exists i,p i=z) /\
      (forall (i : Fin (m*48)) (h : i.val+1<m*48),physicalStep (2*m) j (by omega) false
        (p i) (letter48 C (fmod 48 i.val (by decide)))=p ⟨i.val+1,h⟩) /\
      profile (CPathWord m)=[22*m,18*m,8*m-1] := by
  have hh := physical_C_labelled_cycles (d:=1) (L:=m) (u:=3) (by decide) hm j heven (by decide) hc
  let P (n : Nat) := forall hn : 0<n,exists p : Fin (m*48) -> Physical (2*n),
    (forall i k,p i=p k -> i=k) /\ (forall z,exists i,p i=z) /\
    (forall (i : Fin (m*48)) (h : i.val+1<m*48),physicalStep (2*n) j (by omega) false
      (p i) (letter48 C (fmod 48 i.val (by decide)))=p ⟨i.val+1,h⟩) /\
    profile (CPathWord m)=[22*m,18*m,8*m-1]
  suffices small : P (1*m) from (Eq.mp (congrArg P (Nat.one_mul m)) small) hm
  intro _
  obtain ⟨_,v,hi,hs,_,_,he⟩ := hh
  refine ⟨fun k => v (0,k),fun i k h => congrArg Prod.snd (hi (0,i) (0,k) h),?_,?_,C_path_profile m hm⟩
  . intro z
    obtain ⟨⟨r,i⟩,hr⟩ := hs z
    have hz : r=0 := Fin.ext (by omega)
    exact ⟨i,hz ▸ hr⟩
  . intro i h
    have next : intTranslate (m*48) (by omega) 1 i=addMod (m*48) (by omega) i 1 :=
      intTranslate_nat (m*48) (by omega) 1 i
    have ix : intTranslate (m*48) (by omega) 1 i=⟨i.val+1,h⟩ :=
      next.trans (Fin.ext (Nat.mod_eq_of_lt h))
    exact ix ▸ he 0 i

#print axioms physical_C_labelled_cycles
#print axioms C_row_profile
#print axioms C_path_profile
#print axioms physical_C_open_path
end GillibertFairTraversal.PairedPhysicalLift
