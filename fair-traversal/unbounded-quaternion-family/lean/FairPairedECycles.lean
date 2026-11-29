import FairPairedPhysicalNonprimitiveCycles
import FairPairedEdgeLabels
import FairPairedUniformVoltage

namespace GillibertFairTraversal.PairedPhysicalLift
open PairedPrimeRouting CyclicLift

/-- The E factor in a cover of degree d*L has d cycles when its fibre
increment 3+8*j equals d*u and u is coprime to L. The phase condition
allows both split models and quaternion models with even cover degree. -/
theorem physical_E_labelled_cycles {d L u : Nat} (hd : 0<d) (hL : 0<L) (j : Nat)
    (hu : 3+8*j = d*u) (hc : Nat.Coprime L u) (quat : Bool)
    (central : (if quat then 3*(2*(d*L))/2 else 0)%6 = 0) :
    ∃ base : Fin 48 → Physical 2, ∃ v : Fin d × Fin (L*48) → Physical (2*(d*L)),
      (∀ x y, v x = v y → x=y) ∧ (∀ z, ∃ x, v x=z) ∧
      (∀ r k, PhysicalAdj (2*(d*L)) j (by exact Nat.mul_pos (by decide) (Nat.mul_pos hd hL))
        quat (v (r,k)) (v (r,intTranslate (L*48) (by omega) 1 k))) ∧
      (∀ r k, physicalProject (by decide : 0<2) (v (r,k)) = base (fmod 48 k.val (by decide))) ∧
      (∀ r k, physicalStep (2*(d*L)) j (Nat.mul_pos (by decide) (Nat.mul_pos hd hL)) quat
        (v (r,k)) (letter48 E (fmod 48 k.val (by decide))) =
        v (r,intTranslate (L*48) (by omega) 1 k)) := by
  have hchart : ChartFor (j%2) E := by
    rcases (show j%2=0 ∨ j%2=1 by omega) with h|h
    · rw [h]; exact six_physical_base_charts.2.1
    · rw [h]; exact six_physical_base_charts.2.2.1
  obtain ⟨base,hzero,hi,hs,he⟩ := hchart
  have hm := Nat.mul_pos hd hL
  have hq := Nat.mul_pos (by decide : 0<2) hm
  have hletters : List.ofFn (fun i => (letter48 E i).val) = digits E := by decide
  have hret : fibre (physicalPrefix (2*(d*L)) j hq quat (by decide : 0<48) (letter48 E)
      (assemble (base 0) ⟨0,hm⟩) 48) = fmod (d*L) (d*u) hm := by
    apply Fin.ext
    change (physicalPrefix (2*(d*L)) j hq quat (by decide : 0<48) (letter48 E)
      (assemble (base 0) ⟨0,hm⟩) 48).val.2.1/6 = (d*u)%(d*L)
    rw [physicalPrefix_eq_word_fold, hletters, hzero]
    have start : (assemble (decode48 0) (⟨0,hm⟩ : Fin (d*L))).val = origin := rfl
    rw [start,UniformVoltage.physical_E_voltage]
    change ((18+48*(j : Int))%(6*(d*L : Nat) : Int)).toNat/6 = (d*u)%(d*L)
    have hadd : (18+48*(j : Int)) = ((6*(3+8*j) : Nat) : Int) := by
      simp only [Int.natCast_mul, Int.natCast_add]; omega
    rw [hadd]
    have hmod := congrArg Int.toNat (Int.natCast_emod (6*(3+8*j)) (6*(d*L))).symm
    change ((↑(6*(3+8*j) : Nat) : Int) % ↑(6*(d*L) : Nat)).toNat / 6 = _
    rw [hmod]
    change (6*(3+8*j))%(6*(d*L))/6 = _
    rw [Nat.mod_mul_right_div_self, Nat.mul_comm 6 (3+8*j), Nat.mul_div_cancel _ (by decide : 0<6), hu]
    exact hm
  have hstep : ∀ i, physicalStep 2 (j%2) (by decide) false (base i) (letter48 E i) =
      base (fmod 48 (i.val+1) (by decide)) := by
    intro i
    rw [he]
    exact congrArg base (Fin.ext rfl)
  obtain ⟨v,hinj,honto,hadj,hproj⟩ := physical_nonprimitive_components hd hL
    (by decide : 0<48) hc j quat false central base (letter48 E) hi hs hstep hret
  exact ⟨base,v,hinj,honto,hadj,hproj,fun r => label_at_cycle_index hm hL j quat central
    E base he (fun k => v (r,k)) (hadj r) (hproj r)⟩

#print axioms physical_E_labelled_cycles

def ERowWord (L : Nat) := (List.range (L*48)).map fun k =>
  (letter48 E (fmod 48 k (by decide))).val

theorem E_row_profile (L : Nat) : profile (ERowWord L) = [L*14,L*18,L*16] := by
  have next (n : Nat) : ERowWord (n+1) = ERowWord n ++ ERowWord 1 := by
    unfold ERowWord
    rw [Nat.succ_mul, List.range_add, List.map_append, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    apply congrArg (fun i => (letter48 E i).val)
    apply Fin.ext
    change (n*48+k)%48=k%48
    simp
  have base : profile (ERowWord 1) = [14,18,16] := by decide
  induction L with
  | zero => rfl
  | succ n ih =>
    rw [next]
    simp only [profile,List.cons.injEq, List.count_append, Nat.succ_mul, and_true] at ih base ⊢
    exact ⟨by omega,by omega,by omega⟩

#print axioms E_row_profile

theorem physical_E_cycles {d L u : Nat} (hd : 0<d) (hL : 0<L) (j : Nat)
    (hu : 3+8*j = d*u) (hc : Nat.Coprime L u) (quat : Bool)
    (central : (if quat then 3*(2*(d*L))/2 else 0)%6 = 0) :
    ∃ base : Fin 48 → Physical 2, ∃ v : Fin d × Fin (L*48) → Physical (2*(d*L)),
      (∀ x y, v x = v y → x=y) ∧ (∀ z, ∃ x, v x=z) ∧
      (∀ r k, PhysicalAdj (2*(d*L)) j (by exact Nat.mul_pos (by decide) (Nat.mul_pos hd hL))
        quat (v (r,k)) (v (r,intTranslate (L*48) (by omega) 1 k))) ∧
      (∀ r k, physicalProject (by decide : 0<2) (v (r,k)) = base (fmod 48 k.val (by decide))) := by
  obtain ⟨base,v,hi,hs,ha,hp,_⟩ := physical_E_labelled_cycles hd hL j hu hc quat central
  exact ⟨base,v,hi,hs,ha,hp⟩

#print axioms physical_E_cycles

/-- If the E increment generates the entire fibre, its single cycle is
Hamiltonian. The coordinate domain has one index for every physical vertex. -/
theorem physical_E_hamilton_cycle (m j : Nat) (hm : 0<m)
    (hc : Nat.Coprime m (3+8*j)) (quat : Bool)
    (central : (if quat then 3*(2*m)/2 else 0)%6=0) :
    ∃ tour : Fin (m*48) → Physical (2*m),
      (∀ i k, tour i=tour k → i=k) ∧ (∀ z, ∃ i, tour i=z) ∧
      (∀ k, PhysicalAdj (2*m) j (by omega) quat (tour k)
        (tour (intTranslate (m*48) (by omega) 1 k))) := by
  have hh := physical_E_cycles (d:=1) (L:=m) (u:=3+8*j) (by decide) hm j
    (by simp) hc quat (by simpa only [Nat.one_mul] using central)
  let P (n : Nat) := ∀ hn : 0<n, ∃ tour : Fin (m*48) → Physical (2*n),
    (∀ i k, tour i=tour k → i=k) ∧ (∀ z, ∃ i, tour i=z) ∧
    (∀ k, PhysicalAdj (2*n) j (by omega) quat (tour k)
      (tour (intTranslate (m*48) (by omega) 1 k)))
  suffices small : P (1*m) from (Eq.mp (congrArg P (Nat.one_mul m)) small) hm
  intro _
  obtain ⟨_,v,hi,hs,he,_⟩ := hh
  refine ⟨fun k => v (0,k), ?_, ?_, he 0⟩
  · intro i k h
    exact congrArg Prod.snd (hi (0,i) (0,k) h)
  · intro z
    obtain ⟨⟨r,i⟩,hr⟩ := hs z
    have hz : r=0 := Fin.ext (by omega)
    exact ⟨i,hz ▸ hr⟩

#print axioms physical_E_hamilton_cycle
end GillibertFairTraversal.PairedPhysicalLift
