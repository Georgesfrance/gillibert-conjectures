import FairPairedPhysicalNonprimitiveCycles
import FairPairedEdgeLabels
import FairPairedQuaternionTours
import FairPairedQuaternionEdgeCount

namespace GillibertFairTraversal.PairedPhysicalLift
open PairedPrimeRouting CyclicLift
set_option maxRecDepth 4000
set_option maxHeartbeats 800000

theorem recover_quaternion_label {m : Nat} (hm : 0<m) (j : Nat)
    (central : (3*(2*m)/2)%6=3%6) (x y : Physical (2*m)) (a : Fin 3)
    (adj : PhysicalAdj (2*m) j (by omega) true x y)
    (label : physicalStep 2 (j%2) (by decide) true (physicalProject (by decide) x) a =
      physicalProject (by decide) y) : physicalStep (2*m) j (by omega) true x a=y := by
  obtain ⟨c,hc⟩ := adj
  have commute := (bounded_physical_cover (q:=2*m) (q₀:=2) ⟨m,rfl⟩ (by omega)
    (by decide) j true true (by simpa using central)).2.1 x c
  rw [hc] at commute
  have eqn := label.trans commute
  have distinct := physical_step_colour_injective 1 (j%2) (by decide) true
    (physicalProject (by decide) x) a c eqn
  exact distinct ▸ hc

theorem quaternion_label_at_cycle_index {m L : Nat} (hm : 0<m) (hL : 0<L) (j : Nat)
    (central : (3*(2*m)/2)%6=3%6) (s : String) (base : Fin 48 → Physical 2)
    (he : ∀ i,physicalStep 2 (j%2) (by decide) true (base i) (letter48 s i)=base (next48 i))
    (v : Fin (L*48) → Physical (2*m))
    (adj : ∀ k,PhysicalAdj (2*m) j (by omega) true (v k) (v (intTranslate (L*48) (by omega) 1 k)))
    (proj : ∀ k,physicalProject (by decide) (v k)=base (fmod 48 k.val (by decide)))
    (k : Fin (L*48)) : physicalStep (2*m) j (by omega) true
      (v k) (letter48 s (fmod 48 k.val (by decide)))=v (intTranslate (L*48) (by omega) 1 k) := by
  apply recover_quaternion_label hm j central _ _ _ (adj k)
  rw [proj,proj,he]
  apply congrArg base
  apply Fin.ext
  have next : intTranslate (L*48) (by omega) 1 k=addMod (L*48) (by omega) k 1 :=
    intTranslate_nat (L*48) (by omega) 1 k
  rw [next]
  change (k.val%48+1)%48=((k.val+1)%(L*48))%48
  rw [Nat.mod_add_mod,Nat.mod_mod_of_dvd _ (by exact ⟨L,Nat.mul_comm _ _⟩)]

/-- Lift any checked 48-tour with a primitive actual fibre return, then open
its final edge. The word labels are retained at every actual physical step. -/
theorem quaternion_primitive_tour_open_path (w : String) (m j u : Nat) (hm : 0<m) (hodd : m%2=1)
    (hc : Nat.Coprime m u) (hchart : ∃ base : Fin 48 → Physical 2,
      base 0=decode48 0 ∧ (∀ i k,base i=base k → i=k) ∧
      (∀ v,∃ i,base i=v) ∧ ∀ i,physicalStep 2 (j%2) (by decide) true
        (base i) (letter48 w i)=base (next48 i))
    (hletters : List.ofFn (fun i => (letter48 w i).val)=digits w)
    (hreturn : (digits w).foldl (step (2*m) j true) origin =
      (0,(6*u)%(6*m),false)) :
    exists p : Fin (m*48) -> Physical (2*m),
      (forall i k,p i=p k -> i=k) /\ (forall z,exists i,p i=z) /\
      (forall (i : Fin (m*48)) (h : i.val+1<m*48),physicalStep (2*m) j (by omega) true
        (p i) (letter48 w (fmod 48 i.val (by decide)))=p ⟨i.val+1,h⟩) := by
  obtain ⟨base,hzero,hi,hs,he⟩ := hchart
  have central : (if true then 3*(2*(1*m))/2 else 0)%6=(if true then 3 else 0)%6 := by
    simp only [if_true]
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
  have hstep : forall i,physicalStep 2 (j%2) (by decide) true (base i) (letter48 w i)=
      base (fmod 48 (i.val+1) (by decide)) := by
    intro i
    rw [he]
    exact congrArg base (Fin.ext rfl)
  obtain ⟨v,hinj,honto,hadj,hproj⟩ := physical_nonprimitive_components (d:=1) (L:=m) (u:=u)
    (by decide) hm (by decide : 0<48) hc j true true central base (letter48 w) hi hs hstep hret
  have labelled := fun r => quaternion_label_at_cycle_index (by omega : 0<1*m) hm j central w base he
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

theorem quaternion_tour_open_path (m k : Nat) (hm : 0<m) (hodd : m%2=1)
    (hc : Nat.Coprime m (1+3*k)) (high : Bool) :
    exists p : Fin (m*48) -> Physical (2*m),
      (forall i r,p i=p r -> i=r) ∧ (forall z,exists i,p i=z) ∧
      (forall (i : Fin (m*48)) (h : i.val+1<m*48),physicalStep (2*m) (2*k) (by omega) true
        (p i) (letter48 (QuaternionTours.word high) (fmod 48 i.val (by decide)))=p ⟨i.val+1,h⟩) := by
  have letters : List.ofFn (fun i => (letter48 (QuaternionTours.word high) i).val)=
      digits (QuaternionTours.word high) := by cases high <;> decide
  apply quaternion_primitive_tour_open_path (QuaternionTours.word high) m (2*k) _ hm hodd
    (QuaternionTours.primitive_return m k hodd hc high) _ letters
    (QuaternionTours.physical_return m k hm high)
  simpa only [Nat.mul_mod_right] using QuaternionTours.chart high

#print axioms quaternion_primitive_tour_open_path
#print axioms quaternion_tour_open_path
#print axioms recover_quaternion_label
#print axioms quaternion_label_at_cycle_index
end GillibertFairTraversal.PairedPhysicalLift
