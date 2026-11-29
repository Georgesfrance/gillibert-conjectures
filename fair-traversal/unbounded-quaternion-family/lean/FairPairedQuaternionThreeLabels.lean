import FairPairedQuaternionThreeRoute

namespace GillibertFairTraversal.PairedPhysicalLift.QuaternionThree
open PairedPrimeRouting CyclicLift PairedBackwardArc
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

theorem next48_eq (s : Fin 48) : next48 s=intTranslate 48 (by decide) 1 s := by
  rw [show (1:Int)=((1:Nat):Int) from rfl,intTranslate_nat]
  rfl

theorem quotient_forward_cycle (k r : Fin 3) (i : Fin 48) :
    physicalStep 6 (2*k.val) (by decide) true (quotient k (r,i)) (letter48 tour i)=
      quotient k (r,next48 i) := by
  by_cases h : i.val+1<48
  · change physicalStep 6 (2*k.val) (by decide) true
        (physicalPrefix 6 (2*k.val) (by decide) true (by decide) (letter48 tour) (assemble (base 0) r) i.val)
        (letter48 tour i)=physicalPrefix 6 (2*k.val) (by decide) true (by decide) (letter48 tour)
          (assemble (base 0) r) ((i.val+1)%48)
    rw [Nat.mod_eq_of_lt h,physicalPrefix]
    have hi : fmod 48 i.val (by decide)=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    rw [hi]
  · have hi : i=(47:Fin 48) := Fin.ext (by omega)
    rw [hi]
    have close : ∀ k r : Fin 3,physicalStep 6 (2*k.val) (by decide) true
        (quotient k (r,47)) (letter48 tour 47)=quotient k (r,0) := by decide
    exact close k r

theorem quotient_cycle (k r : Fin 3) (i : Fin 48) :
    physicalStep 6 (2*k.val) (by decide) true (qv k (r,i)) (cycleLetter k r i)=qv k (r,next48 i) := by
  cases hb : backward k r
  · simpa only [qv,cycleLetter,hb,orient,Bool.false_eq_true,if_false] using quotient_forward_cycle k (owner k r) i
  · have h := quotient_forward_cycle k (owner k r) (next48 i).rev
    have hx : next48 (next48 i).rev=i.rev := by
      simpa only [next48_eq] using rev_cyclic (by decide : 0<48) i
    rw [hx] at h
    have hh := congrArg (fun z => physicalStep 6 (2*k.val) (by decide) true z
      (letter48 tour (next48 i).rev)) h
    rw [physical_colours_involutive (by decide) (2*k.val) true (fun _ => ⟨3,rfl⟩)] at hh
    simpa only [qv,cycleLetter,hb,orient,if_true] using hh.symm

theorem vertex_projects (L j : Nat) (odd : L%2=1) (hj : j%2=0) (r : Fin 3) (s : Fin (L*48)) :
    physicalProject (by decide : 0<6) (vertex L j (by omega) (r,s))=
      qv (phase j) (r,fmod 48 s.val (by decide)) := by
  have hs : ∀ i,physicalStep 2 (j%2) (by decide) true (base i) (letter48 tour i)=
      base (fmod 48 (i.val+1) (by decide)) := by
    rw [hj]
    exact fun i => (base_facts.2.2.2 i).trans (congrArg base (Fin.ext rfl))
  have h := canonical_component_projects (d:=3) (L:=L) (b:=48)
    (by decide) (by omega) (by decide) (unit L) j true true true
    (central_base L odd) (central_quot L odd) base (letter48 tour) hs
    (owner (phase j) r) (orient (backward (phase j) r) s)
  unfold qv
  rw [quotient_eq]
  simpa only [vertex,quotientComponentChart,phase_eq j hj,
    show 2*(phase j).val%6=2*(phase j).val by have := (phase j).isLt; omega,
    orient_remainder L (by omega)] using h

theorem recover_six_label (L j : Nat) (odd : L%2=1) (hj : j%2=0)
    (x y : Physical (2*(3*L))) (a : Fin 3)
    (adj : PhysicalAdj (2*(3*L)) j (by omega) true x y)
    (label : physicalStep 6 (2*(phase j).val) (by decide) true
      (physicalProject (by decide) x) a=physicalProject (by decide) y) :
    physicalStep (2*(3*L)) j (by omega) true x a=y := by
  obtain ⟨c,hc⟩ := adj
  have commute := (bounded_physical_cover (q:=2*(3*L)) (q₀:=6) ⟨L,by omega⟩ (by omega)
    (by decide) j true true (central_quot L odd)).2.1 x c
  rw [hc,phase_eq j hj] at commute
  have eqn := label.trans commute
  have same := physical_step_colour_injective 3 (2*(phase j).val) (by decide) true
    (physicalProject (by decide) x) a c eqn
  exact same ▸ hc

theorem shifted_remainder (L : Nat) (_hL : 0<L) (a : Nat) (s : Fin (L*48)) :
    fmod 48 (intTranslate (L*48) (by omega) (a:Int) s).val (by decide)=
      fmod 48 (s.val+a) (by decide) := by
  rw [intTranslate_nat]
  apply Fin.ext
  exact Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left 48 L)

theorem selected_port (L j : Nat) (odd : L%2=1) (hj : j%2=0) (r : Fin 3) (a : Fin (L*48))
    (ha : physicalProject (by decide : 0<6) (vertex L j (by omega) (r,a))=entry (phase j) r) :
    a.val%48=(entryIndex (phase j) r).val := by
  rw [vertex_projects L j odd hj] at ha
  exact congrArg (fun z : Fin 3 × Fin 48 => z.2.val) (qv_injective _ _ _ ha)

theorem row_label (L j : Nat) (odd : L%2=1) (hj : j%2=0)
    (r : Fin 3) (a : Fin (L*48)) (ha : a.val%48=(entryIndex (phase j) r).val)
    (t : Fin (L*48)) (ht : t.val+1<L*48)
    (adj : PhysicalAdj (2*(3*L)) j (by omega) true
      (vertex L j (by omega) (r,intTranslate (L*48) (by omega) (a.val:Int) t))
      (vertex L j (by omega) (r,intTranslate (L*48) (by omega) (a.val:Int) ⟨t.val+1,ht⟩))) :
    physicalStep (2*(3*L)) j (by omega) true
      (vertex L j (by omega) (r,intTranslate (L*48) (by omega) (a.val:Int) t))
      (cycleLetter (phase j) r (fmod 48 (t.val+(entryIndex (phase j) r).val) (by decide)))=
      vertex L j (by omega) (r,intTranslate (L*48) (by omega) (a.val:Int) ⟨t.val+1,ht⟩) := by
  apply recover_six_label L j odd hj _ _ _ adj
  rw [vertex_projects L j odd hj,vertex_projects L j odd hj,shifted_remainder L (by omega),shifted_remainder L (by omega)]
  have ix : fmod 48 (t.val+a.val) (by decide)=fmod 48 (t.val+(entryIndex (phase j) r).val) (by decide) :=
    Fin.ext (by change (t.val+a.val)%48=(t.val+(entryIndex (phase j) r).val)%48; omega)
  have nx : fmod 48 (t.val+1+a.val) (by decide)=next48 (fmod 48 (t.val+a.val) (by decide)) :=
    Fin.ext (by change (t.val+1+a.val)%48=( (t.val+a.val)%48+1)%48; omega)
  rw [nx,←ix]
  exact quotient_cycle (phase j) r _

#print axioms quotient_forward_cycle
#print axioms quotient_cycle
#print axioms vertex_projects
#print axioms row_label
end GillibertFairTraversal.PairedPhysicalLift.QuaternionThree
