import FairPairedPhysicalNonprimitiveCycles

namespace GillibertFairTraversal.PairedPhysicalLift
open GillibertFairTraversal.CyclicLift
open GillibertFairTraversal.PairedPrimeRouting

/- Canonical maps: no existential choice is used in either chart. -/
def canonicalPhysicalComponent {d L b : Nat} (hd : 0<d) (hL : 0<L) (hb : 0<b)
    (u j : Nat) (up : Bool) (base : Fin b -> Physical 2) (letter : Fin b -> Fin 3)
    (x : Prod (Fin d) (Fin (L*b))) : Physical (2*(d*L)) :=
  realize (componentVertex hd hL hb u base
    (fun i => prefixLift hb base letter (fibreEdge (Nat.mul_pos hd hL) j up) i.val) x)

def quotientComponentChart {d b : Nat} (hd : 0<d) (hb : 0<b) (j : Nat) (mid : Bool)
    (base : Fin b -> Physical 2) (letter : Fin b -> Fin 3)
    (x : Prod (Fin d) (Fin b)) : Physical (2*d) :=
  assemble (base x.2) (prefixLift hb base letter (fibreEdge hd (j%(2*d)) mid) x.2.val x.1)

theorem canonicalPhysicalComponent_injective {d L b u : Nat}
    (hd : 0<d) (hL : 0<L) (hb : 0<b) (hc : Nat.Coprime L u)
    (j : Nat) (up : Bool) (base : Fin b -> Physical 2) (letter : Fin b -> Fin 3)
    (hbaseInj : forall i k,base i=base k -> i=k) : forall x y,
    canonicalPhysicalComponent hd hL hb u j up base letter x=
      canonicalPhysicalComponent hd hL hb u j up base letter y -> x=y := by
  intro x y he
  exact componentVertex_injective hd hL hb hc base _ hbaseInj
    (fun i => prefixLift_injective hb base letter _
      (fun k => fibreEdge_injective (Nat.mul_pos hd hL) j up (base k) (letter k)) i.val)
    x y (realize_injective _ _ he)

theorem canonicalPhysicalComponent_surjective {d L b u : Nat}
    (hd : 0<d) (hL : 0<L) (hb : 0<b) (hc : Nat.Coprime L u)
    (j : Nat) (up : Bool) (base : Fin b -> Physical 2) (letter : Fin b -> Fin 3)
    (hbaseSurj : forall z,exists i,base i=z) : forall z,
    exists x,canonicalPhysicalComponent hd hL hb u j up base letter x=z := by
  intro z
  obtain ⟨x,hx⟩ := realize_surjective z
  obtain ⟨i,hi⟩ := componentVertex_surjective hd hL hb hc base _ hbaseSurj
    (fun i => prefixLift_surjective hb base letter _
      (fun k => fibreEdge_surjective (Nat.mul_pos hd hL) j up (base k) (letter k)) i.val) x
  exact ⟨i,(congrArg realize hi).trans hx⟩

theorem quotientComponentChart_injective {d b : Nat} (hd : 0<d) (hb : 0<b)
    (j : Nat) (mid : Bool) (base : Fin b -> Physical 2) (letter : Fin b -> Fin 3)
    (hbaseInj : forall i k,base i=base k -> i=k) : forall x y,
    quotientComponentChart hd hb j mid base letter x=quotientComponentChart hd hb j mid base letter y -> x=y := by
  rintro ⟨r,i⟩ ⟨s,k⟩ he
  have hh := realize_injective
    (base i,prefixLift hb base letter (fibreEdge hd (j%(2*d)) mid) i.val r)
    (base k,prefixLift hb base letter (fibreEdge hd (j%(2*d)) mid) k.val s) he
  have hi := hbaseInj i k (congrArg Prod.fst hh)
  subst k
  have hr := prefixLift_injective hb base letter _
    (fun t => fibreEdge_injective hd (j%(2*d)) mid (base t) (letter t)) i.val r s (congrArg Prod.snd hh)
  exact Prod.ext hr rfl

theorem quotientComponentChart_surjective {d b : Nat} (hd : 0<d) (hb : 0<b)
    (j : Nat) (mid : Bool) (base : Fin b -> Physical 2) (letter : Fin b -> Fin 3)
    (hbaseSurj : forall z,exists i,base i=z) : forall z,
    exists x,quotientComponentChart hd hb j mid base letter x=z := by
  intro z
  obtain ⟨i,hi⟩ := hbaseSurj (physicalProject (by decide : 0<2) z)
  obtain ⟨r,hr⟩ := prefixLift_surjective hb base letter _
    (fun t => fibreEdge_surjective hd (j%(2*d)) mid (base t) (letter t)) i.val (fibre z)
  refine ⟨(r,i),?_⟩
  unfold quotientComponentChart
  rw [hi,hr]
  exact (physical_fibre_coordinates d).1 z

theorem assemble_projects_to_component_quotient {d L : Nat} (hd : 0<d)
    (v : Physical 2) (x : Fin (d*L)) :
    physicalProject (Nat.mul_pos (by decide : 0<2) hd) (assemble v x)=
      assemble v (fmod d x.val hd) := by
  apply Subtype.ext
  apply Prod.ext
  . rfl
  . apply Prod.ext
    . change (v.val.2.1+6*x.val)%(3*(2*d))=v.val.2.1+6*(x.val%d)
      rw [show 3*(2*d)=6*d by omega]
      exact scaled_affine_mod (by decide : 0<6) hd ⟨v.val.2.1,v.property.2⟩ x.val
    . rfl

theorem physicalPrefix_projects {q q0 b : Nat} (hdiv : q0 ∣ q)
    (hq : 0<q) (hq0 : 0<q0) (hb : 0<b) (j : Nat) (up mid : Bool)
    (central : (if up then 3*q/2 else 0)%(3*q0)=(if mid then 3*q0/2 else 0)%(3*q0))
    (letter : Fin b -> Fin 3) (start : Physical q) (n : Nat) :
    physicalProject hq0 (physicalPrefix q j hq up hb letter start n)=
      physicalPrefix q0 (j%q0) hq0 mid hb letter (physicalProject hq0 start) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [physicalPrefix]
    rw [(bounded_physical_cover hdiv hq hq0 j up mid central).2.1,ih]

theorem central_quotient_to_base {d L : Nat} (up mid down : Bool)
    (centralBase : (if up then 3*(2*(d*L))/2 else 0)%6=(if down then 3 else 0)%6)
    (centralQuot : (if up then 3*(2*(d*L))/2 else 0)%(3*(2*d))=
      (if mid then 3*(2*d)/2 else 0)%(3*(2*d))) :
    (if mid then 3*(2*d)/2 else 0)%6=(if down then 3 else 0)%6 := by
  have hdvd : 6 ∣ 3*(2*d) := ⟨d,by omega⟩
  have hh := congrArg (fun x : Nat => x%6) centralQuot
  rw [Nat.mod_mod_of_dvd _ hdvd,Nat.mod_mod_of_dvd _ hdvd] at hh
  exact hh.symm.trans centralBase

theorem canonicalPhysicalComponent_as_prefix {d L b : Nat}
    (hd : 0<d) (hL : 0<L) (hb : 0<b) (u j : Nat) (up down : Bool)
    (centralBase : (if up then 3*(2*(d*L))/2 else 0)%6=(if down then 3 else 0)%6)
    (base : Fin b -> Physical 2) (letter : Fin b -> Fin 3)
    (hbaseStep : forall i,physicalStep 2 (j%2) (by decide) down (base i) (letter i)=
      base (fmod b (i.val+1) hb)) (r : Fin d) (s : Fin (L*b)) :
    canonicalPhysicalComponent hd hL hb u j up base letter (r,s)=
      physicalPrefix (2*(d*L)) j (Nat.mul_pos (by decide : 0<2) (Nat.mul_pos hd hL)) up hb letter
        (assemble (base ⟨0,hb⟩) (componentOrbit hd hL u (r,(decode hb s).1)))
        (decode hb s).2.val := by
  have hh := physicalPrefix_coordinates (Nat.mul_pos hd hL) hb j up down centralBase
    base letter hbaseStep (decode hb s).2.val (componentOrbit hd hL u (r,(decode hb s).1))
  simpa only [canonicalPhysicalComponent,realize,componentVertex,componentChart,fmod_fin_val] using hh.symm


theorem quotientComponentChart_as_prefix {d b : Nat} (hd : 0<d) (hb : 0<b)
    (j : Nat) (mid down : Bool)
    (centralLower : (if mid then 3*(2*d)/2 else 0)%6=(if down then 3 else 0)%6)
    (base : Fin b -> Physical 2) (letter : Fin b -> Fin 3)
    (hbaseStep : forall i,physicalStep 2 (j%2) (by decide) down (base i) (letter i)=
      base (fmod b (i.val+1) hb)) (r : Fin d) (i : Fin b) :
    quotientComponentChart hd hb j mid base letter (r,i)=
      physicalPrefix (2*d) (j%(2*d)) (Nat.mul_pos (by decide : 0<2) hd) mid hb letter
        (assemble (base ⟨0,hb⟩) r) i.val := by
  have hm : (j%(2*d))%2=j%2 := Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 2 d)
  have hs : forall i,physicalStep 2 ((j%(2*d))%2) (by decide) down (base i) (letter i)=
      base (fmod b (i.val+1) hb) := by
    intro i
    simpa only [hm] using hbaseStep i
  have hh := physicalPrefix_coordinates hd hb (j%(2*d)) mid down centralLower base letter hs i.val r
  simpa only [quotientComponentChart,fmod_fin_val] using hh.symm

theorem canonical_component_projects {d L b : Nat}
    (hd : 0<d) (hL : 0<L) (hb : 0<b) (u j : Nat) (up mid down : Bool)
    (centralBase : (if up then 3*(2*(d*L))/2 else 0)%6=(if down then 3 else 0)%6)
    (centralQuot : (if up then 3*(2*(d*L))/2 else 0)%(3*(2*d))=
      (if mid then 3*(2*d)/2 else 0)%(3*(2*d)))
    (base : Fin b -> Physical 2) (letter : Fin b -> Fin 3)
    (hbaseStep : forall i,physicalStep 2 (j%2) (by decide) down (base i) (letter i)=
      base (fmod b (i.val+1) hb)) (r : Fin d) (s : Fin (L*b)) :
    physicalProject (Nat.mul_pos (by decide : 0<2) hd)
      (canonicalPhysicalComponent hd hL hb u j up base letter (r,s))=
      quotientComponentChart hd hb j mid base letter (r,fmod b s.val hb) := by
  have hdiv : 2*d ∣ 2*(d*L) := ⟨L,by simp only [Nat.mul_assoc]⟩
  rw [canonicalPhysicalComponent_as_prefix hd hL hb u j up down centralBase base letter hbaseStep,
    physicalPrefix_projects hdiv (Nat.mul_pos (by decide : 0<2) (Nat.mul_pos hd hL))
      (Nat.mul_pos (by decide : 0<2) hd) hb j up mid centralQuot,
    assemble_projects_to_component_quotient hd]
  have hr : fmod d (componentOrbit hd hL u (r,(decode hb s).1)).val hd=r :=
    Fin.ext (componentOrbit_residue hd hL u _)
  rw [hr]
  exact (quotientComponentChart_as_prefix hd hb j mid down
    (central_quotient_to_base up mid down centralBase centralQuot)
    base letter hbaseStep r (decode hb s).2).symm

theorem canonical_projection_identifies_row_and_offset {d L b : Nat}
    (hd : 0<d) (hL : 0<L) (hb : 0<b) (u j : Nat) (up mid down : Bool)
    (centralBase : (if up then 3*(2*(d*L))/2 else 0)%6=(if down then 3 else 0)%6)
    (centralQuot : (if up then 3*(2*(d*L))/2 else 0)%(3*(2*d))=
      (if mid then 3*(2*d)/2 else 0)%(3*(2*d)))
    (base : Fin b -> Physical 2) (letter : Fin b -> Fin 3)
    (hbaseInj : forall i k,base i=base k -> i=k)
    (hbaseStep : forall i,physicalStep 2 (j%2) (by decide) down (base i) (letter i)=
      base (fmod b (i.val+1) hb)) (r t : Fin d) (s : Fin (L*b)) (i : Fin b) :
    (physicalProject (Nat.mul_pos (by decide : 0<2) hd)
      (canonicalPhysicalComponent hd hL hb u j up base letter (r,s))=
      quotientComponentChart hd hb j mid base letter (t,i)) <->
      r=t /\ fmod b s.val hb=i := by
  rw [canonical_component_projects hd hL hb u j up mid down centralBase centralQuot base letter hbaseStep]
  constructor
  . intro he
    have hh := quotientComponentChart_injective hd hb j mid base letter hbaseInj _ _ he
    exact ⟨congrArg (fun x : Prod (Fin d) (Fin b) => x.1) hh,
      congrArg (fun x : Prod (Fin d) (Fin b) => x.2) hh⟩
  . rintro ⟨hr,hi⟩
    rw [hr,hi]

def inQuotientComponent {d b : Nat} (hd : 0<d) (hb : 0<b) (j : Nat) (mid : Bool)
    (base : Fin b -> Physical 2) (letter : Fin b -> Fin 3) (r : Fin d) (v : Physical (2*d)) : Prop :=
  exists i, v=quotientComponentChart hd hb j mid base letter (r,i)

theorem canonical_projected_component_iff {d L b : Nat}
    (hd : 0<d) (hL : 0<L) (hb : 0<b) (u j : Nat) (up mid down : Bool)
    (centralBase : (if up then 3*(2*(d*L))/2 else 0)%6=(if down then 3 else 0)%6)
    (centralQuot : (if up then 3*(2*(d*L))/2 else 0)%(3*(2*d))=
      (if mid then 3*(2*d)/2 else 0)%(3*(2*d)))
    (base : Fin b -> Physical 2) (letter : Fin b -> Fin 3)
    (hbaseInj : forall i k,base i=base k -> i=k)
    (hbaseStep : forall i,physicalStep 2 (j%2) (by decide) down (base i) (letter i)=
      base (fmod b (i.val+1) hb)) (x : Prod (Fin d) (Fin (L*b))) (r : Fin d) :
    inQuotientComponent hd hb j mid base letter r
      (physicalProject (Nat.mul_pos (by decide : 0<2) hd)
        (canonicalPhysicalComponent hd hL hb u j up base letter x)) <-> x.1=r := by
  constructor
  . rintro ⟨i,hi⟩
    exact ((canonical_projection_identifies_row_and_offset hd hL hb u j up mid down
      centralBase centralQuot base letter hbaseInj hbaseStep x.1 r x.2 i).mp hi).1
  . intro hr
    refine ⟨fmod b x.2.val hb,?_⟩
    exact (canonical_projection_identifies_row_and_offset hd hL hb u j up mid down
      centralBase centralQuot base letter hbaseInj hbaseStep x.1 r x.2 _).mpr ⟨hr,rfl⟩


theorem canonicalPhysicalComponent_cycle {d L b u : Nat}
    (hd : 0<d) (hL : 0<L) (hb : 0<b) (j : Nat) (up down : Bool)
    (centralBase : (if up then 3*(2*(d*L))/2 else 0)%6=(if down then 3 else 0)%6)
    (base : Fin b -> Physical 2) (letter : Fin b -> Fin 3)
    (hbaseStep : forall i,physicalStep 2 (j%2) (by decide) down (base i) (letter i)=
      base (fmod b (i.val+1) hb))
    (returnZero : fibre (physicalPrefix (2*(d*L)) j
      (Nat.mul_pos (by decide : 0<2) (Nat.mul_pos hd hL)) up hb letter
      (assemble (base ⟨0,hb⟩) ⟨0,Nat.mul_pos hd hL⟩) b)=
      fmod (d*L) (d*u) (Nat.mul_pos hd hL))
    (r : Fin d) (s : Fin (L*b)) :
    PhysicalAdj (2*(d*L)) j (Nat.mul_pos (by decide : 0<2) (Nat.mul_pos hd hL)) up
      (canonicalPhysicalComponent hd hL hb u j up base letter (r,s))
      (canonicalPhysicalComponent hd hL hb u j up base letter
        (r,intTranslate (L*b) (Nat.mul_pos hL hb) 1 s)) := by
  have hh := physicalPrefix_coordinates (Nat.mul_pos hd hL) hb j up down centralBase
    base letter hbaseStep b ⟨0,Nat.mul_pos hd hL⟩
  have hf := congrArg fibre hh
  rw [((physical_fibre_coordinates (d*L)).2 _ _).2] at hf
  have hz := hf.symm.trans returnZero
  have hturn := fibrePrefix_return_of_zero (Nat.mul_pos hd hL) hb j up base letter hz
  unfold canonicalPhysicalComponent
  apply realize_adj (Nat.mul_pos hd hL) j up down centralBase
  apply componentVertex_actual_cycle hd hL hb u base _
    (skewAdj (physicalStep 2 (j%2) (by decide) down) (fibreEdge (Nat.mul_pos hd hL) j up))
    ?_ ?_ r s
  . intro i hi x
    refine ⟨letter i,?_⟩
    apply Prod.ext
    . have hh := hbaseStep i
      have hm1 : fmod b (i.val+1) hb=⟨i.val+1,hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
      exact (hh.trans (congrArg base hm1)).symm
    . change prefixLift hb base letter (fibreEdge (Nat.mul_pos hd hL) j up) (i.val+1) x =
        fibreEdge (Nat.mul_pos hd hL) j up (base i) (letter i)
          (prefixLift hb base letter (fibreEdge (Nat.mul_pos hd hL) j up) i.val x)
      simp only [prefixLift,fmod_fin_val]
  . intro i hi x
    refine ⟨letter i,?_⟩
    apply Prod.ext
    . have hh := hbaseStep i
      have hm1 : fmod b (i.val+1) hb=⟨0,hb⟩ := by
        apply Fin.ext
        change (i.val+1)%b=0
        rw [hi,Nat.mod_self]
      exact (hh.trans (congrArg base hm1)).symm
    . change addMod (d*L) (Nat.mul_pos hd hL) x (d*u)=
        fibreEdge (Nat.mul_pos hd hL) j up (base i) (letter i)
          (prefixLift hb base letter (fibreEdge (Nat.mul_pos hd hL) j up) i.val x)
      have he := (congrArg (fun n => prefixLift hb base letter
        (fibreEdge (Nat.mul_pos hd hL) j up) n x) hi).trans (hturn x)
      simpa only [prefixLift,fmod_fin_val] using he.symm

theorem canonical_physical_component_partition {d L b u : Nat}
    (hd : 0<d) (hL : 0<L) (hb : 0<b) (hc : Nat.Coprime L u)
    (j : Nat) (up mid down : Bool)
    (centralBase : (if up then 3*(2*(d*L))/2 else 0)%6=(if down then 3 else 0)%6)
    (centralQuot : (if up then 3*(2*(d*L))/2 else 0)%(3*(2*d))=
      (if mid then 3*(2*d)/2 else 0)%(3*(2*d)))
    (base : Fin b -> Physical 2) (letter : Fin b -> Fin 3)
    (hbaseInj : forall i k,base i=base k -> i=k)
    (hbaseSurj : forall z,exists i,base i=z)
    (hbaseStep : forall i,physicalStep 2 (j%2) (by decide) down (base i) (letter i)=
      base (fmod b (i.val+1) hb))
    (returnZero : fibre (physicalPrefix (2*(d*L)) j
      (Nat.mul_pos (by decide : 0<2) (Nat.mul_pos hd hL)) up hb letter
      (assemble (base ⟨0,hb⟩) ⟨0,Nat.mul_pos hd hL⟩) b)=
      fmod (d*L) (d*u) (Nat.mul_pos hd hL)) :
    (forall x y,canonicalPhysicalComponent hd hL hb u j up base letter x=
      canonicalPhysicalComponent hd hL hb u j up base letter y -> x=y) /\
    (forall z,exists x,canonicalPhysicalComponent hd hL hb u j up base letter x=z) /\
    (forall r s,PhysicalAdj (2*(d*L)) j (Nat.mul_pos (by decide : 0<2) (Nat.mul_pos hd hL)) up
      (canonicalPhysicalComponent hd hL hb u j up base letter (r,s))
      (canonicalPhysicalComponent hd hL hb u j up base letter
        (r,intTranslate (L*b) (Nat.mul_pos hL hb) 1 s))) /\
    (forall r s,physicalProject (Nat.mul_pos (by decide : 0<2) hd)
      (canonicalPhysicalComponent hd hL hb u j up base letter (r,s))=
      quotientComponentChart hd hb j mid base letter (r,fmod b s.val hb)) /\
    (forall x r,inQuotientComponent hd hb j mid base letter r
      (physicalProject (Nat.mul_pos (by decide : 0<2) hd)
        (canonicalPhysicalComponent hd hL hb u j up base letter x)) <-> x.1=r) := by
  exact ⟨canonicalPhysicalComponent_injective hd hL hb hc j up base letter hbaseInj,
    canonicalPhysicalComponent_surjective hd hL hb hc j up base letter hbaseSurj,
    canonicalPhysicalComponent_cycle hd hL hb j up down centralBase base letter hbaseStep returnZero,
    canonical_component_projects hd hL hb u j up mid down centralBase centralQuot base letter hbaseStep,
    canonical_projected_component_iff hd hL hb u j up mid down centralBase centralQuot
      base letter hbaseInj hbaseStep⟩

#print axioms canonicalPhysicalComponent_cycle
#print axioms canonical_physical_component_partition

#print axioms canonical_component_projects
#print axioms canonical_projection_identifies_row_and_offset
#print axioms canonical_projected_component_iff

#print axioms canonicalPhysicalComponent_injective
#print axioms canonicalPhysicalComponent_surjective
#print axioms quotientComponentChart_injective
#print axioms quotientComponentChart_surjective
#print axioms assemble_projects_to_component_quotient
#print axioms physicalPrefix_projects
#print axioms canonicalPhysicalComponent_as_prefix
end GillibertFairTraversal.PairedPhysicalLift
