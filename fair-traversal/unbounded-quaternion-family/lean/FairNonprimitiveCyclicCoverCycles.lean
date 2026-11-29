import FairIntegerVoltageCover

namespace GillibertFairTraversal.CyclicLift

/- Nonprimitive translation: m=d*L, v=d*u. Every residue modulo d is
one orbit of length L when u is coprime to L. No finite orbit assumption. -/

theorem affine_scaled_bound {d L : Nat} (_hd : 0 < d) (r : Fin d) (z : Fin L) :
    r.val+d*z.val < d*L := by
  have hh := Nat.mul_le_mul_left d (Nat.succ_le_of_lt z.isLt)
  rw [Nat.mul_succ] at hh
  have := r.isLt
  omega

def componentOrbit {d L : Nat} (hd : 0 < d) (hL : 0 < L) (u : Nat)
    (x : Prod (Fin d) (Fin L)) : Fin (d*L) :=
  ⟨x.1.val+d*(orbit L u hL x.2).val,affine_scaled_bound hd x.1 _⟩

theorem componentOrbit_residue {d L : Nat} (hd : 0 < d) (hL : 0 < L) (u : Nat)
    (x : Prod (Fin d) (Fin L)) : (componentOrbit hd hL u x).val%d=x.1.val := by
  change (x.1.val+d*(orbit L u hL x.2).val)%d=x.1.val
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt x.1.isLt]

theorem componentOrbit_injective {d L u : Nat} (hd : 0 < d) (hL : 0 < L)
    (hc : Nat.Coprime L u) : forall x y,
    componentOrbit hd hL u x=componentOrbit hd hL u y -> x=y := by
  intro x y he
  have hr := congrArg (fun z : Fin (d*L) => z.val%d) he
  rw [componentOrbit_residue,componentOrbit_residue] at hr
  have hfirst : x.1=y.1 := Fin.ext hr
  have hv := congrArg Fin.val he
  change x.1.val+d*(orbit L u hL x.2).val=y.1.val+d*(orbit L u hL y.2).val at hv
  rw [hr] at hv
  have hh : d*(orbit L u hL x.2).val=d*(orbit L u hL y.2).val := Nat.add_left_cancel hv
  have hvv : (orbit L u hL x.2).val=(orbit L u hL y.2).val := Nat.eq_of_mul_eq_mul_left hd hh
  exact Prod.ext hfirst (orbit_injective hL hc _ _ (Fin.ext hvv))

theorem componentOrbit_surjective {d L u : Nat} (hd : 0 < d) (hL : 0 < L)
    (hc : Nat.Coprime L u) : forall z,exists x,componentOrbit hd hL u x=z := by
  intro z
  let r : Fin d := fmod d z.val hd
  let s : Fin L := ⟨z.val/d,(Nat.div_lt_iff_lt_mul hd).mpr (by
    have := z.isLt
    simpa only [Nat.mul_comm] using this)⟩
  obtain ⟨j,hj⟩ := orbit_surjective hL hc s
  refine ⟨(r,j),?_⟩
  apply Fin.ext
  change z.val%d+d*(orbit L u hL j).val=z.val
  rw [hj]
  exact Nat.mod_add_div _ _

theorem scaled_affine_mod {d L : Nat} (hd : 0 < d) (hL : 0 < L)
    (r : Fin d) (z : Nat) : (r.val+d*z)%(d*L)=r.val+d*(z%L) := by
  have he : r.val+d*z=(r.val+d*(z%L))+(d*L)*(z/L) := by
    calc
      r.val+d*z=r.val+d*(z%L+L*(z/L)) :=
        congrArg (fun a => r.val+d*a) (Nat.mod_add_div z L).symm
      _ = (r.val+d*(z%L))+(d*L)*(z/L) := by
        rw [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  rw [he,Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (affine_scaled_bound hd r (fmod L z hL))

theorem componentOrbit_successor {d L : Nat} (hd : 0 < d) (hL : 0 < L)
    (u : Nat) (r : Fin d) (j : Fin L) :
    componentOrbit hd hL u (r,fmod L (j.val+1) hL)=
      addMod (d*L) (Nat.mul_pos hd hL) (componentOrbit hd hL u (r,j)) (d*u) := by
  have hh := orbit_successor (v:=u) hL j
  apply Fin.ext
  change r.val+d*(orbit L u hL (fmod L (j.val+1) hL)).val=
    (r.val+d*(orbit L u hL j).val+d*u)%(d*L)
  rw [hh]
  change r.val+d*(((orbit L u hL j).val+u)%L)=
    (r.val+d*(orbit L u hL j).val+d*u)%(d*L)
  rw [Nat.add_assoc,<-Nat.mul_add,scaled_affine_mod hd hL]

theorem exact_nonprimitive_gcd {d L u : Nat} (hc : Nat.Coprime L u) :
    Nat.gcd (d*L) (d*u)=d := by
  rw [Nat.gcd_mul_left,hc,Nat.mul_one]

theorem nonprimitive_parameters (m v : Nat) (hm : 0 < m) :
    exists d L u, d=Nat.gcd m v /\ 0<d /\ 0<L /\
      m=d*L /\ v=d*u /\ Nat.Coprime L u := by
  have hd := Nat.gcd_pos_of_pos_left v hm
  have hL := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m v)) hd
  exact ⟨Nat.gcd m v,m/Nat.gcd m v,v/Nat.gcd m v,rfl,hd,hL,
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left m v)).symm,
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right m v)).symm,
    Nat.coprime_div_gcd_div_gcd hd⟩


def componentChart {B : Type} {d L b : Nat} (hd : 0 < d) (hL : 0 < L)
    (u : Nat) (base : Fin b -> B) (transport : Fin b -> Fin (d*L) -> Fin (d*L))
    (x : Prod (Fin d) (Prod (Fin L) (Fin b))) : Prod B (Fin (d*L)) :=
  (base x.2.2,transport x.2.2 (componentOrbit hd hL u (x.1,x.2.1)))

theorem componentChart_injective {B : Type} {d L b u : Nat}
    (hd : 0 < d) (hL : 0 < L) (hc : Nat.Coprime L u)
    (base : Fin b -> B) (transport : Fin b -> Fin (d*L) -> Fin (d*L))
    (hbase : forall i j,base i=base j -> i=j)
    (htrans : forall i x y,transport i x=transport i y -> x=y) : forall x y,
    componentChart hd hL u base transport x=componentChart hd hL u base transport y -> x=y := by
  intro x y he
  have hi := hbase x.2.2 y.2.2 (congrArg Prod.fst he)
  have hs := congrArg Prod.snd he
  change transport x.2.2 (componentOrbit hd hL u (x.1,x.2.1))=
    transport y.2.2 (componentOrbit hd hL u (y.1,y.2.1)) at hs
  rw [<-hi] at hs
  have ho := componentOrbit_injective hd hL hc _ _ (htrans x.2.2 _ _ hs)
  have hr : x.1=y.1 := congrArg (fun z : Prod (Fin d) (Fin L) => z.1) ho
  have hj : x.2.1=y.2.1 := congrArg (fun z : Prod (Fin d) (Fin L) => z.2) ho
  exact Prod.ext hr (Prod.ext hj hi)

theorem componentChart_surjective {B : Type} {d L b u : Nat}
    (hd : 0 < d) (hL : 0 < L) (hc : Nat.Coprime L u)
    (base : Fin b -> B) (transport : Fin b -> Fin (d*L) -> Fin (d*L))
    (hbase : forall z,exists i,base i=z)
    (htrans : forall i z,exists x,transport i x=z) : forall z,
    exists x,componentChart hd hL u base transport x=z := by
  intro z
  obtain ⟨i,hi⟩ := hbase z.1
  obtain ⟨x,hx⟩ := htrans i z.2
  obtain ⟨⟨r,j⟩,hj⟩ := componentOrbit_surjective hd hL hc x
  refine ⟨(r,(j,i)),?_⟩
  apply Prod.ext
  . exact hi
  . change transport i (componentOrbit hd hL u (r,j))=z.2
    rw [hj,hx]

def componentVertex {B : Type} {d L b : Nat} (hd : 0 < d) (hL : 0 < L)
    (hb : 0 < b) (u : Nat) (base : Fin b -> B)
    (transport : Fin b -> Fin (d*L) -> Fin (d*L))
    (x : Prod (Fin d) (Fin (L*b))) : Prod B (Fin (d*L)) :=
  componentChart hd hL u base transport (x.1,decode hb x.2)

theorem componentVertex_injective {B : Type} {d L b u : Nat}
    (hd : 0 < d) (hL : 0 < L) (hb : 0 < b) (hc : Nat.Coprime L u)
    (base : Fin b -> B) (transport : Fin b -> Fin (d*L) -> Fin (d*L))
    (hbase : forall i j,base i=base j -> i=j)
    (htrans : forall i x y,transport i x=transport i y -> x=y) : forall x y,
    componentVertex hd hL hb u base transport x=componentVertex hd hL hb u base transport y -> x=y := by
  intro x y he
  have hh := componentChart_injective hd hL hc base transport hbase htrans _ _ he
  have hr : x.1=y.1 := congrArg (fun z : Prod (Fin d) (Prod (Fin L) (Fin b)) => z.1) hh
  apply Prod.ext hr
  have hf := congrArg flatten (congrArg Prod.snd hh)
  simpa only [flatten_decode] using hf

theorem componentVertex_surjective {B : Type} {d L b u : Nat}
    (hd : 0 < d) (hL : 0 < L) (hb : 0 < b) (hc : Nat.Coprime L u)
    (base : Fin b -> B) (transport : Fin b -> Fin (d*L) -> Fin (d*L))
    (hbase : forall z,exists i,base i=z)
    (htrans : forall i z,exists x,transport i x=z) : forall z,
    exists x,componentVertex hd hL hb u base transport x=z := by
  intro z
  obtain ⟨⟨r,x⟩,hx⟩ := componentChart_surjective hd hL hc base transport hbase htrans z
  refine ⟨(r,flatten x),?_⟩
  simpa only [componentVertex,decode_flatten] using hx

theorem componentChart_actual_step {B : Type} {d L b : Nat}
    (hd : 0 < d) (hL : 0 < L) (hb : 0 < b) (u : Nat)
    (base : Fin b -> B) (transport : Fin b -> Fin (d*L) -> Fin (d*L))
    (Adj : Prod B (Fin (d*L)) -> Prod B (Fin (d*L)) -> Prop)
    (hinner : forall (i : Fin b) (hi : i.val+1 < b) x,
      Adj (base i,transport i x) (base ⟨i.val+1,hi⟩,transport ⟨i.val+1,hi⟩ x))
    (hseam : forall (i : Fin b),i.val+1=b -> forall x,
      Adj (base i,transport i x) (base ⟨0,hb⟩,transport ⟨0,hb⟩ (addMod (d*L) (Nat.mul_pos hd hL) x (d*u))))
    (r : Fin d) (x : Prod (Fin L) (Fin b)) :
    Adj (componentChart hd hL u base transport (r,x))
      (componentChart hd hL u base transport (r,gridNext hL hb x)) := by
  unfold gridNext
  split
  next hi => exact hinner x.2 hi _
  next hi =>
    have hh : x.2.val+1=b := by have := x.2.isLt; omega
    have hs := hseam x.2 hh (componentOrbit hd hL u (r,x.1))
    simpa only [componentChart,componentOrbit_successor] using hs

theorem componentVertex_actual_cycle {B : Type} {d L b : Nat}
    (hd : 0 < d) (hL : 0 < L) (hb : 0 < b) (u : Nat)
    (base : Fin b -> B) (transport : Fin b -> Fin (d*L) -> Fin (d*L))
    (Adj : Prod B (Fin (d*L)) -> Prod B (Fin (d*L)) -> Prop)
    (hinner : forall (i : Fin b) (hi : i.val+1 < b) x,
      Adj (base i,transport i x) (base ⟨i.val+1,hi⟩,transport ⟨i.val+1,hi⟩ x))
    (hseam : forall (i : Fin b),i.val+1=b -> forall x,
      Adj (base i,transport i x) (base ⟨0,hb⟩,transport ⟨0,hb⟩ (addMod (d*L) (Nat.mul_pos hd hL) x (d*u))))
    (r : Fin d) (j : Fin (L*b)) :
    Adj (componentVertex hd hL hb u base transport (r,j))
      (componentVertex hd hL hb u base transport (r,intTranslate (L*b) (Nat.mul_pos hL hb) 1 j)) := by
  have hh : intTranslate (L*b) (Nat.mul_pos hL hb) 1 j=
      fmod (L*b) (j.val+1) (Nat.mul_pos hL hb) := by
    rw [show (1 : Int)=((1 : Nat) : Int) from rfl,intTranslate_nat]
    rfl
  rw [hh]
  unfold componentVertex
  rw [decode_successor]
  exact componentChart_actual_step hd hL hb u base transport Adj hinner hseam r _

theorem transport_nonprimitive_cover_components {B : Type} {d L b u : Nat}
    (hd : 0 < d) (hL : 0 < L) (hb : 0 < b) (hc : Nat.Coprime L u)
    (base : Fin b -> B) (transport : Fin b -> Fin (d*L) -> Fin (d*L))
    (hbaseInj : forall i j,base i=base j -> i=j)
    (hbaseSurj : forall z,exists i,base i=z)
    (htransInj : forall i x y,transport i x=transport i y -> x=y)
    (htransSurj : forall i z,exists x,transport i x=z)
    (Adj : Prod B (Fin (d*L)) -> Prod B (Fin (d*L)) -> Prop)
    (hinner : forall (i : Fin b) (hi : i.val+1 < b) x,
      Adj (base i,transport i x) (base ⟨i.val+1,hi⟩,transport ⟨i.val+1,hi⟩ x))
    (hseam : forall (i : Fin b),i.val+1=b -> forall x,
      Adj (base i,transport i x) (base ⟨0,hb⟩,transport ⟨0,hb⟩ (addMod (d*L) (Nat.mul_pos hd hL) x (d*u)))) :
    exists vertex : Prod (Fin d) (Fin (L*b)) -> Prod B (Fin (d*L)),
      (forall x y,vertex x=vertex y -> x=y) /\
      (forall z,exists x,vertex x=z) /\
      (forall r j,Adj (vertex (r,j)) (vertex (r,intTranslate (L*b) (Nat.mul_pos hL hb) 1 j))) /\
      (forall r j,(vertex (r,j)).1=base (fmod b j.val hb)) := by
  refine ⟨componentVertex hd hL hb u base transport,
    componentVertex_injective hd hL hb hc base transport hbaseInj htransInj,
    componentVertex_surjective hd hL hb hc base transport hbaseSurj htransSurj,?_,?_⟩
  . exact componentVertex_actual_cycle hd hL hb u base transport Adj hinner hseam
  . intro r j
    rfl


theorem componentOrbit_component_iff {d L u : Nat} (hd : 0 < d) (hL : 0 < L)
    (hc : Nat.Coprime L u) (r : Fin d) (z : Fin (d*L)) :
    (exists j,componentOrbit hd hL u (r,j)=z) <-> z.val%d=r.val := by
  constructor
  . intro h
    obtain ⟨j,hj⟩ := h
    rw [<-hj,componentOrbit_residue]
  . intro h
    obtain ⟨⟨r',j⟩,hj⟩ := componentOrbit_surjective hd hL hc z
    have hr : r'=r := by
      apply Fin.ext
      rw [<-hj,componentOrbit_residue] at h
      exact h
    subst r'
    exact ⟨j,hj⟩

/-- The actual skew-cover factor has exactly d disjoint cyclic rows, each of
length L*b. Its global bijection and adjacency are derived, not hypotheses.
The result has the exact input type of long_arc_splice/lift_certified_component_route. -/
theorem skew_cover_nonprimitive_components {B C : Type} {d L b u : Nat}
    (hd : 0 < d) (hL : 0 < L) (hb : 0 < b) (hc : Nat.Coprime L u)
    (base : Fin b -> B) (letter : Fin b -> C)
    (baseStep : B -> C -> B) (edgeLift : B -> C -> Fin (d*L) -> Fin (d*L))
    (hbaseInj : forall i j,base i=base j -> i=j)
    (hbaseSurj : forall z,exists i,base i=z)
    (hbaseStep : forall i,baseStep (base i) (letter i)=base (fmod b (i.val+1) hb))
    (hEdgeInj : forall i x y,edgeLift (base i) (letter i) x=edgeLift (base i) (letter i) y -> x=y)
    (hEdgeSurj : forall i z,exists x,edgeLift (base i) (letter i) x=z)
    (hturn : forall x,prefixLift hb base letter edgeLift b x=
      addMod (d*L) (Nat.mul_pos hd hL) x (d*u)) :
    exists vertex : Prod (Fin d) (Fin (L*b)) -> Prod B (Fin (d*L)),
      (forall x y,vertex x=vertex y -> x=y) /\
      (forall z,exists x,vertex x=z) /\
      (forall r j,skewAdj baseStep edgeLift (vertex (r,j))
        (vertex (r,intTranslate (L*b) (Nat.mul_pos hL hb) 1 j))) /\
      (forall r j,(vertex (r,j)).1=base (fmod b j.val hb)) := by
  let transport := fun i : Fin b => prefixLift hb base letter edgeLift i.val
  apply transport_nonprimitive_cover_components hd hL hb hc base transport hbaseInj hbaseSurj
    (fun i => prefixLift_injective hb base letter edgeLift hEdgeInj i.val)
    (fun i => prefixLift_surjective hb base letter edgeLift hEdgeSurj i.val)
    (skewAdj baseStep edgeLift)
  . intro i hi x
    refine ⟨letter i,?_⟩
    apply Prod.ext
    . have hh := hbaseStep i
      have hm1 : fmod b (i.val+1) hb=⟨i.val+1,hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
      exact (hh.trans (congrArg base hm1)).symm
    . change prefixLift hb base letter edgeLift (i.val+1) x =
        edgeLift (base i) (letter i) (prefixLift hb base letter edgeLift i.val x)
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
    . change addMod (d*L) (Nat.mul_pos hd hL) x (d*u) = edgeLift (base i) (letter i)
        (prefixLift hb base letter edgeLift i.val x)
      have hh := (congrArg (fun n => prefixLift hb base letter edgeLift n x) hi).trans (hturn x)
      simpa only [prefixLift,fmod_fin_val] using hh.symm

theorem componentVertex_start_residue {B C : Type} {d L b : Nat}
    (hd : 0 < d) (hL : 0 < L) (hb : 0 < b) (u : Nat)
    (base : Fin b -> B) (letter : Fin b -> C)
    (edgeLift : B -> C -> Fin (d*L) -> Fin (d*L)) (r : Fin d) (j : Fin L) :
    (componentVertex hd hL hb u base
      (fun i => prefixLift hb base letter edgeLift i.val)
      (r,flatten (j,⟨0,hb⟩))).2.val%d=r.val := by
  unfold componentVertex
  rw [decode_flatten]
  exact componentOrbit_residue hd hL u (r,j)

#print axioms skew_cover_nonprimitive_components
#print axioms componentOrbit_component_iff
#print axioms componentVertex_start_residue

#print axioms transport_nonprimitive_cover_components

#print axioms componentOrbit_injective
#print axioms componentOrbit_surjective
#print axioms componentOrbit_successor
#print axioms exact_nonprimitive_gcd
#print axioms nonprimitive_parameters
end GillibertFairTraversal.CyclicLift
