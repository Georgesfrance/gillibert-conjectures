import FairCyclicUnitOrbit
namespace GillibertFairTraversal.CyclicLift

def gridNext {m b : Nat} (hm : 0 < m) (hb : 0 < b)
    (x : Prod (Fin m) (Fin b)) : Prod (Fin m) (Fin b) :=
  if hi : x.2.val+1 < b then (x.1,⟨x.2.val+1,hi⟩)
  else (fmod m (x.1.val+1) hm,⟨0,hb⟩)

def flatten {m b : Nat} (x : Prod (Fin m) (Fin b)) : Fin (m*b) :=
  ⟨x.1.val*b+x.2.val,by
    have hh := Nat.mul_le_mul_right b (Nat.succ_le_of_lt x.1.isLt)
    rw [Nat.succ_mul] at hh
    have := x.2.isLt
    omega⟩

def decode {m b : Nat} (hb : 0 < b) (x : Fin (m*b)) : Prod (Fin m) (Fin b) :=
  (⟨x.val/b,(Nat.div_lt_iff_lt_mul hb).mpr x.isLt⟩, fmod b x.val hb)

theorem decode_flatten {m b : Nat} (hb : 0 < b) (x : Prod (Fin m) (Fin b)) :
    decode hb (flatten x) = x := by
  apply Prod.ext
  . apply Fin.ext
    change (x.1.val*b+x.2.val)/b=x.1.val
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt x.2.isLt]
    simp
  . apply Fin.ext
    change (x.1.val*b+x.2.val)%b=x.2.val
    rw [Nat.mul_comm x.1.val b, Nat.mul_add_mod, Nat.mod_eq_of_lt x.2.isLt]

theorem flatten_decode {m b : Nat} (hb : 0 < b) (x : Fin (m*b)) :
    flatten (decode hb x) = x := by
  apply Fin.ext
  change (x.val/b)*b+x.val%b=x.val
  simpa only [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div x.val b

theorem flatten_gridNext {m b : Nat} (hm : 0 < m) (hb : 0 < b)
    (x : Prod (Fin m) (Fin b)) :
    flatten (gridNext hm hb x) = fmod (m*b) ((flatten x).val+1) (Nat.mul_pos hm hb) := by
  unfold gridNext
  split
  next hi =>
    apply Fin.ext
    change x.1.val*b+(x.2.val+1) = (x.1.val*b+x.2.val+1)%(m*b)
    have hh := Nat.mul_le_mul_right b (Nat.succ_le_of_lt x.1.isLt)
    rw [Nat.succ_mul] at hh
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  next hi =>
    have hlast : x.2.val+1=b := by have := x.2.isLt; omega
    apply Fin.ext
    change ((x.1.val+1)%m)*b+0 = (x.1.val*b+x.2.val+1)%(m*b)
    have he : x.1.val*b+x.2.val+1=(x.1.val+1)*b := by rw [Nat.add_mul, Nat.one_mul]; omega
    rw [he, Nat.mul_mod_mul_right]
    omega

theorem decode_successor {m b : Nat} (hm : 0 < m) (hb : 0 < b) (x : Fin (m*b)) :
    decode hb (fmod (m*b) (x.val+1) (Nat.mul_pos hm hb)) = gridNext hm hb (decode hb x) := by
  have h := flatten_gridNext hm hb (decode hb x)
  rw [flatten_decode hb] at h
  rw [<-h,decode_flatten]

/- The local prefix transports are actual bijections; local adjacency is stated
for every fiber point, including the closing seam. No Hamiltonian lift is assumed. -/
def chart {B : Type} {m b v : Nat} (hm : 0 < m)
    (base : Fin b -> B) (transport : Fin b -> Fin m -> Fin m)
    (x : Prod (Fin m) (Fin b)) : Prod B (Fin m) :=
  (base x.2,transport x.2 (orbit m v hm x.1))

theorem chart_injective {B : Type} {m b v : Nat} (hm : 0 < m) (hc : Nat.Coprime m v)
    (base : Fin b -> B) (transport : Fin b -> Fin m -> Fin m)
    (hbase : forall i j,base i=base j -> i=j)
    (htrans : forall i x y,transport i x=transport i y -> x=y) :
    forall x y,chart (v:=v) hm base transport x=chart (v:=v) hm base transport y -> x=y := by
  intro x y he
  have hi := hbase x.2 y.2 (congrArg Prod.fst he)
  have hs := congrArg Prod.snd he
  change transport x.2 (orbit m v hm x.1)=transport y.2 (orbit m v hm y.1) at hs
  rw [<-hi] at hs
  exact Prod.ext (orbit_injective hm hc _ _ (htrans x.2 _ _ hs)) hi

theorem chart_surjective {B : Type} {m b v : Nat} (hm : 0 < m) (hc : Nat.Coprime m v)
    (base : Fin b -> B) (transport : Fin b -> Fin m -> Fin m)
    (hbase : forall z,exists i,base i=z)
    (htrans : forall i z,exists x,transport i x=z) :
    forall z,exists x,chart (v:=v) hm base transport x=z := by
  intro z
  obtain ⟨i,hi⟩ := hbase z.1
  obtain ⟨x,hx⟩ := htrans i z.2
  obtain ⟨j,hj⟩ := orbit_surjective hm hc x
  refine ⟨(j,i),?_⟩
  apply Prod.ext
  . exact hi
  . change transport i (orbit m v hm j)=z.2
    rw [hj,hx]

theorem chart_actual_step {B : Type} {m b v : Nat} (hm : 0 < m) (hb : 0 < b)
    (base : Fin b -> B) (transport : Fin b -> Fin m -> Fin m)
    (Adj : Prod B (Fin m) -> Prod B (Fin m) -> Prop)
    (hinner : forall (i : Fin b) (hi : i.val+1 < b) x,
      Adj (base i,transport i x) (base ⟨i.val+1,hi⟩,transport ⟨i.val+1,hi⟩ x))
    (hseam : forall (i : Fin b),i.val+1=b -> forall x,
      Adj (base i,transport i x) (base ⟨0,hb⟩,transport ⟨0,hb⟩ (addMod m hm x v)))
    (x : Prod (Fin m) (Fin b)) :
    Adj (chart (v:=v) hm base transport x) (chart (v:=v) hm base transport (gridNext hm hb x)) := by
  unfold gridNext
  split
  next hi => exact hinner x.2 hi _
  next hi =>
    have hh : x.2.val+1=b := by have := x.2.isLt; omega
    have hs := hseam x.2 hh (orbit m v hm x.1)
    simpa only [chart,orbit_successor] using hs


theorem exists_actual_bijective_cycle {B : Type} {m b v : Nat}
    (hm : 0 < m) (hb : 0 < b) (hc : Nat.Coprime m v)
    (base : Fin b -> B) (transport : Fin b -> Fin m -> Fin m)
    (hbaseInj : forall i j,base i=base j -> i=j)
    (hbaseSurj : forall z,exists i,base i=z)
    (htransInj : forall i x y,transport i x=transport i y -> x=y)
    (htransSurj : forall i z,exists x,transport i x=z)
    (Adj : Prod B (Fin m) -> Prod B (Fin m) -> Prop)
    (hinner : forall (i : Fin b) (hi : i.val+1 < b) x,
      Adj (base i,transport i x) (base ⟨i.val+1,hi⟩,transport ⟨i.val+1,hi⟩ x))
    (hseam : forall (i : Fin b),i.val+1=b -> forall x,
      Adj (base i,transport i x) (base ⟨0,hb⟩,transport ⟨0,hb⟩ (addMod m hm x v))) :
    exists enum : Fin (m*b) -> Prod B (Fin m),
      (forall i j,enum i=enum j -> i=j) /\
      (forall z,exists i,enum i=z) /\
      (forall i,Adj (enum i) (enum (fmod (m*b) (i.val+1) (Nat.mul_pos hm hb)))) /\
      (forall i,(enum i).1=base (fmod b i.val hb)) := by
  let enum := fun i => chart (v:=v) hm base transport (decode hb i)
  refine ⟨enum,?_,?_,?_,?_⟩
  . intro i j he
    have hh := chart_injective hm hc base transport hbaseInj htransInj _ _ he
    have hf := congrArg flatten hh
    simpa only [flatten_decode] using hf
  . intro z
    obtain ⟨x,hx⟩ := chart_surjective hm hc base transport hbaseSurj htransSurj z
    refine ⟨flatten x,?_⟩
    change chart hm base transport (decode hb (flatten x))=z
    rw [decode_flatten]
    exact hx
  . intro i
    change Adj (chart hm base transport (decode hb i))
      (chart hm base transport (decode hb (fmod (m*b) (i.val+1) (Nat.mul_pos hm hb))))
    rw [decode_successor]
    exact chart_actual_step hm hb base transport Adj hinner hseam _
  . intro i
    rfl

#print axioms exists_actual_bijective_cycle
#print axioms decode_successor
#print axioms chart_injective
#print axioms chart_surjective
#print axioms chart_actual_step
end GillibertFairTraversal.CyclicLift
