import FairPairedBJoins
import FairPairedCanonicalComponentProjection

namespace GillibertFairTraversal.PairedBRowChart
open PairedPrimeRouting PairedPhysicalLift CyclicLift

set_option maxRecDepth 4000
set_option maxHeartbeats 800000

def encode24 (x : Physical 1) : Fin 24 := by
  refine ⟨code 1 x.val,?_⟩
  obtain ⟨⟨r,h,b⟩,hr,hh⟩ := x
  change h<3 at hh
  cases b <;> simp [code] <;> omega

def decode24 (i : Fin 24) : Physical 1 :=
  ⟨(i.val/6,(i.val/2)%3,i.val%2 == 1),by
    constructor
    . change i.val/6<4
      have := i.isLt
      omega
    . exact Nat.mod_lt _ (by decide)⟩

theorem decode_encode24 (x : Physical 1) : decode24 (encode24 x)=x := by
  obtain ⟨⟨r,h,b⟩,hr,hh⟩ := x
  change h<3 at hh
  apply Subtype.ext
  cases b <;> simp [encode24,decode24,code] <;> omega

def chosenWord (mirror : Bool) : List Nat := if mirror then Bmirror else Bword

def letter24 (mirror : Bool) (i : Fin 24) : Fin 3 := Fin.ofNat 3 ((chosenWord mirror)[i.val]!)

private def positions (mirror : Bool) : List Nat :=
  if mirror then [0, 7, 8, 9, 20, 21, 22, 5, 4, 23, 18, 19, 12, 13, 14, 3, 2, 15, 16, 17, 10, 11, 6, 1]
  else [0, 1, 2, 15, 14, 3, 4, 5, 22, 23, 18, 13, 12, 19, 20, 21, 8, 9, 10, 17, 16, 11, 6, 7]

private def inversePositions (mirror : Bool) : List Nat :=
  if mirror then [0, 23, 16, 15, 8, 7, 22, 1, 2, 3, 20, 21, 12, 13, 14, 17, 18, 19, 10, 11, 4, 5, 6, 9]
  else [0, 1, 2, 5, 6, 7, 22, 23, 16, 17, 18, 21, 12, 11, 4, 3, 20, 19, 10, 13, 14, 15, 8, 9]

def pos24 (mirror : Bool) (i : Fin 24) : Fin 24 := Fin.ofNat 24 ((positions mirror)[i.val]!)
def inv24 (mirror : Bool) (i : Fin 24) : Fin 24 := Fin.ofNat 24 ((inversePositions mirror)[i.val]!)
def base24 (mirror : Bool) (i : Fin 24) : Physical 1 := decode24 (pos24 mirror i)

theorem base24_tables : forall (mirror : Bool) (i : Fin 24),
    inv24 mirror (pos24 mirror i)=i /\ pos24 mirror (inv24 mirror i)=i := by decide

theorem base24_injective (mirror : Bool) : forall i k,base24 mirror i=base24 mirror k -> i=k := by
  intro i k he
  have hh := congrArg encode24 he
  have decodeInjective : forall i k,decode24 i=decode24 k -> i=k := by
    intro i k h
    have all : forall a b : Fin 24,decode24 a=decode24 b -> a=b := by decide
    exact all i k h
  have hp := decodeInjective _ _ he
  exact (base24_tables mirror i).1.symm.trans ((congrArg (inv24 mirror) hp).trans (base24_tables mirror k).1)

theorem base24_surjective (mirror : Bool) : forall z,exists i,base24 mirror i=z := by
  intro z
  refine ⟨inv24 mirror (encode24 z),?_⟩
  unfold base24
  rw [(base24_tables mirror (encode24 z)).2,decode_encode24]

def zeroPhysical (q : Nat) (hq : 0<q) : Physical q := ⟨origin,by change 0<4; decide,by change 0<3*q; omega⟩

theorem base24_is_prefix : forall (mirror : Bool) (i : Fin 24),
    physicalPrefix 1 0 (by decide) false (by decide : 0<24) (letter24 mirror)
      (zeroPhysical 1 (by decide)) i.val=base24 mirror i := by decide

theorem base24_origin : forall mirror,base24 mirror 0=zeroPhysical 1 (by decide) := by decide

theorem base24_steps : forall (mirror : Bool) (i : Fin 24),
    physicalStep 1 0 (by decide) false (base24 mirror i) (letter24 mirror i)=
      base24 mirror (fmod 24 (i.val+1) (by decide)) := by decide

def start24 {q : Nat} (owner : Fin q) : Physical q :=
  ⟨(0,3*owner.val,false),by change 0<4; decide,by have := owner.isLt; change 3*owner.val<3*q; omega⟩

theorem start24_projects {q : Nat} (owner : Fin q) :
    physicalProject (by decide : 0<1) (start24 owner)=zeroPhysical 1 (by decide) := by
  apply Subtype.ext
  change (0,(3*owner.val)%3,false)=origin
  simp only [origin,Nat.mul_mod_right]

theorem start24_injective {q : Nat} : forall a b : Fin q,start24 a=start24 b -> a=b := by
  intro a b he
  have hh := congrArg (fun z : Physical q => z.val.2.1) he
  apply Fin.ext
  change 3*a.val=3*b.val at hh
  omega

theorem start24_of_project_zero {q : Nat} (x : Physical q)
    (hz : physicalProject (by decide : 0<1) x=zeroPhysical 1 (by decide)) :
    exists owner : Fin q,start24 owner=x := by
  obtain ⟨⟨r,h,b⟩,hr,hh⟩ := x
  have he := congrArg Subtype.val hz
  have hrow := congrArg (fun z : Vertex => z.1) he
  have hheight := congrArg (fun z : Vertex => z.2.1) he
  have hbit := congrArg (fun z : Vertex => z.2.2) he
  change r=0 at hrow
  change h%3=0 at hheight
  change b=false at hbit
  refine ⟨⟨h/3,by change h<3*q at hh; omega⟩,?_⟩
  apply Subtype.ext
  change (0,3*(h/3),false)=(r,h,b)
  rw [hrow,hbit]
  have hnat := Nat.mod_add_div h 3
  rw [hheight] at hnat
  apply Prod.ext
  . rfl
  . apply Prod.ext
    . change 3*(h/3)=h
      omega
    . rfl

theorem prefix_injective {b : Nat} (q j : Nat) (hq : 0<q) (hb : 0<b)
    (letter : Fin b -> Fin 3) (n : Nat) : forall x y : Physical q,
    physicalPrefix q j hq false hb letter x n=physicalPrefix q j hq false hb letter y n -> x=y := by
  induction n with
  | zero => intro x y h; exact h
  | succ n ih =>
    intro x y h
    have hh := congrArg (fun z => physicalStep q j hq false z (letter (fmod b n hb))) h
    simp only [physicalPrefix,physical_colours_involutive hq j false (by intro h; cases h)] at hh
    exact ih _ _ hh

theorem prefix_surjective {b : Nat} (q j : Nat) (hq : 0<q) (hb : 0<b)
    (letter : Fin b -> Fin 3) (n : Nat) : forall z : Physical q,
    exists x,physicalPrefix q j hq false hb letter x n=z := by
  induction n with
  | zero => intro z; exact ⟨z,rfl⟩
  | succ n ih =>
    intro z
    obtain ⟨x,hx⟩ := ih (physicalStep q j hq false z (letter (fmod b n hb)))
    refine ⟨x,?_⟩
    rw [physicalPrefix,hx]
    exact physical_colours_involutive hq j false (by intro h; cases h) z _

def Brow (q j : Nat) (hq : 0<q) (mirror : Bool) (x : Prod (Fin q) (Fin 24)) : Physical q :=
  physicalPrefix q j hq false (by decide : 0<24) (letter24 mirror) (start24 x.1) x.2.val

theorem Brow_projects (q j : Nat) (hq : 0<q) (mirror : Bool) (x : Prod (Fin q) (Fin 24)) :
    physicalProject (by decide : 0<1) (Brow q j hq mirror x)=base24 mirror x.2 := by
  unfold Brow
  rw [physicalPrefix_projects (show 1 ∣ q from Nat.one_dvd _) hq (by decide) (by decide : 0<24)
    j false false rfl,start24_projects,Nat.mod_one]
  exact base24_is_prefix mirror x.2

theorem Brow_injective (q j : Nat) (hq : 0<q) (mirror : Bool) : forall x y,
    Brow q j hq mirror x=Brow q j hq mirror y -> x=y := by
  rintro ⟨a,i⟩ ⟨b,k⟩ he
  have hh := congrArg (physicalProject (by decide : 0<1)) he
  rw [Brow_projects,Brow_projects] at hh
  have hi := base24_injective mirror i k hh
  subst k
  have hs := prefix_injective q j hq (by decide : 0<24) (letter24 mirror) i.val _ _ he
  exact Prod.ext (start24_injective _ _ hs) rfl

theorem Brow_surjective (q j : Nat) (hq : 0<q) (mirror : Bool) : forall z,
    exists x,Brow q j hq mirror x=z := by
  intro z
  obtain ⟨i,hi⟩ := base24_surjective mirror (physicalProject (by decide : 0<1) z)
  obtain ⟨x,hx⟩ := prefix_surjective q j hq (by decide : 0<24) (letter24 mirror) i.val z
  have hp : physicalProject (by decide : 0<1) x=zeroPhysical 1 (by decide) := by
    apply prefix_injective 1 0 (by decide) (by decide : 0<24) (letter24 mirror) i.val
    have he := congrArg (physicalProject (by decide : 0<1)) hx
    rw [physicalPrefix_projects (show 1 ∣ q from Nat.one_dvd _) hq (by decide) (by decide : 0<24)
      j false false rfl,Nat.mod_one] at he
    exact he.trans hi.symm |>.trans (base24_is_prefix mirror i).symm
  obtain ⟨owner,ho⟩ := start24_of_project_zero x hp
  exact ⟨(owner,i),(congrArg (fun x => physicalPrefix q j hq false (by decide : 0<24)
    (letter24 mirror) x i.val) ho).trans hx⟩


theorem letter24_word (mirror : Bool) :
    List.ofFn (fun i => (letter24 mirror i).val)=chosenWord mirror := by
  cases mirror <;> decide

private theorem prefix_raw_take {q b : Nat} (hq : 0<q) (hb : 0<b) (j : Nat)
    (letter : Fin b -> Fin 3) (start : Physical q) (n : Nat) (hn : n<=b) :
    (physicalPrefix q j hq false hb letter start n).val=
      ((List.ofFn (fun i => (letter i).val)).take n).foldl (step q j false) start.val := by
  rw [physicalPrefix_eq_fold_take q j hq false hb letter start n hn]
  have hf : forall (w : List (Fin 3)) (x : Physical q),
      (w.foldl (physicalStep q j hq false) x).val=(w.map Fin.val).foldl (step q j false) x.val := by
    intro w
    induction w with
    | nil => intro x; rfl
    | cons c cs ih => intro x; exact ih (physicalStep q j hq false x c)
  rw [hf,List.map_take,List.map_ofFn]
  rfl

theorem start24_matches_Bstart (m : Nat) (hm : 0<m) (z : Int) :
    (start24 (intTranslate (2*m) (Nat.mul_pos (by decide : 0<2) hm) z
      ⟨0,Nat.mul_pos (by decide : 0<2) hm⟩)).val=Bstart m z := by
  apply Prod.ext
  . rfl
  . apply Prod.ext
    . change 3*((((0 : Nat) : Int)+z)%(2*m : Nat)).toNat=((3*z)%(6*m : Int)).toNat
      rw [Int.natCast_zero,Int.zero_add]
      have he : (6*m : Int)=3*((2*m : Nat) : Int) := by simp only [Int.natCast_mul]; omega
      rw [he,Int.mul_emod_mul_of_pos _ _ (by decide : (0 : Int)<3)]
      rw [Int.toNat_mul (by decide : (0 : Int)<=3)
        (Int.emod_nonneg _ (by have := Nat.mul_pos (by decide : 0<2) hm; omega))]
      rfl
    . rfl

theorem Brow_matches_Bstart (m j : Nat) (hm : 0<m) (mirror : Bool) (z : Int) (i : Fin 24) :
    (Brow (2*m) j (Nat.mul_pos (by decide : 0<2) hm) mirror
      (intTranslate (2*m) (Nat.mul_pos (by decide : 0<2) hm) z
        ⟨0,Nat.mul_pos (by decide : 0<2) hm⟩,i)).val=
      ((chosenWord mirror).take i.val).foldl (step (2*m) j false) (Bstart m z) := by
  unfold Brow
  rw [prefix_raw_take (Nat.mul_pos (by decide : 0<2) hm) (by decide : 0<24) j
    (letter24 mirror) _ i.val (Nat.le_of_lt i.isLt),letter24_word,start24_matches_Bstart m hm z]

theorem Brow_matches_Bowner (m j : Nat) (hm : 0<m) (mirror : Bool) (n : Nat) (i : Fin 24) :
    (Brow (2*m) j (Nat.mul_pos (by decide : 0<2) hm) mirror
      (intTranslate (2*m) (Nat.mul_pos (by decide : 0<2) hm) (Bowner mirror j n)
        ⟨0,Nat.mul_pos (by decide : 0<2) hm⟩,i)).val=
      ((chosenWord mirror).take i.val).foldl (step (2*m) j false) (Bstart m (Bowner mirror j n)) :=
  Brow_matches_Bstart m j hm mirror (Bowner mirror j n) i

def rawShift3 (q t : Nat) (x : Vertex) : Vertex := (x.1,(x.2.1+3*t)%(3*q),x.2.2)

theorem rawStep_shift3 (q j t : Nat) (x : Vertex) (c : Nat) :
    step q j false (rawShift3 q t x) c=rawShift3 q t (step q j false x c) := by
  obtain ⟨r,h,b⟩ := x
  have hp : ((h+3*t)%(3*q))%3=h%3 := by
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 3 q),Nat.add_mod]
    simp
  unfold step rawShift3
  dsimp only
  rw [hp]
  congr 2
  simp only [Nat.add_assoc,Nat.mod_add_mod]
  congr 1
  omega

def shift3 (q : Nat) (hq : 0<q) (t : Nat) (x : Physical q) : Physical q :=
  ⟨rawShift3 q t x.val,x.property.1,Nat.mod_lt _ (by omega)⟩

theorem physicalStep_shift3 (q j : Nat) (hq : 0<q) (t : Nat) (x : Physical q) (c : Fin 3) :
    physicalStep q j hq false (shift3 q hq t x) c=shift3 q hq t (physicalStep q j hq false x c) :=
  Subtype.ext (rawStep_shift3 q j t x.val c.val)

theorem physicalPrefix_shift3 {b : Nat} (q j : Nat) (hq : 0<q) (hb : 0<b)
    (letter : Fin b -> Fin 3) (t : Nat) (start : Physical q) (n : Nat) :
    physicalPrefix q j hq false hb letter (shift3 q hq t start) n=
      shift3 q hq t (physicalPrefix q j hq false hb letter start n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [physicalPrefix,ih,physicalStep_shift3]; rfl

theorem start24_as_shift (q : Nat) (hq : 0<q) (owner : Fin q) :
    start24 owner=shift3 q hq owner.val (zeroPhysical q hq) := by
  apply Subtype.ext
  apply Prod.ext
  . rfl
  . apply Prod.ext
    . change 3*owner.val=(0+3*owner.val)%(3*q)
      have := owner.isLt
      rw [Nat.zero_add,Nat.mod_eq_of_lt (show 3*owner.val<3*q by omega)]
    . rfl

theorem shift3_start24 (q : Nat) (hq : 0<q) (t : Nat) (owner : Fin q) :
    shift3 q hq t (start24 owner)=start24 (addMod q hq owner t) := by
  apply Subtype.ext
  apply Prod.ext
  . rfl
  . apply Prod.ext
    . change (3*owner.val+3*t)%(3*q)=3*((owner.val+t)%q)
      rw [<-Nat.mul_add,Nat.mul_mod_mul_left]
    . rfl

theorem B_full_zero_return (m j : Nat) (hm : 0<m) (mirror : Bool) :
    physicalPrefix (2*m) j (Nat.mul_pos (by decide : 0<2) hm) false (by decide : 0<24)
      (letter24 mirror) (zeroPhysical (2*m) (Nat.mul_pos (by decide : 0<2) hm)) 24=
      start24 (fmod (2*m) (2+3*j) (Nat.mul_pos (by decide : 0<2) hm)) := by
  apply Subtype.ext
  rw [physicalPrefix_eq_word_fold,letter24_word]
  have hw : chosenWord mirror ∈ [Bword,Bmirror] := by cases mirror <;> simp [chosenWord]
  change (chosenWord mirror).foldl (step (2*m) j false) origin=_
  rw [(split_B_pair_return m j hm _ hw).2.2]
  have hadd : (6+9*(j : Int))=((3*(2+3*j) : Nat) : Int) := by
    simp only [Int.natCast_mul,Int.natCast_add]
    omega
  have hmod : ((6+9*(j : Int))%(6*m : Int)).toNat=3*((2+3*j)%(2*m)) := by
    rw [hadd]
    have he : (6*m : Int)=((3*(2*m) : Nat) : Int) := by simp only [Int.natCast_mul]; omega
    rw [he]
    have hh := congrArg Int.toNat (Int.natCast_emod (3*(2+3*j)) (3*(2*m))).symm
    rw [hh]
    exact Nat.mul_mod_mul_left 3 (2+3*j) (2*m)
  change (0,((6+9*(j : Int))%(6*m : Int)).toNat,false)=_
  rw [hmod]
  rfl

theorem B_full_return (m j : Nat) (hm : 0<m) (mirror : Bool) (owner : Fin (2*m)) :
    physicalPrefix (2*m) j (Nat.mul_pos (by decide : 0<2) hm) false (by decide : 0<24)
      (letter24 mirror) (start24 owner) 24=
      start24 (addMod (2*m) (Nat.mul_pos (by decide : 0<2) hm) owner (2+3*j)) := by
  rw [start24_as_shift (2*m) (Nat.mul_pos (by decide : 0<2) hm) owner,
    physicalPrefix_shift3,B_full_zero_return m j hm mirror,
    shift3_start24 (2*m) (Nat.mul_pos (by decide : 0<2) hm) owner.val
      (fmod (2*m) (2+3*j) (Nat.mul_pos (by decide : 0<2) hm))]
  apply congrArg start24
  apply Fin.ext
  change (((2+3*j)%(2*m))+owner.val)%(2*m)=(owner.val+(2+3*j))%(2*m)
  simp only [Nat.add_mod,Nat.mod_mod,Nat.add_comm]


theorem Brow_successor (m j : Nat) (hm : 0<m) (mirror : Bool) (owner : Fin (2*m)) (i : Fin 24) :
    physicalStep (2*m) j (Nat.mul_pos (by decide : 0<2) hm) false
      (Brow (2*m) j (Nat.mul_pos (by decide : 0<2) hm) mirror (owner,i)) (letter24 mirror i)=
      Brow (2*m) j (Nat.mul_pos (by decide : 0<2) hm) mirror
        ((if i.val+1<24 then owner else addMod (2*m) (Nat.mul_pos (by decide : 0<2) hm) owner (2+3*j)),
          fmod 24 (i.val+1) (by decide)) := by
  have hn : physicalStep (2*m) j (Nat.mul_pos (by decide : 0<2) hm) false
      (Brow (2*m) j (Nat.mul_pos (by decide : 0<2) hm) mirror (owner,i)) (letter24 mirror i)=
      physicalPrefix (2*m) j (Nat.mul_pos (by decide : 0<2) hm) false (by decide : 0<24)
        (letter24 mirror) (start24 owner) (i.val+1) := by
    simp only [Brow,physicalPrefix,fmod_fin_val]
  rw [hn]
  by_cases hi : i.val+1<24
  . rw [if_pos hi]
    unfold Brow
    have hv : (fmod 24 (i.val+1) (by decide)).val=i.val+1 := Nat.mod_eq_of_lt hi
    rw [hv]
  . rw [if_neg hi]
    have hx : i.val+1=24 := by have := i.isLt; omega
    rw [hx]
    change physicalPrefix (2*m) j (Nat.mul_pos (by decide : 0<2) hm) false (by decide : 0<24)
      (letter24 mirror) (start24 owner) 24=start24 _
    exact B_full_return m j hm mirror owner

def Bcomponent {d L : Nat} (m j : Nat) (hm : 0<m) (hd : 0<d) (hL : 0<L)
    (hsize : 2*m=d*L) (u : Nat) (mirror : Bool) (x : Prod (Fin d) (Fin (L*24))) : Physical (2*m) :=
  Brow (2*m) j (Nat.mul_pos (by decide : 0<2) hm) mirror
    (Fin.cast hsize.symm (componentOrbit hd hL u (x.1,(decode (by decide : 0<24) x.2).1)),
      (decode (by decide : 0<24) x.2).2)

theorem Bcomponent_injective {d L u : Nat} (m j : Nat) (hm : 0<m) (hd : 0<d) (hL : 0<L)
    (hsize : 2*m=d*L) (hc : Nat.Coprime L u) (mirror : Bool) : forall x y,
    Bcomponent m j hm hd hL hsize u mirror x=Bcomponent m j hm hd hL hsize u mirror y -> x=y := by
  intro x y he
  have hh := Brow_injective (2*m) j (Nat.mul_pos (by decide : 0<2) hm) mirror _ _ he
  have hf := congrArg (fun z : Prod (Fin (2*m)) (Fin 24) => z.1.val) hh
  have ho : componentOrbit hd hL u (x.1,(decode (by decide : 0<24) x.2).1)=
      componentOrbit hd hL u (y.1,(decode (by decide : 0<24) y.2).1) := Fin.ext hf
  have hp := componentOrbit_injective hd hL hc _ _ ho
  have hr : x.1=y.1 := congrArg (fun z : Prod (Fin d) (Fin L) => z.1) hp
  have ht : (decode (by decide : 0<24) x.2).1=(decode (by decide : 0<24) y.2).1 :=
    congrArg (fun z : Prod (Fin d) (Fin L) => z.2) hp
  have hi : (decode (by decide : 0<24) x.2).2=(decode (by decide : 0<24) y.2).2 :=
    congrArg (fun z : Prod (Fin (2*m)) (Fin 24) => z.2) hh
  have hdec := Prod.ext ht hi
  have hs := congrArg flatten hdec
  exact Prod.ext hr (by simpa only [flatten_decode] using hs)

theorem Bcomponent_surjective {d L u : Nat} (m j : Nat) (hm : 0<m) (hd : 0<d) (hL : 0<L)
    (hsize : 2*m=d*L) (hc : Nat.Coprime L u) (mirror : Bool) : forall z,
    exists x,Bcomponent m j hm hd hL hsize u mirror x=z := by
  intro z
  obtain ⟨⟨owner,i⟩,hi⟩ := Brow_surjective (2*m) j (Nat.mul_pos (by decide : 0<2) hm) mirror z
  obtain ⟨⟨r,t⟩,ht⟩ := componentOrbit_surjective hd hL hc (Fin.cast hsize owner)
  refine ⟨(r,flatten (t,i)),?_⟩
  unfold Bcomponent
  rw [decode_flatten]
  have he : Fin.cast hsize.symm (componentOrbit hd hL u (r,t))=owner := by
    apply Fin.ext
    exact congrArg (fun x : Fin (d*L) => x.val) ht
  rw [he]
  exact hi

theorem Bcomponent_labelled_cycle {d L u : Nat} (m j : Nat) (hm : 0<m) (hd : 0<d) (hL : 0<L)
    (hsize : 2*m=d*L) (hvoltage : 2+3*j=d*u) (mirror : Bool) (r : Fin d) (s : Fin (L*24)) :
    physicalStep (2*m) j (Nat.mul_pos (by decide : 0<2) hm) false
      (Bcomponent m j hm hd hL hsize u mirror (r,s))
      (letter24 mirror (fmod 24 s.val (by decide)))=
      Bcomponent m j hm hd hL hsize u mirror
        (r,intTranslate (L*24) (Nat.mul_pos hL (by decide)) 1 s) := by
  have hnext : intTranslate (L*24) (Nat.mul_pos hL (by decide)) 1 s=
      fmod (L*24) (s.val+1) (Nat.mul_pos hL (by decide)) := by
    rw [show (1 : Int)=((1 : Nat) : Int) from rfl,intTranslate_nat]
    rfl
  rw [hnext]
  unfold Bcomponent
  rw [decode_successor hL (by decide : 0<24) s]
  change physicalStep (2*m) j (Nat.mul_pos (by decide : 0<2) hm) false
    (Brow (2*m) j (Nat.mul_pos (by decide : 0<2) hm) mirror
      (Fin.cast hsize.symm (componentOrbit hd hL u (r,(decode (by decide : 0<24) s).1)),
        (decode (by decide : 0<24) s).2))
    (letter24 mirror (decode (by decide : 0<24) s).2)=
    Brow (2*m) j (Nat.mul_pos (by decide : 0<2) hm) mirror
      (Fin.cast hsize.symm (componentOrbit hd hL u
        (r,(gridNext hL (by decide : 0<24) (decode (by decide : 0<24) s)).1)),
        (gridNext hL (by decide : 0<24) (decode (by decide : 0<24) s)).2)
  have hh := Brow_successor m j hm mirror
    (Fin.cast hsize.symm (componentOrbit hd hL u (r,(decode (by decide : 0<24) s).1)))
    (decode (by decide : 0<24) s).2
  rw [hh]
  unfold gridNext
  split
  next hi =>
    apply congrArg (Brow (2*m) j (Nat.mul_pos (by decide : 0<2) hm) mirror)
    apply Prod.ext
    . rfl
    . apply Fin.ext
      exact Nat.mod_eq_of_lt hi
  next hi =>
    have hh : (decode (by decide : 0<24) s).2.val+1=24 := by
      have := (decode (by decide : 0<24) s).2.isLt
      omega
    apply congrArg (Brow (2*m) j (Nat.mul_pos (by decide : 0<2) hm) mirror)
    apply Prod.ext
    . apply Fin.ext
      change ((componentOrbit hd hL u (r,(decode (by decide : 0<24) s).1)).val+(2+3*j))%(2*m)=_
      change ((componentOrbit hd hL u (r,(decode (by decide : 0<24) s).1)).val+(2+3*j))%(2*m)=
        (componentOrbit hd hL u (r,fmod L ((decode (by decide : 0<24) s).1.val+1) hL)).val
      rw [hvoltage,hsize]
      exact (congrArg Fin.val (componentOrbit_successor hd hL u r (decode (by decide : 0<24) s).1)).symm
    . apply Fin.ext
      change ((decode (by decide : 0<24) s).2.val+1)%24=0
      rw [hh]


theorem Bcomponent_contains_iff {d L u : Nat} (m j : Nat) (hm : 0<m) (hd : 0<d) (hL : 0<L)
    (hsize : 2*m=d*L) (hc : Nat.Coprime L u) (mirror : Bool) (r : Fin d)
    (owner : Fin (2*m)) (i : Fin 24) :
    (exists s,Bcomponent m j hm hd hL hsize u mirror (r,s)=
      Brow (2*m) j (Nat.mul_pos (by decide : 0<2) hm) mirror (owner,i)) <-> owner.val%d=r.val := by
  constructor
  . rintro ⟨s,hs⟩
    have hh := Brow_injective (2*m) j (Nat.mul_pos (by decide : 0<2) hm) mirror _ _ hs
    have hv := congrArg (fun z : Prod (Fin (2*m)) (Fin 24) => z.1.val%d) hh
    change (componentOrbit hd hL u (r,(decode (by decide : 0<24) s).1)).val%d=owner.val%d at hv
    rw [componentOrbit_residue] at hv
    exact hv.symm
  . intro hres
    obtain ⟨t,ht⟩ := (componentOrbit_component_iff hd hL hc r (Fin.cast hsize owner)).mpr hres
    refine ⟨flatten (t,i),?_⟩
    unfold Bcomponent
    rw [decode_flatten]
    have he : Fin.cast hsize.symm (componentOrbit hd hL u (r,t))=owner := by
      apply Fin.ext
      exact congrArg (fun z : Fin (d*L) => z.val) ht
    rw [he]

def ownerResidue (d : Nat) (hd : 0<d) (mirror : Bool) (j n : Nat) : Fin d :=
  intTranslate d hd (Bowner mirror j n) ⟨0,hd⟩

theorem ownerResidue_injective {d u : Nat} (hd : 0<d) (j : Nat) (hvoltage : 2+3*j=d*u)
    (mirror : Bool) : forall a b : Fin d,
    ownerResidue d hd mirror j a.val=ownerResidue d hd mirror j b.val -> a=b := by
  intro a b he
  have hdi : (d : Int) ∣ 2+3*(j : Int) := by
    refine ⟨(u : Int),?_⟩
    have hh := congrArg Int.ofNat hvoltage
    change ((2+3*j : Nat) : Int)=((d*u : Nat) : Int) at hh
    simp only [Int.natCast_add,Int.natCast_mul] at hh
    rw [show ((2 : Nat) : Int)=(2 : Int) from rfl,
      show ((3 : Nat) : Int)=(3 : Int) from rfl] at hh
    exact hh
  have hh := congrArg (fun z : Fin d => (z.val : Int)) he
  change ((intTranslate d hd (Bowner mirror j a.val) ⟨0,hd⟩).val : Int)=
    ((intTranslate d hd (Bowner mirror j b.val) ⟨0,hd⟩).val : Int) at hh
  rw [intTranslate_val,intTranslate_val] at hh
  simp only [Int.natCast_zero,Int.zero_add] at hh
  exact B_owners_distinct j hdi mirror a b
    (Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hh))

theorem ownerResidue_surjective {d u : Nat} (hd : 0<d) (j : Nat) (hvoltage : 2+3*j=d*u)
    (mirror : Bool) : forall r,exists n : Fin d,ownerResidue d hd mirror j n.val=r :=
  fin_surjective_of_injective _ (ownerResidue_injective hd j hvoltage mirror)

theorem normalized_owner_residue {d L : Nat} (m : Nat) (hm : 0<m) (hd : 0<d)
    (hsize : 2*m=d*L) (z : Int) :
    (intTranslate (2*m) (Nat.mul_pos (by decide : 0<2) hm) z
      ⟨0,Nat.mul_pos (by decide : 0<2) hm⟩).val%d=(intTranslate d hd z ⟨0,hd⟩).val := by
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod,intTranslate_val,intTranslate_val]
  simp only [Int.natCast_zero,Int.zero_add]
  have hdi : (d : Int) ∣ ((2*m : Nat) : Int) := by
    refine ⟨(L : Int),?_⟩
    have hh := congrArg Int.ofNat hsize
    change ((2*m : Nat) : Int)=((d*L : Nat) : Int) at hh
    simpa only [Int.natCast_mul] using hh
  exact Int.emod_emod_of_dvd z hdi

def ownerComponent {d L : Nat} (m j : Nat) (hm : 0<m) (hd : 0<d) (hL : 0<L)
    (hsize : 2*m=d*L) (u : Nat) (mirror : Bool) (x : Prod (Fin d) (Fin (L*24))) : Physical (2*m) :=
  Bcomponent m j hm hd hL hsize u mirror (ownerResidue d hd mirror j x.1.val,x.2)

theorem ownerComponent_injective {d L u : Nat} (m j : Nat) (hm : 0<m) (hd : 0<d) (hL : 0<L)
    (hsize : 2*m=d*L) (hvoltage : 2+3*j=d*u) (hc : Nat.Coprime L u) (mirror : Bool) : forall x y,
    ownerComponent m j hm hd hL hsize u mirror x=ownerComponent m j hm hd hL hsize u mirror y -> x=y := by
  intro x y he
  have hh := Bcomponent_injective m j hm hd hL hsize hc mirror _ _ he
  have hr := congrArg (fun z : Prod (Fin d) (Fin (L*24)) => z.1) hh
  have hs := congrArg (fun z : Prod (Fin d) (Fin (L*24)) => z.2) hh
  exact Prod.ext (ownerResidue_injective hd j hvoltage mirror x.1 y.1 hr) hs

theorem ownerComponent_surjective {d L u : Nat} (m j : Nat) (hm : 0<m) (hd : 0<d) (hL : 0<L)
    (hsize : 2*m=d*L) (hvoltage : 2+3*j=d*u) (hc : Nat.Coprime L u) (mirror : Bool) : forall z,
    exists x,ownerComponent m j hm hd hL hsize u mirror x=z := by
  intro z
  obtain ⟨⟨r,s⟩,hs⟩ := Bcomponent_surjective m j hm hd hL hsize hc mirror z
  obtain ⟨n,hn⟩ := ownerResidue_surjective hd j hvoltage mirror r
  refine ⟨(n,s),?_⟩
  unfold ownerComponent
  rw [hn]
  exact hs

theorem ownerComponent_labelled_cycle {d L u : Nat} (m j : Nat) (hm : 0<m) (hd : 0<d) (hL : 0<L)
    (hsize : 2*m=d*L) (hvoltage : 2+3*j=d*u) (mirror : Bool) (r : Fin d) (s : Fin (L*24)) :
    physicalStep (2*m) j (Nat.mul_pos (by decide : 0<2) hm) false
      (ownerComponent m j hm hd hL hsize u mirror (r,s))
      (letter24 mirror (fmod 24 s.val (by decide)))=
      ownerComponent m j hm hd hL hsize u mirror
        (r,intTranslate (L*24) (Nat.mul_pos hL (by decide)) 1 s) :=
  Bcomponent_labelled_cycle m j hm hd hL hsize hvoltage mirror _ s

theorem ownerComponent_contains_Bowner_port {d L u : Nat} (m j : Nat) (hm : 0<m) (hd : 0<d) (hL : 0<L)
    (hsize : 2*m=d*L) (hc : Nat.Coprime L u) (mirror : Bool) (n : Fin d) (i : Fin 24) :
    exists s,(ownerComponent m j hm hd hL hsize u mirror (n,s)).val=
      ((chosenWord mirror).take i.val).foldl (step (2*m) j false) (Bstart m (Bowner mirror j n.val)) := by
  let owner := intTranslate (2*m) (Nat.mul_pos (by decide : 0<2) hm) (Bowner mirror j n.val)
    ⟨0,Nat.mul_pos (by decide : 0<2) hm⟩
  have hr : owner.val%d=(ownerResidue d hd mirror j n.val).val :=
    normalized_owner_residue m hm hd hsize (Bowner mirror j n.val)
  obtain ⟨s,hs⟩ := (Bcomponent_contains_iff m j hm hd hL hsize hc mirror
    (ownerResidue d hd mirror j n.val) owner i).mpr hr
  refine ⟨s,?_⟩
  have he := congrArg Subtype.val hs
  exact he.trans (Brow_matches_Bowner m j hm mirror n.val i)


theorem ownerComponent_projects {d L : Nat} (m j : Nat) (hm : 0<m) (hd : 0<d) (hL : 0<L)
    (hsize : 2*m=d*L) (u : Nat) (mirror : Bool) (x : Prod (Fin d) (Fin (L*24))) :
    physicalProject (by decide : 0<1) (ownerComponent m j hm hd hL hsize u mirror x)=
      base24 mirror (fmod 24 x.2.val (by decide)) :=
  Brow_projects (2*m) j (Nat.mul_pos (by decide : 0<2) hm) mirror _

def OwnerPartitionCertificate {d L : Nat} (m j : Nat) (hm : 0<m) (hd : 0<d) (hL : 0<L)
    (hsize : 2*m=d*L) (u : Nat) (mirror : Bool) : Prop :=
  (forall x y,ownerComponent m j hm hd hL hsize u mirror x=
    ownerComponent m j hm hd hL hsize u mirror y -> x=y) /\
  (forall z,exists x,ownerComponent m j hm hd hL hsize u mirror x=z) /\
  (forall r s,physicalStep (2*m) j (Nat.mul_pos (by decide : 0<2) hm) false
    (ownerComponent m j hm hd hL hsize u mirror (r,s))
    (letter24 mirror (fmod 24 s.val (by decide)))=
    ownerComponent m j hm hd hL hsize u mirror (r,intTranslate (L*24) (Nat.mul_pos hL (by decide)) 1 s)) /\
  (forall (n : Fin d) (i : Fin 24),exists s,
    (ownerComponent m j hm hd hL hsize u mirror (n,s)).val=
      ((chosenWord mirror).take i.val).foldl (step (2*m) j false) (Bstart m (Bowner mirror j n.val))) /\
  (forall x,physicalProject (by decide : 0<1) (ownerComponent m j hm hd hL hsize u mirror x)=
    base24 mirror (fmod 24 x.2.val (by decide)))

theorem split_B_owner_partition {d L u : Nat} (m j : Nat) (hm : 0<m) (hd : 0<d) (hL : 0<L)
    (hsize : 2*m=d*L) (hvoltage : 2+3*j=d*u) (hc : Nat.Coprime L u) (mirror : Bool) :
    OwnerPartitionCertificate m j hm hd hL hsize u mirror :=
  ⟨ownerComponent_injective m j hm hd hL hsize hvoltage hc mirror,
    ownerComponent_surjective m j hm hd hL hsize hvoltage hc mirror,
    ownerComponent_labelled_cycle m j hm hd hL hsize hvoltage mirror,
    ownerComponent_contains_Bowner_port m j hm hd hL hsize hc mirror,
    ownerComponent_projects m j hm hd hL hsize u mirror⟩

/-- No factorization is an extra assumption: it is extracted from the actual
voltage. Both B and its separately checked mirror work for all positive m,j. -/
theorem arbitrary_split_B_row_partition (m j : Nat) (hm : 0<m) (mirror : Bool) :
    exists (d L u : Nat) (hd : 0<d) (hL : 0<L) (hsize : 2*m=d*L) (_hvoltage : 2+3*j=d*u),
      d=Nat.gcd (2*m) (2+3*j) /\ Nat.Coprime L u /\
        OwnerPartitionCertificate m j hm hd hL hsize u mirror := by
  obtain ⟨d,L,u,hdg,hd,hL,hsize,hvoltage,hc⟩ :=
    nonprimitive_parameters (2*m) (2+3*j) (Nat.mul_pos (by decide : 0<2) hm)
  exact ⟨d,L,u,hd,hL,hsize,hvoltage,hdg,hc,split_B_owner_partition m j hm hd hL hsize hvoltage hc mirror⟩

#print axioms ownerComponent_projects
#print axioms split_B_owner_partition
#print axioms arbitrary_split_B_row_partition

#print axioms Bcomponent_contains_iff
#print axioms ownerResidue_injective
#print axioms ownerResidue_surjective
#print axioms ownerComponent_injective
#print axioms ownerComponent_surjective
#print axioms ownerComponent_labelled_cycle
#print axioms ownerComponent_contains_Bowner_port

#print axioms Brow_successor
#print axioms Bcomponent_injective
#print axioms Bcomponent_surjective
#print axioms Bcomponent_labelled_cycle

#print axioms start24_matches_Bstart
#print axioms Brow_matches_Bstart
#print axioms Brow_matches_Bowner
#print axioms B_full_return

#print axioms base24_tables
#print axioms base24_is_prefix
#print axioms base24_steps
#print axioms Brow_projects
#print axioms Brow_injective
#print axioms Brow_surjective
end GillibertFairTraversal.PairedBRowChart
