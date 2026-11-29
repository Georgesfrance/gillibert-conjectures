import FairNonprimitiveCyclicCoverCycles
import FairPairedPhysicalProjection

namespace GillibertFairTraversal.PairedPhysicalLift
open GillibertFairTraversal.CyclicLift
open GillibertFairTraversal.PairedPrimeRouting

def fibreEdge {m : Nat} (hm : 0<m) (j : Nat) (quat : Bool)
    (v : Physical 2) (c : Fin 3) (x : Fin m) : Fin m :=
  fibre (physicalStep (2*m) j (by omega) quat (assemble v x) c)

theorem fibreEdge_translation {m : Nat} (hm : 0<m) (j : Nat) (quat : Bool)
    (v : Physical 2) (c : Fin 3) (x : Fin m) :
    fibreEdge hm j quat v c x = intTranslate m hm
      ((fibreEdge hm j quat v c ⟨0,hm⟩).val : Int) x := by
  rw [intTranslate_nat]
  apply Fin.ext
  change (fibre (physicalStep (2*m) j (by omega) quat (assemble v x) c)).val =
    (x.val+(fibreEdge hm j quat v c ⟨0,hm⟩).val)%m
  simpa only [fibreEdge,Nat.add_comm] using physical_fibre_step hm j quat v x c

theorem fibreEdge_injective {m : Nat} (hm : 0<m) (j : Nat) (quat : Bool)
    (v : Physical 2) (c : Fin 3) : forall x y,
    fibreEdge hm j quat v c x=fibreEdge hm j quat v c y -> x=y := by
  intro x y he
  rw [fibreEdge_translation hm j quat v c x,fibreEdge_translation hm j quat v c y] at he
  exact intTranslate_injective m hm _ _ _ he

theorem fibreEdge_surjective {m : Nat} (hm : 0<m) (j : Nat) (quat : Bool)
    (v : Physical 2) (c : Fin 3) : forall z,exists x,fibreEdge hm j quat v c x=z := by
  intro z
  obtain ⟨x,hx⟩ := intTranslate_surjective m hm
    ((fibreEdge hm j quat v c ⟨0,hm⟩).val : Int) z
  exact ⟨x,(fibreEdge_translation hm j quat v c x).trans hx⟩

theorem fibreEdge_commutes {m : Nat} (hm : 0<m) (j : Nat) (quat : Bool)
    (v : Physical 2) (c : Fin 3) (a : Int) (x : Fin m) :
    fibreEdge hm j quat v c (intTranslate m hm a x)=
      intTranslate m hm a (fibreEdge hm j quat v c x) := by
  rw [fibreEdge_translation hm j quat v c _,fibreEdge_translation hm j quat v c x]
  simp only [intTranslate_comp,Int.add_comm]

def realize {m : Nat} (x : Prod (Physical 2) (Fin m)) : Physical (2*m) := assemble x.1 x.2

theorem realize_injective {m : Nat} : forall x y : Prod (Physical 2) (Fin m),
    realize x=realize y -> x=y := by
  intro x y he
  have hp := congrArg (physicalProject (by decide : 0<2)) he
  have hf := congrArg fibre he
  have hx := (physical_fibre_coordinates m).2 x.1 x.2
  have hy := (physical_fibre_coordinates m).2 y.1 y.2
  change physicalProject (by decide : 0<2) (assemble x.1 x.2)=
    physicalProject (by decide : 0<2) (assemble y.1 y.2) at hp
  rw [hx.1,hy.1] at hp
  change fibre (assemble x.1 x.2)=fibre (assemble y.1 y.2) at hf
  rw [hx.2,hy.2] at hf
  exact Prod.ext hp hf

theorem realize_surjective {m : Nat} : forall z : Physical (2*m),exists x,realize x=z := by
  intro z
  exact ⟨(physicalProject (by decide : 0<2) z,fibre z),(physical_fibre_coordinates m).1 z⟩

theorem realize_step {m : Nat} (hm : 0<m) (j : Nat) (up down : Bool)
    (central : (if up then 3*(2*m)/2 else 0)%6=(if down then 3 else 0)%6)
    (v : Physical 2) (x : Fin m) (c : Fin 3) :
    physicalStep (2*m) j (by omega) up (assemble v x) c =
      assemble (physicalStep 2 (j%2) (by decide) down v c) (fibreEdge hm j up v c x) := by
  have hc := (bounded_physical_cover (show 2 ∣ 2*m from ⟨m,rfl⟩)
    (by omega : 0<2*m) (by decide : 0<2) j up down central).2.1 (assemble v x) c
  rw [(physical_fibre_coordinates m).2 v x |>.1] at hc
  have hh := (physical_fibre_coordinates m).1 (physicalStep (2*m) j (by omega) up (assemble v x) c)
  rw [hc] at hh
  exact hh.symm

theorem realize_adj {m : Nat} (hm : 0<m) (j : Nat) (up down : Bool)
    (central : (if up then 3*(2*m)/2 else 0)%6=(if down then 3 else 0)%6)
    (x y : Prod (Physical 2) (Fin m))
    (h : skewAdj (physicalStep 2 (j%2) (by decide) down) (fibreEdge hm j up) x y) :
    PhysicalAdj (2*m) j (by omega) up (realize x) (realize y) := by
  obtain ⟨c,rfl⟩ := h
  exact ⟨c,realize_step hm j up down central x.1 x.2 c⟩


theorem fibrePrefix_commutes {m b : Nat} (hm : 0<m) (hb : 0<b)
    (j : Nat) (quat : Bool) (base : Fin b -> Physical 2) (letter : Fin b -> Fin 3)
    (n : Nat) (a : Int) (x : Fin m) :
    prefixLift hb base letter (fibreEdge hm j quat) n (intTranslate m hm a x)=
      intTranslate m hm a (prefixLift hb base letter (fibreEdge hm j quat) n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change fibreEdge hm j quat _ _
      (prefixLift hb base letter (fibreEdge hm j quat) n (intTranslate m hm a x))=_
    rw [ih,fibreEdge_commutes]
    rfl

theorem fibrePrefix_return_of_zero {m b v : Nat} (hm : 0<m) (hb : 0<b)
    (j : Nat) (quat : Bool) (base : Fin b -> Physical 2) (letter : Fin b -> Fin 3)
    (hzero : prefixLift hb base letter (fibreEdge hm j quat) b ⟨0,hm⟩=fmod m v hm) :
    forall x,prefixLift hb base letter (fibreEdge hm j quat) b x=addMod m hm x v := by
  intro x
  have hx : intTranslate m hm (x.val : Int) ⟨0,hm⟩=x := by
    rw [intTranslate_nat]
    apply Fin.ext
    change (0+x.val)%m=x.val
    simp only [Nat.zero_add,Nat.mod_eq_of_lt x.isLt]
  calc
    prefixLift hb base letter (fibreEdge hm j quat) b x =
        prefixLift hb base letter (fibreEdge hm j quat) b (intTranslate m hm (x.val : Int) ⟨0,hm⟩) :=
      congrArg (prefixLift hb base letter (fibreEdge hm j quat) b) hx.symm
    _ = intTranslate m hm (x.val : Int)
        (prefixLift hb base letter (fibreEdge hm j quat) b ⟨0,hm⟩) :=
      fibrePrefix_commutes hm hb j quat base letter b (x.val : Int) ⟨0,hm⟩
    _ = intTranslate m hm (x.val : Int) (fmod m v hm) := congrArg _ hzero
    _ = addMod m hm x v := by
      rw [intTranslate_nat]
      apply Fin.ext
      change (v%m+x.val)%m=(x.val+v)%m
      simp only [Nat.add_mod,Nat.mod_mod,Nat.add_comm]

theorem physical_components_of_zero_fibre_return {d L b u : Nat}
    (hd : 0<d) (hL : 0<L) (hb : 0<b) (hc : Nat.Coprime L u)
    (j : Nat) (up down : Bool)
    (central : (if up then 3*(2*(d*L))/2 else 0)%6=(if down then 3 else 0)%6)
    (base : Fin b -> Physical 2) (letter : Fin b -> Fin 3)
    (hbaseInj : forall i k,base i=base k -> i=k)
    (hbaseSurj : forall z,exists i,base i=z)
    (hbaseStep : forall i,physicalStep 2 (j%2) (by decide) down (base i) (letter i)=
      base (fmod b (i.val+1) hb))
    (hzero : prefixLift hb base letter (fibreEdge (Nat.mul_pos hd hL) j up) b
      ⟨0,Nat.mul_pos hd hL⟩=fmod (d*L) (d*u) (Nat.mul_pos hd hL)) :
    exists vertex : Prod (Fin d) (Fin (L*b)) -> Physical (2*(d*L)),
      (forall x y,vertex x=vertex y -> x=y) /\
      (forall z,exists x,vertex x=z) /\
      (forall r k,PhysicalAdj (2*(d*L)) j (Nat.mul_pos (by decide : 0<2) (Nat.mul_pos hd hL)) up (vertex (r,k))
        (vertex (r,intTranslate (L*b) (Nat.mul_pos hL hb) 1 k))) /\
      (forall r k,physicalProject (by decide : 0<2) (vertex (r,k))=base (fmod b k.val hb)) := by
  obtain ⟨v,hinj,honto,hcycle,hproj⟩ := skew_cover_nonprimitive_components hd hL hb hc
    base letter (physicalStep 2 (j%2) (by decide) down)
    (fibreEdge (Nat.mul_pos hd hL) j up) hbaseInj hbaseSurj hbaseStep
    (fun i => fibreEdge_injective (Nat.mul_pos hd hL) j up (base i) (letter i))
    (fun i => fibreEdge_surjective (Nat.mul_pos hd hL) j up (base i) (letter i))
    (fibrePrefix_return_of_zero (Nat.mul_pos hd hL) hb j up base letter hzero)
  refine ⟨(fun x => realize (v x)),?_,?_,?_,?_⟩
  . intro x y he
    exact hinj x y (realize_injective _ _ he)
  . intro z
    obtain ⟨x,hx⟩ := realize_surjective z
    obtain ⟨i,hi⟩ := honto x
    exact ⟨i,(congrArg realize hi).trans hx⟩
  . intro r k
    exact realize_adj (Nat.mul_pos hd hL) j up down central _ _ (hcycle r k)
  . intro r k
    exact ((physical_fibre_coordinates (d*L)).2 (v (r,k)).1 (v (r,k)).2).1.trans (hproj r k)

def physicalPrefix {b : Nat} (q j : Nat) (hq : 0<q) (quat : Bool)
    (hb : 0<b) (letter : Fin b -> Fin 3) (start : Physical q) : Nat -> Physical q
  | 0 => start
  | n+1 => physicalStep q j hq quat (physicalPrefix q j hq quat hb letter start n)
      (letter (fmod b n hb))

theorem physicalPrefix_coordinates {m b : Nat} (hm : 0<m) (hb : 0<b)
    (j : Nat) (up down : Bool)
    (central : (if up then 3*(2*m)/2 else 0)%6=(if down then 3 else 0)%6)
    (base : Fin b -> Physical 2) (letter : Fin b -> Fin 3)
    (hbaseStep : forall i,physicalStep 2 (j%2) (by decide) down (base i) (letter i)=
      base (fmod b (i.val+1) hb)) (n : Nat) (x : Fin m) :
    physicalPrefix (2*m) j (by omega) up hb letter (assemble (base ⟨0,hb⟩) x) n=
      assemble (base (fmod b n hb)) (prefixLift hb base letter (fibreEdge hm j up) n x) := by
  induction n with
  | zero =>
    simp only [physicalPrefix,prefixLift,fmod,Nat.zero_mod]
  | succ n ih =>
    rw [physicalPrefix,ih,realize_step hm j up down central,hbaseStep]
    have hn : fmod b ((fmod b n hb).val+1) hb=fmod b (n+1) hb := by
      apply Fin.ext
      change (n%b+1)%b=(n+1)%b
      exact Nat.mod_add_mod n b 1
    rw [hn]
    rfl

/-- The sole return hypothesis is an actual physical traversal from fibre zero.
No all-fibre monodromy equation or abstract-cover partition is assumed. -/
theorem physical_nonprimitive_components {d L b u : Nat}
    (hd : 0<d) (hL : 0<L) (hb : 0<b) (hc : Nat.Coprime L u)
    (j : Nat) (up down : Bool)
    (central : (if up then 3*(2*(d*L))/2 else 0)%6=(if down then 3 else 0)%6)
    (base : Fin b -> Physical 2) (letter : Fin b -> Fin 3)
    (hbaseInj : forall i k,base i=base k -> i=k)
    (hbaseSurj : forall z,exists i,base i=z)
    (hbaseStep : forall i,physicalStep 2 (j%2) (by decide) down (base i) (letter i)=
      base (fmod b (i.val+1) hb))
    (returnZero : fibre (physicalPrefix (2*(d*L)) j (Nat.mul_pos (by decide : 0<2) (Nat.mul_pos hd hL)) up hb letter
      (assemble (base ⟨0,hb⟩) ⟨0,Nat.mul_pos hd hL⟩) b)=
      fmod (d*L) (d*u) (Nat.mul_pos hd hL)) :
    exists vertex : Prod (Fin d) (Fin (L*b)) -> Physical (2*(d*L)),
      (forall x y,vertex x=vertex y -> x=y) /\
      (forall z,exists x,vertex x=z) /\
      (forall r k,PhysicalAdj (2*(d*L)) j (Nat.mul_pos (by decide : 0<2) (Nat.mul_pos hd hL)) up (vertex (r,k))
        (vertex (r,intTranslate (L*b) (Nat.mul_pos hL hb) 1 k))) /\
      (forall r k,physicalProject (by decide : 0<2) (vertex (r,k))=base (fmod b k.val hb)) := by
  apply physical_components_of_zero_fibre_return hd hL hb hc j up down central
    base letter hbaseInj hbaseSurj hbaseStep
  have hh := physicalPrefix_coordinates (Nat.mul_pos hd hL) hb j up down central
    base letter hbaseStep b ⟨0,Nat.mul_pos hd hL⟩
  have hf := congrArg fibre hh
  rw [((physical_fibre_coordinates (d*L)).2 _ _).2] at hf
  exact hf.symm.trans returnZero


theorem physicalPrefix_eq_fold_take {b : Nat} (q j : Nat) (hq : 0<q) (quat : Bool)
    (hb : 0<b) (letter : Fin b -> Fin 3) (start : Physical q)
    (n : Nat) (hn : n<=b) :
    physicalPrefix q j hq quat hb letter start n =
      ((List.ofFn letter).take n).foldl (physicalStep q j hq quat) start := by
  induction n with
  | zero => simp only [physicalPrefix,List.take_zero,List.foldl_nil]
  | succ n ih =>
    have hlt : n<b := by omega
    have hlen : n<(List.ofFn letter).length := by simpa only [List.length_ofFn] using hlt
    rw [physicalPrefix,ih (by omega),List.take_succ_eq_append_getElem hlen,
      List.foldl_append,List.foldl_cons,List.foldl_nil,List.getElem_ofFn]
    have hf : fmod b n hb=⟨n,hlt⟩ := Fin.ext (Nat.mod_eq_of_lt hlt)
    rw [hf]

theorem physicalPrefix_eq_word_fold {b : Nat} (q j : Nat) (hq : 0<q) (quat : Bool)
    (hb : 0<b) (letter : Fin b -> Fin 3) (start : Physical q) :
    (physicalPrefix q j hq quat hb letter start b).val=
      (List.ofFn (fun i => (letter i).val)).foldl (step q j quat) start.val := by
  rw [physicalPrefix_eq_fold_take q j hq quat hb letter start b (Nat.le_refl b),
    List.take_of_length_le (by rw [List.length_ofFn]; exact Nat.le_refl b)]
  have hfold : forall (w : List (Fin 3)) (x : Physical q),
      (w.foldl (physicalStep q j hq quat) x).val=
        (w.map Fin.val).foldl (step q j quat) x.val := by
    intro w
    induction w with
    | nil => intro x; rfl
    | cons c cs ih => intro x; exact ih (physicalStep q j hq quat x c)
  rw [hfold,List.map_ofFn]
  rfl

#print axioms physicalPrefix_eq_fold_take
#print axioms physicalPrefix_eq_word_fold

#print axioms fibrePrefix_return_of_zero
#print axioms physical_components_of_zero_fibre_return
#print axioms physicalPrefix_coordinates
#print axioms physical_nonprimitive_components

#print axioms fibreEdge_translation
#print axioms realize_injective
#print axioms realize_surjective
#print axioms realize_step
#print axioms realize_adj
end GillibertFairTraversal.PairedPhysicalLift
