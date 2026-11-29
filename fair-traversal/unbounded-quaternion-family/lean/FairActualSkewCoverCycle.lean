import FairCyclicCoverLift
namespace GillibertFairTraversal.CyclicLift

def prefixLift {B C : Type} {m b : Nat} (hb : 0 < b)
    (base : Fin b -> B) (letter : Fin b -> C)
    (edgeLift : B -> C -> Fin m -> Fin m) : Nat -> Fin m -> Fin m
  | 0,x => x
  | n+1,x => edgeLift (base (fmod b n hb)) (letter (fmod b n hb))
      (prefixLift hb base letter edgeLift n x)

theorem fmod_fin_val {b : Nat} (hb : 0 < b) (i : Fin b) : fmod b i.val hb=i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

theorem prefixLift_injective {B C : Type} {m b : Nat} (hb : 0 < b)
    (base : Fin b -> B) (letter : Fin b -> C) (edgeLift : B -> C -> Fin m -> Fin m)
    (hEdge : forall i x y,edgeLift (base i) (letter i) x=edgeLift (base i) (letter i) y -> x=y)
    (n : Nat) : forall x y,prefixLift hb base letter edgeLift n x=prefixLift hb base letter edgeLift n y -> x=y := by
  induction n with
  | zero => intro x y h; exact h
  | succ n ih =>
    intro x y h
    exact ih _ _ (hEdge (fmod b n hb) _ _ h)

theorem prefixLift_surjective {B C : Type} {m b : Nat} (hb : 0 < b)
    (base : Fin b -> B) (letter : Fin b -> C) (edgeLift : B -> C -> Fin m -> Fin m)
    (hEdge : forall i z,exists x,edgeLift (base i) (letter i) x=z)
    (n : Nat) : forall z,exists x,prefixLift hb base letter edgeLift n x=z := by
  induction n with
  | zero => intro z; exact ⟨z,rfl⟩
  | succ n ih =>
    intro z
    obtain ⟨y,hy⟩ := hEdge (fmod b n hb) z
    obtain ⟨x,hx⟩ := ih y
    refine ⟨x,?_⟩
    change edgeLift _ _ (prefixLift hb base letter edgeLift n x)=z
    rw [hx,hy]

def skewAdj {B C : Type} {m : Nat} (baseStep : B -> C -> B)
    (edgeLift : B -> C -> Fin m -> Fin m) (x y : Prod B (Fin m)) : Prop :=
  exists c, y=(baseStep x.1 c,edgeLift x.1 c x.2)

/-- A bijective base cycle lifts whenever its actual return permutation is
translation by a unit. Prefix transports are derived from edge permutations. -/
theorem exists_actual_skew_cover_cycle {B C : Type} {m b v : Nat}
    (hm : 0 < m) (hb : 0 < b) (hc : Nat.Coprime m v)
    (base : Fin b -> B) (letter : Fin b -> C)
    (baseStep : B -> C -> B) (edgeLift : B -> C -> Fin m -> Fin m)
    (hbaseInj : forall i j,base i=base j -> i=j)
    (hbaseSurj : forall z,exists i,base i=z)
    (hbaseStep : forall i,baseStep (base i) (letter i)=base (fmod b (i.val+1) hb))
    (hEdgeInj : forall i x y,edgeLift (base i) (letter i) x=edgeLift (base i) (letter i) y -> x=y)
    (hEdgeSurj : forall i z,exists x,edgeLift (base i) (letter i) x=z)
    (hturn : forall x,prefixLift hb base letter edgeLift b x=addMod m hm x v) :
    exists enum : Fin (m*b) -> Prod B (Fin m),
      (forall i j,enum i=enum j -> i=j) /\
      (forall z,exists i,enum i=z) /\
      (forall i,skewAdj baseStep edgeLift (enum i)
        (enum (fmod (m*b) (i.val+1) (Nat.mul_pos hm hb)))) /\
      (forall i,(enum i).1=base (fmod b i.val hb)) := by
  let transport := fun i : Fin b => prefixLift hb base letter edgeLift i.val
  apply exists_actual_bijective_cycle hm hb hc base transport hbaseInj hbaseSurj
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
    . change addMod m hm x v = edgeLift (base i) (letter i)
        (prefixLift hb base letter edgeLift i.val x)
      have hh := (congrArg (fun n => prefixLift hb base letter edgeLift n x) hi).trans (hturn x)
      simpa only [prefixLift,fmod_fin_val] using hh.symm

#print axioms exists_actual_skew_cover_cycle
end GillibertFairTraversal.CyclicLift
