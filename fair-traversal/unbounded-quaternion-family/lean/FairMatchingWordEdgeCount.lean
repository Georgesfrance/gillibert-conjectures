import Init

namespace GillibertFairTraversal.MatchingWord
variable {V C : Type} [DecidableEq V] [DecidableEq C]

def usesEdge (x y z t : V) : Nat := if (x=z ∧ y=t) ∨ (x=t ∧ y=z) then 1 else 0

def hits (step : V → C → V) (x y : V) : List C → V → Nat
  | [], _ => 0
  | c::cs, z => usesEdge x y z (step z c) + hits step x y cs (step z c)

omit [DecidableEq V] in
private theorem add_sum (l : List V) (f g : V → Nat) :
    (l.map (fun z => f z+g z)).sum=(l.map f).sum+(l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]; omega

private theorem indicator (l : List V) (x : V) :
    (l.map (fun z => if z=x then 1 else 0)).sum=l.count x := by
  induction l with
  | nil => rfl
  | cons y ys ih => by_cases h : y=x <;> simp [ih,h,Nat.add_comm]

private theorem permuted_count (f : V → V) (inv : ∀ z,f (f z)=z) (l : List V) (x : V) :
    (l.map f).count x=l.count (f x) := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    have iff' : f y=x ↔ y=f x := ⟨fun h => (inv y).symm.trans (congrArg f h),
      fun h => (congrArg f h).trans (inv x)⟩
    by_cases h : f y=x
    · simp [ih,iff'.mp h,inv]
    · have no : y≠f x := fun he => h (iff'.mpr he)
      simp [ih,h,no]

/-- All starts together traverse a specified undirected edge twice for
every occurrence of its colour, independently of the order of the letters. -/
theorem every_edge_count (step : V → C → V)
    (inv : ∀ z c, step (step z c) c=z) (free : ∀ z c,step z c≠z)
    (proper : ∀ z c a,step z c=step z a → c=a)
    (x : V) (a : C) (w : List C) (starts : List V) (once : ∀ z,starts.count z=1) :
    (starts.map (hits step x (step x a) w)).sum = 2*w.count a := by
  induction w generalizing starts with
  | nil => clear once; induction starts <;> simp_all [hits]
  | cons c cs ih =>
    let y := step x a
    have comm (z : V) : usesEdge x y z (step z c) =
        if c=a then (if z=x then 1 else 0)+(if z=y then 1 else 0) else 0 := by
      have hy : y≠x := free _ _
      have back : step y a=x := inv _ _
      by_cases ec : c=a
      · subst c
        by_cases hx : z=x
        · subst z; simp [usesEdge,y,hy,Ne.symm hy]
        · by_cases hz : z=y
          · subst z; simp [usesEdge,back,hy,Ne.symm hy]
          · simp [usesEdge,hx,hz,Ne.symm hx,Ne.symm hz]
      · have e₁ : ¬ (x=z ∧ y=step z c) := by
          rintro ⟨rfl,h⟩; exact ec (proper _ _ _ h.symm)
        have e₂ : ¬ (x=step z c ∧ y=z) := by
          rintro ⟨h,rfl⟩; exact ec (proper _ _ _ (h.symm.trans back.symm))
        simp [usesEdge,ec,e₁,e₂]
    have hs : ∀ z,(starts.map (fun t => step t c)).count z=1 := fun z =>
      (permuted_count _ (fun t => inv t c) starts z).trans (once _)
    have tail := ih _ hs
    simp only [List.map_map,Function.comp_def] at tail
    change (starts.map (fun z => usesEdge x y z (step z c) +
      hits step x y cs (step z c))).sum = _
    rw [add_sum,tail,funext comm,List.count_cons]
    by_cases hc : c=a
    · simp [hc,add_sum,indicator,once,Nat.mul_add,Nat.add_comm]
    · have zero : (starts.map (fun _ => (0:Nat))).sum=0 := by
        clear once hs tail
        induction starts <;> simp_all
      simp [hc,zero]

#print axioms every_edge_count
end GillibertFairTraversal.MatchingWord
