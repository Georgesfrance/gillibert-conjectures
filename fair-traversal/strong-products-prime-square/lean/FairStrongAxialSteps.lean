import FairStrongAxialMultiplicity
import FairStrongDiagonalSteps
namespace GillibertFairTraversal.StrongSnake
open SimpleGraph Finset

def connector {n m : ℕ} (x : Fin m) (i : Fin n) : Prop :=
  (i.val%2=0 ∧ x.val+1=m) ∨ (i.val%2=1 ∧ x.val=0)

private theorem involCol {m} (r) (x : Fin m) : columnImage r (columnImage r x)=x := by
  cases r <;> simp [columnImage]
private theorem colClose {m} (r) {x y : Fin m} (h : AdjacentRank x y) :
    AdjacentRank (columnImage r x) (columnImage r y) := by
  cases r <;> simp [columnImage,AdjacentRank,Fin.rev] at * <;> omega
private theorem rowClose {m n} (w : Fin n) {x y : Fin m} (h : AdjacentRank x y) :
    AdjacentRank (column w x) (column w y) := by
  simp only [column]; split <;> simp [AdjacentRank,Fin.rev] at * <;> omega
private theorem rowInvol {m n} (w : Fin n) (x : Fin m) : column w (column w x)=x := by
  simp only [column]; split <;> simp
private theorem step_symm {m n p r} {a b : Fin m × Fin n} (h : SnakeStep p r a b) : SnakeStep p r b a := by
  obtain ⟨i,j,h,hi,hj⟩ := h
  exact ⟨j,i,h.symm,hj,hi⟩

private theorem all_steps {m n} (p : Fin 2) (r : Bool) (u v : Fin m × Fin n)
    (h : SnakeStep p r u v) :
    (∃ z x y,AdjacentRank x y ∧ s(u,v)=s(pos p r x z,pos p r y z)) ∨
    (∃ (z w : Fin n) (x : Fin m),z.val+1=w.val ∧ connector x z ∧
        s(u,v)=s((columnImage r x,z),(columnImage r x,w))) := by
  have fwd (i j : Fin (n*m)) (step : i.val+1=j.val) :
      (∃ z x y,AdjacentRank x y ∧ s(snakeOrder m n p r i,snakeOrder m n p r j)=s(pos p r x z,pos p r y z)) ∨
      (∃ (z w : Fin n) (x : Fin m),z.val+1=w.val ∧ connector x z ∧
        s(snakeOrder m n p r i,snakeOrder m n p r j)=s((columnImage r x,z),(columnImage r x,w))) := by
    obtain ⟨⟨y,a⟩,rfl⟩ := (@finProdFinEquiv n m).surjective i
    obtain ⟨⟨z,b⟩,rfl⟩ := (@finProdFinEquiv n m).surjective j
    rw [order_at,order_at,atCell_eq_pos,atCell_eq_pos]
    rcases cells_consecutive step with ⟨eq,succ⟩|⟨yz,am,b0⟩
    · change y=z at eq; subst z
      exact Or.inl ⟨y,column y a,column y b,rowClose y (Or.inl succ),rfl⟩
    · change y.val+1=z.val at yz
      change a.val+1=m at am
      change b.val=0 at b0
      have eq : column y a=column z b := by
        apply Fin.ext; simp only [column]; split_ifs <;> simp [Fin.rev] <;> omega
      have prop : connector (column y a) y := by
        unfold connector; simp only [column]; split <;> simp [Fin.rev] <;> omega
      right; refine ⟨y,z,column y a,yz,prop,?_⟩
      rw [←eq,connector_image p r _ _ _ yz prop]
  obtain ⟨i,j,h,rfl,rfl⟩ := h
  rcases h with f|b
  · exact fwd i j f
  · rcases fwd j i b with ⟨z,x,y,xy,eq⟩|⟨z,w,x,zw,endx,eq⟩
    · exact Or.inl ⟨z,x,y,xy,Sym2.eq_swap.trans eq⟩
    · exact Or.inr ⟨z,w,x,zw,endx,Sym2.eq_swap.trans eq⟩

private theorem row_step_at {m n} (p : Fin 2) (r : Bool) (w : Fin n) {x y : Fin m}
    (h : AdjacentRank x y) : SnakeStep p r (pos p r x w) (pos p r y w) := by
  let i := column w x
  let j := column w y
  have a := rowClose w h
  refine ⟨finProdFinEquiv (w,i),finProdFinEquiv (w,j),?_,?_,?_⟩
  · change i.val+m*w.val+1=j.val+m*w.val ∨ j.val+m*w.val+1=i.val+m*w.val
    change i.val+1=j.val ∨ j.val+1=i.val at a
    omega
  · rw [order_at,atCell_eq_pos,rowInvol]
  · rw [order_at,atCell_eq_pos,rowInvol]

theorem horizontal_step_iff {m n} (p : Fin 2) (r : Bool) (w : Fin n) {a b : Fin m} (ne : a≠b) :
    SnakeStep p r (a,w) (b,w) ↔ AdjacentRank a b ∧ partner p w=w := by
  constructor
  · intro h
    rcases all_steps p r _ _ h with ⟨j,x,y,adj,eq⟩|⟨j,k,x,succ,anc,eq⟩
    · rcases Sym2.eq_iff.mp eq with eq|eq
      all_goals
        have f₁ := congrArg Prod.fst eq.1
        have f₂ := congrArg Prod.fst eq.2
        have s₁ := congrArg Prod.snd eq.1
        have s₂ := congrArg Prod.snd eq.2
        dsimp only [pos,Prod.fst,Prod.snd] at f₁ f₂
        have ad := colClose r adj
        have fix : j=w ∧ partner p j=j := by
          rcases adj with A|A
          · apply (horizontal_row_iff p r A j w).mp; grind
          · apply (horizontal_row_iff p r A j w).mp; grind
        obtain ⟨rfl,hfix⟩ := fix
        exact ⟨by first | simpa [AdjacentRank,f₁,f₂] using ad | simpa [AdjacentRank,f₁,f₂] using ad.symm, hfix⟩
    · rcases Sym2.eq_iff.mp eq with eq|eq <;>
        exact (ne ((congrArg Prod.fst eq.1).trans (congrArg Prod.fst eq.2).symm)).elim
  · rintro ⟨h,fix⟩
    have s := row_step_at p r w (colClose r h)
    simpa [pos,involCol,fix] using s

private theorem connector_exists {m n : ℕ} (hm : 0 < m) (p : Fin 2) (r : Bool) {i j : Fin n}
    (succ : i.val+1=j.val) {x : Fin m} (anc : connector x i) :
    SnakeStep p r (columnImage r x,i) (columnImage r x,j) := by
  let a : Fin m := ⟨m-1,by omega⟩
  let b : Fin m := ⟨0,hm⟩
  have cx : column i a=x := by
    apply Fin.ext; unfold connector at anc; simp only [column]; split <;> simp [a,Fin.rev] <;> omega
  have cy : column j b=x := by
    apply Fin.ext; unfold connector at anc; simp only [column]; split <;> simp [b,Fin.rev] <;> omega
  have rank : AdjacentRank (finProdFinEquiv (i,a)) (finProdFinEquiv (j,b)) := by
    left; change (m-1)+m*i.val+1=0+m*j.val
    rw [←succ,Nat.mul_succ]; omega
  have eq := connector_image p r x i j succ anc
  rcases Sym2.eq_iff.mp eq with h|h
  · refine ⟨finProdFinEquiv (i,a),finProdFinEquiv (j,b),rank,?_,?_⟩ <;> rw [order_at,atCell_eq_pos]
    · exact cx ▸ h.1
    · exact cy ▸ h.2
  · refine ⟨finProdFinEquiv (j,b),finProdFinEquiv (i,a),rank.symm,?_,?_⟩ <;> rw [order_at,atCell_eq_pos]
    · exact cy ▸ h.2
    · exact cx ▸ h.1

theorem vertical_step_iff {m n} (p : Fin 2) (r : Bool) (x : Fin m) {i j : Fin n}
    (succ : i.val+1=j.val) :
    SnakeStep p r (x,i) (x,j) ↔ connector (columnImage r x) i := by
  constructor
  · intro h
    rcases all_steps p r _ _ h with ⟨k,a,b,adj,eq⟩|⟨k,l,a,next,anc,eq⟩
    · have neq : columnImage r a≠columnImage r b := by
        have h := colClose r adj
        unfold AdjacentRank at h; intro e; rw [e] at h; omega
      rcases Sym2.eq_iff.mp eq with eq|eq <;>
        apply False.elim <;> apply neq <;> first
          | exact (congrArg Prod.fst eq.1).symm.trans (congrArg Prod.fst eq.2)
          | exact (congrArg Prod.fst eq.2).symm.trans (congrArg Prod.fst eq.1)
    · rcases Sym2.eq_iff.mp eq with eq|eq
      · have xx : x=columnImage r a := congrArg Prod.fst eq.1
        have ii : i=k := congrArg Prod.snd eq.1
        simpa [xx,ii,involCol] using anc
      · have ii : i=l := congrArg Prod.snd eq.1
        have jj : j=k := congrArg Prod.snd eq.2
        subst i; subst j; omega
  · intro anc
    have h := connector_exists (Nat.zero_lt_of_lt x.isLt) p r succ anc
    simpa [involCol] using h


open scoped Classical

theorem horizontal_step_count {m n} (w : Fin n) {a b : Fin m} (ne : a≠b) :
    (∑ p : Fin 2, ∑ r : Bool, if SnakeStep p r (a,w) (b,w) then 1 else 0 : ℕ) =
    2*(if AdjacentRank a b then 1 else 0)*((if w.val=0 then 1 else 0)+(if w.val+1=n then 1 else 0)) := by
  simp only [horizontal_step_iff _ _ _ ne]
  by_cases h : AdjacentRank a b
  · simp only [h,true_and,ite_true,Nat.mul_one,Fintype.sum_bool]
    rw [Finset.sum_add_distrib,stationary_phase_count]; omega
  · simp [h]

private theorem connector_count {m n} (x : Fin m) (i : Fin n) :
    (∑ r : Bool, if connector (columnImage r x) i then 1 else 0 : ℕ) =
    (if x.val=0 then 1 else 0)+(if x.val+1=m then 1 else 0) := by
  rw [Fintype.sum_bool]
  simp only [columnImage, Bool.false_eq_true, ite_false, ite_true,connector,Fin.rev]
  split_ifs <;> omega

private theorem vert_close {m n p r} (x : Fin m) {i j : Fin n}
    (h : SnakeStep p r (x,i) (x,j)) : AdjacentRank i j := by
  rcases all_steps p r _ _ h with ⟨k,a,b,adj,eq⟩|⟨k,l,a,next,anc,eq⟩
  · have neq : columnImage r a≠columnImage r b := by
      have h := colClose r adj
      unfold AdjacentRank at h; intro e; rw [e] at h; omega
    rcases Sym2.eq_iff.mp eq with eq|eq <;>
      apply False.elim <;> apply neq <;> first
        | exact (congrArg Prod.fst eq.1).symm.trans (congrArg Prod.fst eq.2)
        | exact (congrArg Prod.fst eq.2).symm.trans (congrArg Prod.fst eq.1)
  · rcases Sym2.eq_iff.mp eq with e|e
    · have a : i=k := congrArg Prod.snd e.1
      have b : j=l := congrArg Prod.snd e.2
      exact Or.inl (a ▸ b ▸ next)
    · have a : i=l := congrArg Prod.snd e.1
      have b : j=k := congrArg Prod.snd e.2
      exact Or.inr (a ▸ b ▸ next)

theorem vertical_step_count {m n} (x : Fin m) {i j : Fin n} (_ne : i≠j) :
    (∑ p : Fin 2, ∑ r : Bool, if SnakeStep p r (x,i) (x,j) then 1 else 0 : ℕ) =
    2*(if AdjacentRank i j then 1 else 0)*((if x.val=0 then 1 else 0)+(if x.val+1=m then 1 else 0)) := by
  by_cases h : AdjacentRank i j
  · simp only [h,ite_true,Nat.mul_one]
    rcases h with h|h
    · simp only [vertical_step_iff _ _ _ h,connector_count,Fin.sum_univ_two]; omega
    · have sym (p : Fin 2) (r : Bool) : SnakeStep p r (x,i) (x,j) ↔ SnakeStep p r (x,j) (x,i) :=
        ⟨step_symm,step_symm⟩
      simp only [sym,vertical_step_iff _ _ _ h,connector_count,Fin.sum_univ_two]; omega
  · have hf (p : Fin 2) (r : Bool) : ¬ SnakeStep p r (x,i) (x,j) := fun hh => h (vert_close x hh)
    simp [h,hf]

#print axioms horizontal_step_count
#print axioms vertical_step_count

#print axioms horizontal_step_iff
#print axioms vertical_step_iff
end GillibertFairTraversal.StrongSnake