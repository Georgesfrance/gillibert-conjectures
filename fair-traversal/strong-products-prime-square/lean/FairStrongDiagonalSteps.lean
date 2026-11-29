import FairStrongPathSnake
import FairStrongDiagonalMultiplicity

namespace GillibertFairTraversal.StrongSnake

def AdjacentRank {k : ℕ} (x y : Fin k) : Prop := x.val+1=y.val ∨ y.val+1=x.val

def SnakeStep {m n : ℕ} (p : Fin 2) (rev : Bool) (a b : Fin m × Fin n) : Prop :=
  ∃ i j : Fin (n*m),AdjacentRank i j ∧ snakeOrder m n p rev i=a ∧ snakeOrder m n p rev j=b

def outputCol {m : ℕ} (rev : Bool) (x : Fin m) := if rev then x.rev else x

theorem horizontal_rank_step {m n : ℕ} (p : Fin 2) (rev : Bool) (y : Fin n) {x z : Fin m}
    (adj : AdjacentRank x z) :
    SnakeStep p rev (outputCol rev x,if active p x then partner p y else y)
      (outputCol rev z,if active p z then partner p y else y) := by
  let i := (column y).symm x
  let j := (column y).symm z
  have close : AdjacentRank i j := by
    unfold AdjacentRank at *
    dsimp [i,j,column]
    split <;> simp [Fin.rev] <;> omega
  refine ⟨finProdFinEquiv (y,i),finProdFinEquiv (y,j),?_,?_,?_⟩
  · change i.val+m*y.val+1=j.val+m*y.val ∨ j.val+m*y.val+1=i.val+m*y.val
    unfold AdjacentRank at close; omega
  · rw [order_at]
    simp [atCell,i,outputCol]
  · rw [order_at]
    simp [atCell,j,outputCol]

/-- Actual adjacent indices of the serpent generate both diagonals over every
consecutive horizontal step and each selected pair of row ranks. -/
theorem selected_square_gives_two_snake_steps {m n : ℕ} (p : Fin 2) (rev : Bool)
    {x z : Fin m} {y t : Fin n} (xz : AdjacentRank x z) (yt : y.val+1=t.val) (phase : y.val%2=p.val) :
    SnakeStep p rev (x,y) (z,t) ∧ SnakeStep p rev (x,t) (z,y) := by
  let a := outputCol rev x
  let b := outputCol rev z
  have oa : outputCol rev a=x := by cases rev <;> simp [a,outputCol]
  have ob : outputCol rev b=z := by cases rev <;> simp [b,outputCol]
  have ab : AdjacentRank a b := by
    cases rev <;> simp [a,b,outputCol,AdjacentRank,Fin.rev] at * <;> omega
  have py : partner p y=t := by
    apply Fin.ext
    simp [partner,phase,yt,t.isLt]
  have pt : partner p t=y := py ▸ partner_twice p y
  have flip : active p a ↔ ¬active p b := by
    unfold active AdjacentRank at *
    have := p.isLt
    split <;> omega
  have Y := horizontal_rank_step p rev y ab
  have T := horizontal_rank_step p rev t ab
  by_cases ha : active p a
  · have hb := flip.mp ha
    simp only [ha,hb,if_true,if_false,py,pt,oa,ob] at Y T
    exact ⟨T,Y⟩
  · have hb : active p b := by tauto
    simp only [ha,hb,if_true,if_false,py,pt,oa,ob] at Y T
    exact ⟨Y,T⟩


private theorem ordered_diagonal_partner {m n : ℕ} (p : Fin 2) (rev : Bool)
    {c d : Fin n × Fin m} (order : (finProdFinEquiv c).val+1=(finProdFinEquiv d).val)
    (dx : (atCell p rev c).1≠(atCell p rev d).1) (dy : (atCell p rev c).2≠(atCell p rev d).2) :
    partner p (atCell p rev c).2=(atCell p rev d).2 := by
  rcases c with ⟨y,i⟩; rcases d with ⟨z,j⟩
  rcases cells_consecutive order with ⟨yz,_⟩|⟨yz,hi,hj⟩
  · change y=z at yz
    subst z
    dsimp only [atCell] at dy ⊢
    split_ifs at dy ⊢ <;> first | contradiction | rfl | exact partner_twice p _
  · have cx : column y i=column z j := by
      apply Fin.ext
      change y.val+1=z.val at yz
      change i.val+1=m at hi
      change j.val=0 at hj
      simp only [column]; split_ifs <;> simp [Fin.rev] <;> omega
    exact False.elim (dx (by simp [atCell,cx]))

theorem diagonal_step_implies_partner {m n : ℕ} {p : Fin 2} {rev : Bool} {a b : Fin m × Fin n}
    (h : SnakeStep p rev a b) (dx : a.1≠b.1) (dy : a.2≠b.2) : partner p a.2=b.2 := by
  obtain ⟨i,j,ij,rfl,rfl⟩ := h
  obtain ⟨c,rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨d,rfl⟩ := finProdFinEquiv.surjective j
  rw [order_at,order_at] at dx dy ⊢
  rcases ij with h|h
  · exact ordered_diagonal_partner p rev h dx dy
  · have back := ordered_diagonal_partner p rev h (Ne.symm dx) (Ne.symm dy)
    rw [←back,partner_twice]

theorem diagonal_snake_step_iff {m n : ℕ} (p : Fin 2) (rev : Bool)
    {x z : Fin m} {y t : Fin n} (xz : AdjacentRank x z) (yt : y.val+1=t.val) :
    (SnakeStep p rev (x,y) (z,t) ↔ y.val%2=p.val) ∧
    (SnakeStep p rev (x,t) (z,y) ↔ y.val%2=p.val) := by
  have dx : x≠z := by rintro rfl; rcases xz with e|e <;> omega
  have dy : y≠t := by rintro rfl; omega
  have forced (h : partner p y=t) : y.val%2=p.val := by
    have e := congrArg Fin.val h
    simp only [partner] at e
    split_ifs at e <;> omega
  refine ⟨⟨fun h=>forced (diagonal_step_implies_partner h dx dy),fun phase=>(selected_square_gives_two_snake_steps p rev xz yt phase).1⟩,?_⟩
  refine ⟨?_,fun phase=>(selected_square_gives_two_snake_steps p rev xz yt phase).2⟩
  intro h
  have back := diagonal_step_implies_partner h dx (Ne.symm dy)
  change partner p t=y at back
  apply forced
  rw [←back,partner_twice]


open SimpleGraph

theorem walk_edge_of_order_iff {A : Type*} {K : SimpleGraph A} {u v : A} (w : K.Walk u v)
    {k : ℕ} (order : Fin k→A) (support : w.support=List.ofFn order) (a b : A) :
    s(a,b)∈w.edges ↔ ∃ i j : Fin k,AdjacentRank i j ∧ order i=a ∧ order j=b := by
  have size := w.length_support
  rw [support,List.length_ofFn] at size
  have vertex (i : ℕ) (hi : i≤w.length) : w.getVert i=order ⟨i,by omega⟩ := by
    rw [w.getVert_eq_support_getElem hi]
    simp [support]
  rw [w.mk_mem_edges_iff_exists]
  constructor
  · rintro ⟨i,hi,edge⟩
    rw [vertex _ (by omega),vertex _ (by omega),Sym2.eq_iff] at edge
    rcases edge with e|e
    · exact ⟨_,_,Or.inl rfl,e⟩
    · exact ⟨_,_,Or.inr rfl,e.2,e.1⟩
  · rintro ⟨i,j,step,rfl,rfl⟩
    rcases step with step|step
    · refine ⟨i.val,by omega,?_⟩
      rw [vertex _ (by omega),vertex _ (by omega)]; congr 2; exact Fin.ext step
    · refine ⟨j.val,by omega,?_⟩
      rw [vertex _ (by omega),vertex _ (by omega),show s(order i,order j)=s(order j,order i) from Sym2.eq_swap]
      congr 2; exact Fin.ext step

theorem diagonal_walk_edges_iff {m n : ℕ} {K : SimpleGraph (Fin m × Fin n)} {a b}
    (w : K.Walk a b) (p : Fin 2) (rev : Bool) (support : w.support=List.ofFn (snakeOrder m n p rev))
    {x z : Fin m} {y t : Fin n} (xz : AdjacentRank x z) (yt : y.val+1=t.val) :
    (s((x,y),(z,t))∈w.edges ↔ y.val%2=p.val) ∧
    (s((x,t),(z,y))∈w.edges ↔ y.val%2=p.val) := by
  simpa only [walk_edge_of_order_iff w _ support,SnakeStep] using diagonal_snake_step_iff p rev xz yt

#print axioms diagonal_walk_edges_iff

#print axioms diagonal_snake_step_iff

#print axioms selected_square_gives_two_snake_steps
end GillibertFairTraversal.StrongSnake