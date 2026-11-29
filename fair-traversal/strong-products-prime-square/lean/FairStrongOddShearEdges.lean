import FairStrongOddShear

namespace GillibertFairTraversal.StrongSnake.OddShear
open SimpleGraph

variable {V W : Type} [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
  {a b : V} {c d : W}

def rowEdge (p : G.Walk a b) (σ : Equiv.Perm W) (r : Bool) (e : Sym2 (V×W)) : Prop :=
  ∃ (x z : Fin (p.length+1)) (v : W), AdjacentRank x z ∧ e=s(point p σ r x v,point p σ r z v)

def connectorEdge (p : G.Walk a b) (q : H.Walk c d) (r : Bool) (e : Sym2 (V×W)) : Prop :=
  ∃ i j : Fin (q.length+1), i.val+1=j.val ∧
    let u := p.getVert (flip r (turnCol p.length i)).val
    e=s((u,q.getVert i.val),(u,q.getVert j.val))

private theorem close_column_inv {m n : ℕ} (y : Fin n) {x z : Fin m} (xz : AdjacentRank x z) :
    AdjacentRank ((column y).symm x) ((column y).symm z) := by
  unfold AdjacentRank at *
  unfold column
  split <;> simp [Fin.revPerm_symm,Fin.rev] <;> omega

theorem edges_iff (p : G.Walk a b) (q : H.Walk c d) (hp : p.IsHamiltonian) (hq : q.IsHamiltonian)
    (odd : Odd (p.length+1)) (σ : Equiv.Perm W) (r : Bool)
    {s t} (w : (strongProd G H).Walk s t) (hs : w.support=List.ofFn (traversal p q hp hq σ r))
    (e : Sym2 (V×W)) :
    e∈w.edges ↔ rowEdge p σ r e ∨ connectorEdge p q r e := by
  classical
  let ord := traversal p q hp hq σ r
  have rankedge (i j : Fin ((q.length+1)*(p.length+1))) (close : AdjacentRank i j) :
      s(ord i,ord j)∈w.edges :=
    (walk_edge_of_order_iff w ord hs _ _).mpr ⟨i,j,close,rfl,rfl⟩
  have classify (i j : Fin ((q.length+1)*(p.length+1))) (ij : i.val+1=j.val) :
      rowEdge p σ r s(ord i,ord j) ∨ connectorEdge p q r s(ord i,ord j) := by
    obtain ⟨⟨y,k⟩,rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨z,l⟩,rfl⟩ := finProdFinEquiv.surjective j
    dsimp only [ord]
    rw [traversal_at,traversal_at]
    rcases cells_consecutive ij with ⟨yz,kl⟩|⟨yz,km,l0⟩
    · change y=z at yz; subst z
      refine Or.inl ⟨column y k,column y l,q.getVert y.val,?_,rfl⟩
      unfold AdjacentRank
      unfold column
      split <;> simp [Fin.rev] <;> dsimp at kl <;> omega
    · obtain ⟨hy,hz⟩ := turnaround yz (by simpa using km) l0
      refine Or.inr ⟨y,z,yz,?_⟩
      rw [hy,hz]
      simp [point,rowMap,turn_even odd]
  constructor
  · induction e using Sym2.ind with
    | _ u v =>
      intro he
      obtain ⟨i,j,ij,ha,hb⟩ := (walk_edge_of_order_iff w ord hs u v).mp he
      subst u; subst v
      rcases ij with ij|ji
      · exact classify i j ij
      · rw [show s(ord i,ord j)=s(ord j,ord i) from Sym2.eq_swap]
        exact classify j i ji
  · rintro (⟨x,z,v,xz,rfl⟩|⟨i,j,ij,eq⟩)
    · obtain ⟨y,hy⟩ := (pathHom_bijective q hq).surjective v
      let k := (column y).symm x
      let l := (column y).symm z
      have kl := close_column_inv y xz
      have cr : AdjacentRank (finProdFinEquiv (y,k)) (finProdFinEquiv (y,l)) := by
        change k.val+(p.length+1)*y.val+1=l.val+(p.length+1)*y.val ∨
          l.val+(p.length+1)*y.val+1=k.val+(p.length+1)*y.val
        change k.val+1=l.val ∨ l.val+1=k.val at kl
        omega
      have h := rankedge _ _ cr
      dsimp only [ord] at h
      rw [traversal_at,traversal_at] at h
      change q.getVert y.val=v at hy
      simpa [k,l,hy] using h
    · let l : Fin (p.length+1) := Fin.last _
      let k : Fin (p.length+1) := 0
      have cr : AdjacentRank (finProdFinEquiv (i,l)) (finProdFinEquiv (j,k)) := by
        left
        change p.length + (p.length+1)*i.val+1 = 0+(p.length+1)*j.val
        rw [←ij,Nat.mul_succ]; omega
      have h := rankedge _ _ cr
      dsimp only [ord] at h
      rw [traversal_at,traversal_at] at h
      obtain ⟨h₁,h₂⟩ := turnaround ij (i:=l) (j:=k) rfl rfl
      rw [h₁,h₂] at h
      rw [eq]
      simpa [point,rowMap,turn_even odd] using h

#print axioms edges_iff
end GillibertFairTraversal.StrongSnake.OddShear