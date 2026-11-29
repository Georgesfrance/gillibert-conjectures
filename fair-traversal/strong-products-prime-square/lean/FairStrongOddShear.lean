import FairStrongSnakeTransport
import FairStrongDiagonalSteps

namespace GillibertFairTraversal.StrongSnake.OddShear
open SimpleGraph

variable {V W : Type} [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
  {a b : V} {c d : W}

def rowMap {m : ℕ} (σ : Equiv.Perm W) (x : Fin m) : Equiv.Perm W :=
  if x.val%2=0 then Equiv.refl _ else σ

def flip {m : ℕ} (r : Bool) : Equiv.Perm (Fin m) :=
  if r then Fin.revPerm else Equiv.refl _

def point (p : G.Walk a b) (σ : Equiv.Perm W) (r : Bool) (x : Fin (p.length+1)) (v : W) :
    V × W := (p.getVert (flip r x).val, rowMap σ x v)

noncomputable def traversal (p : G.Walk a b) (q : H.Walk c d) (hp : p.IsHamiltonian)
    (hq : q.IsHamiltonian) (σ : Equiv.Perm W) (r : Bool) :
    Fin ((q.length+1)*(p.length+1)) ≃ V × W := by
  let f (t : Fin (q.length+1) × Fin (p.length+1)) :=
    point p σ r (column t.1 t.2) (q.getVert t.1.val)
  refine finProdFinEquiv.symm.trans (Equiv.ofBijective f ⟨?_,?_⟩)
  · rintro ⟨y,i⟩ ⟨z,j⟩ h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    have xx : column y i = column z j :=
      (flip r).injective ((pathHom_bijective p hp).injective hx)
    change rowMap σ (column y i) (pathHom q y) = rowMap σ (column z j) (pathHom q z) at hy
    rw [←xx] at hy
    have yz := (pathHom_bijective q hq).injective ((rowMap σ _).injective hy)
    subst z
    exact Prod.ext rfl ((column y).injective xx)
  · rintro ⟨u,v⟩
    obtain ⟨i,hi⟩ := (pathHom_bijective p hp).surjective u
    let x := (flip r).symm i
    obtain ⟨y,hy⟩ := (pathHom_bijective q hq).surjective ((rowMap σ x).symm v)
    refine ⟨(y,(column y).symm x),?_⟩
    change point p σ r (column y ((column y).symm x)) (pathHom q y)=(u,v)
    rw [Equiv.apply_symm_apply,hy]
    exact Prod.ext (by simpa [x,point] using (show p.getVert i.val=u from hi)) (Equiv.apply_symm_apply _ _)

theorem traversal_at (p : G.Walk a b) (q : H.Walk c d) (hp : p.IsHamiltonian) (hq : q.IsHamiltonian)
    (σ : Equiv.Perm W) (r : Bool) (y : Fin (q.length+1)) (i : Fin (p.length+1)) :
    traversal p q hp hq σ r (finProdFinEquiv (y,i)) =
      point p σ r (column y i) (q.getVert y.val) := by simp [traversal]; rfl

private theorem column_preserves {m n : ℕ} (y : Fin n) {i j : Fin m} (h : AdjacentRank i j) :
    AdjacentRank (column y i) (column y j) := by
  unfold AdjacentRank at *
  simp only [column]
  split <;> simp [Fin.rev] <;> omega

private theorem flip_preserves {m : ℕ} (r : Bool) {x z : Fin m} (h : AdjacentRank x z) :
    AdjacentRank (flip r x) (flip r z) := by
  unfold AdjacentRank at *
  cases r <;> simp [flip,Fin.rev] <;> omega

omit [DecidableEq V] [DecidableEq W] in
theorem within_row (p : G.Walk a b) (σ : Equiv.Perm W) (move : ∀ v,H.Adj v (σ v))
    (r : Bool) {x z : Fin (p.length+1)} (xz : AdjacentRank x z) (v : W) :
    G.Adj (point p σ r x v).1 (point p σ r z v).1 ∧
    H.Adj (point p σ r x v).2 (point p σ r z v).2 := by
  refine ⟨(pathHom p).map_adj (pathGraph_adj.mpr (flip_preserves r xz)),?_⟩
  unfold AdjacentRank at xz
  change H.Adj (rowMap σ x v) (rowMap σ z v)
  unfold rowMap
  split_ifs with hx hz hz
  · omega
  · exact move v
  · exact (move v).symm
  · omega

def turnCol (k : ℕ) {n : ℕ} (y : Fin n) : Fin (k+1) :=
  if y.val%2=0 then Fin.last k else 0

theorem turnaround {m n : ℕ} {y z : Fin n} (yz : y.val+1=z.val) {i j : Fin (m+1)}
    (hi : i.val=m) (hj : j.val=0) :
    column y i = turnCol m y ∧ column z j=turnCol m y := by
  have hzero : (0 : Fin (m+1)).val=0 := rfl
  constructor <;> apply Fin.ext <;> unfold column turnCol <;>
    split_ifs <;> simp [Fin.rev] <;> omega

theorem turn_even {k n : ℕ} (odd : Odd (k+1)) (y : Fin n) : (turnCol k y).val%2=0 := by
  obtain ⟨l,hl⟩ := odd
  unfold turnCol; split <;> simp <;> omega

theorem hamiltonian (p : G.Walk a b) (q : H.Walk c d)
    (hp : p.IsHamiltonian) (hq : q.IsHamiltonian) (odd : Odd (p.length+1))
    (σ : Equiv.Perm W) (move : ∀ v,H.Adj v (σ v)) (r : Bool) :
    ∃ s t, ∃ w : (strongProd G H).Walk s t, w.IsHamiltonian ∧
      w.support=List.ofFn (traversal p q hp hq σ r) := by
  let ord := traversal p q hp hq σ r
  have step (i : ℕ) (hi : i+1 < (q.length+1)*(p.length+1)) :
      (strongProd G H).Adj (ord ⟨i,by omega⟩) (ord ⟨i+1,hi⟩) := by
    obtain ⟨⟨y,j⟩,hj⟩ := (@finProdFinEquiv (q.length+1) (p.length+1)).surjective ⟨i,by omega⟩
    obtain ⟨⟨z,k⟩,hk⟩ := (@finProdFinEquiv (q.length+1) (p.length+1)).surjective ⟨i+1,hi⟩
    dsimp only [ord]
    rw [←hj,←hk,traversal_at,traversal_at]
    rcases cells_consecutive (c := (y,j)) (d := (z,k)) (by rw [hj,hk]) with ⟨yz,jk⟩|⟨yz,jm,k0⟩
    · change y=z at yz
      subst z
      exact Or.inr (Or.inr (within_row p σ move r (column_preserves y (Or.inl jk)) _))
    · obtain ⟨hy,hz⟩ := turnaround yz (by simpa using jm) k0
      rw [hy,hz]
      refine Or.inr (Or.inl ⟨rfl,?_⟩)
      simpa [point,rowMap,turn_even odd] using
        (show H.Adj (q.getVert y.val) (q.getVert z.val) from
          (pathHom q).map_adj (pathGraph_adj.mpr (Or.inl yz)))
  let w := CyclicVoltage.enumerationWalk _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) ord step
  exact ⟨w.1,w.2.1,w.2.2,CyclicVoltage.enumerationWalk_isHamiltonian _ _ _ _,
    CyclicVoltage.enumerationWalk_support _ _ _ _⟩

#print axioms hamiltonian
end GillibertFairTraversal.StrongSnake.OddShear