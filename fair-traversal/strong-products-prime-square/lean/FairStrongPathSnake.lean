import FairCyclicVoltageEnumerationWalk
import Mathlib

namespace GillibertFairTraversal.StrongSnake
open SimpleGraph

/-- Swap disjoint consecutive pairs whose lower rank has the chosen parity. -/
def partner {n : ℕ} (p : Fin 2) (j : Fin n) : Fin n :=
  ⟨if j.val % 2 = p.val then (if j.val+1 < n then j.val+1 else j.val)
   else (j.val-1), by have := j.isLt; split_ifs <;> omega⟩

theorem partner_twice {n : ℕ} (p : Fin 2) (j : Fin n) : partner p (partner p j) = j := by
  apply Fin.ext
  have := p.isLt
  have := j.isLt
  simp only [partner]
  split_ifs <;> omega

def rowPerm {n : ℕ} (p : Fin 2) : Equiv.Perm (Fin n) := Function.Involutive.toPerm _ (partner_twice p)

def active {m : ℕ} (p : Fin 2) (x : Fin m) : Prop :=
  x.val % 2 = if m % 2 = 0 then 1-p.val else 1

instance {m : ℕ} (p : Fin 2) (x : Fin m) : Decidable (active p x) := by unfold active; infer_instance

def column {n m : ℕ} (y : Fin n) : Equiv.Perm (Fin m) :=
  if y.val%2=0 then Equiv.refl _ else Fin.revPerm

def atCell {n m : ℕ} (p : Fin 2) (reverse : Bool) (c : Fin n × Fin m) : Fin m × Fin n :=
  let x := column c.1 c.2
  (if reverse then x.rev else x, if active p x then partner p c.1 else c.1)

private theorem cell_injective {n m : ℕ} (p : Fin 2) (rev : Bool) :
    Function.Injective (@atCell n m p rev) := by
  rintro ⟨y,i⟩ ⟨z,j⟩ h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  change (if rev then (column y i).rev else column y i) = (if rev then (column z j).rev else column z j) at hx
  change (if active p (column y i) then partner p y else y) = (if active p (column z j) then partner p z else z) at hy
  have xx : column y i = column z j := by cases rev <;> simpa using hx
  rw [← xx] at hy
  split at hy
  · have yz : y=z := Function.Involutive.injective (partner_twice p) hy
    subst z
    exact Prod.ext rfl ((column y).injective xx)
  · subst z
    exact Prod.ext rfl ((column y).injective xx)

noncomputable def cellEquiv {n m : ℕ} (p : Fin 2) (rev : Bool) : Fin n × Fin m ≃ Fin m × Fin n :=
  Equiv.ofBijective _ ⟨cell_injective p rev,
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨cell_injective p rev,by simp [Nat.mul_comm]⟩ |>.2⟩

noncomputable def snakeOrder (m n : ℕ) (p : Fin 2) (rev : Bool) :
    Fin (n*m) ≃ Fin m × Fin n := finProdFinEquiv.symm.trans (cellEquiv p rev)

theorem order_at {n m : ℕ} (p : Fin 2) (rev : Bool) (c : Fin n × Fin m) :
    snakeOrder m n p rev (finProdFinEquiv c) = atCell p rev c := by
  change cellEquiv p rev (finProdFinEquiv.symm (finProdFinEquiv c)) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem partner_near {n : ℕ} (p : Fin 2) (y : Fin n) :
    y = partner p y ∨ (pathGraph n).Adj y (partner p y) := by
  rw [Fin.ext_iff,pathGraph_adj]
  simp only [partner]
  split_ifs <;> omega

theorem partner_of_lower {n : ℕ} (p : Fin 2) {y z : Fin n} (yz : y.val+1=z.val)
    (hy : y.val%2=p.val) : partner p y=z ∧ partner p z=y := by
  have first : partner p y=z := by apply Fin.ext; simp only [partner,hy,if_true]; split <;> omega
  exact ⟨first,first ▸ partner_twice p y⟩

private theorem horizontal_cols {m n : ℕ} (y : Fin n) {i j : Fin m} (ij : i.val+1=j.val) :
    (pathGraph m).Adj (column y i) (column y j) := by
  rw [pathGraph_adj]
  simp only [column]
  split <;> simp [Fin.rev] <;> omega

private theorem reverse_cols {m : ℕ} (r : Bool) {x z : Fin m} (h : (pathGraph m).Adj x z) :
    (pathGraph m).Adj (if r then x.rev else x) (if r then z.rev else z) := by
  rw [pathGraph_adj] at h ⊢
  cases r <;> simp [Fin.rev] <;> omega

theorem row_step {m n : ℕ} (K : SimpleGraph (Fin m × Fin n))
    (horizontal : ∀ {x z : Fin m} {y : Fin n}, (pathGraph m).Adj x z → K.Adj (x,y) (z,y))
    (diagonal : ∀ {x z : Fin m} {y w : Fin n}, (pathGraph m).Adj x z → (pathGraph n).Adj y w →
      K.Adj (x,y) (z,w))
    (p : Fin 2) (r : Bool) (y : Fin n) {i j : Fin m} (ij : i.val+1=j.val) :
    K.Adj (atCell p r (y,i)) (atCell p r (y,j)) := by
  have hx := reverse_cols r (horizontal_cols y ij)
  have near := partner_near p y
  dsimp only [atCell]
  by_cases a : active p (column y i) <;> by_cases b : active p (column y j) <;> simp only [a,b,if_true,if_false] 
  · exact horizontal hx
  · rcases near with e|e
    · rw [←e]; exact horizontal hx
    · exact diagonal hx e.symm
  · rcases near with e|e
    · rw [←e]; exact horizontal hx
    · exact diagonal hx e
  · exact horizontal hx

theorem turnaround_step {m n : ℕ} (K : SimpleGraph (Fin m × Fin n))
    (vertical : ∀ {x : Fin m} {y w : Fin n}, (pathGraph n).Adj y w → K.Adj (x,y) (x,w))
    (p : Fin 2) (r : Bool) {y z : Fin n} {i j : Fin m} (yz : y.val+1=z.val)
    (hi : i.val+1=m) (hj : j.val=0) :
    K.Adj (atCell p r (y,i)) (atCell p r (z,j)) := by
  have cx : column y i = column z j := by
    apply Fin.ext
    simp only [column]
    split_ifs <;> simp [Fin.rev] <;> omega
  have ap : active p (column y i) → y.val%2=p.val := by
    have := p.isLt
    simp only [active,column]
    split_ifs <;> simp [Fin.rev] <;> omega
  have turn : (pathGraph n).Adj y z := pathGraph_adj.mpr (Or.inl yz)
  dsimp only [atCell]
  rw [←cx]
  by_cases ha : active p (column y i) <;> simp only [ha, if_true, if_false]
  · obtain ⟨hy,hz⟩ := partner_of_lower p yz (ap ha)
    rw [hy,hz]
    exact vertical turn.symm
  · exact vertical turn


/-- A successor index either advances one offset or turns into the next row. -/
theorem cells_consecutive {m n : ℕ} {c d : Fin n × Fin m}
    (h : (finProdFinEquiv c).val+1=(finProdFinEquiv d).val) :
    (c.1=d.1 ∧ c.2.val+1=d.2.val) ∨
    (c.1.val+1=d.1.val ∧ c.2.val+1=m ∧ d.2.val=0) := by
  obtain ⟨y,i⟩ := c
  obtain ⟨z,j⟩ := d
  change i.val+m*y.val+1=j.val+m*z.val at h
  by_cases hi : i.val+1 < m
  · let k : Fin m := ⟨i.val+1,hi⟩
    have eq : (y,k)=(z,j) := finProdFinEquiv.injective (Fin.ext (show k.val+m*y.val=j.val+m*z.val by dsimp [k]; omega))
    exact Or.inl ⟨(show y = z from congrArg Prod.fst eq),congrArg (fun t : Fin n × Fin m => t.2.val) eq⟩
  · have him : i.val+1=m := by omega
    have em : m*(y.val+1)=j.val+m*z.val := by rw [Nat.mul_succ]; omega
    have yz : y.val+1 < n := by
      by_contra! hn
      have ge := Nat.mul_le_mul_left m hn
      have lt := (finProdFinEquiv (z,j)).isLt
      change j.val+m*z.val < n*m at lt
      rw [Nat.mul_comm n m] at lt
      omega
    let w : Fin n := ⟨y.val+1,yz⟩
    let k : Fin m := ⟨0,by omega⟩
    have eq : (w,k)=(z,j) := finProdFinEquiv.injective (Fin.ext (show k.val+m*w.val=j.val+m*z.val by simpa [k,w] using em))
    exact Or.inr ⟨congrArg (fun t : Fin n × Fin m => t.1.val) eq,him,
      (congrArg (fun t : Fin n × Fin m => t.2.val) eq).symm⟩

theorem snake_hamiltonian {m n : ℕ} (K : SimpleGraph (Fin m × Fin n))
    (horizontal : ∀ {x z : Fin m} {y : Fin n}, (pathGraph m).Adj x z → K.Adj (x,y) (z,y))
    (vertical : ∀ {x : Fin m} {y w : Fin n}, (pathGraph n).Adj y w → K.Adj (x,y) (x,w))
    (diagonal : ∀ {x z : Fin m} {y w : Fin n}, (pathGraph m).Adj x z → (pathGraph n).Adj y w →
      K.Adj (x,y) (z,w))
    (hm : 0 < m) (hn : 0 < n) (p : Fin 2) (r : Bool) :
    ∃ a b, ∃ w : K.Walk a b, w.IsHamiltonian ∧ w.support = List.ofFn (snakeOrder m n p r) := by
  have step (i : ℕ) (hi : i+1 < n*m) :
      K.Adj (snakeOrder m n p r ⟨i,by omega⟩) (snakeOrder m n p r ⟨i+1,hi⟩) := by
    obtain ⟨⟨y,j⟩,hj⟩ := (@finProdFinEquiv n m).surjective ⟨i,by omega⟩
    obtain ⟨⟨z,k⟩,hk⟩ := (@finProdFinEquiv n m).surjective ⟨i+1,hi⟩
    rw [←hj,←hk,order_at,order_at]
    rcases cells_consecutive (c := (y,j)) (d := (z,k)) (by rw [hj,hk]) with ⟨yz,jk⟩|⟨yz,jm,k0⟩
    · change y=z at yz
      subst z
      exact row_step K horizontal diagonal p r y jk
    · exact turnaround_step K vertical p r yz jm k0
  let w := CyclicVoltage.enumerationWalk K (Nat.mul_pos hn hm) (snakeOrder m n p r) step
  exact ⟨w.1,w.2.1,w.2.2,CyclicVoltage.enumerationWalk_isHamiltonian _ _ _ _,
    CyclicVoltage.enumerationWalk_support _ _ _ _⟩

#print axioms snake_hamiltonian

end GillibertFairTraversal.StrongSnake