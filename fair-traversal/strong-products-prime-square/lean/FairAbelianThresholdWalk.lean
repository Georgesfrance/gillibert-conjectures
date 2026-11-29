import FairSnakeCosets
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

namespace GillibertFairTraversal.SnakeCosets
open SimpleGraph

private theorem weight_support {A : Type*} {G : SimpleGraph A}
    (z : Sym2 A → ℕ) (w : A → A → ℕ) (agrees : ∀ x y, G.Adj x y → z s(x,y) = w x y)
    {a b : A} (p : G.Walk a b) : pathWeight w p.support = (p.edges.map z).sum := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    rw [Walk.support_cons,Walk.edges_cons,List.map_cons,List.sum_cons,← ih,agrees _ _ h]
    conv_lhs => rw [← p.cons_tail_support]
    rw [pathWeight,p.cons_tail_support]

theorem abelian_hamiltonian_threshold_walk {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (G : SimpleGraph A) (conn : G.Connected) (ds : List A) (price : A → ℕ) (z : Sym2 A → ℕ)
    (adj : ∀ x y, G.Adj x y ↔ y-x ∈ ds) (distinct : ds.Nodup) (nz : (0 : A) ∉ ds)
    (closed : ∀ x, -x ∈ ds ↔ x ∈ ds) (sym : ∀ x, price (-x) = price x)
    (order : ds.Pairwise (fun x y => price y ≤ price x))
    (agrees : ∀ x y, G.Adj x y → z s(x,y) = price (y-x)) :
    ∃ a b, ∃ p : G.Walk a b, p.IsHamiltonian ∧ ∀ i : ℕ,
      (Fintype.card A-1)*(ds.filter (fun x => decide (i < price x))).length ≤
      ds.length * (p.edges.map (fun e => if i < z e then 1 else 0)).sum := by
  classical
  let T := (Tour.origin (A := A)).follow ds
  have dirs {v : A} (h : v ∈ ds) : v ∈ T.carrier := Tour.mem_follow_carrier _ _ _ (Or.inr h)
  have reach {a b : A} (p : G.Walk a b) (ha : a ∈ T.carrier) : b ∈ T.carrier := by
    induction p with
    | nil => exact ha
    | cons h p ih =>
      apply ih
      simpa using T.carrier.add_mem (dirs ((adj _ _).mp h)) ha
  have full (v : A) : v ∈ T.vertices := by
    obtain ⟨p⟩ := conn (0 : A) v
    exact (T.covers v).mpr (reach p T.carrier.zero_mem)
  have ne : T.vertices ≠ [] := by
    intro h
    simpa [h] using full 0
  have hc : T.vertices.IsChain G.Adj := by
    have h := Tour.follow_chain (Tour.origin (A := A)) ds {x | x ∈ ds}
      (fun x hx => (closed x).mpr hx) (fun _ h => h) (by simp [Tour.origin])
    exact h.imp (fun x y hxy => (adj x y).mpr hxy)
  let p := Walk.ofSupport T.vertices ne hc
  have supp : p.support = T.vertices := Walk.support_ofSupport ne hc
  have hp : p.IsPath := p.isPath_def.mpr (by simpa only [supp] using T.uniqueVertices)
  refine ⟨_,_,p,hp.isHamiltonian_of_mem (fun x => by simpa only [supp] using full x),?_⟩
  have len : T.vertices.length = Fintype.card A := by
    rw [← List.toFinset_card_of_nodup T.uniqueVertices]
    rw [show T.vertices.toFinset = Finset.univ from Finset.ext (by simp [full])]
    rfl
  intro i
  have h := Tour.ordered_threshold_quota ds price distinct nz closed sym order i
  have eq := weight_support (fun e => if i < z e then 1 else 0)
    (fun x y => if y-x ∈ ds ∧ i < price (y-x) then 1 else 0)
    (fun x y hxy => by simp [agrees x y hxy,(adj x y).mp hxy]) p
  rw [supp] at eq
  rw [← eq,← len]
  exact h

theorem twice_edges_eq_order_times_directions {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (G : SimpleGraph A) [DecidableRel G.Adj] (ds : List A) (nd : ds.Nodup)
    (adj : ∀ x y, G.Adj x y ↔ y-x ∈ ds) :
    2 * Fintype.card G.edgeSet = Fintype.card A * ds.length := by
  classical
  have deg (x : A) : G.degree x = ds.length := by
    let E : G.neighborSet x ≃ (ds.toFinset : Finset A) := {
      toFun := fun y => ⟨y.val-x,List.mem_toFinset.mpr ((adj _ _).mp y.property)⟩
      invFun := fun v => ⟨v.val+x,(adj _ _).mpr (by simpa using List.mem_toFinset.mp v.property)⟩
      left_inv := fun y => Subtype.ext (by simp)
      right_inv := fun v => Subtype.ext (by simp) }
    simpa only [← G.card_neighborSet_eq_degree,Fintype.card_coe,List.toFinset_card_of_nodup nd]
      using Fintype.card_congr E
  simpa only [deg,Finset.sum_const,Finset.card_univ,smul_eq_mul,G.edgeFinset_card]
    using G.sum_degrees_eq_twice_card_edges.symm

theorem twice_threshold_edges {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (G : SimpleGraph A) [DecidableRel G.Adj] (ds : List A) (nd : ds.Nodup)
    (adj : ∀ x y, G.Adj x y ↔ y-x ∈ ds) (z : Sym2 A → ℕ) (price : A → ℕ)
    (agrees : ∀ x y, G.Adj x y → z s(x,y) = price (y-x)) (i : ℕ) :
    2*(∑ e : G.edgeSet, if i < z e.val then 1 else 0) =
      Fintype.card A*(ds.filter (fun x => decide (i < price x))).length := by
  classical
  let K : SimpleGraph A := {
    Adj := fun x y => G.Adj x y ∧ i < z s(x,y)
    symm := ⟨fun x y h => ⟨h.1.symm,by rw [show s(y,x) = s(x,y) from Sym2.eq_swap]; exact h.2⟩⟩
    loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  have mem (e : Sym2 A) : e ∈ K.edgeSet ↔ e ∈ G.edgeSet ∧ i < z e := by
    induction e using Sym2.ind with | _ x y => rfl
  let E : K.edgeSet ≃ {e : G.edgeSet // i < z e.val} := {
    toFun := fun e => ⟨⟨_,((mem _).mp e.property).1⟩,((mem _).mp e.property).2⟩
    invFun := fun e => ⟨_,(mem _).mpr ⟨e.val.property,e.property⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have count := twice_edges_eq_order_times_directions K _ (nd.filter (fun x => decide (i < price x)))
    (fun x y => by
      change (G.Adj x y ∧ i < z s(x,y)) ↔ _
      simp only [List.mem_filter,decide_eq_true_eq]
      constructor
      · intro h
        exact ⟨(adj _ _).mp h.1,(agrees _ _ h.1) ▸ h.2⟩
      · intro h
        have ha := (adj x y).mpr h.1
        exact ⟨ha,by simpa only [agrees _ _ ha] using h.2⟩)
  rw [Fintype.card_congr E,Fintype.card_subtype] at count
  simpa using count

#print axioms twice_edges_eq_order_times_directions
#print axioms twice_threshold_edges

#print axioms abelian_hamiltonian_threshold_walk
end GillibertFairTraversal.SnakeCosets
