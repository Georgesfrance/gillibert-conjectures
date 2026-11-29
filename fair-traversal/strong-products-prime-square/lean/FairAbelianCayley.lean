import FairAbelianThresholdWalk
import FairGraphIsoTransport
import Mathlib.GroupTheory.GroupAction.Quotient
import FairInvariantThresholdPaths
import Mathlib.Combinatorics.SimpleGraph.Cayley

namespace GillibertFairTraversal
open SimpleGraph SnakeCosets

private def addTranslations {A : Type} [AddCommGroup A] (S : Set A) :
    Multiplicative A →* (addCayley S ≃g addCayley S) where
  toFun g := { toEquiv := Equiv.addLeft g.toAdd
               map_rel_iff' := addCayley_adj_add_iff_right }
  map_one' := by ext x; change 0+x=x; simp
  map_mul' g h := by ext x; change (g.toAdd+h.toAdd)+x=g.toAdd+(h.toAdd+x); exact add_assoc .. 

theorem fair_abelian_cayley {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (S : Set A) (hn : 2 ≤ Fintype.card A) (conn : (addCayley S).Connected) :
    Fair (addCayley S) := by
  classical
  let G := addCayley S
  let : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨u,hu⟩ := conn.preconnected.exists_adj_of_nontrivial 0
  have he : 0 < Fintype.card G.edgeSet := Fintype.card_pos_iff.mpr ⟨⟨s(0,u),hu⟩⟩
  apply fair_of_invariant_threshold_paths G (addTranslations S) hn he
  intro z inv
  let price (x : A) := z s(0,x)
  have translate (g x y : A) : z s(g+x,g+y) = z s(x,y) :=
    inv (Multiplicative.ofAdd g) s(x,y)
  have value (x y : A) : z s(x,y) = price (y-x) := by
    simpa [price] using translate x 0 (y-x)
  have sym (x : A) : price (-x) = price x := by
    have h := value x 0
    simpa only [zero_sub,price,show s(x,0) = s(0,x) from Sym2.eq_swap] using h.symm
  let base := (G.neighborFinset 0).toList
  let le (x y : A) := decide (price y ≤ price x)
  let ds := base.mergeSort le
  have perm : ds.Perm base := List.mergeSort_perm _ _
  have mem (x : A) : x ∈ ds ↔ G.Adj 0 x := by
    rw [perm.mem_iff]
    simp [base]
  have adj (x y : A) : G.Adj x y ↔ y-x ∈ ds := by
    rw [mem]
    have h := addCayley_adj_add_iff_right (s := S) (d := x) (u := 0) (v := y-x)
    simpa [G] using h
  have nd : ds.Nodup := perm.nodup_iff.mpr (Finset.nodup_toList _)
  have nz : (0 : A) ∉ ds := fun h => G.loopless.irrefl _ ((mem _).mp h)
  have closed (x : A) : -x ∈ ds ↔ x ∈ ds := by
    simpa only [zero_sub,sub_zero,← mem] using ((adj x 0).symm.trans ((G.adj_comm x 0).trans (mem x).symm))
  have order : ds.Pairwise (fun x y => price y ≤ price x) := by
    have h := List.pairwise_mergeSort (le := le)
      (fun a b c => by simp [le]; omega) (fun a b => by simp [le]; omega) base
    simpa [le,ds] using h
  obtain ⟨a,b,p,hp,h⟩ := abelian_hamiltonian_threshold_walk G conn ds price z adj nd nz closed sym order
    (fun x y _ => value x y)
  refine ⟨a,b,p,hp,fun i => ?_⟩
  have all := twice_edges_eq_order_times_directions G ds nd adj
  have high := twice_threshold_edges G ds nd adj z price (fun x y _ => value x y) i
  have bound := Nat.mul_le_mul_left (Fintype.card A) (h i)
  rw [← Nat.mul_assoc, Nat.mul_comm (Fintype.card A) (Fintype.card A-1),Nat.mul_assoc,
      ← high, ← Nat.mul_assoc (Fintype.card A) ds.length, ← all] at bound
  apply (Nat.mul_le_mul_left_iff (by decide : 0 < 2)).mp
  convert bound using 1 <;> ac_rfl

/-- A transitive abelian group of graph symmetries suffices; the action may
have a nontrivial stabilizer and the acting group itself may be infinite. -/
theorem fair_of_transitive_abelian_action {V A : Type} [Fintype V] [DecidableEq V]
    [AddCommGroup A] [AddAction A V] (G : SimpleGraph V)
    (hn : 2 ≤ Fintype.card V) (conn : G.Connected)
    (trans : ∀ x y : V, ∃ a : A, a +ᵥ x = y)
    (aut : ∀ (a : A) (x y : V), G.Adj (a +ᵥ x) (a +ᵥ y) ↔ G.Adj x y) : Fair G := by
  classical
  obtain ⟨v⟩ := conn.nonempty
  let H := AddAction.stabilizer A v
  let Q := A ⧸ H
  let q : A →+ Q := QuotientAddGroup.mk' H
  let orbitMap : AddAction.orbit A v ≃ V := Equiv.ofBijective Subtype.val
    ⟨Subtype.val_injective,fun x => ⟨⟨x,AddAction.mem_orbit_iff.mpr (trans v x)⟩,rfl⟩⟩
  let e : Q ≃ V := (AddAction.orbitEquivQuotientStabilizer A v).symm.trans orbitMap
  have eval (a : A) : e (q a) = a +ᵥ v := rfl
  let S : Set Q := {x | G.Adj v (e x)}
  have diff (x y : Q) : -x+y ∈ S ↔ G.Adj (e x) (e y) := by
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective H x
    obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective H y
    change G.Adj v (e (-q a+q b)) ↔ G.Adj (e (q a)) (e (q b))
    rw [← map_neg,← map_add,eval,eval,eval]
    have h := aut a v ((-a+b) +ᵥ v)
    simpa only [← add_vadd,add_neg_cancel_left] using h.symm
  let iso : addCayley S ≃g G := {
    toEquiv := e
    map_rel_iff' := by
      intro x y
      change G.Adj (e x) (e y) ↔ _
      rw [addCayley_adj,diff,diff]
      constructor
      · intro h
        exact ⟨fun eq => h.ne (congrArg e eq),Or.inl h⟩
      · rintro ⟨_,h | h⟩
        · exact h
        · exact h.symm }
  let _ : Fintype Q := Fintype.ofEquiv V e.symm
  exact fair_of_graphIso iso (fair_abelian_cayley S (by rwa [Fintype.card_congr e])
    (iso.connected_iff.mpr conn))

#print axioms fair_of_transitive_abelian_action
#print axioms fair_abelian_cayley
end GillibertFairTraversal
