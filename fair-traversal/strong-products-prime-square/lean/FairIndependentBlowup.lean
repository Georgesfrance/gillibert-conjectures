import FairIndependentCopyLabels
import FairGraphIsoTransport

namespace GillibertFairTraversal.IndependentCopies
open SimpleGraph PathSequences PermutationBundle

private theorem subtype_sum {I : Type} [Fintype I] (p : I → Prop) [DecidablePred p] (f : I → ℕ) :
    (∑ z : Subtype p,f z.val)=∑ z : I,if p z then f z else 0 := by
  rw [←Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) f).symm

theorem fair_two_or_more {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (reg : ∀ v,G.degree v=d) (hn : 2≤Fintype.card V)
    (base : Fair G) (n : ℕ) : Fair (graph G (Fin (n+2))) := by
  classical
  obtain ⟨P⟩ := family_exists G d reg hn base
  let C := Fin (n+2)
  let J := Idx P × History (Idx P) (n+1)
  let good (z : J) := valid (allowed P) (n+1) z.1 z.2=true
  let I := Subtype good
  let D := d*P.t
  let K := (n+2)*D^(n+1)*(2*P.k)+(n+1)*D^n*(2*P.t^2)
  have hd := P.degree_pos
  have hk := P.covered
  have ht : 0<P.t := by
    have hi := P.incidence
    have := Nat.mul_pos hd hk
    by_contra! hz
    rw [show P.t=0 by omega,Nat.zero_mul] at hi
    omega
  have hD : 0<D := Nat.mul_pos hd ht
  have hK : 0<K := by dsimp [K]; positivity
  have inhabitedI : Nonempty I := by
    let j : Idx P := (false,⟨0,P.positive⟩)
    have count := completions (allowed P) D (in_count P reg) (n+1) j
    by_contra! emp
    have zero (s : History (Idx P) (n+1)) : valid (allowed P) (n+1) j s=false := by
      by_contra! h
      exact emp.false (⟨⟨j,s⟩,by simpa using h⟩ : I)
    simp [zero] at count
    exact (Nat.ne_of_gt (Nat.pow_pos hD)) count.symm
  let : Nonempty I := inhabitedI
  have real (z : I) := exists_hamiltonian_of_valid P (n+1) z.val.1 z.val.2 z.property
  choose a b q hq heq using real
  let moved (z : I × (V → C)) := (q z.1).map (shift z.2).toHom
  have ham (z : I × (V → C)) : (moved z).IsHamiltonian :=
    (hq z.1).map (shift z.2).toHom (shift z.2).bijective
  apply fair_of_uniform_finite_family _ _ _ moved ham (Fintype.card C^(Fintype.card V-2)*K)
    (Nat.mul_pos (Nat.pow_pos (by exact Fintype.card_pos)) hK)
  intro edge has
  induction edge using Sym2.ind with
  | _ s t =>
    obtain ⟨l,x⟩ := s
    obtain ⟨m,y⟩ := t
    have hxy : G.Adj x y := has
    rw [Finset.card_eq_sum_ones,Finset.sum_filter]
    simp_rw [←CartesianCoverage.hamiltonian_edge_count _ (ham _) _]
    simp only [Fintype.sum_prod_type,moved,actual_edge_total _ hxy.ne l m,←Finset.mul_sum]
    apply congrArg (fun k : ℕ => Fintype.card C^(Fintype.card V-2)*k)
    let f (z : J) := score (fun i => (path P i).edges.count s(x,y)) (gapUse P x y) (n+1) z.1 z.2
    trans ∑ i : I, f i.val
    · exact Finset.sum_congr rfl (fun i _ => heq i x y)
    rw [subtype_sum good f,
      Fintype.sum_prod_type]
    exact projected_edge_total P reg hxy n

theorem fair_independent_blowup {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (reg : ∀ v,G.degree v=d) (hn : 2≤Fintype.card V)
    (base : Fair G) (p : ℕ) (hp : 0<p) : Fair (graph G (Fin p)) := by
  cases p with
  | zero => omega
  | succ n =>
    cases n with
    | zero =>
      let iso : G ≃g graph G (Fin 1) :=
        { toFun := fun v => (0,v)
          invFun := Prod.snd
          left_inv := fun _ => rfl
          right_inv := fun _ => Prod.ext (Subsingleton.elim _ _) rfl
          map_rel_iff' := Iff.rfl }
      exact fair_of_graphIso iso base
    | succ n => exact fair_two_or_more G d reg hn base n

#print axioms fair_independent_blowup
end GillibertFairTraversal.IndependentCopies