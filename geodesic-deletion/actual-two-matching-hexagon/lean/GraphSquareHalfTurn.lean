import SquareHalfTurn

namespace GillibertGeodesicDeletion
open SimpleGraph

private theorem permutation_of_invariant_finite_embedding
    {I V : Type*} [Fintype I] (e : I → V) (he : Function.Injective e)
    (φ : V ≃ V) (hstable : ∀ i, ∃ j, φ (e i) = e j) :
    ∃ p : Equiv.Perm I, ∀ i, φ (e i) = e (p i) := by
  classical
  let f : I → I := fun i => Classical.choose (hstable i)
  have hf : ∀ i, φ (e i) = e (f i) := fun i => Classical.choose_spec (hstable i)
  have hinj : Function.Injective f := by
    intro i j hij
    apply he
    apply φ.injective
    rw [hf i,hf j,hij]
  exact ⟨Equiv.ofBijective f ⟨hinj,Finite.injective_iff_surjective.mp hinj⟩,hf⟩

/-- A half-turn of an induced square is realized by a graph automorphism
when two given global automorphisms preserve that square and move its
first vertex to a neighbour and its opposite, respectively. -/
theorem graph_square_half_turn_of_two_automorphisms
    {V : Type*} (G : SimpleGraph V) (e : Fin 4 → V) (he : Function.Injective e)
    (hAdj : ∀ i j, G.Adj (e i) (e j) ↔ SquareAdj i j)
    (φ ψ : G ≃g G)
    (hφstable : ∀ i, ∃ j, φ (e i) = e j)
    (hψstable : ∀ i, ∃ j, ψ (e i) = e j)
    (hφ0 : φ (e 0) = e 1) (hψ0 : ψ (e 0) = e 2) :
    ∃ χ : G ≃g G, ∀ i, χ (e i) = e (squareHalfTurn i) := by
  classical
  obtain ⟨p,hp⟩ := permutation_of_invariant_finite_embedding e he φ.toEquiv hφstable
  obtain ⟨q,hq⟩ := permutation_of_invariant_finite_embedding e he ψ.toEquiv hψstable
  change ∀ i, φ (e i) = e (p i) at hp
  change ∀ i, ψ (e i) = e (q i) at hq
  have hpres (θ : G ≃g G) (s : Equiv.Perm (Fin 4))
      (hs : ∀ i, θ (e i) = e (s i)) : IsSquareSymmetry s := by
    intro i j
    rw [← hAdj (s i) (s j),← hs i,← hs j,← hAdj i j]
    constructor
    · intro h
      simpa using θ.symm.toHom.map_adj h
    · exact θ.toHom.map_adj
  have hp0 : p 0 = 1 := he ((hp 0).symm.trans hφ0)
  have hq0 : q 0 = 2 := he ((hq 0).symm.trans hψ0)
  rcases square_generators_supply_half_turn p q (hpres φ p hp) (hpres ψ q hq) hp0 hq0
      with hpp | hqR | hpq
  · refine ⟨φ*φ,?_⟩
    intro i
    change φ (φ (e i)) = e (squareHalfTurn i)
    rw [hp i,hp (p i)]
    have hh : p (p i) = squareHalfTurn i := congrArg (fun s : Equiv.Perm (Fin 4) => s i) hpp
    exact congrArg e hh
  · refine ⟨ψ,?_⟩
    intro i
    rw [hq i,hqR]
  · refine ⟨(φ*ψ)*(φ*ψ),?_⟩
    intro i
    change φ (ψ (φ (ψ (e i)))) = e (squareHalfTurn i)
    rw [hq i,hp (q i),hq (p (q i)),hp (q (p (q i)))]
    have hh : p (q (p (q i))) = squareHalfTurn i :=
      congrArg (fun s : Equiv.Perm (Fin 4) => s i) hpq
    exact congrArg e hh

#print axioms graph_square_half_turn_of_two_automorphisms
end GillibertGeodesicDeletion
