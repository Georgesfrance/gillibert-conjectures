import FairAbelianCayley
import FairPrimeSquareAbelianOrbit
import FairPrimeSquareBlocks
import FairTransitiveSylow
import Mathlib.Algebra.Order.Group.Action.End
import Mathlib.Algebra.Group.Action.TypeTags

namespace GillibertFairTraversal.PrimeSquare
open MulAction
open scoped IsMulCommutative

/-- Every connected vertex-transitive simple graph of prime-square order meets
the full Fair Traversal conclusion. No Cayley presentation is an input. -/
theorem fair_prime_square_order {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (conn : G.Connected)
    (trans : ∀ x y : V,∃ f : G ≃g G,f x=y)
    (p : ℕ) (hp : p.Prime) (size : Fintype.card V=p^2) : Fair G := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : IsPretransitive (G ≃g G) V := ⟨trans⟩
  have card : Nat.card V=p^2 := (Nat.card_eq_fintype_card).trans size
  let : Finite (G ≃g G) := Finite.of_injective (fun f : G ≃g G => (f : V → V))
    (fun _ _ h => RelIso.ext (congrFun h))
  let P : Sylow p (G ≃g G) := Classical.choice inferInstance
  let : IsPretransitive P V := sylow_pretransitive_of_prime_power card P
  obtain ⟨z,central,_,orbits,_⟩ := PrimeSquareBlocks.exists_central_blocks p P V P.isPGroup' card
  obtain ⟨x⟩ := conn.nonempty
  obtain ⟨K,ab,acts⟩ := abelian_transitive_of_central_orbit p P.isPGroup' card x z central (orbits x)
  let : IsMulCommutative K := ab
  let : IsPretransitive K V := acts
  apply fair_of_transitive_abelian_action (A:=Additive K) G (by rw [size]; nlinarith [hp.two_le]) conn
  · intro v w
    obtain ⟨g,h⟩ := exists_smul_eq K v w
    exact ⟨Additive.ofMul g,h⟩
  · intro a v w
    exact (a.toMul.val.val : G ≃g G).map_rel_iff

#print axioms fair_prime_square_order
end GillibertFairTraversal.PrimeSquare