import GeodesicNeighbourBound

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- A geodesic cannot twice traverse transitions given by the same involutive
automorphism: translating the intervening segment removes both steps. -/
theorem geodesic_cannot_repeat_involutive_transition
    {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hp : p.length = G.dist a b)
    (φ : G ≃g G) (hinv : Function.Involutive φ)
    (i j : ℕ) (hij : i < j) (hj : j < p.length)
    (hiφ : p.getVert (i+1) = φ (p.getVert i))
    (hjφ : p.getVert (j+1) = φ (p.getVert j)) : False := by
  let r := (p.drop (i+1)).take (j-(i+1))
  have hlen : r.length = j-(i+1) := by
    simp [r, Walk.take_length, Walk.drop_length,
      Nat.min_eq_left (show j-(i+1) ≤ p.length-(i+1) by omega)]
  have hstart : φ (p.getVert (i+1)) = p.getVert i := by
    rw [hiφ, hinv]
  have hend : φ ((p.drop (i+1)).getVert (j-(i+1))) = p.getVert (j+1) := by
    rw [Walk.drop_getVert, show i+1+(j-(i+1)) = j by omega]
    exact hjφ.symm
  let q : G.Walk (p.getVert i) (p.getVert (j+1)) :=
    (r.map φ.toHom).copy hstart hend
  have hq : q.length = j-(i+1) := by
    simpa [q] using hlen
  have hd := G.dist_le q
  rw [geodesic_dist_getVert p hp i (j+1) (by omega) (by omega),
    Nat.dist_eq_sub_of_le (by omega : i ≤ j+1), hq] at hd
  omega

#print axioms geodesic_cannot_repeat_involutive_transition
end GillibertGeodesicDeletion
