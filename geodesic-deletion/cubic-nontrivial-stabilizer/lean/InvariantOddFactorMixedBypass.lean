import CompleteOrbitMixedBypass
import OrientedMixedBypass
import EquivariantOddOrientation

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- Both orbit cases are derived from vertex transitivity. The only
remaining cycle-supply premise is the shortest mixed cycle through the
specified surviving pair. -/
theorem invariant_odd_factor_mixed_pair_geodesic_bypass
    {V : Type*} [Fintype V] [DecidableEq V]
    (G F M : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel F.Adj] [DecidableRel M.Adj]
    (hdecomp : G = F ⊔ M)
    (hdis : ∀ x y, M.Adj x y → ¬ F.Adj x y)
    (hreg : ∀ x, G.degree x = 3) (hFdeg : ∀ x, F.degree x = 2)
    (hMdeg : ∀ x, M.degree x = 1)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y)
    (hFinv : ∀ (φ : G ≃g G) x y, F.Adj (φ x) (φ y) ↔ F.Adj x y)
    (hMinv : ∀ (φ : G ≃g G) x y, M.Adj (φ x) (φ y) ↔ M.Adj x y)
    (h : ℕ)
    (hminimum : ∀ (a : V) (c : G.Walk a a), c.IsCycle →
      WalkUsesMatching M c → h ≤ c.length)
    (hFodd : ∀ (a : V) (c : F.Walk a a), c.IsCycle → Odd c.length)
    {w : V} (d : F.Walk w w) (hd : d.IsCycle)
    {u v s t : V} (p : G.Walk u v) (hp : p.length = G.dist u v)
    (hus : G.Adj u s) (hut : G.Adj u t)
    (hMs : M.Adj u s) (hFt : F.Adj u t)
    (hsout : s ∉ p.support) (htout : t ∉ p.support)
    (q : G.Walk s t) (hc : ((q.cons hus).concat hut.symm).IsCycle)
    (hlen : ((q.cons hus).concat hut.symm).length = h) :
    (G.induce {z | z ∉ p.support}).Reachable ⟨s,hsout⟩ ⟨t,htout⟩ := by
  classical
  rcases neighbour_orbit_complete_or_equivariant_selection G F hVT hFdeg hFinv
      u t hFt with hcomplete | ⟨succ,hsucc,horbit,hequiv,hbij⟩
  · exact complete_orbit_mixed_pair_geodesic_bypass G F M hdecomp hdis hreg hMdeg
      hMinv h hminimum hFodd p hp hus hut hMs hFt hcomplete hsout htout q hc hlen
  · have hodd := hFodd w d hd
    obtain ⟨hmutual,hedge⟩ := equivariant_odd_neighbour_selection_orients_edges
      G F hVT hFdeg succ hsucc hequiv hbij d hd hodd
    let σ : Equiv.Perm V := Equiv.ofBijective succ hbij
    have hpred (x y : V) : x = succ y ↔ y = σ.symm x := by
      constructor
      · intro he
        apply σ.injective
        change succ y = σ (σ.symm x)
        simpa only [σ.apply_symm_apply] using he.symm
      · intro he
        change x = σ y
        rw [he,σ.apply_symm_apply]
    have horient : ∀ x y, F.Adj x y ↔ y = σ x ∨ y = σ.symm x := by
      intro x y
      change F.Adj x y ↔ y = succ x ∨ y = σ.symm x
      exact (hedge x y).trans (or_congr Iff.rfl (hpred x y))
    have hne : ∀ x, σ x ≠ σ.symm x := by
      intro x he
      apply hmutual x
      change σ (σ x) = x
      have hh := congrArg σ he
      simpa only [σ.apply_symm_apply] using hh
    exact oriented_mixed_pair_geodesic_bypass G F M hdecomp hdis hreg hMdeg hMinv
      σ horient hne h hminimum hFodd p hp hus hut hMs hFt horbit hsout htout q hc hlen

#print axioms invariant_odd_factor_mixed_pair_geodesic_bypass
end GillibertGeodesicDeletion
