import FairGPGridProjection
import FairPeriodicCoverHamiltonPath
import FairGPNormLiftOrder
import FairGeneralizedPetersenSquareActions

namespace GillibertFairTraversal.GeneralizedPetersen.NormLift

/-- Concrete finite period data in the integer grid lift to an actual
Hamilton path. Its support is specified to allow subsequent spoke counting. -/
theorem exists_hamiltonian_from_grid_period
    {m r k k₀ q : ℕ} {a b : ℤ} [NeZero (m*r)]
    (hm : 3 ≤ m) (hr : 0 < r) (hk : (k : ZMod (m*r)) ≠ 0)
    (hres : (k : ZMod m) = k₀)
    (hroot : ((m*r : ℕ) : ℤ) ∣ (k : ℤ)^2+1)
    (hclosed : (m : ℤ) ∣ a+b*k)
    (hnorm : a^2+b^2 = ((m*q : ℕ) : ℤ)) (hcop : Nat.Coprime r q)
    (pos : ℕ → Position)
    (hbase : Function.Injective (fun i : Fin (2*m) => vertex m k₀ (pos i.val)))
    (hstart : pos 0 = ⟨false,0,0⟩) (hend : pos (2*m) = ⟨false,a,b⟩)
    (hsteps : ∀ i : Fin (2*m),
      pos (i.val+1) = advance (pos i.val) 's' ∨
      pos (i.val+1) = advance (pos i.val) '+' ∨
      pos (i.val+1) = advance (pos i.val) '-') :
    ∃ u v, ∃ p : (graph (m*r) k).Walk u v, p.IsHamiltonian ∧
      p.support = List.ofFn (fun j : Fin (r*(2*m)) =>
        PeriodicCover.position (2*m) (fun i => (pos i).inner)
          (fun i => (vertex (m*r) k (pos i)).2) ((a+b*(k : ℤ) : ℤ) : ZMod (m*r)) j.val) := by
  classical
  let π : ZMod (m*r) →+* ZMod m := ZMod.castHom (dvd_mul_right m r) _
  have hm0 : 0 < m := by omega
  have hprod : 3 ≤ m*r := le_trans hm (Nat.le_mul_of_pos_right m hr)
  have hperiod : 2 ≤ 2*m := by omega
  have hgeneric := PeriodicCover.exists_hamiltonian_periodic_cover (graph (m*r) k)
    π.toAddMonoidHom (2*m) r hperiod hr
  have hbool : Classical.decEq Bool = instDecidableEqBool := Subsingleton.elim _ _
  have hzmod : Classical.decEq (ZMod (m*r)) = ZMod.decidableEq (m*r) :=
    Subsingleton.elim _ _
  rw [hbool,hzmod] at hgeneric
  apply hgeneric
  · intro i j hij
    apply hbase
    change ((pos i.val).inner,π (vertex (m*r) k (pos i.val)).2) =
      ((pos j.val).inner,π (vertex (m*r) k (pos j.val)).2) at hij
    simp only [π,project_cell_coordinates hres] at hij
    simpa only [vertex] using hij
  · obtain ⟨z,hz⟩ := hclosed
    change π (((a+b*(k : ℤ)) : ℤ) : ZMod (m*r)) = 0
    rw [map_intCast,hz]
    push_cast
    simp
  · exact voltage_addOrderOf_of_coprime_norm_quotient hm0 hr hroot hclosed hnorm hcop
  · simp only [Fintype.card_prod,Fintype.card_bool,ZMod.card]
    ring
  · intro c x y hxy
    simpa only [SquareActions.shift_apply, add_comm c] using
      ((SquareActions.shift (m*r) k c).map_rel_iff.mpr hxy)
  · intro j hj
    exact projected_grid_step hprod hk (hsteps ⟨j,by omega⟩)
  · let t := 2*m-1
    have ht : t+1 = 2*m := by dsimp [t]; omega
    have hedge := projected_grid_step hprod hk (hsteps ⟨t, by dsimp [t]; omega⟩)
    change (graph (m*r) k).Adj (vertex (m*r) k (pos t)) (vertex (m*r) k (pos (t+1))) at hedge
    rw [ht,hend] at hedge
    rw [hstart]
    simpa [t,vertex, add_comm, mul_comm] using hedge

#print axioms exists_hamiltonian_from_grid_period
end GillibertFairTraversal.GeneralizedPetersen.NormLift
