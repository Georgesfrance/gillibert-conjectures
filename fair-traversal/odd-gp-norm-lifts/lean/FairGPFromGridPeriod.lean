import FairGPHamiltonianFromGridPeriod
import FairHamiltonSupportEdgeCount
import FairRepeatedLayerChangeCount
import FairGeneralizedPetersenSpokeRichFairness

namespace GillibertFairTraversal.GeneralizedPetersen.NormLift
open SimpleGraph

/-- Finite integer-grid data suffice to obtain the exact unweighted,
integer-multiplicity Fair conclusion for the larger graph. -/
theorem fair_from_grid_period
    {m r k k₀ q : ℕ} {a b : ℤ} [NeZero (m*r)]
    (hm : 4 ≤ m) (hr : 0 < r) (hres : (k : ZMod m) = k₀)
    (hroot : ((m*r : ℕ) : ℤ) ∣ (k : ℤ)^2+1)
    (hclosed : (m : ℤ) ∣ a+b*k)
    (hnorm : a^2+b^2 = ((m*q : ℕ) : ℤ)) (hcop : Nat.Coprime r q)
    (pos : ℕ → Position)
    (hbase : Function.Injective (fun i : Fin (2*m) => vertex m k₀ (pos i.val)))
    (hstart : pos 0 = ⟨false,0,0⟩) (hend : pos (2*m) = ⟨false,a,b⟩)
    (hsteps : ∀ i : Fin (2*m),
      pos (i.val+1) = advance (pos i.val) 's' ∨
      pos (i.val+1) = advance (pos i.val) '+' ∨
      pos (i.val+1) = advance (pos i.val) '-')
    (hrim : (pos 0).inner = (pos (2*m-1)).inner)
    (hspokes : 2*m ≤ 3*(RepeatedLayerChange.baseChanges
      (fun i : Fin (2*m) => (pos i.val).inner)).card) :
    Fair (graph (m*r) k) := by
  classical
  have hn : 4 ≤ m*r := le_trans hm (Nat.le_mul_of_pos_right m hr)
  have hcast := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hroot
  push_cast at hcast
  have hsquare : (k : ZMod (m*r))^2 = -1 := eq_neg_iff_add_eq_zero.mpr hcast
  have hk : (k : ZMod (m*r)) ≠ 0 := by
    intro hz
    have hh : (k : ZMod (m*r))*0=(k : ZMod (m*r))*1 := by rw [hz]; simp
    exact CyclicVoltage.cyclic_one_ne_zero (m*r) (by omega)
      (SquareActions.scale_injective (m*r) k (Or.inr hsquare) hh).symm
  obtain ⟨u,v,p,hp,hs⟩ := exists_hamiltonian_from_grid_period (by omega : 3 ≤ m)
    hr hk hres hroot hclosed hnorm hcop pos hbase hstart hend hsteps
  apply SquareActions.fair_of_actual_spoke_rich_path (m*r) k hn (Or.inr hsquare) p hp
  let f := fun i : Fin (2*m) => (pos i.val).inner
  have hclosedLayer : f ⟨0,by omega⟩ = f ⟨2*m-1,by omega⟩ := hrim
  have hfreq := RepeatedLayerChange.repeated_spoke_count (by omega : 0 < 2*m) f hclosedLayer r
  have he := filtered_edge_count_of_hamiltonian_support p hp _ hs
    (fun e => e.map Prod.fst=s(false,true))
  rw [he]
  change 2*(m*r) ≤ 3*(Finset.univ.filter fun j : Fin (r*(2*m)-1) =>
    s(RepeatedLayerChange.layerAt (by omega : 0<2*m) f j.val,
      RepeatedLayerChange.layerAt (by omega : 0<2*m) f (j.val+1)) = s(false,true)).card
  rw [hfreq]
  have h := Nat.mul_le_mul_left r hspokes
  simpa only [f, Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm] using h

#print axioms fair_from_grid_period
end GillibertFairTraversal.GeneralizedPetersen.NormLift
