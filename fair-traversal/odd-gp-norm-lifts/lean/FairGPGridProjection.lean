import FairGPNormLiftSeeds
import FairGeneralizedPetersenRimEdges

namespace GillibertFairTraversal.GeneralizedPetersen.NormLift

/-- The three moves on the integer grid project to genuine edges even
when the signs of the two integer coordinates change within the word. -/
theorem projected_grid_step {n k : ℕ} (hn : 3 ≤ n) (hk : (k : ZMod n) ≠ 0)
    {p q : Position} (h : q = advance p 's' ∨ q = advance p '+' ∨ q = advance p '-') :
    (graph n k).Adj (vertex n k p) (vertex n k q) := by
  rcases p with ⟨l,a,b⟩
  let x : ZMod n := a + k*(b : ZMod n)
  rcases h with rfl | rfl | rfl
  · cases l
    · exact spoke_adj n k x
    · exact (spoke_adj n k x).symm
  · cases l
    · convert outer_adj n k hn x using 1 <;>
        simp [vertex,advance,x,add_assoc,add_comm,add_left_comm]
    · convert inner_adj n k hk x using 1 <;>
        simp [vertex,advance,x,mul_add,add_assoc]
  · cases l
    · have he := (outer_adj n k hn (x-1)).symm
      convert he using 1 <;> simp [vertex,advance,x,sub_eq_add_neg,add_assoc,add_comm,add_left_comm]
    · have he := (inner_adj n k hk (x-k)).symm
      convert he using 1 <;> simp [vertex,advance,x,sub_eq_add_neg,mul_add,add_assoc,add_comm,add_left_comm]

theorem project_cell_coordinates {m r k k₀ : ℕ} (hk : (k : ZMod m) = k₀)
    (pos : Position) :
    (ZMod.castHom (dvd_mul_right m r) (ZMod m)) (vertex (m*r) k pos).2 =
      (vertex m k₀ pos).2 := by
  simp only [vertex,map_add,map_mul,map_intCast,map_natCast,hk]

#print axioms projected_grid_step
#print axioms project_cell_coordinates
end GillibertFairTraversal.GeneralizedPetersen.NormLift
