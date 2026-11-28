import AlternatingSixCycleOrientation
import MinimumCyclePairSupply
import NoOddTwoPairGlobal

namespace GillibertGeodesicDeletion
open SimpleGraph

private theorem oriented_supply_mul_involution_eq_one
    {H : Type*} [Group H] (s m : H) (hm : m*m=1) (h : s*m=1) : s=m := by
  have hh := congrArg (fun z => z*m) h
  simpa only [mul_assoc,hm,mul_one,one_mul] using hh

private theorem oriented_supply_actual_cycle_relation
    {H : Type*} [Group H] (G : SimpleGraph H) (hGirth : G.girth=6)
    (m f : H) (hm : m*m=1) (hf : f*f≠1)
    (hall : ∀ x y, G.Adj x y → y=x*m ∨ y=x*f ∨ y=x*f⁻¹)
    (hcommon : ∀ x, MinimumCycleCommonNeighbour G x (x*m))
    (c : G.Walk 1 1) (hc : c.IsCycle) (hcl : c.length=6)
    (hc1 : c.getVert 1=m) (hc5 : c.getVert 5=f) : m*f*m*f*m*f=1 := by
  classical
  have hmi : m⁻¹=m := by
    have hh := congrArg (fun z => m⁻¹*z) hm
    simpa only [← mul_assoc,inv_mul_cancel,one_mul,mul_one] using hh.symm
  have hfm : f≠m := by intro he; exact hf (by rw [he,hm])
  have hfim : f⁻¹≠m := by
    intro he
    have hh : f=m := by simpa only [inv_inv,hmi] using congrArg Inv.inv he
    exact hfm hh
  have hne (i j : ℕ) (hi : i<6) (hj : j<6) (hij : i≠j) : c.getVert i≠c.getVert j := by
    intro he
    exact hij (hc.getVert_injOn' (by change i ≤ c.length-1; omega)
      (by change j ≤ c.length-1; omega) he)
  have hN (i : ℕ) (hi : i≠0) (hil : i<6) :
      c.getVert i*m=c.getVert (i-1) ∨ c.getVert i*m=c.getVert (i+1) := by
    have hh := common_neighbour_selection_used_on_minimum_cycles G
      (fun x => x*m) hcommon 1 c hc (by omega) (c.getVert i) (c.getVert_mem_support i)
    change c.getVert i*m ∈ c.toSubgraph.neighborSet (c.getVert i) at hh
    rw [hc.neighborSet_toSubgraph_internal hi (by omega)] at hh
    exact hh
  obtain ⟨a,ha⟩ : ∃ a : Bool, c.getVert 2=m*(if a then f else f⁻¹) := by
    rcases hall (c.getVert 1) (c.getVert 2) (c.adj_getVert_succ (by omega)) with he | he | he
    · have hh : c.getVert 2=c.getVert 0 := by simpa only [hc1,hm,Walk.getVert_zero] using he
      exact (hne 2 0 (by omega) (by omega) (by omega) hh).elim
    · exact ⟨true,by simpa [hc1] using he⟩
    · exact ⟨false,by simpa [hc1] using he⟩
  have h3 : c.getVert 3=c.getVert 2*m := by
    rcases hN 2 (by omega) (by omega) with he | he
    · have hs : (if a then f else f⁻¹)*m=1 := by
        apply mul_left_cancel (a:=m)
        simpa only [ha,hc1,mul_assoc,mul_one] using he
      have hh := oriented_supply_mul_involution_eq_one (if a then f else f⁻¹) m hm hs
      cases a
      · exact (hfim (by simpa using hh)).elim
      · exact (hfm (by simpa using hh)).elim
    · exact he.symm
  have h4 : c.getVert 4=f*m := by
    have he6 : c.getVert 6=(1:H) := by simpa only [← hcl] using c.getVert_length
    rcases hN 5 (by omega) (by omega) with he | he
    · simpa only [hc5] using he.symm
    · have hh : f*m=1 := by simpa only [hc5,he6] using he
      exact (hfm (oriented_supply_mul_involution_eq_one f m hm hh)).elim
  obtain ⟨b,hb⟩ : ∃ b : Bool, c.getVert 4=c.getVert 3*(if b then f else f⁻¹) := by
    rcases hall (c.getVert 3) (c.getVert 4) (c.adj_getVert_succ (by omega)) with he | he | he
    · have hh : c.getVert 4=c.getVert 2 := by simpa only [h3,mul_assoc,hm,mul_one] using he
      exact (hne 4 2 (by omega) (by omega) (by omega) hh).elim
    · exact ⟨true,by simpa using he⟩
    · exact ⟨false,by simpa using he⟩
  have hword : m*(if a then f else f⁻¹)*m*(if b then f else f⁻¹)*m*f⁻¹=1 := by
    calc
      _ = c.getVert 4*m*f⁻¹ := by rw [hb,h3,ha]
      _ = 1 := by rw [h4]; simp only [mul_assoc,hm,mul_one,mul_inv_cancel]
  have hcoherent : a=b ∧ b=false := by
    by_contra hmix
    exact hf (mixed_three_signed_hexagon_forces_involution m f hm a b false hmix
      (by simpa [mul_assoc] using hword))
  have hminus : m*f⁻¹*m*f⁻¹*m*f⁻¹=1 := by
    simpa [hcoherent.1,hcoherent.2] using hword
  have hrot : f*m*f*m*f*m=1 := by
    simpa only [mul_inv_rev,inv_inv,hmi,inv_one,mul_assoc] using congrArg Inv.inv hminus
  have hh := congrArg (fun z => m*z*m) hrot
  simpa only [mul_assoc,hm,mul_one,one_mul] using hh

/-- A genuine oriented minimum neighbour pair supplies (mf)^3=1;
no cycle chart, alternating labels, or group relation is assumed. -/
theorem oriented_minimum_pair_supplies_hexagon_relation
    {H : Type*} [Group H] (G : SimpleGraph H) (hGirth : G.girth=6)
    (m f : H) (hm : m*m=1) (hf : f*f≠1)
    (hall : ∀ x y, G.Adj x y → y=x*m ∨ y=x*f ∨ y=x*f⁻¹)
    (hcommon : ∀ x, MinimumCycleCommonNeighbour G x (x*m))
    (hpair : MinimumCyclePair G 1 m f) : m*f*m*f*m*f=1 := by
  classical
  have hkeep := hpair
  obtain ⟨_,d,hd,hdl,hdN⟩ := hkeep
  have hum : G.Adj 1 m := d.toSubgraph.adj_sub (by
    change m ∈ d.toSubgraph.neighborSet 1
    rw [hdN]; simp)
  have huf : G.Adj 1 f := d.toSubgraph.adj_sub (by
    change f ∈ d.toSubgraph.neighborSet 1
    rw [hdN]; simp)
  obtain ⟨q,hc,hcl⟩ := minimumCyclePair_supplies_path G 1 m f hum huf hpair
  let c := (q.cons hum).concat huf.symm
  have hlen : c.length=6 := hcl.trans hGirth
  have hfirst : c.getVert 1=m := by simp [c,Walk.concat_eq_append]
  have hlast : c.getVert 5=f := by
    have hh : c.penultimate=f := Walk.penultimate_concat (q.cons hum) huf.symm
    change c.getVert (c.length-1)=f at hh
    simpa only [hlen] using hh
  exact oriented_supply_actual_cycle_relation G hGirth m f hm hf hall hcommon c hc hlen hfirst hlast

#print axioms oriented_minimum_pair_supplies_hexagon_relation
end GillibertGeodesicDeletion
