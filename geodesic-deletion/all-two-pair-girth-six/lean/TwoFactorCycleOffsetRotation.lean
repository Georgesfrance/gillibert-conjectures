import TwoFactorCycleRotation
namespace GillibertGeodesicDeletion
open SimpleGraph

theorem offset_two_factor_neighbour_eq
    {V : Type*} [Fintype V] (F:SimpleGraph V) [DecidableRel F.Adj]
    (hdeg:∀x,F.degree x=2) {x a b z:V}
    (ha:F.Adj x a) (hb:F.Adj x b) (hab:a≠b) (hz:F.Adj x z) : z=a∨z=b := by
  classical
  have hs:({a,b}:Finset V)=F.neighborFinset x := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      simp only [Finset.mem_insert,Finset.mem_singleton] at hy
      rcases hy with rfl|rfl
      · simpa using ha
      · simpa using hb
    · simp [hdeg,hab]
  have hm:z∈({a,b}:Finset V):=by rw [hs]; simpa using hz
  simpa only [Finset.mem_insert,Finset.mem_singleton] using hm

/-- An ordered image of the first cycle edge fixes any positive rotation
offset, through the closing vertex. No local symmetry is assumed. -/
theorem two_factor_cycle_offset_rotation_step
    {V : Type*} [Fintype V] (G F:SimpleGraph V) [DecidableRel F.Adj]
    (hdeg:∀x,F.degree x=2) (φ:G≃gG)
    (hinv:∀x y,F.Adj (φ x) (φ y)↔F.Adj x y)
    {u:V} (c:F.Walk u u) (hc:c.IsCycle)
    (d:ℕ) (hd:1≤d) (h0:φ u=c.getVert d) (h1:φ (c.getVert 1)=c.getVert (d+1)) :
    ∀i,i+d≤c.length→φ (c.getVert i)=c.getVert (i+d) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hil
    by_cases hi0:i=0
    · simpa only [hi0,Walk.getVert_zero,Nat.zero_add] using h0
    by_cases hi1:i=1
    · simpa only [hi1,Nat.add_comm 1 d] using h1
    have hi2 : 2 ≤ i := by omega
    have hprev:F.Adj (c.getVert (i+d-1)) (c.getVert (i+d-2)) := by
      have hh:=c.adj_getVert_succ (by omega : i+d-2<c.length)
      simpa only [show i+d-2+1=i+d-1 by omega] using hh.symm
    have hnext:F.Adj (c.getVert (i+d-1)) (c.getVert (i+d)) := by
      have hh:=c.adj_getVert_succ (by omega : i+d-1<c.length)
      simpa only [show i+d-1+1=i+d by omega] using hh
    have hne:c.getVert (i+d-2)≠c.getVert (i+d) := by
      intro he
      by_cases hend:i+d=c.length
      · have he':c.getVert (i+d-2)=c.getVert 0 := by
          simpa only [hend,Walk.getVert_length,Walk.getVert_zero] using he
        have hh:=hc.getVert_injOn' (by omega : i+d-2≤c.length-1)
          (by omega : 0≤c.length-1) he'
        omega
      · have hh:=hc.getVert_injOn' (by omega : i+d-2≤c.length-1)
          (by omega : i+d≤c.length-1) he
        omega
    have hm:F.Adj (c.getVert (i+d-1)) (φ (c.getVert i)) := by
      have hh:=(hinv _ _).mpr (c.adj_getVert_succ (by omega : i-1<c.length))
      have hp:=ih (i-1) (by omega) (by omega)
      simpa only [show i-1+1=i by omega,hp,show i-1+d=i+d-1 by omega] using hh
    rcases offset_two_factor_neighbour_eq F hdeg hprev hnext hne hm with he|he
    · have hp:=ih (i-2) (by omega) (by omega)
      have heq:φ (c.getVert i)=φ (c.getVert (i-2)) := by
        rw [hp,show i-2+d=i+d-2 by omega]
        exact he
      have hh:=hc.getVert_injOn' (by omega : i≤c.length-1)
        (by omega : i-2≤c.length-1) (φ.injective heq)
      omega
    · exact he

theorem two_factor_cycle_offset_rotation_pow
    {V : Type*} [Fintype V] (G F:SimpleGraph V) [DecidableRel F.Adj]
    (hdeg:∀x,F.degree x=2) (φ:G≃gG)
    (hinv:∀x y,F.Adj (φ x) (φ y)↔F.Adj x y)
    {u:V} (c:F.Walk u u) (hc:c.IsCycle)
    (d:ℕ) (hd:1≤d) (h0:φ u=c.getVert d) (h1:φ (c.getVert 1)=c.getVert (d+1)) :
    ∀k i,i+k*d≤c.length→(φ^k) (c.getVert i)=c.getVert (i+k*d) := by
  intro k
  induction k with
  | zero => intro i hi; simp
  | succ k ih =>
    intro i hi
    rw [pow_succ']
    change φ ((φ^k) (c.getVert i))=c.getVert (i+(k+1)*d)
    have hbound:i+k*d+d≤c.length := by simpa only [Nat.add_mul,Nat.one_mul,Nat.add_assoc] using hi
    rw [ih i (by omega),two_factor_cycle_offset_rotation_step G F hdeg φ hinv c hc d hd h0 h1
      (i+k*d) hbound]
    congr 1
    simp only [Nat.add_mul,Nat.one_mul,Nat.add_assoc]

/-- A two-step global rotation supplies a half-turn precisely for cycles
whose length is divisible by four. -/
theorem factor_cycle_half_turn_of_ordered_two_step
    {V : Type*} [Fintype V] (G F:SimpleGraph V) [DecidableRel F.Adj]
    (hdeg:∀x,F.degree x=2) (φ:G≃gG)
    (hinv:∀x y,F.Adj (φ x) (φ y)↔F.Adj x y)
    {u:V} (c:F.Walk u u) (hc:c.IsCycle) (k:ℕ) (hlen:c.length=4*k)
    (h0:φ u=c.getVert 2) (h1:φ (c.getVert 1)=c.getVert 3) :
    ∃ χ : G ≃g G, χ u=c.getVert (2*k) ∧ χ (c.getVert (2*k))=u ∧
      ∀i,i≤2*k→χ (c.getVert i)=c.getVert (i+2*k) := by
  have hpow:=two_factor_cycle_offset_rotation_pow G F hdeg φ hinv c hc 2 (by omega) h0 h1
  refine ⟨φ^k,?_,?_,?_⟩
  · simpa only [Walk.getVert_zero,Nat.zero_add,Nat.mul_comm k 2] using hpow k 0 (by omega)
  · have hh:=hpow k (2*k) (by omega)
    simpa only [show 2*k+k*2=c.length by omega,Walk.getVert_length] using hh
  · intro i hi
    simpa only [Nat.mul_comm k 2] using hpow k i (by omega)

#print axioms two_factor_cycle_offset_rotation_step
#print axioms two_factor_cycle_offset_rotation_pow
#print axioms factor_cycle_half_turn_of_ordered_two_step
end GillibertGeodesicDeletion