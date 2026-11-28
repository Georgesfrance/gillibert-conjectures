import CyclicSurvivorInfrastructure
import CyclicSurvivorSpanningCycle

namespace GillibertGeodesicDeletion
open SimpleGraph

/- Locally verified specialization; see cyclic-power-three-robust-deletion-check.log.
The graph may have extra edges; only the three cyclic step families are required. -/
theorem cyclic_power_three_geodesic_complement_isHamiltonian
    {n : ℕ} [NeZero n] (hn : 7≤n) (G : SimpleGraph (ZMod n))
    (hstep1 : ∀ z,G.Adj z (z+1))
    (hstep2 : ∀ z,G.Adj z (z+2))
    (hstep3 : ∀ z,G.Adj z (z+3))
    {u v : ZMod n} (p : G.Walk u v) (hp : p.length=G.dist u v) :
    (G.induce {z | z∉p.support}).IsHamiltonian := by
  classical
  let T : Finset (ZMod n) := Finset.univ.filter (fun z => z∉p.support)
  let R : Finset ℕ := T.image ZMod.val
  have hbound : ∀ z∈R,z<n := by
    intro z hz
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hz
    exact a.val_lt
  have hmem (z : ℕ) (hz : z<n) : z∈R ↔ (z : ZMod n)∉p.support := by
    constructor
    · intro hm
      obtain ⟨a,ha,hea⟩ := Finset.mem_image.mp hm
      have he : (z : ZMod n)=a := by rw [← hea]; exact ZMod.natCast_zmod_val a
      rw [he]
      exact (Finset.mem_filter.mp ha).2
    · intro hm
      refine Finset.mem_image.mpr ⟨(z : ZMod n),?_,ZMod.val_natCast_of_lt hz⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩
  have hRcard : 3≤R.card := by
    have hcard : R.card=T.card := Finset.card_image_of_injective T (ZMod.val_injective n)
    rw [hcard]
    exact cyclic_geodesic_survivors_card_ge_three hn G hstep1 hstep2 p hp
  have hnpos : 0<n := by omega
  have hcover : ∀ z,z<n → z∈R ∨ (z+1)%n∈R ∨ (z+2)%n∈R := by
    intro z hz
    rcases cyclic_geodesic_window_has_survivor G hstep1 hstep2 p hp (z : ZMod n) with h | h | h
    · exact Or.inl ((hmem z hz).mpr h)
    · apply Or.inr ∘ Or.inl
      apply (hmem ((z+1)%n) (Nat.mod_lt _ hnpos)).mpr
      simpa using h
    · apply Or.inr ∘ Or.inr
      apply (hmem ((z+2)%n) (Nat.mod_lt _ hnpos)).mpr
      simpa using h
  let J : SimpleGraph ↥R := G.comap (fun a : ↥R => (a.val : ZMod n))
  have hshort : ∀ a b : ↥R,a.val<b.val → b.val≤a.val+3 → J.Adj a b := by
    intro a b hab hgap
    change G.Adj (a.val : ZMod n) (b.val : ZMod n)
    have hd : b.val=a.val+1 ∨ b.val=a.val+2 ∨ b.val=a.val+3 := by omega
    rcases hd with he | he | he
    · simpa only [he,Nat.cast_add,Nat.cast_one] using hstep1 (a.val : ZMod n)
    · simpa only [he,Nat.cast_add,Nat.cast_ofNat] using hstep2 (a.val : ZMod n)
    · simpa only [he,Nat.cast_add,Nat.cast_ofNat] using hstep3 (a.val : ZMod n)
  have hwrap : ∀ a b : ↥R,b.val<a.val → n+b.val-a.val≤3 → J.Adj a b := by
    intro a b hab hgap
    change G.Adj (a.val : ZMod n) (b.val : ZMod n)
    have han : a.val<n := hbound _ a.property
    have hd : n+b.val=a.val+1 ∨ n+b.val=a.val+2 ∨ n+b.val=a.val+3 := by omega
    rcases hd with he | he | he
    · have hc := congrArg (fun k : ℕ => (k : ZMod n)) he
      simp only [Nat.cast_add,ZMod.natCast_self,zero_add,Nat.cast_one] at hc
      rw [hc]
      exact hstep1 (a.val : ZMod n)
    · have hc := congrArg (fun k : ℕ => (k : ZMod n)) he
      simp only [Nat.cast_add,ZMod.natCast_self,zero_add,Nat.cast_ofNat] at hc
      rw [hc]
      exact hstep2 (a.val : ZMod n)
    · have hc := congrArg (fun k : ℕ => (k : ZMod n)) he
      simp only [Nat.cast_add,ZMod.natCast_self,zero_add,Nat.cast_ofNat] at hc
      rw [hc]
      exact hstep3 (a.val : ZMod n)
  have hJ : J.IsHamiltonian := survivor_graph_isHamiltonian_of_three_window_coverage
    n hn R hRcard hbound hcover J hshort hwrap
  let E : ↥R ≃ {z : ZMod n | z∉p.support} :=
    { toFun := fun a => ⟨(a.val : ZMod n),(hmem a.val (hbound _ a.property)).mp a.property⟩
      invFun := fun a => ⟨a.val.val,(hmem a.val.val a.val.val_lt).mpr
        (by
          rw [ZMod.natCast_zmod_val]
          exact a.property)⟩
      left_inv := by
        intro a
        apply Subtype.ext
        exact ZMod.val_natCast_of_lt (hbound _ a.property)
      right_inv := by
        intro a
        apply Subtype.ext
        exact ZMod.natCast_zmod_val a.val }
  let f : J →g G.induce {z | z∉p.support} :=
    { toFun := E
      map_rel' := fun h => h }
  intro hcard
  obtain ⟨a,c,hc⟩ := hJ (by
    have heq := Fintype.card_congr E
    omega)
  exact ⟨E a,c.map f,hc.map E.bijective⟩

theorem cyclic_power_three_geodesic_complement_delete_edge_connected
    {n : ℕ} [NeZero n] (hn : 7≤n) (G : SimpleGraph (ZMod n))
    (hstep1 : ∀ z,G.Adj z (z+1))
    (hstep2 : ∀ z,G.Adj z (z+2))
    (hstep3 : ∀ z,G.Adj z (z+3))
    {u v : ZMod n} (p : G.Walk u v) (hp : p.length=G.dist u v)
    (x y : {z : ZMod n | z∉p.support}) :
    ((G.induce {z | z∉p.support}).deleteEdges {s(x,y)}).Connected := by
  exact connected_delete_edge_of_spanning_cycle _
    (cyclic_power_three_geodesic_complement_isHamiltonian hn G hstep1 hstep2 hstep3 p hp) x y

#print axioms cyclic_power_three_geodesic_complement_isHamiltonian
#print axioms cyclic_power_three_geodesic_complement_delete_edge_connected
end GillibertGeodesicDeletion
