import Mathlib

/-!
Connectivity lemma used by the proposed Cartesian-product closure argument.
This does not assert the full Gillibert conjecture: the surviving fibres and
the intact column are explicit hypotheses, not assumed consequences of it.
-/
namespace GillibertGeodesicDeletion

open SimpleGraph

variable {α β : Type*} (G : SimpleGraph α) (H : SimpleGraph β)

/-- Connected surviving fibres meeting one intact connected column glue to a
connected induced subgraph of the Cartesian product. -/
theorem connected_of_fibres_and_intact_column
    (S : Set (α × β)) (hG : G.Connected) (b : β)
    (hb : ∀ x : α, (x, b) ∈ S)
    (hf : ∀ x : α, (H.induce {y | (x, y) ∈ S}).Preconnected) :
    ((G □ H).induce S).Connected := by
  classical
  let column : G →g ((G □ H).induce S) :=
    { toFun := fun x => ⟨(x, b), hb x⟩
      map_rel' := by
        intro x y hxy
        exact Or.inl ⟨hxy, rfl⟩ }
  let fibre (x : α) : H.induce {y | (x, y) ∈ S} →g ((G □ H).induce S) :=
    { toFun := fun y => ⟨(x, y.val), y.property⟩
      map_rel' := by
        intro y z hyz
        exact Or.inr ⟨hyz, rfl⟩ }
  have to_column (z : S) :
      ((G □ H).induce S).Reachable z (column z.val.1) := by
    have hz := hf z.val.1 ⟨z.val.2, z.property⟩ ⟨b, hb z.val.1⟩
    exact hz.map (fibre z.val.1)
  obtain ⟨a⟩ := hG.nonempty
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨column a, ?_⟩
  intro z
  exact ((hG.preconnected a z.val.1).map column).trans (to_column z).symm

#print axioms connected_of_fibres_and_intact_column

/-- Each nonstationary coordinate projection of a shortest product walk is
shortest in its factor. No finiteness or transitivity is needed. -/
theorem shortest_coordinate_projections [DecidableEq α] [DecidableEq β]
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    {x y : α × β} (p : (G □ H).Walk x y)
    (hp : p.length = (G □ H).dist x y) :
    p.ofBoxProdLeft.length = G.dist x.1 y.1 ∧
    p.ofBoxProdRight.length = H.dist x.2 y.2 := by
  have hdist : (G □ H).dist x y = G.dist x.1 y.1 + H.dist x.2 y.2 := by
    have he : ((G □ H).dist x y : ℕ∞) =
        ((G.dist x.1 y.1 + H.dist x.2 y.2 : ℕ) : ℕ∞) := by
      rw [Nat.cast_add, p.reachable.coe_dist_eq_edist,
        p.ofBoxProdLeft.reachable.coe_dist_eq_edist,
        p.ofBoxProdRight.reachable.coe_dist_eq_edist]
      exact SimpleGraph.edist_boxProd x y
    exact_mod_cast he
  have hsum := p.length_boxProd
  have hleft := G.dist_le p.ofBoxProdLeft
  have hright := H.dist_le p.ofBoxProdRight
  omega

#print axioms shortest_coordinate_projections

theorem snd_mem_projected_support [DecidableEq α] [DecidableRel H.Adj]
    {x y : α × β} (p : (G □ H).Walk x y) (z : α × β)
    (hz : z ∈ p.support) : z.2 ∈ p.ofBoxProdRight.support := by
  induction p with
  | nil =>
    have heq := List.mem_singleton.mp hz
    subst z
    simp [Walk.ofBoxProdRight]
  | @cons x v y h p ih =>
    rcases x with ⟨a, b⟩
    rcases v with ⟨c, d⟩
    rcases h with hG | hH
    · change G.Adj a c ∧ b = d at hG
      obtain ⟨hac, rfl⟩ := hG
      have hn : ¬ (H.Adj b b ∧ a = c) := by
        rintro ⟨ha, _⟩
        exact H.irrefl ha
      simp only [Walk.ofBoxProdRight, Or.by_cases, dif_neg hn]
      rcases List.mem_cons.mp hz with rfl | hz
      · exact p.ofBoxProdRight.start_mem_support
      · exact ih hz
    · simp only [Walk.ofBoxProdRight, Or.by_cases, dif_pos hH, Walk.support_cons,
        List.mem_cons]
      rcases List.mem_cons.mp hz with rfl | hz
      · exact Or.inl rfl
      · exact Or.inr (ih hz)

#print axioms snd_mem_projected_support

/-- The exact path-deletion conclusion, stated for one graph rather than
quantified over all finite vertex-transitive graphs. -/
def HasGeodesicDeletion {V : Type*} (K : SimpleGraph V) : Prop :=
  ∀ {u v : V} (p : K.Walk u v), p.IsPath → p.length = K.dist u v →
    (K.induce {z | z ∉ p.support}).Connected

/-- Deletion in the second factor supplies an intact column in the product. -/
theorem exists_intact_column [DecidableEq α] [DecidableEq β]
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hH : HasGeodesicDeletion H)
    {x y : α × β} (p : (G □ H).Walk x y)
    (hp : p.length = (G □ H).dist x y) :
    ∃ b : β, ∀ a : α, (a, b) ∉ p.support := by
  have hq := (shortest_coordinate_projections G H p hp).2
  have hc := hH p.ofBoxProdRight (p.ofBoxProdRight.isPath_of_length_eq_dist hq) hq
  obtain ⟨b⟩ := hc.nonempty
  refine ⟨b.val, ?_⟩
  intro a ha
  exact b.property (snd_mem_projected_support G H p (a, b.val) ha)

#print axioms exists_intact_column

end GillibertGeodesicDeletion
