import FactorSubsetDeletion
import EndpointReturnCornerTools
namespace GillibertGeodesicDeletion
open SimpleGraph

/-- A graph given by a unique involutive matching neighbour has exactly
its two matched vertices in each connected component. -/
theorem matching_factor_component_eq_pair
    {V : Type*} (M:SimpleGraph V) (f:V→V)
    (hmate:∀x,M.Adj x (f x)) (hi:Function.Involutive f)
    (hunique:∀x y,M.Adj x y→y=f x) (x z:V) :
    M.connectedComponentMk z=M.connectedComponentMk x ↔ z=x∨z=f x := by
  constructor
  · intro he
    obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact he.symm
    have hclosed:∀⦃a b⦄,a∈({x,f x}:Set V)→M.Adj a b→b∈({x,f x}:Set V) := by
      intro a b ha hab
      have hb:=hunique a b hab
      rcases ha with ha|ha
      · exact Or.inr (hb.trans (congrArg f ha))
      · exact Or.inl (by rw [hb,ha,hi x])
    exact walk_endpoint_mem_of_adj_closed ({x,f x}:Set V) hclosed p (Or.inl rfl)
  · rintro (rfl|rfl)
    · rfl
    · exact (SimpleGraph.ConnectedComponent.sound (hmate x).reachable).symm

theorem matching_factor_has_external_neighbour
    {V : Type*} [Fintype V] [DecidableEq V]
    (G M:SimpleGraph V) [DecidableRel G.Adj]
    (hMG:M≤G) (hreg:∀x,G.degree x=3)
    (f:V→V) (hmate:∀x,M.Adj x (f x)) (hi:Function.Involutive f)
    (hunique:∀x y,M.Adj x y→y=f x) :
    ∀x,∃y,G.Adj x y ∧ M.connectedComponentMk y≠M.connectedComponentMk x := by
  classical
  intro x
  let S:Finset V := (G.neighborFinset x).erase (f x)
  have hcard:S.card=2 := by
    rw [Finset.card_erase_of_mem (by simpa using hMG (hmate x))]
    simp [hreg]
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0<S.card by omega)
  have hyN:=Finset.mem_erase.mp hy
  have hxy:G.Adj x y := (G.mem_neighborFinset x y).mp hyN.2
  refine ⟨y,hxy,?_⟩
  intro he
  rcases (matching_factor_component_eq_pair M f hmate hi hunique x y).mp he with hyx|hyf
  · exact hxy.ne hyx.symm
  · exact hyN.1 hyf

/-- Any subset of one matching pair is deletable, including the entire
pair and either singleton. Quotient nontriviality and live external ports
are derived from cubicity, not imposed as extra hypotheses. -/
theorem connected_matching_factor_subset_complement
    {V : Type*} [Fintype V] [DecidableEq V]
    (G M:SimpleGraph V) [DecidableRel G.Adj]
    (hG:G.Connected) (hMG:M≤G) (hreg:∀x,G.degree x=3)
    (hVT:∀x y,∃φ:G≃gG,φ x=y)
    (hinv:∀ (φ:G≃gG) x y,M.Adj (φ x) (φ y)↔M.Adj x y)
    (f:V→V) (hmate:∀x,M.Adj x (f x)) (hi:Function.Involutive f)
    (hunique:∀x y,M.Adj x y→y=f x) :
    ∀x (D:Set V),D⊆{x,f x}→(G.induce {z|z∉D}).Connected := by
  intro x D hD
  apply connected_factor_subset_complement G M hG hMG hVT hinv
    (matching_factor_has_external_neighbour G M hMG hreg f hmate hi hunique)
    (M.connectedComponentMk x) D
  intro z hz
  exact (matching_factor_component_eq_pair M f hmate hi hunique x z).mpr (hD hz)

#print axioms matching_factor_component_eq_pair
#print axioms matching_factor_has_external_neighbour
#print axioms connected_matching_factor_subset_complement
end GillibertGeodesicDeletion