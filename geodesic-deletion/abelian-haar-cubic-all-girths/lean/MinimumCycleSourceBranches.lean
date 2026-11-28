import MinimumCyclePairTransport
import MinimumCycleFactor

namespace GillibertGeodesicDeletion
open SimpleGraph

theorem all_minimum_pairs_of_vertex_transitive_source
    {V : Type*} (G : SimpleGraph V)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y) (u : V)
    (hsource : ∀ s t, G.Adj u s → G.Adj u t → s ≠ t → MinimumCyclePair G u s t) :
    ∀ v s t, G.Adj v s → G.Adj v t → s ≠ t → MinimumCyclePair G v s t := by
  intro v s t hvs hvt hst
  obtain ⟨φ,hφ⟩ := hVT v u
  apply (minimumCyclePair_invariant G φ v s t).mp
  have hs' : G.Adj (φ v) (φ s) := φ.toHom.map_adj hvs
  have ht' : G.Adj (φ v) (φ t) := φ.toHom.map_adj hvt
  have hs : G.Adj u (φ s) := by simpa only [hφ] using hs'
  have ht : G.Adj u (φ t) := by simpa only [hφ] using ht'
  simpa only [hφ] using hsource (φ s) (φ t) hs ht (φ.injective.ne hst)

theorem all_minimum_pairs_at_of_three_pairs
    {V : Type*} (G : SimpleGraph V) (u a b c : V)
    (hall : ∀ x, G.Adj u x → x=a ∨ x=b ∨ x=c)
    (hab : MinimumCyclePair G u a b) (hac : MinimumCyclePair G u a c)
    (hbc : MinimumCyclePair G u b c) :
    ∀ s t, G.Adj u s → G.Adj u t → s ≠ t → MinimumCyclePair G u s t := by
  intro s t hs ht hst
  have hba := (minimumCyclePair_symm G u a b).mp hab
  have hca := (minimumCyclePair_symm G u a c).mp hac
  have hcb := (minimumCyclePair_symm G u b c).mp hbc
  rcases hall s hs with rfl | rfl | rfl <;>
    rcases hall t ht with rfl | rfl | rfl <;> aesop

theorem single_minimum_pair_of_one_source_pair
    {V : Type*} (G : SimpleGraph V)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y) (u a b c : V)
    (hall : ∀ x, G.Adj u x → x=a ∨ x=b ∨ x=c)
    (hab : MinimumCyclePair G u a b)
    (hac : ¬ MinimumCyclePair G u a c) (hbc : ¬ MinimumCyclePair G u b c) :
    HasSingleMinimumCyclePair G := by
  have hca : ¬ MinimumCyclePair G u c a := fun h => hac ((minimumCyclePair_symm G u c a).mp h)
  have hcb : ¬ MinimumCyclePair G u c b := fun h => hbc ((minimumCyclePair_symm G u c b).mp h)
  have hpairs : ∀ x y, MinimumCyclePair G u x y → ({x,y} : Set V) = {a,b} := by
    intro x y hxy
    obtain ⟨hx,hy,hne⟩ := minimumCyclePair_allowed_of_neighbour_triple G u a b c hall x y hxy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first | rfl | exact Set.pair_comm _ _ | exact False.elim (hne rfl) |
      exact False.elim (hac hxy) | exact False.elim (hbc hxy) |
      exact False.elim (hca hxy) | exact False.elim (hcb hxy)
  obtain ⟨_,C,hC,hCl,hCN⟩ := hab
  apply hasSingleMinimumCyclePair_of_vertex_transitive_source G hVT u C hC hCl
  intro d hd hdl
  have hpair : MinimumCyclePair G u d.snd d.penultimate :=
    ⟨hd.snd_ne_penultimate,d,hd,hdl,hd.neighborSet_toSubgraph_endpoint⟩
  rw [hd.neighborSet_toSubgraph_endpoint,hpairs _ _ hpair,hCN]

#print axioms all_minimum_pairs_of_vertex_transitive_source
#print axioms all_minimum_pairs_at_of_three_pairs
#print axioms single_minimum_pair_of_one_source_pair
end GillibertGeodesicDeletion
