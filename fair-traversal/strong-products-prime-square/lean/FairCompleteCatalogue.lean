import EdgeTransitiveHamiltonianFairness
import CompleteGraphHeavyHamiltonianPath

namespace GillibertFairTraversal
open SimpleGraph

private def topPerm {V : Type} (σ : Equiv.Perm V) : (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph V) where
  toEquiv := σ
  map_rel_iff' := σ.injective.ne_iff

private def topPermAction (V : Type) : Equiv.Perm V →* ((⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph V)) where
  toFun := topPerm
  map_one' := rfl
  map_mul' _ _ := rfl

theorem fair_complete {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] :
    Fair (⊤ : SimpleGraph V) := by
  classical
  let u : V := Classical.choice inferInstance
  by_cases h : 2 ≤ Fintype.card V
  · obtain ⟨v,q,hq,_⟩ := CompleteHeavyPath.extend_heavy_seed (⊤ : SimpleGraph V)
      (Walk.nil : (⊤ : SimpleGraph V).Walk u u) Walk.IsPath.nil (Nat.zero_le _)
    refine fair_of_edge_transitive_hamiltonian _ h (topPermAction V) ?_ q hq
    rintro ⟨e,he⟩ ⟨f,hf⟩
    induction e using Sym2.ind with
    | _ a b =>
      induction f using Sym2.ind with
      | _ c d =>
        have hab : a ≠ b := he
        have hcd : c ≠ d := hf
        let s := Equiv.swap a c
        have hs : s a = c := Equiv.swap_apply_left _ _
        have hn : c ≠ s b := hs ▸ s.injective.ne hab
        let σ := s.trans (Equiv.swap (s b) d)
        refine ⟨σ,Subtype.ext ?_⟩
        change s(σ a,σ b) = s(c,d)
        have hfix : σ a = c := by
          change Equiv.swap (s b) d (s a)=c
          rw [hs,Equiv.swap_apply_of_ne_of_ne hn hcd]
        have hmove : σ b = d := Equiv.swap_apply_left _ _
        rw [hfix,hmove]
  · let : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    refine ⟨1,1,by decide,by decide,fun _ => u,fun _ => u,fun _ => Walk.nil,?_,?_⟩
    · intro i v
      have hv : v=u := Subsingleton.elim _ _
      subst v
      simp
    · rintro e he
      induction e using Sym2.ind with
      | _ a b => exact ((show a ≠ b from he) (Subsingleton.elim a b)).elim

theorem fair_complete_fin (n : ℕ) (hn : 0<n) : Fair (⊤ : SimpleGraph (Fin n)) := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  exact fair_complete

#print axioms fair_complete
#print axioms fair_complete_fin
end GillibertFairTraversal