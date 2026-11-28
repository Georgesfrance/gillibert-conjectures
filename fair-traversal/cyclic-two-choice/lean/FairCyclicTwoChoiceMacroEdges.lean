import FairCyclicTwoChoiceMacroCoordinates

/-! SOURCE ONLY. All three kinds of macro edges are actual graph edges. -/
namespace GillibertFairTraversal.CyclicTwoChoice

def BaseSteps {c mu : ℕ} (alpha beta : ZMod c → ZMod mu)
    (choice : ZMod c → Bool) (branch : ZMod c) (e : Fin mu ≃ ZMod mu) : Prop :=
  ∀ i (hi : i+1<mu),
    e ⟨i+1,hi⟩=e ⟨i,by omega⟩+jumpA alpha beta choice branch ∨
    e ⟨i+1,hi⟩=e ⟨i,by omega⟩+jumpB alpha beta choice branch

theorem macro_matching_edge (c mu : ℕ) [NeZero c]
    (alpha beta : ZMod c → ZMod mu) (choice : ZMod c → Bool)
    (branch : ZMod c) (e : Fin mu ≃ ZMod mu) (q : Fin mu) (i : Fin c) :
    (graph c mu alpha beta).Adj
      (macroVertexOrder c mu alpha beta choice branch e
        (finProdFinEquiv (q,finProdFinEquiv (i,(0 : Fin 2)))))
      (macroVertexOrder c mu alpha beta choice branch e
        (finProdFinEquiv (q,finProdFinEquiv (i,(1 : Fin 2))))) := by
  rw [macroVertexOrder_even,macroVertexOrder_odd]
  have hi : blockAt branch i.val-1=branch+(i.val : ZMod c) := by
    unfold blockAt
    abel
  simpa only [hi] using matching_adj c mu alpha beta (blockAt branch i.val)
    (e q+macroPrefix alpha beta choice branch i.val)

theorem macro_fixed_edge (c mu : ℕ) [NeZero c]
    (alpha beta : ZMod c → ZMod mu) (choice : ZMod c → Bool)
    (branch : ZMod c) (e : Fin mu ≃ ZMod mu) (q : Fin mu)
    (i : ℕ) (hi : i+1<c) :
    (graph c mu alpha beta).Adj
      (macroVertexOrder c mu alpha beta choice branch e
        (finProdFinEquiv (q,finProdFinEquiv ((⟨i,by omega⟩ : Fin c),(1 : Fin 2)))))
      (macroVertexOrder c mu alpha beta choice branch e
        (finProdFinEquiv (q,finProdFinEquiv ((⟨i+1,hi⟩ : Fin c),(0 : Fin 2))))) := by
  rw [macroVertexOrder_odd,macroVertexOrder_even,prefix_succ]
  have hb : branch+((i+1 : ℕ) : ZMod c)=blockAt branch i := by
    unfold blockAt
    push_cast
    abel
  rw [hb]
  simpa only [add_assoc] using fixedChoice_adj c mu alpha beta choice
    (blockAt branch i) (e q+macroPrefix alpha beta choice branch i)

theorem macro_branch_edge (c mu : ℕ) [NeZero c]
    (alpha beta : ZMod c → ZMod mu) (choice : ZMod c → Bool)
    (branch : ZMod c) (e : Fin mu ≃ ZMod mu)
    (he : BaseSteps alpha beta choice branch e) (q : ℕ) (hq : q+1<mu) :
    (graph c mu alpha beta).Adj
      (macroVertexOrder c mu alpha beta choice branch e
        (finProdFinEquiv ((⟨q,by omega⟩ : Fin mu),
          finProdFinEquiv ((⟨c-1,by have := NeZero.pos c; omega⟩ : Fin c),(1 : Fin 2)))))
      (macroVertexOrder c mu alpha beta choice branch e
        (finProdFinEquiv ((⟨q+1,hq⟩ : Fin mu),
          finProdFinEquiv ((⟨0,NeZero.pos c⟩ : Fin c),(0 : Fin 2))))) := by
  rw [macroVertexOrder_odd,macroVertexOrder_even,blockAt_last,prefix_zero]
  simp only [Nat.cast_zero,add_zero]
  rcases he q hq with ha | hb
  · rw [ha]
    simpa only [jumpA,add_assoc] using alpha_adj c mu alpha beta branch
      (e ⟨q,by omega⟩+macroPrefix alpha beta choice branch (c-1))
  · rw [hb]
    simpa only [jumpB,add_assoc] using beta_adj c mu alpha beta branch
      (e ⟨q,by omega⟩+macroPrefix alpha beta choice branch (c-1))

#print axioms macro_matching_edge
#print axioms macro_fixed_edge
#print axioms macro_branch_edge
end GillibertFairTraversal.CyclicTwoChoice
