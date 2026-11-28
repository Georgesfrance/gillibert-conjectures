import FairCyclicTwoChoiceLowCoordinates

/-! SOURCE ONLY. Local LOW uses only real F edges; between blocks it
uses the real matching. The exact omitted-color endpoint is proved. -/
namespace GillibertFairTraversal.CyclicTwoChoice

theorem otherChoice_adj (c mu : ℕ) (alpha beta : ZMod c → ZMod mu)
    (choice : ZMod c → Bool) (i : ZMod c) (x : ZMod mu) :
    (graph c mu alpha beta).Adj (leftPort i x)
      (rightPort i (x+otherChoice alpha beta choice i)) := by
  cases hi : choice i
  · simpa [otherChoice,hi] using beta_adj c mu alpha beta i x
  · simpa [otherChoice,hi] using alpha_adj c mu alpha beta i x

theorem low_pair_edge (c mu : ℕ) [NeZero c] [NeZero mu]
    (alpha beta : ZMod c → ZMod mu) (choice : ZMod c → Bool) (branch : ZMod c)
    (hunits : ∀ i,IsUnit (beta i-alpha i)) (i : Fin c) (j : Fin mu) :
    (graph c mu alpha beta).Adj
      (lowVertexOrder c mu alpha beta choice branch hunits
        (finProdFinEquiv (i,finProdFinEquiv (j,(0 : Fin 2)))))
      (lowVertexOrder c mu alpha beta choice branch hunits
        (finProdFinEquiv (i,finProdFinEquiv (j,(1 : Fin 2))))) := by
  rw [lowVertexOrder_left,lowVertexOrder_right]
  exact otherChoice_adj c mu alpha beta choice _ _

theorem low_phase_edge (c mu : ℕ) [NeZero c] [NeZero mu]
    (alpha beta : ZMod c → ZMod mu) (choice : ZMod c → Bool) (branch : ZMod c)
    (hunits : ∀ i,IsUnit (beta i-alpha i)) (i : Fin c) (j : ℕ) (hj : j+1<mu) :
    (graph c mu alpha beta).Adj
      (lowVertexOrder c mu alpha beta choice branch hunits
        (finProdFinEquiv (i,finProdFinEquiv ((⟨j,by omega⟩ : Fin mu),(1 : Fin 2)))))
      (lowVertexOrder c mu alpha beta choice branch hunits
        (finProdFinEquiv (i,finProdFinEquiv ((⟨j+1,hj⟩ : Fin mu),(0 : Fin 2))))) := by
  rw [lowVertexOrder_right,lowVertexOrder_left]
  have he : macroPrefix alpha beta choice branch i.val+
      lowDelta alpha beta choice (blockAt branch i.val)*((j+1 : ℕ) : ZMod mu)+
        fixedChoice alpha beta choice (blockAt branch i.val)=
      macroPrefix alpha beta choice branch i.val+
        lowDelta alpha beta choice (blockAt branch i.val)*(j : ZMod mu)+
          otherChoice alpha beta choice (blockAt branch i.val) := by
    unfold lowDelta
    push_cast
    ring
  have hh := (fixedChoice_adj c mu alpha beta choice (blockAt branch i.val)
    (macroPrefix alpha beta choice branch i.val+
      lowDelta alpha beta choice (blockAt branch i.val)*((j+1 : ℕ) : ZMod mu))).symm
  simpa only [he] using hh

theorem phase_last_cast (mu : ℕ) [NeZero mu] :
    ((mu-1 : ℕ) : ZMod mu)= -1 := by
  have hm : 0<mu := NeZero.pos mu
  have he : mu-1+1=mu := by omega
  have hh := congrArg (fun n : ℕ => (n : ZMod mu)) he
  simp only [Nat.cast_add,Nat.cast_one,ZMod.natCast_self] at hh
  exact eq_neg_iff_add_eq_zero.mpr hh

theorem low_last_coordinate {c mu : ℕ} [NeZero mu]
    (alpha beta : ZMod c → ZMod mu) (choice : ZMod c → Bool)
    (i : ZMod c) (x : ZMod mu) :
    x+lowDelta alpha beta choice i*((mu-1 : ℕ) : ZMod mu)+otherChoice alpha beta choice i=
      x+fixedChoice alpha beta choice i := by
  rw [phase_last_cast]
  unfold lowDelta
  ring

theorem low_block_edge (c mu : ℕ) [NeZero c] [NeZero mu]
    (alpha beta : ZMod c → ZMod mu) (choice : ZMod c → Bool) (branch : ZMod c)
    (hunits : ∀ i,IsUnit (beta i-alpha i)) (i : ℕ) (hi : i+1<c) :
    (graph c mu alpha beta).Adj
      (lowVertexOrder c mu alpha beta choice branch hunits
        (finProdFinEquiv ((⟨i,by omega⟩ : Fin c),
          finProdFinEquiv ((⟨mu-1,by have := NeZero.pos mu; omega⟩ : Fin mu),(1 : Fin 2)))))
      (lowVertexOrder c mu alpha beta choice branch hunits
        (finProdFinEquiv ((⟨i+1,hi⟩ : Fin c),
          finProdFinEquiv ((⟨0,NeZero.pos mu⟩ : Fin mu),(0 : Fin 2))))) := by
  rw [lowVertexOrder_right,lowVertexOrder_left,low_last_coordinate,prefix_succ]
  simp only [Nat.cast_zero,mul_zero,add_zero]
  have hb : blockAt branch (i+1)-1=blockAt branch i := by
    unfold blockAt
    push_cast
    abel
  simpa only [hb] using matching_adj c mu alpha beta (blockAt branch (i+1))
    (macroPrefix alpha beta choice branch i+fixedChoice alpha beta choice (blockAt branch i))

#print axioms low_pair_edge
#print axioms low_phase_edge
#print axioms low_last_coordinate
#print axioms low_block_edge
end GillibertFairTraversal.CyclicTwoChoice
