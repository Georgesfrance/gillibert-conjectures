import FairPairedBlockEdgeCounts

/-! SOURCE ONLY. Exact endpoints for all three kinds of consecutive edge.
These are identities of the actual enumeration, without class hypotheses. -/
namespace GillibertFairTraversal
open CyclicVoltage

theorem pairedEdge_pair_eval {W : Type*} (A B : ℕ) (hA : 0 < A) (hB : 0 < B)
    (e : Fin (A*(B*2)) ≃ W) (i : Fin A) (j : Fin B) :
    consecutiveEdge e (pairedEdgeMap A B hA hB (.inl (i,j)))=
      s(e (pairedBlockIndex i j 0),e (pairedBlockIndex i j 1)) := by
  unfold consecutiveEdge
  apply congrArg₂ (fun u v : W => s(u,v))
  · apply congrArg e
    apply Fin.ext
    rfl
  · apply congrArg e
    apply Fin.ext
    change (0+2*j.val)+(B*2)*i.val+1=(1+2*j.val)+(B*2)*i.val
    omega

theorem pairedEdge_phase_eval {W : Type*} (A B : ℕ) (hA : 0 < A) (hB : 0 < B)
    (e : Fin (A*(B*2)) ≃ W) (i : Fin A) (j : Fin (B-1)) :
    consecutiveEdge e (pairedEdgeMap A B hA hB (.inr (.inl (i,j))))=
      s(e (pairedBlockIndex i (⟨j.val,by have := j.isLt; omega⟩ : Fin B) 1),
        e (pairedBlockIndex i (⟨j.val+1,by have := j.isLt; omega⟩ : Fin B) 0)) := by
  unfold consecutiveEdge
  apply congrArg₂ (fun u v : W => s(u,v))
  · apply congrArg e
    apply Fin.ext
    rfl
  · apply congrArg e
    apply Fin.ext
    change (1+2*j.val)+(B*2)*i.val+1=(0+2*(j.val+1))+(B*2)*i.val
    omega

theorem pairedEdge_bridge_eval {W : Type*} (A B : ℕ) (hA : 0 < A) (hB : 0 < B)
    (e : Fin (A*(B*2)) ≃ W) (i : Fin (A-1)) :
    consecutiveEdge e (pairedEdgeMap A B hA hB (.inr (.inr i)))=
      s(e (pairedBlockIndex (⟨i.val,by have := i.isLt; omega⟩ : Fin A)
          (⟨B-1,by omega⟩ : Fin B) 1),
        e (pairedBlockIndex (⟨i.val+1,by have := i.isLt; omega⟩ : Fin A)
          (⟨0,hB⟩ : Fin B) 0)) := by
  unfold consecutiveEdge
  apply congrArg₂ (fun u v : W => s(u,v))
  · apply congrArg e
    apply Fin.ext
    rfl
  · apply congrArg e
    apply Fin.ext
    change (1+2*(B-1))+(B*2)*i.val+1=(0+2*0)+(B*2)*(i.val+1)
    have hb : B-1+1=B := by omega
    nlinarith

#print axioms pairedEdge_pair_eval
#print axioms pairedEdge_phase_eval
#print axioms pairedEdge_bridge_eval
end GillibertFairTraversal
