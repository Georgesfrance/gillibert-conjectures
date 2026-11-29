import FairPairedUniformEdgeCount
import FairPairedPathIncidence

namespace GillibertFairTraversal.PairedPrimeRouting
open MatchingWord

/-- The 24-vertex quotient distinguishes the three edge colours in both
models, even when the quaternion half-turn survives in the 48-vertex quotient. -/
theorem physical_step_colour_injective (m j : Nat) (hm : 0<m) (quat : Bool)
    (v : Physical (2*m)) (a b : Fin 3)
    (eqn : physicalStep (2*m) j (by omega) quat v a = physicalStep (2*m) j (by omega) quat v b) :
    a=b := by
  have central : (if quat then 3*(2*m)/2 else 0)%(3*1) =
      (if false then 3*1/2 else 0)%(3*1) := by cases quat <;> simp <;> omega
  have pr := (bounded_physical_cover (q:=2*m) (q₀:=1) (Nat.one_dvd _) (by omega)
    (by decide) j quat false central).2.1 v
  have hh := (pr a).symm.trans ((congrArg (physicalProject (by decide : 0<1)) eqn).trans (pr b))
  generalize hz : physicalProject (by decide : 0<1) v = small at hh
  obtain ⟨⟨r,h,t⟩,hr,hk⟩ := small
  have check : ∀ (r : Fin 4) (h : Fin 3) (t : Bool) (a b : Fin 3),
      step 1 0 false (r.val,h.val,t) a.val=step 1 0 false (r.val,h.val,t) b.val → a=b := by decide
  apply check ⟨r,hr⟩ ⟨h,hk⟩ t a b
  have he := congrArg Subtype.val hh
  change step 1 (j%1) false (r,h,t) a.val=step 1 (j%1) false (r,h,t) b.val at he
  simpa only [Nat.mod_one] using he

theorem physical_model_edge_count (m j : Nat) (hm : 0<m) (quat : Bool)
    (x : Physical (2*m)) (a : Fin 3) (w : List (Fin 3)) :
    let f := physicalStep (2*m) j (by omega) quat
    ((physicalStarts m).map (hits f x (f x a) w)).sum=2*w.count a := by
  dsimp only
  apply every_edge_count
  · exact physical_colours_involutive (by omega) j quat (fun _ => ⟨m,rfl⟩)
  · intro z c h
    have eqb := congrArg (fun t : Physical (2*m) => t.val.2.2) h
    change (!z.val.2.2)=z.val.2.2 at eqb
    cases z.val.2.2 <;> simp_all
  · exact physical_step_colour_injective m j hm quat
  · exact physicalStarts_once m

#print axioms physical_step_colour_injective
#print axioms physical_model_edge_count
end GillibertFairTraversal.PairedPrimeRouting
