import FairPairedPhysicalNonprimitiveCycles
import FairPairedPhysicalBaseCharts

namespace GillibertFairTraversal.PairedPhysicalLift
open PairedPrimeRouting CyclicLift

private theorem distinguish (j : Fin 2) (i : Fin 48) (a b : Fin 3) :
    physicalStep 2 j.val (by decide) false (decode48 i) a =
    physicalStep 2 j.val (by decide) false (decode48 i) b → a=b := by
  have all : ∀ (t : Fin 2) (s : Fin 48) (c e : Fin 3),
      (step 2 t.val false (decode48 s).val c.val ==
       step 2 t.val false (decode48 s).val e.val) = true → c=e := by decide
  intro h
  exact all j i a b (beq_iff_eq.mpr (congrArg Subtype.val h))

/-- Projection of both endpoints determines the actual upstairs edge colour. -/
theorem recover_physical_label {m : Nat} (hm : 0<m) (j : Nat) (quat : Bool)
    (central : (if quat then 3*(2*m)/2 else 0)%6=0)
    (x y : Physical (2*m)) (a : Fin 3)
    (adj : PhysicalAdj (2*m) j (by omega) quat x y)
    (label : physicalStep 2 (j%2) (by decide) false (physicalProject (by decide) x) a =
      physicalProject (by decide) y) :
    physicalStep (2*m) j (by omega) quat x a = y := by
  obtain ⟨c,hc⟩ := adj
  have commute := (bounded_physical_cover (q:=2*m) (q₀:=2) ⟨m,rfl⟩ (by omega)
    (by decide) j quat false central).2.1 x c
  rw [hc] at commute
  have eqn := label.trans commute
  have h := distinguish ⟨j%2,by omega⟩ (encode48 (physicalProject (by decide) x)) a c
  rw [decode_encode48] at h
  exact h eqn ▸ hc

theorem label_at_cycle_index {m L : Nat} (hm : 0<m) (hL : 0<L) (j : Nat) (quat : Bool)
    (central : (if quat then 3*(2*m)/2 else 0)%6=0)
    (s : String) (base : Fin 48 → Physical 2)
    (he : ∀ i, physicalStep 2 (j%2) (by decide) false (base i) (letter48 s i)=base (next48 i))
    (v : Fin (L*48) → Physical (2*m))
    (adj : ∀ k, PhysicalAdj (2*m) j (by omega) quat (v k) (v (intTranslate (L*48) (by omega) 1 k)))
    (proj : ∀ k, physicalProject (by decide) (v k)=base (fmod 48 k.val (by decide))) (k : Fin (L*48)) :
    physicalStep (2*m) j (by omega) quat (v k) (letter48 s (fmod 48 k.val (by decide))) =
      v (intTranslate (L*48) (by omega) 1 k) := by
  apply recover_physical_label hm j quat central _ _ _ (adj k)
  rw [proj, proj, he]
  apply congrArg base
  apply Fin.ext
  have next : intTranslate (L*48) (by omega) 1 k = addMod (L*48) (by omega) k 1 :=
    intTranslate_nat (L*48) (by omega) 1 k
  rw [next]
  change (k.val%48+1)%48 = ((k.val+1)%(L*48))%48
  rw [Nat.mod_add_mod, Nat.mod_mod_of_dvd _ (by exact ⟨L,Nat.mul_comm _ _⟩)]

#print axioms recover_physical_label
#print axioms label_at_cycle_index
end GillibertFairTraversal.PairedPhysicalLift
