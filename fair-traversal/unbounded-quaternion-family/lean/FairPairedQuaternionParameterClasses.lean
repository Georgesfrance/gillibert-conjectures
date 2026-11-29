import FairPairedQuaternionZeroFinal

namespace GillibertFairTraversal.QuaternionParameterClasses
open PairedPrimeRouting PairedPhysicalLift CyclicLift QuaternionPrimitive
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

theorem same_steps (q j k : Nat) (hq : 0<q) (quat : Bool) (h : j%q=k%q) :
    physicalStep q j hq quat = physicalStep q k hq quat := by
  funext v c
  apply Subtype.ext
  have he : 3*j%(3*q)=3*k%(3*q) := by
    rw [Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,h]
  change step q j quat v.val c.val=step q k quat v.val c.val
  simp only [step,he]

theorem congruent_family {m j k : Nat} (hm : 0<m) (h : j%(2*m)=k%(2*m)) :
    UniformFamily m j hm ↔ UniformFamily m k hm := by
  unfold UniformFamily
  rw [same_steps (2*m) j k (by omega) true h]

private def word (s : String) : List (Fin 3) := (digits s).map (Fin.ofNat 3)

private theorem cert (j : Nat) (w : List (Fin 3)) (a b c : Nat) :
    let vs := w.scanl (physicalStep 4 j (by decide) true) (startAt (m:=2) 0)
    vs.Nodup ∧ (∀ i : Fin 96,startAt (m:=2) i ∈ vs) ∧ w.count 0=a ∧ w.count 1=b ∧ w.count 2=c →
      SeedProfile 2 j (by decide) w a b c := by
  intro vs ⟨hn,all,h⟩
  refine ⟨⟨_,hn,fun x => ?_⟩,h⟩
  have e : startAt (flatten (fibre x,encode48 (physicalProject (by decide : 0<2) x)))=x := by
    simp only [startAt,decode_flatten,decode_encode48,(physical_fibre_coordinates 2).1]
  exact e ▸ all _

private theorem residue1 : UniformFamily 2 1 (by decide) := by
  let u := word "12120210201020101021202121010102012021012021202120212121202120210101202102010201020121202121020"
  let v := word "01212021010101010102010101012101210201010101212101012120210101210210102010121010201010102012121"
  apply uniform_family_of_two_seeds 2 1 (by decide) u v 31 30 34 35 40 20
    (cert _ _ _ _ _ (by decide +revert)) (cert _ _ _ _ _ (by decide +revert)) 15 3 570
    <;> decide

private theorem residue2 : UniformFamily 2 2 (by decide) := by
  let u := word "10102120202021021012021210202121202101012010212010210101210212020202101012021012121020120120102"
  let v := word "10212121010120201201212012010202012101020120120121210121202021201010202101210210101202101202102"
  apply uniform_family_of_two_seeds 2 2 (by decide) u v 32 31 32 31 33 31
    (cert _ _ _ _ _ (by decide +revert)) (cert _ _ _ _ _ (by decide +revert)) 2 1 95
    <;> decide

private theorem residue3 : UniformFamily 2 3 (by decide) := by
  let u := word "10201020102120212021010102010121020101010201012021212021202101020121012021212021020120212120212"
  let v := word "01210101010121210101212101012101010121210102010101012120210121210120212021012121012021212021212"
  apply uniform_family_of_two_seeds 2 3 (by decide) u v 32 31 32 27 41 27
    (cert _ _ _ _ _ (by decide +revert)) (cert _ _ _ _ _ (by decide +revert)) 14 1 475
    <;> decide

theorem all_parameters_at_two (j : Nat) : UniformFamily 2 j (by decide) := by
  rcases (show j%4=0 ∨ j%4=1 ∨ j%4=2 ∨ j%4=3 by omega) with h|h|h|h
  · exact (congruent_family (k:=0) (by decide) h).2
      (QuaternionZeroFinal.even_m_zero_quaternion_uniform_family 2 (by decide) (by decide))
  · exact (congruent_family (k:=1) (by decide) h).2 residue1
  · exact (congruent_family (k:=2) (by decide) h).2 residue2
  · exact (congruent_family (k:=3) (by decide) h).2 residue3

#print axioms all_parameters_at_two
end GillibertFairTraversal.QuaternionParameterClasses