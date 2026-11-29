import FairPairedUniformVoltage

namespace GillibertFairTraversal.PairedPrimeRouting
open UniformVoltage

def Bword := digits "012021020120210201202102"
def Bmirror := Bword.map (fun c => 2-c)

theorem split_B_quotient_tours : ∀ w ∈ [Bword,Bmirror],
    let vs := w.scanl (step 1 0 false) origin
    vs.getLast? = some origin ∧ vs.dropLast.length=24 ∧
    fresh 1 vs.dropLast 0 = true ∧
    vs.all (fun v => v.1<4 && v.2.1<3) = true := by
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl <;> decide

/-- The mirrored word is checked separately in the same physical model.
Both base cycles have the same increment in the split cover. -/
theorem split_B_pair_return (m j : Nat) (hm : 0<m) :
    ∀ w ∈ [Bword,Bmirror],
      w.length = 24 ∧ profile w = [9,6,9] ∧
      w.foldl (step (2*m) j false) origin =
        (0,((6+9*(j : Int))%(6*m : Int)).toNat,false) := by
  intro w hw
  have finite : ∀ w ∈ [Bword,Bmirror], w.length=24 ∧ profile w=[9,6,9] ∧
      w.all (· < 3) = true ∧ w.foldl (traceStep false) traceOrigin = ⟨0,6,3,0,false⟩ := by
    intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl <;> decide
  obtain ⟨hl,hp,hcol,ht⟩ := finite w hw
  refine ⟨hl,hp,?_⟩
  have h := trace_fold_decodes m j hm false w (fun c hc =>
    of_decide_eq_true (List.all_eq_true.mp hcol c hc)) traceOrigin
  rw [ht] at h
  have he : 3*(j : Int)*3=9*j := by omega
  simpa [decode,expand,traceOrigin,origin,he] using h.symm

theorem split_B_even_obstruction (m j : Nat) (hm : 0<m) (hj : j%2=0) :
    2 ≤ Nat.gcd (2*m) (2+3*j) := by
  have hj' : 2 ∣ j := Nat.dvd_of_mod_eq_zero hj
  have hg : 2 ∣ Nat.gcd (2*m) (2+3*j) :=
    Nat.dvd_gcd (by exact ⟨m,rfl⟩)
      (Nat.dvd_add (Nat.dvd_refl _) (Nat.dvd_mul_left_of_dvd hj' _))
  exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega)) hg

#print axioms split_B_pair_return
#print axioms split_B_quotient_tours
#print axioms split_B_even_obstruction
end GillibertFairTraversal.PairedPrimeRouting
