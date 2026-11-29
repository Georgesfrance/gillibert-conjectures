import FairPairedQuaternionThreeFactorChoice
import FairPairedQuaternionThreeEvenChoice
import FairPairedQuaternionThreeFactorMix

namespace GillibertFairTraversal.QuaternionThreeFactorCharts
open PairedPrimeRouting QuaternionPrimePowers QuaternionPrimitive

theorem uniform_every_parameter (p q r a b c j : Nat) (hp : Prime p) (hq : Prime q) (hr : Prime r)
    (op : p%2=1) (oq : q%2=1) (orr : r%2=1) :
    UniformFamily (p^a*q^b*r^c) j
      (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by have := hp.1; omega)) (Nat.pow_pos (by have := hq.1; omega)))
        (Nat.pow_pos (by have := hr.1; omega))) := by
  let m := p^a*q^b*r^c
  have odd : m%2=1 := by
    dsimp [m]
    rw [Nat.mul_mod, Nat.mul_mod (p^a),odd_power p a op,odd_power q b oq,odd_power r c orr]
  have hm : 0<m := by omega
  by_cases little : m<3
  · have eq : m=p^0 := by simp; omega
    have move (s t : Nat) (e : s=t) (hs : 0<s) (ht : 0<t) (F : UniformFamily t j ht) :
        UniformFamily s j hs := by subst t; exact F
    exact move m _ eq hm _ (all_parameters_uniform_family p 0 j hp op)
  have big : 3≤m := by omega
  have cop (L : Int) (np : ¬(p:Int)∣L) (nq : ¬(q:Int)∣L) (nr : ¬(r:Int)∣L) : Nat.Coprime m L.natAbs :=
    (((coprime_of_nondivisor hp (fun h => np (Int.natAbs_dvd_natAbs.mp h))).pow_left a).mul_left
      ((coprime_of_nondivisor hq (fun h => nq (Int.natAbs_dvd_natAbs.mp h))).pow_left b)).mul_left
      ((coprime_of_nondivisor hr (fun h => nr (Int.natAbs_dvd_natAbs.mp h))).pow_left c)
  by_cases hj : j%2=1
  · obtain ⟨g,gp,gq,gr⟩ := three_odd_choice p q r j hp hq hr op oq orr
    apply uniform_from_row m j big odd (up g)
    · intro i
      exact ((by decide : ∀ (g : Fin 7) i,phase (idx (up g) i)=1) g i).trans hj.symm
    · intro i
      exact cop _ (fun h => gp ⟨i,h⟩) (fun h => gq ⟨i,h⟩) (fun h => gr ⟨i,h⟩)
  have even : j%2=0 := by omega
  obtain ⟨g,gp,gq,gr⟩ := three_even_choice p q r j hp hq hr op oq orr
  have units (i : Fin 3) := cop (ea g i+eb g i*(j:Int)) (fun h => gp ⟨i,h⟩) (fun h => gq ⟨i,h⟩) (fun h => gr ⟨i,h⟩)
  by_cases zero : g=0
  · subst g
    have h : Nat.Coprime m (2+3*j) := by
      have v := units 0
      change Nat.Coprime m (2+3*(j:Int)).natAbs at v
      have eq : (2+3*(j:Int))=((2+3*j:Nat):Int) := by push_cast; rfl
      rw [eq] at v
      exact v
    let k := j/2
    have e : 2*(1+3*k)=2+3*j := by dsimp [k]; omega
    have dv : 1+3*k ∣ 2+3*j := e ▸ Nat.dvd_mul_left _ 2
    simpa only [show 2*k=j by dsimp [k]; omega] using even_quaternion_uniform_family m k hm odd (h.coprime_dvd_right dv)
  · apply uniform_from_row m j big odd (evenRow g)
    · intro i
      exact ((by decide : ∀ (g : Fin 4) i,g≠0 → phase (idx (evenRow g) i)=0) g i zero).trans even.symm
    · intro i; simpa only [ea,eb,zero,if_false] using units i

#print axioms uniform_every_parameter
end GillibertFairTraversal.QuaternionThreeFactorCharts