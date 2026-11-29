import FairPairedQuaternionSingleTwoData
namespace GillibertFairTraversal.QuaternionSingleTwo
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000
private instance (p j : Nat) (g : Fin 5) : Decidable (valid p j g) := by unfold valid; infer_instance

private theorem transport (p j : Nat) (g : Fin 5) (h : valid p (j%(4*p)) g) : valid p j g := by
  intro b
  let i := pair g b
  obtain ⟨par,unit⟩ := h b
  let k := j/(4*p)
  have eq : (j:Int)=(j%(4*p):Nat)+4*(p:Int)*k := by
    have eq := Nat.mod_add_div j (4*p)
    exact_mod_cast eq.symm
  have val : lin i j=lin i (j%(4*p))+4*(p:Int)*(B i*k) := by
    unfold lin; conv => lhs; rw [eq]
    grind only
  constructor
  · change (lin i j+2*twist i)%4=2
    rw [val,show lin i (j%(4*p))+4*(p:Int)*(B i*k)+2*twist i=
      (lin i (j%(4*p))+2*twist i)+4*((p:Int)*(B i*k)) by grind only]
    simpa only [Int.add_emod,Int.mul_emod_right,Int.add_zero,Int.emod_emod] using par
  · rintro ⟨v,hv⟩
    apply unit
    refine ⟨v-4*(B i*k),?_⟩
    change lin i (j%(4*p))=_
    change lin i j=(p:Int)*v at hv
    rw [val] at hv
    grind only

private theorem finite3 : ∀ n : Fin 12,n.val%2=1 → n.val%3≠0 → ∃ g : Fin 5,valid 3 n.val g := by decide
private theorem finite5 : ∀ n : Fin 20,n.val%2=1 → ∃ g : Fin 5,valid 5 n.val g := by decide
private theorem finite13 : ∀ n : Fin 52,n.val%2=1 → ∃ g : Fin 5,valid 13 n.val g := by decide
private theorem finite47 : ∀ n : Fin 188,n.val%2=1 → ∃ g : Fin 5,valid 47 n.val g := by decide

private def group (phase side : Bool) : Fin 5 :=
  if phase then (if side then 1 else 0) else (if side then 3 else 2)

theorem select_pair (p j : Nat) (prime : 1<p ∧ ∀ d,d∣p → d=1 ∨ d=p)
    (odd : p%2=1) (hj : j%2=1) (good : p≠3 ∨ j%3≠0) : ∃ g : Fin 5,valid p j g := by
  by_cases p3 : p=3
  · subst p
    obtain ⟨g,h⟩ := finite3 ⟨j%12,by omega⟩ (by change j%12%2=1; omega) (by change j%12%3≠0; omega)
    exact ⟨g,transport 3 j g h⟩
  by_cases p5 : p=5
  · subst p
    obtain ⟨g,h⟩ := finite5 ⟨j%20,by omega⟩ (by change j%20%2=1; omega)
    exact ⟨g,transport 5 j g h⟩
  by_cases p13 : p=13
  · subst p
    obtain ⟨g,h⟩ := finite13 ⟨j%52,by omega⟩ (by change j%52%2=1; omega)
    exact ⟨g,transport 13 j g h⟩
  by_cases p47 : p=47
  · subst p
    obtain ⟨g,h⟩ := finite47 ⟨j%188,by omega⟩ (by change j%188%2=1; omega)
    exact ⟨g,transport 47 j g h⟩
  let phase := decide (j%4=1)
  have residue : (j:Int)%4=(if phase then 1 else 3) := by
    change (j:Int)%((4:Nat):Int)=_
    rw [←Int.natCast_emod]; by_cases h : j%4=1
    · simp [phase,h]
    · simp [phase,show j%4=3 by omega]
  have par (side k : Bool) :
      let i := pair (group phase side) k
      (lin i j+2*twist i)%4=2 := by
    intro i
    have cert : ∀ (phase side k : Bool),
        let i := pair (group phase side) k
        (A i+B i*(if phase then 1 else 3)+2*twist i)%4=2 := by decide
    have eq : (lin i j+2*twist i)%4=(A i+B i*(if phase then 1 else 3)+2*twist i)%4 := by
      have h := Int.emod_add_mul_ediv (j:Int) 4
      rw [residue] at h
      have he : lin i j+2*twist i=(A i+B i*(if phase then 1 else 3)+2*twist i)+4*(B i*((j:Int)/4)) := by
        unfold lin
        conv => lhs; rw [←h]
        grind only
      rw [he,Int.add_mul_emod_self_left]
    exact eq.trans (cert phase side k)
  by_cases fail : ∃ k,(p:Int) ∣ lin (pair (group phase false) k) j
  · obtain ⟨k,⟨t,ht⟩⟩ := fail
    refine ⟨group phase true,fun l => ⟨par true l,?_⟩⟩
    rintro ⟨u,hu⟩
    let a := pair (group phase false) k
    let b := pair (group phase true) l
    change A a+B a*(j:Int)=(p:Int)*t at ht
    change A b+B b*(j:Int)=(p:Int)*u at hu
    have dv : (p:Int) ∣ A a*B b-A b*B a := ⟨t*B b-u*B a,by grind only⟩
    have dn := Int.natAbs_dvd_natAbs.mpr dv
    have facts : ∀ e k l,
        let a := pair (group e false) k
        let b := pair (group e true) l
        0<(A a*B b-A b*B a).natAbs ∧ (A a*B b-A b*B a).natAbs≤94 := by decide
    have le := Nat.le_of_dvd (facts phase k l).1 dn
    have bound : p<95 := by exact Nat.lt_succ_of_le (Nat.le_trans le (facts phase k l).2)
    have cert : ∀ q : Fin 95, q.val%2=1 → 1<q.val → q.val≠3 → q.val≠5 → q.val≠13 → q.val≠47 →
        ∀ e k l,let a := pair (group e false) k; let b := pair (group e true) l
        q.val ∣ (A a*B b-A b*B a).natAbs → ∃ d : Fin 95,1<d.val ∧ d.val<q.val ∧ d.val∣q.val := by decide
    obtain ⟨d,lo,hi,dvd⟩ := cert ⟨p,bound⟩ odd prime.1 p3 p5 p13 p47 phase k l dn
    change d.val<p at hi
    rcases prime.2 _ dvd with he|he <;> omega
  · exact ⟨group phase false,fun k => ⟨par false k,fun h => fail ⟨k,h⟩⟩⟩

#print axioms select_pair
end GillibertFairTraversal.QuaternionSingleTwo