import Init

namespace GillibertFairTraversal.QuaternionLargePrime

set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

def words := ["010101010201010101010201010101210101010101210201",
  "012021012121012021212021212021212021212021012121",
  "202102012021020120210201202102012021020120210201",
  "010101010201020101012102010101020101210102010201",
  "010101010121012121010101212101012101210121012121",
  "202101212101202102012021212021020120212120210201",
  "010120210201202121202120212021202101210102010201",
  "010102010201010120212021020120212021010102010201",
  "010120210121012021012101202101012021212021212021"]
def word (i : Fin 9) := words[i.val]!
def A (i : Fin 9) : Int := ([7,6,4,6,8,5,5,5,6] : List Int)[i.val]!
def B (i : Fin 9) : Int := ([-1,20,6,-4,10,13,11,3,16] : List Int)[i.val]!
def halfTurn (i : Fin 9) : Int := ([2,10,8,5,5,9,9,8,8] : List Int)[i.val]!
def colourCount (i : Fin 9) (c : Fin 3) : Nat :=
  ([[22,21,5],[10,18,20],[18,12,18],[22,18,8],[14,24,10],[14,15,19],[16,15,17],[20,15,13],[14,18,16]] : List (List Nat))[i.val]![c.val]!
def group (phase alternative : Bool) : Fin 4 :=
  if phase then (if alternative then 1 else 0) else (if alternative then 3 else 2)
def tour (g : Fin 4) (i : Fin 3) : Fin 9 :=
  Fin.ofNat _ (([[0,1,2],[3,4,5],[3,4,6],[7,8,2]] : List (List Nat))[g.val]![i.val]!)
def linear (i : Fin 9) (j : Nat) := A i+B i*(j:Int)

private theorem disjoint_roots (p j : Nat) (phase : Bool) (a b : Fin 3) :
    let x := tour (group phase false) a
    let y := tour (group phase true) b
    ((p:Int) ∣ linear x j) → ((p:Int) ∣ linear y j) →
      p ∣ (A x*B y-A y*B x).natAbs := by
  intro x y h k
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := k
  unfold linear at hu hv
  have hd : (p:Int) ∣ A x*B y-A y*B x := ⟨u*B y-v*B x,by grind⟩
  exact Int.natAbs_dvd_natAbs.mpr hd

private theorem clash (p : Nat) (prime : 1<p ∧ ∀ d,d∣p → d=1 ∨ d=p)
    (hp : 19<p) (phase : Bool) (a b : Fin 3) :
    let x := tour (group phase false) a
    let y := tour (group phase true) b
    ¬ p ∣ (A x*B y-A y*B x).natAbs := by
  intro x y hd
  have bound : ∀ (e : Bool) (a b : Fin 3),
      let x := tour (group e false) a
      let y := tour (group e true) b
      0<(A x*B y-A y*B x).natAbs ∧ (A x*B y-A y*B x).natAbs≤144 := by decide
  have hb := bound phase a b
  have le := Nat.le_of_dvd hb.1 hd
  have lim : p<145 := by omega
  let q : Fin 145 := ⟨p,lim⟩
  have check : ∀ (q : Fin 145),19<q.val → ∀ (e : Bool) (a b : Fin 3),
      let x := tour (group e false) a
      let y := tour (group e true) b
      q.val ∣ (A x*B y-A y*B x).natAbs → ∃ d : Fin 145,1<d.val ∧ d.val<q.val ∧ d.val∣q.val := by decide
  obtain ⟨d,large,lt,dvd⟩ := check q hp phase a b hd
  change d.val<p at lt
  rcases prime.2 _ dvd with h|h <;> omega

theorem select_group (p j : Nat) (prime : 1<p ∧ ∀ d,d∣p → d=1 ∨ d=p)
    (hp : 19<p) (hj : j%2=1) :
    ∃ g : Fin 4, ∀ i, (linear (tour g i) j)%4=2 ∧ ¬(p:Int) ∣ linear (tour g i) j := by
  let phase := decide (j%4=1)
  have par (alt : Bool) (i : Fin 3) : (linear (tour (group phase alt) i) j)%4=2 := by
    have small : ∀ (e alt : Bool) (i : Fin 3),
      (A (tour (group e alt) i)+B (tour (group e alt) i)*(if e then 1 else 3))%4=2 := by decide
    have eq : (j:Int)%4=(if phase then 1 else 3) := by
      change ((j:Nat):Int)%((4:Nat):Int)=_
      rw [←Int.natCast_emod]
      by_cases h : j%4=1
      · simp [phase,h]
      · simp [phase,show j%4=3 by omega]
    let t := tour (group phase alt) i
    change (A t+B t*(j:Int))%4=2
    have base := small phase alt i
    rw [Int.add_emod,Int.mul_emod,eq]
    simpa only [Int.add_emod,Int.mul_emod,Int.emod_emod] using base
  by_cases h : ∃ a,(p:Int) ∣ linear (tour (group phase false) a) j
  · obtain ⟨a,ha⟩ := h
    exact ⟨group phase true,fun b => ⟨par true b,fun hb =>
      clash p prime hp phase a b (disjoint_roots p j phase a b ha hb)⟩⟩
  · exact ⟨group phase false,fun i => ⟨par false i,fun hi => h ⟨i,hi⟩⟩⟩

#print axioms select_group
end GillibertFairTraversal.QuaternionLargePrime