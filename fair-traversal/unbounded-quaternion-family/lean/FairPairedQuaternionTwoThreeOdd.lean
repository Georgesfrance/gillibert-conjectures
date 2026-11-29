import FairPairedQuaternionTwoThreeTransfer

namespace GillibertFairTraversal.QuaternionTwoThree
open PairedPrimeRouting PairedPhysicalLift CyclicLift QuaternionPrimitive
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

def tours := ["010101010201020101012102010101020101210102010201",
  "010120210121012021012101202101012021212021212021",
  "202102012021020120210201202102012021020120210201",
  "010101010121012121010101212101012101210121012121",
  "010120210201202121202120212021202101210102010201",
  "202101212101202102012021212021020120212120210201"]
def tour (i : Fin 6) := tours[i.val]!
def red (i : Fin 6) := [22,14,18,14,16,14][i.val]!
def green (i : Fin 6) := [18,18,12,24,15,15][i.val]!
def blue (i : Fin 6) := [8,16,18,10,17,19][i.val]!
private def pos (i : Fin 6) (k : Fin 48) := Fin.ofNat 48
  (code 2 (((digits (tour i)).take k.val).foldl (step 2 1 false) origin))
private theorem chart (i : Fin 6) : ChartFor 1 (tour i) := by
  have cert : ∀ b : Fin 6, pos b 0=0 ∧ (∀ i j,pos b i=pos b j → i=j) ∧
      (∀ z,∃ i,pos b i=z) ∧ ∀ i,physicalStep 2 1 (by decide) false
      (decode48 (pos b i)) (letter48 (tour b) i)=decode48 (pos b (next48 i)) := by decide
  obtain ⟨h0,hi,hs,he⟩ := cert i
  refine ⟨fun k => decode48 (pos i k),congrArg decode48 h0,?_,?_,he⟩
  · intro a b h
    apply hi
    simpa only [encode_decode48] using congrArg encode48 h
  · intro z
    obtain ⟨k,h⟩ := hs (encode48 z)
    exact ⟨k,(congrArg decode48 h).trans (decode_encode48 z)⟩

def group (n : Fin 6) : Fin 3 := if n=1 then 1 else if n=4 then 2 else 0
def selectTour (g c : Fin 3) : Fin 6 :=
  if c=2 then 2 else if g=0 then (if c=0 then 0 else 1)
  else if c=0 then 3 else if g=1 then 4 else 5

private theorem seed (r s j : Nat) (hj : j%2=1) (n : Fin 6) (hn : j%12=2*n.val+1) (c : Fin 3) :
    let i := selectTour (group n) c
    let m := size r s
    SeedProfile m j (size_pos r s) (openWord m (tour i)) (red i*m) (green i*m-1) (blue i*m) := by
  intro i m
  have facts : ∀ k : Fin 6,
      List.ofFn (fun a => (letter48 (tour k) a).val)=digits (tour k) ∧
      profile (RowWord 1 (tour k))=[red k,green k,blue k] ∧ (letter48 (tour k) 47).val=1 := by decide
  have small : ∀ n : Fin 6,∀ c : Fin 3,
      let w := tour (selectTour (group n) c)
      let v := (digits w).foldl (step 12 (2*n.val+1) false) origin
      v.1=0 ∧ v.2.2=false ∧ (v.2.1=6 ∨ v.2.1=30) := by decide
  exact seed_of_small_return r s j _ _ _ _ (hj ▸ chart i) (facts i).1 (facts i).2.1 (facts i).2.2
    (by rw [hn]; exact small n c)

def weight (m : Nat) (g c : Fin 3) :=
  if c=0 then (if g=2 then 5 else 1)*(6*m+1)
  else if c=1 then (if g=0 then 7 else 4)*(6*m+1)
  else if g=0 then 24*m-8 else if g=1 then 6*m-5 else 54*m-9

private def total (m : Nat) (g : Fin 3) (a : Fin 6 → Nat) (d : Nat) :=
  weight m g 0*(a (selectTour g 0)*m-d)+weight m g 1*(a (selectTour g 1)*m-d)+
    weight m g 2*(a (selectTour g 2)*m-d)

private theorem weights (m : Nat) (hm : 0<m) (g : Fin 3) :
    0<weight m g 0 ∧ 0<weight m g 1 ∧ 0<weight m g 2 ∧ 0<total m g red 0 ∧
    total m g green 1=total m g red 0 ∧ total m g blue 0=total m g red 0 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  have cs : g=0 ∨ g=1 ∨ g=2 := by revert g; decide
  rcases cs with rfl|rfl|rfl
  · change 0<(1*(6*(n+1)+1)) ∧ 0<(7*(6*(n+1)+1)) ∧ 0<(24*(n+1)-8) ∧ 0<(1*(6*(n+1)+1))*(22*(n+1))+(7*(6*(n+1)+1))*(14*(n+1))+(24*(n+1)-8)*(18*(n+1)) ∧
      (1*(6*(n+1)+1))*(18*(n+1)-1)+(7*(6*(n+1)+1))*(18*(n+1)-1)+(24*(n+1)-8)*(12*(n+1)-1)=(1*(6*(n+1)+1))*(22*(n+1))+(7*(6*(n+1)+1))*(14*(n+1))+(24*(n+1)-8)*(18*(n+1)) ∧
      (1*(6*(n+1)+1))*(8*(n+1))+(7*(6*(n+1)+1))*(16*(n+1))+(24*(n+1)-8)*(18*(n+1))=(1*(6*(n+1)+1))*(22*(n+1))+(7*(6*(n+1)+1))*(14*(n+1))+(24*(n+1)-8)*(18*(n+1))
    simp [Nat.mul_succ] <;> grind
  · change 0<(1*(6*(n+1)+1)) ∧ 0<(4*(6*(n+1)+1)) ∧ 0<(6*(n+1)-5) ∧ 0<(1*(6*(n+1)+1))*(14*(n+1))+(4*(6*(n+1)+1))*(16*(n+1))+(6*(n+1)-5)*(18*(n+1)) ∧
      (1*(6*(n+1)+1))*(24*(n+1)-1)+(4*(6*(n+1)+1))*(15*(n+1)-1)+(6*(n+1)-5)*(12*(n+1)-1)=(1*(6*(n+1)+1))*(14*(n+1))+(4*(6*(n+1)+1))*(16*(n+1))+(6*(n+1)-5)*(18*(n+1)) ∧
      (1*(6*(n+1)+1))*(10*(n+1))+(4*(6*(n+1)+1))*(17*(n+1))+(6*(n+1)-5)*(18*(n+1))=(1*(6*(n+1)+1))*(14*(n+1))+(4*(6*(n+1)+1))*(16*(n+1))+(6*(n+1)-5)*(18*(n+1))
    simp [Nat.mul_succ] <;> grind
  · change 0<(5*(6*(n+1)+1)) ∧ 0<(4*(6*(n+1)+1)) ∧ 0<(54*(n+1)-9) ∧ 0<(5*(6*(n+1)+1))*(14*(n+1))+(4*(6*(n+1)+1))*(14*(n+1))+(54*(n+1)-9)*(18*(n+1)) ∧
      (5*(6*(n+1)+1))*(24*(n+1)-1)+(4*(6*(n+1)+1))*(15*(n+1)-1)+(54*(n+1)-9)*(12*(n+1)-1)=(5*(6*(n+1)+1))*(14*(n+1))+(4*(6*(n+1)+1))*(14*(n+1))+(54*(n+1)-9)*(18*(n+1)) ∧
      (5*(6*(n+1)+1))*(10*(n+1))+(4*(6*(n+1)+1))*(19*(n+1))+(54*(n+1)-9)*(18*(n+1))=(5*(6*(n+1)+1))*(14*(n+1))+(4*(6*(n+1)+1))*(14*(n+1))+(54*(n+1)-9)*(18*(n+1))
    simp [Nat.mul_succ] <;> grind

theorem all_odd_parameters (r s j : Nat) (hj : j%2=1) :
    UniformFamily (size r s) j (size_pos r s) := by
  let n : Fin 6 := ⟨j%12/2,by omega⟩
  have hn : j%12=2*n.val+1 := by dsimp [n]; omega
  let g := group n
  let m := size r s
  let w := fun c => openWord m (tour (selectTour g c))
  let fam := [(weight m g 0,w 0),(weight m g 1,w 1),(weight m g 2,w 2)]
  have a := seed r s j hj n hn 0
  have b := seed r s j hj n hn 1
  have c := seed r s j hj n hn 2
  obtain ⟨p0,p1,p2,pk,eq1,eq2⟩ := weights m (size_pos r s) g
  have bal (i : Fin 3) : (fam.map (fun z => z.1*z.2.count i)).sum=total m g red 0 := by
    have cs : i=0 ∨ i=1 ∨ i=2 := by revert i; decide
    rcases cs with rfl|rfl|rfl <;>
      simp only [fam,w,g,m,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
        a.2.1,a.2.2.1,a.2.2.2,b.2.1,b.2.2.1,b.2.2.2,c.2.1,c.2.2.1,c.2.2.2,←Nat.add_assoc]
    · rfl
    · exact eq1
    · exact eq2
  have full := quaternion_family_incidence m j (size_pos r s) fam _ bal (by
    intro z hz
    simp only [fam,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    · exact a.1
    · exact b.1
    · exact c.1)
  refine ⟨fam,2*_,by omega,by simp [fam],?_,full.1,full.2⟩
  intro z hz
  simp only [fam,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact p0
  · exact p1
  · exact p2

#print axioms all_odd_parameters
end GillibertFairTraversal.QuaternionTwoThree