import FairPairedBJoins

namespace GillibertFairTraversal.PairedPrimeRouting

def Bback (mirror : Bool) (port len : Nat) :=
  let w := if mirror then Bmirror else Bword
  (List.range len).map fun t => w[(port+23-t)%24]!

/-- Traverse backwards from the entry port. Take t full laps followed
by 23 letters, leaving out the single forward edge from the port. -/
def Barc (mirror : Bool) (t n : Nat) :=
  (List.replicate t (Bback mirror (Bport n) 24)).flatten ++ Bback mirror (Bport n) 23

/-- s+1 arcs in visitation order, with colour 1 on every joining edge. -/
def Bchain (mirror : Bool) (t : Nat) : Nat → List Nat
  | 0 => Barc mirror t 0
  | s+1 => Bchain mirror t s ++ [1] ++ Barc mirror t (s+1)

private theorem repeat_count (w : List Nat) (a n : Nat) :
    (List.replicate n w).flatten.count a = n*w.count a := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ,ih,Nat.succ_mul,Nat.add_comm]

private def tally (a : Fin 3) := if a.val=1 then 6 else 9
private def cutCount (mirror : Bool) (a : Fin 3) :=
  if a.val=(if mirror then 0 else 2) then 1 else 0

private theorem arc_count (mirror : Bool) (t n : Nat) (a : Fin 3) :
    (Barc mirror t n).count a.val + cutCount mirror a = (t+1)*tally a := by
  have check : ∀ (b : Bool) (i : Fin 3) (c : Fin 3),
      (Bback b (7+8*i.val) 24).count c.val = tally c ∧
      (Bback b (7+8*i.val) 23).count c.val + cutCount b c = tally c := by decide
  obtain ⟨hfull,hcut⟩ := check mirror ⟨n%3,by omega⟩ a
  unfold Barc Bport
  rw [List.count_append,repeat_count,hfull,Nat.add_assoc,hcut]
  exact (Nat.succ_mul t (tally a)).symm

private theorem chain_count (mirror : Bool) (t s : Nat) (a : Fin 3) :
    (Bchain mirror t s).count a.val + (s+1)*cutCount mirror a =
      (s+1)*((t+1)*tally a) + s*([1].count a.val) := by
  induction s with
  | zero => simpa [Bchain] using arc_count mirror t 0 a
  | succ s ih =>
    have h := arc_count mirror t (s+1) a
    simp only [Bchain,List.count_append,Nat.succ_mul] at *
    omega

theorem B_chain_profiles (t s : Nat) :
    let q := (s+1)*(t+1)
    let d := s+1
    profile (Bchain false t s) = [9*q,6*q+s,9*q-d] ∧
    profile (Bchain true t s) = [9*q-d,6*q+s,9*q] := by
  have cases6 (b : Bool) := And.intro (chain_count b t s 0)
    (And.intro (chain_count b t s 1) (chain_count b t s 2))
  have h := cases6 false
  have k := cases6 true
  simp [cutCount,tally] at h k
  simp only [profile,List.cons.injEq,and_true]
  grind

#print axioms B_chain_profiles

-- Start at port 7 in the zero fibre. Replaying the entire word checks
-- both the join convention and the backwards orientation of each arc.
def checkBPath (m j : Nat) (mirror : Bool) :=
  let q := 2*m
  let d := Nat.gcd q (2+3*j)
  let w := if mirror then Bmirror else Bword
  let x := (w.take 7).foldl (step q j false) origin
  let letters := Bchain mirror (q/d-1) (d-1)
  let vs := letters.scanl (step q j false) x
  vs.length == 24*q && fresh q vs 0 && vs.all (fun v => v.1<4 && v.2.1<3*q) &&
    letters.all (·<3)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 3000000 in
theorem B_path_replays : ∀ mirror : Bool,
    checkBPath 1 0 mirror = true ∧ checkBPath 5 2 mirror = true ∧
    checkBPath 4 2 mirror = true ∧ checkBPath 5 6 mirror = true := by
  intro mirror
  cases mirror <;> exact ⟨by decide,by decide,by decide,by decide⟩

#print axioms B_path_replays
end GillibertFairTraversal.PairedPrimeRouting
