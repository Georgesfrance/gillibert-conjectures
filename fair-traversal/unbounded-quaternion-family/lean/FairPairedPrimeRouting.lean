import Init

namespace GillibertFairTraversal.PairedPrimeRouting

set_option maxRecDepth 16000
set_option maxHeartbeats 800000

abbrev Vertex := Nat × Nat × Bool
def origin : Vertex := (0,0,false)

def digits (s : String) : List Nat :=
  s.toList.map fun c => c.toNat - '0'.toNat

def step (q j : Nat) (quat : Bool) (v : Vertex) (c : Nat) : Vertex :=
  let (x,h,b) := v
  let y := 1+h%3
  let neg := b != (x != 0 && (x == y || y != 1+x%3))
  let carry := if quat && c == 2 && neg then 3*q/2 else 0
  let inc := if c == 0 then 0 else if c == 1 then 3*q-1 else 3*j%(3*q)
  (if c == 2 then x ^^^ y else x, (h+carry+(if b then 3*q-inc else inc))%(3*q), !b)

def code (q : Nat) (v : Vertex) : Nat :=
  2*(3*q*v.1+v.2.1)+(if v.2.2 then 1 else 0)

def fresh (q : Nat) : List Vertex → Nat → Bool
  | [], _ => true
  | v::vs, seen =>
    let bit := (1:Nat) <<< code q v
    seen &&& bit == 0 && fresh q vs (seen ||| bit)

def profile (w : List Nat) : List Nat :=
  [w.count 0,w.count 1,w.count 2]

def signedCount (w : List Nat) (c : Nat) : Int :=
  Int.ofNat (w.zipIdx.countP fun (v,i) => v == c && i%2 == 0) -
    Int.ofNat (w.zipIdx.countP fun (v,i) => v == c && i%2 == 1)

def certTour (j : Nat) (s : String) (signed : List Int) : Bool :=
  let w := digits s
  let vs := w.scanl (step 2 j false) origin
  w.all (· < 3) && w.length == 48 && vs.getLast? == some origin &&
    fresh 2 vs.dropLast 0 && [0,1,2].map (signedCount w) == signed

def C := "010101010102010120210102010101010102010120210102"
def E := "010120210121012021012101202101012021212021212021"
def H1 := "010102010201010121020101010201012101020102010101"
def H2 := "010120212021212021202101012102010101020101212101"
def H3 := "010102012101012102010101012121010121012102010101"

theorem positive_and_negative_base_tours :
    certTour 0 C [18,-18,0] = true ∧
    certTour 0 E [2,-18,16] = true ∧ certTour 1 E [2,-18,16] = true ∧
    certTour 1 H1 [22,-18,-4] = true ∧ certTour 1 H2 [8,-18,10] = true ∧
    certTour 1 H3 [18,-21,3] = true := by decide

theorem quaternion_tour_signs :
    (digits C).foldl (step 100 0 true) origin = (0,168,false) ∧
    (digits E).foldl (step 100 0 true) origin = (0,18,false) := by decide

-- Each triple specifies the component, incoming prefix, and cut direction.
abbrev Port := Nat × Nat × Bool
def actualPort (q j : Nat) (quat : Bool) (w : List Nat) (owner i : Nat) : Vertex :=
  let (x,h,b) := (w.take i).foldl (step q j quat) origin
  (x, (6*owner+h)%(3*q), b)

def joins (q j : Nat) (quat : Bool) (w : List Nat) : List Port → Bool
  | (c,i,forward)::(d,k,direction)::rest =>
    let e := (i + (if forward then 1 else 47))%48
    let color := 3 - w[e]! - w[(e+47)%48]!
    step q j quat (actualPort q j quat w c e) color == actualPort q j quat w d k &&
      joins q j quat w ((d,k,direction)::rest)
  | _ => true

def certRoute (q j : Nat) (quat : Bool) (s : String) (ports : List Port) : Bool :=
  let w := digits s
  let owners := ports.map Prod.fst
  w.length == 48 && w.foldl (step q j quat) origin == origin &&
    owners.length == q/2 && owners.all (· < q/2) &&
    owners.eraseDups.length == q/2 && joins q j quat w ports

theorem five_component_routes :
    certRoute 6 0 false C [(0,0,false),(2,18,false),(1,36,false)] = true ∧
    certRoute 6 0 false E [(0,0,true),(1,30,false),(2,12,false)] = true ∧
    certRoute 6 3 false E [(0,1,true),(2,19,true),(1,37,false)] = true ∧
    certRoute 12 0 true C [(0,0,false),(5,18,true),(2,16,true),(1,36,true),(4,34,false),(3,2,false)] = true ∧
    certRoute 12 6 true C [(0,0,false),(2,18,false),(4,36,false),(5,24,false),(1,42,false),(3,12,false)] = true := by
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

#print axioms positive_and_negative_base_tours
#print axioms quaternion_tour_signs
#print axioms five_component_routes
end GillibertFairTraversal.PairedPrimeRouting
