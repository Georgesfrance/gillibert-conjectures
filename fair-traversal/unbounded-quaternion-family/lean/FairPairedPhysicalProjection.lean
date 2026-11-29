import FairPairedPrimeRouting

namespace GillibertFairTraversal.PairedPrimeRouting

def project (q₀ : Nat) (v : Vertex) : Vertex :=
  (v.1,v.2.1%(3*q₀),v.2.2)

private theorem neg_mod {N n x y : Nat} (h : n ∣ N)
    (hx : x ≤ N) (hy : y ≤ n) (hxy : x%n=y%n) :
    (N-x)%n = (n-y)%n := by
  have hc := congrArg Int.ofNat hxy
  change ((x%n : Nat) : Int) = ((y%n : Nat) : Int) at hc
  simp only [Int.natCast_emod] at hc
  apply Int.ofNat_inj.mp
  change (((N-x)%n : Nat) : Int) = (((n-y)%n : Nat) : Int)
  simp only [Int.natCast_emod,Int.ofNat_sub hx,Int.ofNat_sub hy]
  have hz : (N:Int)%(n:Int)=0 := by
    have hnat := Nat.mod_eq_zero_of_dvd h
    exact_mod_cast hnat
  rw [Int.sub_emod,Int.sub_emod (n:Int),hz,Int.emod_self,hc]

private theorem sum_mod {h h' c c' s s' n : Nat}
    (hh : h%n=h'%n) (hc : c%n=c'%n) (hs : s%n=s'%n) :
    (h+c+s)%n=(h'+c'+s')%n := by
  rw [Nat.add_mod, Nat.add_mod (h'+c'), Nat.add_mod h, Nat.add_mod h', hh,hc,hs]

private def increment (q j : Nat) (c : Nat) :=
  if c == 0 then 0 else if c == 1 then 3*q-1 else 3*j%(3*q)

private theorem increment_le {q : Nat} (hq : 0 < q) (j c : Nat) : increment q j c ≤ 3*q := by
  unfold increment
  split <;> try omega
  split <;> try omega
  exact Nat.le_of_lt (Nat.mod_lt _ (by omega))

private theorem increment_projects {q q₀ : Nat} (h : q₀ ∣ q) (hq : 0<q)
    (h₀ : 0<q₀) (j c : Nat) :
    increment q j c % (3*q₀) = increment q₀ (j%q₀) c % (3*q₀) := by
  have hd := Nat.mul_dvd_mul_left 3 h
  unfold increment
  split
  · rfl
  · split
    · exact neg_mod hd (by omega) (by omega) rfl
    · rw [Nat.mod_mod_of_dvd _ hd,Nat.mod_mod,Nat.mul_mod_mul_left,
          Nat.mul_mod_mul_left,Nat.mod_mod]

-- The only extra condition beyond divisibility is the equality of the
-- central half-turns after projection. The two group types may differ.
theorem physical_step_projects {q q₀ : Nat} (h : q₀ ∣ q) (hq : 0 < q) (h₀ : 0 < q₀)
    (j : Nat) (up down : Bool)
    (central : (if up then 3*q/2 else 0)%(3*q₀) =
      (if down then 3*q₀/2 else 0)%(3*q₀)) (v : Vertex) (c : Nat) :
    project q₀ (step q j up v c) = step q₀ (j%q₀) down (project q₀ v) c := by
  obtain ⟨x,hv,b⟩ := v
  let n := 3*q₀
  have hd : n ∣ 3*q := Nat.mul_dvd_mul_left 3 h
  have hphase : (hv%n)%3 = hv%3 := Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 3 q₀)
  let sign := b != (x != 0 && (x == 1+hv%3 || 1+hv%3 != 1+x%3))
  have hcarry : (if up && c == 2 && sign then 3*q/2 else 0)%n =
      (if down && c == 2 && sign then 3*q₀/2 else 0)%n := by
    cases up <;> cases down <;> cases hs : sign <;> by_cases hc : c == 2 <;>
      simp_all [n]
  have hi := increment_projects h hq h₀ j c
  have hinc : (if b then 3*q-increment q j c else increment q j c)%n =
      (if b then n-increment q₀ (j%q₀) c else increment q₀ (j%q₀) c)%n := by
    cases b
    · exact hi
    · exact neg_mod hd (increment_le hq _ _) (increment_le h₀ _ _) hi
  unfold project step
  dsimp only
  change (if c == 2 then x ^^^ (1+hv%3) else x, _, !b) = _
  rw [show (hv%(3*q₀))%3 = hv%3 from hphase]
  congr 2
  rw [Nat.mod_mod_of_dvd _ hd]
  exact sum_mod (Nat.mod_mod hv n).symm hcarry hinc

#print axioms physical_step_projects

def Adjacent (q j : Nat) (quat : Bool) (x y : Vertex) : Prop :=
  ∃ c : Fin 3, step q j quat x c.val = y

theorem physical_edge_lifts {q q₀ : Nat} (h : q₀ ∣ q) (hq : 0 < q) (h₀ : 0 < q₀)
    (j : Nat) (up down : Bool)
    (central : (if up then 3*q/2 else 0)%(3*q₀) =
      (if down then 3*q₀/2 else 0)%(3*q₀)) (v target : Vertex)
    (edge : Adjacent q₀ (j%q₀) down (project q₀ v) target) :
    ∃ w, Adjacent q j up v w ∧ project q₀ w = target := by
  obtain ⟨c,hc⟩ := edge
  exact ⟨step q j up v c.val,⟨c,rfl⟩,
    (physical_step_projects h hq h₀ j up down central v c.val).trans hc⟩

theorem small_model_projections (k j : Nat) (x : Vertex) (c : Fin 3) :
    (project 6 (step (6*(k+1)) j false x c.val) =
      step 6 (j%6) false (project 6 x) c.val) ∧
    (project 6 (step (12*(k+1)) j true x c.val) =
      step 6 (j%6) false (project 6 x) c.val) ∧
    (project 12 (step (12*(2*k+1)) j true x c.val) =
      step 12 (j%12) true (project 12 x) c.val) := by
  refine ⟨?_,?_,?_⟩
  · exact physical_step_projects (Nat.dvd_mul_right ..) (by omega) (by decide)
      j false false rfl x _
  · exact physical_step_projects (show 6 ∣ 12*(k+1) from ⟨2*(k+1),by omega⟩)
      (by omega) (by decide) j true false (by simp; omega) x _
  · exact physical_step_projects (Nat.dvd_mul_right ..) (by omega) (by decide)
      j true true (by simp; omega) x _

#print axioms physical_edge_lifts
#print axioms small_model_projections

theorem physical_word_projects {q q₀ : Nat} (h : q₀ ∣ q) (hq : 0 < q) (h₀ : 0 < q₀)
    (j : Nat) (up down : Bool)
    (central : (if up then 3*q/2 else 0)%(3*q₀) =
      (if down then 3*q₀/2 else 0)%(3*q₀)) (v : Vertex) (word : List Nat) :
    project q₀ (word.foldl (step q j up) v) =
        word.foldl (step q₀ (j%q₀) down) (project q₀ v) := by
  induction word generalizing v with
  | nil => rfl
  | cons c cs ih =>
    simpa only [List.foldl_cons,physical_step_projects h hq h₀ j up down central] using
      ih (step q j up v c)

def deck (q t : Nat) (v : Vertex) : Vertex :=
  (v.1,(v.2.1+6*t)%(3*q),v.2.2)

theorem step_commutes_with_deck (q j t : Nat) (quat : Bool) (v : Vertex) (c : Nat) :
    step q j quat (deck q t v) c = deck q t (step q j quat v c) := by
  obtain ⟨x,h,b⟩ := v
  have phase : ((h+6*t)%(3*q))%3=h%3 := by
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 3 q),Nat.add_mod]
    simp [show 6*t=3*(2*t) by omega]
  unfold step deck
  dsimp only
  rw [phase]
  congr 2
  simp only [Nat.add_assoc,Nat.mod_add_mod]
  congr 1
  omega

theorem word_commutes_with_deck (q j t : Nat) (quat : Bool) (v : Vertex) (word : List Nat) :
    word.foldl (step q j quat) (deck q t v) =
      deck q t (word.foldl (step q j quat) v) := by
  induction word generalizing v with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.foldl_cons,step_commutes_with_deck,ih]

#print axioms physical_word_projects
#print axioms word_commutes_with_deck

abbrev Physical (q : Nat) := {v : Vertex // v.1 < 4 ∧ v.2.1 < 3*q}

def physicalStep (q j : Nat) (hq : 0 < q) (quat : Bool)
    (x : Physical q) (c : Fin 3) : Physical q := by
  refine ⟨step q j quat x.val c.val,?_,?_⟩
  · obtain ⟨⟨r,h,b⟩,hr,hh⟩ := x
    change (if c.val == 2 then r ^^^ (1+h%3) else r) < 4
    split
    · exact Nat.xor_lt_two_pow (n:=2) hr (by change 1+h%3 < 4; omega)
    · exact hr
  · obtain ⟨⟨r,h,b⟩,hr,hh⟩ := x
    exact Nat.mod_lt _ (by omega)

def physicalProject {q q₀ : Nat} (h₀ : 0 < q₀) (x : Physical q) : Physical q₀ :=
  ⟨project q₀ x.val, x.property.1, Nat.mod_lt _ (by omega)⟩

def PhysicalAdj (q j : Nat) (hq : 0 < q) (quat : Bool) (x y : Physical q) :=
  ∃ c : Fin 3, physicalStep q j hq quat x c = y

theorem bounded_physical_cover {q q₀ : Nat} (h : q₀ ∣ q) (hq : 0 < q) (h₀ : 0 < q₀)
    (j : Nat) (up down : Bool)
    (central : (if up then 3*q/2 else 0)%(3*q₀) =
      (if down then 3*q₀/2 else 0)%(3*q₀)) :
    (∀ y : Physical q₀, ∃ x : Physical q, physicalProject h₀ x = y) ∧
    (∀ x : Physical q, ∀ c : Fin 3,
      physicalProject h₀ (physicalStep q j hq up x c) =
        physicalStep q₀ (j%q₀) h₀ down (physicalProject h₀ x) c) ∧
    (∀ (x : Physical q) y, PhysicalAdj q₀ (j%q₀) h₀ down (physicalProject h₀ x) y →
      ∃ z, PhysicalAdj q j hq up x z ∧ physicalProject h₀ z = y) := by
  have commute (x : Physical q) (c : Fin 3) :
      physicalProject h₀ (physicalStep q j hq up x c) =
        physicalStep q₀ (j%q₀) h₀ down (physicalProject h₀ x) c := by
    obtain ⟨⟨r,k,b⟩,hr,hk⟩ := x
    exact Subtype.ext (physical_step_projects h hq h₀ j up down central (r,k,b) c.val)
  refine ⟨?_, commute, ?_⟩
  · rintro ⟨⟨r,k,b⟩,hr,hk⟩
    change k < 3*q₀ at hk
    have hle := Nat.le_of_dvd hq h
    refine ⟨⟨(r,k,b),hr,by change k < 3*q; omega⟩,Subtype.ext ?_⟩
    exact Prod.ext rfl (Prod.ext (Nat.mod_eq_of_lt hk) rfl)
  · rintro x y ⟨c,rfl⟩
    exact ⟨_,⟨c,rfl⟩,commute x c⟩

#print axioms bounded_physical_cover

def assemble {m : Nat} (v : Physical 2) (t : Fin m) : Physical (2*m) :=
  ⟨(v.val.1,v.val.2.1+6*t.val,v.val.2.2),v.property.1,by
    have hh : v.val.2.1 < 6 := v.property.2
    have := t.isLt
    change v.val.2.1+6*t.val < 3*(2*m)
    omega⟩

def fibre {m : Nat} (v : Physical (2*m)) : Fin m :=
  ⟨v.val.2.1/6,by
    have h := v.property.2
    omega⟩

theorem physical_fibre_coordinates (m : Nat) :
    (∀ v : Physical (2*m), assemble (physicalProject (by decide : 0<2) v) (fibre v) = v) ∧
    (∀ (v : Physical 2) (t : Fin m),
      physicalProject (by decide : 0<2) (assemble v t) = v ∧ fibre (assemble v t) = t) := by
  constructor
  · rintro ⟨⟨x,h,b⟩,hx,hh⟩
    apply Subtype.ext
    exact Prod.ext rfl (Prod.ext (Nat.mod_add_div h 6) rfl)
  · rintro ⟨⟨x,h,b⟩,hx,hh⟩ t
    change h < 6 at hh
    constructor
    · apply Subtype.ext
      exact Prod.ext rfl (Prod.ext (by change (h+6*t.val)%6=h; omega) rfl)
    · apply Fin.ext
      change (h+6*t.val)/6=t.val
      omega

-- One edge from an arbitrary sheet has the same fibre displacement
-- as that edge from sheet zero. This identifies the real skew action.
theorem physical_fibre_step {m : Nat} (hm : 0<m) (j : Nat) (quat : Bool)
    (v : Physical 2) (t : Fin m) (c : Fin 3) :
    (fibre (physicalStep (2*m) j (by omega) quat (assemble v t) c)).val =
      ((fibre (physicalStep (2*m) j (by omega) quat (assemble v ⟨0,hm⟩) c)).val+t.val)%m := by
  have hh : (assemble v t).val = deck (2*m) t.val (assemble v ⟨0,hm⟩).val := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rfl
    rotate_left
    · rfl
    change v.val.2.1+6*t.val=(v.val.2.1+6*0+6*t.val)%(3*(2*m))
    have hlt : v.val.2.1+6*t.val < 3*(2*m) := (assemble v t).property.2
    simp [Nat.mod_eq_of_lt hlt]
  change (step (2*m) j quat (assemble v t).val c.val).2.1/6 =
    ((step (2*m) j quat (assemble v ⟨0,hm⟩).val c.val).2.1/6+t.val)%m
  rw [hh,step_commutes_with_deck]
  simp only [deck,show 3*(2*m)=6*m by omega,Nat.mod_mul_right_div_self,
    Nat.add_mul_div_left _ _ (by decide : 0<6)]

#print axioms physical_fibre_coordinates
#print axioms physical_fibre_step

private def signFlag (x y : Nat) (b : Bool) :=
  b != (x != 0 && (x == y || y != 1+x%3))

private theorem flag_twice :
    ∀ (x : Fin 4) (p : Fin 3) (b : Bool),
      signFlag (x.val ^^^ (1+p.val)) (1+p.val) (!b) =
        signFlag x.val (1+p.val) b := by decide

private theorem height_twice {N h inc carry : Nat} (hlt : h<N) (hi : inc≤N)
    (hc : carry+carry=0 ∨ carry+carry=N) (b : Bool) :
    (((h+carry+(if b then N-inc else inc))%N+carry+
      (if !b then N-inc else inc))%N) = h := by
  simp only [Nat.add_assoc,Nat.mod_add_mod]
  have hs : (if b then N-inc else inc)+(if !b then N-inc else inc)=N := by
    cases b <;> simp <;> omega
  have eqn : h + (carry + ((if b then N-inc else inc) +
      (carry + (if !b then N-inc else inc)))) = h+(carry+carry)+N := by omega
  rw [eqn,Nat.add_mod_right]
  rcases hc with hc|hc <;> simp [hc,Nat.mod_eq_of_lt hlt]

theorem physical_colours_involutive {q : Nat} (hq : 0<q) (j : Nat) (quat : Bool)
    (evenIfQuaternion : quat=true → 2 ∣ q) (v : Physical q) (c : Fin 3) :
    physicalStep q j hq quat (physicalStep q j hq quat v c) c = v := by
  obtain ⟨⟨x,h,b⟩,hx,hh⟩ := v
  change x<4 at hx
  change h<3*q at hh
  apply Subtype.ext
  change step q j quat (step q j quat (x,h,b) c.val) c.val = (x,h,b)
  by_cases hm : c.val = 2
  · let N := 3*q
    let y := 1+h%3
    let a := 3*j%N
    let k := if quat && signFlag x y b then 3*q/2 else 0
    have ha : a ≤ N := Nat.le_of_lt (Nat.mod_lt _ (by dsimp [N]; omega))
    have ha3 : a%3=0 := by
      simp [a,N,Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 3 q)]
    have hk : k+k=0 ∨ k+k=N := by
      unfold k
      split
      next flag =>
        have hq' := evenIfQuaternion (by cases quat <;> simp_all)
        obtain ⟨z,hz⟩ := hq'
        dsimp [N]
        omega
      next => simp
    have hk3 : k%3=0 := by dsimp [N] at hk; omega
    let h₁ := (h+k+(if b then N-a else a))%N
    have phase : h₁%3=h%3 := by
      unfold h₁
      rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 3 q)]
      dsimp [N] at ha ⊢
      cases b <;> simp <;> omega
    have hs := flag_twice ⟨x,hx⟩ ⟨h%3,by omega⟩ b
    change signFlag (x ^^^ y) y (!b) = signFlag x y b at hs
    have hfirst : step q j quat (x,h,b) c.val = (x ^^^ y,h₁,!b) := by
      simp [step,hm,y,h₁,k,signFlag,a,N]
    rw [hfirst]
    simp only [step,hm,phase,beq_self_eq_true,Bool.and_true,Bool.not_not]
    change (x ^^^ y ^^^ y, (h₁+(if quat && signFlag (x ^^^ y) y (!b) then 3*q/2 else 0)+
      (if !b then N-a else a))%N,b) = (x,h,b)
    rw [hs]
    exact Prod.ext (by simp [Nat.xor_assoc]) (Prod.ext (height_twice hh ha hk b) rfl)
  · have hstep (r h' : Nat) (b' : Bool) :
        step q j quat (r,h',b') c.val =
          (r,(h'+0+(if b' then 3*q-increment q j c.val else increment q j c.val))%(3*q),!b') := by
      simp [step,increment,hm]
    rw [hstep,hstep]
    simp only [Bool.not_not]
    exact Prod.ext rfl (Prod.ext (height_twice hh (increment_le hq _ _) (Or.inl rfl) b) rfl)

#print axioms physical_colours_involutive
end GillibertFairTraversal.PairedPrimeRouting
