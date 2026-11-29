import FairPairedQuaternionAffineStep

namespace GillibertFairTraversal.PairedPrimeRouting.QuaternionTranslation
open UniformVoltage

private def raw (v : Vertex) : RawVertex := (v.1,v.2.1,v.2.2)

private theorem reduce_height (m : Nat) (hm : 0<m) (h : Int) :
    (((h%(6*m : Int)).toNat : Nat) : Int) = h%(6*m : Int) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

private theorem normalized (m : Nat) (hm : 0<m) (r : Fin 4) (p : Int) (f : Bool) (v : RawVertex) :
    decode m (affine m r p f (raw (decode m v))) = decode m (affine m r p f v) := by
  obtain ⟨x,h,b⟩ := v
  cases f <;> simp [decode,raw,affine,reduce_height m hm,Int.add_emod,Int.neg_emod]
  simp [Int.dvd_iff_emod_eq_zero]

private theorem decode_raw {m : Nat} (v : Physical (2*m)) : decode m (raw v.val) = v.val := by
  obtain ⟨⟨x,h,b⟩,_,hh⟩ := v
  change h < 3*(2*m) at hh
  simp [raw,decode,Int.emod_eq_of_lt (show 0 ≤ (h : Int) by omega)
    (show (h : Int)<6*(m : Int) by omega)]

def translate {m : Nat} (hm : 0<m) (t v : Physical (2*m)) : Physical (2*m) :=
  let r : Fin 4 := ⟨t.val.1,t.property.1⟩
  let h : Int := t.val.2.1
  let f := t.val.2.2
  let z := affine m r h f (raw v.val)
  ⟨decode m z, (row_bijection r (residue h) f).1 ⟨v.val.1,v.property.1⟩,
    by
      change (z.2.1%(6*m : Int)).toNat < 3*(2*m)
      have := Int.emod_lt_of_pos z.2.1 (show (0:Int)<6*m by omega)
      omega⟩

theorem translate_step (m j : Nat) (hm : 0<m) (t v : Physical (2*m)) (c : Fin 3) :
    translate hm t (physicalStep (2*m) j (by omega) true v c) =
      physicalStep (2*m) j (by omega) true (translate hm t v) c := by
  apply Subtype.ext
  let r : Fin 4 := ⟨t.val.1,t.property.1⟩
  let p : Int := t.val.2.1
  let f := t.val.2.2
  change decode m (affine m r p f (raw (step (2*m) j true v.val c.val))) =
    step (2*m) j true (decode m (affine m r p f (raw v.val))) c.val
  have e := raw_step_decodes m j hm true (raw v.val) c.val c.isLt
  rw [decode_raw] at e
  rw [←e,normalized m hm,affine_step_decodes m j r p f (raw v.val) v.property.1 c.val,
    raw_step_decodes m j hm true _ c.val c.isLt]

#print axioms translate_step

private def boundRaw (m : Nat) (hm : 0<m) (z : RawVertex) (hx : z.1<4) : Physical (2*m) :=
  ⟨decode m z,hx,by
    change (z.2.1%(6*m : Int)).toNat < 3*(2*m)
    have := Int.emod_lt_of_pos z.2.1 (show (0:Int)<6*m by omega)
    omega⟩

private theorem cancel_height {N p a b : Int} (ha : 0≤a) (ha' : a<N)
    (hb : 0≤b) (hb' : b<N) (f : Bool)
    (h : (p+(if f then -a else a))%N=(p+(if f then -b else b))%N) : a=b := by
  have diff := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h
  have hab : (a-b)%N=0 := by
    rcases f with _|_
    · simpa only [Bool.false_eq_true,if_false,Int.add_sub_add_left] using diff
    · have hneg : N ∣ -(a-b) := by
        apply Int.dvd_of_emod_eq_zero
        change ((p + -a) - (p + -b))%N=0 at diff
        rw [show -(a-b)=(p + -a) - (p + -b) by omega]
        exact diff
      exact Int.emod_eq_zero_of_dvd (Int.dvd_neg.mp hneg)
  have eqn := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hab
  simpa [Int.emod_eq_of_lt ha ha',Int.emod_eq_of_lt hb hb'] using eqn

theorem translate_bijective (m : Nat) (hm : 0<m) (t : Physical (2*m)) :
    (∀ x y, translate hm t x = translate hm t y → x=y) ∧
    (∀ y, ∃ x, translate hm t x=y) := by
  let r : Fin 4 := ⟨t.val.1,t.property.1⟩
  let p : Int := t.val.2.1
  let f := t.val.2.2
  obtain ⟨_,hinj,hsur⟩ := row_bijection r (residue p) f
  constructor
  · rintro ⟨⟨a,h,b⟩,ha,hh⟩ ⟨⟨a',h',b'⟩,ha',hh'⟩ eqn
    have hrow := congrArg (fun v : Physical (2*m) => v.val.1) eqn
    have hheight := congrArg (fun v : Physical (2*m) => (v.val.2.1 : Int)) eqn
    have hphase := congrArg (fun v : Physical (2*m) => v.val.2.2) eqn
    have hr := hinj ⟨a,ha⟩ ⟨a',ha'⟩ hrow
    have haa : a=a' := congrArg Fin.val hr
    subst a'
    change (((p+(if f then -(h:Int) else h)+3*m*bit (correction r (residue p) f a))%(6*m : Int)).toNat : Int) =
      (((p+(if f then -(h':Int) else h')+3*m*bit (correction r (residue p) f a))%(6*m : Int)).toNat : Int) at hheight
    rw [reduce_height m hm,reduce_height m hm] at hheight
    have shuffle (z : Int) : p+(if f then -z else z)+3*m*bit (correction r (residue p) f a)=
        (p+3*m*bit (correction r (residue p) f a))+(if f then -z else z) := by omega
    rw [shuffle,shuffle] at hheight
    change h<3*(2*m) at hh
    change h'<3*(2*m) at hh'
    have hz := cancel_height (by omega) (by omega) (by omega) (by omega) f hheight
    change (f != b)=(f != b') at hphase
    apply Subtype.ext
    change (a,h,b)=(a,h',b')
    cases f <;> simp_all <;> omega
  · intro y
    obtain ⟨x,hx⟩ := hsur ⟨y.val.1,y.property.1⟩
    let k : Int := y.val.2.1
    let z : RawVertex := (x.val,(if f then p+3*m*bit (correction r (residue p) f x.val)-k
      else k-p-3*m*bit (correction r (residue p) f x.val)), f != y.val.2.2)
    refine ⟨boundRaw m hm z x.isLt,Subtype.ext ?_⟩
    change decode m (affine m r p f (raw (decode m z))) = y.val
    rw [normalized m hm]
    suffices he : affine m r p f z = raw y.val by rw [he,decode_raw]
    cases hf : f <;> simp [affine,z,hf,k,raw] at * <;> simp_all <;> omega

#print axioms translate_bijective

def zeroVertex {m : Nat} (hm : 0<m) : Physical (2*m) :=
  ⟨origin,by constructor <;> simp [origin] <;> omega⟩

theorem translate_zero (m : Nat) (hm : 0<m) (t : Physical (2*m)) :
    translate hm t (zeroVertex hm) = t := by
  apply Subtype.ext
  rw [←decode_raw t]
  apply congrArg (decode m)
  obtain ⟨⟨x,h,b⟩,_⟩ := t
  cases b <;> simp [zeroVertex,origin,affine,rowMap,axisMap,correction,basisNeg,bit,raw]

theorem quaternion_colour_transitive (m j : Nat) (hm : 0<m) (s t : Physical (2*m)) :
    ∃ F : Physical (2*m) → Physical (2*m), F s=t ∧
      (∀ x y, F x=F y → x=y) ∧ (∀ y, ∃ x, F x=y) ∧
      (∀ x c, F (physicalStep (2*m) j (by omega) true x c) =
        physicalStep (2*m) j (by omega) true (F x) c) := by
  classical
  obtain ⟨si,ss⟩ := translate_bijective m hm s
  obtain ⟨ti,ts⟩ := translate_bijective m hm t
  let inv := fun x => (ss x).choose
  have right (x) : translate hm s (inv x)=x := (ss x).choose_spec
  have left (x) : inv (translate hm s x)=x := si _ _ (right _)
  refine ⟨fun x => translate hm t (inv x),?_,?_,?_,?_⟩
  · have hs : inv s=zeroVertex hm := si _ _ ((right s).trans (translate_zero m hm s).symm)
    exact (congrArg (translate hm t) hs).trans (translate_zero m hm t)
  · intro x y h
    exact (right x).symm.trans ((congrArg (translate hm s) (ti _ _ h)).trans (right y))
  · intro y
    obtain ⟨v,hv⟩ := ts y
    exact ⟨translate hm s v,(congrArg (translate hm t) (left v)).trans hv⟩
  · intro x c
    rw [←translate_step m j hm t]
    apply congrArg (translate hm t)
    apply si
    rw [right,translate_step,right]

#print axioms quaternion_colour_transitive

/-- The same edge labels in the same order give a Hamilton path from
any prescribed start. The bijection witnesses that every vertex occurs once. -/
theorem hamilton_path_from_every_start {m n : Nat} (hm : 0<m) (hn : 0<n) (j : Nat)
    (p : Fin n → Physical (2*m)) (letter : Fin n → Fin 3)
    (hi : ∀ i k, p i=p k → i=k) (hs : ∀ x, ∃ k, p k=x)
    (he : ∀ (k : Fin n) (hk : k.val+1<n), physicalStep (2*m) j (by omega) true
      (p k) (letter k) = p ⟨k.val+1,hk⟩) (start : Physical (2*m)) :
    ∃ q : Fin n → Physical (2*m), q ⟨0,hn⟩ = start ∧
      (∀ i k, q i=q k → i=k) ∧ (∀ x, ∃ k, q k=x) ∧
      (∀ (k : Fin n) (hk : k.val+1<n), physicalStep (2*m) j (by omega) true
        (q k) (letter k) = q ⟨k.val+1,hk⟩) := by
  obtain ⟨F,h0,fi,fs,fc⟩ := quaternion_colour_transitive m j hm (p ⟨0,hn⟩) start
  refine ⟨fun k => F (p k),h0,fun i k h => hi i k (fi _ _ h),?_,?_⟩
  · intro x
    obtain ⟨y,rfl⟩ := fs x
    obtain ⟨k,rfl⟩ := hs y
    exact ⟨k,rfl⟩
  · intro k hk
    exact (fc (p k) (letter k)).symm.trans (congrArg F (he k hk))

#print axioms hamilton_path_from_every_start
end GillibertFairTraversal.PairedPrimeRouting.QuaternionTranslation
