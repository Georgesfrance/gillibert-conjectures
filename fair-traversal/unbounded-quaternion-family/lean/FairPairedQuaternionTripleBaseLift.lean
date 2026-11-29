import FairPairedQuaternionTripleBaseCharts
import FairPairedQuaternionBRow

namespace GillibertFairTraversal.QuaternionTripleBase
open PairedPrimeRouting PairedPhysicalLift CyclicLift PairedBRowChart
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000

def tripleStart {L : Nat} (a : Fin L) : Physical (2*(3*L)) :=
  ⟨(0,18*a.val,false),by
    constructor
    · change 0<4; decide
    · change 18*a.val<3*(2*(3*L)); have := a.isLt; omega⟩

theorem tripleStart_projects {L : Nat} (a : Fin L) :
    physicalProject (by decide : 0<6) (tripleStart a)=zeroPhysical 6 (by decide) := by
  apply Subtype.ext
  change (0,(18*a.val)%18,false)=origin
  simp only [origin,Nat.mul_mod_right]

theorem tripleStart_injective {L : Nat} (a b : Fin L)
    (h : tripleStart a=tripleStart b) : a=b := by
  have h := congrArg (fun z : Physical (2*(3*L)) => z.val.2.1) h
  apply Fin.ext
  change 18*a.val=18*b.val at h
  omega

theorem tripleStart_of_project_zero {L : Nat} (z : Physical (2*(3*L)))
    (hz : physicalProject (by decide : 0<6) z=zeroPhysical 6 (by decide)) :
    ∃a : Fin L,tripleStart a=z := by
  obtain ⟨⟨r,h,b⟩,hr,hh⟩ := z
  have he := congrArg Subtype.val hz
  have hrow := congrArg (fun x : Vertex => x.1) he
  have hheight := congrArg (fun x : Vertex => x.2.1) he
  have hside := congrArg (fun x : Vertex => x.2.2) he
  change r=0 at hrow
  change h%18=0 at hheight
  change b=false at hside
  change h<3*(2*(3*L)) at hh
  have hh2 : h<18*L := by omega
  refine ⟨⟨h/18,by omega⟩,Subtype.ext ?_⟩
  change (0,18*(h/18),false)=(r,h,b)
  rw [hrow,hside]
  have := Nat.mod_add_div h 18
  rw [hheight] at this
  simp only [Nat.zero_add] at this
  rw [this]

private theorem tripleCentral (L : Nat) (hodd : L%2=1) :
    (if true then 3*(2*(3*L))/2 else 0)%(3*6)=
      (if true then 3*6/2 else 0)%(3*6) := by
  simp only [if_true]
  have h : 3*(2*(3*L))/2=9*L := by omega
  rw [h]
  omega

theorem triple_base_is_prefix (i : Fin 9) (n : Fin 144) :
    physicalPrefix 6 (phase i) (by decide) true (by decide : 0<144)
      (letter i) (zeroPhysical 6 (by decide)) n.val=base i n := by
  have hzero : base i 0=zeroPhysical 6 (by decide) := Subtype.ext (chart i).1
  have hgen : ∀t (ht:t<144),physicalPrefix 6 (phase i) (by decide) true
      (by decide : 0<144) (letter i) (zeroPhysical 6 (by decide)) t=base i ⟨t,ht⟩ := by
    intro t
    induction t with
    | zero => intro _; exact hzero.symm
    | succ t ih =>
      intro ht
      rw [physicalPrefix,ih (by omega)]
      rw [show fmod 144 t (by decide)=⟨t,by omega⟩ from Fin.ext (Nat.mod_eq_of_lt (by omega)),(chart i).2.2.2]
      exact congrArg (base i) (Fin.ext (Nat.mod_eq_of_lt ht))
  exact hgen n.val n.isLt

def tripleRow (L j : Nat) (hL : 0<L) (i : Fin 9) (x : Fin L × Fin 144) :
    Physical (2*(3*L)) :=
  physicalPrefix (2*(3*L)) j (by omega) true (by decide : 0<144) (letter i)
    (tripleStart x.1) x.2.val

theorem tripleRow_projects (L j : Nat) (hL : 0<L) (hodd : L%2=1)
    (i : Fin 9) (hphase : j%6=phase i) (x : Fin L × Fin 144) :
    physicalProject (by decide : 0<6) (tripleRow L j hL i x)=base i x.2 := by
  unfold tripleRow
  rw [physicalPrefix_projects (show 6 ∣ 2*(3*L) from ⟨L,by omega⟩)
    (by omega) (by decide) (by decide : 0<144) j true true (tripleCentral L hodd),
    tripleStart_projects,hphase]
  exact triple_base_is_prefix i x.2

theorem tripleRow_injective (L j : Nat) (hL : 0<L) (hodd : L%2=1)
    (i : Fin 9) (hphase : j%6=phase i) : ∀x y,
    tripleRow L j hL i x=tripleRow L j hL i y → x=y := by
  rintro ⟨a,n⟩ ⟨b,k⟩ he
  have hp := congrArg (physicalProject (by decide : 0<6)) he
  rw [tripleRow_projects L j hL hodd i hphase,tripleRow_projects L j hL hodd i hphase] at hp
  have hn := (chart i).2.1 n k hp
  subst k
  have hs := QuaternionBRowChart.prefix_injective (3*L) j (by omega)
    (by decide : 0<144) (letter i) n.val _ _ he
  exact Prod.ext (tripleStart_injective a b hs) rfl

theorem tripleRow_surjective (L j : Nat) (hL : 0<L) (hodd : L%2=1)
    (i : Fin 9) (hphase : j%6=phase i) : ∀z,∃x,tripleRow L j hL i x=z := by
  intro z
  obtain ⟨n,hn⟩ := (chart i).2.2.1 (physicalProject (by decide : 0<6) z)
  obtain ⟨x,hx⟩ := QuaternionBRowChart.prefix_surjective (3*L) j (by omega)
    (by decide : 0<144) (letter i) n.val z
  have hp : physicalProject (by decide : 0<6) x=zeroPhysical 6 (by decide) := by
    apply QuaternionBRowChart.prefix_injective 3 (phase i) (by decide)
      (by decide : 0<144) (letter i) n.val
    have he := congrArg (physicalProject (by decide : 0<6)) hx
    rw [physicalPrefix_projects (show 6 ∣ 2*(3*L) from ⟨L,by omega⟩)
      (by omega) (by decide) (by decide : 0<144) j true true (tripleCentral L hodd),hphase] at he
    exact he.trans hn.symm |>.trans (triple_base_is_prefix i n).symm
  obtain ⟨a,ha⟩ := tripleStart_of_project_zero x hp
  exact ⟨(a,n),(congrArg (fun x => physicalPrefix (2*(3*L)) j (by omega) true
    (by decide : 0<144) (letter i) x n.val) ha).trans hx⟩

theorem tripleStart_as_shift {L : Nat} (hL : 0<L) (a : Fin L) :
    tripleStart a=shift3 (2*(3*L)) (by omega) (6*a.val)
      (zeroPhysical (2*(3*L)) (by omega)) := by
  apply Subtype.ext
  change (0,18*a.val,false)=(0,(0+3*(6*a.val))%(3*(2*(3*L))),false)
  have hb : 18*a.val<18*L := by have := a.isLt; omega
  simp only [Nat.zero_add,show 3*(6*a.val)=18*a.val by omega,
    show 3*(2*(3*L))=18*L by omega,Nat.mod_eq_of_lt hb]

theorem triple_return (L j u : Nat) (hL : 0<L) (i : Fin 9)
    (hreturn : (word i).foldl (step (2*(3*L)) j true) origin=(0,(18*u)%(18*L),false))
    (a : Fin L) :
    physicalPrefix (2*(3*L)) j (by omega) true (by decide : 0<144) (letter i)
      (tripleStart a) 144=tripleStart (addMod L hL a u) := by
  rw [tripleStart_as_shift hL,QuaternionBRowChart.physicalPrefix_shift3]
  have hzero : (physicalPrefix (2*(3*L)) j (by omega) true (by decide : 0<144)
      (letter i) (zeroPhysical (2*(3*L)) (by omega)) 144).val=(0,(18*u)%(18*L),false) := by
    rw [physicalPrefix_eq_word_fold]
    exact hreturn
  apply Subtype.ext
  change rawShift3 (2*(3*L)) (6*a.val) _=(0,18*((a.val+u)%L),false)
  rw [hzero]
  unfold rawShift3
  simp only
  apply congrArg (fun h : Nat => (0,h,false))
  change ((18*u)%(18*L)+3*(6*a.val))%(3*(2*(3*L)))=18*((a.val+u)%L)
  rw [show 3*(6*a.val)=18*a.val by omega,show 3*(2*(3*L))=18*L by omega,Nat.mod_add_mod]
  rw [←Nat.mul_add,Nat.mul_mod_mul_left,Nat.add_comm u a.val]

def liftedCycle (L j u : Nat) (hL : 0<L) (i : Fin 9) (k : Fin (L*144)) :
    Physical (2*(3*L)) :=
  tripleRow L j hL i (orbit L u hL ⟨k.val/144,by have := k.isLt; omega⟩,
    fmod 144 k.val (by decide))

theorem triple_base_lifted_path (L j u : Nat) (hL : 0<L) (hodd : L%2=1)
    (i : Fin 9) (hphase : j%6=phase i) (hc : Nat.Coprime L u)
    (hreturn : (word i).foldl (step (2*(3*L)) j true) origin=(0,(18*u)%(18*L),false)) :
    ∃p : Fin (L*144) → Physical (2*(3*L)),
      (∀a b,p a=p b → a=b) ∧ (∀z,∃a,p a=z) ∧
      (∀(a : Fin (L*144)) (ha:a.val+1<L*144),
        physicalStep (2*(3*L)) j (by omega) true (p a)
          (letter i (fmod 144 a.val (by decide)))=p ⟨a.val+1,ha⟩) := by
  refine ⟨liftedCycle L j u hL i,?_,?_,?_⟩
  · intro a b he
    have hh := tripleRow_injective L j hL hodd i hphase _ _ he
    have hq := orbit_injective hL hc _ _ (congrArg Prod.fst hh)
    have hr := congrArg (fun x : Fin L × Fin 144 => x.2.val) hh
    have hqv := congrArg Fin.val hq
    apply Fin.ext
    change a.val/144=b.val/144 at hqv
    change a.val%144=b.val%144 at hr
    omega
  · intro z
    obtain ⟨⟨a,n⟩,ha⟩ := tripleRow_surjective L j hL hodd i hphase z
    obtain ⟨t,ht⟩ := orbit_surjective hL hc a
    let k : Fin (L*144) := ⟨t.val*144+n.val,by have := t.isLt; have := n.isLt; omega⟩
    refine ⟨k,?_⟩
    have hdiv : k.val/144=t.val := by dsimp [k]; omega
    have hmod : k.val%144=n.val := by dsimp [k]; omega
    change tripleRow L j hL i (_,_) = z
    have heq : (⟨k.val/144,by have := k.isLt; omega⟩ : Fin L)=t := Fin.ext hdiv
    rw [heq,ht]
    have hn : fmod 144 k.val (by decide)=n := Fin.ext hmod
    rw [hn]
    exact ha
  · intro a ha
    by_cases hb : a.val%144+1<144
    · have hdiv : (a.val+1)/144=a.val/144 := by omega
      have hmod : (a.val+1)%144=a.val%144+1 := by omega
      change physicalStep _ _ _ _ (physicalPrefix _ _ _ _ _ _ _ (a.val%144)) _ = _
      rw [show fmod 144 a.val (by decide)=fmod 144 (a.val%144) (by decide) from
        Fin.ext (Nat.mod_mod a.val 144).symm]
      change physicalPrefix (2*(3*L)) j (by omega) true (by decide : 0<144) (letter i) _ (a.val%144+1)=_
      unfold liftedCycle tripleRow
      congr 2
      · apply congrArg (orbit L u hL)
        apply Fin.ext
        exact hdiv.symm
      · exact hmod.symm
    · have hlast : a.val%144=143 := by have := Nat.mod_lt a.val (by decide : 0<144); omega
      have hdiv : (a.val+1)/144=a.val/144+1 := by omega
      have hmod : (a.val+1)%144=0 := by omega
      have hnext : a.val/144+1<L := by omega
      change physicalStep _ _ _ _ (physicalPrefix _ _ _ _ _ _ _ (a.val%144)) _ = _
      rw [show fmod 144 a.val (by decide)=fmod 144 (a.val%144) (by decide) from
        Fin.ext (Nat.mod_mod a.val 144).symm]
      change physicalPrefix (2*(3*L)) j (by omega) true (by decide : 0<144) (letter i) _ (a.val%144+1)=_
      rw [show a.val%144+1=144 by omega,triple_return L j u hL i hreturn]
      unfold liftedCycle tripleRow
      rw [show fmod 144 (a.val+1) (by decide)=0 from Fin.ext hmod]
      change tripleStart (addMod L hL (orbit L u hL _) u)=tripleStart (orbit L u hL _)
      rw [←orbit_successor]
      apply congrArg (fun t => tripleStart (orbit L u hL t))
      apply Fin.ext
      change (a.val/144+1)%L=(a.val+1)/144
      rw [Nat.mod_eq_of_lt hnext,hdiv]

#print axioms triple_base_lifted_path
end GillibertFairTraversal.QuaternionTripleBase
