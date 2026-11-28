import FairOddGPCRTActions
import AutEdgeAction

/-! SOURCE ONLY, not compiled. Actual two edge classes of the CRT graph.
No Hamiltonian path, coprimality, orbit profile, or transitivity is assumed.
The representation of rim edges uses one map on Bool × Coord, avoiding
an artificial split into two separately counted images. -/
namespace GillibertFairTraversal.OddGPCRT
open SimpleGraph
noncomputable section

variable (r s : ℕ) [NeZero r] [NeZero s]

def spokeEdge (z : Coord r s) : (graph r s).edgeSet :=
  ⟨s((false,z),(true,z)),spoke_adj r s z.1 z.2⟩

def layerEdge (hr : 3 ≤ r) (x : Vertex r s) : (graph r s).edgeSet :=
  ⟨s(x,(x.1,step x.1 x.2)),forward_adj r s hr x.1 x.2⟩

def spokes : Finset (graph r s).edgeSet :=
  Finset.univ.image (spokeEdge r s)

omit [NeZero r] [NeZero s] in
theorem spokeEdge_injective : Function.Injective (spokeEdge r s) := by
  intro x y hxy
  have h := congrArg (fun e : (graph r s).edgeSet => e.val.map Prod.snd) hxy
  change s(x,x)=s(y,y) at h
  rcases Sym2.eq_iff.mp h with h | h <;> exact h.1

theorem spokes_card : (spokes r s).card=r*s := by
  rw [spokes,Finset.card_image_of_injective _ (spokeEdge_injective r s)]
  simp [Coord,ZMod.card]

theorem spokes_nonempty : (spokes r s).Nonempty := by
  exact ⟨spokeEdge r s 0,Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩⟩

omit [NeZero r] [NeZero s] in
theorem edge_classification (hr : 3 ≤ r) (e : (graph r s).edgeSet) :
    (∃ z,e=spokeEdge r s z) ∨ (∃ x,e=layerEdge r s hr x) := by
  rcases e with ⟨e,he⟩
  induction e using Sym2.ind with
  | _ x y =>
    rcases x with ⟨b,x⟩
    rcases y with ⟨c,y⟩
    rcases he.2 with ⟨hbc,hstep⟩ | ⟨hbc,hxy⟩
    · change b=c at hbc
      change y=step b x ∨ x=step b y at hstep
      subst c
      rcases hstep with h | h
      · subst y
        exact Or.inr ⟨(b,x),rfl⟩
      · subst x
        exact Or.inr ⟨(b,y),Subtype.ext Sym2.eq_swap⟩
    · change x=y at hxy
      subst y
      cases b <;> cases c
      · exact (hbc rfl).elim
      · exact Or.inl ⟨x,rfl⟩
      · exact Or.inl ⟨x,Subtype.ext Sym2.eq_swap⟩
      · exact (hbc rfl).elim

theorem mk_mem_spokes_iff (x y : Vertex r s) (hxy : (graph r s).Adj x y) :
    (⟨s(x,y),hxy⟩ : (graph r s).edgeSet) ∈ spokes r s ↔ x.1≠y.1 := by
  constructor
  · intro he
    obtain ⟨z,_,hz⟩ := Finset.mem_image.mp he
    have hh := congrArg Subtype.val hz
    change s((false,z),(true,z))=s(x,y) at hh
    rcases Sym2.eq_iff.mp hh with h | h
    · have hx := congrArg Prod.fst h.1
      have hy := congrArg Prod.fst h.2
      simpa only [← hx,← hy] using Bool.false_ne_true
    · have hx := congrArg Prod.fst h.2
      have hy := congrArg Prod.fst h.1
      simpa only [← hx,← hy] using (by decide : true ≠ false)
  · intro hbc
    have hc : x.2=y.2 := by
      rcases hxy.2 with h | h
      · exact (hbc h.1).elim
      · exact h.2
    rcases x with ⟨b,x⟩
    rcases y with ⟨c,y⟩
    change x=y at hc
    subst y
    cases b <;> cases c
    · exact (hbc rfl).elim
    · exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩
    · exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,Subtype.ext Sym2.eq_swap⟩
    · exact (hbc rfl).elim

theorem spokes_eq_filter :
    spokes r s=Finset.univ.filter
      (fun e : (graph r s).edgeSet => e.val.map Prod.fst=s(false,true)) := by
  ext e
  rcases e with ⟨e,he⟩
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    have hxy : (graph r s).Adj x y := he
    change (⟨s(x,y),hxy⟩ : (graph r s).edgeSet) ∈ spokes r s ↔
      (s(x,y) : Sym2 (Vertex r s)).map Prod.fst=s(false,true)
    rw [mk_mem_spokes_iff r s x y hxy]
    simp only [Sym2.map_mk]
    cases hx : x.1 <;> cases hy : y.1 <;> simp_all
theorem layerEdge_not_spoke (hr : 3 ≤ r) (x : Vertex r s) :
    layerEdge r s hr x ∉ spokes r s := by
  rw [layerEdge,mk_mem_spokes_iff]
  simp

omit [NeZero r] in
theorem two_ne_zero (hr : 3 ≤ r) : (1 : ZMod r)+1 ≠ 0 := by
  intro h
  have h' : (2 : ZMod r)=0 := by simpa only [one_add_one_eq_two] using h
  have hv := congrArg ZMod.val h'
  simp only [ZMod.val_ofNat,ZMod.val_zero] at hv
  rw [Nat.mod_eq_of_lt (by omega)] at hv
  omega

omit [NeZero r] [NeZero s] in
theorem step_fst (b : Bool) (z : Coord r s) : (step b z).1=z.1+1 := by
  cases b <;> rfl

omit [NeZero r] [NeZero s] in
theorem layerEdge_injective (hr : 3 ≤ r) : Function.Injective (layerEdge r s hr) := by
  intro x y hxy
  have h := congrArg Subtype.val hxy
  change s(x,(x.1,step x.1 x.2))=s(y,(y.1,step y.1 y.2)) at h
  rcases Sym2.eq_iff.mp h with h | h
  · exact h.1
  · have h1 := congrArg (fun v : Vertex r s => v.2.1) h.1
    have h2 := congrArg (fun v : Vertex r s => v.2.1) h.2
    change x.2.1=(step y.1 y.2).1 at h1
    change (step x.1 x.2).1=y.2.1 at h2
    rw [step_fst] at h1 h2
    have hz : (1 : ZMod r)+1=0 := by
      apply add_left_cancel (a := x.2.1)
      calc x.2.1+(1+1) = (x.2.1+1)+1 := by abel
           _ = y.2.1+1 := by rw [h2]
           _ = x.2.1 := h1.symm
           _ = x.2.1+0 := (add_zero _).symm
    exact (two_ne_zero r hr hz).elim

theorem cycles_class_image (hr : 3 ≤ r) :
    (spokes r s)ᶜ=Finset.univ.image (layerEdge r s hr) := by
  ext e
  simp only [Finset.mem_compl,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · intro he
    rcases edge_classification r s hr e with ⟨z,rfl⟩ | ⟨x,rfl⟩
    · exact (he (Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩)).elim
    · exact ⟨x,rfl⟩
  · rintro ⟨x,rfl⟩
    exact layerEdge_not_spoke r s hr x

theorem cycles_card (hr : 3 ≤ r) : (spokes r s)ᶜ.card=2*r*s := by
  rw [cycles_class_image r s hr,
    Finset.card_image_of_injective _ (layerEdge_injective r s hr)]
  simp [Vertex,Coord,ZMod.card,Nat.mul_assoc]

theorem spokes_stable (φ : layerAut r s) (e : (graph r s).edgeSet) :
    φ.val.mapEdgeSet e ∈ spokes r s ↔ e ∈ spokes r s := by
  rcases e with ⟨e,he⟩
  induction e using Sym2.ind with
  | _ x y =>
    change (graph r s).Adj x y at he
    have hmap : φ.val.mapEdgeSet ⟨s(x,y),he⟩=
        ⟨s(φ.val x,φ.val y),φ.val.toHom.map_adj he⟩ := Subtype.ext rfl
    rw [hmap]
    rw [mk_mem_spokes_iff,mk_mem_spokes_iff]
    exact not_congr (φ.property x y)

theorem cycles_stable (φ : layerAut r s) (e : (graph r s).edgeSet) :
    φ.val.mapEdgeSet e ∈ (spokes r s)ᶜ ↔ e ∈ (spokes r s)ᶜ := by
  simp only [Finset.mem_compl]
  exact not_congr (spokes_stable r s φ e)

omit [NeZero r] [NeZero s] in
theorem shift_spokeEdge (z x : Coord r s) :
    (shift r s z).mapEdgeSet (spokeEdge r s x)=spokeEdge r s (x+z) := by
  apply Subtype.ext
  rfl

omit [NeZero r] [NeZero s] in
theorem shift_layerEdge (hr : 3 ≤ r) (z : Coord r s) (x : Vertex r s) :
    (shift r s z).mapEdgeSet (layerEdge r s hr x)=
      layerEdge r s hr (x.1,x.2+z) := by
  apply Subtype.ext
  have hstep : step x.1 x.2+z=step x.1 (x.2+z) := by
    cases x.1 <;> apply Prod.ext <;> simp [step] <;> abel
  change s((x.1,x.2+z),(x.1,step x.1 x.2+z))=
    s((x.1,x.2+z),(x.1,step x.1 (x.2+z)))
  rw [hstep]

omit [NeZero r] [NeZero s] in
theorem swapReflect_layerEdge_zero (hr : 3 ≤ r) :
    (swapReflect r s).mapEdgeSet (layerEdge r s hr (false,0))=
      layerEdge r s hr (true,0) := by
  apply Subtype.ext
  change s(swapReflect r s (false,0),swapReflect r s (false,step false 0))=
    s((true,0),(true,step true 0))
  simp [swapReflect_apply,step]

theorem spokes_transitive (x y : (graph r s).edgeSet)
    (hx : x ∈ spokes r s) (hy : y ∈ spokes r s) :
    ∃ φ : layerAut r s,φ.val.mapEdgeSet x=y := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
  refine ⟨⟨shift r s (j-i),shift_mem_layerAut r s _⟩,?_⟩
  rw [shift_spokeEdge,show i+(j-i)=j by abel]

@[instance_reducible] def layerEdgeAction : MulAction (layerAut r s) (graph r s).edgeSet :=
  autEdgeAction (graph r s) (layerAut r s).subtype

theorem cycle_edge_reachable_from_outer_zero (hr : 3 ≤ r)
    (e : (graph r s).edgeSet) (he : e ∈ (spokes r s)ᶜ) :
    ∃ φ : layerAut r s,
      φ.val.mapEdgeSet (layerEdge r s hr (false,0))=e := by
  rw [cycles_class_image r s hr] at he
  obtain ⟨⟨b,z⟩,_,rfl⟩ := Finset.mem_image.mp he
  cases b
  · refine ⟨⟨shift r s z,shift_mem_layerAut r s z⟩,?_⟩
    simpa only [zero_add] using shift_layerEdge r s hr z (false,0)
  · let _ := layerEdgeAction r s
    let φ : layerAut r s := ⟨shift r s z,shift_mem_layerAut r s z⟩
    let ψ : layerAut r s := ⟨swapReflect r s,swapReflect_mem_layerAut r s⟩
    refine ⟨φ*ψ,?_⟩
    change (φ*ψ) • layerEdge r s hr (false,0)=layerEdge r s hr (true,z)
    rw [mul_smul]
    change (shift r s z).mapEdgeSet
      ((swapReflect r s).mapEdgeSet (layerEdge r s hr (false,0)))=_
    rw [swapReflect_layerEdge_zero,shift_layerEdge]
    simp only [zero_add]

theorem cycles_transitive (hr : 3 ≤ r) (x y : (graph r s).edgeSet)
    (hx : x ∈ (spokes r s)ᶜ) (hy : y ∈ (spokes r s)ᶜ) :
    ∃ φ : layerAut r s,φ.val.mapEdgeSet x=y := by
  let _ := layerEdgeAction r s
  obtain ⟨φ,hφ⟩ := cycle_edge_reachable_from_outer_zero r s hr x hx
  obtain ⟨ψ,hψ⟩ := cycle_edge_reachable_from_outer_zero r s hr y hy
  change φ • layerEdge r s hr (false,0)=x at hφ
  change ψ • layerEdge r s hr (false,0)=y at hψ
  refine ⟨ψ*φ⁻¹,?_⟩
  change (ψ*φ⁻¹) • x=y
  rw [mul_smul,← hφ,inv_smul_smul,hψ]

#print axioms spokes_card
#print axioms cycles_card
#print axioms spokes_stable
#print axioms spokes_transitive
#print axioms cycles_transitive

end
end GillibertFairTraversal.OddGPCRT
