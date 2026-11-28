import InvolutionMinimumPairRelation
import InvolutionHexagonCycleFromRelation
import RightGeneratorLeftTranslations
import SpecifiedEvenResidualBypass
import CycleFirstEdgeResidual

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- In the three-involution case the unused factor label gives the
SPECIFIED bypass endpoints u*g and (u*m)*g, not an arbitrary neighbour. -/
theorem specific_involution_hexagon_residual_bypass
    {H : Type*} [Group H] [Fintype H] [DecidableEq H]
    (G : SimpleGraph H) [DecidableRel G.Adj] (hgirth : G.girth=6)
    (hdeg : ∀ x, G.degree x=3)
    (m f g : H) (hm : m*m=1) (hf : f*f=1) (hg : g*g=1)
    (hmf : m≠f) (hfg : f≠g) (hgm : g≠m)
    (hstep : ∀ x s, s=m ∨ s=f ∨ s=g → G.Adj x (x*s))
    (hall : ∀ x y, G.Adj x y → y=x*m ∨ y=x*f ∨ y=x*g)
    (hcommon : ∀ x, MinimumCycleCommonNeighbour G x (x*m))
    (hnotfull : ∀ x, ¬ (∀ a b, G.Adj x a → G.Adj x b → a≠b → MinimumCyclePair G x a b))
    (hpairg : MinimumCyclePair G 1 m g)
    {u w : H} (hua : G.Adj u (u*m)) (q : G.Walk (u*m) w)
    (hp : (q.cons hua).length=G.dist u w) (hfirst : q.getVert 1=(u*m)*f) :
    ∃ hy : u*g∉(q.cons hua).support, ∃ hz : (u*m)*g∉(q.cons hua).support,
      (G.induce {s | s∉(q.cons hua).support}).Reachable ⟨u*g,hy⟩ ⟨(u*m)*g,hz⟩ := by
  classical
  have hstep' : ∀ x s, s=m ∨ s=g ∨ s=f → G.Adj x (x*s) := by
    intro x s hs
    exact hstep x s (by rcases hs with h | h | h <;> simp_all)
  have hall' : ∀ x y, G.Adj x y → y=x*m ∨ y=x*g ∨ y=x*f := by
    intro x y h
    rcases hall x y h with he | he | he <;> simp_all
  have hrel := minimum_involution_pair_supplies_hexagon_relation G hgirth m g f
    hm hg hf hgm.symm hfg.symm hmf.symm hstep' hall' hcommon hpairg
  obtain ⟨c,hc,hcl,hc1,hc2,_,_,hc5⟩ := involution_hexagon_relation_supplies_actual_cycle
    G (by omega) m g hm hg hgm.symm
    (fun x => hstep x m (Or.inl rfl))
    (fun x => hstep x g (Or.inr (Or.inr rfl))) hrel
  let S : Set H := {m,f,g}
  have hSteps : ∀ x s, s∈S → G.Adj x (x*s) := by
    intro x s hs
    exact hstep x s hs
  have hAll : ∀ x y, G.Adj x y → ∃ s∈S, y=x*s := by
    intro x y h
    rcases hall x y h with he | he | he
    · exact ⟨m,by simp [S],he⟩
    · exact ⟨f,by simp [S],he⟩
    · exact ⟨g,by simp [S],he⟩
  let φ := rightGeneratorLeftTranslationIso G S hSteps hAll u
  have hφ1 : φ 1=u := by simp [φ]
  let C : G.Walk u u := (c.map φ.toHom).copy hφ1 hφ1
  have hC : C.IsCycle := by simpa [C] using hc.map φ.injective
  have hCl : C.length=6 := by simpa [C] using hcl
  have hcoords (i : ℕ) : C.getVert i=φ (c.getVert i) :=
    (Walk.getVert_copy (c.map φ.toHom) i hφ1 hφ1).trans (Walk.getVert_map φ.toHom c i)
  have hC1 : C.getVert 1=u*m := by rw [hcoords,hc1]; rfl
  have hC2 : C.getVert 2=(u*m)*g := by rw [hcoords,hc2]; exact (mul_assoc u m g).symm
  have hC5 : C.getVert 5=u*g := by rw [hcoords,hc5]; rfl
  obtain ⟨a,b,hub,hub',T,hab,hEq⟩ := even_cycle_two_arc_decomposition C hC
  have ha : a=u*m := by
    have he : C.getVert 1=a := by rw [hEq]; simp [Walk.concat_eq_append]
    exact he.symm.trans hC1
  have hb : b=u*g := by
    have he : C.penultimate=b := by rw [hEq]; exact Walk.penultimate_concat (T.cons hub) hub'.symm
    change C.getVert (C.length-1)=b at he
    have he' : C.getVert 5=b := by simpa only [hCl] using he
    exact he'.symm.trans hC5
  cases T with
  | nil => have hh := congrArg Walk.length hEq; simp only [Walk.length_concat,Walk.length_cons,Walk.length_nil] at hh; omega
  | @cons a z b haz R =>
    subst a
    subst b
    have hzcoord : z=(u*m)*g := by
      have he : C.getVert 2=z := by rw [hEq]; simp [Walk.concat_eq_append]
      exact he.symm.trans hC2
    subst z
    have hCycle : (((R.cons haz).cons hub).concat hub'.symm).IsCycle := hEq ▸ hC
    obtain ⟨hRev,hRevlen⟩ := cycle_first_edge_reversed_residual hub haz hub' R hCycle
    have hzfirst : (u*m)*g ≠ q.getVert 1 := by
      rw [hfirst]
      intro he
      exact hfg (mul_left_cancel he).symm
    have hlen : (((R.reverse.cons hub').cons hub.symm).concat haz.symm).length=2*3 := by
      rw [hRevlen,← hEq,hCl]
    exact specified_minimum_even_cycle_residual_bypass G (hdeg (u*m)) 3 (by omega)
      (by omega) (hnotfull (u*m)) hua q hp hub' R.reverse haz hzfirst hRev hlen

#print axioms specific_involution_hexagon_residual_bypass
end GillibertGeodesicDeletion
