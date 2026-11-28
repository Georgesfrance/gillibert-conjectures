import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Tactic.Group
import Lean.Elab.Tactic.Omega

namespace GillibertGeodesicDeletion
open SimpleGraph

private theorem same_first_vertex_of_two_edge_paths_of_girth_ge_five
    {V : Type*} (G : SimpleGraph V) (hg : 5 ≤ G.girth)
    {u z a b : V} (huz : u≠z)
    (hua : G.Adj u a) (haz : G.Adj a z)
    (hub : G.Adj u b) (hbz : G.Adj b z) : a=b := by
  let p := haz.toWalk.cons hua
  let q := hbz.toWalk.cons hub
  have hp : p.IsPath := by simp [p,Walk.cons_isPath_iff,hua.ne,haz.ne,huz]
  have hq : q.IsPath := by simp [q,Walk.cons_isPath_iff,hub.ne,hbz.ne,huz]
  have he : p=q := by
    by_contra hne
    obtain ⟨w,_,_,c,hc,hcl⟩ := hp.exists_isCycle_length_le_add_of_ne hq hne
    have hgc := G.girth_le_length hc
    simp only [p,q,Walk.length_cons,Walk.length_nil] at hcl
    omega
  have hh := congrArg (fun w => w.getVert 1) he
  exact hh

private theorem inv_eq_self_from_square {H : Type*} [Group H] (a : H)
    (ha : a*a=1) : a⁻¹=a := by
  calc
    a⁻¹=a⁻¹*1 := by simp
    _=a⁻¹*(a*a) := by rw [ha]
    _=a := by group

/-- A proposed fourth power yields two actual distinct length-two
routes in the true graph, contradicting its ordinary girth. -/
theorem oriented_generator_girth_forbids_factor_fourth_power
    {H : Type*} [Group H] (G : SimpleGraph H) (hg : 5 ≤ G.girth)
    (f : H) (hf : f*f≠1)
    (hF : ∀ u,G.Adj u (u*f)) (hFi : ∀ u,G.Adj u (u*f⁻¹)) :
    (f*f)*(f*f)≠1 := by
  intro h4
  have hsq := inv_eq_self_from_square (f*f) h4
  have he : f⁻¹*f⁻¹=f*f := by simpa only [mul_inv_rev] using hsq
  have h1 : G.Adj 1 f := by simpa only [one_mul] using hF 1
  have h2 : G.Adj f (f*f) := hF f
  have h3 : G.Adj 1 f⁻¹ := by simpa only [one_mul] using hFi 1
  have h4' : G.Adj f⁻¹ (f*f) := by rw [← he]; exact hFi f⁻¹
  have hff := same_first_vertex_of_two_edge_paths_of_girth_ge_five G hg hf.symm h1 h2 h3 h4'
  have hh := congrArg (fun z => z*f) hff
  exact hf (by simpa only [inv_mul_cancel] using hh)

/-- The alternating square also supplies two actual length-two routes.
No abstract group relation is mistaken for an assumed graph cycle. -/
theorem oriented_generator_girth_forbids_mixed_square
    {H : Type*} [Group H] (G : SimpleGraph H) (hg : 5 ≤ G.girth)
    (f m : H) (hm : m*m=1) (hf : f*f≠1)
    (hF : ∀ u,G.Adj u (u*f)) (hFi : ∀ u,G.Adj u (u*f⁻¹))
    (hM : ∀ u,G.Adj u (u*m)) : (f*m)*(f*m)≠1 := by
  intro h4
  have hmi := inv_eq_self_from_square m hm
  have hfm : f≠m := by intro he; exact hf (by rw [he,hm])
  have huz : (1 : H)≠f*m := by
    intro he
    have hh := congrArg (fun z => z*m) he.symm
    have hfe : f=m := by simpa only [mul_assoc,hm,mul_one,one_mul] using hh
    exact hfm hfe
  have hsq := inv_eq_self_from_square (f*m) h4
  have he : m*f⁻¹=f*m := by simpa only [mul_inv_rev,hmi] using hsq
  have h1 : G.Adj 1 f := by simpa only [one_mul] using hF 1
  have h2 : G.Adj f (f*m) := hM f
  have h3 : G.Adj 1 m := by simpa only [one_mul] using hM 1
  have h4' : G.Adj m (f*m) := by rw [← he]; exact hFi m
  exact hfm (same_first_vertex_of_two_edge_paths_of_girth_ge_five G hg huz h1 h2 h3 h4')

#print axioms oriented_generator_girth_forbids_factor_fourth_power
#print axioms oriented_generator_girth_forbids_mixed_square
end GillibertGeodesicDeletion
