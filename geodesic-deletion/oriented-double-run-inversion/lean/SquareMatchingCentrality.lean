import MinimumCyclePairSupply
namespace GillibertGeodesicDeletion
open SimpleGraph

/-- In the two-pair square-link configuration, the common neighbour
involution preserves every graph edge. The hypotheses expose exactly the
cycle-closure and mixed-pair facts supplied by the canonical matching. -/
theorem matching_involution_preserves_edges_of_square_links
    {V : Type*} (G:SimpleGraph V) (hg:G.girth=4)
    (f:V→V) (hf:∀x,G.Adj x (f x)) (hi:Function.Involutive f)
    (hclosed:∀{u}(c:G.Walk u u),c.IsCycle→c.length=G.girth→
      ∀x∈c.support,f x∈c.support)
    (hpairs:∀x y,G.Adj x y→y≠f x→MinimumCyclePair G x (f x) y) :
    ∀{x y},G.Adj x y→G.Adj (f x) (f y) := by
  classical
  intro x y hxy
  by_cases he:y=f x
  · simpa only [he,hi x] using (hf x).symm
  obtain ⟨q,hc,hlen⟩ := minimumCyclePair_supplies_path G x (f x) y (hf x) hxy
    (hpairs x y hxy he)
  have hql:q.length=2 := by simp only [Walk.length_concat,Walk.length_cons] at hlen; omega
  cases q with
  | nil => simp at hql
  | @cons a z y haz q =>
    cases q with
    | nil => simp at hql
    | @cons z t y hzt q =>
      cases q with
      | nil =>
        have hyc:y∈(((Walk.nil.cons hzt).cons haz).cons (hf x) |>.concat hxy.symm).support := by
          simp
        have hyfc := hclosed _ hc hlen y hyc
        simp only [Walk.support_concat,Walk.support_cons,Walk.support_nil,
          List.mem_append,List.mem_cons,List.not_mem_nil] at hyfc
        have hcases : f y=x ∨ f y=f x ∨ f y=z ∨ f y=y := by tauto
        rcases hcases with hfyx|hfya|hfyz|hfyy
        · have hh := congrArg f hfyx
          rw [hi y] at hh
          exact False.elim (he hh)
        · have hh: y=x := hi.injective hfya
          exact False.elim (hxy.ne hh.symm)
        · simpa only [hfyz] using haz
        · exact False.elim ((hf y).ne hfyy.symm)
      | cons h q => simp only [Walk.length_cons] at hql; omega

/-- The common matching involution is an actual graph automorphism. -/
def matching_involution_square_link_aut
    {V : Type*} (G:SimpleGraph V) (hg:G.girth=4)
    (f:V→V) (hf:∀x,G.Adj x (f x)) (hi:Function.Involutive f)
    (hclosed:∀{u}(c:G.Walk u u),c.IsCycle→c.length=G.girth→
      ∀x∈c.support,f x∈c.support)
    (hpairs:∀x y,G.Adj x y→y≠f x→MinimumCyclePair G x (f x) y) : G≃gG where
  toEquiv := { toFun:=f, invFun:=f, left_inv:=hi, right_inv:=hi }
  map_rel_iff' := by
    intro x y
    change G.Adj (f x) (f y) ↔ G.Adj x y
    have hm : ∀ {a b}, G.Adj a b → G.Adj (f a) (f b) :=
      matching_involution_preserves_edges_of_square_links G hg f hf hi hclosed hpairs
    constructor
    · intro h
      have hh:=hm h
      simpa only [hi x,hi y] using hh
    · exact hm
#print axioms matching_involution_square_link_aut
#print axioms matching_involution_preserves_edges_of_square_links
end GillibertGeodesicDeletion