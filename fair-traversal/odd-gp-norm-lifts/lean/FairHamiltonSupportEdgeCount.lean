import Mathlib

/-! SOURCE ONLY. A count on the actual edges of a Hamilton walk,
derived from its supplied vertex-support identity. No incidence count
or edge enumeration is assumed. No Lean process launched for this file. -/

namespace GillibertFairTraversal
open SimpleGraph

private def supportStepEdge {W : Type*} {N : ℕ}
    (f : Fin N → W) (i : Fin (N-1)) : Sym2 W :=
  s(f ⟨i.val,by omega⟩,f ⟨i.val+1,by omega⟩)

/-- Count a predicate on actual Hamilton-path edges using the consecutive
indices of its vertex support. The map f need not be supplied as an
equivalence: injectivity is derived from the true Hamiltonian walk. -/
theorem filtered_edge_count_of_hamiltonian_support
    {W : Type*} [DecidableEq W] {G : SimpleGraph W} {a b : W}
    (p : G.Walk a b) (hp : p.IsHamiltonian) {N : ℕ} (f : Fin N → W)
    (hsupport : p.support = List.ofFn f)
    (P : Sym2 W → Prop) [DecidablePred P] :
    (p.edges.toFinset.filter P).card =
      (Finset.univ.filter fun j : Fin (N-1) =>
        P s(f ⟨j.val,by omega⟩,f ⟨j.val+1,by omega⟩)).card := by
  have hlen : p.support.length=N := by
    rw [hsupport,List.length_ofFn]
  have hlength : p.length+1=N := by
    have h := Walk.length_support p
    omega
  have hnod : (List.ofFn f).Nodup := by
    rw [← hsupport]
    exact hp.isPath.support_nodup
  have hf : Function.Injective f := List.nodup_ofFn.mp hnod
  have hget (i : Fin N) : p.getVert i.val=f i := by
    rw [Walk.getVert_eq_support_getElem p (by omega)]
    simp only [hsupport,List.getElem_ofFn]
  have hinj : Function.Injective (supportStepEdge f) := by
    intro i j he
    change s(f ⟨i.val,by omega⟩,f ⟨i.val+1,by omega⟩)=
      s(f ⟨j.val,by omega⟩,f ⟨j.val+1,by omega⟩) at he
    rcases Sym2.eq_iff.mp he with ⟨hfirst,_⟩ | ⟨hcross,hcross'⟩
    · apply Fin.ext
      exact congrArg (fun z : Fin N => z.val) (hf hfirst)
    · have h1 := congrArg Fin.val (hf hcross)
      have h2 := congrArg Fin.val (hf hcross')
      change i.val=j.val+1 at h1
      change i.val+1=j.val at h2
      omega
  have hedges : p.edges.toFinset=Finset.univ.image (supportStepEdge f) := by
    ext z
    refine Sym2.ind (fun x y => ?_) z
    simp only [List.mem_toFinset,Finset.mem_image,Finset.mem_univ,true_and]
    rw [Walk.mk_mem_edges_iff_exists]
    constructor
    · rintro ⟨i,hi,he⟩
      refine ⟨⟨i,by omega⟩,?_⟩
      change s(f ⟨i,by omega⟩,f ⟨i+1,by omega⟩)=s(x,y)
      simpa only [hget ⟨i,by omega⟩,hget ⟨i+1,by omega⟩] using he
    · rintro ⟨i,he⟩
      refine ⟨i.val,by omega,?_⟩
      change s(f ⟨i.val,by omega⟩,f ⟨i.val+1,by omega⟩)=s(x,y) at he
      simpa only [hget ⟨i.val,by omega⟩,hget ⟨i.val+1,by omega⟩] using he
  rw [hedges,Finset.filter_image,Finset.card_image_of_injective _ hinj]
  rfl

#print axioms filtered_edge_count_of_hamiltonian_support

end GillibertFairTraversal
