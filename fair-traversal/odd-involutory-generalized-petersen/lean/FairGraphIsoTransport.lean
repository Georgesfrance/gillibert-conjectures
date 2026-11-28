import TruncationReduction

namespace GillibertFairTraversal
open SimpleGraph

theorem sym2_iso_map_cancel {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (e : Sym2 W) : (e.map φ.symm).map φ=e := by
  induction e using Sym2.ind with
  | _ u v =>
    change s(φ (φ.symm u),φ (φ.symm v))=s(u,v)
    simp

theorem sym2_iso_symm_map_cancel {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (e : Sym2 V) : (e.map φ).map φ.symm=e := by
  induction e using Sym2.ind with
  | _ u v =>
    change s(φ.symm (φ u),φ.symm (φ v))=s(u,v)
    simp

theorem mem_iso_mapped_walk_edges {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {a b : V} (p : G.Walk a b) (e : Sym2 W) :
    e ∈ (p.map φ.toHom).edges ↔ e.map φ.symm ∈ p.edges := by
  rw [Walk.edges_map]
  constructor
  · intro he
    obtain ⟨z,hz,hmap⟩ := List.mem_map.mp he
    have hback := congrArg (fun x : Sym2 W => x.map φ.symm) hmap
    change (z.map φ).map φ.symm=e.map φ.symm at hback
    rw [sym2_iso_symm_map_cancel φ z] at hback
    exact hback ▸ hz
  · intro he
    exact List.mem_map.mpr ⟨e.map φ.symm,he,sym2_iso_map_cancel φ e⟩

theorem iso_mapped_walk_filtered_count {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {a b : V} (p : G.Walk a b) (P : Sym2 W → Prop) [DecidablePred P] :
    ((p.map φ.toHom).edges.toFinset.filter P).card=
      (p.edges.toFinset.filter fun e => P (e.map φ)).card := by
  have hinj : Function.Injective (fun e : Sym2 V => e.map φ) := by
    intro e f he
    have hback := congrArg (fun z : Sym2 W => z.map φ.symm) he
    simpa only [sym2_iso_symm_map_cancel φ] using hback
  have himage : (p.map φ.toHom).edges.toFinset=
      p.edges.toFinset.image (fun e => e.map φ) := by
    ext e
    simp only [Walk.edges_map,List.mem_toFinset,List.mem_map,Finset.mem_image]
    constructor
    · rintro ⟨z,hz,hmap⟩
      refine ⟨z,hz,?_⟩
      change z.map φ=e at hmap
      exact hmap
    · rintro ⟨z,hz,hmap⟩
      refine ⟨z,hz,?_⟩
      change z.map φ=e
      exact hmap
  rw [himage,Finset.filter_image,
    Finset.card_image_of_injective _ hinj]

/-- Transport the complete indexed Fair family along an actual graph isomorphism. -/
theorem fair_of_graphIso {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (hG : Fair G) : Fair H := by
  classical
  obtain ⟨r,k,hr,hk,a,b,P,hP,hcover⟩ := hG
  refine ⟨r,k,hr,hk,(fun i => φ (a i)),(fun i => φ (b i)),
    (fun i => (P i).map φ.toHom),?_,?_⟩
  · intro i
    exact (hP i).map φ.toHom φ.bijective
  · intro e he
    have he₀ : e.map φ.symm ∈ G.edgeSet :=
      (φ.symm.mapEdgeSet ⟨e,he⟩).property
    have hfilters :
        (Finset.univ.filter fun i : Fin r => e ∈ ((P i).map φ.toHom).edges)=
        (Finset.univ.filter fun i : Fin r => e.map φ.symm ∈ (P i).edges) := by
      apply Finset.filter_congr
      intro i _
      exact mem_iso_mapped_walk_edges φ (P i) e
    rw [hfilters]
    exact hcover _ he₀

theorem fair_iff_of_graphIso {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : Fair G ↔ Fair H :=
  ⟨fair_of_graphIso φ,fair_of_graphIso φ.symm⟩

#print axioms fair_of_graphIso
#print axioms fair_iff_of_graphIso
#print axioms iso_mapped_walk_filtered_count
end GillibertFairTraversal
