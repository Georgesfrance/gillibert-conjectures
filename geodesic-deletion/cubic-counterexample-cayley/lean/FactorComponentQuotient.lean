import ConnectedFibreDeletion

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- The simple quotient obtained by collapsing each component of F. -/
def factorComponentQuotient {V : Type*} (G F : SimpleGraph V) :
    SimpleGraph F.ConnectedComponent where
  Adj A B := A ≠ B ∧ ∃ u v, F.connectedComponentMk u = A ∧
    F.connectedComponentMk v = B ∧ G.Adj u v
  symm := ⟨by
    rintro A B ⟨hne,u,v,hu,hv,huv⟩
    exact ⟨hne.symm,v,u,hv,hu,huv.symm⟩⟩
  loopless := ⟨by intro A h; exact h.1 rfl⟩

theorem factorComponentQuotient_connected
    {V : Type*} (G F : SimpleGraph V) (hG : G.Connected) :
    (factorComponentQuotient G F).Connected := by
  have lift : ∀ {x y : V} (p : G.Walk x y),
      (factorComponentQuotient G F).Reachable
        (F.connectedComponentMk x) (F.connectedComponentMk y) := by
    intro x y p
    induction p with
    | nil => exact .refl _
    | @cons x y z hxy p ih =>
      by_cases he : F.connectedComponentMk x = F.connectedComponentMk y
      · rw [he]
        exact ih
      · have hh : (factorComponentQuotient G F).Adj
            (F.connectedComponentMk x) (F.connectedComponentMk y) :=
          ⟨he,x,y,rfl,rfl,hxy⟩
        exact hh.reachable.trans ih
  obtain ⟨u⟩ := hG.nonempty
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨F.connectedComponentMk u,?_⟩
  intro A
  refine A.ind ?_
  intro v
  obtain ⟨p⟩ := hG.preconnected u v
  exact lift p

theorem factorComponentQuotient_fibres_connected
    {V : Type*} (G F : SimpleGraph V) (hFG : F ≤ G) :
    ∀ A : F.ConnectedComponent,
      (G.induce {x | F.connectedComponentMk x = A}).Connected := by
  intro A
  have hc : (F.induce {x | F.connectedComponentMk x = A}).Connected := A.connected_toSimpleGraph
  let f : F.induce {x | F.connectedComponentMk x = A} →g
      G.induce {x | F.connectedComponentMk x = A} :=
    { toFun := id, map_rel' := by intro x y h; exact hFG h }
  exact hc.map f (fun x => ⟨x,rfl⟩)

/-- Compatible graph automorphisms induce actual quotient automorphisms. -/
def factorComponentQuotientIso
    {V : Type*} (G F : SimpleGraph V) (φ : G ≃g G) (ψ : F ≃g F)
    (hψ : ∀ x, ψ x = φ x) : factorComponentQuotient G F ≃g factorComponentQuotient G F := by
  let e := ψ.connectedComponentEquiv
  have forward (θ : G ≃g G) (η : F ≃g F) (hη : ∀ x, η x = θ x)
      {A B : F.ConnectedComponent} (hab : (factorComponentQuotient G F).Adj A B) :
      (factorComponentQuotient G F).Adj (η.connectedComponentEquiv A) (η.connectedComponentEquiv B) := by
    obtain ⟨hne,u,v,hu,hv,huv⟩ := hab
    refine ⟨η.connectedComponentEquiv.injective.ne hne,θ u,θ v,?_,?_,θ.toHom.map_adj huv⟩
    · have hh : η.connectedComponentEquiv (F.connectedComponentMk u) = F.connectedComponentMk (θ u) := by
        change F.connectedComponentMk (η u) = F.connectedComponentMk (θ u)
        rw [hη u]
      exact hh.symm.trans (congrArg η.connectedComponentEquiv hu)
    · have hh : η.connectedComponentEquiv (F.connectedComponentMk v) = F.connectedComponentMk (θ v) := by
        change F.connectedComponentMk (η v) = F.connectedComponentMk (θ v)
        rw [hη v]
      exact hh.symm.trans (congrArg η.connectedComponentEquiv hv)
  have hψinv : ∀ x, ψ.symm x = φ.symm x := by
    intro x
    have hh : ψ (φ.symm x) = x := by simpa using hψ (φ.symm x)
    apply ψ.injective
    simpa using hh.symm
  refine { toEquiv := e, map_rel_iff' := ?_ }
  intro A B
  constructor
  · intro h
    have hh := forward φ.symm ψ.symm hψinv h
    change (factorComponentQuotient G F).Adj (e.symm (e A)) (e.symm (e B)) at hh
    simpa using hh
  · exact forward φ ψ hψ

theorem factorComponentQuotient_vertex_transitive
    {V : Type*} (G F : SimpleGraph V)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y)
    (hinv : ∀ (φ : G ≃g G) x y, F.Adj (φ x) (φ y) ↔ F.Adj x y) :
    ∀ A B, ∃ χ : factorComponentQuotient G F ≃g factorComponentQuotient G F, χ A = B := by
  intro A B
  refine A.ind ?_
  intro u
  refine B.ind ?_
  intro v
  obtain ⟨φ,hφ⟩ := hVT u v
  let ψ : F ≃g F := { toEquiv := φ.toEquiv, map_rel_iff' := by intro x y; exact hinv φ x y }
  refine ⟨factorComponentQuotientIso G F φ ψ (fun _ => rfl),?_⟩
  change F.connectedComponentMk (ψ u) = F.connectedComponentMk v
  change F.connectedComponentMk (φ u) = F.connectedComponentMk v
  rw [hφ]

/-- Any whole component of a proper invariant spanning factor may be
deleted without disconnecting the graph. Nontriviality of the component
quotient ensures that the remaining graph is nonempty. -/
theorem connected_factor_component_complement
    {V : Type*} [Fintype V] (G F : SimpleGraph V) [Nontrivial F.ConnectedComponent]
    (hG : G.Connected) (hFG : F ≤ G)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y)
    (hinv : ∀ (φ : G ≃g G) x y, F.Adj (φ x) (φ y) ↔ F.Adj x y) :
    ∀ A : F.ConnectedComponent, (G.induce {x | F.connectedComponentMk x ≠ A}).Connected := by
  let : Fintype F.ConnectedComponent := Fintype.ofFinite _
  exact connected_fibre_complement_of_vertex_transitive_quotient G (factorComponentQuotient G F)
    F.connectedComponentMk (factorComponentQuotient_connected G F hG)
    (factorComponentQuotient_vertex_transitive G F hVT hinv)
    (factorComponentQuotient_fibres_connected G F hFG)
    (fun _ _ h => h.2)

#print axioms factorComponentQuotient_connected
#print axioms factorComponentQuotient_fibres_connected
#print axioms factorComponentQuotient_vertex_transitive
#print axioms connected_factor_component_complement
end GillibertGeodesicDeletion
