import FairBalancedGaussianOneGlobalList

/-! SOURCE ONLY. Each actual spoke is retained in the actual HIGH walk. -/
namespace GillibertFairTraversal.BalancedGaussianOne
open SimpleGraph

theorem actualCycleVertex_quartet (T : ℕ) (hT : 0 < T) (d : Fin T)
    (p : Fin ((4*d.val+3)*2)) (j : Fin 4) :
    actualCycleVertex T hT d (finProdFinEquiv (p,j))=
      ((quartetCode j).1,
        (labelChart T hT (⟨d,localPairOrder d.val p⟩,
          signLabelEquiv (localPairOrder d.val p).2 (quartetCode j).2)).val) := by
  have hi : cycleIndexOrder d.val (finProdFinEquiv (p,j)) = (localPairOrder d.val p,j) := by
    change ((localPairOrder d.val) (finProdFinEquiv.symm (finProdFinEquiv (p,j))).1,
      (finProdFinEquiv.symm (finProdFinEquiv (p,j))).2) = _
    rw [Equiv.symm_apply_apply]
  simp only [actualCycleVertex,cycleVertexAt,cycleVertexChart,cycleChartCode]
  rw [hi]
  rfl

theorem component_consecutive_mem_highWalk (T : ℕ) (hT : 0 < T) (d : Fin T)
    (i : ℕ) (hi : i+1<cycleSize d.val) :
    s(openedVertex T hT d ⟨i,by omega⟩,openedVertex T hT d ⟨i+1,hi⟩) ∈
      (highWalk T hT).2.2.edges := by
  obtain ⟨a,b,hblock⟩ := ofFn_consecutive_factor (openedVertex T hT d) i hi
  obtain ⟨j,hj⟩ := Fin.revPerm.surjective d
  change Fin.rev j = d at hj
  have hblockeq : orderedBlock T hT j = List.ofFn (openedVertex T hT d) := by
    cases hj
    rfl
  obtain ⟨c,e,hblocks⟩ := flatten_block_factor (orderedBlock T hT) j
  rw [hblockeq] at hblocks
  have hfactor : highVertexList T hT=
      ([(true,0),(false,0)]++c++a)++
        openedVertex T hT d ⟨i,by omega⟩::openedVertex T hT d ⟨i+1,hi⟩::(b++e) := by
    rw [highVertexList,hblocks,hblock]
    simp [List.append_assoc]
  exact walkFromList_edge_of_factor _ _ _ _ _ _ _ _ hfactor

theorem highWalk_contains_spokes (T : ℕ) (hT : 0 < T) (z : ZMod (vertexModulus T)) :
    s((false,z),(true,z))∈(highWalk T hT).2.2.edges := by
  by_cases hz : z=0
  · subst z
    have hh := walkFromList_edge_of_factor
      (GeneralizedPetersen.graph (vertexModulus T) (innerParameter T))
      (highVertexList T hT) (by simp [highVertexList]) (highVertexList_chain T hT)
      [] (List.ofFn (orderedBlock T hT)).flatten (true,0) (false,0) rfl
    simpa only [highWalk,Sym2.eq_swap] using hh
  · obtain ⟨⟨⟨d,q,b⟩,p⟩,he⟩ := (labelChart T hT).surjective ⟨z,hz⟩
    let s := (signLabelEquiv b).symm p
    let a := (localPairOrder d.val).symm (q,b)
    have ha : localPairOrder d.val a=(q,b) := (localPairOrder d.val).apply_symm_apply _
    have hs : signLabelEquiv b s=p := (signLabelEquiv b).apply_symm_apply _
    have hsz : s=0 ∨ s=1 := by
      have hh := s.isLt
      have hv : s.val=0 ∨ s.val=1 := by omega
      rcases hv with hv | hv
      · exact Or.inl (Fin.ext hv)
      · exact Or.inr (Fin.ext hv)
    have hlen : 4*a.val+3<cycleSize d.val := by
      have hh := a.isLt
      unfold cycleSize
      omega
    have hlabel : (labelChart T hT (⟨d,(q,b)⟩,signLabelEquiv b s)).val=z := by
      rw [hs]
      exact congrArg Subtype.val he
    have hget (r : Fin 4) :
        actualCycleVertex T hT d ⟨4*a.val+r.val,by omega⟩=
          actualCycleVertex T hT d (finProdFinEquiv (a,r)) := by
      congr 1
      apply Fin.ext
      change 4*a.val+r.val=r.val+4*a.val
      omega
    rcases hsz with hs₀ | hs₁
    · have h₀ := actualCycleVertex_quartet T hT d a (0 : Fin 4)
      have h₁ := actualCycleVertex_quartet T hT d a (1 : Fin 4)
      rw [ha] at h₀ h₁
      have hz' : (labelChart T hT (⟨d,(q,b)⟩,signLabelEquiv b 0)).val=z := by
        simpa [hs₀] using hlabel
      change actualCycleVertex T hT d (finProdFinEquiv (a,0)) =
        (true,(labelChart T hT (⟨d,(q,b)⟩,signLabelEquiv b 0)).val) at h₀
      change actualCycleVertex T hT d (finProdFinEquiv (a,1)) =
        (false,(labelChart T hT (⟨d,(q,b)⟩,signLabelEquiv b 0)).val) at h₁
      rw [hz'] at h₀ h₁
      obtain ⟨j,hj,hj₀,hj₁⟩ := opened_spoke_edge_survives d.val (4*a.val)
        (by omega) (by omega)
      have hh := component_consecutive_mem_highWalk T hT d j hj
      change s(actualCycleVertex T hT d (openedIndex d.val ⟨j,by omega⟩),
        actualCycleVertex T hT d (openedIndex d.val ⟨j+1,hj⟩))∈_ at hh
      have hg₀ := hget (0 : Fin 4)
      have hg₁ := hget (1 : Fin 4)
      change actualCycleVertex T hT d ⟨4*a.val,by omega⟩ =
        actualCycleVertex T hT d (finProdFinEquiv (a,0)) at hg₀
      change actualCycleVertex T hT d ⟨4*a.val+1,by omega⟩ =
        actualCycleVertex T hT d (finProdFinEquiv (a,1)) at hg₁
      rw [hj₀,hj₁,hg₁,hg₀,h₁,h₀] at hh
      exact hh
    · have h₂ := actualCycleVertex_quartet T hT d a (2 : Fin 4)
      have h₃ := actualCycleVertex_quartet T hT d a (3 : Fin 4)
      rw [ha] at h₂ h₃
      have hz' : (labelChart T hT (⟨d,(q,b)⟩,signLabelEquiv b 1)).val=z := by
        simpa [hs₁] using hlabel
      change actualCycleVertex T hT d (finProdFinEquiv (a,2)) =
        (false,(labelChart T hT (⟨d,(q,b)⟩,signLabelEquiv b 1)).val) at h₂
      change actualCycleVertex T hT d (finProdFinEquiv (a,3)) =
        (true,(labelChart T hT (⟨d,(q,b)⟩,signLabelEquiv b 1)).val) at h₃
      rw [hz'] at h₂ h₃
      obtain ⟨j,hj,hj₀,hj₁⟩ := opened_spoke_edge_survives d.val (4*a.val+2)
        (by omega) (by omega)
      have hh := component_consecutive_mem_highWalk T hT d j hj
      change s(actualCycleVertex T hT d (openedIndex d.val ⟨j,by omega⟩),
        actualCycleVertex T hT d (openedIndex d.val ⟨j+1,hj⟩))∈_ at hh
      have hg₂ := hget (2 : Fin 4)
      have hg₃ := hget (3 : Fin 4)
      change actualCycleVertex T hT d ⟨4*a.val+2,by omega⟩ =
        actualCycleVertex T hT d (finProdFinEquiv (a,2)) at hg₂
      change actualCycleVertex T hT d ⟨4*a.val+2+1,hlen⟩ =
        actualCycleVertex T hT d (finProdFinEquiv (a,3)) at hg₃
      rw [hj₀,hj₁,hg₃,hg₂,h₃,h₂] at hh
      simpa only [Sym2.eq_swap] using hh

theorem exists_all_spoke_high (T : ℕ) (hT : 0 < T) :
    ∃ (a b : Bool × ZMod (vertexModulus T)),
      ∃ q : (GeneralizedPetersen.graph (vertexModulus T) (innerParameter T)).Walk a b,
      q.IsHamiltonian ∧ ∀ z : ZMod (vertexModulus T),s((false,z),(true,z))∈q.edges :=
  ⟨_,_,(highWalk T hT).2.2,highWalk_isHamiltonian T hT,highWalk_contains_spokes T hT⟩

#print axioms component_consecutive_mem_highWalk
#print axioms highWalk_contains_spokes
#print axioms exists_all_spoke_high
end GillibertFairTraversal.BalancedGaussianOne
