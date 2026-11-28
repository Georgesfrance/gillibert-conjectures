import Mathlib
namespace GillibertGeodesicDeletion
open SimpleGraph

/-- The complementary neighbour choice in an invariant two-factor is also
an equivariant involution when the first choice is mutual. -/
theorem complementary_equivariant_mutual_selection
    {V : Type*} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) [DecidableRel F.Adj]
    (hdeg:∀x,F.degree x=2) (hVT:∀x y,∃φ:G≃gG,φ x=y)
    (hinv:∀ (φ : G ≃g G) x y, F.Adj (φ x) (φ y)↔F.Adj x y)
    (f:V→V) (hf:∀x,F.Adj x (f x))
    (heq:∀ (φ : G ≃g G) x, f (φ x)=φ (f x))
    (u:V) (hmut:f (f u)=u) :
    ∃g:V→V,(∀x,F.Adj x (g x)) ∧ (∀x,g x≠f x) ∧
      (∀ (φ : G ≃g G) x, g (φ x)=φ (g x)) ∧ (∀x,g (g x)=x) := by
  classical
  have hex : ∀x,∃!y,F.Adj x y ∧ y≠f x := by
    intro x
    let s := (F.neighborFinset x).erase (f x)
    have hc:s.card=1 := by
      rw [Finset.card_erase_of_mem (by simpa using hf x)]
      simp [hdeg]
    obtain ⟨y,hsy⟩ := Finset.card_eq_one.mp hc
    have hm : ∀z,z∈s↔F.Adj x z ∧ z≠f x := by
      intro z
      simp only [s,Finset.mem_erase,SimpleGraph.mem_neighborFinset]
      tauto
    refine ⟨y,(hm y).mp (by rw [hsy]; simp),?_⟩
    intro z hz
    have hz' := (hm z).mpr hz
    simpa only [hsy,Finset.mem_singleton] using hz'
  let g:V→V := fun x=>Classical.choose (hex x)
  have hg : ∀x,F.Adj x (g x) ∧ g x≠f x := fun x=>(Classical.choose_spec (hex x)).1
  have hguniq : ∀x y,F.Adj x y→y≠f x→y=g x :=
    fun x y hxy hne => (Classical.choose_spec (hex x)).2 y ⟨hxy,hne⟩
  have heqg : ∀ (φ : G ≃g G) x, g (φ x)=φ (g x) := by
    intro φ x
    apply Eq.symm
    apply hguniq
    · exact (hinv φ x (g x)).mpr (hg x).1
    · rw [heq φ x]
      exact φ.injective.ne (hg x).2
  have hfmut : ∀x,f (f x)=x := by
    intro x
    obtain ⟨φ,hφ⟩ := hVT u x
    have hh : f (f (φ u))=φ (f (f u)) := by rw [heq φ u,heq φ (f u)]
    simpa only [hφ,hmut] using hh
  have hgmut : ∀x,g (g x)=x := by
    intro x
    apply Eq.symm
    apply hguniq
    · exact (hg x).1.symm
    · intro he
      have hh := hfmut (g x)
      rw [←he] at hh
      exact (hg x).2 hh.symm
  exact ⟨g,fun x=>(hg x).1,fun x=>(hg x).2,heqg,hgmut⟩

#print axioms complementary_equivariant_mutual_selection
end GillibertGeodesicDeletion