import HaarAbelianGeneration
import CyclicCubeLabellingDeletion

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- The exceptional affine connection triple yields genuine cyclic
coordinates and all three required step families of its actual half-square. -/
theorem haar_affine_triple_half_square_cyclic_steps
    {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (S : Finset A) (hS : S.card = 3)
    (hG : (abelianHaarGraph (S : Set A)).Connected)
    (hg : 5 ≤ (abelianHaarGraph (S : Set A)).girth)
    (s0 g : A) (hshape : (S : Set A) = {s0,s0+g,s0-g-g}) :
    ∃ E : ZMod (Fintype.card A) ≃+ A,E 1 = g ∧
      (∀ z,(leftBipartiteHalfSquare (abelianHaarGraph (S : Set A))).Adj (E z) (E (z+1))) ∧
      (∀ z,(leftBipartiteHalfSquare (abelianHaarGraph (S : Set A))).Adj (E z) (E (z+2))) ∧
      (∀ z,(leftBipartiteHalfSquare (abelianHaarGraph (S : Set A))).Adj (E z) (E (z+3))) := by
  classical
  let U := AddSubgroup.zmultiples g
  have hgmem : g ∈ U := AddSubgroup.mem_zmultiples_iff.mpr ⟨1,by simp⟩
  have hSgen : ∀ s ∈ (S : Set A),s-s0 ∈ U := by
    intro s hs
    rw [hshape] at hs
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl
    · simpa only [sub_self] using U.zero_mem
    · simpa only [add_sub_cancel_left] using hgmem
    · have hh := U.sub_mem (U.neg_mem hgmem) hgmem
      convert hh using 1
      abel
  obtain ⟨E,hE⟩ := haar_cyclic_coordinates_of_connection_differences (S : Set A) hG s0 g hSgen
  have hcard : 7 ≤ Fintype.card A := haar_group_card_ge_seven S hS hg
  let : NeZero (Fintype.card A) := ⟨by omega⟩
  have hs0 : s0 ∈ (S : Set A) := by rw [hshape]; simp
  have hs1 : s0+g ∈ (S : Set A) := by rw [hshape]; simp
  have hs2 : s0-g-g ∈ (S : Set A) := by rw [hshape]; simp
  have numeral_ne_zero (k : ℕ) (hk : 1 ≤ k) (hkn : k < Fintype.card A) :
      (k : ZMod (Fintype.card A)) ≠ 0 := by
    intro he
    have hh := congrArg ZMod.val he
    have hz : k = 0 := by simpa [ZMod.val_natCast,Nat.mod_eq_of_lt hkn] using hh
    omega
  have hE2 : E 2 = g+g := by
    have he : (2 : ZMod (Fintype.card A)) = 1+1 := by norm_num
    rw [he,E.map_add,hE]
  have hE3 : E 3 = (g+g)+g := by
    have he : (3 : ZMod (Fintype.card A)) = (1+1)+1 := by norm_num
    rw [he,E.map_add,E.map_add,hE]
  have step (k : ZMod (Fintype.card A)) (hk : k ≠ 0)
      (s t : A) (hs : s ∈ (S : Set A)) (ht : t ∈ (S : Set A))
      (hval : E k = s-t) (z : ZMod (Fintype.card A)) :
      (leftBipartiteHalfSquare (abelianHaarGraph (S : Set A))).Adj (E z) (E (z+k)) := by
    have hne : E z ≠ E (z+k) := by
      intro he
      have hz : z+0 = z+k := by simpa only [add_zero] using E.injective he
      exact hk (add_left_cancel hz).symm
    apply (haar_left_half_square_adj_iff (S : Set A) _ _).mpr
    refine ⟨hne,sub_ne_zero.mpr hne.symm,s,hs,t,ht,?_⟩
    calc
      E (z+k)-E z = E k := by rw [E.map_add]; abel
      _ = s-t := hval
  refine ⟨E,hE,?_,?_,?_⟩
  · exact step 1 (by simpa only [Nat.cast_one] using numeral_ne_zero 1 (by omega) (by omega)) (s0+g) s0 hs1 hs0
      (hE.trans (by abel))
  · exact step 2 (numeral_ne_zero 2 (by omega) (by omega)) s0 (s0-g-g) hs0 hs2
      (hE2.trans (by abel))
  · exact step 3 (numeral_ne_zero 3 (by omega) (by omega)) (s0+g) (s0-g-g) hs1 hs2
      (hE3.trans (by abel))

/-- Robust deletion in the ACTUAL half-square of the exceptional affine
Haar triple. No supplied cyclic presentation or generator assumption remains. -/
theorem haar_affine_triple_half_square_robust_deletion
    {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (S : Finset A) (hS : S.card = 3)
    (hG : (abelianHaarGraph (S : Set A)).Connected)
    (hg : 5 ≤ (abelianHaarGraph (S : Set A)).girth)
    (s0 g : A) (hshape : (S : Set A) = {s0,s0+g,s0-g-g})
    {a b : A} (q : (leftBipartiteHalfSquare (abelianHaarGraph (S : Set A))).Walk a b)
    (hq : q.length = (leftBipartiteHalfSquare (abelianHaarGraph (S : Set A))).dist a b)
    (x y : {z : A | z ∉ q.support}) :
    (((leftBipartiteHalfSquare (abelianHaarGraph (S : Set A))).induce
      {z | z ∉ q.support}).deleteEdges {s(x,y)}).Connected := by
  classical
  have hcard := haar_group_card_ge_seven S hS hg
  let : NeZero (Fintype.card A) := ⟨by omega⟩
  obtain ⟨E,_,h1,h2,h3⟩ := haar_affine_triple_half_square_cyclic_steps S hS hG hg s0 g hshape
  exact cyclic_cube_labelling_geodesic_complement_delete_edge_connected hcard _ E.toEquiv
    h1 h2 h3 q hq x y

#print axioms haar_affine_triple_half_square_cyclic_steps
#print axioms haar_affine_triple_half_square_robust_deletion
end GillibertGeodesicDeletion
