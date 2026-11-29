import FairStrongProduct

namespace GillibertFairTraversal.StrongSnake
open SimpleGraph Finset

instance {V W : Type*} [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] : DecidableRel (strongProd G H).Adj :=
  fun p q => inferInstanceAs (Decidable ((G.Adj p.1 q.1 ∧ p.2=q.2) ∨
    (p.1=q.1 ∧ H.Adj p.2 q.2) ∨ (G.Adj p.1 q.1 ∧ H.Adj p.2 q.2)))

theorem degree_succ {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (x : V) (y : W) : (strongProd G H).degree (x,y)+1=(G.degree x+1)*(H.degree y+1) := by
  have eq : insert (x,y) ((strongProd G H).neighborFinset (x,y)) =
      insert x (G.neighborFinset x) ×ˢ insert y (H.neighborFinset y) := by
    ext ⟨a,b⟩
    simp only [mem_insert,mem_product,mem_neighborFinset,Prod.mk.injEq]
    change ((a=x ∧ b=y) ∨ (G.Adj x a ∧ y=b) ∨ (x=a ∧ H.Adj y b) ∨ (G.Adj x a ∧ H.Adj y b)) ↔ _
    aesop
  have card := congrArg Finset.card eq
  simpa [Finset.card_insert_of_notMem,mem_neighborFinset,SimpleGraph.card_neighborFinset_eq_degree]
    using card

/-- Independent graph isomorphisms on the factors preserve all three edge types. -/
def strongIso {V W X Y : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {K : SimpleGraph X} {L : SimpleGraph Y} (f : G ≃g K) (g : H ≃g L) :
    strongProd G H ≃g strongProd K L where
  toEquiv := f.toEquiv.prodCongr g.toEquiv
  map_rel_iff' := by
    rintro ⟨a,u⟩ ⟨b,v⟩
    change (K.Adj (f a) (f b) ∧ g u=g v ∨ f a=f b ∧ L.Adj (g u) (g v) ∨
      K.Adj (f a) (f b) ∧ L.Adj (g u) (g v)) ↔ _
    simp only [f.map_rel_iff,g.map_rel_iff,f.injective.eq_iff,g.injective.eq_iff]
    rfl

#print axioms degree_succ
#print axioms strongIso
end GillibertFairTraversal.StrongSnake