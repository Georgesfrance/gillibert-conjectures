import FairIntegerVoltageCover

namespace GillibertFairTraversal.CyclicLift

noncomputable section

-- Every row may be oriented and indexed independently. Shift its first
-- vertex to the incoming port, then omit the closing edge on that row.
def splicePort {f b : Nat} (hb : 0 < b) (start : Fin f → Int)
    (x : Fin f × Fin b) : Fin f × Fin b :=
  (x.1, intTranslate b hb (start x.1) x.2)

theorem long_arc_splice {V : Type} {f b : Nat} (hf : 0 < f) (hb : 0 < b)
    (vertex : Fin f × Fin b → V) (adj : V → V → Prop)
    (hinj : ∀ x y, vertex x = vertex y → x = y)
    (honto : ∀ v, ∃ x, vertex x = v)
    (cycle : ∀ i j, adj (vertex (i,j)) (vertex (i,intTranslate b hb 1 j)))
    (start : Fin f → Int)
    (join : ∀ (i : Fin f) (hi : i.val+1 < f),
      adj (vertex (splicePort hb start (i,⟨b-1,by omega⟩)))
          (vertex (splicePort hb start (⟨i.val+1,hi⟩,⟨0,hb⟩)))) :
    ∃ path : Fin (f*b) → V,
      (∀ i j, path i = path j → i = j) ∧ (∀ v, ∃ i, path i = v) ∧
      (∀ (i : Fin (f*b)) (h : i.val+1 < f*b), adj (path i) (path ⟨i.val+1,h⟩)) ∧
      (∀ x, path (flatten x) = vertex (splicePort hb start x)) := by
  let path := fun i => vertex (splicePort hb start (decode hb i))
  refine ⟨path, ?_, ?_, ?_, ?_⟩
  · intro i j h
    have hp := hinj _ _ h
    have he : decode hb i = decode hb j := by
      generalize decode hb i = a, decode hb j = b' at hp ⊢
      obtain ⟨r,x⟩ := a
      obtain ⟨s,y⟩ := b'
      have hrs : r=s := congrArg Prod.fst hp
      subst s
      have hxy := intTranslate_injective _ hb (start r) x y (congrArg Prod.snd hp)
      rw [hxy]
    simpa only [flatten_decode] using congrArg flatten he
  · intro v
    obtain ⟨⟨r,j⟩,hv⟩ := honto v
    obtain ⟨k,hk⟩ := intTranslate_surjective _ hb (start r) j
    refine ⟨flatten (r,k),?_⟩
    simpa [path,decode_flatten,splicePort,hk] using hv
  · intro i hi
    let x := decode hb i
    have hsucc : decode hb (⟨i.val+1,hi⟩ : Fin (f*b)) = gridNext hf hb x := by
      have h := decode_successor hf hb i
      simpa only [fmod,Nat.mod_eq_of_lt hi,x] using h
    change adj (vertex (splicePort hb start x)) (vertex (splicePort hb start (decode hb _)))
    rw [hsucc]
    unfold gridNext
    split
    next hj =>
      have hlocal : (⟨x.2.val+1,hj⟩ : Fin b) = intTranslate b hb 1 x.2 := by
        rw [show (1:Int) = ((1:Nat):Int) from rfl,intTranslate_nat]
        apply Fin.ext
        exact (Nat.mod_eq_of_lt hj).symm
      simp only [splicePort,hlocal]
      have hc := cycle x.1 (intTranslate b hb (start x.1) x.2)
      simpa only [intTranslate_comp,Int.add_comm (start x.1) 1] using hc
    next hj =>
      have hlast : x.2.val = b-1 := by have := x.2.isLt; omega
      have hr : x.1.val+1 < f := by
        apply Classical.byContradiction
        intro h
        have hrow : x.1.val+1 = f := by have := x.1.isLt; omega
        have hflat : x.1.val*b+x.2.val = i.val := congrArg Fin.val (flatten_decode hb i)
        have hprod : f*b = x.1.val*b+b := congrArg (· * b) hrow.symm |>.trans (Nat.succ_mul _ _)
        omega
      have hx : x.2 = (⟨b-1,by omega⟩ : Fin b) := Fin.ext hlast
      simpa only [splicePort,hx,fmod,Nat.mod_eq_of_lt hr] using join x.1 hr
  · intro x
    simp [path,decode_flatten]

#print axioms long_arc_splice

private theorem arc_first {b : Nat} (hb : 0 < b) (s : Fin b) :
    intTranslate b hb (s.val : Int) ⟨0,hb⟩ = s := by
  rw [intTranslate_nat]
  apply Fin.ext
  change (0+s.val)%b = s.val
  simp [Nat.mod_eq_of_lt s.isLt]

private theorem arc_last {b : Nat} (hb : 0 < b) (s : Fin b) :
    intTranslate b hb (s.val : Int) ⟨b-1,by omega⟩ = intTranslate b hb (-1) s := by
  apply intTranslate_injective b hb 1
  simp only [intTranslate_comp]
  have h : (s.val : Int)+1 = 1+s.val := by omega
  rw [h, ← intTranslate_comp]
  have hwrap : intTranslate b hb 1 ⟨b-1,by omega⟩ = ⟨0,hb⟩ := by
    rw [show (1:Int) = ((1:Nat):Int) from rfl,intTranslate_nat]
    apply Fin.ext
    change (b-1+1)%b = 0
    simp [show b-1+1=b by omega]
  rw [hwrap, arc_first]
  simp [intTranslate_zero]

-- Dependent choice only along a finite line of component labels.
private theorem choose_ports {f b : Nat} (hf : 0 < f)
    (valid : Fin f → Fin b → Prop) (link : Fin f → Fin b → Fin b → Prop)
    (first : ∃ s, valid ⟨0,hf⟩ s)
    (lift : ∀ (i : Fin f) (hi : i.val+1 < f) s, valid i s →
      ∃ t, valid ⟨i.val+1,hi⟩ t ∧ link i s t) :
    ∃ port : Fin f → Fin b, (∀ i, valid i (port i)) ∧
      ∀ (i : Fin f) (hi : i.val+1 < f), link i (port i) (port ⟨i.val+1,hi⟩) := by
  classical
  let pick := Nat.rec (motive := fun n => (hn : n < f) → {s // valid ⟨n,hn⟩ s})
    (fun _ => ⟨first.choose,first.choose_spec⟩)
    (fun k ih hn =>
      let prev := ih (by omega)
      let h := lift ⟨k,by omega⟩ hn prev.val prev.property
      ⟨h.choose,h.choose_spec.1⟩)
  refine ⟨fun i => (pick i.val i.isLt).val,fun i => (pick i.val i.isLt).property,?_⟩
  intro i hi
  change link i (pick i.val i.isLt).val (pick (i.val+1) hi).val
  exact (lift i hi (pick i.val i.isLt).val (pick i.val i.isLt).property).choose_spec.2

-- The supplied joins are in the BASE graph. Local edge lifting and the
-- correspondence of components produce the joins upstairs.
theorem lift_certified_component_route {V W : Type} {f b : Nat}
    (hf : 0 < f) (hb : 0 < b) (v : Fin f × Fin b → V)
    (inj : ∀ x y, v x = v y → x=y) (onto : ∀ z, ∃ x, v x=z)
    (adj : V → V → Prop) (baseAdj : W → W → Prop) (project : V → W)
    (inBaseRow : Fin f → W → Prop)
    (row : ∀ r x, inBaseRow r (project (v x)) ↔ x.1=r)
    (entry exit : Fin f → W)
    (hentry : ∀ i, inBaseRow i (entry i))
    (first : ∃ s, project (v (⟨0,hf⟩,s)) = entry ⟨0,hf⟩)
    (cycle : ∀ i j, adj (v (i,j)) (v (i,intTranslate b hb 1 j)))
    (cut : ∀ i s, project (v (i,s)) = entry i →
      project (v (i,intTranslate b hb (-1) s)) = exit i)
    (baseJoin : ∀ (i : Fin f) (hi : i.val+1 < f), baseAdj (exit i) (entry ⟨i.val+1,hi⟩))
    (liftEdge : ∀ x z, baseAdj (project x) z → ∃ y, adj x y ∧ project y=z) :
    ∃ path : Fin (f*b) → V, (∀ i j, path i = path j → i=j) ∧
      (∀ z, ∃ i, path i=z) ∧
      (∀ (i : Fin (f*b)) (hi : i.val+1 < f*b), adj (path i) (path ⟨i.val+1,hi⟩)) ∧
      (∀ i, project (path (flatten (i,⟨0,hb⟩))) = entry i) ∧
      (∀ i, project (path (flatten (i,⟨b-1,by omega⟩))) = exit i) ∧
      (∃ port : Fin f → Fin b, ∀ x : Fin f × Fin b,
        path (flatten x) = v (splicePort hb (fun r => (port r).val) x)) := by
  let valid := fun (i : Fin f) (s : Fin b) => project (v (i,s)) = entry i
  let link := fun (i : Fin f) (s t : Fin b) =>
    adj (v (i,intTranslate b hb (-1) s)) (v (fmod f (i.val+1) hf,t))
  have hl : ∀ (i : Fin f) (hi : i.val+1 < f) s, valid i s →
      ∃ t, valid ⟨i.val+1,hi⟩ t ∧ link i s t := by
    intro i hi s hs
    obtain ⟨y,hy,hp⟩ := liftEdge (v (i,intTranslate b hb (-1) s)) _
      ((cut i s hs).symm ▸ baseJoin i hi)
    obtain ⟨⟨r,t⟩,rfl⟩ := onto y
    have hr := (row ⟨i.val+1,hi⟩ (r,t)).mp (hp.symm ▸ hentry ⟨i.val+1,hi⟩)
    change r = ⟨i.val+1,hi⟩ at hr
    subst r
    exact ⟨t,hp,by simpa [link,fmod,Nat.mod_eq_of_lt hi] using hy⟩
  obtain ⟨p,hp,hlink⟩ := choose_ports hf valid link first hl
  obtain ⟨path,h1,h2,h3,h4⟩ := long_arc_splice hf hb v adj inj onto cycle
    (fun i => (p i).val) (by
      intro i hi
      simpa [splicePort,arc_first,arc_last,link,fmod,Nat.mod_eq_of_lt hi] using hlink i hi)
  refine ⟨path,h1,h2,h3,?_,?_,p,h4⟩
  · intro i
    simpa [h4,splicePort,arc_first] using (hp i : project (v (i,p i)) = entry i)
  · intro i
    simpa [h4,splicePort,arc_last] using cut i (p i) (hp i)

#print axioms lift_certified_component_route
end
end GillibertFairTraversal.CyclicLift
