import Init

namespace GillibertFairTraversal.CartesianWeights

/-- Uniform endpoint multiplicity is positive and does not exceed edge
coverage for a nontrivial simple regular Fair factor. -/
theorem endpoint_bounds (n d k t : Nat) (_hn : 2≤n) (hd : 0<d)
    (hdn : d≤n-1) (hk : 0<k) (he : t*(n-1)=d*k) : 0<t ∧ t≤k := by
  have hprod : 0<t*(n-1) := by rw [he]; exact Nat.mul_pos hd hk
  have ht : 0<t := Nat.pos_of_mul_pos_right hprod
  have hle : t*(n-1)≤k*(n-1) := by
    rw [he]
    simpa only [Nat.mul_comm] using Nat.mul_le_mul_right k hdn
  exact ⟨ht,Nat.le_of_mul_le_mul_right hle (by omega)⟩

/-- Minimal orientation convention: horizontal snake family reverses only
the G-path, vertical snake family reverses only the H-path.
Actual profiles are (2*s*k,t*l) and (u*k,2*r*l).
The two positive NATURAL weights and their common positive coverage are
derived solely from the two factors' regular-family endpoint identities. -/
theorem cartesian_mix_weights
    (n m d e r s k l t u : Nat)
    (hn : 2≤n) (hm : 2≤m) (hd : 0<d) (he : 0<e)
    (hdn : d≤n-1) (hem : e≤m-1) (hk : 0<k) (hl : 0<l)
    (hR : 2*r=d*k+t) (hS : 2*s=e*l+u)
    (ht : t*(n-1)=d*k) (hu : u*(m-1)=e*l) :
    let A := 2*r*l-u*k
    let B := 2*s*k-t*l
    let K := A*(2*s*k)+B*(u*k)
    0<A ∧ 0<B ∧ 0<K ∧ A*(t*l)+B*(2*r*l)=K := by
  obtain ⟨htpos,htle⟩ := endpoint_bounds n d k t hn hd hdn hk ht
  obtain ⟨hupos,hule⟩ := endpoint_bounds m e l u hm he hem hl hu
  have hdk : k≤d*k := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right k (show 1≤d by omega)
  have hel : l≤e*l := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right l (show 1≤e by omega)
  have hkr : k<2*r := by omega
  have hls : l<2*s := by omega
  have hA0 : u*k≤l*k := Nat.mul_le_mul_right k hule
  have hA1 : l*k<2*r*l := by
    rw [Nat.mul_comm l k]
    exact Nat.mul_lt_mul_of_pos_right hkr hl
  have hA : u*k<2*r*l := Nat.lt_of_le_of_lt hA0 hA1
  have hB0 : t*l≤k*l := Nat.mul_le_mul_right l htle
  have hB1 : k*l<2*s*k := by
    rw [Nat.mul_comm k l]
    exact Nat.mul_lt_mul_of_pos_right hls hk
  have hB : t*l<2*s*k := Nat.lt_of_le_of_lt hB0 hB1
  have hAp : 0<2*r*l-u*k := Nat.sub_pos_of_lt hA
  have hBp : 0<2*s*k-t*l := Nat.sub_pos_of_lt hB
  have hHp : 0<2*s*k := by omega
  have hKp := Nat.mul_pos hAp hHp
  dsimp only
  refine ⟨hAp,hBp,by omega,?_⟩
  apply Int.ofNat_inj.mp
  simp only [Int.natCast_add,Int.natCast_mul,
    Int.natCast_sub (Nat.le_of_lt hA),Int.natCast_sub (Nat.le_of_lt hB)]
  grind

/-- Reversing both factor paths merely doubles all four actual profiles;
the same natural weights therefore balance them as well. -/
theorem scaled_profile_balance (a b h₀ v₀ h₁ v₁ K c : Nat)
    (h : a*h₀+b*h₁=K) (v : a*v₀+b*v₁=K) :
    a*(c*h₀)+b*(c*h₁)=c*K ∧ a*(c*v₀)+b*(c*v₁)=c*K := by
  constructor
  · calc
      a*(c*h₀)+b*(c*h₁)=c*(a*h₀+b*h₁) := by grind
      _=c*K := congrArg (fun x => c*x) h
  · calc
      a*(c*v₀)+b*(c*v₁)=c*(a*v₀+b*v₁) := by grind
      _=c*K := congrArg (fun x => c*x) v

#print axioms endpoint_bounds
#print axioms cartesian_mix_weights
#print axioms scaled_profile_balance
end GillibertFairTraversal.CartesianWeights
