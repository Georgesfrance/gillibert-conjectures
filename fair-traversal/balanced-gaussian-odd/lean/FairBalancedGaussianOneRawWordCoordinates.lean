import FairBalancedGaussianOneCycleIndexCoordinates
import FairBalancedGaussianOnePairSeams

/-! SOURCE ONLY. Pure integer word-coordinate identities before casts. -/
namespace GillibertFairTraversal.BalancedGaussianOne

def rawWordVertex (T d : ℕ) (i : ℕ) : Bool × ZMod (vertexModulus T) :=
  let a := rawPairFirst T d ((i/4 : ℕ) : ℤ)
  let b := rawPairSecond T d ((i/4 : ℕ) : ℤ)
  if i%4=0 then (true,(a : ZMod (vertexModulus T)))
  else if i%4=1 then (false,(a : ZMod (vertexModulus T)))
  else if i%4=2 then (false,(b : ZMod (vertexModulus T)))
  else (true,(b : ZMod (vertexModulus T)))


theorem rawPairFirst_wordLabel (T : ℕ) (d : Fin T) (q : LocalPairIndex d.val)
    (b : Bool) :
    rawPairFirst T d.val
        (((localTagNumber d.val q+(4*d.val+3)*(if b then 1 else 0) : ℕ)) : ℤ) =
      wordLabel T d q b 0 := by
  cases q with
  | inl q =>
    have hq := q.isLt
    have hqZ : (q.val:ℤ) < 2*d.val+2 := by exact_mod_cast hq
    cases b <;> dsimp [localTagNumber,rawPairFirst,rawA,rawB,wordLabel,
      basePairCoord,coordA,coordB,startLabel,stepLabel]
    all_goals push_cast
    all_goals split_ifs <;> try omega
    all_goals ring
  | inr q =>
    have hq := q.isLt
    have hqZ : (q.val:ℤ) < 2*d.val+1 := by exact_mod_cast hq
    have hsub : ((2*d.val-q.val : ℕ) : ℤ) = 2*d.val-q.val := by omega
    cases b <;> dsimp [localTagNumber,rawPairFirst,rawA,rawB,wordLabel,
      basePairCoord,coordA,coordB,startLabel,stepLabel]
    all_goals push_cast
    all_goals rw [hsub]
    all_goals split_ifs <;> try omega
    all_goals ring

theorem rawPairSecond_wordLabel (T : ℕ) (d : Fin T) (q : LocalPairIndex d.val)
    (b : Bool) :
    rawPairSecond T d.val
        (((localTagNumber d.val q+(4*d.val+3)*(if b then 1 else 0) : ℕ)) : ℤ) =
      wordLabel T d q b 1 := by
  rw [rawPairSecond,rawPairFirst_wordLabel]
  have hlt := localTagNumber_lt d.val q
  have hnonneg : (0:ℤ) ≤ localTagNumber d.val q := by positivity
  have hltZ : (localTagNumber d.val q : ℤ) < 4*d.val+3 := by exact_mod_cast hlt
  cases b <;> dsimp [wordLabel]
  all_goals push_cast
  all_goals split_ifs <;> try omega
  all_goals ring

#print axioms rawPairFirst_wordLabel
#print axioms rawPairSecond_wordLabel
end GillibertFairTraversal.BalancedGaussianOne
