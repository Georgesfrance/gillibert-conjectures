import FairCyclicVoltagePathChart

namespace GillibertFairTraversal.CyclicVoltage
open SimpleGraph

theorem base_reverse_isHamiltonian {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {u v : V} (q : H.Walk u v) (hq : q.IsHamiltonian) :
    q.reverse.IsHamiltonian := by
  intro x
  simpa only [Walk.support_reverse,List.count_reverse] using hq x

theorem base_reverse_support_length {V : Type*}
    {H : SimpleGraph V} {u v : V} (q : H.Walk u v) :
    q.reverse.support.length=q.support.length := by
  simp only [Walk.support_reverse,List.length_reverse]

#print axioms base_reverse_isHamiltonian
#print axioms base_reverse_support_length
end GillibertFairTraversal.CyclicVoltage
