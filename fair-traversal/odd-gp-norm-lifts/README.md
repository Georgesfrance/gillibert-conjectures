# Fair Traversal on odd generalized Petersen graphs

Georges Gillibert (GitHub Georgesfrance).

For each base modulus m in {17, 25, 29}, let r be a positive odd integer
and let k satisfy k² ≡ −1 modulo mr. Then GP(mr,k) has a nonempty finite
multiset of Hamilton paths covering every edge the same positive number
of times. These are partial results on the Fair Traversal conjecture.

| m | Lean source | Checked type and axioms |
|---|---|---|
| 17 | [FairGPMultiplesOfSeventeen.lean](lean/FairGPMultiplesOfSeventeen.lean) | [Report](audit/17/AuditType.log) |
| 25 | [FairGPMultiplesOfTwentyFive.lean](lean/FairGPMultiplesOfTwentyFive.lean) | [Report](audit/25/AuditType.log) |
| 29 | [FairGPMultiplesOfTwentyNine.lean](lean/FairGPMultiplesOfTwentyNine.lean) | [Report](audit/29/AuditType.log) |

All three declarations are in GillibertFairTraversal.GeneralizedPetersen.NormLift.
The source files preserve the bytes used for the audits. Each root used
35 local modules with Lean 4.33.1 and mathlib at commit
0df444a360eaa60ab8c11dca51a86af692955474. The axioms reported for each
root are propext, Classical.choice and Quot.sound.

To reproduce in a mathlib project at that pin, place the files from
`lean/` in the project source directory and declare the modules as
Lean library roots (or build each in local import order). Run the
corresponding `audit/<m>/AuditType.lean` in that environment.
