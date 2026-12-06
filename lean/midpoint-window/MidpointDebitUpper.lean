import MidpointOuterPrimes

/-!
# Assembling `DebitUpper` from the two external analytic inputs

SPDX-License-Identifier: MIT

`MidpointDebitAssembly` reduces `DebitUpper B` to the structure
`RemainingDebitRows B`, whose two fields are the estimates that remain after
the marked-fiber lemma and the finite row decomposition.  This module supplies
the `outer_cubic` field from the external prime-distribution input
`OuterPrimeWeight`, and records the remaining `base_credit` field as an
explicit named hypothesis `BaseRowCredit`.
-/

namespace MidpointDebit
open Finset Filter MidpointRows MidpointWindow
open scoped Classical
noncomputable section

/-- The remaining direct-row estimate: the base counts minus the single-mark
credit, with the original outer weights.  This is the analysis of the direct
and single-mark rows in the paper and is NOT proved in this project.  It needs
an upper Selberg main term for `rowBase` and `plainBase`, a lower bound for the
single-mark credit, and the comparison of the outer prime sum with the
integrals `direct x₀`, `direct yStar` and `∫ x in x₀..(c/2), G/(c-x)/x`. -/
def BaseRowCredit (B : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
    ∀ (q : ℕ) [Fact q.Prime], eligible B N q →
      baseMinusCredit N q ≤ 2*(bq N q*(debitCoefficient-cubicCoefficient)+ε)*U N

/-- The two external analytic inputs give the precise `DebitUpper` statement
used by the signed theorem.  The `outer_cubic` field is discharged by
`outer_cubic_of_weight`; the `base_credit` field is the hypothesis
`BaseRowCredit`. -/
theorem debitUpper_of_external {B : ℝ} (hB : 0 ≤ B)
    (hW : OuterPrimeWeight B) (hC : BaseRowCredit B) : DebitUpper B :=
  debitUpper_of_remaining_rows hB ⟨hC, outer_cubic_of_weight hW⟩

#print axioms debitUpper_of_external
end
end MidpointDebit
