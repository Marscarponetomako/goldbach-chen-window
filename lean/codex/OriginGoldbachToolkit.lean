import GoldbachCircleToolkit.PlancherelMellinPrimeKit

/-! This companion uses the Apache-2.0 goldbach-grh-circle-toolkit by Crescent12138 and
its contributors. Add its lean directory to a Lake project to resolve the import.
The explicit formula for Dirichlet L-functions is used in the companion mathematical note. -/

namespace OriginGoldbachToolkit
open Finset MeasureTheory GoldbachCircleToolkit
open scoped BigOperators
noncomputable section

/-- The prime-power trimming estimate is uniform in the window, residue class
    and complex twist of modulus at most one. -/
theorem window_prime_power_error {n : ℕ} (hn : 1 ≤ n) (I : Finset ℕ)
    (hI : I ⊆ range (n+1)) (z : ℕ → ℂ) (hz : ∀ k ∈ I, ‖z k‖ ≤ 1) :
    ‖∑ k ∈ I, z k * (nonPrimeMangoldt k : ℂ)‖ ≤ 2 * Real.sqrt n * Real.log n := by
  calc
    _ ≤ ∑ k ∈ I, ‖z k * (nonPrimeMangoldt k : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ I, nonPrimeMangoldt k := by
      apply sum_le_sum
      intro k hk
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (nonPrimeMangoldt_nonneg k)]
      simpa using mul_le_mul_of_nonneg_right (hz k hk) (nonPrimeMangoldt_nonneg k)
    _ ≤ ∑ k ∈ range (n+1), nonPrimeMangoldt k :=
      sum_le_sum_of_subset_of_nonneg hI (fun k _ _ => nonPrimeMangoldt_nonneg k)
    _ ≤ _ := nonPrimeMangoldt_sum_le hn

/-- Bessel on the unit circle for any finite block of integer frequencies.
    In the application f is the product S_J S_K restricted to the minor arcs. -/
theorem block_bessel (s : Finset ℤ) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 1))) :
    ∑ n ∈ s, ‖fourierCoeffOn (show (0:ℝ) < 1 by norm_num) f n‖^2 ≤
      ∫ x in (0:ℝ)..1, ‖f x‖^2 := by
  have hs := hasSum_sq_fourierCoeffOn (show (0:ℝ) < 1 by norm_num) hf
  have h := hs.summable.sum_le_tsum s (fun n _ => sq_nonneg _)
  rw [hs.tsum_eq] at h
  simpa using h

/-- The constraints determining the power saving, with theta fixed to 697/800. -/
theorem grh_exponent_budget {η : ℝ} (hη : 0 < η) (hη' : η < 297/4000) :
    1/2 + 5*η < 697/800 ∧ 3*η < 697/800 ∧ η < (2/5)*(697/800) ∧
    3703/4000 < 1-η := by constructor <;> [linarith; constructor <;> [linarith; constructor <;> linarith]]

/-- A fixed choice P = X^(7/100) leaves room for the logarithmic factors. -/
theorem explicit_exception_exponent :
    (1:ℝ)/2 + 5*(7/100) < 697/800 ∧ 1-(7:ℝ)/100 < 15/16 := by norm_num

#print axioms window_prime_power_error
#print axioms block_bessel
#print axioms grh_exponent_budget
#print axioms explicit_exception_exponent
end
end OriginGoldbachToolkit
