import Mathlib

/-! Numerical and geometric certificates for the pointwise rough-number sieve.
The analytic sieve and the GRH estimate are proved on paper in the handoff. -/
namespace BalancedTriple
noncomputable section

private theorem merge {k x y : ℝ} (hx : k ≤ x) (hy : k ≤ y) :
    k*(x+y-k) ≤ x*y := by nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]

/-- A lower bound for the four-factor density denominator on the simplex. -/
theorem four_product {x y z w : ℝ} (hx : 1/5 ≤ x) (hy : 1/5 ≤ y)
    (hz : 1/5 ≤ z) (hw : 1/5 ≤ w) (hs : x+y+z+w=1) :
    (2:ℝ)/625 ≤ x*y*z*w := by
  have hz0 : 0 ≤ z := by linarith
  have hw0 : 0 ≤ w := by linarith
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (merge hx hy) hz0) hw0
  have h2 := mul_le_mul_of_nonneg_right
    (merge (show (1:ℝ)/5 ≤ x+y-1/5 by linarith) hz) hw0
  have h3 := merge (show (1:ℝ)/5 ≤ (x+y-1/5)+z-1/5 by linarith) hw
  linarith

/-- On the triple-factor triangle v=x+y-2/5, z=3/5-v, z≥12/25. -/
theorem triple_chord {x y v : ℝ} (hx : 1/5 ≤ x) (hy : 1/5 ≤ y)
    (hv : v = x+y-2/5) (hu : v ≤ 3/25) :
    1/(x*y*(3/5-v)) ≤ 125/3-(21875/288)*v := by
  have hv0 : 0 ≤ v := by linarith
  have hr : 0 ≤ (3:ℝ)/5-v := by linarith
  have hxy := mul_le_mul_of_nonneg_right (merge hx hy) hr
  have hquad := mul_nonneg hv0 (sub_nonneg.mpr hu)
  have hden : 3/125+(7/125)*v ≤ x*y*(3/5-v) := by
    rw [show x+y-1/5 = v+1/5 by linarith] at hxy
    nlinarith
  have hpos : 0 < x*y*(3/5-v) := by linarith
  have hc : 0 ≤ (125:ℝ)/3-(21875/288)*v := by linarith
  apply (div_le_iff₀ hpos).mpr
  have h := mul_le_mul_of_nonneg_left hden hc
  nlinarith

/-- The integral of v/2 times the chord, and the ordered quartic simplex volume. -/
theorem density_volumes :
    (125/3:ℝ)*(3/25)^2/4 - (21875/288:ℝ)*(3/25)^3/6 = 41/320 ∧
    (625/2:ℝ)*(1/5)^3/(6*24) = 5/288 := by norm_num

/-- Basic logarithm estimate for the strict final margin. -/
theorem log_lower : (4:ℝ)/25 ≤ Real.log (47/40) := by
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 99/100 by norm_num)
  have hi : Real.log (99/100) = -Real.log (100/99) := by
    rw [show (99/100:ℝ)=(100/99:ℝ)⁻¹ by norm_num, Real.log_inv]
  rw [hi] at h
  have hm := Real.log_le_log (show (0:ℝ)<(100/99:ℝ)^16 by positivity)
    (show (100/99:ℝ)^16 ≤ 47/40 by norm_num)
  rw [Real.log_pow] at hm
  norm_num at hm
  linarith

/-- The exponent slack for both sieve levels and the certified density subtraction. -/
theorem constants :
    (87:ℝ)/200 < (697/800)/2 ∧
    (697:ℝ)/800*(1-17/40)-1/2=31/32000 ∧
    (80:ℝ)/17*(41/320+5/288)=419/612 ∧
    (1:ℝ)/20 < 400/87*(4/25)-419/612 := by norm_num

theorem positive_margin :
    (1:ℝ)/20 < 400/87*Real.log (47/40)-419/612 := by
  linarith [log_lower, constants.2.2.2]

#print axioms four_product
#print axioms triple_chord
#print axioms positive_margin
end
end BalancedTriple
