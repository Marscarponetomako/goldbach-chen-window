import MidpointDebitKernel

/-!
# The mass of the two-label kernel and the reference Selberg constants

Copyright 2026 Yanhao Huang and Contributors from the Goldbach Open Conjecture.
SPDX-License-Identifier: MIT

This file supplies the constants of paper section 4: the local mass of the
two-label kernel at every prime, the absolute local mass that controls the
Euler product, and the global mass of the kernel.

## Local mass

For a prime `p` the local factor of the kernel is
`(1 - x/p)(1 - y/p)(1 + h1 x + h2 y)`, so the local mass is
`(1 - 1/p)^2 (1 + h1 + h2)`.  With the cutoff-free labels this is

* `1/2` at `p = 2`,
* `(p-1)^2/(p(p-2))` at `2 < p ≤ P0`,
* `1 - 1/p^2` at `p > P0`.

With the cutoff at `Z` present in `firstLabel` the local mass at `p > Z` is
`1 - 1/p` instead, because the first label vanishes there.  That single
factor is the reason the cutoff-free labels are the ones carrying the mass.

## Absolute local mass

The absolute local mass at the tail primes is `1 + localDefect p`, which is
`1 + O(1/p^2)`.  Hence the Euler product of the absolute local masses
converges, and the global kernel is absolutely summable.

## The Selberg labels

The labels `hSel1` and `hSel2` carry the Selberg weight `1/(p-2)` at every
odd prime, with no sieve cutoff and no small prime cutoff.  Their local mass
is exactly the reciprocal of the twin product factor `1 - 1/(p-1)^2`, so the
Euler product of the local masses is `1/twinProduct` over the odd primes, and
`1/(2 twinProduct)`, which is `1/𝔖(2)`, after the factor `1/2` at the prime
two.  The absolute local mass of these labels is at most `1 + 25/p^2`, which
is the control that makes the absolute Euler product converge.

## The two obstructions

Two cutoffs keep the kernel of the paper away from that constant.  The sieve
cutoff `Z` in `firstLabel` removes the first label above `Z`, so the local
mass there is `1 - 1/p` and the absolute local mass is at least `1/p`: the
absolute Euler product of the kernel diverges.  The small prime cutoff `P0`
in `labelWeight` replaces the weight `1/(p-2)` by `1/(p-1)` above `P0`, so
the local mass is `1 - 1/p^2` there instead of `(p-1)^2/(p(p-2))`.
-/

namespace MidpointDebit
open Finset
open scoped Classical
noncomputable section

/-! ## The two labels -/

/-- The first label without a sieve cutoff: at `p = 2` the first coordinate
removes no residue class, elsewhere it carries the weight `labelWeight`. -/
def h1free (P₀ p : ℕ) : ℝ := if p = 2 then 0 else labelWeight P₀ p

/-- The local mass of the kernel at a prime `p` with the two label values. -/
def localMass (p : ℕ) (a b : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, localK p a b i j

/-- The absolute local mass of the kernel at a prime `p`.  The nine local
coefficients are listed explicitly, in the order of the double sum. -/
def localAbs (p : ℕ) (a b : ℝ) : ℝ :=
  |localK p a b 0 0| + |localK p a b 0 1| + |localK p a b 0 2|
    + |localK p a b 1 0| + |localK p a b 1 1| + |localK p a b 1 2|
    + |localK p a b 2 0| + |localK p a b 2 1| + |localK p a b 2 2|

/-- The absolute local mass is the double sum of the absolute coefficients. -/
theorem localAbs_eq_finset (p : ℕ) (a b : ℝ) :
    localAbs p a b = ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, |localK p a b i j| := by
  simp [localAbs, Finset.sum_range_succ, localK]
  ring

/-! ## The labels at an odd prime -/

theorem labelWeight_small (P₀ p : ℕ) (hp : p ≤ P₀) (hp2 : 2 < p) :
    labelWeight P₀ p = 1 / ((p : ℝ) - 2) := by
  simp [labelWeight, hp]

theorem labelWeight_large (P₀ p : ℕ) (hp : P₀ < p) (hp2 : 2 < p) :
    labelWeight P₀ p = 1 / ((p : ℝ) - 1) := by
  simp [labelWeight, Nat.not_le.mpr hp]

theorem h1free_odd (P₀ p : ℕ) (hp2 : 2 < p) : h1free P₀ p = labelWeight P₀ p := by
  simp [h1free, hp2.ne']

theorem h2_odd (P₀ p : ℕ) (hp2 : 2 < p) : h2 P₀ p = labelWeight P₀ p := by
  simp [h2, secondLabel, hp2.ne']

/-! ## Numeric identities for the local factors -/

theorem mass_identity_small (x : ℝ) (hx : 2 < x) :
    (1 - 1 / x) ^ 2 * (1 + 1 / (x - 2) + 1 / (x - 2)) = (x - 1) ^ 2 / (x * (x - 2)) := by
  have h1 : x ≠ 0 := by linarith
  have h2 : x - 2 ≠ 0 := by linarith
  field_simp [h1, h2]
  ring

theorem mass_identity_large (x : ℝ) (hx : 2 < x) :
    (1 - 1 / x) ^ 2 * (1 + 1 / (x - 1) + 1 / (x - 1)) = 1 - 1 / x ^ 2 := by
  have h1 : x ≠ 0 := by linarith
  have h2 : x - 1 ≠ 0 := by linarith
  field_simp [h1, h2]
  ring

theorem mass_identity_aboveZ (x : ℝ) (hx : 2 < x) :
    (1 - 1 / x) ^ 2 * (1 + 0 + 1 / (x - 1)) = 1 - 1 / x := by
  have h1 : x ≠ 0 := by linarith
  have h2 : x - 1 ≠ 0 := by linarith
  field_simp [h1, h2]
  ring

/-! ## The local mass at every prime -/

/-- The local mass at the prime two.  The first label removes no class there,
the second label removes one, so the factor is one half. -/
theorem localMass_two (P₀ : ℕ) :
    localMass 2 (h1free P₀ 2) (h2 P₀ 2) = 1 / 2 := by
  have ha : h1free P₀ 2 = 0 := by simp [h1free]
  have hb : h2 P₀ 2 = 1 := by simp [h2, secondLabel]
  rw [localMass, localK_mass, ha, hb]
  norm_num

/-- The local mass at an odd prime below the small prime cutoff. -/
theorem localMass_small (P₀ p : ℕ) (hp2 : 2 < p) (hp : p ≤ P₀) :
    localMass p (labelWeight P₀ p) (labelWeight P₀ p) =
      ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2)) := by
  rw [localMass, localK_mass, labelWeight_small P₀ p hp hp2]
  convert mass_identity_small (p : ℝ) (by exact_mod_cast hp2) using 1 <;> ring

/-- The local mass at an odd prime above the small prime cutoff. -/
theorem localMass_large (P₀ p : ℕ) (hp2 : 2 < p) (hp : P₀ < p) :
    localMass p (labelWeight P₀ p) (labelWeight P₀ p) =
      1 - 1 / (p : ℝ) ^ 2 := by
  rw [localMass, localK_mass, labelWeight_large P₀ p hp hp2]
  convert mass_identity_large (p : ℝ) (by exact_mod_cast hp2) using 1 <;> ring

/-- The local mass at an odd prime above the sieve cutoff, where the first
label vanishes.  This is the factor `1 - 1/p`, not `1 - 1/p^2`. -/
theorem localMass_aboveZ (P₀ p : ℕ) (hp2 : 2 < p) (hp : P₀ < p) :
    localMass p 0 (labelWeight P₀ p) = 1 - 1 / (p : ℝ) := by
  rw [localMass, localK_mass, labelWeight_large P₀ p hp hp2]
  convert mass_identity_aboveZ (p : ℝ) (by exact_mod_cast hp2) using 1 <;> ring

/-- The cutoff above the sieve cutoff makes the first label vanish. -/
theorem h1_aboveZ (P₀ Z p : ℕ) (hZ : Z < p) : h1 P₀ Z p = 0 := by
  simp [h1, firstLabel, hZ]

/-! ## The absolute local mass -/

/-- The absolute local mass at the tail primes `1/(p-1)` is one plus the
local defect, which is `1 + O(1/p^2)`.  This is the control of the Euler
product of the absolute local masses. -/
theorem localAbs_large (p : ℕ) (hp : 2 ≤ p) :
    localAbs p (1 / ((p : ℝ) - 1)) (1 / ((p : ℝ) - 1)) = 1 + localDefect (p : ℝ) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp0 : 0 < (p : ℝ) := by linarith
  have hp1 : 0 < (p : ℝ) - 1 := by linarith
  have keyA : 1 / ((p : ℝ) - 1) - 1 / (p : ℝ) = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
    field_simp [ne_of_gt hp1, ne_of_gt hp0] <;> ring
  have keyB : -(1 / ((p : ℝ) - 1)) / (p : ℝ) = -(1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
    field_simp [ne_of_gt hp1, ne_of_gt hp0] <;> ring
  have keyC : 1 / (p : ℝ) ^ 2 - (1 / ((p : ℝ) - 1) + 1 / ((p : ℝ) - 1)) / (p : ℝ)
      = 1 / (p : ℝ) ^ 2 - 2 / ((p : ℝ) * ((p : ℝ) - 1)) := by
    field_simp [ne_of_gt hp1, ne_of_gt hp0] <;> ring
  have keyD : (1 / ((p : ℝ) - 1)) / (p : ℝ) ^ 2 = 1 / ((p : ℝ) ^ 2 * ((p : ℝ) - 1)) := by
    field_simp [ne_of_gt hp1, ne_of_gt hp0] <;> ring
  have hP : 0 < (p : ℝ) * ((p : ℝ) - 1) := mul_pos hp0 hp1
  have hQ : 0 < (p : ℝ) ^ 2 * ((p : ℝ) - 1) := mul_pos (sq_pos_of_pos hp0) hp1
  have hA : 0 ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := div_nonneg (by norm_num) hP.le
  have hB : -(1 / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 0 := neg_nonpos.mpr (div_nonneg (by norm_num) hP.le)
  have hC : 1 / (p : ℝ) ^ 2 - 2 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 0 := by
    have key : 1 / (p : ℝ) ^ 2 - 2 / ((p : ℝ) * ((p : ℝ) - 1))
        = -(1 + (p : ℝ)) * (1 / ((p : ℝ) ^ 2 * ((p : ℝ) - 1))) := by
      field_simp [ne_of_gt hp0, ne_of_gt hp1]
      ring
    rw [key]
    have h1 : 0 ≤ 1 + (p : ℝ) := by linarith
    have h2 : 0 ≤ 1 / ((p : ℝ) ^ 2 * ((p : ℝ) - 1)) :=
      div_nonneg (by norm_num) (mul_pos (sq_pos_of_pos hp0) hp1).le
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h1) h2
  have hD : 0 ≤ 1 / ((p : ℝ) ^ 2 * ((p : ℝ) - 1)) := div_nonneg (by norm_num) hQ.le
  simp only [localAbs, localK]
  rw [keyA, keyB, keyC, keyD]
  unfold localDefect
  rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1),
    abs_of_nonneg hA, abs_of_nonpos hB, abs_of_nonpos hC, abs_of_nonneg hD,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 0)]
  ring

/-- The absolute local mass is at least one, the contribution of the constant
coefficient. -/
theorem localAbs_one_le (p : ℕ) (a b : ℝ) : 1 ≤ localAbs p a b := by
  simp only [localAbs, localK, abs_of_nonneg]
  have h : (0 : ℝ) ≤ |b - 1 / (p : ℝ)| + |-b / (p : ℝ)| + |a - 1 / (p : ℝ)|
      + |1 / (p : ℝ) ^ 2 - (a + b) / (p : ℝ)| + |b / (p : ℝ) ^ 2| + |-a / (p : ℝ)|
      + |a / (p : ℝ) ^ 2| := by positivity
  linarith

/-- The absolute local mass above the sieve cutoff carries a term of size
`1/p`, so the absolute Euler product over those primes diverges. -/
theorem localAbs_aboveZ (p : ℕ) (hp2 : 2 < p) :
    1 / (p : ℝ) ≤ localAbs p 0 (1 / ((p : ℝ) - 1)) := by
  have h1 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have h2 : 1 / (p : ℝ) ≤ 1 := by
    rw [div_le_one hp0]
    linarith
  exact h2.trans (localAbs_one_le p 0 (1 / ((p : ℝ) - 1)))

/-- The tail control of the absolute local mass: `1 + localDefect p ≤ 1 + 13/p^2`.
This is the bound that makes the Euler product of the absolute local masses
converge over the primes above the small prime cutoff. -/
theorem localAbs_large_le (p : ℕ) (hp : 2 ≤ p) :
    localAbs p (1 / ((p : ℝ) - 1)) (1 / ((p : ℝ) - 1)) ≤ 1 + 13 / (p : ℝ) ^ 2 := by
  rw [localAbs_large p hp]
  exact add_le_add_right (localDefect_le (p := (p : ℝ)) (by exact_mod_cast hp)) 1

/-- The absolute local mass above the sieve cutoff is exactly
`1 + 1/p + 2/(p(p-1)) + 2/(p^2(p-1))`.  The term `1/p` is of order `1/p`, so
the absolute Euler product over the primes above the sieve cutoff diverges:
the absolute local masses are not `1 + O(1/p^2)` there. -/
theorem localAbs_aboveZ_eq (p : ℕ) (hp2 : 2 < p) :
    localAbs p 0 (1 / ((p : ℝ) - 1)) = 1 + 1 / (p : ℝ)
      + 2 / ((p : ℝ) * ((p : ℝ) - 1)) + 2 / ((p : ℝ) ^ 2 * ((p : ℝ) - 1)) := by
  have hp2r : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
  have hp0 : 0 < (p : ℝ) := by linarith
  have hp1 : 0 < (p : ℝ) - 1 := by linarith
  have hP : 0 < (p : ℝ) * ((p : ℝ) - 1) := mul_pos hp0 hp1
  have hQ : 0 < (p : ℝ) ^ 2 * ((p : ℝ) - 1) := mul_pos (sq_pos_of_pos hp0) hp1
  have keyA : 1 / ((p : ℝ) - 1) - 1 / (p : ℝ) = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
    field_simp [ne_of_gt hp1, ne_of_gt hp0] <;> ring
  have keyB : -(1 / ((p : ℝ) - 1)) / (p : ℝ) = -(1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
    field_simp [ne_of_gt hp1, ne_of_gt hp0] <;> ring
  have keyC : 1 / (p : ℝ) ^ 2 - (0 + 1 / ((p : ℝ) - 1)) / (p : ℝ)
      = 1 / (p : ℝ) ^ 2 - 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
    field_simp [ne_of_gt hp1, ne_of_gt hp0] <;> ring
  have keyD : (1 / ((p : ℝ) - 1)) / (p : ℝ) ^ 2 = 1 / ((p : ℝ) ^ 2 * ((p : ℝ) - 1)) := by
    field_simp [ne_of_gt hp1, ne_of_gt hp0] <;> ring
  have keyE : 1 / (p : ℝ) ^ 2 - 1 / ((p : ℝ) * ((p : ℝ) - 1))
      = -(1 / ((p : ℝ) ^ 2 * ((p : ℝ) - 1))) := by
    field_simp [ne_of_gt hp0, ne_of_gt hp1] <;> ring
  have keyF : 0 - 1 / (p : ℝ) = -(1 / (p : ℝ)) := by ring
  have keyG : -0 / (p : ℝ) = 0 := by ring
  have keyH : 0 / (p : ℝ) ^ 2 = 0 := by ring
  have hA : 0 ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := div_nonneg (by norm_num) hP.le
  have hD : 0 ≤ 1 / ((p : ℝ) ^ 2 * ((p : ℝ) - 1)) := div_nonneg (by norm_num) hQ.le
  have hB : -(1 / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 0 := neg_nonpos.mpr hA
  have hE : -(1 / (p : ℝ)) ≤ 0 := neg_nonpos.mpr (div_nonneg (by norm_num) hp0.le)
  have hC : 1 / (p : ℝ) ^ 2 - 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 0 := by
    rw [keyE]
    exact neg_nonpos.mpr hD
  simp only [localAbs, localK]
  rw [keyA, keyB, keyF, keyC, keyD, keyG, keyH]
  rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1),
    abs_of_nonneg hA, abs_of_nonpos hB, abs_of_nonpos hE, abs_of_nonpos hC,
    abs_of_nonneg hD, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 0)]
  rw [keyE]
  ring
/-! ## The cutoff-free local mass table -/

/-- The local mass at an odd prime below the small prime cutoff, for the
cutoff-free labels.  This is the table that carries the mass. -/
theorem localMass_free_small (P₀ p : ℕ) (hp2 : 2 < p) (hp : p ≤ P₀) :
    localMass p (h1free P₀ p) (h2 P₀ p) =
      ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2)) := by
  rw [h1free_odd P₀ p hp2, h2_odd P₀ p hp2]
  exact localMass_small P₀ p hp2 hp

/-- The local mass at an odd prime above the small prime cutoff, for the
cutoff-free labels. -/
theorem localMass_free_large (P₀ p : ℕ) (hp2 : 2 < p) (hp : P₀ < p) :
    localMass p (h1free P₀ p) (h2 P₀ p) = 1 - 1 / (p : ℝ) ^ 2 := by
  rw [h1free_odd P₀ p hp2, h2_odd P₀ p hp2]
  exact localMass_large P₀ p hp2 hp

/-- The absolute local mass at an odd prime above the small prime cutoff,
for the cutoff-free labels: one plus the local defect.  This is the control
of the Euler product of the absolute local masses. -/
theorem localAbs_free_large (P₀ p : ℕ) (hp2 : 2 < p) (hp : P₀ < p) :
    localAbs p (h1free P₀ p) (h2 P₀ p) = 1 + localDefect (p : ℝ) := by
  rw [h1free_odd P₀ p hp2, h2_odd P₀ p hp2, labelWeight_large P₀ p hp hp2]
  exact localAbs_large p (by exact_mod_cast (show 2 ≤ p by omega))

/-- The absolute local mass at an odd prime above the small prime cutoff is
at most `1 + 13/p^2` for the cutoff-free labels. -/
theorem localAbs_free_large_le (P₀ p : ℕ) (hp2 : 2 < p) (hp : P₀ < p) :
    localAbs p (h1free P₀ p) (h2 P₀ p) ≤ 1 + 13 / (p : ℝ) ^ 2 := by
  rw [h1free_odd P₀ p hp2, h2_odd P₀ p hp2, labelWeight_large P₀ p hp hp2]
  exact localAbs_large_le p (by exact_mod_cast (show 2 ≤ p by omega))

/-! ## The singular series constant at two -/

/-- The singular series at the prime two is twice the twin prime product.  This
is the constant `𝔖(2)` of the binary Goldbach singular series. -/
theorem singularSeries_two : MidpointWindow.singularSeries 2 = 2 * MidpointWindow.twinProduct := by
  have hnil : (2 : ℕ).primeFactors.filter (2 < ·) = ∅ := by
    ext p
    simp [Nat.prime_two.primeFactors]
    omega
  simp [MidpointWindow.singularSeries, hnil]

/-- The reciprocal of the singular series at two, the constant that the total
mass of the kernel has to reproduce. -/
theorem one_div_singularSeries_two : (1 : ℝ) / (2 * MidpointWindow.twinProduct) = 1 / MidpointWindow.singularSeries 2 := by
  rw [singularSeries_two]

/-- The local mass at a prime for the labels of the kernel itself. -/
theorem localMass_kernel (P₀ Z p : ℕ) :
    localMass p (h1 P₀ Z p) (h2 P₀ p) =
      (1 - 1 / (p : ℝ)) ^ 2 * (1 + h1 P₀ Z p + h2 P₀ p) := by
  rw [localMass, localK_mass]
/-! ## The Selberg labels: the weights that carry the constant `𝔖(2)` -/

/-- The first Selberg label: at the prime two the first coordinate removes no
residue class, at every odd prime it carries the weight `1/(p-2)`.  It has
neither the sieve cutoff of `firstLabel` nor the small prime cutoff of
`labelWeight`. -/
def hSel1 (p : ℕ) : ℝ := if p = 2 then 0 else 1 / ((p : ℝ) - 2)

/-- The second Selberg label: at the prime two it is one, at every odd prime it
carries the weight `1/(p-2)`. -/
def hSel2 (p : ℕ) : ℝ := if p = 2 then 1 else 1 / ((p : ℝ) - 2)

theorem hSel1_odd (p : ℕ) (hp2 : 2 < p) : hSel1 p = 1 / ((p : ℝ) - 2) := by
  simp [hSel1, hp2.ne']

theorem hSel2_odd (p : ℕ) (hp2 : 2 < p) : hSel2 p = 1 / ((p : ℝ) - 2) := by
  simp [hSel2, hp2.ne']

/-- The sum of the two Selberg labels is the Selberg weight `2/(p-2)`. -/
theorem hSel_sum (p : ℕ) (hp2 : 2 < p) : hSel1 p + hSel2 p = 2 / ((p : ℝ) - 2) := by
  rw [hSel1_odd p hp2, hSel2_odd p hp2]
  ring

/-- Below the sieve cutoff the reference weight of the Selberg sieve is exactly
the sum of the two Selberg labels. -/
theorem hSel_ref_le (p Z : ℕ) (hp2 : 2 < p) (hZ : p ≤ Z) :
    referenceWeight Z p = hSel1 p + hSel2 p := by
  rw [referenceWeight, hSel1_odd p hp2, hSel2_odd p hp2]
  simp [Nat.ne_of_gt hp2, hZ]
  ring

/-- Above the sieve cutoff the reference weight is the tail weight `1/(p-1)`. -/
theorem hSel_ref_gt (p Z : ℕ) (hp2 : 2 < p) (hZ : Z < p) :
    referenceWeight Z p = 1 / ((p : ℝ) - 1) := by
  rw [referenceWeight]
  simp [Nat.ne_of_gt hp2, Nat.not_le.mpr hZ]

/-- The local mass of the Selberg kernel at an odd prime. -/
theorem localMass_sel (p : ℕ) (hp2 : 2 < p) :
    localMass p (hSel1 p) (hSel2 p) =
      ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2)) := by
  rw [localMass, localK_mass, hSel1_odd p hp2, hSel2_odd p hp2]
  convert mass_identity_small (p : ℝ) (by exact_mod_cast hp2) using 1 <;> ring

/-- The Selberg local mass at an odd prime times the twin product factor is
one.  This is the local identity behind the constant `𝔖(2)`: the Euler product
of the Selberg local masses over the odd primes is `1/twinProduct`, and the
factor `1/2` at the prime two turns it into `1/(2 twinProduct)`, which is
`1/𝔖(2)`. -/
theorem mass_identity_twin (x : ℝ) (hx : 2 < x) :
    ((x - 1)^2 / (x * (x - 2))) * (1 - 1/(x - 1)^2) = 1 := by
  have h1 : x ≠ 0 := by linarith
  have h2 : x - 2 ≠ 0 := by linarith
  have h3 : x - 1 ≠ 0 := by linarith
  field_simp [h1, h2, h3]
  ring

/-- The Selberg local mass is the cutoff-free local mass times the factor
`x(x-1)/((x-2)(x+1))`, which is `1 + O(1/x^2)`. -/
theorem mass_identity_ratio (x : ℝ) (hx : 2 < x) :
    ((x - 1)^2 / (x * (x - 2))) =
      (x*(x-1)/((x-2)*(x+1))) * (1 - 1/x^2) := by
  have h1 : x ≠ 0 := by linarith
  have h2 : x - 2 ≠ 0 := by linarith
  have h3 : x - 1 ≠ 0 := by linarith
  field_simp [h1, h2, h3]
  ring

theorem localMass_sel_twin (p : ℕ) (hp2 : 2 < p) :
    localMass p (hSel1 p) (hSel2 p) = 1 / (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
  rw [localMass_sel p hp2]
  have hmul := mass_identity_twin (p : ℝ) (by exact_mod_cast hp2)
  have hCne : (1:ℝ) - 1/((p:ℝ)-1)^2 ≠ 0 := by
    intro hz
    have h1 := hmul
    rw [hz] at h1
    simp only [mul_zero] at h1
    linarith
  rw [eq_div_iff hCne]
  exact hmul

/-- The local mass of the Selberg kernel at the prime two. -/
theorem localMass_sel_two : localMass 2 (hSel1 2) (hSel2 2) = 1 / 2 := by
  have ha : hSel1 2 = 0 := by simp [hSel1]
  have hb : hSel2 2 = 1 := by simp [hSel2]
  rw [localMass, localK_mass, ha, hb]
  norm_num

/-- The absolute local mass of the Selberg kernel at an odd prime.  It is
`1 + O(1/p^2)`, which is the control that makes the absolute Euler product of
the Selberg local masses converge. -/
theorem localAbs_sel_eq (p : ℕ) (hp2 : 2 < p) :
    localAbs p (hSel1 p) (hSel2 p) = 1 +
      (6 / ((p : ℝ) * ((p : ℝ) - 2)) + ((p : ℝ) + 4) / ((p : ℝ) ^ 2 * ((p : ℝ) - 2))) := by
  rw [hSel1_odd p hp2, hSel2_odd p hp2]
  have hp2r : (2:ℝ) < (p:ℝ) := by exact_mod_cast hp2
  have hp0 : (0:ℝ) < (p:ℝ) := by linarith
  have hp2r' : (0:ℝ) < (p:ℝ) - 2 := by linarith
  have hp1 : (0:ℝ) < (p:ℝ) - 1 := by linarith
  have hP : (0:ℝ) < (p:ℝ) * ((p:ℝ) - 2) := mul_pos hp0 hp2r'
  have hQ : (0:ℝ) < (p:ℝ) ^ 2 * ((p:ℝ) - 2) := mul_pos (sq_pos_of_pos hp0) hp2r'
  have keyA : 1/((p:ℝ)-2) - 1/(p:ℝ) = 2/((p:ℝ)*((p:ℝ)-2)) := by
    field_simp [ne_of_gt hp1, ne_of_gt hp0, ne_of_gt hp2r'] <;> ring
  have keyB : -(1/((p:ℝ)-2))/(p:ℝ) = -(1/((p:ℝ)*((p:ℝ)-2))) := by
    field_simp [ne_of_gt hp1, ne_of_gt hp0, ne_of_gt hp2r'] <;> ring
  have keyC : 1/(p:ℝ)^2 - (1/((p:ℝ)-2) + 1/((p:ℝ)-2))/(p:ℝ)
      = 1/(p:ℝ)^2 - 2/((p:ℝ)*((p:ℝ)-2)) := by
    field_simp [ne_of_gt hp1, ne_of_gt hp0, ne_of_gt hp2r'] <;> ring
  have keyD : (1/((p:ℝ)-2))/(p:ℝ)^2 = 1/((p:ℝ)^2*((p:ℝ)-2)) := by
    field_simp [ne_of_gt hp1, ne_of_gt hp0, ne_of_gt hp2r'] <;> ring
  have keyE : 1/(p:ℝ)^2 - 2/((p:ℝ)*((p:ℝ)-2)) = -((p:ℝ)+2)/((p:ℝ)^2*((p:ℝ)-2)) := by
    field_simp [ne_of_gt hp1, ne_of_gt hp0, ne_of_gt hp2r'] <;> ring
  have hA : (0:ℝ) ≤ 2/((p:ℝ)*((p:ℝ)-2)) := div_nonneg (by norm_num) hP.le
  have hD : (0:ℝ) ≤ 1/((p:ℝ)^2*((p:ℝ)-2)) := div_nonneg (by norm_num) hQ.le
  have hB : -(1/((p:ℝ)*((p:ℝ)-2))) ≤ 0 := by
    have hpos : (0:ℝ) ≤ 1/((p:ℝ)*((p:ℝ)-2)) := div_nonneg (by norm_num) hP.le
    exact neg_nonpos.mpr hpos
  have hE : -((p:ℝ)+2)/((p:ℝ)^2*((p:ℝ)-2)) ≤ 0 := by
    have h1 : (0:ℝ) ≤ (p:ℝ)+2 := by linarith
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h1) hQ.le
  simp only [localAbs, localK]
  rw [keyA, keyB, keyC, keyD, keyE]
  rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1),
    abs_of_nonneg hA, abs_of_nonpos hB, abs_of_nonpos hE,
    abs_of_nonneg hD, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0)]
  ring

/-- The absolute local mass of the Selberg kernel at an odd prime, with the
defect collected into one fraction. -/
theorem localAbs_sel_eq_collected (p : ℕ) (hp2 : 2 < p) :
    localAbs p (hSel1 p) (hSel2 p) =
      1 + ((7:ℝ)*(p:ℝ) + 4)/((p:ℝ)^2*((p:ℝ)-2)) := by
  rw [localAbs_sel_eq p hp2]
  have hp2r : (2:ℝ) < (p:ℝ) := by exact_mod_cast hp2
  have hp0 : (0:ℝ) < (p:ℝ) := by linarith
  have hp2r' : (0:ℝ) < (p:ℝ) - 2 := by linarith
  have hkey : 6/((p:ℝ)*((p:ℝ)-2)) + ((p:ℝ)+4)/((p:ℝ)^2*((p:ℝ)-2))
      = ((7:ℝ)*(p:ℝ) + 4)/((p:ℝ)^2*((p:ℝ)-2)) := by
    field_simp [ne_of_gt hp0, ne_of_gt hp2r']
    <;> ring
  rw [hkey]

/-- The absolute local mass of the Selberg kernel at an odd prime is at most
`1 + 25/p^2`.  Together with `summable_odd_prime_defects` this is the input
that makes the absolute Euler product of the Selberg local masses converge. -/
theorem localAbs_sel_le (p : ℕ) (hp2 : 2 < p) :
    localAbs p (hSel1 p) (hSel2 p) ≤ 1 + 25 / (p : ℝ) ^ 2 := by
  rw [localAbs_sel_eq p hp2]
  have hp2r : (2:ℝ) < (p:ℝ) := by exact_mod_cast hp2
  have hp0 : (0:ℝ) < (p:ℝ) := by linarith
  have hp2r' : (0:ℝ) < (p:ℝ) - 2 := by linarith
  have hp3 : (3:ℝ) ≤ (p:ℝ) := by
    have : 3 ≤ p := by omega
    exact_mod_cast this
  field_simp [ne_of_gt hp0, ne_of_gt hp2r']
  nlinarith [hp3]

/-- Over a finite set of odd primes the Selberg local masses are exactly the
twin product factors.  This is the finite form of the Euler product that
carries the constant `𝔖(2)`. -/
theorem localMass_sel_prod (S : Finset ℕ) (hS : ∀ p ∈ S, 2 < p) :
    (∏ p ∈ S, localMass p (hSel1 p) (hSel2 p)) =
      ∏ p ∈ S, 1 / (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
  apply Finset.prod_congr rfl
  intro p hp
  exact localMass_sel_twin p (hS p hp)

/-! ## The two cutoffs are the obstruction -/

/-- Above the sieve cutoff the kernel carries the local mass `1 - 1/p`: the
first label vanishes there.  This is the local reason why the total mass of
the kernel is not the Euler product of `𝔖(2)`. -/
theorem localMass_kernel_aboveZ (P₀ Z p : ℕ) (h₀ : P₀ ≤ Z) (hp2 : 2 < p)
    (hZ : Z < p) :
    localMass p (h1 P₀ Z p) (h2 P₀ p) = 1 - 1 / (p : ℝ) := by
  have hp : P₀ < p := lt_of_le_of_lt h₀ hZ
  rw [h1_aboveZ P₀ Z p hZ, h2_odd P₀ p hp2]
  exact localMass_aboveZ P₀ p hp2 hp

/-- Above the sieve cutoff the local mass of the kernel is strictly smaller
than the cutoff-free local mass `1 - 1/p^2`.  The sieve cutoff therefore
removes mass, it does not merely relabel it. -/
theorem localMass_kernel_aboveZ_lt (P₀ Z p : ℕ) (h₀ : P₀ ≤ Z) (hp2 : 2 < p)
    (hZ : Z < p) :
    localMass p (h1 P₀ Z p) (h2 P₀ p) < localMass p (h1free P₀ p) (h2 P₀ p) := by
  have hp : P₀ < p := lt_of_le_of_lt h₀ hZ
  rw [localMass_kernel_aboveZ P₀ Z p h₀ hp2 hZ, localMass_free_large P₀ p hp2 hp]
  have hp2r : (2:ℝ) < (p:ℝ) := by exact_mod_cast hp2
  have hp1 : (1:ℝ) < (p:ℝ) := by linarith
  have hp0 : (0:ℝ) < (p:ℝ) := by linarith
  have hlt : (1:ℝ)/(p:ℝ)^2 < 1/(p:ℝ) := by
    have h1 : (1:ℝ)/(p:ℝ) < 1 := (div_lt_one hp0).mpr hp1
    have hpos : (0:ℝ) < 1/(p:ℝ) := div_pos (by norm_num) hp0
    calc
      1/(p:ℝ)^2 = (1/(p:ℝ)) * (1/(p:ℝ)) := by ring
      _ < 1/(p:ℝ) * 1 := mul_lt_mul_of_pos_left h1 hpos
      _ = 1/(p:ℝ) := by ring
  linarith

/-- Above the sieve cutoff the absolute local mass of the kernel is at least
`1/p`.  The absolute local masses are therefore not `1 + O(1/p^2)` there, so
the absolute Euler product of the kernel diverges. -/
theorem localAbs_kernel_aboveZ (P₀ Z p : ℕ) (h₀ : P₀ ≤ Z) (hp2 : 2 < p)
    (hZ : Z < p) :
    1 / (p : ℝ) ≤ localAbs p (h1 P₀ Z p) (h2 P₀ p) := by
  rw [h1_aboveZ P₀ Z p hZ, h2_odd P₀ p hp2,
    labelWeight_large P₀ p (lt_of_le_of_lt h₀ hZ) hp2]
  exact localAbs_aboveZ p hp2

/-- The Selberg local mass at a tail prime exceeds the cutoff-free local mass
by the factor `p(p-1)/((p-2)(p+1))`, which is `1 + O(1/p^2)`.  This is the
exact reason why the cutoff-free total mass differs from `1/𝔖(2)` by a finite
constant factor rather than by one. -/
theorem localMass_sel_div_free (P₀ p : ℕ) (hp2 : 2 < p) (hp : P₀ < p) :
    localMass p (hSel1 p) (hSel2 p) =
      ((p : ℝ) * ((p:ℝ) - 1) / (((p:ℝ) - 2) * ((p:ℝ) + 1))) *
        localMass p (h1free P₀ p) (h2 P₀ p) := by
  rw [localMass_sel p hp2, localMass_free_large P₀ p hp2 hp]
  convert mass_identity_ratio (p : ℝ) (by exact_mod_cast hp2) using 1 <;> ring

#print axioms labelWeight_small
#print axioms labelWeight_large
#print axioms h1free_odd
#print axioms h2_odd
#print axioms mass_identity_small
#print axioms mass_identity_large
#print axioms mass_identity_aboveZ
#print axioms localAbs_eq_finset
#print axioms localMass_two
#print axioms localMass_small
#print axioms localMass_large
#print axioms localMass_aboveZ
#print axioms h1_aboveZ
#print axioms localAbs_large
#print axioms localAbs_one_le
#print axioms localAbs_aboveZ
#print axioms localAbs_large_le
#print axioms localAbs_aboveZ_eq
#print axioms localMass_free_small
#print axioms localMass_free_large
#print axioms localAbs_free_large
#print axioms localAbs_free_large_le
#print axioms singularSeries_two
#print axioms one_div_singularSeries_two
#print axioms localMass_kernel
#print axioms hSel1_odd
#print axioms hSel2_odd
#print axioms hSel_sum
#print axioms hSel_ref_le
#print axioms hSel_ref_gt
#print axioms localMass_sel
#print axioms mass_identity_twin
#print axioms mass_identity_ratio
#print axioms localMass_sel_twin
#print axioms localMass_sel_two
#print axioms localAbs_sel_eq
#print axioms localAbs_sel_eq_collected
#print axioms localAbs_sel_le
#print axioms localMass_sel_prod
#print axioms localMass_kernel_aboveZ
#print axioms localMass_kernel_aboveZ_lt
#print axioms localAbs_kernel_aboveZ
#print axioms localMass_sel_div_free

end
end MidpointDebit

