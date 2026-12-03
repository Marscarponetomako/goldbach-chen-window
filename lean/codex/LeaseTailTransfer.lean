import Mathlib

namespace LeaseTailTransfer

/-- Center a nonnegative difference of two divisor weights after an upper
estimate on the corresponding weighted prime count. -/
theorem centered_difference {a b x m n k err : ℝ}
    (h : a - b ≤ k * x * (m - n) + err) :
    (a - x*m) - (b - x*n) ≤ (k-1)*x*(m-n) + err := by
  linarith only [h]

/-- For an odd crossing use the pointwise upper-minus-lower polynomial. -/
theorem odd_crossing {aLower aUpper mLower mUpper x k err : ℝ}
    (hu : 0 ≤ aUpper)
    (h : aUpper-aLower ≤ k*x*(mUpper-mLower)+err) :
    -(k*mUpper-(k-1)*mLower)*x-err ≤ aLower-x*mLower := by
  linarith only [hu,h]

/-- Conditioning a uniform residue on avoiding one different class
changes the probability of zero from 1/p to 1/(p-1). -/
theorem local_density {p : ℝ} (hp : 1 < p) :
    (1/p)/(1-1/p) = 1/(p-1) := by
  field_simp

theorem remaining_budget {u sparse balanced box rest : ℝ}
    (hs : -(160/1000000)*u ≤ sparse) (hb : -(1211/1000000)*u ≤ balanced)
    (hx : -(580/1000000)*u ≤ box) (hr : -(5049/1000000)*u ≤ rest) :
    -(7/1000)*u ≤ sparse+balanced+box+rest := by linarith

theorem cutoff_geometry :
    ((697:ℚ)/1600-4351/10000)/(1/20000)=21/2 ∧
    (2*(49:ℚ)/100+13/40)/3+1/20000 < 4351/10000 := by norm_num

/-- Add an independent divisibility indicator to obtain the shifted-prime density. -/
theorem augment_density {p : ℝ} (hp : 1 < p) :
    1/p + (1-1/p)/(p-1)^2 = 1/(p-1) := by
  field_simp
  ring

/-- Both lower polynomials are below the same roughness indicator. -/
theorem compare_lower_polynomials {high low rough upper : ℝ}
    (hl : low ≤ rough) (hu : rough ≤ upper) :
    low - (upper-high) ≤ high := by linarith

theorem reduced_outside_budget {u base debit outside : ℝ} (hu : 0 < u)
    (hb : (2038503/100000000 : ℝ)*u ≤ base)
    (hd : debit ≤ (2436057/1000000000 : ℝ)*u)
    (ho : -(1794/100000 : ℝ)*u ≤ outside) :
    0 < base-debit+outside := by linarith

/-- A lower sieve on the small primes can localize the whole nonnegative
gap without knowing the sign of either original sieve polynomial. -/
theorem localize_gap {h hy low : ℝ} (h0 : 0 ≤ hy)
    (hl : low ≤ 0) : h ≤ h - hy*low := by
  linarith only [mul_nonpos_of_nonneg_of_nonpos h0 hl]

/-- Center the lower sieve after an upper estimate on its nonnegative defect.
All four main terms here have already been put in the same units. -/
theorem unmarked_centered {rough defect model v low high ratio : ℝ}
    (hR : low ≤ rough) (hD : defect ≤ ratio*(v-model))
    (hM : high ≤ model) (hK : 1 ≤ ratio) :
    -(v-low+(ratio-1)*(v-high)) ≤ rough-defect-model := by
  nlinarith only [hR,hD,mul_nonneg (sub_nonneg.mpr hK) (sub_nonneg.mpr hM)]

section DivisibilityMoments

variable {ι : Type*} [DecidableEq ι]

/-- Expand the product of centered divisibility indicators over the deleted coordinates. -/
theorem centered_product (s : Finset ι) (hit density : ι → ℝ) :
    ∏ i ∈ s, (hit i - density i) =
      ∑ j ∈ s.powerset, (∏ i ∈ j, -density i) * ∏ i ∈ s \ j, hit i := by
  simpa only [sub_eq_add_neg, add_comm] using Finset.prod_add (fun i => -density i) hit s

/-- If two tables have the same margins on every face obtained by forgetting
one coordinate, their entire difference is determined by the all-hit cell. -/
theorem difference_of_equal_margins (f g : Finset ι → ℝ)
    (h : ∀ (j : Finset ι) (i : ι), i ∉ j →
      f j + f (insert i j) = g j + g (insert i j)) (j : Finset ι) :
    f j - g j = (-1 : ℝ)^j.card * (f ∅ - g ∅) := by
  induction j using Finset.induction_on with
  | empty => simp
  | @insert i j hi ih =>
    rw [Finset.card_insert_of_notMem hi, pow_succ]
    linarith only [h j i hi, ih]

/-- Cell mass in units of the all-hit probability of the independent model.
The set j records the missed coordinates. -/
noncomputable def tiltedCell (odds : ι → ℝ) (shift : ℝ) (j : Finset ι) : ℝ :=
  (∏ i ∈ j, odds i) + (-1 : ℝ)^j.card * shift

theorem tilt_preserves_margins (odds : ι → ℝ) (shift : ℝ)
    (j : Finset ι) (i : ι) (hi : i ∉ j) :
    tiltedCell odds shift j + tiltedCell odds shift (insert i j) =
      tiltedCell odds 0 j + tiltedCell odds 0 (insert i j) := by
  simp only [tiltedCell, Finset.card_insert_of_notMem hi, pow_succ]
  ring

/-- The allowable all-hit shift is exactly [-1, minimum odds]. -/
theorem tilt_nonnegative_iff (odds : ι → ℝ) (hOdds : ∀ i, 1 ≤ odds i)
    (shift : ℝ) : (∀ j, 0 ≤ tiltedCell odds shift j) ↔
    -1 ≤ shift ∧ ∀ i, shift ≤ odds i := by
  constructor
  · intro h
    constructor
    · have h0 := h ∅
      simp [tiltedCell] at h0
      linarith
    · intro i
      have hi := h {i}
      simp [tiltedCell] at hi
      linarith
  · rintro ⟨hl, hu⟩ j
    have hprod : 1 ≤ ∏ i ∈ j, odds i := Finset.one_le_prod₀ (fun i _ => hOdds i)
    rcases Nat.even_or_odd j.card with he | ho
    · simp only [tiltedCell, he.neg_one_pow, one_mul]
      linarith
    · obtain ⟨i, hi⟩ : j.Nonempty := by
        by_contra! h
        simp [h] at ho
      have heprod := Finset.one_le_prod₀ (s := j.erase i) (f := odds) (fun k _ => hOdds k)
      have hmul := mul_le_mul_of_nonneg_left heprod (le_trans (by norm_num) (hOdds i))
      rw [mul_one, mul_comm, Finset.prod_erase_mul _ _ hi] at hmul
      simp only [tiltedCell, ho.neg_one_pow, neg_one_mul]
      linarith only [hu i, hmul]

end DivisibilityMoments

/-- Count all moduli on which two distinct candidate exceptions agree. -/
theorem collision_multiplicity (moduli : Finset ℕ) {u v : ℕ} (huv : u < v) :
    (moduli.filter (fun m => u % m = v % m)).card ≤ (v-u).divisors.card := by
  apply Finset.card_le_card
  intro m hm
  exact Nat.mem_divisors.mpr
    ⟨(Nat.modEq_iff_dvd' huv.le).mp (Finset.mem_filter.mp hm).2, by omega⟩

/-- Absorb the contribution from distinct candidates after the second-moment estimate. -/
theorem absorb_collisions {bad level scale loss divisorBound : ℝ}
    (hb : 0 < bad) (hs : 0 < scale)
    (h : bad^2 * scale^2 ≤ loss * scale * level *
      (level * bad + bad^2 * divisorBound))
    (hgap : 2 * loss * level * divisorBound ≤ scale) :
    bad * scale ≤ 2 * loss * level^2 := by
  have hbscale := mul_pos hb hs
  apply le_of_mul_le_mul_right (a := bad * scale) _ hbscale
  nlinarith only [h, mul_nonneg (sq_nonneg bad)
    (mul_nonneg hs.le (sub_nonneg.mpr hgap))]

theorem exceptional_exponents :
    2 * (49 / 100 : ℚ) - 697 / 800 = 87 / 800 ∧
    2 * (39 / 80 : ℚ) - 697 / 800 = 83 / 800 := by norm_num

end LeaseTailTransfer
