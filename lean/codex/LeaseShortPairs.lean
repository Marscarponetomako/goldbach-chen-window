import Mathlib

namespace LeaseShortPairs

/-- Sum of the samples indexed by k for which the translate k+h reaches t. -/
def window (s shifts : Finset ℤ) (v : ℤ → ℝ) (t : ℤ) : ℝ :=
  ∑ k ∈ s, ∑ h ∈ shifts, if k + h = t then v k else 0

theorem window_mass (s shifts cover : Finset ℤ) (v : ℤ → ℝ)
    (hc : ∀ k ∈ s, ∀ h ∈ shifts, k + h ∈ cover) :
    ∑ t ∈ cover, window s shifts v t = (shifts.card : ℝ) * ∑ k ∈ s, v k := by
  classical
  unfold window
  rw [Finset.sum_comm]
  calc
    _ = ∑ k ∈ s, ∑ h ∈ shifts, ∑ t ∈ cover, (if k + h = t then v k else 0) := by
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ k ∈ s, ∑ _h ∈ shifts, v k := by
      refine Finset.sum_congr rfl (fun k hk => Finset.sum_congr rfl (fun h hh => ?_))
      simp [hc k hk h hh]
    _ = _ := by simp [Finset.mul_sum]

/-- Finite short-shift estimate, with zero extension outside s. -/
theorem short_shift_bound (s shifts cover : Finset ℤ) (v : ℤ → ℝ)
    (hc : ∀ k ∈ s, ∀ h ∈ shifts, k + h ∈ cover) :
    ((shifts.card : ℝ) * ∑ k ∈ s, v k) ^ 2 ≤
    (cover.card : ℝ) * ∑ t ∈ cover, (window s shifts v t) ^ 2 := by
  rw [← window_mass s shifts cover v hc]
  exact sq_sum_le_card_mul_sum_sq

/-- The common part of n and n+hq in a reduced class divides the short shift h. -/
theorem short_shift_gcd (n q h : ℕ) (hc : n.Coprime q) :
    Nat.gcd n (n + h * q) = Nat.gcd n h := by
  rw [Nat.add_comm n (h * q), Nat.gcd_add_self_right]
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    have hg : (Nat.gcd n (h * q)).Coprime q :=
      hc.coprime_dvd_left (Nat.gcd_dvd_left _ _)
    exact hg.dvd_of_dvd_mul_right (Nat.gcd_dvd_right _ _)
  · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _

theorem type_one_exponent :
    (392 / 697 : ℚ) + 7 / 32 + 7 / 32 = 1 - 1 / 11152 := by norm_num

open scoped ArithmeticFunction

/-- Vaughan's identity for an arbitrary smoothed Möbius part u
and an arbitrary low part v of the von Mangoldt function. -/
theorem vaughan_split (u v : ArithmeticFunction ℝ) :
    Λ = v + u * ArithmeticFunction.log - u * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * v
      + ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - u) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * (Λ - v) := by
  rw [← ArithmeticFunction.zeta_mul_vonMangoldt, sub_mul,
      ArithmeticFunction.coe_moebius_mul_coe_zeta]
  ring

/-- Two candidates in the same pair of classes cannot be closer than one period. -/
theorem unique_modulus {x y p r : ℕ} (hc : p.Coprime r)
    (hp : Nat.ModEq p x y) (hr : Nat.ModEq r x y)
    (hlen : |(y : ℤ) - x| < ((p * r : ℕ) : ℤ)) : x = y :=
  ((Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨hp, hr⟩).eq_of_abs_lt hlen

/-- Divisor form of the smoothed cofactor coefficient for m > 1. -/
noncomputable def gammaDiv (F : ℕ → ℝ) (m : ℕ) : ℝ :=
  -(∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) * F d)

theorem gamma_at_prime {p : ℕ} (hp : p.Prime) (F : ℕ → ℝ) (h1 : F 1 = 1) :
    gammaDiv F p = F p - 1 := by
  unfold gammaDiv
  have hn := Nat.sum_divisors_prime_pow
    (f := fun d => (ArithmeticFunction.moebius d : ℝ) * F d) (k := 1) hp
  simp only [pow_one] at hn
  rw [hn]
  simp [Finset.sum_range_succ, ArithmeticFunction.moebius_apply_prime hp, h1]
  ring

/-- Splitting the two periods costs at most the common divisor of the two sites. -/
theorem paired_gcd_dvd (p r m s : ℕ) :
    (p.gcd r) * (m.gcd s) ∣ (p * m).gcd (r * s) := by
  apply Nat.dvd_gcd
  · exact Nat.mul_dvd_mul (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_left ..)
  · exact Nat.mul_dvd_mul (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_right ..)

/-- Exact entrywise combination of the pair and the two linear errors. -/
theorem centered_pair (x y r s model : ℝ) :
    (x-r)*(y-s) = (x*y-model*r*s) - (x-r)*s - (y-s)*r + (model-1)*r*s := by
  ring

/-- Joint disjoint-bin bound. The row and column sums may have either sign. -/
theorem partition_bound {ι κ : Type*} (qs : Finset ι) (bins : Finset κ)
    (v : ι → κ → ℝ) :
    (∑ q ∈ qs, ∑ j ∈ bins, v q j) ^ 2 ≤ (qs.card : ℝ) *
      ((bins.card : ℝ) * ∑ q ∈ qs, ∑ j ∈ bins, v q j ^ 2) := by
  calc
    _ ≤ (qs.card : ℝ) * ∑ q ∈ qs, (∑ j ∈ bins, v q j) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    _ ≤ (qs.card : ℝ) * ∑ q ∈ qs, ((bins.card : ℝ) * ∑ j ∈ bins, v q j ^ 2) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun _ _ => sq_sum_le_card_mul_sum_sq))
        (by positivity)
    _ = _ := by congr 1; rw [← Finset.mul_sum]

end LeaseShortPairs

#print axioms LeaseShortPairs.short_shift_bound
#print axioms LeaseShortPairs.short_shift_gcd
#print axioms LeaseShortPairs.type_one_exponent
#print axioms LeaseShortPairs.vaughan_split
#print axioms LeaseShortPairs.unique_modulus
#print axioms LeaseShortPairs.gamma_at_prime
#print axioms LeaseShortPairs.paired_gcd_dvd
#print axioms LeaseShortPairs.centered_pair
#print axioms LeaseShortPairs.partition_bound
