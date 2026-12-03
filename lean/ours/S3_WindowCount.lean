import Mathlib

/-!
# §3 — 真实窗计数：筛余项恒等式与 `R₂(I)`

Formalization of the finite, exact part of §3 of `逐偶数陈氏筛-单侧余项.html`:

* the exact identity for the signed remainder `E = ∑ λ_d r_d` in terms of the window counts
  `r_m = #{n ∈ 𝒜 : m ∣ n} − X₀/φ(m)`;
* the one-mark weight `W(n) = 1 − ½ #{ℓ ∣ n : ℓ < y}` and the pointwise bound
  `W(n) ≤ 1_{ω(n) ≤ 2} + ½·1_{ω(n) = 3, exactly one small factor}` (the `P₂`/triple split of §1);
* the link with the real window count `R₂(I)`: for `𝒜 = {N − p : p ∈ I prime}` the number of
  elements of `𝒜` with at most two prime factors is exactly `R₂(I)`.

No analytic input is used; the statements are exact counting identities.
-/

namespace S3WindowCount

/-! ### 1. The exact sieve remainder -/

/-- The window count error `r_m = #{n ∈ 𝒜 : m ∣ n} − X₀/φ(m)` of §3. -/
noncomputable def r (𝒜 : Finset ℕ) (X₀ : ℝ) (φ : ℕ → ℝ) (m : ℕ) : ℝ :=
  ((𝒜.filter (fun n => m ∣ n)).card : ℝ) - X₀ / φ m

/-- The fundamental identity: the signed sieve remainder is the sum of the sieve weights over
`𝒜` minus the local density term. -/
theorem sieve_remainder_identity (𝒜 D : Finset ℕ) (lam : ℕ → ℝ) (X₀ : ℝ) (φ : ℕ → ℝ) :
    ∑ d ∈ D, lam d * r 𝒜 X₀ φ d =
      (∑ n ∈ 𝒜, ∑ d ∈ D.filter (fun d => d ∣ n), lam d) - X₀ * ∑ d ∈ D, lam d / φ d := by
  have h1 : ∑ d ∈ D, lam d * ((𝒜.filter (fun n => d ∣ n)).card : ℝ) =
      ∑ n ∈ 𝒜, ∑ d ∈ D.filter (fun d => d ∣ n), lam d := by
    calc ∑ d ∈ D, lam d * ((𝒜.filter (fun n => d ∣ n)).card : ℝ)
        = ∑ d ∈ D, ∑ n ∈ 𝒜, lam d * (if d ∣ n then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => ?_
            split_ifs <;> ring
      _ = ∑ n ∈ 𝒜, ∑ d ∈ D, lam d * (if d ∣ n then (1 : ℝ) else 0) := Finset.sum_comm
      _ = ∑ n ∈ 𝒜, ∑ d ∈ D.filter (fun d => d ∣ n), lam d := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun d _ => ?_
            split_ifs <;> ring
  unfold r
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [h1]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  ring

/-! ### 2. The one-mark weight and the `P₂`/triple split -/

/-- The one-mark weight `W(n) = 1 − ½ #{ℓ ∣ n : z ≤ ℓ < y}`; for a `z`-rough `n` the marked
primes are exactly the prime factors below `y`. -/
noncomputable def oneMark (n y : ℕ) : ℝ :=
  1 - (1 / 2) * ((n.primeFactors.filter (fun p => p < y)).card : ℝ)

private theorem two_sub_small_le {n y : ℕ} (hsq : Squarefree n) (hn : 2 ≤ n) (hy : 1 ≤ y)
    (hcube : n < y ^ 3) :
    (2 : ℤ) - ((n.primeFactors.filter (fun p => p < y)).card : ℤ) ≤
      (if 0 < n.primeFactors.card ∧ n.primeFactors.card ≤ 2 then (2 : ℤ) else 0) +
      (if n.primeFactors.card = 3 ∧ (n.primeFactors.filter (fun p => p < y)).card = 1
        then (1 : ℤ) else 0) := by
  classical
  let s := n.primeFactors
  let big := s.filter (fun p => ¬ p < y)
  have hprod : (∏ p ∈ s, p) = n := Nat.prod_primeFactors_of_squarefree hsq
  have hnon : 0 < s.card := by
    by_contra! h
    have hempty : s = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hempty] at hprod
    simp at hprod
    omega
  have hbigprod : y ^ big.card ≤ n := calc
    y ^ big.card = ∏ _p ∈ big, y := by simp
    _ ≤ ∏ p ∈ big, p := Finset.prod_le_prod fun p hp =>
      le_of_not_gt (Finset.mem_filter.mp hp).2
    _ ≤ ∏ p ∈ s, p := Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _)
      (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_le)
    _ = n := hprod
  have hbig : big.card ≤ 2 := by
    by_contra! h
    have hp : y ^ 3 ≤ y ^ big.card := Nat.pow_le_pow_right hy (by omega)
    omega
  have hsplit : (s.filter (fun p => p < y)).card + big.card = s.card :=
    Finset.card_filter_add_card_filter_not ..
  change (2 : ℤ) - ((s.filter (fun p => p < y)).card : ℤ) ≤ _
  change _ ≤ (if 0 < s.card ∧ s.card ≤ 2 then (2 : ℤ) else 0) +
    (if s.card = 3 ∧ (s.filter (fun p => p < y)).card = 1 then (1 : ℤ) else 0)
  split_ifs <;> omega

/-- The pointwise weight bound of §1: outside the `P₂` numbers the positive weight is
supported on triples with exactly one marked prime. -/
theorem oneMark_le_indicator {n y : ℕ} (hsq : Squarefree n) (hn : 2 ≤ n) (hy : 1 ≤ y)
    (hcube : n < y ^ 3) :
    oneMark n y ≤
      (if 0 < n.primeFactors.card ∧ n.primeFactors.card ≤ 2 then (1 : ℝ) else 0) +
      (1 / 2) * (if n.primeFactors.card = 3 ∧
        (n.primeFactors.filter (fun p => p < y)).card = 1 then (1 : ℝ) else 0) := by
  have h := two_sub_small_le hsq hn hy hcube
  have hR : (2 : ℝ) - ((n.primeFactors.filter (fun p => p < y)).card : ℝ) ≤
      (if 0 < n.primeFactors.card ∧ n.primeFactors.card ≤ 2 then (2 : ℝ) else 0) +
      (if n.primeFactors.card = 3 ∧ (n.primeFactors.filter (fun p => p < y)).card = 1
        then (1 : ℝ) else 0) := by
    have hc : (((2 : ℤ) - ((n.primeFactors.filter (fun p => p < y)).card : ℤ) : ℤ) : ℝ) ≤
        (((if 0 < n.primeFactors.card ∧ n.primeFactors.card ≤ 2 then (2 : ℤ) else 0) +
          (if n.primeFactors.card = 3 ∧ (n.primeFactors.filter (fun p => p < y)).card = 1
            then (1 : ℤ) else 0) : ℤ) : ℝ) := Int.cast_le.mpr h
    push_cast at hc
    exact hc
  unfold oneMark
  split_ifs at hR ⊢ <;> linarith

/-! ### 3. The real window count `R₂(I)` -/

/-- The set `𝒜` of §3: the values `N − p` for primes `p ∈ I`. -/
def windowSet (N : ℕ) (I : Finset ℕ) : Finset ℕ :=
  (I.filter (fun p => p.Prime)).image (fun p => N - p)

/-- `R₂(I)`: the primes `p ∈ I` with `Ω(N − p) ≤ 2`. -/
def R2 (N : ℕ) (I : Finset ℕ) : ℕ :=
  (I.filter (fun p => p.Prime ∧ ArithmeticFunction.cardFactors (N - p) ≤ 2)).card

/-- The `P₂` part of `𝒜` is exactly `R₂(I)`. -/
theorem card_filter_windowSet_eq_R2 (N : ℕ) (I : Finset ℕ) (hI : ∀ p ∈ I, p ≤ N) :
    ((windowSet N I).filter (fun n => ArithmeticFunction.cardFactors n ≤ 2)).card = R2 N I := by
  unfold windowSet R2
  rw [Finset.filter_image, Finset.card_image_of_injOn]
  · congr 1
    ext p
    simp only [Finset.mem_filter]
    tauto
  · intro p hp q hq h
    simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
    have h' : N - p = N - q := h
    have hpN : p ≤ N := hI p hp.1.1
    have hqN : q ≤ N := hI q hq.1.1
    omega

theorem primeFactors_card_pos {n : ℕ} (hn : 2 ≤ n) : 0 < n.primeFactors.card := by
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  exact Finset.card_pos.mpr ⟨p, hp.mem_primeFactors hdvd (by omega : n ≠ 0)⟩

/-- The weighted window count is bounded by `R₂(I)` plus half of the exceptional triples. -/
theorem weighted_window_le {N y : ℕ} {I : Finset ℕ} (hI : ∀ p ∈ I, p ≤ N) (hy : 1 ≤ y)
    (hsq : ∀ n ∈ windowSet N I, Squarefree n) (hn2 : ∀ n ∈ windowSet N I, 2 ≤ n)
    (hcube : ∀ n ∈ windowSet N I, n < y ^ 3)
    (hΩ : ∀ n ∈ windowSet N I, ArithmeticFunction.cardFactors n = n.primeFactors.card) :
    ∑ n ∈ windowSet N I, oneMark n y ≤
      (R2 N I : ℝ) + (1 / 2) * (((windowSet N I).filter (fun n => n.primeFactors.card = 3 ∧
        (n.primeFactors.filter (fun p => p < y)).card = 1)).card : ℝ) := by
  let S := windowSet N I
  let P₁ : ℕ → Prop := fun n => 0 < n.primeFactors.card ∧ n.primeFactors.card ≤ 2
  let P₂ : ℕ → Prop := fun n => n.primeFactors.card = 3 ∧
    (n.primeFactors.filter (fun p => p < y)).card = 1
  have hsum : ∑ n ∈ S, oneMark n y ≤
      ∑ n ∈ S, ((if P₁ n then (1 : ℝ) else 0) + (1 / 2) * (if P₂ n then (1 : ℝ) else 0)) :=
    Finset.sum_le_sum fun n hn => oneMark_le_indicator (hsq n hn) (hn2 n hn) hy (hcube n hn)
  rw [Finset.sum_add_distrib] at hsum
  have h1 : ∑ n ∈ S, (if P₁ n then (1 : ℝ) else 0) = ((S.filter P₁).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> simp
  have h2 : ∑ n ∈ S, (1 / 2) * (if P₂ n then (1 : ℝ) else 0) =
      (1 / 2) * ((S.filter P₂).card : ℝ) := by
    rw [← Finset.mul_sum, Finset.card_filter, Nat.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> ring
  have hfilt : S.filter P₁ = S.filter (fun n => ArithmeticFunction.cardFactors n ≤ 2) := by
    refine Finset.filter_congr fun n hn => ?_
    rw [hΩ n hn]
    exact ⟨fun h => h.2, fun h => ⟨primeFactors_card_pos (hn2 n hn), h⟩⟩
  have hR2 : ((S.filter P₁).card : ℝ) = (R2 N I : ℝ) := by
    rw [hfilt, card_filter_windowSet_eq_R2 N I hI]
  rw [h1, h2, hR2] at hsum
  exact hsum

#print axioms sieve_remainder_identity
#print axioms oneMark_le_indicator
#print axioms card_filter_windowSet_eq_R2
#print axioms weighted_window_le

end S3WindowCount
