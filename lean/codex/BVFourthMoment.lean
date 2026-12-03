import Mathlib

namespace BVFourthMoment

/-- Power sums of a list of real numbers. -/
def powerSum (k : ℕ) : List ℝ → ℝ
  | [] => 0
  | x :: xs => x ^ k + powerSum k xs

/-- Each term picks k distinct positions in their original order. -/
def elementary : List ℝ → ℕ → ℝ
  | [], 0 => 1
  | [], _ + 1 => 0
  | _ :: _, 0 => 1
  | x :: xs, k + 1 => elementary xs (k + 1) + x * elementary xs k

@[simp] theorem elementary_zero (xs : List ℝ) : elementary xs 0 = 1 := by
  cases xs <;> rfl

@[simp] theorem elementary_one (xs : List ℝ) : elementary xs 1 = xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [elementary, ih, add_comm]

theorem newton_identities (xs : List ℝ) :
    xs.sum ^ 2 - powerSum 2 xs = 2 * elementary xs 2 ∧
    xs.sum ^ 3 - 3 * xs.sum * powerSum 2 xs + 2 * powerSum 3 xs =
      6 * elementary xs 3 ∧
    xs.sum ^ 4 - 6 * xs.sum ^ 2 * powerSum 2 xs + 3 * (powerSum 2 xs) ^ 2 +
      8 * xs.sum * powerSum 3 xs - 6 * powerSum 4 xs = 24 * elementary xs 4 := by
  induction xs with
  | nil => norm_num [powerSum, elementary]
  | cons x xs ih =>
    obtain ⟨h₂, h₃, h₄⟩ := ih
    simp only [List.sum_cons, powerSum, elementary, elementary_one]
    constructor
    · linear_combination h₂
    constructor
    · linear_combination h₃ + 3 * x * h₂
    · linear_combination h₄ + 4 * x * h₃

private theorem squares_nonneg (xs : List ℝ) : 0 ≤ powerSum 2 xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact add_nonneg (sq_nonneg x) ih

private theorem sum_cross_squares (s : ℝ) (xs : List ℝ) :
    0 ≤ s ^ 2 * powerSum 2 xs + 2 * s * powerSum 3 xs + powerSum 4 xs := by
  induction xs with
  | nil => simp [powerSum]
  | cons x xs ih =>
    simp only [powerSum]
    nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg (s + x))]

private theorem fourth_power_sum_le (xs : List ℝ) :
    powerSum 4 xs ≤ (powerSum 2 xs) ^ 2 := by
  induction xs with
  | nil => simp [powerSum]
  | cons x xs ih =>
    simp only [powerSum]
    nlinarith [mul_nonneg (sq_nonneg x) (squares_nonneg xs)]

/-- The elementary symmetric sum on the right retains its sign. -/
theorem fourth_le_distinct (xs : List ℝ) :
    xs.sum ^ 4 ≤ 48 * elementary xs 4 + 114 * (powerSum 2 xs) ^ 2 := by
  have hn := (newton_identities xs).2.2
  have hc := sum_cross_squares xs.sum xs
  have hf := fourth_power_sum_le xs
  nlinarith [sq_nonneg (xs.sum ^ 2 - 10 * powerSum 2 xs)]

/-- Finite form of the reduction for the maximum over a class in each row. -/
theorem block_bound {ι : Type*} (s : Finset ι) (M C B : ι → ℝ)
    (hM : ∀ i ∈ s, 0 ≤ M i)
    (hrow : ∀ i ∈ s, M i ^ 4 ≤ 48 * C i + 114 * B i) :
    (∑ i ∈ s, M i) ^ 4 ≤ (s.card : ℝ) ^ 3 *
      (48 * (∑ i ∈ s, C i) + 114 * (∑ i ∈ s, B i)) := by
  calc
    _ ≤ (s.card : ℝ) ^ 3 * ∑ i ∈ s, M i ^ 4 :=
      pow_sum_le_card_mul_sum_pow hM 3
    _ ≤ (s.card : ℝ) ^ 3 * ∑ i ∈ s, (48 * C i + 114 * B i) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hrow) (by positivity)
    _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

/-- Centered weights in the progression 1 ≤ n ≤ X, n ≡ a mod q. -/
noncomputable def progressionWeights (X q a : ℕ) : List ℝ :=
  ((((List.range X).map Nat.succ).filter (fun n => n % q == a % q)).map
    (fun n => ArithmeticFunction.vonMangoldt n - (q : ℝ) / (q.totient : ℝ)))

/-- A choice of one reduced residue per modulus may depend arbitrarily on q,
including a choice attaining the maximum. -/
theorem progression_block (X : ℕ) (s : Finset ℕ) (classes : ℕ → Finset ℕ)
    (a : ℕ → ℕ) (ha : ∀ q ∈ s, a q ∈ classes q) :
    (∑ q ∈ s, |(progressionWeights X q (a q)).sum|) ^ 4 ≤
      (s.card : ℝ) ^ 3 *
        (48 * (∑ q ∈ s, ∑ b ∈ classes q, elementary (progressionWeights X q b) 4) +
         114 * (∑ q ∈ s, ∑ b ∈ classes q, (powerSum 2 (progressionWeights X q b)) ^ 2)) := by
  apply block_bound
  · intro q _
    exact abs_nonneg _
  · intro q hq
    rw [show |(progressionWeights X q (a q)).sum| ^ 4 =
      (progressionWeights X q (a q)).sum ^ 4 by
        rw [← abs_pow, abs_of_nonneg (by positivity)]]
    calc
      _ ≤ ∑ b ∈ classes q, (progressionWeights X q b).sum ^ 4 :=
        Finset.single_le_sum (fun b _ => by positivity) (ha q hq)
      _ ≤ ∑ b ∈ classes q, (48 * elementary (progressionWeights X q b) 4 +
          114 * (powerSum 2 (progressionWeights X q b)) ^ 2) :=
        Finset.sum_le_sum (fun b _ => fourth_le_distinct (progressionWeights X q b))
      _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

/-- A nonzero coefficient at m with a prime factor larger than B rules out
the split in which both convolution factors have support in [1,B]. -/
theorem no_balanced_split {m p u v B : ℕ} (hp : p.Prime) (hd : p ∣ m)
    (hu : 0 < u) (hv : 0 < v) (huB : u ≤ B) (hvB : v ≤ B) (hlt : B < p) :
    m ≠ u * v := by
  intro h
  rw [h] at hd
  rcases hp.dvd_mul.mp hd with hpu | hpv
  · exact (not_le_of_gt hlt) ((Nat.le_of_dvd hu hpu).trans huB)
  · exact (not_le_of_gt hlt) ((Nat.le_of_dvd hv hpv).trans hvB)

/-- Fixing the common product of two ordered pairs leaves two free entries. -/
def productFiberEquiv {G : Type*} [Group G] (η : G) :
    {v : (G × G) × (G × G) // v.1.1 * v.1.2 = η ∧ v.2.1 * v.2.2 = η} ≃ G × G where
  toFun v := (v.val.1.1, v.val.2.1)
  invFun t := ⟨((t.1, t.1⁻¹ * η), (t.2, t.2⁻¹ * η)), by simp⟩
  left_inv := by
    rintro ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,h₁,h₂⟩
    change a * b = η at h₁
    change c * d = η at h₂
    have hb : a⁻¹ * η = b := by rw [← h₁]; simp
    have hd : c⁻¹ * η = d := by rw [← h₂]; simp
    apply Subtype.ext
    exact Prod.ext (Prod.ext rfl hb) (Prod.ext rfl hd)
  right_inv := by rintro ⟨a,b⟩; rfl

theorem product_fiber_card {G : Type*} [Group G] [Fintype G] [DecidableEq G] (η : G) :
    Fintype.card {v : (G × G) × (G × G) // v.1.1 * v.1.2 = η ∧ v.2.1 * v.2.2 = η}
      = (Fintype.card G) ^ 2 := by
  rw [Fintype.card_congr (productFiberEquiv η), Fintype.card_prod, pow_two]

end BVFourthMoment

#print axioms BVFourthMoment.fourth_le_distinct
#print axioms BVFourthMoment.block_bound
#print axioms BVFourthMoment.progression_block
#print axioms BVFourthMoment.no_balanced_split
#print axioms BVFourthMoment.product_fiber_card
