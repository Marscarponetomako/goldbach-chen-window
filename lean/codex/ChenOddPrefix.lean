import Mathlib

namespace ChenOddPrefix

/-- The exact density of numbers avoiding every remaining prime. With 0-1 inputs
this is also the pointwise indicator of avoiding the prime divisors in the list. -/
def exactValue {α : Type*} (g : α → ℝ) : List α → ℝ
  | [] => 1
  | p :: ps => (1 - g p) * exactValue g ps

/-- Lower and upper inclusion-exclusion polynomials. In an upper polynomial the
next chosen prime has odd position; its whole subtree may be omitted.
The list of already chosen primes is reversed. The input supplies the prime order. -/
def bounds {α : Type*} (allow : List α → α → Bool) (g : α → ℝ)
    (chosen : List α) : List α → ℝ × ℝ
  | [] => (1, 1)
  | p :: ps =>
    let skip := bounds allow g chosen ps
    let take := bounds allow g (p :: chosen) ps
    (skip.1 - g p * take.2,
     if allow chosen p then skip.2 - g p * take.1 else skip.2)

theorem exact_nonneg {α : Type*} (g : α → ℝ) (h : ∀ p, g p ≤ 1) (ps : List α) :
    0 ≤ exactValue g ps := by
  induction ps with
  | nil => simp [exactValue]
  | cons p ps ih => exact mul_nonneg (sub_nonneg.mpr (h p)) ih

theorem sieve_sandwich {α : Type*} (allow : List α → α → Bool) (g : α → ℝ)
    (hg : ∀ p, 0 ≤ g p ∧ g p ≤ 1) (ps chosen : List α) :
    (bounds allow g chosen ps).1 ≤ exactValue g ps ∧
      exactValue g ps ≤ (bounds allow g chosen ps).2 := by
  induction ps generalizing chosen with
  | nil => simp [bounds, exactValue]
  | cons p ps ih =>
    obtain ⟨hsl, hsu⟩ := ih chosen
    obtain ⟨htl, htu⟩ := ih (p :: chosen)
    have heq : (1 - g p) * exactValue g ps = exactValue g ps - g p * exactValue g ps := by ring
    simp only [bounds, exactValue, heq]
    constructor
    · exact sub_le_sub hsl (mul_le_mul_of_nonneg_left htu (hg p).1)
    · split
      · exact sub_le_sub hsu (mul_le_mul_of_nonneg_left htl (hg p).1)
      · exact (sub_le_self _ (mul_nonneg (hg p).1
          (exact_nonneg g (fun q => (hg q).2) ps))).trans hsu

/-- At the first stopped odd prefix the loss is at most its density times the
exact remaining sieve product, even when the lower tail can be negative. -/
theorem stop_price {α : Type*} (allow : List α → α → Bool) (g : α → ℝ)
    (hg : ∀ p, 0 ≤ g p ∧ g p ≤ 1) (tail pref : List α) (w : ℝ) (hw : 0 ≤ w) :
    w * (bounds allow g pref tail).1 ≤ w * exactValue g tail :=
  mul_le_mul_of_nonneg_left (sieve_sandwich allow g hg tail pref).1 hw

/-- The natural-number thresholds represent the ceiling of the strict Rosser
level and the floor of the weak third-prefix cap. -/
def allowThird (mark level cap : ℕ) (chosen : List ℕ) (p : ℕ) : Bool :=
  decide (mark * chosen.prod * p^3 < level ∧
    (chosen.length ≠ 2 ∨ mark * chosen.prod * p ≤ cap))

def divisorValue (n p : ℕ) : ℝ := if p ∣ n then 1 else 0

theorem divisor_indicator (n : ℕ) (ps : List ℕ) :
    exactValue (divisorValue n) ps =
      (if ps.any (fun p => decide (p ∣ n)) then (0 : ℝ) else 1) := by
  induction ps with
  | nil => simp [exactValue]
  | cons p ps ih =>
    by_cases hp : p ∣ n <;> simp [exactValue, divisorValue, hp, ih]

/-- A pointwise upper sieve for the actual divisors of n, with the third cap. -/
theorem integer_upper_sieve (n mark level cap : ℕ) (ps : List ℕ) :
    (if ps.any (fun p => decide (p ∣ n)) then (0 : ℝ) else 1) ≤
      (bounds (allowThird mark level cap) (divisorValue n) [] ps).2 := by
  rw [← divisor_indicator]
  exact (sieve_sandwich _ _ (fun p => by
    by_cases hp : p ∣ n <;> simp [divisorValue, hp]) ps []).2

theorem remaining_factors_slack :
    (697:ℚ)/1600-4351/10000=21/40000 ∧
    (4351:ℚ)/10000+1/2000<697/1600 ∧
    (2*(49:ℚ)/100+13/40)/3<4351/10000 := by norm_num

/-- The two algebraic estimates used to enclose the prefix integral. -/
theorem ordered_product_lower (u i j : ℝ) (hi : 0 ≤ i) (hj : 0 ≤ j) :
    u * (u-(i+j)) ≤ (u-i)*(u-j) := by
  nlinarith [mul_nonneg hi hj]

theorem integrated_third_factor (u g w : ℝ) (ha : 0 < g+w) (hb : 0 < u+w) :
    1/(g+w) - 3/(u+w) = 2*((u-3*g)/2-w)/((g+w)*(u+w)) := by
  field_simp [ne_of_gt ha, ne_of_gt hb]
  ring

/-- An upper bound on the three leading factors passes to divisors. -/
theorem top_three_le {mark a b c x y z cut : ℕ} (ha : a ≤ x)
    (hb : b ≤ y) (hc : c ≤ z) (hcut : mark*x*y*z ≤ cut) :
    mark*a*b*c ≤ cut :=
  (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left mark ha) hb) hc).trans hcut

theorem suffix_log_lower {head tail loss : ℝ}
    (hcap : head ≤ 4351/10000) (hhigh : 697/1600-loss ≤ head+tail) :
    21/40000-loss ≤ tail := by linarith

#print axioms sieve_sandwich
#print axioms stop_price
#print axioms integer_upper_sieve

/-- Sum the exact residual products at the first stopped branch.  The two
coordinates correspond to a lower and an upper initial sieve. -/
def stoppedMass {α : Type*} (allow : List α → α → Bool) (g : α → ℝ)
    (chosen : List α) : List α → ℝ × ℝ
  | [] => (0, 0)
  | p :: ps =>
    let skip := stoppedMass allow g chosen ps
    let take := stoppedMass allow g (p :: chosen) ps
    (skip.1 + g p * take.2,
     skip.2 + g p * (if allow chosen p then take.1 else exactValue g ps))

theorem stoppedMass_eq_gaps {α : Type*} (allow : List α → α → Bool)
    (g : α → ℝ) (ps chosen : List α) :
    stoppedMass allow g chosen ps =
      (exactValue g ps - (bounds allow g chosen ps).1,
       (bounds allow g chosen ps).2 - exactValue g ps) := by
  induction ps generalizing chosen with
  | nil => simp [stoppedMass, bounds, exactValue]
  | cons p ps ih =>
    cases h : allow chosen p <;>
      simp [stoppedMass, bounds, exactValue, h, ih, Prod.ext_iff] <;>
      constructor <;> ring

end ChenOddPrefix
