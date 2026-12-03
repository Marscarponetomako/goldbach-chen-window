import Mathlib

/-! Certificates for the one-mark Chen inequality. The signed sieve remainder and the
analytic limiting inequalities are identified in the companion proof. All arithmetic
in the two quadrature sums is exact, with each sampled value rounded upwards. -/
namespace ChenSwitchCertificate

def k : ℚ := 3/32
def b : ℚ := 1/3
def c : ℚ := 39/80
def steps : ℕ := 1024
def scale : ℕ := 100000000

def roundedUp (x : ℚ) : ℤ := ⌈x * scale⌉
def upperLog (x : ℚ) : ℚ :=
  let u := (x-1)/(x+1)
  2*(u+u^3/3+u^5/(5*(1-u^2)))

def correctionSample (i : ℕ) : ℤ :=
  let stop := c/k-1
  let s := 3+(stop-3)*((i:ℚ)+1)/steps
  let x := s-3
  roundedUp ((k/(c-k*s)-1/s)*x^2/(c*(4+2*x)))

def switchSample (i : ℕ) : ℤ :=
  let t := k+(b-k)*(i:ℚ)/steps
  roundedUp (upperLog (2-3*t)/(t*(1-t)))

def meshSum (sample : ℕ → ℤ) : ℤ :=
  (List.range steps).foldl (fun acc i => acc+sample i) 0

#guard meshSum correctionSample == 9160193469
#guard meshSum switchSample == 226552183780

theorem rational_budget :
    (39:ℝ)/80 < (697/800)*(14/25) ∧
    (13617:ℝ)/10000 - 1074/10000 - (40/17)*(5301/10000) > 7/1000 ∧
    (7:ℝ)/1000-1/200=1/500 := by norm_num

/-- Three large factors already exceed the available product. -/
theorem second_factor_small_of_four {a q r s y : ℕ}
    (ha : 1 ≤ a) (hqr : q ≤ r) (hrs : r ≤ s)
    (hn : a*q*r*s < y^3) : q < y := by
  by_contra! hy
  have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha hy)
    (hy.trans hqr)) ((hy.trans hqr).trans hrs)
  simp only [one_mul] at h
  rw [pow_succ, pow_two] at hn
  omega

theorem largest_factor_bound {N p q r s : ℝ}
    (hs' : s ≤ N^(12/25:ℝ)) (hp : p ≤ 5*N/8)
    (hq : 0 ≤ q*r) (hn : N-p=q*r*s) :
    3*N/8 ≤ (q*r)*N^(12/25:ℝ) := by
  have h := mul_le_mul_of_nonneg_left hs' hq
  linarith

/-- The cost bound for a nonnegative one-prime penalty at the old cutoff k=1/5. -/
theorem marginal_cost_slack :
    (40:ℝ)/17*(87/200-1/5)*((5/4)/(1-1/5)+5/24)<1 := by norm_num

theorem log_three_bound : Real.log 3 < (5:ℝ)/4 := by
  have h := Real.log_lt_log (show (0:ℝ)<3 by norm_num)
    (show (3:ℝ)<(5/4:ℝ)^5 by norm_num)
  rw [Real.log_pow] at h
  have q := Real.log_le_sub_one_of_pos (show (0:ℝ)<5/4 by norm_num)
  norm_num at h
  linarith

/-- Combine the dual character large-sieve bounds over the inducing cofactor.
Here the norm contraction from the coprimality mask can be applied inside each block. -/
theorem combine_conductor_energy (A B : Finset ℕ) (w : ℕ → ℝ)
    (Z : ℕ → ℕ → ℂ) (V : ℝ) (hw : ∀ e ∈ B, 0 ≤ w e)
    (hZ : ∀ e ∈ B, ∑ n ∈ A, ‖Z e n‖^2 ≤ V) :
    ∑ n ∈ A, ‖∑ e ∈ B, (w e:ℂ)*Z e n‖^2 ≤ (∑ e ∈ B, w e)^2 * V := by
  classical
  have point (n : ℕ) :
      ‖∑ e ∈ B, (w e:ℂ)*Z e n‖^2 ≤ (∑ e ∈ B, w e) * ∑ e ∈ B, w e * ‖Z e n‖^2 := by
    have ht := norm_sum_le B (fun e => (w e:ℂ)*Z e n)
    have hs : (∑ e ∈ B, ‖(w e:ℂ)*Z e n‖) = ∑ e ∈ B, w e*‖Z e n‖ := by
      apply Finset.sum_congr rfl
      intro e he
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw e he)]
    rw [hs] at ht
    apply (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
    exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul B hw
      (fun e he => mul_nonneg (hw e he) (sq_nonneg _)) (fun e _ => by ring_nf; rfl)
  calc
    _ ≤ ∑ n ∈ A, (∑ e ∈ B, w e) * ∑ e ∈ B, w e * ‖Z e n‖^2 :=
      Finset.sum_le_sum (fun n _ => point n)
    _ = (∑ e ∈ B, w e) * ∑ e ∈ B, w e * ∑ n ∈ A, ‖Z e n‖^2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ ≤ (∑ e ∈ B, w e) * ∑ e ∈ B, w e * V :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun e he =>
        mul_le_mul_of_nonneg_left (hZ e he) (hw e he))) (Finset.sum_nonneg hw)
    _ = _ := by rw [← Finset.sum_mul, pow_two, mul_assoc]

theorem exceptional_exponents :
    (1:ℝ)-697/800=103/800 ∧ 2*(39:ℝ)/80-697/800=83/800 := by norm_num

/-- For an actual squarefree integer the positive one-mark weight outside P₂
is supported on triples having exactly one small prime divisor. We double the
weight to avoid fractions. In the analytic application n is already z-rough. -/
theorem squarefree_chen_weight {n y : ℕ} (hsq : Squarefree n) (hn : 2 ≤ n)
    (hy : 1 ≤ y) (hcube : n < y^3) :
    let s := n.primeFactors
    let b := (s.filter (fun p => p < y)).card
    (2 : ℤ) - b ≤
      (if 1 ≤ s.card ∧ s.card ≤ 2 then (2 : ℤ) else 0) +
      (if s.card = 3 ∧ b = 1 then (1 : ℤ) else 0) := by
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
  have hbigprod : y^big.card ≤ n := calc
    _ = ∏ _p ∈ big, y := by simp
    _ ≤ ∏ p ∈ big, p := Finset.prod_le_prod fun p hp =>
      le_of_not_gt (Finset.mem_filter.mp hp).2
    _ ≤ ∏ p ∈ s, p := Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _)
      (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_le)
    _ = n := hprod
  have hbig : big.card ≤ 2 := by
    by_contra! h
    have hp : y^3 ≤ y^big.card := Nat.pow_le_pow_right hy (by omega)
    omega
  have hsplit : (s.filter (fun p => p < y)).card + big.card = s.card :=
    Finset.card_filter_add_card_filter_not ..
  change (2 : ℤ) - ((s.filter (fun p => p < y)).card : ℤ) ≤ _
  change _ ≤ (if 1 ≤ s.card ∧ s.card ≤ 2 then (2 : ℤ) else 0) +
    (if s.card = 3 ∧ (s.filter (fun p => p < y)).card = 1 then (1 : ℤ) else 0)
  split_ifs <;> omega

theorem conductor_order_slack :
    (39:ℝ)/80-697/1600=83/1600 ∧
    (697:ℝ)/1600-(39/80)*(7/8)=29/3200 ∧
    (697:ℝ)/1600-(39/80+1/25-3/32)=3/1600 ∧
    (697:ℝ)/800-39/80-1/10=227/800 := by norm_num

/-- The Schur estimate for the absolute Gram kernel on any finite set of bad values. -/
theorem schur_row_bound (A : Finset ℕ) (K : ℕ → ℕ → ℝ) (v : ℕ → ℝ) (M : ℝ)
    (hK : ∀ i ∈ A, ∀ j ∈ A, 0 ≤ K i j)
    (hsym : ∀ i j, K i j = K j i)
    (hrow : ∀ i ∈ A, ∑ j ∈ A, K i j ≤ M) :
    ∑ i ∈ A, ∑ j ∈ A, K i j * (v i * v j) ≤ M * ∑ i ∈ A, (v i)^2 := by
  have row : ∑ i ∈ A, ∑ j ∈ A, K i j * (v i)^2 ≤ M * ∑ i ∈ A, (v i)^2 := by
    simp_rw [← Finset.sum_mul]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hrow i hi) (sq_nonneg _)
  have col : ∑ i ∈ A, ∑ j ∈ A, K i j * (v j)^2 ≤ M * ∑ i ∈ A, (v i)^2 := by
    rw [Finset.sum_comm]
    simpa only [hsym] using row
  have h : ∑ i ∈ A, ∑ j ∈ A, 2 * (K i j * (v i * v j)) ≤
      ∑ i ∈ A, ∑ j ∈ A, (K i j * (v i)^2 + K i j * (v j)^2) := by
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    nlinarith [mul_nonneg (hK i hi j hj) (sq_nonneg (v i - v j))]
  simp_rw [← Finset.mul_sum, Finset.sum_add_distrib] at h
  linarith

/-- Absorption after evaluating the Gram estimate just on the exceptional set. -/
theorem absorb_exceptional {B t u v : ℝ} (ht : 0 < t) (hB : 0 ≤ B)
    (hv : v ≤ t/2) (h : B*t ≤ u+B*v) : B ≤ 2*u/t := by
  apply (le_div_iff₀ ht).2
  nlinarith [mul_nonneg hB (sub_nonneg.mpr hv)]

#print axioms second_factor_small_of_four
#print axioms rational_budget
#print axioms log_three_bound
#print axioms combine_conductor_energy
#print axioms squarefree_chen_weight
#print axioms schur_row_bound
end ChenSwitchCertificate
