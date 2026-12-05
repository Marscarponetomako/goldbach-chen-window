import MidpointDoubleSieve
import WorkbenchDivisorTuples
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The finite marked sieve on the actual midpoint window, §§2–3
Copyright 2026 Yanhao Huang and Contributors from the Goldbach Open Conjecture.
SPDX-License-Identifier: MIT

All the sums below are over the prescribed prime window. The outer factor is
removed from the set of prime divisors before counting auxiliary marks.
The two analytic estimates at the end refer separately to the initial sifted
set and the resulting explicit marked sum.
-/

namespace MidpointRows
open Finset MidpointWindow
open scoped Classical
noncomputable section

def x₀ : ℝ := 49/500
def rough (s : Finset ℕ) (z₀ : ℝ) := ∀ r ∈ s, z₀ ≤ (r : ℝ)

def pool (N q : ℕ) [Fact q.Prime] : Finset ℕ :=
  (range (N+1)).filter fun n =>
    (N-n).Prime ∧ inWindow N (N-n) ∧ Squarefree n ∧ (n : ZMod q) ∈ allowed N q

def seed (N q : ℕ) [Fact q.Prime] : Finset ℕ :=
  (pool N q).filter fun n => rough n.primeFactors ((N:ℝ)^x₀)

theorem admissible_eq (N q : ℕ) [Fact q.Prime] :
    admissible N q = (pool N q).filter (fun n : ℕ => rough n.primeFactors ((N:ℝ)^k)) := by
  classical
  ext n
  simp [admissible, pool, rough, and_assoc, and_left_comm, and_comm]

def outerMarks (N q n : ℕ) [Fact q.Prime] : Finset ℕ :=
  n.primeFactors.filter fun r => (N:ℝ)^x₀ ≤ (r:ℝ) ∧
    ((r:ℝ) < (N:ℝ)^k ∨
      (quadraticChar (ZMod q) (r : ZMod q) = -1 ∧ (r:ℝ) < (N:ℝ)^yStar))

def weight (N r : ℕ) : ℤ := if (r:ℝ) < (N:ℝ)^k then 1 else 2
def cofactorPrimes (n r : ℕ) := n.primeFactors.erase r
def rowCut (N r : ℕ) := min (r:ℝ) ((N:ℝ)^k)
def exponent (N r : ℕ) := Real.log r / Real.log N
def modified (N r : ℕ) : Prop := x₀ ≤ exponent N r ∧ exponent N r ≤ c/2
def aCut (N r : ℕ) := (N:ℝ)^((c-exponent N r)*u)
def wCut (N r : ℕ) := (N:ℝ)^((c-exponent N r)*z)
def auxiliary (N n r : ℕ) :=
  (cofactorPrimes n r).filter fun t : ℕ => aCut N r ≤ (t:ℝ) ∧ (t:ℝ) < wCut N r

/-- Twice the row majorant. Each unordered triple of distinct auxiliary
primes occurs once, including when the cofactor has more than three marks. -/
def twiceRow (N n r : ℕ) : ℤ :=
  if modified N r then
    if rough (cofactorPrimes n r) (aCut N r) then
      let j := (auxiliary N n r).card
      2 - (j:ℤ) + (j.choose 3 : ℤ)
    else 0
  else if rough (cofactorPrimes n r) (rowCut N r) then 2 else 0

private theorem cut_order {N r : ℕ} (hN : 2 ≤ N) (hr : 0 < r) (hm : modified N r) :
    aCut N r ≤ wCut N r ∧ wCut N r ≤ rowCut N r := by
  have hNr : (1:ℝ) < N := by exact_mod_cast hN
  have hrr : (0:ℝ) < r := by exact_mod_cast hr
  have he : (N:ℝ)^(exponent N r) = r := by
    rw [Real.rpow_def_of_pos (by linarith : (0:ℝ) < N), exponent,
      show Real.log N * (Real.log r / Real.log N) = Real.log r by field_simp [(Real.log_pos hNr).ne'],
      Real.exp_log hrr]
  have h₁ := hm.1
  have h₂ := hm.2
  unfold x₀ at h₁
  unfold c at h₂
  constructor
  · apply Real.rpow_le_rpow_of_exponent_le hNr.le
    unfold c u z; linarith
  · apply le_min
    · rw [← he]
      apply Real.rpow_le_rpow_of_exponent_le hNr.le
      unfold c z; linarith
    · apply Real.rpow_le_rpow_of_exponent_le hNr.le
      unfold c k z; linarith

private theorem twiceRow_nonneg (N n r : ℕ) : 0 ≤ twiceRow N n r := by
  unfold twiceRow
  split
  · split
    · dsimp only
      have h := triple_mark (auxiliary N n r).card
      split at h <;> omega
    · rfl
  · split <;> decide

private theorem tight_le {N n r : ℕ} (hN : 2 ≤ N) (hr : 0 < r)
    (h : rough (cofactorPrimes n r) (rowCut N r)) : 2 ≤ twiceRow N n r := by
  by_cases hm : modified N r
  · obtain ⟨ha,hw⟩ := cut_order hN hr hm
    have hh : rough (cofactorPrimes n r) (aCut N r) :=
      fun t ht => (ha.trans hw).trans (h t ht)
    have he : auxiliary N n r = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨hts,_,hlt⟩ := mem_filter.mp ht
      exact (not_lt_of_ge (hw.trans (h t hts))) hlt
    simp [twiceRow,hm,hh,he]
  · simp [twiceRow,hm,h]

def localDebit (N q n : ℕ) [Fact q.Prime] : ℤ :=
  ∑ r ∈ outerMarks N q n, weight N r * twiceRow N n r

def debit (N q : ℕ) [Fact q.Prime] : ℤ :=
  ∑ n ∈ pool N q, localDebit N q n

private theorem wt_pos (N r : ℕ) : 0 < weight N r := by
  unfold weight; split <;> decide

private theorem debit_nonneg (N q n : ℕ) [Fact q.Prime] : 0 ≤ localDebit N q n := by
  exact sum_nonneg fun r _ => mul_nonneg (wt_pos N r).le (twiceRow_nonneg N n r)

private theorem witness_le {N q n r : ℕ} [Fact q.Prime] (hN : 2 ≤ N)
    (hr : r ∈ outerMarks N q n) (ht : rough (cofactorPrimes n r) (rowCut N r)) :
    weight N r * 2 ≤ localDebit N q n := by
  have hpos := (Nat.prime_of_mem_primeFactors (mem_filter.mp hr).1).pos
  exact (mul_le_mul_of_nonneg_left (tight_le hN hpos ht) (wt_pos N r).le).trans
    (single_le_sum (f := fun l => weight N l * twiceRow N n l)
      (fun l _ => mul_nonneg (wt_pos N l).le (twiceRow_nonneg N n l)) hr)

private theorem finite_row_pointwise (N q n : ℕ) [Fact q.Prime] (hN : 2 ≤ N) :
    (if rough n.primeFactors ((N:ℝ)^x₀) then (2:ℤ) else 0) - localDebit N q n ≤
    (if rough n.primeFactors ((N:ℝ)^k) then
      2*(1-2*(if smallInert N q n yStar then 1 else 0)) else 0) := by
  have hcuts : (N:ℝ)^x₀ ≤ (N:ℝ)^k := Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num [x₀,k])
  have dn := debit_nonneg N q n
  by_cases hk : rough n.primeFactors ((N:ℝ)^k)
  · have hs : rough n.primeFactors ((N:ℝ)^x₀) := fun r hr => hcuts.trans (hk r hr)
    by_cases hi : smallInert N q n yStar
    · obtain ⟨r,hr,hχ,hy⟩ := hi
      have hm : r ∈ outerMarks N q n := mem_filter.mpr ⟨hr,hs r hr,Or.inr ⟨hχ,hy⟩⟩
      have ht : rough (cofactorPrimes n r) (rowCut N r) :=
        fun t h => (min_le_right _ _).trans (hk t (mem_of_mem_erase h))
      have dw := witness_le hN hm ht
      have hw : weight N r = 2 := by simp [weight,not_lt_of_ge (hk r hr)]
      have hi' : smallInert N q n yStar := ⟨r,hr,hχ,hy⟩
      simp [hs,hk,hi',hw] at *; omega
    · simp [hs,hk,hi]; omega
  · by_cases hs : rough n.primeFactors ((N:ℝ)^x₀)
    · obtain ⟨s,hs',hlt⟩ : ∃ s ∈ n.primeFactors, (s:ℝ) < (N:ℝ)^k := by
        by_contra! h
        exact hk h
      let r := n.primeFactors.min' ⟨s,hs'⟩
      have hr : r ∈ n.primeFactors := min'_mem _ _
      have hmin (t : ℕ) (h : t ∈ n.primeFactors) : r ≤ t := min'_le _ _ h
      have hrs : (r:ℝ) ≤ s := by exact_mod_cast hmin s hs'
      have hl := hrs.trans_lt hlt
      have hm : r ∈ outerMarks N q n := mem_filter.mpr ⟨hr,hs r hr,Or.inl hl⟩
      have ht : rough (cofactorPrimes n r) (rowCut N r) := by
        intro t htt
        exact (min_le_left _ _).trans (by exact_mod_cast hmin t (mem_of_mem_erase htt))
      have dw := witness_le hN hm ht
      rw [show weight N r = 1 by simp [weight,hl]] at dw
      simp [hk,hs]; omega
    · simp [hk,hs]; omega

/-- The actual signed count dominates the initial sifted count minus the
marked upper sum. All factors and endpoints here are finite and explicit. -/
theorem finite_row_sieve (N q : ℕ) [Fact q.Prime] (hN : 2 ≤ N) :
    2*((seed N q).card : ℤ) - debit N q ≤ 2*F N q yStar := by
  have H := sum_le_sum (s := pool N q) (fun n _ => finite_row_pointwise N q n hN)
  rw [sum_sub_distrib] at H
  unfold seed debit F
  rw [admissible_eq, Finset.sum_filter, Finset.mul_sum]
  simpa only [Finset.sum_ite, Finset.sum_const_zero, add_zero, sum_const,
    nsmul_eq_mul, mul_comm, mul_ite, mul_zero, zero_mul] using H

/-- Initial lower linear-sieve input at the earlier cutoff 49/500. -/
def SeedLower (B : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
    ∀ (q : ℕ) [Fact q.Prime], eligible B N q →
      (bq N q * direct x₀ - ε)*U N ≤ ((seed N q).card : ℝ)

/-- Upper estimate for the explicit sum with the one-mark credit and
unordered triple cost. The factor two is retained on both sides. -/
def DebitUpper (B : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
    ∀ (q : ℕ) [Fact q.Prime], eligible B N q →
      (debit N q : ℝ) ≤ 2*(bq N q*(direct x₀-direct yStar-correction)+ε)*U N

theorem rowEstimate_of_sieve_bounds {B : ℝ} (hs : SeedLower B) (hd : DebitUpper B) :
    RowEstimate B := by
  intro ε he
  obtain ⟨Ns,hS⟩ := hs (ε/2) (by linarith)
  obtain ⟨Nd,hD⟩ := hd (ε/2) (by linarith)
  refine ⟨max 2 (max Ns Nd), ?_⟩
  intro N hN hEven q inst hq
  have h2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hmax := (le_max_right _ _).trans hN
  have lower := hS N ((le_max_left _ _).trans hmax) hEven q hq
  have upper := hD N ((le_max_right _ _).trans hmax) hEven q hq
  have fin : 2*((seed N q).card : ℝ) - (debit N q : ℝ) ≤ 2*(F N q yStar : ℝ) := by
    exact_mod_cast finite_row_sieve N q h2
  linarith only [lower,upper,fin]

#print axioms finite_row_sieve
#print axioms rowEstimate_of_sieve_bounds

/-- Left endpoint and length in Timofeev's notation (x,x+h]. -/
def windowLeft (N : ℕ) : ℝ := (N:ℝ)/2+(H N : ℝ)/8
def windowLength (N : ℕ) : ℝ := (H N : ℝ)/8

/-- Admissibility in the range of Timofeev's short-interval theorem.
The extra logarithm pays for h=H/8; the factor q is included in the
total modulus. This theorem checks the parameter range only. -/
theorem timofeev_range (A B : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (windowLeft N)^(3/5:ℝ) * (Real.log (windowLeft N))^(2*(A+64)+1) ≤ windowLength N ∧
      windowLength N ≤ windowLeft N ∧
      ∀ q d : ℕ, (q:ℝ) ≤ (Real.log N)^B →
        (d:ℝ) ≤ (N:ℝ)^c/(Real.log N)^(A+64+B+1) →
        (q:ℝ)*d ≤ windowLength N /
          ((windowLeft N)^(1/2:ℝ)*(Real.log (windowLeft N))^(A+64)) := by
  have hs := (isLittleO_log_rpow_rpow_atTop (2*(A+64)+1)
    (show 0 < theta-3/5 by norm_num [theta])).comp_tendsto tendsto_natCast_atTop_atTop
  have hl := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 8
  filter_upwards [hs.def (show (0:ℝ) < 1/8 by norm_num),hl,Filter.eventually_ge_atTop (4:ℕ)]
    with N hp hlog hN
  change (8:ℝ) ≤ Real.log N at hlog
  have hn : (4:ℝ) ≤ N := by exact_mod_cast hN
  have hnpos : 0 < (N:ℝ) := by linarith
  have hL : 0 < Real.log N := by linarith
  have hlo : (N:ℝ)^theta ≤ H N := Nat.le_ceil _
  have hhi : H N ≤ N := Nat.ceil_le.mpr (by
    calc (N:ℝ)^theta ≤ (N:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [theta])
         _ = _ := Real.rpow_one _)
  have hhr : (H N:ℝ) ≤ N := by exact_mod_cast hhi
  have hz : (0:ℝ) ≤ H N := Nat.cast_nonneg _
  have hx : 1 < windowLeft N := by unfold windowLeft; linarith
  have hxn : windowLeft N ≤ N := by unfold windowLeft; linarith
  have hlogx := Real.log_pos hx
  have hlogs := Real.log_le_log (by linarith : 0 < windowLeft N) hxn
  have hh : (N:ℝ)^theta / 8 ≤ windowLength N := by unfold windowLength; linarith
  have h₁ : (Real.log N)^(2*(A+64)+1) ≤ (1/8:ℝ)*(N:ℝ)^(theta-3/5) := by
    change ‖(Real.log N)^(2*(A+64)+1)‖ ≤ (1/8:ℝ)*‖(N:ℝ)^(theta-3/5)‖ at hp
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hL.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hnpos.le _)] using hp
  refine ⟨?_, (by unfold windowLength windowLeft; linarith), ?_⟩
  · calc
      _ ≤ (N:ℝ)^(3/5:ℝ) * (Real.log N)^(2*(A+64)+1) := by
        exact mul_le_mul (Real.rpow_le_rpow (by linarith) hxn (by norm_num))
          (Real.rpow_le_rpow hlogx.le hlogs (by linarith)) (Real.rpow_nonneg hlogx.le _)
          (Real.rpow_nonneg hnpos.le _)
      _ ≤ (N:ℝ)^(3/5:ℝ)*((1/8:ℝ)*(N:ℝ)^(theta-3/5)) :=
        mul_le_mul_of_nonneg_left h₁ (Real.rpow_nonneg hnpos.le _)
      _ = (N:ℝ)^theta/8 := by
        calc
          _ = ((N:ℝ)^(3/5:ℝ)*(N:ℝ)^(theta-3/5))/8 := by ring
          _ = _ := by rw [← Real.rpow_add hnpos, show 3/5+(theta-3/5) = theta by ring]
      _ ≤ _ := hh
  · intro q d hq hd
    let L := Real.log N
    have hpow : L^(A+64+B+1) = L^(A+64)*L^B*L := by
      rw [Real.rpow_add hL, Real.rpow_add hL, Real.rpow_one]
    have hθ : (N:ℝ)^c*(N:ℝ)^(1/2:ℝ) = (N:ℝ)^theta := by
      rw [← Real.rpow_add hnpos]; congr 1; norm_num [c,theta]
    have hw : (windowLeft N)^(1/2:ℝ)*(Real.log (windowLeft N))^(A+64) ≤
        (N:ℝ)^(1/2:ℝ)*L^(A+64) :=
      mul_le_mul (Real.rpow_le_rpow (by linarith) hxn (by norm_num))
        (Real.rpow_le_rpow hlogx.le hlogs (by linarith)) (Real.rpow_nonneg hlogx.le _)
        (Real.rpow_nonneg hnpos.le _)
    apply (le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos (by linarith) _)
      (Real.rpow_pos_of_pos hlogx _))).2
    calc
      _ ≤ ((q:ℝ)*d)*((N:ℝ)^(1/2:ℝ)*L^(A+64)) := mul_le_mul_of_nonneg_left hw (by positivity)
      _ ≤ (L^B*((N:ℝ)^c/L^(A+64+B+1)))*((N:ℝ)^(1/2:ℝ)*L^(A+64)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hq hd (by positivity) (Real.rpow_nonneg hL.le _))
          (mul_nonneg (Real.rpow_nonneg hnpos.le _) (Real.rpow_nonneg hL.le _))
      _ = (N:ℝ)^theta/L := by
        rw [hpow, ← hθ]
        have hlocal : 0 < L := hL
        field_simp [hlocal.ne', (Real.rpow_pos_of_pos hlocal (A+64)).ne', (Real.rpow_pos_of_pos hlocal B).ne']
      _ ≤ (N:ℝ)^theta/8 :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hnpos.le _) (by norm_num) hlog
      _ ≤ _ := hh

/-- Divisor multiplicities can be inserted into a mean-error estimate:
two endpoint estimates and 2ab ≤ a²+b² suffice. The weights may be real. -/
theorem weighted_error {ι : Type*} (s : Finset ι) (w e : ι → ℝ) {M Y : ℝ}
    (hM : 0 < M) (he : ∀ i ∈ s, 0 ≤ e i)
    (hraw : (∑ i ∈ s, e i)*M ≤ Y)
    (hmoment : ∑ i ∈ s, (w i)^2*e i ≤ M*Y) :
    ∑ i ∈ s, |w i| *e i ≤ Y := by
  have hp (i : ι) (hi : i ∈ s) :
      (2*M)*(|w i| *e i) ≤ w i^2*e i + M^2*e i := by
    have hab : 2*M * |w i| ≤ w i^2+M^2 := by
      nlinarith only [sq_nonneg (|w i|-M), sq_abs (w i)]
    linarith only [mul_le_mul_of_nonneg_right hab (he i hi)]
  have h := sum_le_sum hp
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum] at h
  have h' := mul_le_mul_of_nonneg_left hraw hM.le
  apply (le_of_mul_le_mul_left (a := 2*M) _ (by positivity))
  linarith only [h,hmoment,h']

#print axioms timofeev_range
#print axioms weighted_error

/-- On squarefree marked moduli, the workbench's harmonic divisor-tuple
bound controls the full second moment of the multiplicity. -/
theorem squarefree_weight_moment (D K : ℕ) (s : Finset ℕ)
    (hs : s ⊆ Icc 1 D) (hsq : ∀ d ∈ s, Squarefree d)
    (w e : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ d ∈ s, |w d| ≤ (K : ℝ)^d.primeFactors.card)
    (he : ∀ d ∈ s, 0 ≤ e d) (hsize : ∀ d ∈ s, e d ≤ C/d) :
    ∑ d ∈ s, (w d)^2*e d ≤ C*(harmonic D : ℝ)^(K^2) := by
  calc
    _ ≤ ∑ d ∈ s, C*((MidpointWorkbench.divisorTupleCount (K^2) d : ℝ)/d) := by
      apply sum_le_sum
      intro d hd
      have hk := pow_le_pow_left₀ (abs_nonneg (w d)) (hw d hd) 2
      rw [sq_abs] at hk
      have hz : 0 ≤ ((K:ℝ)^d.primeFactors.card)^2 := sq_nonneg _
      have h := mul_le_mul hk (hsize d hd) (he d hd) hz
      rw [MidpointWorkbench.divisorTupleCount_squarefree _ _ (hsq d hd)]
      push_cast
      calc
        _ ≤ _ := h
        _ = _ := by rw [← pow_mul, Nat.mul_comm, pow_mul]; ring
    _ = C*(∑ d ∈ s, (MidpointWorkbench.divisorTupleCount (K^2) d : ℝ)/d) :=
      (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
      (MidpointWorkbench.divisorTuple_harmonic_le (K^2) D)) hC

theorem marked_distribution_error (D K : ℕ) (s : Finset ℕ)
    (hs : s ⊆ Icc 1 D) (hsq : ∀ d ∈ s, Squarefree d)
    (w e : ℕ → ℝ) {C M Y : ℝ} (hC : 0 ≤ C) (hM : 0 < M)
    (hw : ∀ d ∈ s, |w d| ≤ (K : ℝ)^d.primeFactors.card)
    (he : ∀ d ∈ s, 0 ≤ e d) (hsize : ∀ d ∈ s, e d ≤ C/d)
    (hraw : (∑ d ∈ s, e d)*M ≤ Y)
    (hbudget : C*(harmonic D : ℝ)^(K^2) ≤ M*Y) :
    (∑ d ∈ s, |w d| * e d) ≤ Y :=
  weighted_error s w e hM he hraw
    ((squarefree_weight_moment D K s hs hsq w e hC hw he hsize).trans hbudget)

/-- The paper's positive signed count follows from two estimates on
separate, explicitly specified finite sums in the same window. -/
theorem signed_window_of_sieve_bounds {B : ℝ} (hB : 0 < B)
    (hs : SeedLower B) (hd : DebitUpper B) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → ∀ (q : ℕ) [Fact q.Prime], eligible B N q →
      ∀ y : ℝ, k ≤ y → y ≤ yStar → (515/10^7 : ℝ)*bq N q*U N ≤ (F N q y : ℝ) :=
  MidpointEnclosure.signed_window hB (rowEstimate_of_sieve_bounds hs hd)

#print axioms marked_distribution_error
#print axioms signed_window_of_sieve_bounds

end
end MidpointRows
