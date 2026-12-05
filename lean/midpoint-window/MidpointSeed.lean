import MidpointRows
import WorkbenchSquareTail

/-!
# Removing square factors in the initial lower sieve

Copyright 2026 Yanhao Huang and Contributors from the Goldbach Open Conjecture.
SPDX-License-Identifier: MIT
-/

namespace MidpointSeed
open Finset MidpointWindow MidpointRows
open scoped Classical
noncomputable section

/-- Initial prime sample, retaining both endpoints and the allowed residues.
Squarefreeness will be imposed after applying the linear sieve. -/
def roughSample (N q : ℕ) [Fact q.Prime] : Finset ℕ :=
  (range (N+1)).filter fun n => (N-n).Prime ∧ inWindow N (N-n) ∧
    (n : ZMod q) ∈ allowed N q ∧ rough n.primeFactors ((N:ℝ)^x₀)

theorem seed_eq (N q : ℕ) [Fact q.Prime] :
    seed N q = (roughSample N q).filter Squarefree := by
  ext n
  simp [seed, pool, roughSample, and_comm, and_left_comm]

/-- A finite set of multiples in a real interval of diameter h contains at
most h/d+1 points. The endpoints need not be integers. -/
theorem count_multiples {s : Finset ℕ} {d : ℕ} (hd : 0 < d) {h : ℝ} (hh : 0 ≤ h)
    (hwidth : ∀ n ∈ s, ∀ m ∈ s, (n:ℝ)-(m:ℝ) ≤ h)
    (hmult : ∀ n ∈ s, d ∣ n) : (s.card:ℝ) ≤ h/d+1 := by
  rcases s.eq_empty_or_nonempty with he|hne
  · simp [he]; positivity
  let m := s.min' hne
  have hm : m ∈ s := s.min'_mem hne
  have hmin (n : ℕ) (hn : n ∈ s) : m/d ≤ n/d :=
    Nat.div_le_div_right (s.min'_le n hn)
  have hid (n : ℕ) (hn : n ∈ s) : n/d*d = n := Nat.div_mul_cancel (hmult n hn)
  have hi : s.card ≤ (range (⌊h/d⌋₊+1)).card := by
    apply card_le_card_of_injOn (fun n => n/d-m/d)
    · intro n hn
      apply mem_range.mpr
      apply Nat.lt_succ_of_le
      apply Nat.le_floor
      have hdn : (n/d*d:ℕ) = n := hid n hn
      have hdm := hid m hm
      have hnr : (n/d:ℕ)*(d:ℝ) = (n:ℝ) := by exact_mod_cast hdn
      have hmr : (m/d:ℕ)*(d:ℝ) = (m:ℝ) := by exact_mod_cast hdm
      rw [Nat.cast_sub (hmin n hn)]
      apply (le_div_iff₀ (by exact_mod_cast hd : (0:ℝ)<d)).mpr
      rw [sub_mul,hnr,hmr]
      exact hwidth n hn m hm
    · intro n hn k hk he
      have hnd := hmin n hn
      have hkd := hmin k hk
      change n/d-m/d = k/d-m/d at he
      have heq : n/d = k/d := by omega
      rw [← hid n hn, ← hid k hk, heq]
  simp only [card_range] at hi
  have hi' : (s.card:ℝ) ≤ (⌊h/d⌋₊:ℕ)+1 := by exact_mod_cast hi
  linarith [Nat.floor_le (div_nonneg hh (by positivity : (0:ℝ) ≤ d))]

theorem window_square_loss (N q a : ℕ) [Fact q.Prime] (hN : 2 ≤ N) (ha : 2 ≤ a)
    (haN : (a:ℝ) < (N:ℝ)^x₀) :
    ((roughSample N q).card:ℝ) - ((seed N q).card:ℝ) ≤
      windowLength N/((a:ℝ)-1) + N.sqrt := by
  let s := roughSample N q
  let bad := s.filter (fun n => ¬ Squarefree n)
  let fibres := fun r : ℕ => s.filter (fun n => r*r ∣ n)
  have hnR : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hH : H N ≤ N := Nat.ceil_le.mpr (by
    calc (N:ℝ)^theta ≤ (N:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hnR (by norm_num [theta])
         _ = _ := Real.rpow_one _)
  have hm {n : ℕ} (hn : n ∈ s) := mem_filter.mp hn
  have hsub : bad ⊆ (Ioc a N.sqrt).biUnion fibres := by
    intro n hn
    obtain ⟨hs,hns⟩ := mem_filter.mp hn
    have h := hm hs
    have hnN : n ≤ N := by have := mem_range.mp h.1; omega
    have hn0 : n ≠ 0 := by
      intro he
      obtain ⟨_,hu⟩ := h.2.2.1
      simp [he] at hu
      have hH' : (H N:ℝ) ≤ N := by exact_mod_cast hH
      linarith
    rw [Nat.squarefree_iff_prime_squarefree] at hns
    push Not at hns
    obtain ⟨r,hr,hr2⟩ := hns
    have hrf : r ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr,dvd_trans (dvd_mul_right r r) hr2,hn0⟩
    have har : a < r := by exact_mod_cast haN.trans_le (h.2.2.2.2 r hrf)
    exact mem_biUnion.mpr ⟨r,mem_Ioc.mpr ⟨har,Nat.le_sqrt.mpr
      ((Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hr2).trans hnN)⟩,mem_filter.mpr ⟨hs,hr2⟩⟩
  have hw (n : ℕ) (hn : n ∈ s) (m : ℕ) (hm' : m ∈ s) :
      (n:ℝ)-(m:ℝ) ≤ windowLength N := by
    have hn' := hm hn
    have hm'' := hm hm'
    obtain ⟨nl,_⟩ := hn'.2.2.1
    obtain ⟨_,mu⟩ := hm''.2.2.1
    rw [Nat.cast_sub (by have := mem_range.mp hn'.1; omega)] at nl
    rw [Nat.cast_sub (by have := mem_range.mp hm''.1; omega)] at mu
    unfold windowLength
    linarith
  have hlen : 0 ≤ windowLength N := by unfold windowLength; positivity
  have hf (r : ℕ) (hr : r ∈ Ioc a N.sqrt) :
      ((fibres r).card:ℝ) ≤ windowLength N*(1/(r:ℝ)^2)+1 := by
    have hrpos : 0 < r := by have := (mem_Ioc.mp hr).1; omega
    have t := count_multiples (s := fibres r) (Nat.mul_pos hrpos hrpos) hlen
      (fun n hn m hm' => hw n (mem_filter.mp hn).1 m (mem_filter.mp hm').1)
      (fun n hn => (mem_filter.mp hn).2)
    simpa [Nat.cast_mul,pow_two,div_eq_mul_inv] using t
  have hcnt := (card_le_card hsub).trans card_biUnion_le
  have hc : (bad.card:ℝ) ≤ ∑ r ∈ Ioc a N.sqrt, ((fibres r).card:ℝ) := by exact_mod_cast hcnt
  have hh := sum_le_sum hf
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hh
  have hsq := MidpointWorkbench.sum_inv_sq_Ioc_le a N.sqrt ha
  have hcard : ((Ioc a N.sqrt).card:ℝ) ≤ N.sqrt := by
    exact_mod_cast (by simp [Nat.card_Ioc] : (Ioc a N.sqrt).card ≤ N.sqrt)
  have hpart := Finset.card_filter_add_card_filter_not (s := s) Squarefree
  rw [seed_eq]
  change (s.card:ℝ) - ((s.filter Squarefree).card:ℝ) ≤ _
  have hp : ((s.filter Squarefree).card:ℝ) + bad.card = s.card := by exact_mod_cast hpart
  simp only [sum_const, nsmul_eq_mul, mul_one] at hh
  have ht : windowLength N*(∑ r ∈ Ioc a N.sqrt, 1/(r:ℝ)^2) ≤ windowLength N/((a:ℝ)-1) := by
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hsq hlen
  linarith only [hp,hc,hh,hcard,ht]

private theorem log_sq_small (t η : ℝ) (ht : 0 < t) (he : 0 < η) :
    ∀ᶠ N : ℕ in Filter.atTop, (Real.log N)^2 ≤ η*(N:ℝ)^t := by
  have h := (isLittleO_log_rpow_rpow_atTop 2 ht).comp_tendsto tendsto_natCast_atTop_atTop
  filter_upwards [h.def he] with N hN
  change ‖(Real.log N)^(2:ℝ)‖ ≤ η*‖(N:ℝ)^t‖ at hN
  simpa only [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) t)] using hN

theorem singular_constant_pos : 0 < 2*twinProduct := by
  let κ := 2*twinProduct
  have hκ : 0 < κ := by
    have h := U_pos (N := 2) (by decide)
    have hS : singularSeries 2 = κ := by
      have hnil : (2:ℕ).primeFactors.filter (2 < ·) = ∅ := by
        ext p
        simp [Nat.prime_two.primeFactors]
        omega
      simp [singularSeries,hnil,κ]
    by_contra! hz
    unfold U at h
    rw [hS] at h
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hz (by positivity)) (sq_nonneg _))) h
  exact hκ

/-- The cost of imposing squarefreeness is o(U), uniformly even if q is
unbounded. No distribution theorem for primes is used for this loss. -/
theorem square_loss_small {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ (q : ℕ) [Fact q.Prime],
      ((roughSample N q).card:ℝ) - ((seed N q).card:ℝ) ≤ ε*U N := by
  let κ := 2*twinProduct
  have hκ : 0 < κ := singular_constant_pos
  have h₁ := log_sq_small x₀ (ε*κ/8) (by norm_num [x₀]) (by positivity)
  have h₂ := log_sq_small (theta-1/2) (ε*κ/16) (by norm_num [theta]) (by positivity)
  have ht := ((tendsto_rpow_atTop (by norm_num [x₀] : 0 < x₀)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop 8
  filter_upwards [h₁,h₂,ht,Filter.eventually_ge_atTop (2:ℕ)] with N h1 h2 h8 hN
  intro q inst
  change 8 ≤ (N:ℝ)^x₀ at h8
  let a := ⌊(N:ℝ)^x₀/2⌋₊
  have ha₁ : (a:ℝ) ≤ (N:ℝ)^x₀/2 := Nat.floor_le (by positivity)
  have ha₂ : (N:ℝ)^x₀/2 < (a:ℝ)+1 := Nat.lt_floor_add_one _
  have ha : 2 ≤ a := by exact_mod_cast (show (2:ℝ) ≤ a by linarith)
  have hcut := window_square_loss N q a hN ha (by linarith)
  have hL : 0 < (Real.log N)^2 := sq_pos_of_pos (Real.log_pos (by exact_mod_cast hN : (1:ℝ)<N))
  have hA : 0 < (a:ℝ)-1 := by linarith
  have hz : 0 ≤ windowLength N := by unfold windowLength; positivity
  have hhead : (Real.log N)^2 ≤ (ε*κ/2)*((a:ℝ)-1) := by
    apply h1.trans
    nlinarith only [mul_le_mul_of_nonneg_left
      (show (N:ℝ)^x₀ ≤ 4*((a:ℝ)-1) by linarith) (show 0 ≤ ε*κ/8 by positivity)]
  have hfirst : (windowLength N/((a:ℝ)-1))*(Real.log N)^2 ≤ ε*κ/2*windowLength N := by
    apply (le_trans (mul_le_mul_of_nonneg_left hhead (div_nonneg hz hA.le)))
    field_simp
    linarith
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hs : (N.sqrt:ℝ) ≤ (N:ℝ)^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    apply Real.le_sqrt (by positivity) hn.le |>.2
    exact_mod_cast (by simpa [pow_two] using Nat.sqrt_le N : N.sqrt^2 ≤ N)
  have hprod : (N:ℝ)^(1/2:ℝ)*(N:ℝ)^(theta-1/2) = (N:ℝ)^theta := by
    rw [← Real.rpow_add hn]; congr 1; ring
  have hpow : (N:ℝ)^theta ≤ H N := Nat.le_ceil _
  have hlast : (N.sqrt:ℝ)*(Real.log N)^2 ≤ ε*κ/2*windowLength N := by
    calc
      _ ≤ (N:ℝ)^(1/2:ℝ)*((ε*κ/16)*(N:ℝ)^(theta-1/2)) :=
        mul_le_mul hs h2 hL.le (by positivity)
      _ = ε*κ/16*(N:ℝ)^theta := by rw [← hprod]; ring
      _ ≤ _ := by unfold windowLength; linarith only [mul_le_mul_of_nonneg_left hpow
                                      (show 0 ≤ ε*κ/16 by positivity)]
  have hS := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (singular_series_lower N) he.le) hz
  change ε*κ*windowLength N ≤ ε*singularSeries N*windowLength N at hS
  rw [show ε*U N = (ε*singularSeries N*windowLength N)/(Real.log N)^2 by
    unfold U windowLength; ring]
  apply (le_div_iff₀ hL).2
  have hc := mul_le_mul_of_nonneg_right hcut hL.le
  rw [add_mul] at hc
  linarith only [hc,hfirst,hlast,hS]

/-- The unsquared initial linear-sieve lower estimate suffices; the
squarefree condition in SeedLower has been discharged uniformly in q. -/
theorem seedLower_of_roughSample {B : ℝ}
    (hrough : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
      ∀ (q : ℕ) [Fact q.Prime], eligible B N q →
        (bq N q * direct x₀-ε)*U N ≤ ((roughSample N q).card:ℝ)) :
    SeedLower B := by
  intro ε he
  obtain ⟨N₁,h₁⟩ := hrough (ε/2) (by linarith)
  obtain ⟨N₂,h₂⟩ := Filter.eventually_atTop.mp (square_loss_small (ε := ε/2) (by linarith))
  refine ⟨max N₁ N₂, ?_⟩
  intro N hN hEven q inst hq
  have h₃ := h₁ N (le_trans (le_max_left ..) hN) hEven q hq
  have h₄ := h₂ N (le_trans (le_max_right ..) hN) q
  linarith only [h₃,h₄]

#print axioms window_square_loss
#print axioms square_loss_small
#print axioms seedLower_of_roughSample
end
end MidpointSeed
