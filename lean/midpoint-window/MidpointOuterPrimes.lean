import MidpointDebitAssembly

/-! # The outer prime weight and the remaining cubic row estimate
Copyright 2026 Yanhao Huang and Contributors from the Goldbach Open Conjecture.
SPDX-License-Identifier: MIT
-/
namespace MidpointDebit
open Finset Filter MidpointRows MidpointWindow
open scoped Classical Topology
noncomputable section

/-- The inner cut exponent as a function of the outer exponent. -/
def aMark (x : ℝ) : ℝ := (c - x) * u

/-- The outer cut exponent as a function of the outer exponent. -/
def rhoMark (x : ℝ) : ℝ := 1/4 + (c - x) * (1 - 3*z) / 2

/-- The reciprocal of the product of the two cut exponents. -/
def gMark (x : ℝ) : ℝ := 1 / (aMark x * (rhoMark x - aMark x))

theorem markExponent_eq_aMark (N r : ℕ) : markExponent N r = aMark (exponent N r) := by
  unfold markExponent aMark
  ring

theorem rho_eq_rhoMark (N r : ℕ) : rho N r = rhoMark (exponent N r) := by
  have h : theta = 1/2 + c := by norm_num [theta, c]
  unfold rho rhoMark
  rw [h]
  ring

#print axioms markExponent_eq_aMark
#print axioms rho_eq_rhoMark

theorem cubicCoefficient_eq :
    cubicCoefficient = (Real.log (z/u))^3 * (∫ x in x₀..(c/2), gMark x / x) / 12 := by
  unfold cubicCoefficient
  have hcongr :
      (∫ x in x₀..(c/2),
        let a := (c-x)*u
        let ρ := 1/4+(c-x)*(1-3*z)/2
        Real.log (z/u)^3/(12*a*(ρ-a)*x))
        = ∫ x in x₀..(c/2), ((Real.log (z/u))^3/12)*(gMark x/x) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [gMark, aMark, rhoMark, div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hcongr, intervalIntegral.integral_const_mul]
  ring

#print axioms cubicCoefficient_eq

/-- External analytic input.  Weighted reciprocal sum over the outer primes,
with the quadratic-nonresidue restriction above `N^k`, bounded by the matching
integral.  This is a Mertens-type estimate in arithmetic progressions for the
quadratic character modulo `q`, uniform for `q ≤ (log N)^B`; it is a
Siegel–Walfisz consequence and is NOT proved in this project. -/
def OuterPrimeWeight (B : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
    ∀ (q : ℕ) [Fact q.Prime], eligible B N q →
      (∑ r ∈ (range (N+1)).filter (fun r => r.Prime ∧ modified N r ∧ r ∈ outerMarks N q r),
          (weight N r : ℝ) * gMark (exponent N r) / (r : ℝ))
        ≤ (∫ x in x₀..(c/2), gMark x / x) + ε

theorem outer_cubic_of_weight {B : ℝ} (hW : OuterPrimeWeight B) :
    ∀ K : ℝ, 0 < K → ∀ δ ε : ℝ, 0 < δ → 0 < ε →
    ∀ᶠ N : ℕ in atTop, Even N → ∀ (q : ℕ) [Fact q.Prime], eligible B N q →
      cubicEnvelope N q δ K ≤ 2*((1+δ)*bq N q*cubicCoefficient+ε)*U N := by
  intro K _hK δ ε hδ hε
  let L : ℝ := Real.log (z/u)
  let I : ℝ := ∫ x in x₀..(c/2), gMark x / x
  have hLpos : 0 < L := Real.log_pos (by norm_num [z, u])
  have hL0 : 0 ≤ L := hLpos.le
  have hL1 : L ≤ 1 := by
    have hzu : z/u = 43/37 := by norm_num [z, u]
    have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 43/37)
    dsimp only [L]
    rw [hzu]
    linarith
  have hL3pos : 0 < L^3 := pow_pos hLpos 3
  have hL3 : L^3 ≤ 1 := by
    have hp := pow_le_pow_left₀ hL0 hL1 3
    linarith
  obtain ⟨ε', hε'0, hε'eq⟩ : ∃ ε' : ℝ, 0 < ε' ∧ ε'*(1+δ) = ε/2 := by
    refine ⟨ε/(2*(1+δ)), by
      have : 0 < 1+δ := by linarith
      positivity, ?_⟩
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (by linarith)]
  have h6 : (6*ε/(1+δ))*(1+δ) = 6*ε := by
    rw [div_mul_eq_mul_div, mul_div_cancel_right₀ _ (by linarith)]
  have hgap : L^3*(I+ε') < L^3*I + 6*ε/(1+δ) := by
    have h1 : L^3*ε' ≤ ε' := by
      have hp := mul_le_mul_of_nonneg_right hL3 hε'0.le
      linarith
    have h2 : ε' < 6*ε/(1+δ) := by
      refine (lt_div_iff₀ (by linarith)).mpr ?_
      rw [hε'eq]
      linarith
    rw [mul_add]
    linarith
  have h0 : Filter.Tendsto (fun N : ℕ => K/Real.log N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have ht1 : Filter.Tendsto (fun N : ℕ => (L + K/Real.log N)^3) atTop (𝓝 (L^3)) := by
    simpa using (h0.const_add L).pow 3
  have ht2 : Filter.Tendsto (fun N : ℕ => (L + K/Real.log N)^3*(I+ε')) atTop
      (𝓝 (L^3*(I+ε'))) := by
    simpa using ((h0.const_add L).pow 3).mul_const (I+ε')
  filter_upwards [hW ε' hε'0, ht1.eventually (lt_mem_nhds hL3pos),
      ht2.eventually (gt_mem_nhds hgap), eventually_ge_atTop (2:ℕ)]
    with N hsum hTp hg hN
  intro he q inst hq
  have hU : 0 < U N := U_pos hN
  have hbq₀ : 0 ≤ bq N q := div_nonneg (Nat.cast_nonneg _) (by
    have h : (7:ℝ) ≤ q := by exact_mod_cast hq.1
    linarith)
  have hbq₁ : bq N q ≤ 2 := by
    have h : (7:ℝ) ≤ q := by exact_mod_cast hq.1
    have hcard : (allowed N q).card ≤ q := by
      simpa only [ZMod.card] using (card_le_univ (allowed N q))
    have hh : ((allowed N q).card:ℝ) ≤ q := by exact_mod_cast hcard
    unfold bq
    exact (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hpt : ∀ r : ℕ,
      (weight N r:ℝ)*(((1+δ)*(bq N q*U N/((r:ℝ)*markExponent N r*(rho N r-markExponent N r))))*
        ((Real.log (z/u)+K/Real.log N)^3/6))
      = ((1+δ)*bq N q*U N*((Real.log (z/u)+K/Real.log N)^3/6))*
          ((weight N r:ℝ)*gMark (exponent N r)/(r:ℝ)) := by
    intro r
    rw [markExponent_eq_aMark, rho_eq_rhoMark]
    simp only [gMark, div_eq_mul_inv, mul_inv_rev]
    ring
  have henv : cubicEnvelope N q δ K =
      ((1+δ)*bq N q*U N*((Real.log (z/u)+K/Real.log N)^3/6))*
        ∑ r ∈ (range (N+1)).filter (fun r => r.Prime ∧ modified N r ∧ r ∈ outerMarks N q r),
          ((weight N r:ℝ)*gMark (exponent N r)/(r:ℝ)) := by
    unfold cubicEnvelope
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => hpt r
  have hcoef0 : 0 ≤ (1+δ)*bq N q*U N*((Real.log (z/u)+K/Real.log N)^3/6) := by
    have h1 : 0 ≤ (1+δ) := by linarith
    have h2 : 0 ≤ ((Real.log (z/u)+K/Real.log N)^3/6) := by
      have := hTp
      linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg h1 hbq₀) hU.le) h2
  have hm1 : (1+δ)*bq N q*((Real.log (z/u)+K/Real.log N)^3*(I+ε')) ≤
      (1+δ)*bq N q*(L^3*I + 6*ε/(1+δ)) :=
    mul_le_mul_of_nonneg_left hg.le (mul_nonneg (by linarith) hbq₀)
  have hm2 : (1+δ)*bq N q*(L^3*I + 6*ε/(1+δ)) =
      (1+δ)*bq N q*(L^3*I) + 6*ε*bq N q := by
    calc (1+δ)*bq N q*(L^3*I + 6*ε/(1+δ))
        = (1+δ)*bq N q*(L^3*I) + (1+δ)*bq N q*(6*ε/(1+δ)) := by ring
      _ = (1+δ)*bq N q*(L^3*I) + bq N q*(6*ε/(1+δ)*(1+δ)) := by ring
      _ = (1+δ)*bq N q*(L^3*I) + bq N q*(6*ε) := by rw [h6]
      _ = (1+δ)*bq N q*(L^3*I) + 6*ε*bq N q := by ring
  have hm3 : 6*ε*bq N q ≤ 12*ε := by
    have hp := mul_le_mul_of_nonneg_left hbq₁ hε.le
    linarith
  have hmid : (1+δ)*bq N q*((Real.log (z/u)+K/Real.log N)^3*(I+ε'))/6 ≤
      (1+δ)*bq N q*(L^3*I)/6 + 2*ε := by linarith
  calc cubicEnvelope N q δ K
      = ((1+δ)*bq N q*U N*((Real.log (z/u)+K/Real.log N)^3/6))*
          ∑ r ∈ (range (N+1)).filter
              (fun r => r.Prime ∧ modified N r ∧ r ∈ outerMarks N q r),
            ((weight N r:ℝ)*gMark (exponent N r)/(r:ℝ)) := henv
    _ ≤ ((1+δ)*bq N q*U N*((Real.log (z/u)+K/Real.log N)^3/6))*(I+ε') :=
        mul_le_mul_of_nonneg_left (hsum he q hq) hcoef0
    _ = U N*((1+δ)*bq N q*((Real.log (z/u)+K/Real.log N)^3*(I+ε'))/6) := by ring
    _ ≤ U N*((1+δ)*bq N q*(L^3*I)/6 + 2*ε) :=
        mul_le_mul_of_nonneg_left hmid hU.le
    _ = 2*((1+δ)*bq N q*cubicCoefficient+ε)*U N := by
        rw [cubicCoefficient_eq]
        dsimp only [L, I]
        ring

#print axioms outer_cubic_of_weight

end
end MidpointDebit
