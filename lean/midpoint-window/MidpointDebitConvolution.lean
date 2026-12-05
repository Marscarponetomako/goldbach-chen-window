import MidpointDebitRectangle
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Normed.Group.Tannery

/-! # The two harmonic sums and the local convolution kernel in the triple cost -/
namespace MidpointDebit
open Filter
open scoped Topology
noncomputable section

def harmonicRatio (X : ℝ) (d : ℕ+) : ℝ := (harmonic ⌊X/(d:ℝ)⌋₊:ℝ)/Real.log X

private theorem harmonicRatio_bound :
    ∀ᶠ X : ℝ in atTop, ∀ d : ℕ+, 0 ≤ harmonicRatio X d ∧ harmonicRatio X d ≤ 2 := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1,eventually_ge_atTop (1:ℝ)] with X hl hx
  intro d
  have hd : (1:ℝ) ≤ d := by exact_mod_cast d.property
  have h : X/(d:ℝ) ≤ X := div_le_self (by linarith) hd
  unfold harmonicRatio
  constructor
  · exact div_nonneg ((Real.log_nonneg (by norm_num : (1:ℝ) ≤ (⌊X/(d:ℝ)⌋₊:ℝ)+1)).trans
      (by simpa using log_add_one_le_harmonic ⌊X/(d:ℝ)⌋₊)) (by linarith)
  · apply (div_le_iff₀ (by linarith)).mpr
    by_cases hy : 1 ≤ X/(d:ℝ)
    · have := harmonic_floor_le_one_add_log _ hy
      have := Real.log_le_log (by linarith : 0<X/(d:ℝ)) h
      linarith
    · rw [Nat.floor_eq_zero.mpr (lt_of_not_ge hy),harmonic_zero,Rat.cast_zero]
      linarith

theorem harmonicRatio_limit (d : ℕ+) : Tendsto (fun X => harmonicRatio X d) atTop (𝓝 1) := by
  have lo := (tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℝ))).sub
    (Real.tendsto_log_atTop.const_div_atTop (Real.log (d:ℝ)))
  have hi := (tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℝ))).add
    (Real.tendsto_log_atTop.const_div_atTop 1)
  rw [sub_zero] at lo
  rw [add_zero] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  all_goals
    filter_upwards [eventually_ge_atTop (d:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1] with X hx hl
    have hd : (0:ℝ)<d := by exact_mod_cast d.property
    have hx' : 0<X := hd.trans_le hx
    have hy : 1≤X/(d:ℝ) := (one_le_div hd).mpr hx
    have he := log_le_harmonic_floor (X/(d:ℝ)) (zero_le_one.trans hy)
    have hf := harmonic_floor_le_one_add_log (X/(d:ℝ)) hy
    rw [Real.log_div hx'.ne' hd.ne'] at he hf
    have hlog : 0≤Real.log (d:ℝ) := Real.log_nonneg (by exact_mod_cast d.property)
    dsimp only [harmonicRatio]
    field_simp [show 0<Real.log X by linarith]
    <;> linarith

/-- The two sides of the rectangle may grow at independent rates. -/
theorem harmonic_rectangle_limit (K : ℕ+ × ℕ+ → ℝ) (hK : Summable fun d => |K d|)
    (X Y : ℕ → ℝ) (hX : Tendsto X atTop atTop) (hY : Tendsto Y atTop atTop) :
    Tendsto (fun n => ∑' d : ℕ+ × ℕ+, K d * harmonicRatio (X n) d.1 * harmonicRatio (Y n) d.2)
      atTop (𝓝 (∑' d, K d)) := by
  apply tendsto_tsum_of_dominated_convergence (bound := fun d => |K d| * 4) (hK.mul_right 4)
  · intro d
    simpa only [Function.comp_apply,mul_one] using
      (((harmonicRatio_limit d.1).comp hX).const_mul (K d)).mul ((harmonicRatio_limit d.2).comp hY)
  · filter_upwards [hX.eventually harmonicRatio_bound,hY.eventually harmonicRatio_bound] with n hx hy
    intro d
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (hx d.1).1,abs_of_nonneg (hy d.2).1,mul_assoc]
    have ht := mul_le_mul (hx d.1).2 (hy d.2).2 (hy d.2).1 (by norm_num : (0:ℝ)≤2)
    exact mul_le_mul_of_nonneg_left (by norm_num at ht; exact ht) (abs_nonneg _)

/-- Off the fixed exceptional primes, the Euler polynomial after removing
the two harmonic factors. Evaluate U,V as formal variables or as reals. -/
theorem tail_kernel_polynomial (p U V : ℝ) (hp : 2 ≤ p) :
    (1+(U+V)/(p-1))*(1-U/p)*(1-V/p) =
      1+(U+V-U^2-V^2)/(p*(p-1))+
      (1/p^2-2/(p*(p-1)))*U*V+(U^2*V+U*V^2)/(p^2*(p-1)) := by
  field_simp [show p≠0 by linarith, show p-1≠0 by linarith] <;> ring

def localDefect (p : ℝ) := 4*|1/(p*(p-1))|+|1/p^2-2/(p*(p-1))|+2*|1/(p^2*(p-1))|

theorem localDefect_le {p : ℝ} (hp : 2≤p) : localDefect p ≤ 13/p^2 := by
  have h₁ : 0<p-1 := by linarith
  have h₂ : 0<p := by linarith
  have hneg : 1/p^2-2/(p*(p-1)) ≤ 0 := by
    field_simp; nlinarith
  unfold localDefect
  rw [abs_of_nonneg (by positivity : 0≤1/(p*(p-1))),abs_of_nonpos hneg,
    abs_of_nonneg (by positivity : 0≤1/(p^2*(p-1)))]
  field_simp; nlinarith

theorem summable_odd_prime_defects :
    Summable (fun p : {p : ℕ // p.Prime ∧ 2<p} => localDefect (p.val:ℝ)) := by
  have hi : Function.Injective (fun p : {p : ℕ // p.Prime ∧ 2<p} => p.val) := Subtype.val_injective
  have hs := ((Real.summable_one_div_nat_pow.mpr (by decide : 1<2)).comp_injective hi).mul_left 13
  apply hs.of_nonneg_of_le
  · intro p; unfold localDefect; positivity
  · intro p
    simpa only [Function.comp_apply,mul_one_div] using
      (localDefect_le (p := p.val) (by exact_mod_cast p.property.2.le))

#print axioms harmonic_rectangle_limit
#print axioms tail_kernel_polynomial
#print axioms summable_odd_prime_defects
end
end MidpointDebit
