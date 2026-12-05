import MidpointProgressions
import WorkbenchTotient
import Mathlib.NumberTheory.Chebyshev

/-!
# Removing the logarithmic prime weight on the fixed interval
Copyright 2026 Yanhao Huang and Contributors from the Goldbach Open Conjecture.
SPDX-License-Identifier: MIT
-/

namespace MidpointSeed
open Finset MidpointRows MidpointWindow
open scoped Classical
noncomputable section

def thetaClass (N m : ℕ) (a : ZMod m) : ℝ :=
  ∑ n ∈ (range (N+1)).filter (fun n => (N-n).Prime ∧ inWindow N (N-n) ∧
    ((N-n : ℕ) : ZMod m) = a), Real.log (N-n : ℕ)

private theorem endpoints {N : ℕ} (hN : 4 ≤ N) : 1 < windowLeft N ∧ 0 ≤ windowLength N := by
  have hh : (0:ℝ) ≤ H N := by positivity
  have hn : (4:ℝ) ≤ N := by exact_mod_cast hN
  unfold windowLeft windowLength
  constructor <;> linarith

theorem mass_bounds {N : ℕ} (hN : 4 ≤ N) :
    windowLength N/(Real.log (windowLeft N+windowLength N)) ≤ primeMass N ∧
      primeMass N ≤ windowLength N/Real.log (windowLeft N) := by
  let X := windowLeft N
  let h := windowLength N
  obtain ⟨hX,hh⟩ := endpoints hN
  change 1 < X at hX
  change 0 ≤ h at hh
  have hXY : X ≤ X+h := by linarith
  have hc : ContinuousOn (fun t : ℝ => (Real.log t)⁻¹) (Set.uIcc X (X+h)) := by
    rw [Set.uIcc_of_le hXY]
    apply ContinuousOn.inv₀
    · exact fun t ht => (Real.continuousAt_log (by linarith [ht.1])).continuousWithinAt
    · exact fun t ht => (Real.log_pos (hX.trans_le ht.1)).ne'
  have hlow := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hXY
    (f := fun _ : ℝ => (Real.log (X+h))⁻¹) (g := fun t : ℝ => (Real.log t)⁻¹)
    intervalIntegrable_const hc.intervalIntegrable
    (fun t ht => inv_anti₀ (Real.log_pos (hX.trans_le ht.1))
      (Real.log_le_log (by linarith [ht.1]) ht.2))
  have hhigh := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hXY
    (f := fun t : ℝ => (Real.log t)⁻¹) (g := fun _ : ℝ => (Real.log X)⁻¹)
    hc.intervalIntegrable intervalIntegrable_const
    (fun t ht => inv_anti₀ (Real.log_pos hX) (Real.log_le_log (by linarith) ht.1))
  simp only [intervalIntegral.integral_const,add_sub_cancel_left,smul_eq_mul] at hlow hhigh
  exact ⟨hlow,hhigh⟩

/-- A theta estimate at the single full interval suffices. The variation
of 1/log contributes only an explicit deterministic error per modulus. -/
theorem prime_error_of_theta {N m : ℕ} (a : ZMod m) (hN : 4 ≤ N) (hm : 0 < m) :
    let X := windowLeft N
    let h := windowLength N
    |primeClass N m a - primeMass N/(m.totient:ℝ)| ≤
      |thetaClass N m a - h/(m.totient:ℝ)|/Real.log X +
      h/(m.totient:ℝ)*((Real.log X)⁻¹-(Real.log (X+h))⁻¹) := by
  intro X h
  obtain ⟨hX,hh⟩ := endpoints hN
  change 1 < X at hX
  change 0 ≤ h at hh
  have hXY : X ≤ X+h := by linarith
  have hL := Real.log_pos hX
  have hY := Real.log_pos (hX.trans_le hXY)
  have hφ : (0:ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  let s := (range (N+1)).filter (fun n => (N-n).Prime ∧ inWindow N (N-n) ∧
    ((N-n : ℕ) : ZMod m) = a)
  have bounds (n : ℕ) (hn : n ∈ s) : Real.log X ≤ Real.log (N-n : ℕ) ∧
      Real.log (N-n : ℕ) ≤ Real.log (X+h) := by
    obtain ⟨hl,hu⟩ := (mem_filter.mp hn).2.2.1
    have hl' : X < ((N-n : ℕ):ℝ) := hl
    have hu' : ((N-n : ℕ):ℝ) ≤ X+h := by unfold X h windowLeft windowLength; linarith
    exact ⟨Real.log_le_log (by linarith) hl'.le,Real.log_le_log (by linarith) hu'⟩
  have h1 := sum_le_sum (s := s) (fun n hn => (bounds n hn).1)
  have h2 := sum_le_sum (s := s) (fun n hn => (bounds n hn).2)
  rw [sum_const,nsmul_eq_mul] at h1 h2
  change primeClass N m a * Real.log X ≤ thetaClass N m a at h1
  change thetaClass N m a ≤ primeClass N m a * Real.log (X+h) at h2
  set E := |thetaClass N m a - h/(m.totient:ℝ)| with hE
  have he := abs_le.mp (le_refl E)
  have hupper : primeClass N m a ≤ (h/(m.totient:ℝ)+E)/Real.log X := by
    apply (le_div_iff₀ hL).mpr; linarith only [h1,he.2]
  have hlower : (h/(m.totient:ℝ)-E)/Real.log (X+h) ≤ primeClass N m a := by
    apply (div_le_iff₀ hY).mpr; linarith only [h2,he.1]
  have hcorr := mul_le_mul_of_nonneg_left (inv_anti₀ hL (Real.log_le_log (by linarith) hXY))
    (show 0 ≤ E by rw [hE]; exact abs_nonneg _)
  obtain ⟨hlo,hhi⟩ := mass_bounds hN
  change h/Real.log (X+h) ≤ primeMass N at hlo
  change primeMass N ≤ h/Real.log X at hhi
  have h₃ := div_le_div_of_nonneg_right hlo hφ.le
  have h₄ := div_le_div_of_nonneg_right hhi hφ.le
  apply abs_le.mpr
  constructor <;> simp only [div_eq_mul_inv] at * <;>
    linarith only [hupper,hlower,hcorr,h₃,h₄]

private theorem reciprocal_variation {X h : ℝ} (hX : 1 < X) (hh : 0 ≤ h) :
    (Real.log X)⁻¹ - (Real.log (X+h))⁻¹ ≤ h/(X*(Real.log X)^2) := by
  have hx : 0 < X := by linarith
  have hy : 0 < X+h := by linarith
  have hl := Real.log_pos hX
  have hlog := Real.log_le_log hx (show X ≤ X+h by linarith)
  have hm := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at hm
  have hy' : 0 < Real.log (X+h) := hl.trans_le hlog
  have hdiff : Real.log (X+h)-Real.log X ≤ h/X := by
    convert hm using 1; field_simp; ring
  calc
    _ = (Real.log (X+h)-Real.log X)/(Real.log X*Real.log (X+h)) := by field_simp
    _ ≤ (h/X)/(Real.log X*Real.log (X+h)) :=
      div_le_div_of_nonneg_right hdiff (mul_nonneg hl.le hy'.le)
    _ ≤ (h/X)/(Real.log X*Real.log X) :=
      div_le_div_of_nonneg_left (div_nonneg hh hx.le) (mul_pos hl hl)
        (mul_le_mul_of_nonneg_left hlog hl.le)
    _ = _ := by ring

private theorem sum_multiples_le {q D : ℕ} (hq : 0 < q) (w : ℕ → ℝ) (hw : ∀ m, 0 ≤ w m) :
    ∑ d ∈ range D, w (q*d) ≤ ∑ m ∈ range (q*D+1), w m := by
  have hinj : (range D : Set ℕ).InjOn (fun d => q*d) :=
    fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hq h
  have hsub : (range D).image (fun d => q*d) ⊆ range (q*D+1) := by
    intro m hm
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hm
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (mem_range.mp hd).le))
  have h := sum_le_sum_of_subset_of_nonneg (f := w) hsub (fun m _ _ => hw m)
  rwa [sum_image hinj] at h

/-- The initial Rosser remainder is controlled by a single ordinary
short-interval theta mean up to qD. The second term is explicit and
contains an extra h/X; no averaging over window positions is required. -/
theorem seedError_of_theta_mean (N q D : ℕ) [Fact q.Prime] (hN : 4 ≤ N)
    (E : ℕ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hθ : ∀ m, 0 < m → m ≤ q*D → ∀ a : ZMod m, IsUnit a →
      |thetaClass N m a - windowLength N/(m.totient:ℝ)| ≤ E m) :
    let X := windowLeft N
    let h := windowLength N
    seedError N q D ≤ ((allowed N q).card:ℝ) * (
      (∑ m ∈ range (q*D+1), E m)/Real.log X +
      h^2/(X*(Real.log X)^2) * (1+Real.log (q*D:ℕ))^2) := by
  intro X h
  obtain ⟨hX,hh⟩ := endpoints hN
  change 1 < X at hX
  change 0 ≤ h at hh
  have hL := Real.log_pos hX
  have hq := (Fact.out : q.Prime).pos
  let V := h^2/(X*(Real.log X)^2)
  have hV : 0 ≤ V := div_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
  let err := fun m : ℕ => E m/Real.log X + V*(1/(m.totient:ℝ))
  have hem (m : ℕ) : 0 ≤ err m :=
    add_nonneg (div_nonneg (hE m) hL.le) (mul_nonneg hV (by positivity))
  have hb := seedError_of_AP N q D (by omega) err hem (by
    intro d hd hdC a ha
    have hdpos : 0 < d := by
      by_contra! h
      have he : d = 0 := by omega
      rw [he,Nat.coprime_zero_left] at hdC
      have hNq := Nat.le_mul_of_pos_right N hq
      omega
    have hp := prime_error_of_theta a hN (Nat.mul_pos hq hdpos)
    have hθ' := hθ (q*d) (Nat.mul_pos hq hdpos) (Nat.mul_le_mul_left q hd.le) a ha
    apply hp.trans
    change _ ≤ E (q*d)/Real.log X + V*(1/((q*d).totient:ℝ))
    apply add_le_add (div_le_div_of_nonneg_right hθ' hL.le)
    calc
      _ ≤ h/((q*d).totient:ℝ)*(h/(X*(Real.log X)^2)) :=
        mul_le_mul_of_nonneg_left (reciprocal_variation hX hh) (div_nonneg hh (by positivity))
      _ = _ := by dsimp [V]; ring)
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  change (∑ d ∈ range D, (E (q*d)/Real.log X + V*(1/((q*d).totient:ℝ)))) ≤ _
  rw [sum_add_distrib,← sum_div,← mul_sum]
  apply add_le_add (div_le_div_of_nonneg_right (sum_multiples_le hq E hE) hL.le)
  apply mul_le_mul_of_nonneg_left _ hV
  apply (sum_multiples_le (D := D) hq (fun m => 1/(m.totient:ℝ)) (fun _ => by positivity)).trans
  have hset : range (q*D+1) = insert 0 (Icc 1 (q*D)) := by
    ext m; simp only [mem_range,mem_insert,mem_Icc]; omega
  rw [hset,sum_insert (by simp)]
  simpa using MidpointWorkbench.sum_inv_totient_le (q*D)

/-- After summation over all moduli, the variation of the logarithmic
prime weight is o(U), uniformly for the auxiliary prime and all qD ≤ N. -/
theorem log_variation_small (B : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ (q : ℕ) [Fact q.Prime], (q:ℝ) ≤ (Real.log N)^B →
      ∀ D : ℕ, q*D ≤ N →
      let X := windowLeft N
      let h := windowLength N
      ((allowed N q).card:ℝ)*(h^2/(X*(Real.log X)^2)*(1+Real.log (q*D:ℕ))^2) ≤ ε*U N := by
  let κ := 2*twinProduct
  have hκ : 0 < κ := singular_constant_pos
  have hs := (isLittleO_log_rpow_rpow_atTop (B+2) (by norm_num [theta] : 0 < 1-theta)).comp_tendsto
    tendsto_natCast_atTop_atTop
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 4
  filter_upwards [hs.def (show 0 < ε*κ/32 by positivity),hlog,Filter.eventually_ge_atTop (4:ℕ)]
    with N hs h4 hN
  intro q _ hq D hD X h
  let L := Real.log N
  change 4 ≤ L at h4
  have hL : 0 < L := by linarith
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨hX,hh⟩ := endpoints hN
  change 1 < X at hX
  change 0 ≤ h at hh
  have hx := Real.log_pos hX
  have hlower : (N:ℝ)/2 ≤ X := by
    change _ ≤ (N:ℝ)/2 + (H N:ℝ)/8
    linarith [show (0:ℝ) ≤ H N by positivity]
  have hLX : L/2 ≤ Real.log X := by
    have htt := Real.log_le_log (by positivity) hlower
    rw [Real.log_div hn.ne' (by norm_num)] at htt
    have htwo := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    change L-Real.log 2 ≤ Real.log X at htt
    linarith
  have hMD : Real.log (q*D:ℕ) ≤ L := by
    rcases Nat.eq_zero_or_pos (q*D) with e|hp
    · simp only [e,Nat.cast_zero,Real.log_zero]; exact hL.le
    · exact Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast hD)
  have hlogQ : (1+Real.log (q*D:ℕ))^2 ≤ (4*Real.log X)^2 :=
    pow_le_pow_left₀ (by linarith [Real.log_natCast_nonneg (q*D)]) (by linarith) 2
  have hcount : ((allowed N q).card:ℝ) ≤ L^B := by
    have hnat : (allowed N q).card ≤ q := by simpa using Finset.card_le_univ (allowed N q)
    exact (show ((allowed N q).card:ℝ) ≤ q by exact_mod_cast hnat).trans hq
  have hH : h ≤ (N:ℝ)^theta := by
    have hceil : (H N:ℝ) < (N:ℝ)^theta+1 := Nat.ceil_lt_add_one (Real.rpow_nonneg hn.le _)
    have hh1 := Real.one_le_rpow (show (1:ℝ) ≤ N by exact_mod_cast (show 1 ≤ N by omega))
      (by norm_num [theta] : 0 ≤ theta)
    change (H N:ℝ)/8 ≤ _
    linarith only [hceil,hh1]
  change ‖L^(B+2)‖ ≤ ε*κ/32*‖(N:ℝ)^(1-theta)‖ at hs
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hL.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hn.le _)] at hs
  have hpow : L^B*L^2 = L^(B+2) := by rw [Real.rpow_add hL]; norm_num
  have hprod : (N:ℝ)^theta*(N:ℝ)^(1-theta) = N := by
    rw [← Real.rpow_add hn,show theta+(1-theta)=1 by ring,Real.rpow_one]
  have hs' : ((allowed N q).card:ℝ)*h*L^2 ≤ ε*κ/32*N := by
    calc
      _ ≤ (L^B*(N:ℝ)^theta)*L^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul hcount hH hh (Real.rpow_nonneg hL.le _)) (sq_nonneg _)
      _ = (N:ℝ)^theta*L^(B+2) := by rw [← hpow]; ring
      _ ≤ _ := by
        have hh' := mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hn.le theta)
        calc
          _ ≤ _ := hh'
          _ = ε*κ/32*((N:ℝ)^theta*(N:ℝ)^(1-theta)) := by ring
          _ = _ := by rw [hprod]
  have hmain : ((allowed N q).card:ℝ)*h*L^2*16 ≤ ε*singularSeries N*X := by
    have hcmp := mul_le_mul_of_nonneg_left hlower (mul_nonneg he.le hκ.le)
    have hσ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (singular_series_lower N) he.le)
      (show 0 ≤ X by linarith)
    change ε*κ*X ≤ _ at hσ
    linarith only [hs',hcmp,hσ]
  calc
    _ ≤ ((allowed N q).card:ℝ)*(h^2/(X*(Real.log X)^2)*(4*Real.log X)^2) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogQ
        (div_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _)))) (Nat.cast_nonneg _)
    _ = (((allowed N q).card:ℝ)*h*L^2*16)/(X*L^2)*h := by field_simp; ring
    _ ≤ (ε*singularSeries N*X)/(X*L^2)*h :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmain (by positivity)) hh
    _ = ε*U N := by change _ = ε*(singularSeries N*h/L^2); field_simp

/-- Fixed-position short-interval mean input, stated for the one
logarithmic saving needed by the seed. The bound is uniform in q. -/
def ThetaMean (B : ℝ) (level : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop, Even N →
    ∀ (q : ℕ) [Fact q.Prime], eligible B N q → ∃ E : ℕ → ℝ,
    (∀ m, 0 ≤ E m) ∧
    (∀ m, 0 < m → m ≤ q*level N → ∀ a : ZMod m, IsUnit a →
      |thetaClass N m a-windowLength N/(m.totient:ℝ)| ≤ E m) ∧
    (∑ m ∈ range (q*level N+1), E m) ≤ C*windowLength N/(Real.log N)^(B+3)

/-- The summed Rosser remainder is o(U) under the fixed-window mean. All
localization, prime-weight variation and polylogarithmic losses are proved. -/
theorem seed_error_small_of_thetaMean {B : ℝ} {level : ℕ → ℕ} (hθ : ThetaMean B level)
    (hrange : ∀ᶠ N : ℕ in Filter.atTop, ∀ (q : ℕ) [Fact q.Prime],
      eligible B N q → q*level N ≤ N) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop, Even N → ∀ (q : ℕ) [Fact q.Prime],
      eligible B N q → seedError N q (level N) ≤ ε*U N := by
  obtain ⟨C,hC,hmean⟩ := hθ
  let κ := 2*twinProduct
  have hκ : 0 < κ := singular_constant_pos
  have hlim := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (2*C/(ε*κ))
  filter_upwards [hmean,hrange,log_variation_small B (ε := ε/2) (by linarith),
    hlim,Filter.eventually_ge_atTop (16:ℕ)] with N hm hr hv hlarge hN
  intro hEven q inst hq
  obtain ⟨E,hE,hap,hsum⟩ := hm hEven q hq
  let h := windowLength N
  let L := Real.log N
  have hn : (16:ℝ) ≤ N := by exact_mod_cast hN
  have hL : 0 < L := Real.log_pos (by linarith)
  have hh : 0 ≤ h := by unfold h windowLength; positivity
  have hlogX : 1 ≤ Real.log (windowLeft N) := by
    have hx : (4:ℝ) ≤ windowLeft N := by unfold windowLeft; linarith [show (0:ℝ) ≤ H N by positivity]
    have hx' := Real.log_le_log (by norm_num : 0 < (4:ℝ)) hx
    have h4 : Real.log (4:ℝ) = 2*Real.log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
    have half := Real.log_le_sub_one_of_pos (inv_pos.mpr (by norm_num : (0:ℝ)<2))
    rw [Real.log_inv] at half
    norm_num at half
    linarith
  have hc : ((allowed N q).card:ℝ) ≤ L^B :=
    (show ((allowed N q).card:ℝ) ≤ q by exact_mod_cast
      (by simpa using Finset.card_le_univ (allowed N q) : (allowed N q).card ≤ q)).trans hq.2.1
  have hl : C ≤ ε*κ/2*L := by
    change 2*C/(ε*κ) ≤ L at hlarge
    have hs := (div_le_iff₀ (mul_pos he hκ)).mp hlarge
    linarith only [hs]
  have hf := seedError_of_theta_mean N q (level N) (by omega) E hE hap
  dsimp only at hf
  rw [mul_add] at hf
  have hv' := hv q hq.2.1 (level N) (hr q hq)
  have hfirst : ((allowed N q).card:ℝ)*
      ((∑ m ∈ range (q*level N+1), E m)/Real.log (windowLeft N)) ≤ ε/2*U N := by
    calc
      _ ≤ L^B*(C*h/L^(B+3)) := mul_le_mul hc
        ((div_le_self (sum_nonneg (fun i _ => hE i)) hlogX).trans hsum)
        (div_nonneg (sum_nonneg (fun i _ => hE i)) (by linarith)) (Real.rpow_nonneg hL.le _)
      _ = C*h/L^3 := by rw [Real.rpow_add hL]; norm_num; field_simp [(Real.rpow_pos_of_pos hL B).ne']
      _ ≤ (ε*κ/2*L)*h/L^3 := by gcongr
      _ ≤ ε/2*U N := by
        have hS : κ ≤ singularSeries N := singular_series_lower N
        change _ ≤ ε/2*(singularSeries N*h/L^2)
        calc
          _ = ε/2*(κ*h/L^2) := by field_simp
          _ ≤ _ := by gcongr
  linarith only [hf,hfirst,hv']

/-- The two remaining inputs for SeedLower at a common level. One is a
Rosser density calculation; the other is fixed-window theta distribution. -/
theorem seedLower_of_main_and_theta {B : ℝ} {level : ℕ → ℕ}
    (hl : ∀ᶠ N : ℕ in Filter.atTop, (N:ℝ)^x₀ ≤ level N)
    (hrange : ∀ᶠ N : ℕ in Filter.atTop, ∀ (q : ℕ) [Fact q.Prime],
      eligible B N q → q*level N ≤ N)
    (hmain : ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in Filter.atTop, Even N →
      ∀ (q : ℕ) [Fact q.Prime], eligible B N q →
        (bq N q*direct x₀-δ)*U N ≤ seedMain N q (level N))
    (hθ : ThetaMean B level) : SeedLower B := by
  apply seedLower_of_rosser level hl
  intro δ hδ
  apply Filter.eventually_atTop.mp
  filter_upwards [hmain δ hδ,seed_error_small_of_thetaMean hθ hrange hδ] with N hm he
  intro ev q inst hq
  exact ⟨hm ev q hq,he ev q hq⟩

/-- The main term after removing the exact prime mass. A modulus
containing a prime factor of Nq contributes zero; the remaining local
factors are exactly 1/(p-1). -/
def rosserDensity (N q D : ℕ) : ℝ :=
  ∑ t ∈ (weightSupport N D).filter (fun t => (t.prod id).Coprime (N*q)),
    MidpointWorkbench.lowerRosserSetWeight D t * ∏ p ∈ t, (1:ℝ)/((p-1:ℕ):ℝ)

private theorem totient_prime_set (t : Finset ℕ) (ht : ∀ p ∈ t, p.Prime) :
    (t.prod id).totient = ∏ p ∈ t, (p-1) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert p t hpt ih =>
    have hp := ht p (mem_insert_self _ _)
    have hs : ∀ r ∈ t, r.Prime := fun r hr => ht r (mem_insert_of_mem hr)
    have hc : p.Coprime (t.prod id) := Nat.coprime_prod_right_iff.mpr (fun r hr =>
      (Nat.coprime_primes hp (hs r hr)).mpr (fun e => hpt (by simpa only [e] using hr)))
    simp only [prod_insert hpt,id_eq]
    change (p * t.prod id).totient = (p-1) * ∏ r ∈ t, (r-1)
    rw [Nat.totient_mul hc,Nat.totient_prime hp,ih hs]

/-- Exact factorization between the archimedean prime mass and the finite
dimension-one Rosser density at every level. -/
theorem seedMain_factor (N q D : ℕ) [Fact q.Prime] :
    seedMain N q D = (((allowed N q).card : ℝ)*primeMass N/((q-1:ℕ):ℝ))*rosserDensity N q D := by
  unfold seedMain rosserDensity
  rw [Finset.mul_sum,Finset.sum_filter]
  apply sum_congr rfl
  intro t ht
  have hpr (p : ℕ) (hp : p ∈ t) : p.Prime :=
    (mem_filter.mp ((mem_powerset.mp (mem_filter.mp ht).1) hp)).2.1
  unfold modelCount
  split_ifs with hc
  · rw [totient_prime_set t hpr,Nat.cast_prod]
    simp only [div_eq_mul_inv,one_mul,mul_inv_rev,Finset.prod_inv_distrib]
    ring
  · simp

/-- Von Mangoldt count on the original interval with its exact half-open
endpoints. The index here is the prime or prime power itself. -/
def psiClass (N m : ℕ) (a : ZMod m) : ℝ :=
  ∑ t ∈ (range (N+1)).filter (fun t => inWindow N t ∧ (t : ZMod m)=a),
    ArithmeticFunction.vonMangoldt t

/-- Prime powers can be removed uniformly from a fixed interval and
class, at a cost bounded by the global Chebyshev prime-power estimate. -/
theorem prime_power_loss {N m : ℕ} (hN : 1 ≤ N) (a : ZMod m) :
    0 ≤ psiClass N m a - thetaClass N m a ∧
    psiClass N m a - thetaClass N m a ≤ 2*Real.sqrt N*Real.log N := by
  classical
  let P := fun t : ℕ => inWindow N t ∧ (t : ZMod m)=a
  let f := fun t : ℕ => if t.Prime ∧ P t then Real.log t else 0
  have hr : thetaClass N m a = ∑ t ∈ range (N+1), f t := by
    unfold thetaClass
    rw [sum_filter]
    simpa only [Nat.add_sub_cancel,f,P] using (Finset.sum_range_reflect f (N+1))
  let g := fun t : ℕ => ArithmeticFunction.vonMangoldt t - (if t.Prime then Real.log t else 0)
  have hg (t : ℕ) : 0 ≤ g t := by
    by_cases ht : t.Prime
    · simp [g,ht,ArithmeticFunction.vonMangoldt_apply_prime ht]
    · simp [g,ht]
  have hcut : psiClass N m a - thetaClass N m a =
      ∑ t ∈ (range (N+1)).filter P, g t := by
    rw [hr]
    unfold psiClass
    simp only [sum_filter, ← sum_sub_distrib]
    apply sum_congr rfl
    intro t _
    change (if P t then ArithmeticFunction.vonMangoldt t else 0) -
      (if t.Prime ∧ P t then Real.log t else 0) = if P t then g t else 0
    by_cases h : P t <;> by_cases ht : t.Prime <;> simp [g,h,ht]
  have htotal : ∑ t ∈ range (N+1), g t = Chebyshev.psi N - Chebyshev.theta N := by
    rw [Chebyshev.psi_eq_sum_Icc,Chebyshev.theta_eq_sum_Icc,Nat.floor_natCast,
      sum_filter,← sum_sub_distrib,Nat.range_succ_eq_Icc_zero]
  rw [hcut]
  refine ⟨sum_nonneg (fun i _ => hg i),?_⟩
  calc
    _ ≤ ∑ t ∈ range (N+1), g t := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun t _ _ => hg t)
    _ = _ := htotal
    _ ≤ _ := (le_abs_self _).trans (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by exact_mod_cast hN))

/-- At a finite level, one uniform allowance per modulus transfers the
von Mangoldt estimate to the prime-only estimate at the same position. -/
theorem theta_error_of_psi {N m : ℕ} (hN : 1 ≤ N) (a : ZMod m) (M E : ℝ)
    (h : |psiClass N m a - M| ≤ E) :
    |thetaClass N m a - M| ≤ E + 2*Real.sqrt N*Real.log N := by
  obtain ⟨h₀,h₁⟩ := prime_power_loss hN a
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1,h.2]

/-- Standard von Mangoldt input at the same fixed position. An explicit
level margin absorbs prime powers after summing over the moduli. -/
theorem thetaMean_of_psiMean {B : ℝ} {level : ℕ → ℕ}
    (hψ : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop, Even N →
      ∀ (q : ℕ) [Fact q.Prime], eligible B N q → ∃ E : ℕ → ℝ,
      (∀ m, 0 ≤ E m) ∧ (∀ m, 0 < m → m ≤ q*level N → ∀ a : ZMod m, IsUnit a →
        |psiClass N m a-windowLength N/(m.totient:ℝ)| ≤ E m) ∧
      (∑ m ∈ range (q*level N+1), E m) ≤ C*windowLength N/(Real.log N)^(B+3))
    (hlevel : ∀ᶠ N : ℕ in Filter.atTop, ∀ (q : ℕ) [Fact q.Prime], eligible B N q →
      ((q*level N+1 : ℕ):ℝ) ≤ windowLength N/(2*Real.sqrt N*(Real.log N)^(B+4))) :
    ThetaMean B level := by
  obtain ⟨C,hC,hmean⟩ := hψ
  refine ⟨C+1,by linarith,?_⟩
  filter_upwards [hmean,hlevel,Filter.eventually_ge_atTop (2:ℕ)] with N hm hl hN
  intro ev q inst hq
  obtain ⟨E,hE,hap,hs⟩ := hm ev q hq
  let L := Real.log N
  have hN' : (1:ℝ) < N := by exact_mod_cast hN
  have hL : 0 < L := Real.log_pos hN'
  have hS : 0 < Real.sqrt N := Real.sqrt_pos.mpr (by linarith)
  let cost := 2*Real.sqrt N*L
  have hc : 0 ≤ cost := by dsimp [cost]; positivity
  refine ⟨fun m => E m+cost,fun m => add_nonneg (hE m) hc,
    fun m hm' hmq a ha => theta_error_of_psi (by omega) a _ _ (hap m hm' hmq a ha),?_⟩
  have hbound := mul_le_mul_of_nonneg_right (hl q hq) hc
  have hg : L^(B+4) = L^(B+3)*L := by
    rw [show B+4 = (B+3)+1 by ring,Real.rpow_add hL, Real.rpow_one]
  change ((q*level N+1 : ℕ):ℝ)*cost ≤ windowLength N/(2*Real.sqrt N*L^(B+4))*cost at hbound
  have hd : windowLength N/(2*Real.sqrt N*L^(B+4))*cost = windowLength N/L^(B+3) := by
    rw [hg]; dsimp [cost]; field_simp [(Real.rpow_pos_of_pos hL (B+3)).ne']
  rw [hd] at hbound
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  change _ ≤ (C+1)*windowLength N/L^(B+3)
  rw [add_mul,add_div,one_mul]
  exact add_le_add hs hbound

#print axioms thetaMean_of_psiMean
#print axioms prime_power_loss
#print axioms theta_error_of_psi
#print axioms seedMain_factor

#print axioms seedLower_of_main_and_theta
#print axioms seed_error_small_of_thetaMean
#print axioms log_variation_small
#print axioms seedError_of_theta_mean
#print axioms prime_error_of_theta
end
end MidpointSeed
