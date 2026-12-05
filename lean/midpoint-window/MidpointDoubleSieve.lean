import MidpointWindow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Integral enclosure for the midpoint window
Copyright 2026 Yanhao Huang and Contributors from the Goldbach Open Conjecture.
SPDX-License-Identifier: MIT

An independent certificate for the same definite integrals. Three quintic
polynomials bound the normalized integrands. Positive coefficients in the
Bernstein basis certify their signs on [0,1]; Lean checks each identity and
integrates the polynomials exactly. No floating-point computation is imported.
-/
namespace MidpointEnclosure
open MidpointWindow MeasureTheory
noncomputable section
set_option maxHeartbeats 2000000

private def poly : List ℝ → ℕ → ℝ → ℝ
  | [], _, _ => 0
  | a::as, n, t => a*t^n + poly as (n+1) t

private def mean : List ℝ → ℕ → ℝ
  | [], _ => 0
  | a::as, n => a/((n:ℝ)+1) + mean as (n+1)

private theorem poly_cont (cs : List ℝ) (n : ℕ) : Continuous (poly cs n) := by
  induction cs generalizing n with
  | nil => exact continuous_const
  | cons a as ih => exact (continuous_const.mul (continuous_id.pow n)).add (ih _)

private theorem poly_integral (cs : List ℝ) (n : ℕ) :
    (∫ t in (0:ℝ)..1, poly cs n t) = mean cs n := by
  induction cs generalizing n with
  | nil => simp [poly, mean]
  | cons a as ih =>
    change (∫ t in (0:ℝ)..1, a*t^n + poly as (n+1) t) = _
    rw [intervalIntegral.integral_add (f := fun t : ℝ => a*t^n) (g := poly as (n+1))
      ((show Continuous (fun t : ℝ => a*t^n) by fun_prop).intervalIntegrable _ _)
      ((poly_cont as _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      integral_pow, ih]
    simp [mean, div_eq_mul_inv]

private def logNum (n d : ℝ) := 2*(15*n*d^4 + 5*n^3*d^2 + 3*n^5)
private def logDen (d : ℝ) := 15*d^5

private theorem log_interval {n d : ℝ} (hd : 0 < d) (hn : 0 ≤ n)
    (hr : n ≤ (11/100)*d) :
    logNum n d / logDen d ≤ Real.log ((d+n)/(d-n)) ∧
    Real.log ((d+n)/(d-n)) ≤ logNum n d / logDen d + 1/10^6 := by
  let x := n/d
  have hx : 0 ≤ x := div_nonneg hn hd.le
  have hb : x ≤ 11/100 := (div_le_iff₀ hd).2 hr
  have hx1 : x < 1 := by linarith
  have hratio : (1+x)/(1-x) = (d+n)/(d-n) := by
    dsimp [x]; field_simp
  have hpoly : logNum n d / logDen d = 2*(x + x^3/3 + x^5/5) := by
    dsimp [logNum, logDen, x]; field_simp; ring
  have lo := Real.sum_range_le_log_div hx hx1 3
  have hi := Real.log_div_le_sum_range_add hx hx1 3
  rw [hratio] at hi lo
  norm_num [Finset.sum_range_succ] at hi lo
  have h7 := pow_le_pow_left₀ hx hb 7
  have h2 := pow_le_pow_left₀ hx hb 2
  have htail : x^7/(1-x^2) ≤ 1/(2*10^6) := by
    apply (div_le_iff₀ (by linarith only [h2] : 0 < 1-x^2)).2
    linarith only [h2, h7]
  rw [hpoly]
  constructor <;> linarith

private def v₁ (t : ℝ) : ℝ := 37/120 + (1/20)*t
private def v₂ (t : ℝ) : ℝ := 37/120 + (1/40)*t
private def v₃ (t : ℝ) : ℝ := 49/500 + (701/8000)*t
private def W (v : ℝ) := v*(1-v)
private def gap (v : ℝ) := 1/4-(c-v)*(83/240)
private def inner₁ (v : ℝ) := Real.log ((1-v-u)/u)/W v
private def inner₂ (v : ℝ) := Real.log ((1-2*v)/v)/W v
private def outer (v : ℝ) :=
  (G - Real.log (z/u)^3/(12*u*gap v))/(v*(c-v))

private theorem stretch (f : ℝ → ℝ) (a b : ℝ) :
    (∫ x in a..b, f x) = (b-a)*(∫ t in (0:ℝ)..1, f (a+(b-a)*t)) := by
  rw [intervalIntegral.mul_integral_comp_add_mul]; norm_num

private def p₁ : List ℝ := [(20418217/20000000 : ℝ), (-140672603/200000000 : ℝ), (17641857/500000000 : ℝ), (-3710971/250000000 : ℝ), (331027/250000000 : ℝ), (-246243/1000000000 : ℝ)]

private theorem witness₁ (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    let v := v₁ t
    0 ≤ logNum (1-2*u-v) (1-v) - poly p₁ 0 t * W v * logDen (1-v) := by
  have h : 0 ≤ 1-t := by linarith
  dsimp only
  calc
    (0 : ℝ) ≤ (16948957266299/477757440000000000000 : ℝ) * t^0 * (1-t)^12 +
        (875992159056179/4777574400000000000000 : ℝ) * t^1 * (1-t)^11 +
        (89512110043083773/23887872000000000000000 : ℝ) * t^2 * (1-t)^10 +
        (21982775200669147/1592524800000000000000 : ℝ) * t^3 * (1-t)^9 +
        (86136773956270333/4777574400000000000000 : ℝ) * t^4 * (1-t)^8 +
        (159030020921809813/23887872000000000000000 : ℝ) * t^5 * (1-t)^7 +
        (17691420626247929/23887872000000000000000 : ℝ) * t^6 * (1-t)^6 +
        (298299167649006997/23887872000000000000000 : ℝ) * t^7 * (1-t)^5 +
        (91856938821802063/4777574400000000000000 : ℝ) * t^8 * (1-t)^4 +
        (6587255329911971/597196800000000000000 : ℝ) * t^9 * (1-t)^3 +
        (10113347671185817/3981312000000000000000 : ℝ) * t^10 * (1-t)^2 +
        (26990081489173/147456000000000000000 : ℝ) * t^11 * (1-t)^1 +
        (61382425601669/2388787200000000000000 : ℝ) * t^12 * (1-t)^0 := by positivity
    _ = _ := by
      simp only [poly, p₁, v₁, logNum, logDen, W, u]
      norm_num; ring

private def p₂ : List ℝ := [(1020915621/1000000000 : ℝ), (-259419571/250000000 : ℝ), (25143281/1000000000 : ℝ), (-8469637/1000000000 : ℝ), (167121/1000000000 : ℝ), (-7359/100000000 : ℝ)]

private theorem witness₂ (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    let v := v₂ t
    0 ≤ poly p₂ 0 t * W v * logDen (1-v) - (logNum (1-3*v) (1-v) + logDen (1-v)/10^6) := by
  have h : 0 ≤ 1-t := by linarith
  dsimp only
  calc
    (0 : ℝ) ≤ (5339635822019/884736000000000000000 : ℝ) * t^0 * (1-t)^12 +
        (1040960095584353/23887872000000000000000 : ℝ) * t^1 * (1-t)^11 +
        (877649887830977/1592524800000000000000 : ℝ) * t^2 * (1-t)^10 +
        (1082698083598057/497664000000000000000 : ℝ) * t^3 * (1-t)^9 +
        (27577274510723869/7962624000000000000000 : ℝ) * t^4 * (1-t)^8 +
        (2145725060289229/995328000000000000000 : ℝ) * t^5 * (1-t)^7 +
        (1232648136659/2073600000000000000 : ℝ) * t^6 * (1-t)^6 +
        (390264921181/207360000000000000 : ℝ) * t^7 * (1-t)^5 +
        (1013328277/311040000000000 : ℝ) * t^8 * (1-t)^4 +
        (1373327/648000000000 : ℝ) * t^9 * (1-t)^3 +
        (968923/1822500000000 : ℝ) * t^10 * (1-t)^2 +
        (169/5062500000 : ℝ) * t^11 * (1-t)^1 +
        (1/189843750 : ℝ) * t^12 * (1-t)^0 := by positivity
    _ = _ := by
      simp only [poly, p₂, v₂, logNum, logDen, W]
      norm_num; ring

private def p₃ : List ℝ := [(47736151/500000000 : ℝ), (-471567/40000000 : ℝ), (5032077/200000000 : ℝ), (-3273153/250000000 : ℝ), (483877/62500000 : ℝ), (-687509/500000000 : ℝ)]

private theorem witness₃ (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    let v := v₃ t
    0 ≤ (8456/10^6)*gap v - (MidpointGrid.cubicTicks : ℝ)/MidpointGrid.scale/(12*u) - poly p₃ 0 t * v*(c-v)*gap v := by
  have h : 0 ≤ 1-t := by linarith
  dsimp only
  calc
    (0 : ℝ) ≤ (1488598091513521/35520000000000000000000 : ℝ) * t^0 * (1-t)^8 +
        (8318887617256971/37888000000000000000000 : ℝ) * t^1 * (1-t)^7 +
        (653275358592168731/227328000000000000000000 : ℝ) * t^2 * (1-t)^6 +
        (1987758948540779687/757760000000000000000000 : ℝ) * t^3 * (1-t)^5 +
        (865516477049519/1515520000000000000000000 : ℝ) * t^4 * (1-t)^4 +
        (14445522659716939411/4546560000000000000000000 : ℝ) * t^5 * (1-t)^3 +
        (2806030232342345027/909312000000000000000000 : ℝ) * t^6 * (1-t)^2 +
        (66639304203729271/181862400000000000000000 : ℝ) * t^7 * (1-t)^1 +
        (390579312282377/6062080000000000000000 : ℝ) * t^8 * (1-t)^0 := by positivity
    _ = _ := by
      simp only [poly, p₃, v₃, gap, c, MidpointGrid.cubicTicks, MidpointGrid.scale, u]
      norm_num; ring

private theorem row₁ (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    poly p₁ 0 t ≤ inner₁ (v₁ t) := by
  let v := v₁ t
  have hv : 37/120 ≤ v ∧ v ≤ 43/120 := by dsimp [v,v₁]; constructor <;> linarith [ht.1,ht.2]
  have hd : 0 < 1-v := by linarith [hv.2]
  have hW : 0 < W v := mul_pos (by linarith [hv.1]) hd
  have hD : 0 < logDen (1-v) := by dsimp [logDen]; positivity
  have L := (log_interval (d := 1-v) (n := 1-2*u-v) hd
    (by unfold u; linarith [hv.2]) (by unfold u; linarith [hv.1])).1
  have eqn : ((1-v)+(1-2*u-v))/((1-v)-(1-2*u-v)) = (1-v-u)/u := by unfold u; field_simp; ring
  rw [eqn] at L
  have W₁ := witness₁ t ht.1 ht.2
  change 0 ≤ logNum (1-2*u-v) (1-v) - poly p₁ 0 t * W v * logDen (1-v) at W₁
  have hp := (le_div_iff₀ hD).2 (sub_nonneg.mp W₁)
  exact (le_div_iff₀ hW).2 (hp.trans L)

private theorem row₂ (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    inner₂ (v₂ t) ≤ poly p₂ 0 t := by
  let v := v₂ t
  have hv : 37/120 ≤ v ∧ v ≤ 1/3 := by dsimp [v,v₂]; constructor <;> linarith [ht.1,ht.2]
  have hvp : 0 < v := by linarith [hv.1]
  have hd : 0 < 1-v := by linarith [hv.2]
  have hW : 0 < W v := mul_pos hvp hd
  have hD : 0 < logDen (1-v) := by dsimp [logDen]; positivity
  have L := (log_interval (d := 1-v) (n := 1-3*v) hd
    (by linarith [hv.2]) (by linarith [hv.1])).2
  have eqn : ((1-v)+(1-3*v))/((1-v)-(1-3*v)) = (1-2*v)/v := by
    rw [show (1-v)-(1-3*v) = 2*v by ring]; field_simp; ring
  rw [eqn] at L
  have W₂ := witness₂ t ht.1 ht.2
  change 0 ≤ poly p₂ 0 t * W v * logDen (1-v) -
    (logNum (1-3*v) (1-v) + logDen (1-v)/10^6) at W₂
  have hp : logNum (1-3*v) (1-v)/logDen (1-v) ≤ poly p₂ 0 t * W v - 1/10^6 := by
    apply (div_le_iff₀ hD).2; linarith
  change Real.log ((1-2*v)/v)/W v ≤ _
  apply (div_le_iff₀ hW).2
  linarith only [L,hp]

private theorem integrate_lower (f : ℝ → ℝ) (cs : List ℝ)
    (hf : ContinuousOn f (Set.Icc 0 1))
    (hp : ∀ t ∈ Set.Icc 0 1, poly cs 0 t ≤ f t) :
    mean cs 0 ≤ ∫ t in (0:ℝ)..1, f t := by
  rw [← poly_integral]
  apply intervalIntegral.integral_mono_on (by norm_num) ((poly_cont cs 0).intervalIntegrable _ _)
    (ContinuousOn.intervalIntegrable (by simpa only [Set.uIcc_of_le zero_le_one] using hf)) hp

private theorem integrate_upper (f : ℝ → ℝ) (cs : List ℝ)
    (hf : ContinuousOn f (Set.Icc 0 1))
    (hp : ∀ t ∈ Set.Icc 0 1, f t ≤ poly cs 0 t) :
    (∫ t in (0:ℝ)..1, f t) ≤ mean cs 0 := by
  rw [← poly_integral]
  apply intervalIntegral.integral_mono_on (by norm_num)
    (ContinuousOn.intervalIntegrable (by simpa only [Set.uIcc_of_le zero_le_one] using hf))
    ((poly_cont cs 0).intervalIntegrable _ _) hp

theorem inner_gain : (8456/10^6 : ℝ) ≤ G := by
  have hl := integrate_lower (fun t => inner₁ (v₁ t)) p₁ (by
    intro t ht
    have ht₀ := ht.1
    have ht₁ := ht.2
    apply ContinuousAt.continuousWithinAt
    have hc : Continuous v₁ := by unfold v₁; fun_prop
    have hv : 0 < v₁ t := by unfold v₁; linarith
    have hd : 0 < 1-v₁ t := by unfold v₁; linarith
    have hn : 0 < 1-v₁ t-u := by unfold v₁ u; linarith
    have hu : 0 < u := by norm_num [u]
    change ContinuousAt (fun x => Real.log ((1-v₁ x-u)/u)/(v₁ x*(1-v₁ x))) t
    fun_prop (disch := first | exact (div_pos hn hu).ne' | exact (mul_pos hv hd).ne' | exact hu.ne')) row₁
  have hu := integrate_upper (fun t => inner₂ (v₂ t)) p₂ (by
    intro t ht
    have ht₀ := ht.1
    have ht₁ := ht.2
    apply ContinuousAt.continuousWithinAt
    have hc : Continuous v₂ := by unfold v₂; fun_prop
    have hv : 0 < v₂ t := by unfold v₂; linarith
    have hd : 0 < 1-v₂ t := by unfold v₂; linarith
    have hn : 0 < 1-2*v₂ t := by unfold v₂; linarith
    change ContinuousAt (fun x => Real.log ((1-2*v₂ x)/v₂ x)/(v₂ x*(1-v₂ x))) t
    fun_prop (disch := first | exact (div_pos hn hv).ne' | exact (mul_pos hv hd).ne' | exact hv.ne')) row₂
  change _ ≤ (∫ v in u..z, inner₁ v) - 2*(∫ v in u..(1/3:ℝ), inner₂ v)
  rw [stretch inner₁, stretch inner₂]
  have h1 : z-u = 1/20 := by norm_num [u,z]
  have h2 : (1/3:ℝ)-u = 1/40 := by norm_num [u]
  rw [h1,h2]
  change _ ≤ (1/20)*(∫ t in (0:ℝ)..1, inner₁ (v₁ t)) -
    2*((1/40)*(∫ t in (0:ℝ)..1, inner₂ (v₂ t)))
  norm_num [p₁,p₂,mean] at hl hu
  linarith

private theorem row₃ (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    poly p₃ 0 t ≤ outer (v₃ t) := by
  let v := v₃ t
  have hv : 49/500 ≤ v ∧ v ≤ 297/1600 := by dsimp [v,v₃]; constructor <;> linarith [ht.1,ht.2]
  have hg : 0 < gap v := by unfold gap c; linarith [hv.1]
  have hb : 0 < c-v := by unfold c; linarith [hv.2]
  have hvb : 0 < v*(c-v) := mul_pos (by linarith [hv.1]) hb
  have h12 : 0 < 12*u := by norm_num [u]
  have hlog : Real.log (z/u)^3 ≤ (MidpointGrid.cubicTicks : ℝ)/MidpointGrid.scale := by
    convert MidpointGrid.logCube_le using 1; norm_num [z,u]
  have hw := witness₃ t ht.1 ht.2
  change 0 ≤ (8456/10^6)*gap v - (MidpointGrid.cubicTicks : ℝ)/MidpointGrid.scale/(12*u) -
    poly p₃ 0 t * v*(c-v)*gap v at hw
  have hw' := mul_le_mul_of_nonneg_right inner_gain hg.le
  have hc := div_le_div_of_nonneg_right hlog h12.le
  change poly p₃ 0 t ≤ (G-Real.log (z/u)^3/(12*u*gap v))/(v*(c-v))
  apply (le_div_iff₀ hvb).2
  rw [← div_div]
  apply (le_sub_comm).2
  apply (div_le_iff₀ hg).2
  linarith only [hc,hw,hw']

theorem gridEnclosure : GridEnclosure := by
  have hs := integrate_lower (fun t => outer (v₃ t)) p₃ (by
    intro t ht
    have ht₀ := ht.1
    have ht₁ := ht.2
    apply ContinuousAt.continuousWithinAt
    have hv : Continuous v₃ := by unfold v₃; fun_prop
    have hg : Continuous gap := by unfold gap; fun_prop
    have hp : 0 < v₃ t := by unfold v₃; linarith
    have hb : 0 < c-v₃ t := by unfold c v₃; linarith
    have hgap : 0 < gap (v₃ t) := by unfold gap v₃ c; linarith
    have hu : 0 < 12*u := by norm_num [u]
    unfold outer
    fun_prop (disch := first | exact (mul_pos hu hgap).ne' | exact (mul_pos hp hb).ne')) row₃
  have hcorr : correction = ∫ x in (49/500:ℝ)..(c/2), outer x := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [Set.uIcc_of_le (by norm_num [c])] at hv
    have h1 := hv.1
    have h2 := hv.2
    change 49/500 ≤ v at h1
    change v ≤ c/2 at h2
    have hb : c-v ≠ 0 := by unfold c at *; linarith
    have he : 1/4+(c-v)*(1-3*z)/2-(c-v)*u = gap v := by unfold z u gap; ring
    change (G/(c-v) - Real.log (z/u)^3/(12*(c-v)*u*(1/4+(c-v)*(1-3*z)/2-(c-v)*u)))/v = _
    rw [he]
    unfold outer
    field_simp
  unfold GridEnclosure
  rw [hcorr, stretch outer, show c/2-49/500 = 701/8000 by norm_num [c]]
  change (MidpointGrid.gain : ℝ) ≤ (701/8000)*(∫ t in (0:ℝ)..1, outer (v₃ t))
  rw [MidpointGrid.gain_eq]
  push_cast
  norm_num [p₃,mean] at hs
  linarith

/-- Unconditional real coefficient inequality from the end of §5.
Both definite integrals and the real logarithm occur in the conclusion. -/
theorem paper_coefficient :
    (515753713 / 10^13 : ℝ) ≤ direct yStar + correction := by
  have lower := gridEnclosure
  change (MidpointGrid.gain : ℝ) ≤ correction at lower
  rw [direct_at_yStar]
  linarith only [MidpointGrid.net_ge, lower]

/-- Theorem 1 with the sole remaining analytic premise (the sieve rows of §§2–4). -/
theorem signed_window {B : ℝ} (hB : 0 < B) (rows : RowEstimate B) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → ∀ (q : ℕ) [Fact q.Prime], eligible B N q →
      ∀ y : ℝ, k ≤ y → y ≤ yStar → (515/10^7 : ℝ)*bq N q*U N ≤ (F N q y : ℝ) :=
  MidpointWindow.signed_window_of_estimates hB rows gridEnclosure

theorem signed_window_positive {B : ℝ} (hB : 0 < B) (rows : RowEstimate B) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → ∀ (q : ℕ) [Fact q.Prime], eligible B N q →
      ∀ y : ℝ, k ≤ y → y ≤ yStar → 0 < F N q y := by
  obtain ⟨N₁, h⟩ := signed_window hB rows
  refine ⟨max N₁ 2, ?_⟩
  intro N hN hev q inst hq y hy₁ hy₂
  have hb := bq_lower N q hq.1
  have hs := U_pos ((le_max_right _ _).trans hN)
  have hcount := h N ((le_max_left _ _).trans hN) hev q hq y hy₁ hy₂
  have hp : (0 : ℝ) < (F N q y : ℝ) := lt_of_lt_of_le
    (mul_pos (mul_pos (by norm_num) (by linarith only [hb])) hs) hcount
  exact_mod_cast hp

#print axioms gridEnclosure
#print axioms paper_coefficient
#print axioms signed_window
#print axioms signed_window_positive

end
end MidpointEnclosure
