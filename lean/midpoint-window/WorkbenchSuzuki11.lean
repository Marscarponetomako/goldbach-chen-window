import WorkbenchSuzuki10

/-! Apache-2.0. Selected from the Goldbach workbench at 064e51fa1ca0f23779381a45da25e4ec4f2944fb. See LICENSE-workbench.txt. -/

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiProposition118SourceTailPairingZero
section

open scoped Classical BigOperators Interval
open Finset Set Filter Topology MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory

open SuzukiFiniteContinuousLayers
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 800000 in
theorem suzukiProposition118SourceParitySeries_le_hat
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 2 ≤ s →
      suzukiProposition118SourceTPlus s ≤ C * s * H.T .plus s ∧
      suzukiProposition118SourceTMinus s ≤ C * s * H.T .minus s := by
  obtain ⟨C, hC, hall⟩ := lemma132_finiteLayerHatUniform_slack hH
  refine ⟨C, le_trans (by norm_num) hC, ?_⟩
  intro s hs
  have hspos : 0 < s := by linarith
  constructor
  · have hpartial : ∀ m : ℕ,
        suzukiOddSourceUpperPartialSum m s ≤ C * s * H.T .plus s := by
      intro m
      cases m with
      | zero =>
          simp [suzukiOddSourceUpperPartialSum]
          exact mul_nonneg (mul_nonneg (le_trans (by norm_num) hC) hspos.le)
            (hH.positive .plus s hspos).le
      | succ m =>
          have hOdd : Odd (2 * m + 1) := Nat.odd_iff.mpr (by omega)
          have hdom : s ∈ KappaOneModel.parityDomain 2 (2 * m + 1) := by
            simp [KappaOneModel.parityDomain]
            linarith
          have hbound := hall (2 * m + 1) s (by omega) hdom
          rw [ErrorSign.ofDepth_of_odd hOdd] at hbound
          apply le_of_mul_le_mul_left _ hspos
          rw [← finiteSourceLayer_two_mul_add_one_eq_oddPartialSum]
          calc
            s * finiteSourceLayer 1 2 (2 * m + 1) s ≤
                C * s ^ 2 * H.T .plus s := hbound
            _ = s * (C * s * H.T .plus s) := by ring
    have hlim :=
      (summable_suzukiProposition118SourceTPlus_of_sourceContract hH
        (by linarith : 1 < s)).hasSum.tendsto_sum_nat
    exact le_of_tendsto' hlim (by
      intro m
      simpa [suzukiProposition118SourceTPlus, suzukiOddSourceUpperPartialSum] using
        hpartial m)
  · have hpartial : ∀ m : ℕ,
        suzukiEvenSourceLowerPartialSum m s ≤ C * s * H.T .minus s := by
      intro m
      cases m with
      | zero =>
          simp [suzukiEvenSourceLowerPartialSum]
          exact mul_nonneg (mul_nonneg (le_trans (by norm_num) hC) hspos.le)
            (hH.positive .minus s hspos).le
      | succ m =>
          have hEven : Even (2 * (m + 1)) := even_two_mul (m + 1)
          have hdom : s ∈ KappaOneModel.parityDomain 2 (2 * (m + 1)) := by
            simp [KappaOneModel.parityDomain, Nat.even_iff.mp hEven, hs]
          have hbound := hall (2 * (m + 1)) s (by omega) hdom
          rw [ErrorSign.ofDepth_of_even hEven] at hbound
          rw [suzukiEvenSourceLowerPartialSum_eq_finiteSourceLayer]
          apply le_of_mul_le_mul_left _ hspos
          calc
            s * finiteSourceLayer 1 2 (2 * (m + 1)) s ≤
                C * s ^ 2 * H.T .minus s := hbound
            _ = s * (C * s * H.T .minus s) := by ring
    have hlim :=
      (summable_suzukiProposition118SourceTMinus_of_sourceContract hH hs).hasSum.tendsto_sum_nat
    exact le_of_tendsto' hlim (by
      intro m
      simpa [suzukiProposition118SourceTMinus, suzukiEvenSourceLowerPartialSum] using
        hpartial m)

set_option maxHeartbeats 800000 in
theorem suzukiProposition118SourceQ_nonneg_and_le_hat
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 2 ≤ s →
      0 ≤ suzukiProposition118SourceQ s ∧
      suzukiProposition118SourceQ s ≤ C * s * (H.T .plus s + H.T .minus s) := by
  obtain ⟨C, hC, hseries⟩ := suzukiProposition118SourceParitySeries_le_hat hH
  refine ⟨C, hC, ?_⟩
  intro s hs
  have hs1 : 1 < s := by linarith
  have hplus0 : 0 ≤ suzukiProposition118SourceTPlus s :=
    tsum_nonneg (suzukiLayer_one_two_odd_nonneg hs1)
  have hminus0 : 0 ≤ suzukiProposition118SourceTMinus s :=
    tsum_nonneg (fun k => suzukiLayer_one_two_even_nonneg hs k)
  rw [suzukiProposition118SourceQ, if_neg (not_lt.mpr hs)]
  refine ⟨add_nonneg hplus0 hminus0, ?_⟩
  rcases hseries s hs with ⟨hp, hm⟩
  calc
    suzukiProposition118SourceTPlus s + suzukiProposition118SourceTMinus s ≤
        C * s * H.T .plus s + C * s * H.T .minus s := add_le_add hp hm
    _ = C * s * (H.T .plus s + H.T .minus s) := by ring

set_option maxHeartbeats 800000 in
theorem suzukiProposition118SourceQ_eventually_le_mul_exp
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ s : ℝ in atTop,
      0 ≤ suzukiProposition118SourceQ s ∧
      suzukiProposition118SourceQ s ≤ D * s * Real.exp (-s) := by
  obtain ⟨C, hC, hQ⟩ := suzukiProposition118SourceQ_nonneg_and_le_hat hH
  rcases hH.t5 .plus with ⟨Cp, hCp, hp⟩
  rcases hH.t5 .minus with ⟨Cm, hCm, hm⟩
  refine ⟨C * (Cp + Cm), mul_nonneg hC (add_nonneg hCp hCm), ?_⟩
  filter_upwards [hp, hm, eventually_ge_atTop (2 : ℝ)] with s hps hms hs
  have hs0 : 0 ≤ s := by linarith
  have hTp0 := (hH.positive .plus s (by linarith : 0 < s)).le
  have hTm0 := (hH.positive .minus s (by linarith : 0 < s)).le
  have hsum : H.T .plus s + H.T .minus s ≤ (Cp + Cm) * Real.exp (-s) := by
    rw [← abs_of_nonneg hTp0, ← abs_of_nonneg hTm0]
    linarith
  rcases hQ s hs with ⟨hQ0, hQle⟩
  refine ⟨hQ0, hQle.trans ?_⟩
  calc
    C * s * (H.T .plus s + H.T .minus s) ≤
        C * s * ((Cp + Cm) * Real.exp (-s)) :=
      mul_le_mul_of_nonneg_left hsum (mul_nonneg hC hs0)
    _ = (C * (Cp + Cm)) * s * Real.exp (-s) := by ring

set_option maxHeartbeats 800000 in
theorem suzukiProposition118SourceQ_weighted_eventual_bound
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ s : ℝ in atTop,
      0 ≤ s ^ 2 * suzukiProposition118SourceQ s ∧
      s ^ 2 * suzukiProposition118SourceQ s ≤
        D * (s ^ 3 * Real.exp (-s)) := by
  obtain ⟨D, hD, hQ⟩ := suzukiProposition118SourceQ_eventually_le_mul_exp hH
  refine ⟨D, hD, ?_⟩
  filter_upwards [hQ, eventually_ge_atTop (0 : ℝ)] with s hQp hs
  rcases hQp with ⟨hQ0, hQle⟩
  refine ⟨mul_nonneg (sq_nonneg s) hQ0, ?_⟩
  calc
    s ^ 2 * suzukiProposition118SourceQ s ≤ s ^ 2 * (D * s * Real.exp (-s)) :=
      mul_le_mul_of_nonneg_left hQle (sq_nonneg s)
    _ = D * (s ^ 3 * Real.exp (-s)) := by ring

set_option maxHeartbeats 800000 in
theorem tendsto_suzukiProposition118SourceQ_weighted_zero
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    Tendsto (fun s : ℝ => s ^ 2 * suzukiProposition118SourceQ s) atTop (𝓝 0) := by
  obtain ⟨D, hD, hbound⟩ := suzukiProposition118SourceQ_weighted_eventual_bound hH
  apply squeeze_zero' (hbound.mono fun _ hs => hs.1)
    (hbound.mono fun _ hs => hs.2)
  simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).const_mul D

set_option maxHeartbeats 800000 in
theorem tendsto_suzukiProposition118SourceQ_pairing_integral_zero
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    Tendsto (fun s : ℝ => ∫ t in s - 1..s,
      suzukiProposition118KappaOneSourceAdjoint (t + 1) *
        suzukiProposition118SourceQ t) atTop (𝓝 0) := by
  obtain ⟨D, hD, hQ⟩ := suzukiProposition118SourceQ_eventually_le_mul_exp hH
  rcases eventually_atTop.1 hQ with ⟨A, hA⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (show Tendsto (fun s : ℝ => (D * Real.exp 1) *
        (s ^ 2 * Real.exp (-s))) atTop (𝓝 0) by
      simpa using tendsto_const_nhds.mul
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2))
  filter_upwards [eventually_ge_atTop (max 3 (A + 1))] with s hs
  have hs3 : 3 ≤ s := le_trans (le_max_left _ _) hs
  have hAs : A + 1 ≤ s := le_trans (le_max_right _ _) hs
  have hab : s - 1 ≤ s := by linarith
  have hint :
      ‖∫ t in s - 1..s,
        suzukiProposition118KappaOneSourceAdjoint (t + 1) *
          suzukiProposition118SourceQ t‖ ≤
        (D * Real.exp 1 * s ^ 2 * Real.exp (-s)) * |s - (s - 1)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    have ht' : t ∈ Ioc (s - 1) s := by simpa [uIoc_of_le hab] using ht
    have htA : A ≤ t := by linarith [ht'.1, hAs]
    rcases hA t htA with ⟨hQt0, hQt⟩
    have ht0 : 0 ≤ t := by linarith [ht'.1, hs3]
    have hts : t ≤ s := ht'.2
    rw [suzukiProposition118KappaOneSourceAdjoint]
    norm_num only [add_sub_cancel_right]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht0 hQt0)]
    calc
      t * suzukiProposition118SourceQ t ≤ t * (D * t * Real.exp (-t)) :=
        mul_le_mul_of_nonneg_left hQt ht0
      _ ≤ D * s ^ 2 * Real.exp (-t) := by
        have htt : t * t ≤ s * s := mul_self_le_mul_self ht0 hts
        calc
          t * (D * t * Real.exp (-t)) =
              (D * Real.exp (-t)) * (t * t) := by ring
          _ ≤ (D * Real.exp (-t)) * (s * s) :=
            mul_le_mul_of_nonneg_left htt (mul_nonneg hD (Real.exp_pos (-t)).le)
          _ = D * s ^ 2 * Real.exp (-t) := by ring
      _ ≤ D * s ^ 2 * (Real.exp 1 * Real.exp (-s)) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hD (sq_nonneg s))
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [ht'.1])
      _ = D * Real.exp 1 * s ^ 2 * Real.exp (-s) := by ring
  rw [show |s - (s - 1)| = 1 by rw [abs_eq_self.mpr] <;> linarith, mul_one] at hint
  simpa [mul_assoc, mul_left_comm, mul_comm] using hint

set_option maxHeartbeats 800000 in
theorem tendsto_suzukiProposition118SourceQ_pairing_point_zero
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    Tendsto (fun s : ℝ => s * suzukiProposition118KappaOneSourceAdjoint s *
      suzukiProposition118SourceQ s) atTop (𝓝 0) := by
  obtain ⟨D, hD, hbound⟩ := suzukiProposition118SourceQ_weighted_eventual_bound hH
  have hpoint : ∀ᶠ s : ℝ in atTop,
      0 ≤ s * suzukiProposition118KappaOneSourceAdjoint s *
        suzukiProposition118SourceQ s ∧
      s * suzukiProposition118KappaOneSourceAdjoint s *
        suzukiProposition118SourceQ s ≤ s ^ 2 * suzukiProposition118SourceQ s := by
    filter_upwards [hbound, eventually_ge_atTop (2 : ℝ)] with s hbound_s hs
    have hs0 : 0 < s := by linarith
    have hQ0 : 0 ≤ suzukiProposition118SourceQ s :=
      nonneg_of_mul_nonneg_right hbound_s.1 (sq_pos_of_pos hs0)
    rw [suzukiProposition118KappaOneSourceAdjoint]
    constructor
    · exact mul_nonneg (mul_nonneg hs0.le (by linarith)) hQ0
    · exact mul_le_mul_of_nonneg_right (by nlinarith : s * (s - 1) ≤ s ^ 2) hQ0
  exact squeeze_zero' (hpoint.mono fun _ hs => hs.1)
    (hpoint.mono fun _ hs => hs.2)
    (tendsto_suzukiProposition118SourceQ_weighted_zero hH)

set_option maxHeartbeats 800000 in
theorem tendsto_suzukiProposition118SourceQPairing_zero
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    Tendsto suzukiProposition118SourceQPairing atTop (𝓝 0) := by
  have hp := tendsto_suzukiProposition118SourceQ_pairing_point_zero hH
  have hi := tendsto_suzukiProposition118SourceQ_pairing_integral_zero hH
  change Tendsto
    (section10SignedPairing 1 suzukiProposition118SourceQ
      suzukiProposition118KappaOneSourceAdjoint) atTop (𝓝 0)
  rw [show section10SignedPairing 1 suzukiProposition118SourceQ
      suzukiProposition118KappaOneSourceAdjoint =
      (fun s : ℝ => s * suzukiProposition118KappaOneSourceAdjoint s *
        suzukiProposition118SourceQ s -
        ∫ t in s - 1..s,
          suzukiProposition118KappaOneSourceAdjoint (t + 1) *
            suzukiProposition118SourceQ t) by
    funext s
    simp [section10SignedPairing]
  ]
  simpa using hp.sub hi

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiProposition118FinitePrefixPairing
section

open scoped Classical BigOperators Interval
open Finset Set Filter Topology MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory

open SuzukiFiniteContinuousLayers
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 800000 in
theorem suzukiLayer_weighted_eq_integral_to_upper
    {β s : ℝ} {n : ℕ} (hβ : 1 < β) (hn : 2 ≤ n)
    (hs : β + sourceEpsilon n ≤ s) :
    s * suzukiLayer 1 β n s =
      ∫ t in s..(β + n), suzukiLayer 1 β (n - 1) (t - 1) := by
  have hs0 : 0 < s := by
    have heps : (0 : ℝ) ≤ sourceEpsilon n := Nat.cast_nonneg _
    linarith
  rw [show s * suzukiLayer 1 β n s = suzukiLayerNumerator 1 β n s by
    simpa using rpow_mul_suzukiLayer 1 β n hs0]
  rw [SwitchingPrinciple.suzukiLayerNumerator_eq_sourceRecursion_of_two_le β s hn]
  have hlower : recursionLower β s n = min s (β + n) := by
    unfold recursionLower
    rw [max_eq_left (by simpa [sourceEpsilon] using hs)]
  rw [hlower]
  by_cases hsb : s ≤ β + n
  · rw [min_eq_left hsb]
  · have hbs : β + n ≤ s := le_of_not_ge hsb
    rw [min_eq_right hbs, intervalIntegral.integral_same]
    symm
    calc
      (∫ t in s..(β + n), suzukiLayer 1 β (n - 1) (t - 1)) =
          ∫ _t in s..(β + n), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_ge hbs] at ht
        apply suzukiLayer_eq_zero_of_le
        have hnsub : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ n)
        linarith [ht.1, hnsub]
      _ = 0 := intervalIntegral.integral_zero

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiProposition118SourceIntegralDDE
section

open scoped Classical BigOperators Interval ENNReal
open Finset Set Filter Topology MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory

open SuzukiFiniteContinuousLayers
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 800000 in
private theorem weighted_suzukiLayer_eq_integral_to_upper
    {β s : ℝ} {n : ℕ} (hβ : 1 < β) (hn : 2 ≤ n)
    (hs : β + sourceEpsilon n ≤ s) :
    s * suzukiLayer 1 β n s =
      ∫ t in s..(β + n), suzukiLayer 1 β (n - 1) (t - 1) := by
  exact suzukiLayer_weighted_eq_integral_to_upper hβ hn hs

set_option maxHeartbeats 800000 in
private theorem weighted_suzukiLayer_sub
    {β x y : ℝ} {n : ℕ} (hβ : 1 < β) (hn : 2 ≤ n)
    (hx : β + sourceEpsilon n ≤ x) (hxy : x ≤ y) :
    y * suzukiLayer 1 β n y - x * suzukiLayer 1 β n x =
      -(∫ t in x..y, suzukiLayer 1 β (n - 1) (t - 1)) := by
  have hy : β + sourceEpsilon n ≤ y := hx.trans hxy
  rw [weighted_suzukiLayer_eq_integral_to_upper hβ hn hy,
    weighted_suzukiLayer_eq_integral_to_upper hβ hn hx]
  have intervalIntegrable_of_threshold : ∀ {a b : ℝ},
      β + sourceEpsilon n ≤ a → β + sourceEpsilon n ≤ b →
      IntervalIntegrable (fun t => suzukiLayer 1 β (n - 1) (t - 1))
        volume a b := by
    intro a b ha hb
    apply ContinuousOn.intervalIntegrable
    have hm : ContinuousOn
        (fun t => KappaOneModel.layer β (n - 1) (t - 1)) (Set.uIcc a b) := by
      apply (KappaOneModel.regular hβ (n - 1)).continuous.comp
        (continuous_id.sub continuous_const).continuousOn
      intro t ht
      unfold KappaOneModel.closedDomain KappaOneModel.eps
      simp only [Set.mem_Ici]
      have hpar : n % 2 + (n - 1) % 2 = 1 := by omega
      have hparR : ((n % 2 : ℕ) : ℝ) + ((n - 1) % 2 : ℕ) = 1 := by
        exact_mod_cast hpar
      have ha' : β + (n % 2 : ℕ) ≤ a := by simpa [sourceEpsilon] using ha
      have hb' : β + (n % 2 : ℕ) ≤ b := by simpa [sourceEpsilon] using hb
      have htLower : β + (n % 2 : ℕ) ≤ t := by
        rw [Set.mem_uIcc] at ht
        rcases ht with ht | ht
        · exact ha'.trans ht.1
        · exact hb'.trans ht.1
      dsimp
      linarith
    exact hm.congr fun t _ =>
      (KappaOneModel.layer_eq_suzukiLayer β (n - 1) (t - 1)).symm
  have hb : β + sourceEpsilon n ≤ β + n := by
    have heps : sourceEpsilon n ≤ n := by unfold sourceEpsilon; omega
    have hepsR : (sourceEpsilon n : ℝ) ≤ (n : ℝ) := by exact_mod_cast heps
    linarith
  have hxi := intervalIntegrable_of_threshold hx hb
  have hyi := intervalIntegrable_of_threshold hy hb
  have hxyi := intervalIntegrable_of_threshold hx hy
  have hadd := intervalIntegral.integral_add_adjacent_intervals hxyi hyi
  linarith

set_option maxHeartbeats 800000 in
private theorem intervalIntegral_tsum_of_nonneg
    {f : ℕ → ℝ → ℝ} {x y : ℝ} (hxy : x ≤ y)
    (hint : ∀ k, IntervalIntegrable (f k) volume x y)
    (hnonneg : ∀ k, ∀ t ∈ Set.Icc x y, 0 ≤ f k t)
    (hsum : Summable (fun k => ∫ t in x..y, f k t)) :
    (∫ t in x..y, ∑' k, f k t) = ∑' k, ∫ t in x..y, f k t := by
  let g : ℕ → ℝ → ℝ := fun k => (Set.Ioc x y).indicator (f k)
  have hgint : ∀ k, Integrable (g k) volume := by
    intro k
    simpa [g] using (hint k).1.integrable_indicator measurableSet_Ioc
  have hgmeas : ∀ k, AEStronglyMeasurable (g k) volume :=
    fun k => (hgint k).aestronglyMeasurable
  have hg0 : ∀ k, 0 ≤ᵐ[volume] g k := by
    intro k
    filter_upwards [] with t
    by_cases ht : t ∈ Set.Ioc x y
    · simp [g, ht, hnonneg k t ⟨ht.1.le, ht.2⟩]
    · simp [g, ht]
  have hint0 : ∀ k, 0 ≤ ∫ t in x..y, f k t := by
    intro k
    exact intervalIntegral.integral_nonneg hxy (hnonneg k)
  have hlin : ∀ k, (∫⁻ t, ‖g k t‖ₑ ∂volume) =
      ENNReal.ofReal (∫ t in x..y, f k t) := by
    intro k
    have hof := MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hgint k) (hg0 k)
    rw [MeasureTheory.integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le hxy] at hof
    calc
      (∫⁻ t, ‖g k t‖ₑ ∂volume) = ∫⁻ t, ENNReal.ofReal (g k t) ∂volume := by
        apply lintegral_congr
        intro t
        have ht0 : 0 ≤ g k t := by
          by_cases ht : t ∈ Set.Ioc x y
          · simp [g, ht, hnonneg k t ⟨ht.1.le, ht.2⟩]
          · simp [g, ht]
        simp [Real.enorm_eq_ofReal_abs, abs_of_nonneg ht0]
      _ = ENNReal.ofReal (∫ t in x..y, f k t) := hof.symm
  have hlinTop : ∑' k, ∫⁻ t, ‖g k t‖ₑ ∂volume ≠ ∞ := by
    rw [show (∑' k, ∫⁻ t, ‖g k t‖ₑ ∂volume) =
        ∑' k, ENNReal.ofReal (∫ t in x..y, f k t) by
      congr 1
      funext k
      exact hlin k]
    rw [← ENNReal.ofReal_tsum_of_nonneg hint0 hsum]
    exact ENNReal.ofReal_ne_top
  have htonelli := MeasureTheory.integral_tsum hgmeas hlinTop
  rw [intervalIntegral.integral_of_le hxy]
  rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
  calc
    (∫ t, (Set.Ioc x y).indicator (fun t => ∑' k, f k t) t ∂volume) =
        ∫ t, ∑' k, g k t ∂volume := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [] with t
      by_cases ht : t ∈ Set.Ioc x y
      · simp [g, ht]
      · simp [g, ht]
    _ = ∑' k, ∫ t, g k t ∂volume := htonelli
    _ = ∑' k, ∫ t in x..y, f k t := by
      congr 1
      funext k
      rw [show g k = (Set.Ioc x y).indicator (f k) by rfl,
        MeasureTheory.integral_indicator measurableSet_Ioc,
        ← intervalIntegral.integral_of_le hxy]

set_option maxHeartbeats 800000 in
theorem suzukiProposition118SourceTMinus_weighted_sub
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    y * suzukiProposition118SourceTMinus y -
        x * suzukiProposition118SourceTMinus x =
      -(∫ t in x..y, suzukiProposition118SourceTPlus (t - 1)) := by
  have hy : 2 ≤ y := hx.trans hxy
  have hxsum := summable_suzukiProposition118SourceTMinus_of_sourceContract hH hx
  have hysum := summable_suzukiProposition118SourceTMinus_of_sourceContract hH hy
  let f : ℕ → ℝ → ℝ := fun k t => suzukiLayer 1 2 (2 * k + 1) (t - 1)
  have hterm : ∀ k,
      y * suzukiLayer 1 2 (2 * (k + 1)) y -
          x * suzukiLayer 1 2 (2 * (k + 1)) x =
        -(∫ t in x..y, f k t) := by
    intro k
    have h :=
      weighted_suzukiLayer_sub (β := (2 : ℝ)) (n := 2 * (k + 1))
        (by norm_num) (by omega) (by norm_num; exact hx) hxy
    change y * suzukiLayer 1 2 (2 * (k + 1)) y -
        x * suzukiLayer 1 2 (2 * (k + 1)) x =
      -(∫ t in x..y, suzukiLayer 1 2 (2 * k + 1) (t - 1))
    have hk : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    simpa only [hk] using h
  have hint : ∀ k, IntervalIntegrable (f k) volume x y := by
    intro k
    apply ContinuousOn.intervalIntegrable
    have hm : ContinuousOn
        (fun t => KappaOneModel.layer 2 (2 * k + 1) (t - 1)) (Set.uIcc x y) := by
      apply (KappaOneModel.regular (by norm_num) (2 * k + 1)).continuous.comp
        (continuous_id.sub continuous_const).continuousOn
      intro t ht
      unfold KappaOneModel.closedDomain KappaOneModel.eps
      simp only [Set.mem_Ici]
      rw [Set.mem_uIcc] at ht
      rcases ht with ht | ht <;> norm_num at * <;> linarith
    exact hm.congr fun t _ =>
      (KappaOneModel.layer_eq_suzukiLayer 2 (2 * k + 1) (t - 1)).symm
  have hnonneg : ∀ k, ∀ t ∈ Set.Icc x y, 0 ≤ f k t := by
    intro k t ht
    rw [show f k t = KappaOneModel.layer 2 (2 * k + 1) (t - 1) by
      exact (KappaOneModel.layer_eq_suzukiLayer 2 (2 * k + 1) (t - 1)).symm]
    apply (KappaOneModel.regular (by norm_num) (2 * k + 1)).nonneg
    unfold KappaOneModel.closedDomain KappaOneModel.eps
    simp only [Set.mem_Ici]
    norm_num
    linarith [ht.1]
  have hsumInt : Summable (fun k => ∫ t in x..y, f k t) := by
    have hd := (Summable.mul_left y hysum).sub (Summable.mul_left x hxsum)
    have hn := hd.neg
    exact hn.congr fun k => by rw [hterm k]; simp
  have hswap := intervalIntegral_tsum_of_nonneg hxy hint hnonneg hsumInt
  calc
    y * suzukiProposition118SourceTMinus y -
        x * suzukiProposition118SourceTMinus x =
        ∑' k, (y * suzukiLayer 1 2 (2 * (k + 1)) y -
          x * suzukiLayer 1 2 (2 * (k + 1)) x) := by
      rw [suzukiProposition118SourceTMinus, suzukiProposition118SourceTMinus,
        ← tsum_mul_left, ← tsum_mul_left,
        ← (Summable.mul_left y hysum).tsum_sub (Summable.mul_left x hxsum)]
    _ = ∑' k, -(∫ t in x..y, f k t) := tsum_congr hterm
    _ = -(∑' k, ∫ t in x..y, f k t) := tsum_neg
    _ = -(∫ t in x..y, ∑' k, f k t) := by rw [hswap]
    _ = -(∫ t in x..y, suzukiProposition118SourceTPlus (t - 1)) := by
      simp [f, suzukiProposition118SourceTPlus]

set_option maxHeartbeats 800000 in
theorem suzukiProposition118SourceTPlus_weighted_sub
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {x y : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y) :
    y * suzukiProposition118SourceTPlus y -
        x * suzukiProposition118SourceTPlus x =
      -(∫ t in x..y, suzukiProposition118SourceTMinus (t - 1)) := by
  have hy : 3 ≤ y := hx.trans hxy
  have hxsum := summable_suzukiProposition118SourceTPlus_of_sourceContract hH
    (by linarith : 1 < x)
  have hysum := summable_suzukiProposition118SourceTPlus_of_sourceContract hH
    (by linarith : 1 < y)
  have htailx : Summable (fun k => suzukiLayer 1 2 (2 * (k + 1) + 1) x) := by
    simpa [Function.comp_def, Nat.add_comm] using
      hxsum.comp_injective (i := fun k : ℕ => k + 1)
        (by intro a b hab; exact Nat.add_right_cancel hab)
  have htaily : Summable (fun k => suzukiLayer 1 2 (2 * (k + 1) + 1) y) := by
    simpa [Function.comp_def, Nat.add_comm] using
      hysum.comp_injective (i := fun k : ℕ => k + 1)
        (by intro a b hab; exact Nat.add_right_cancel hab)
  let f : ℕ → ℝ → ℝ := fun k t => suzukiLayer 1 2 (2 * (k + 1)) (t - 1)
  have hterm : ∀ k,
      y * suzukiLayer 1 2 (2 * k + 3) y -
          x * suzukiLayer 1 2 (2 * k + 3) x =
        -(∫ t in x..y, f k t) := by
    intro k
    have h :=
      weighted_suzukiLayer_sub (β := (2 : ℝ)) (n := 2 * k + 3)
        (by norm_num) (by omega) (by
          have heps : sourceEpsilon (2 * k + 3) = 1 := by
            unfold sourceEpsilon
            omega
          rw [heps]
          norm_num
          exact hx) hxy
    change y * suzukiLayer 1 2 (2 * k + 3) y -
        x * suzukiLayer 1 2 (2 * k + 3) x =
      -(∫ t in x..y, suzukiLayer 1 2 (2 * (k + 1)) (t - 1))
    have hk : 2 * k + 3 - 1 = 2 * (k + 1) := by omega
    simpa only [hk] using h
  have hint : ∀ k, IntervalIntegrable (f k) volume x y := by
    intro k
    apply ContinuousOn.intervalIntegrable
    have hm : ContinuousOn
        (fun t => KappaOneModel.layer 2 (2 * (k + 1)) (t - 1)) (Set.uIcc x y) := by
      apply (KappaOneModel.regular (by norm_num) (2 * (k + 1))).continuous.comp
        (continuous_id.sub continuous_const).continuousOn
      intro t ht
      unfold KappaOneModel.closedDomain KappaOneModel.eps
      simp only [Set.mem_Ici]
      rw [Set.mem_uIcc] at ht
      rcases ht with ht | ht <;> norm_num at * <;> linarith
    exact hm.congr fun t _ =>
      (KappaOneModel.layer_eq_suzukiLayer 2 (2 * (k + 1)) (t - 1)).symm
  have hnonneg : ∀ k, ∀ t ∈ Set.Icc x y, 0 ≤ f k t := by
    intro k t ht
    rw [show f k t = KappaOneModel.layer 2 (2 * (k + 1)) (t - 1) by
      exact (KappaOneModel.layer_eq_suzukiLayer 2 (2 * (k + 1)) (t - 1)).symm]
    apply (KappaOneModel.regular (by norm_num) (2 * (k + 1))).nonneg
    unfold KappaOneModel.closedDomain KappaOneModel.eps
    simp only [Set.mem_Ici]
    norm_num
    linarith [ht.1]
  have hsumInt : Summable (fun k => ∫ t in x..y, f k t) := by
    have hd := (Summable.mul_left y htaily).sub (Summable.mul_left x htailx)
    have hn := hd.neg
    exact hn.congr fun k => by
      rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega, hterm k]
      simp
  have hswap := intervalIntegral_tsum_of_nonneg hxy hint hnonneg hsumInt
  have hxbase : suzukiLayer 1 2 1 x = 0 :=
    suzukiLayer_eq_zero_of_le 1 2 1 (by norm_num; exact hx)
  have hybase : suzukiLayer 1 2 1 y = 0 :=
    suzukiLayer_eq_zero_of_le 1 2 1 (by norm_num; exact hy)
  have hxtail :
      (∑' k : ℕ, suzukiLayer 1 2 (2 * k + 1) x) =
        ∑' k : ℕ, suzukiLayer 1 2 (2 * (k + 1) + 1) x := by
    have h := hxsum.sum_add_tsum_nat_add 1
    simpa [hxbase, Nat.add_comm] using h.symm
  have hytail :
      (∑' k : ℕ, suzukiLayer 1 2 (2 * k + 1) y) =
        ∑' k : ℕ, suzukiLayer 1 2 (2 * (k + 1) + 1) y := by
    have h := hysum.sum_add_tsum_nat_add 1
    simpa [hybase, Nat.add_comm] using h.symm
  calc
    y * suzukiProposition118SourceTPlus y -
        x * suzukiProposition118SourceTPlus x =
        ∑' k, (y * suzukiLayer 1 2 (2 * (k + 1) + 1) y -
          x * suzukiLayer 1 2 (2 * (k + 1) + 1) x) := by
      rw [suzukiProposition118SourceTPlus, suzukiProposition118SourceTPlus]
      rw [hytail, hxtail]
      rw [← tsum_mul_left, ← tsum_mul_left,
        ← (Summable.mul_left y htaily).tsum_sub (Summable.mul_left x htailx)]
    _ = ∑' k, -(∫ t in x..y, f k t) := by
      apply tsum_congr
      intro k
      simpa only [show 2 * (k + 1) + 1 = 2 * k + 3 by omega] using hterm k
    _ = -(∑' k, ∫ t in x..y, f k t) := tsum_neg
    _ = -(∫ t in x..y, ∑' k, f k t) := by rw [hswap]
    _ = -(∫ t in x..y, suzukiProposition118SourceTMinus (t - 1)) := by
      simp [f, suzukiProposition118SourceTMinus]

set_option maxHeartbeats 800000 in
private theorem suzukiProposition118SourceQ_weighted_sub_of_le_three
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) (hy : y ≤ 3) :
    y * suzukiProposition118SourceQ y - x * suzukiProposition118SourceQ x =
      -(∫ t in x..y, suzukiProposition118SourceQ (t - 1)) := by
  let A : ℝ := SuzukiFiniteContinuousLayers.suzukiLowerSieveAmplitude
  let g : ℝ → ℝ := fun t => A / (t - 1)
  have hplusx := mul_suzukiProposition118SourceTPlus_eq_amplitude_sub hH
    (s := x) (by linarith : 1 < x) (hxy.trans hy)
  have hplusy := mul_suzukiProposition118SourceTPlus_eq_amplitude_sub hH
    (s := y) (by linarith : 1 < y) hy
  have hminus := suzukiProposition118SourceTMinus_weighted_sub hH hx hxy
  have hne2 : ∀ᵐ t : ℝ ∂volume, t ≠ 2 := by
    rw [ae_iff]
    simpa only [not_ne_iff, Set.ofPred_eq_eq_singleton] using
      (measure_singleton (μ := volume) (2 : ℝ))
  have hne3 : ∀ᵐ t : ℝ ∂volume, t ≠ 3 := by
    rw [ae_iff]
    simpa only [not_ne_iff, Set.ofPred_eq_eq_singleton] using
      (measure_singleton (μ := volume) (3 : ℝ))
  have hQae : ∀ᵐ t : ℝ ∂volume, t ∈ Ι x y →
      suzukiProposition118SourceQ (t - 1) = g t := by
    filter_upwards [hne2, hne3] with t ht2 ht3
    intro ht
    rw [uIoc_of_le hxy] at ht
    have hu1 : 1 < t - 1 := by
      have hxt : x < t := ht.1
      exact lt_of_le_of_ne (by linarith : 1 ≤ t - 1)
        (fun heq => ht2 (by linarith))
    have hu2 : t - 1 < 2 := by
      have hty : t ≤ y := ht.2
      exact lt_of_le_of_ne (by linarith : t - 1 ≤ 2)
        (fun heq => ht3 (by linarith))
    rw [suzukiProposition118SourceQ, if_pos hu2]
  have hPlusAe : ∀ᵐ t : ℝ ∂volume, t ∈ Ι x y →
      suzukiProposition118SourceTPlus (t - 1) = g t - 1 := by
    filter_upwards [hne2, hne3] with t ht2 ht3
    intro ht
    rw [uIoc_of_le hxy] at ht
    have hu1 : 1 < t - 1 := by
      exact lt_of_le_of_ne (by linarith [ht.1] : 1 ≤ t - 1)
        (fun heq => ht2 (by linarith))
    have hu2 : t - 1 < 2 := by
      exact lt_of_le_of_ne (by linarith [ht.2] : t - 1 ≤ 2)
        (fun heq => ht3 (by linarith))
    have hp := mul_suzukiProposition118SourceTPlus_eq_amplitude_sub hH
      (s := t - 1) hu1 (by linarith : t - 1 ≤ 3)
    dsimp [g, A]
    field_simp [ne_of_gt (by linarith : 0 < t - 1)]
    linarith
  have hgcont : ContinuousOn g (Set.uIcc x y) := by
    apply continuousOn_const.div (continuousOn_id.sub continuousOn_const)
    intro t ht
    rw [uIcc_of_le hxy] at ht
    have htx : x ≤ t := ht.1
    change t - 1 ≠ 0
    exact ne_of_gt (by linarith)
  have hgint : IntervalIntegrable g volume x y := hgcont.intervalIntegrable
  have hgsubint : IntervalIntegrable (fun t => g t - 1) volume x y :=
    hgint.sub intervalIntegrable_const
  have hPlusInt : IntervalIntegrable
      (fun t => suzukiProposition118SourceTPlus (t - 1)) volume x y := by
    apply hgsubint.congr_ae
    apply (ae_restrict_iff' measurableSet_uIoc).2
    exact hPlusAe.mono fun t ht hmem => (ht hmem).symm
  have hQIntegral :
      (∫ t in x..y, suzukiProposition118SourceQ (t - 1)) =
        (y - x) + ∫ t in x..y, suzukiProposition118SourceTPlus (t - 1) := by
    rw [intervalIntegral.integral_congr_ae hQae]
    have hadd := intervalIntegral.integral_add
      (f := fun _ : ℝ => (1 : ℝ)) (g := fun t => suzukiProposition118SourceTPlus (t - 1))
      intervalIntegrable_const hPlusInt
    have hsum :
        (∫ t in x..y, (1 : ℝ) + suzukiProposition118SourceTPlus (t - 1)) =
          ∫ t in x..y, g t := by
      apply intervalIntegral.integral_congr_ae
      exact hPlusAe.mono fun t ht hmem => by rw [ht hmem]; ring
    rw [hsum] at hadd
    simpa using hadd
  have hQx : suzukiProposition118SourceQ x =
      suzukiProposition118SourceTPlus x + suzukiProposition118SourceTMinus x := by
    rw [suzukiProposition118SourceQ, if_neg (not_lt.mpr hx)]
  have hQy : suzukiProposition118SourceQ y =
      suzukiProposition118SourceTPlus y + suzukiProposition118SourceTMinus y := by
    rw [suzukiProposition118SourceQ, if_neg (not_lt.mpr (hx.trans hxy))]
  rw [hQx, hQy, hQIntegral]
  linarith

set_option maxHeartbeats 800000 in
theorem suzukiProposition118SourceQ_intervalIntegrable
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    IntervalIntegrable suzukiProposition118SourceQ volume x y := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hxy]
  obtain ⟨C, hC, hQ⟩ := suzukiProposition118SourceQ_nonneg_and_le_hat hH
  let G : ℝ → ℝ := fun s => C * s * (H.T .plus s + H.T .minus s)
  have hpos : Icc x y ⊆ Ioi (0 : ℝ) := by
    intro s hs
    simp only [Set.mem_Icc, Set.mem_Ioi] at hs ⊢
    linarith [hs.1]
  have hGcont : ContinuousOn G (Icc x y) := by
    dsimp [G]
    have hp := (hH.toSection13HatContract.continuous .plus).mono hpos
    have hm := (hH.toSection13HatContract.continuous .minus).mono hpos
    fun_prop
  have hlayer : ∀ n : ℕ, AEStronglyMeasurable (suzukiLayer 1 2 n)
      (volume.restrict (Icc x y)) := by
    intro n
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Icc
    have hreg := (KappaOneModel.regular (by norm_num : (1 : ℝ) < 2) n).continuous
    have hsub : Icc x y ⊆ KappaOneModel.closedDomain 2 n := by
      intro s hs
      unfold KappaOneModel.closedDomain KappaOneModel.eps
      simp only [Set.mem_Ici, Set.mem_Icc] at hs ⊢
      have heps : KappaOneModel.eps n ≤ 1 := by
        unfold KappaOneModel.eps
        omega
      have : (2 : ℝ) - KappaOneModel.eps n ≤ 2 :=
        sub_le_self 2 (Nat.cast_nonneg _)
      linarith [hs.1]
    exact (hreg.mono hsub).congr fun s _ =>
      (KappaOneModel.layer_eq_suzukiLayer 2 n s).symm
  have hmeasSeries : AEStronglyMeasurable
      (fun s => suzukiProposition118SourceTPlus s +
        suzukiProposition118SourceTMinus s)
      (volume.restrict (Icc x y)) := by
    apply AEStronglyMeasurable.add
    · exact AEStronglyMeasurable.tsum (fun k => hlayer (2 * k + 1))
    · exact AEStronglyMeasurable.tsum (fun k => hlayer (2 * (k + 1)))
  have hmeasQ : AEStronglyMeasurable suzukiProposition118SourceQ
      (volume.restrict (Icc x y)) := by
    apply hmeasSeries.congr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [suzukiProposition118SourceQ, if_neg (not_lt.mpr (hx.trans hs.1))]
  apply Integrable.mono' hGcont.integrableOn_Icc hmeasQ
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rcases hQ s (hx.trans hs.1) with ⟨hQ0, hQle⟩
  rw [Real.norm_eq_abs, abs_of_nonneg hQ0]
  exact hQle

set_option maxHeartbeats 800000 in
private theorem suzukiProposition118SourceQ_weighted_sub_of_three_le
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {x y : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y) :
    y * suzukiProposition118SourceQ y - x * suzukiProposition118SourceQ x =
      -(∫ t in x..y, suzukiProposition118SourceQ (t - 1)) := by
  have hm := suzukiProposition118SourceTMinus_weighted_sub hH (by linarith : 2 ≤ x) hxy
  have hp := suzukiProposition118SourceTPlus_weighted_sub hH hx hxy
  have hmi := suzukiProposition118SourceQ_intervalIntegrable hH
    (x := x - 1) (y := y - 1) (by linarith) (by linarith)
  have hQi : IntervalIntegrable (fun t => suzukiProposition118SourceQ (t - 1)) volume x y := by
    convert hmi.comp_sub_right 1 using 1 <;> ring
  have hlayer : ∀ n : ℕ, AEStronglyMeasurable
      (fun t => suzukiLayer 1 2 n (t - 1)) (volume.restrict (Set.uIoc x y)) := by
    intro n
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_uIoc
    have hreg := (KappaOneModel.regular (by norm_num : (1 : ℝ) < 2) n).continuous
    have hshiftcont : Continuous (fun t : ℝ => t - 1) :=
      continuous_id.sub continuous_const
    have hmodel : ContinuousOn
        (fun t => KappaOneModel.layer 2 n (t - 1)) (Set.uIoc x y) := by
      apply hreg.comp hshiftcont.continuousOn
      intro t ht
      unfold KappaOneModel.closedDomain KappaOneModel.eps
      simp only [Set.mem_Ici]
      rw [Set.mem_uIoc] at ht
      rcases ht with ht | ht <;> linarith
    exact hmodel.congr fun t _ =>
      (KappaOneModel.layer_eq_suzukiLayer 2 n (t - 1)).symm
  have hpmeas : AEStronglyMeasurable
      (fun t => suzukiProposition118SourceTPlus (t - 1))
      (volume.restrict (Set.uIoc x y)) := by
    exact AEStronglyMeasurable.tsum (fun k => hlayer (2 * k + 1))
  have hpint : IntervalIntegrable
      (fun t => suzukiProposition118SourceTPlus (t - 1)) volume x y := by
    apply hQi.mono_fun hpmeas
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.mem_uIoc] at ht
    have ht2 : 2 ≤ t - 1 := by rcases ht with ht | ht <;> linarith
    have hp0 : 0 ≤ suzukiProposition118SourceTPlus (t - 1) := by
      rw [suzukiProposition118SourceTPlus]
      exact tsum_nonneg (suzukiLayer_one_two_odd_nonneg (by linarith : 1 < t - 1))
    have hm0 : 0 ≤ suzukiProposition118SourceTMinus (t - 1) := by
      rw [suzukiProposition118SourceTMinus]
      exact tsum_nonneg (fun k => suzukiLayer_one_two_even_nonneg ht2 k)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hp0]
    rw [suzukiProposition118SourceQ, if_neg (not_lt.mpr ht2), abs_of_nonneg (add_nonneg hp0 hm0)]
    linarith
  have hmint : IntervalIntegrable
      (fun t => suzukiProposition118SourceTMinus (t - 1)) volume x y := by
    apply (hQi.sub hpint).congr_ae
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.mem_uIoc] at ht
    have ht2 : 2 ≤ t - 1 := by rcases ht with ht | ht <;> linarith
    change suzukiProposition118SourceQ (t - 1) -
      suzukiProposition118SourceTPlus (t - 1) = suzukiProposition118SourceTMinus (t - 1)
    rw [suzukiProposition118SourceQ, if_neg (not_lt.mpr ht2), add_sub_cancel_left]
  have hQeq : ∀ t ∈ Set.uIcc x y,
      suzukiProposition118SourceQ (t - 1) =
        suzukiProposition118SourceTPlus (t - 1) +
          suzukiProposition118SourceTMinus (t - 1) := by
    intro t ht
    rw [suzukiProposition118SourceQ, if_neg]
    rw [Set.mem_uIcc] at ht
    rcases ht with ht | ht <;> linarith
  rw [show suzukiProposition118SourceQ x =
      suzukiProposition118SourceTPlus x + suzukiProposition118SourceTMinus x by
        rw [suzukiProposition118SourceQ, if_neg (by linarith)],
    show suzukiProposition118SourceQ y =
      suzukiProposition118SourceTPlus y + suzukiProposition118SourceTMinus y by
        rw [suzukiProposition118SourceQ, if_neg (by linarith)],
    intervalIntegral.integral_congr hQeq,
    intervalIntegral.integral_add hpint hmint]
  linarith

set_option maxHeartbeats 800000 in
private theorem suzukiProposition118SourceQ_shift_intervalIntegrable_of_le_three
    {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) (hy : y ≤ 3) :
    IntervalIntegrable (fun t => suzukiProposition118SourceQ (t - 1)) volume x y := by
  let A : ℝ := SuzukiFiniteContinuousLayers.suzukiLowerSieveAmplitude
  let g : ℝ → ℝ := fun t => A / (t - 1)
  have hgcont : ContinuousOn g (Set.uIcc x y) := by
    apply continuousOn_const.div (continuousOn_id.sub continuousOn_const)
    intro t ht
    rw [uIcc_of_le hxy] at ht
    change t - 1 ≠ 0
    exact ne_of_gt (by linarith [ht.1])
  apply hgcont.intervalIntegrable.congr_ae
  apply (ae_restrict_iff' measurableSet_uIoc).2
  have hne2 : ∀ᵐ t : ℝ ∂volume, t ≠ 2 := by
    rw [ae_iff]
    simpa only [not_ne_iff, Set.ofPred_eq_eq_singleton] using
      (measure_singleton (μ := volume) (2 : ℝ))
  have hne3 : ∀ᵐ t : ℝ ∂volume, t ≠ 3 := by
    rw [ae_iff]
    simpa only [not_ne_iff, Set.ofPred_eq_eq_singleton] using
      (measure_singleton (μ := volume) (3 : ℝ))
  filter_upwards [hne2, hne3] with t ht2 ht3
  intro ht
  rw [uIoc_of_le hxy] at ht
  have hu1 : 1 < t - 1 :=
    lt_of_le_of_ne (by linarith [ht.1] : 1 ≤ t - 1) (fun heq => ht2 (by linarith))
  have hu2 : t - 1 < 2 :=
    lt_of_le_of_ne (by linarith [ht.2] : t - 1 ≤ 2) (fun heq => ht3 (by linarith))
  rw [suzukiProposition118SourceQ, if_pos hu2]

set_option maxHeartbeats 800000 in
theorem suzukiProposition118SourceQ_weighted_sub
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    y * suzukiProposition118SourceQ y - x * suzukiProposition118SourceQ x =
      -(∫ t in x..y, suzukiProposition118SourceQ (t - 1)) := by
  by_cases hy : y ≤ 3
  · exact suzukiProposition118SourceQ_weighted_sub_of_le_three hH hx hxy hy
  by_cases hx3 : 3 ≤ x
  · exact suzukiProposition118SourceQ_weighted_sub_of_three_le hH hx3 hxy
  have hxle3 : x ≤ 3 := le_of_not_ge hx3
  have h3y : 3 ≤ y := le_of_not_ge hy
  have hlo := suzukiProposition118SourceQ_weighted_sub_of_le_three hH hx hxle3 le_rfl
  have hhi := suzukiProposition118SourceQ_weighted_sub_of_three_le hH le_rfl h3y
  have hlowInt := suzukiProposition118SourceQ_shift_intervalIntegrable_of_le_three
    hx hxle3 le_rfl
  have hhighBase := suzukiProposition118SourceQ_intervalIntegrable hH
    (x := (2 : ℝ)) (y := y - 1) (by norm_num) (by linarith)
  have hhighInt : IntervalIntegrable
      (fun t => suzukiProposition118SourceQ (t - 1)) volume 3 y := by
    convert hhighBase.comp_sub_right 1 using 1 <;> ring
  have hadd := intervalIntegral.integral_add_adjacent_intervals hlowInt hhighInt
  linarith

set_option maxHeartbeats 800000 in
theorem suzukiProposition118SourceQ_shift_intervalIntegrable
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    IntervalIntegrable (fun t => suzukiProposition118SourceQ (t - 1)) volume x y := by
  by_cases hy : y ≤ 3
  · exact suzukiProposition118SourceQ_shift_intervalIntegrable_of_le_three hx hxy hy
  by_cases hx3 : 3 ≤ x
  · have hbase := suzukiProposition118SourceQ_intervalIntegrable hH
      (x := x - 1) (y := y - 1) (by linarith) (by linarith)
    convert hbase.comp_sub_right 1 using 1 <;> ring
  · have hxle3 : x ≤ 3 := le_of_not_ge hx3
    have h3y : 3 ≤ y := le_of_not_ge hy
    exact (suzukiProposition118SourceQ_shift_intervalIntegrable_of_le_three
      hx hxle3 le_rfl).trans
      (by
        have hbase := suzukiProposition118SourceQ_intervalIntegrable hH
          (x := (2 : ℝ)) (y := y - 1) (by norm_num) (by linarith)
        convert hbase.comp_sub_right 1 using 1 <;> ring)

set_option maxHeartbeats 800000 in
theorem continuousOn_weighted_suzukiProposition118SourceQ
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {M : ℝ} (hM : 2 ≤ M) :
    ContinuousOn (fun s => s * suzukiProposition118SourceQ s) (Icc 2 M) := by
  let f : ℝ → ℝ := fun t => suzukiProposition118SourceQ (t - 1)
  have hf := suzukiProposition118SourceQ_shift_intervalIntegrable hH
    (x := (2 : ℝ)) (y := M) (by norm_num) hM
  have hfOn : IntegrableOn f (Icc 2 M) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hM).1 hf
  have hprim := intervalIntegral.continuousOn_primitive hfOn
  have hcont : ContinuousOn
      (fun s => 2 * suzukiProposition118SourceQ 2 - ∫ t in Ioc 2 s, f t)
      (Icc 2 M) := continuousOn_const.sub hprim
  apply hcont.congr
  intro s hs
  have h2s : 2 ≤ s := hs.1
  have hdde := suzukiProposition118SourceQ_weighted_sub hH
    (x := (2 : ℝ)) (y := s) (by norm_num) h2s
  rw [intervalIntegral.integral_of_le h2s] at hdde
  dsimp [f]
  linarith

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiProposition118SourcePairingFinal
section

open scoped Classical BigOperators Interval ENNReal
open Finset Set Filter Topology MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory

open SuzukiFiniteContinuousLayers
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1200000 in
private noncomputable def sourceWeighted (s : ℝ) : ℝ :=
  s * suzukiProposition118SourceQ s

set_option maxHeartbeats 1200000 in
private noncomputable def sourceWeightedPrimitive (s : ℝ) : ℝ :=
  ∫ t in (1 : ℝ)..s, sourceWeighted t

set_option maxHeartbeats 1200000 in
private theorem continuousWithinAt_sourceQ_Ici
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs : 1 ≤ s) :
    ContinuousWithinAt suzukiProposition118SourceQ (Ici s) s := by
  by_cases hs2 : s < 2
  · have hs0 : s ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) hs)
    have hrat : ContinuousAt
        (fun u : ℝ => SuzukiFiniteContinuousLayers.suzukiLowerSieveAmplitude / u) s :=
      continuousAt_const.div continuousAt_id hs0
    apply hrat.continuousWithinAt.congr_of_eventuallyEq
    · filter_upwards [Filter.Eventually.filter_mono inf_le_left (Iio_mem_nhds hs2)] with u hu
      rw [suzukiProposition118SourceQ, if_pos hu]
    · rw [suzukiProposition118SourceQ, if_pos hs2]
  · have hs2' : 2 ≤ s := le_of_not_gt hs2
    have hW := continuousOn_weighted_suzukiProposition118SourceQ hH
      (M := s + 1) (by linarith)
    have hWsmall : ContinuousWithinAt sourceWeighted (Icc s (s + 1)) s := by
      apply (hW.continuousWithinAt ⟨hs2', by linarith⟩).mono
      intro u hu
      exact ⟨hs2'.trans hu.1, hu.2⟩
    have hsets : Icc s (s + 1) =ᶠ[𝓝 s] Ici s := by
      filter_upwards [Iio_mem_nhds (by linarith : s < s + 1)] with u hu
      change (s ≤ u ∧ u ≤ s + 1) ↔ s ≤ u
      exact ⟨fun h => h.1, fun h => ⟨h, hu.le⟩⟩
    have hWright : ContinuousWithinAt sourceWeighted (Ici s) s :=
      hWsmall.congr_set hsets
    have hdiv := hWright.div continuousWithinAt_id (ne_of_gt (by linarith : 0 < s))
    apply hdiv.congr
    · intro u hu
      change s ≤ u at hu
      dsimp [sourceWeighted]
      field_simp [ne_of_gt (by linarith [hu] : 0 < u)]
    · dsimp [sourceWeighted]
      field_simp [ne_of_gt (by linarith : 0 < s)]

set_option maxHeartbeats 1200000 in
private theorem continuousWithinAt_sourceWeighted_Ici
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs : 1 ≤ s) :
    ContinuousWithinAt sourceWeighted (Ici s) s := by
  exact continuousWithinAt_id.mul (continuousWithinAt_sourceQ_Ici hH hs)

set_option maxHeartbeats 1200000 in
private theorem sourceWeighted_intervalIntegrable_history
    {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) (hy : y ≤ 2) :
    IntervalIntegrable sourceWeighted volume x y := by
  have hc : IntervalIntegrable
      (fun _ : ℝ => SuzukiFiniteContinuousLayers.suzukiLowerSieveAmplitude)
      volume x y := continuousOn_const.intervalIntegrable
  apply hc.congr_ae
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 2 := by
    rw [ae_iff]
    simpa only [not_ne_iff, Set.ofPred_eq_eq_singleton] using
      (measure_singleton (μ := volume) (2 : ℝ))
  filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_uIoc] with t ht2 ht
  rw [uIoc_of_le hxy] at ht
  have htlt : t < 2 := lt_of_le_of_ne (ht.2.trans hy) (fun h => ht2 h)
  dsimp [sourceWeighted]
  rw [suzukiProposition118SourceQ, if_pos htlt]
  have ht0 : t ≠ 0 := ne_of_gt
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (hx.trans ht.1.le))
  field_simp [ht0]

set_option maxHeartbeats 1200000 in
private theorem sourceWeighted_intervalIntegrable
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    IntervalIntegrable sourceWeighted volume x y := by
  by_cases hy : y ≤ 2
  · exact sourceWeighted_intervalIntegrable_history hx hxy hy
  · have h2y : 2 ≤ y := le_of_not_ge hy
    by_cases hx2 : 2 ≤ x
    · have hc : ContinuousOn sourceWeighted (Set.uIcc x y) := by
        rw [uIcc_of_le hxy]
        change ContinuousOn (fun s => s * suzukiProposition118SourceQ s) (Icc x y)
        exact (continuousOn_weighted_suzukiProposition118SourceQ hH h2y).mono
          (by intro s hs; exact ⟨hx2.trans hs.1, hs.2⟩)
      exact hc.intervalIntegrable
    · have hxle2 : x ≤ 2 := le_of_not_ge hx2
      have hlo := sourceWeighted_intervalIntegrable_history hx hxle2 le_rfl
      have hhi : IntervalIntegrable sourceWeighted volume 2 y := by
        have hc : ContinuousOn sourceWeighted (Set.uIcc (2 : ℝ) y) := by
          rw [uIcc_of_le h2y]
          change ContinuousOn (fun s => s * suzukiProposition118SourceQ s) (Icc 2 y)
          exact continuousOn_weighted_suzukiProposition118SourceQ hH h2y
        exact hc.intervalIntegrable
      exact hlo.trans hhi

set_option maxHeartbeats 1200000 in
private theorem stronglyMeasurableAtFilter_sourceWeighted_Ioi
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs : 1 ≤ s) :
    StronglyMeasurableAtFilter sourceWeighted (𝓝[Ioi s] s) volume := by
  refine ⟨Ioc s (s + 1), ?_, ?_⟩
  · rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨Iio (s + 1), Iio_mem_nhds (by linarith), ?_⟩
    intro u hu
    exact ⟨hu.2, hu.1.le⟩
  · exact (((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : s ≤ s + 1)).1
      (sourceWeighted_intervalIntegrable hH hs (by linarith))).mono_set
        Ioc_subset_Icc_self).aestronglyMeasurable

set_option maxHeartbeats 1200000 in
private theorem hasDerivWithinAt_sourceWeightedPrimitive_right
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs : 1 ≤ s) :
    HasDerivWithinAt sourceWeightedPrimitive (sourceWeighted s) (Ici s) s := by
  have h := intervalIntegral.integral_hasDerivWithinAt_right
    (sourceWeighted_intervalIntegrable hH (x := (1 : ℝ)) (y := s) (by norm_num) hs)
    (s := Ici s) (t := Ioi s)
    (stronglyMeasurableAtFilter_sourceWeighted_Ioi hH hs)
    ((continuousWithinAt_sourceWeighted_Ici hH hs).mono Ioi_subset_Ici_self)
  change HasDerivWithinAt (fun u => ∫ t in (1 : ℝ)..u, sourceWeighted t)
    (sourceWeighted s) (Ici s) s
  exact h

set_option maxHeartbeats 1200000 in
private theorem hasDerivWithinAt_sourceWeighted_right
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs : 2 ≤ s) :
    HasDerivWithinAt sourceWeighted
      (-suzukiProposition118SourceQ (s - 1)) (Ici s) s := by
  let f : ℝ → ℝ := fun t => suzukiProposition118SourceQ (t - 1)
  have hfcont : ContinuousWithinAt f (Ici s) s := by
    have hshift : ContinuousWithinAt (fun u : ℝ => u - 1) (Ici s) s :=
      ((hasDerivAt_id s).sub_const 1).continuousAt.continuousWithinAt
    have hc := ContinuousWithinAt.comp
      (f := fun u : ℝ => u - 1) (g := suzukiProposition118SourceQ)
      (s := Ici s) (t := Ici (s - 1))
      (continuousWithinAt_sourceQ_Ici hH (s := s - 1) (by linarith)) hshift
      (by
        intro u hu
        change s ≤ u at hu
        change s - 1 ≤ u - 1
        exact sub_le_sub_right hu 1)
    exact hc
  have hfmeas : StronglyMeasurableAtFilter f (𝓝[Ioi s] s) volume := by
    refine ⟨Ioc s (s + 1), ?_, ?_⟩
    · rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      refine ⟨Iio (s + 1), Iio_mem_nhds (by linarith), ?_⟩
      intro u hu
      exact ⟨hu.2, hu.1.le⟩
    · exact (((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : s ≤ s + 1)).1
        (suzukiProposition118SourceQ_shift_intervalIntegrable hH hs (by linarith))).mono_set
          Ioc_subset_Icc_self).aestronglyMeasurable
  have hprim := intervalIntegral.integral_hasDerivWithinAt_right
    (suzukiProposition118SourceQ_shift_intervalIntegrable hH
      (x := (2 : ℝ)) (y := s) (by norm_num) hs)
    (s := Ici s) (t := Ioi s) hfmeas (hfcont.mono Ioi_subset_Ici_self)
  have hbase := hprim.neg.const_add
    ((2 : ℝ) * suzukiProposition118SourceQ 2)
  apply hbase.congr
  · intro u hu
    have hdde := suzukiProposition118SourceQ_weighted_sub hH
      (x := (2 : ℝ)) (y := u) (by norm_num) (hs.trans hu)
    dsimp [sourceWeighted, f]
    linarith
  · have hdde := suzukiProposition118SourceQ_weighted_sub hH
      (x := (2 : ℝ)) (y := s) (by norm_num) hs
    dsimp [sourceWeighted, f]
    linarith

set_option maxHeartbeats 1200000 in
private theorem hasDerivWithinAt_sourceWeighted_movingWindow_right
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs : 2 ≤ s) :
    HasDerivWithinAt
      (fun u => ∫ t in u - 1..u, sourceWeighted t)
      (sourceWeighted s - sourceWeighted (s - 1)) (Ici s) s := by
  have hright := hasDerivWithinAt_sourceWeightedPrimitive_right hH (s := s) (by linarith)
  have hleft0 := hasDerivWithinAt_sourceWeightedPrimitive_right hH
    (s := s - 1) (by linarith)
  have hshift : HasDerivWithinAt (fun u : ℝ => u - 1) 1 (Ici s) s :=
    ((hasDerivAt_id s).sub_const 1).hasDerivWithinAt
  have hmap : MapsTo (fun u : ℝ => u - 1) (Ici s) (Ici (s - 1)) := by
    intro u hu
    change s ≤ u at hu
    exact sub_le_sub_right hu 1
  have hleft := hleft0.comp s hshift hmap
  have hsub0 := hright.sub hleft
  have hsub : HasDerivWithinAt
      (sourceWeightedPrimitive - sourceWeightedPrimitive ∘ fun u => u - 1)
      (sourceWeighted s - sourceWeighted (s - 1)) (Ici s) s :=
    hsub0.congr_deriv (by rw [mul_one])
  apply hsub.congr
  · intro u hu
    have hu1 : 1 ≤ u - 1 := by linarith [hs.trans hu]
    have huu : u - 1 ≤ u := by linarith
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (sourceWeighted_intervalIntegrable hH (x := (1 : ℝ)) (y := u - 1)
        (by norm_num) hu1)
      (sourceWeighted_intervalIntegrable hH (x := u - 1) (y := u) hu1 huu)
    dsimp [sourceWeightedPrimitive] at hadd ⊢
    linarith
  · have hu1 : 1 ≤ s - 1 := by linarith
    have huu : s - 1 ≤ s := by linarith
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (sourceWeighted_intervalIntegrable hH (x := (1 : ℝ)) (y := s - 1)
        (by norm_num) hu1)
      (sourceWeighted_intervalIntegrable hH (x := s - 1) (y := s) hu1 huu)
    dsimp [sourceWeightedPrimitive] at hadd ⊢
    linarith

set_option maxHeartbeats 1200000 in
theorem hasDerivWithinAt_suzukiProposition118SourceQPairing_right
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs : 2 ≤ s) :
    HasDerivWithinAt suzukiProposition118SourceQPairing 0 (Ici s) s := by
  have hq : HasDerivWithinAt (fun u : ℝ => u - 1) 1 (Ici s) s :=
    ((hasDerivAt_id s).sub_const 1).hasDerivWithinAt
  have hW := hasDerivWithinAt_sourceWeighted_right hH hs
  have hpoint := hq.mul hW
  have hwindow := hasDerivWithinAt_sourceWeighted_movingWindow_right hH hs
  have hout0 := hpoint.sub hwindow
  have hout : HasDerivWithinAt
      ((fun u : ℝ => u - 1) * sourceWeighted -
        fun u => ∫ t in u - 1..u, sourceWeighted t)
      0 (Ici s) s :=
    hout0.congr_deriv (by dsimp [sourceWeighted]; ring)
  apply hout.congr_of_eventuallyEq
  · filter_upwards [] with u
    simp only [suzukiProposition118SourceQPairing, section10SignedPairing, one_mul]
    dsimp [sourceWeighted, suzukiProposition118KappaOneSourceAdjoint]
    congr 1
    · ring
    · apply intervalIntegral.integral_congr
      intro t _
      ring
  · simp only [suzukiProposition118SourceQPairing, section10SignedPairing, one_mul]
    dsimp [sourceWeighted, suzukiProposition118KappaOneSourceAdjoint]
    congr 1
    · ring
    · apply intervalIntegral.integral_congr
      intro t _
      ring

set_option maxHeartbeats 1200000 in
theorem continuousOn_suzukiProposition118SourceQPairing
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {M : ℝ} (hM : 2 ≤ M) :
    ContinuousOn suzukiProposition118SourceQPairing (Icc 2 M) := by
  have hW := continuousOn_weighted_suzukiProposition118SourceQ hH hM
  have hInt := sourceWeighted_intervalIntegrable hH
    (x := (1 : ℝ)) (y := M) (by norm_num) (by linarith)
  have hIntOn : IntegrableOn sourceWeighted (Icc 1 M) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : (1 : ℝ) ≤ M)).1 hInt
  have hJset := intervalIntegral.continuousOn_primitive hIntOn
  have hJ : ContinuousOn sourceWeightedPrimitive (Icc 1 M) := by
    apply hJset.congr
    intro s hs
    change (∫ t in (1 : ℝ)..s, sourceWeighted t) =
      ∫ t in Ioc (1 : ℝ) s, sourceWeighted t
    exact intervalIntegral.integral_of_le hs.1
  have hJright : ContinuousOn (fun s => sourceWeightedPrimitive s) (Icc 2 M) :=
    hJ.mono (Icc_subset_Icc_left (by norm_num : (1 : ℝ) ≤ 2))
  have hJleft : ContinuousOn (fun s => sourceWeightedPrimitive (s - 1)) (Icc 2 M) := by
    apply hJ.comp (continuousOn_id.sub continuousOn_const)
    intro s hs
    change 1 ≤ s - 1 ∧ s - 1 ≤ M
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hmodel : ContinuousOn
      (fun s => (s - 1) * sourceWeighted s -
        (sourceWeightedPrimitive s - sourceWeightedPrimitive (s - 1)))
      (Icc 2 M) := by
    exact ((continuousOn_id.sub continuousOn_const).mul hW).sub (hJright.sub hJleft)
  apply hmodel.congr
  intro s hs
  have hs1 : 1 ≤ s - 1 := by linarith [hs.1]
  have hss : s - 1 ≤ s := by linarith
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (sourceWeighted_intervalIntegrable hH (x := (1 : ℝ)) (y := s - 1)
      (by norm_num) hs1)
    (sourceWeighted_intervalIntegrable hH (x := s - 1) (y := s) hs1 hss)
  simp only [suzukiProposition118SourceQPairing, section10SignedPairing, one_mul,
    suzukiProposition118KappaOneSourceAdjoint]
  dsimp [sourceWeighted, sourceWeightedPrimitive] at hadd ⊢
  simp only [add_sub_cancel_right]
  linarith

set_option maxHeartbeats 1200000 in
theorem suzukiProposition118SourceQPairing_eq_lowerBoundary
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {y : ℝ} (hy : 2 ≤ y) :
    suzukiProposition118SourceQPairing y =
      suzukiProposition118SourceQPairing 2 := by
  exact constant_of_has_deriv_right_zero
    (continuousOn_suzukiProposition118SourceQPairing hH hy)
    (fun x hx => hasDerivWithinAt_suzukiProposition118SourceQPairing_right hH hx.1)
    y ⟨hy, le_rfl⟩

set_option maxHeartbeats 1200000 in
theorem suzukiProposition118SourceQPairing_zero
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {y : ℝ} (hy : 2 ≤ y) :
    suzukiProposition118SourceQPairing y = 0 := by
  have hev : suzukiProposition118SourceQPairing =ᶠ[atTop]
      (fun _ => suzukiProposition118SourceQPairing 2) := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with s hs
    exact suzukiProposition118SourceQPairing_eq_lowerBoundary hH hs
  have hconst : Tendsto suzukiProposition118SourceQPairing atTop
      (𝓝 (suzukiProposition118SourceQPairing 2)) :=
    tendsto_const_nhds.congr' hev.symm
  have htwo : suzukiProposition118SourceQPairing 2 = 0 :=
    tendsto_nhds_unique hconst (tendsto_suzukiProposition118SourceQPairing_zero hH)
  rw [suzukiProposition118SourceQPairing_eq_lowerBoundary hH hy, htwo]

set_option maxHeartbeats 1200000 in
theorem suzukiLowerBoundaryLimit_eq_zero_of_sourceContract
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    suzukiLowerBoundaryLimit = 0 := by
  have hp := suzukiProposition118SourceQPairing_zero hH (y := (2 : ℝ)) (by norm_num)
  rw [suzukiProposition118SourceQPairing_at_lowerBoundary hH,
    suzukiProposition118LowerBoundaryPairingScalar_eq_neg] at hp
  linarith

set_option maxHeartbeats 1200000 in
theorem suzukiProposition118SourceTMinus_at_two_eq_one
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    suzukiProposition118SourceTMinus 2 = 1 := by
  rw [suzukiProposition118SourceTMinus_eq]
  exact suzukiLowerBoundaryLimit_eq_zero_iff.mp
    (suzukiLowerBoundaryLimit_eq_zero_of_sourceContract hH)

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLowerSieveFactorFirstIntervalIdentity
section

open scoped Classical BigOperators Interval
open Filter Topology MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory

open SuzukiFiniteContinuousLayers
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne

theorem one_sub_suzukiProposition118SourceTMinus_eq_lowerSieveFactorFirstInterval
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs2 : 2 ≤ s) (hs4 : s ≤ 4) :
    1 - suzukiProposition118SourceTMinus s =
      suzukiLowerSieveFactorFirstInterval s := by
  have hpartial : Tendsto (fun m => suzukiEvenSourceLowerPartialSum m s) atTop
      (𝓝 (suzukiProposition118SourceTMinus s)) := by
    simpa only [suzukiProposition118SourceTMinus_eq] using
      tendsto_suzukiEvenSourceLowerPartialSum_real hH hs2
  have hleft : Tendsto
      (fun m => 1 - suzukiEvenSourceLowerPartialSum m s) atTop
      (𝓝 (1 - suzukiProposition118SourceTMinus s)) :=
    tendsto_const_nhds.sub hpartial
  have hboundary : Tendsto suzukiFiniteLowerBoundary atTop (𝓝 0) := by
    simpa only [suzukiLowerBoundaryLimit_eq_zero_of_sourceContract hH] using
      tendsto_suzukiFiniteLowerBoundary hH
  have hamplitude := tendsto_suzukiFiniteLowerAmplitude_residual_zero hH s
  have hboundaryDiv : Tendsto (fun m => suzukiFiniteLowerBoundary m / s) atTop
      (𝓝 0) := by
    simpa using hboundary.div_const s
  have hfactor : Tendsto
      (fun _ : ℕ => suzukiLowerSieveFactorFirstInterval s) atTop
      (𝓝 (suzukiLowerSieveFactorFirstInterval s)) := tendsto_const_nhds
  have hright : Tendsto
      (fun m =>
        suzukiLowerSieveFactorFirstInterval s +
          suzukiFiniteLowerBoundary m / s +
          (suzukiFiniteLowerAmplitude m - suzukiLowerSieveAmplitude) / s *
            (∫ t in (2 : ℝ)..s, (t - 1)⁻¹))
      atTop (𝓝 (suzukiLowerSieveFactorFirstInterval s)) := by
    simpa using ((hfactor.add hboundaryDiv).add hamplitude)
  have heq :
      (fun m => 1 - suzukiEvenSourceLowerPartialSum m s) =ᶠ[atTop]
        (fun m =>
          suzukiLowerSieveFactorFirstInterval s +
            suzukiFiniteLowerBoundary m / s +
            (suzukiFiniteLowerAmplitude m - suzukiLowerSieveAmplitude) / s *
              (∫ t in (2 : ℝ)..s, (t - 1)⁻¹)) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact one_sub_evenPartialSum_eq_firstInterval_add_residuals hm hs2 hs4
  exact tendsto_nhds_unique hleft (hright.congr' heq.symm)

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma147ContinuousLowerFactor
section

open scoped Classical BigOperators Interval
open Finset

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne

theorem finiteSourceLayer_adaptive_le_suzukiProposition118SourceTMinus
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {α : Type*} (carrier : Finset α) {s : ℝ} (hs : 2 ≤ s) :
    finiteSourceLayer 1 2 (2 * (carrier.card + 1)) s ≤
      suzukiProposition118SourceTMinus s := by
  rw [finiteSourceLayer_two_mul_eq_sum_evenLayers]
  unfold suzukiProposition118SourceTMinus
  exact
    (summable_suzukiProposition118SourceTMinus_of_sourceContract hH hs).sum_le_tsum
      (Finset.range (carrier.card + 1))
      (fun k _ => suzukiLayer_one_two_even_nonneg hs k)

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144LiteralAllDepthUniformInS
section

open scoped Classical BigOperators Interval
open Finset MeasureTheory Set

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 3000000 in
def Claim145SourceCompleteUniformInS
    (H : Section13HatLayers) (d Δ Θ : ℝ) : Prop :=
  ∃ C1min CB : ℝ, 0 < C1min ∧ 0 < CB ∧
    ∀ C1 : ℝ, C1min ≤ C1 →
      ∃ C145 : ℝ, 0 < C145 ∧
        ∀ (S : BoundingSieve) (K : ℝ) (N D : ℕ) (s : ℝ),
          2 ≤ K → HasDimensionOneLocalProductBound S K →
          2 ≤ D → 2 ≤ s →
          (Real.log (D : ℝ) ≤ C1 * K ^ Θ ∨
            sourceSigma (D : ℝ) d ≤ s) →
          ActualClaim145BoundAt S H N D d Δ K s C145

set_option maxHeartbeats 3000000 in
theorem claim145_odd_lowStrip_smallLog_actual_uniform_in_S
    (H : Section13HatLayers) {d Δ C1 Θ : ℝ}
    (hH : Section13HatSourceContract H)
    (hC1 : 0 ≤ C1) (hΘ : 0 < Θ) (hd : 0 < d)
    (hsource : 2 / d < 1 / Θ) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) :
    ∃ C145 : ℝ, 0 ≤ C145 ∧
      ∀ (S : BoundingSieve) (K : ℝ) (N D : ℕ) (s : ℝ),
        2 ≤ K → Odd N → HasDimensionOneLocalProductBound S K →
        2 ≤ D → 1 < s → s ≤ 2 →
        Real.log (D : ℝ) ≤ C1 * K ^ Θ →
        ActualClaim145BoundAt S H N D d Δ K s C145 := by
  rcases claim145_odd_lowStrip_smallLog_scalarUniform
      hC1 hΘ hd hsource hΔ0 hΔ1 with ⟨A, hA, hscalar⟩
  refine ⟨A, hA, ?_⟩
  intro S K N D s hK hN hlocal hD hs1 hs2 hsmall
  exact claim145_odd_lowStrip_pointwise_of_scalar S H
    hH.toSection13HatContract hN hlocal (by linarith) hA hD hs1 hs2
      (hscalar K D hK hD hsmall)

set_option maxHeartbeats 3000000 in
private theorem caseII_sameCAt_to_literal_moving_uniform
    (S : BoundingSieve) (H : Section13HatLayers)
    {M D : ℕ} {d Δ C K s : ℝ}
    (h : Lemma144CaseIISameCAt S H M D d Δ C K s) :
    suzukiActualT S M D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
      suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
        (finiteSourceLayer 1 2 M s +
          C * Real.exp (Real.sqrt K) * errorEnvelope H M (D : ℝ) d s *
            (Real.log (D : ℝ)) ^ (-Δ)) := by
  exact caseII_sameCAt_to_literal_moving S H h

set_option maxHeartbeats 3000000 in
theorem exists_lemma14_4_literal_allDepth_with_lowStrip_extension_uniform_in_S
    (H : Section13HatLayers) {d Δ Θ : ℝ}
    (hH : Section13HatSourceContract H)
    (hsrc : SuzukiClaim145SourceParameters d Δ Θ)
    (hclaimUniform : Claim145SourceCompleteUniformInS H d Δ Θ) :
    ∃ C1min : ℝ, 0 < C1min ∧
      ∀ C1 : ℝ, C1min ≤ C1 →
        ∃ C145 Clow C : ℝ,
          0 < C145 ∧ 0 ≤ Clow ∧ 3 ≤ C ∧
          ∀ (S : BoundingSieve) (K : ℝ),
            2 ≤ K → HasDimensionOneLocalProductBound S K →
            ∀ N : ℕ, 1 ≤ N →
              Lemma144MovingDomainNatCeilAt S H C K d Δ N 2 := by
  obtain ⟨C1claim, _CBclaim, hC1claim, _hCBclaim, hclaimAll⟩ := hclaimUniform
  obtain ⟨C1strict, CBstrict, hC1strict, hCBstrict, hstrictAll⟩ :=
    exists_lemma14_4_caseI_final_producer_sourceLargeLog_pointwise_uniform_in_S
      H hH hsrc
  obtain ⟨C1even, CBeven, hC1even, hCBeven, hevenAll⟩ :=
    exists_lemma14_4_caseI_evenEndpoint_sourceLargeLog_pointwise_uniform_in_S
      H hH hsrc
  obtain ⟨C1caseII, hC1caseII, hcaseIIAll⟩ :=
    exists_lemma144_caseII_odd_sameC_sourceLargeLog_uniform_moving_uniform_in_S
      H hH hsrc (show 2 ≤ (2 : ℕ) by omega)
  let C1min : ℝ := max 1 (max C1claim (max C1strict (max C1even C1caseII)))
  have hC1min : 0 < C1min := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨C1min, hC1min, ?_⟩
  intro C1 hC1
  have hparts :
      C1claim ≤ C1 ∧ C1strict ≤ C1 ∧ C1even ≤ C1 ∧ C1caseII ≤ C1 := by
    have hm : max C1claim (max C1strict (max C1even C1caseII)) ≤ C1 :=
      (le_max_right 1 _).trans (show C1min ≤ C1 from hC1)
    simpa only [max_le_iff] using hm
  obtain ⟨C145, hC145, hclaim⟩ := hclaimAll C1 hparts.1
  have hC10 : 0 ≤ C1 := hC1min.le.trans hC1
  obtain ⟨Clow, hClow, hlow⟩ :=
    claim145_odd_lowStrip_smallLog_actual_uniform_in_S H hH hC10
      hsrc.hTheta_pos hsrc.d_pos hsrc.h14_3 hsrc.hDelta_pos.le hsrc.hDelta_lt.le
  let C : ℝ := max 3 (max CBstrict (max CBeven
    (max (lemma144BaseOneGlobalConstant Δ)
      (max (claim145UniformNormalizationConstant C145 d)
        (claim145UniformNormalizationConstant Clow d)))))
  have hC3 : 3 ≤ C := le_max_left _ _
  have hCstrict : max 3 CBstrict ≤ C := by
    apply max_le hC3
    exact (le_max_left CBstrict _).trans (le_max_right 3 _)
  have hCeven : max 3 CBeven ≤ C := by
    apply max_le hC3
    exact (le_max_left CBeven _).trans
      ((le_max_right CBstrict _).trans (le_max_right 3 _))
  have hCbase : lemma144BaseOneGlobalConstant Δ ≤ C := by
    exact (le_max_left (lemma144BaseOneGlobalConstant Δ) _).trans
      ((le_max_right CBeven _).trans
        ((le_max_right CBstrict _).trans (le_max_right 3 _)))
  have hCnorm : claim145UniformNormalizationConstant C145 d ≤ C := by
    exact (le_max_left (claim145UniformNormalizationConstant C145 d) _).trans
      ((le_max_right (lemma144BaseOneGlobalConstant Δ) _).trans
        ((le_max_right CBeven _).trans
          ((le_max_right CBstrict _).trans (le_max_right 3 _))))
  have hClowNorm : claim145UniformNormalizationConstant Clow d ≤ C := by
    exact (le_max_right (claim145UniformNormalizationConstant C145 d) _).trans
      ((le_max_right (lemma144BaseOneGlobalConstant Δ) _).trans
        ((le_max_right CBeven _).trans
          ((le_max_right CBstrict _).trans (le_max_right 3 _))))
  refine ⟨C145, Clow, C, hC145, hClow, hC3, ?_⟩
  intro S K hK hlocal
  apply lemma14_4_noDmin_allDepth_of_sourceLarge_strict_even S H
    hC145.le hsrc.d_pos hCnorm hH hsrc.hDelta_lt hCbase hK hlocal
  · intro N D s hN hD hs hregime
    exact hclaim S K N D s hK hlocal hD hs hregime
  · intro M D s hM hsdom hspred hs hsLower hlarge hsSigma hthreshold hglobal
    exact hstrictAll S C1 C K M D s hparts.2.1 hCstrict hK hlocal hM
      hsdom hspred hs hsLower hlarge hsSigma hthreshold hglobal
  · intro M D hMeven hM hsSigma hlarge hglobal
    exact hevenAll S C1 C K M D hparts.2.2.1 hCeven hK hlocal hMeven hM
      hlarge hglobal
  · intro N D s hN hD hsdom hsSigma hz hside hglobal
    have hodd : Odd (N + 1) := hside.1
    have hM3 : 3 ≤ N + 1 := by
      have hmod : (N + 1) % 2 = 1 := Nat.odd_iff.mp hodd
      omega
    have hs1 : 1 < s := by
      have hs1' : (2 : ℝ) - 1 < s := by
        simpa [KappaOneModel.parityDomain, Nat.odd_iff.mp hodd] using hsdom
      norm_num at hs1' ⊢
      exact hs1'
    by_cases hlarge : C1 * K ^ Θ < Real.log (D : ℝ)
    · apply caseII_sameCAt_to_literal_moving_uniform S H
      exact hcaseIIAll S C1 C K (N + 1) D s hparts.2.2.2 hC3 hK hD
        hlocal hlarge hodd hM3 hs1 hside.2 (by simpa using hglobal)
    · have hsmall : Real.log (D : ℝ) ≤ C1 * K ^ Θ := le_of_not_gt hlarge
      by_cases hs2 : 2 ≤ s
      · exact actualClaim145_to_moving_at_common_constant S H hC145.le
          hsrc.d_pos hCnorm hH hD hsdom
          (hclaim S K (N + 1) D s hK hlocal hD hs2 (Or.inl hsmall))
      · exact actualClaim145_to_moving_at_common_constant S H hClow
          hsrc.d_pos hClowNorm hH hD hsdom
          (hlow S K (N + 1) D s hK hodd hlocal hD hs1
            (le_of_not_ge hs2) hsmall)

set_option maxHeartbeats 3000000 in
theorem exists_lemma14_4_literal_allDepth_with_lowStrip_extension_uniform_in_S_of_source
    (H : Section13HatLayers) {d Δ Θ : ℝ}
    (hH : Section13HatSourceContract H)
    (hsrc : SuzukiClaim145SourceParameters d Δ Θ) :
    ∃ C1min : ℝ, 0 < C1min ∧
      ∀ C1 : ℝ, C1min ≤ C1 →
        ∃ C145 Clow C : ℝ,
          0 < C145 ∧ 0 ≤ Clow ∧ 3 ≤ C ∧
          ∀ (S : BoundingSieve) (K : ℝ),
            2 ≤ K → HasDimensionOneLocalProductBound S K →
            ∀ N : ℕ, 1 ≤ N →
              Lemma144MovingDomainNatCeilAt S H C K d Δ N 2 := by
  have hclaim : Claim145SourceCompleteUniformInS H d Δ Θ := by
    simpa only [Claim145SourceCompleteUniformInS] using
      (exists_claim145_source_complete_uniform_in_S H hsrc.toGeneric
        hsrc.hDelta_pos hsrc.hDelta_lt hsrc.h14_1 hH)
  exact exists_lemma14_4_literal_allDepth_with_lowStrip_extension_uniform_in_S
    H hH hsrc hclaim

set_option maxHeartbeats 3000000 in
theorem exists_lemma14_4_movingRange_rounded_allDepth_uniform_in_S_of_source
    (H : Section13HatLayers) {d Δ Θ : ℝ}
    (hH : Section13HatSourceContract H)
    (hsrc : SuzukiClaim145SourceParameters d Δ Θ) :
    ∃ C1min : ℝ, 0 < C1min ∧
      ∀ C1 : ℝ, C1min ≤ C1 →
        ∃ C145 Clow C : ℝ,
          0 < C145 ∧ 0 ≤ Clow ∧ 3 ≤ C ∧
          ∀ (S : BoundingSieve) (K : ℝ),
            2 ≤ K → HasDimensionOneLocalProductBound S K →
            ∀ N : ℕ, 1 ≤ N →
              Lemma144MovingDomainNatCeilAt S H C K d Δ N 2 :=
  exists_lemma14_4_literal_allDepth_with_lowStrip_extension_uniform_in_S_of_source
    H hH hsrc

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiContinuousLowerFactorSecondInterval
section

/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nous Research
-/

namespace MathlibNt.SieveTheory

open MeasureTheory intervalIntegral Set
open scoped Interval BigOperators
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144KappaOne

noncomputable section

noncomputable def suzukiContinuousLowerTail (s : ℝ) : ℝ :=
  suzukiProposition118SourceTMinus s

noncomputable def suzukiContinuousLowerFactor (s : ℝ) : ℝ :=
  1 - suzukiContinuousLowerTail s

noncomputable def suzukiContinuousUpperFactor (s : ℝ) : ℝ :=
  1 + suzukiProposition118SourceTPlus s

private theorem upper_inner_shift {u : ℝ} :
    (∫ x in (3 : ℝ)..u, Real.log (x - 2) / (x - 1)) =
      ∫ t in (2 : ℝ)..(u - 1), Real.log (t - 1) / t := by
  let f : ℝ → ℝ := fun t => Real.log (t - 1) / t
  have h := intervalIntegral.integral_comp_sub_right (a := (3 : ℝ)) (b := u) f 1
  calc
    (∫ x in (3 : ℝ)..u, Real.log (x - 2) / (x - 1)) =
        ∫ x in (3 : ℝ)..u, f (x - 1) := by
      apply intervalIntegral.integral_congr
      intro x _hx
      dsimp [f]
      congr 2; ring
    _ = ∫ t in (2 : ℝ)..(u - 1), f t := by
      convert h using 1; norm_num
    _ = ∫ t in (2 : ℝ)..(u - 1), Real.log (t - 1) / t := by rfl

theorem suzukiContinuousUpperFactor_eq_second_source_formula
    {H : SwitchingPrinciple.SuzukiLemma144KappaOne.Section13HatLayers}
    (hH : SwitchingPrinciple.SuzukiLemma144KappaOne.Section13HatSourceContract H)
    {u : ℝ} (hu₃ : 3 ≤ u) (hu₅ : u ≤ 5) :
    suzukiContinuousUpperFactor u =
      suzukiLowerSieveAmplitude / u *
        (1 + ∫ t in (2 : ℝ)..(u - 1), Real.log (t - 1) / t) := by
  have hsource := suzukiProposition118SourceTPlus_weighted_sub hH
    (x := (3 : ℝ)) (y := u) (by norm_num) hu₃
  have hpoint : ∀ x ∈ Set.uIcc (3 : ℝ) u,
      suzukiProposition118SourceTMinus (x - 1) =
        1 - suzukiLowerSieveAmplitude * (Real.log (x - 2) / (x - 1)) := by
    rw [Set.uIcc_of_le hu₃]
    intro x hx
    have hx₂ : 2 ≤ x - 1 := by linarith [hx.1]
    have hx₄ : x - 1 ≤ 4 := by linarith [hx.2, hu₅]
    have hid := one_sub_suzukiProposition118SourceTMinus_eq_lowerSieveFactorFirstInterval
      hH hx₂ hx₄
    rw [suzukiLowerSieveFactorFirstInterval_eq_log hx₂ hx₄] at hid
    calc
      suzukiProposition118SourceTMinus (x - 1) =
          1 - (1 - suzukiProposition118SourceTMinus (x - 1)) := by ring
      _ = 1 - suzukiLowerSieveAmplitude * Real.log (x - 1 - 1) / (x - 1) := by
        rw [hid]
      _ = 1 - suzukiLowerSieveAmplitude * (Real.log (x - 2) / (x - 1)) := by ring_nf
  rw [intervalIntegral.integral_congr hpoint] at hsource
  have hratio : IntervalIntegrable
      (fun x : ℝ => Real.log (x - 2) / (x - 1)) volume 3 u := by
    apply ContinuousOn.intervalIntegrable
    apply (Real.continuousOn_log.comp
      (continuousOn_id.sub continuousOn_const) ?_).div
      (continuousOn_id.sub continuousOn_const)
    · intro x hx
      rw [Set.uIcc_of_le hu₃] at hx
      change x - 1 ≠ 0
      exact ne_of_gt (by linarith [hx.1] : 0 < x - 1)
    · intro x hx
      rw [Set.uIcc_of_le hu₃] at hx
      change x - 2 ≠ 0
      exact ne_of_gt (by linarith [hx.1] : 0 < x - 2)
  have hone : IntervalIntegrable (fun _x : ℝ => (1 : ℝ)) volume 3 u :=
    continuousOn_const.intervalIntegrable
  rw [intervalIntegral.integral_sub hone
    (hratio.const_mul suzukiLowerSieveAmplitude),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul] at hsource
  rw [upper_inner_shift] at hsource
  have hbase : 3 * suzukiProposition118SourceTPlus 3 =
      suzukiLowerSieveAmplitude - 3 := by
    exact mul_suzukiProposition118SourceTPlus_eq_amplitude_sub hH
      (s := (3 : ℝ)) (by norm_num) (by norm_num)
  have hu0 : u ≠ 0 := by linarith
  unfold suzukiContinuousUpperFactor
  field_simp
  change (1 + suzukiProposition118SourceTPlus u) * u = _
  simp only [smul_eq_mul, mul_one] at hsource
  ring_nf at hsource hbase ⊢
  nlinarith [hsource, hbase]

theorem suzukiContinuousLowerFactor_eq_second_source_formula
    {H : SwitchingPrinciple.SuzukiLemma144KappaOne.Section13HatLayers}
    (hH : SwitchingPrinciple.SuzukiLemma144KappaOne.Section13HatSourceContract H)
    {s : ℝ} (hs₄ : 4 ≤ s) (hs₆ : s ≤ 6) :
    suzukiContinuousLowerFactor s =
      suzukiLowerSieveAmplitude / s *
        (Real.log 3 +
          ∫ x in (4 : ℝ)..s, (x - 1)⁻¹ *
            (1 + ∫ t in (2 : ℝ)..(x - 2), Real.log (t - 1) / t)) := by
  have hsource := suzukiProposition118SourceTMinus_weighted_sub hH
    (x := (4 : ℝ)) (y := s) (by norm_num) hs₄
  let J : ℝ → ℝ := fun y =>
    ∫ t in (2 : ℝ)..y, Real.log (t - 1) / t
  let g : ℝ → ℝ := fun x =>
    (x - 1)⁻¹ * (1 + J (x - 2))
  have hpoint : ∀ x ∈ Set.uIcc (4 : ℝ) s,
      suzukiProposition118SourceTPlus (x - 1) =
        suzukiLowerSieveAmplitude * g x - 1 := by
    rw [Set.uIcc_of_le hs₄]
    intro x hx
    have hu := suzukiContinuousUpperFactor_eq_second_source_formula hH
      (u := x - 1) (by linarith [hx.1]) (by linarith [hx.2, hs₆])
    unfold suzukiContinuousUpperFactor at hu
    dsimp [g, J]
    have hx1 : x - 1 ≠ 0 := by linarith [hx.1]
    field_simp at hu ⊢
    change (x - 1) * suzukiProposition118SourceTPlus (x - 1) = _
    calc
      (x - 1) * suzukiProposition118SourceTPlus (x - 1) =
          (x - 1) * (1 + suzukiProposition118SourceTPlus (x - 1)) - (x - 1) := by
        ring
      _ = suzukiLowerSieveAmplitude *
          (1 + ∫ t in (2 : ℝ)..(x - 2), Real.log (t - 1) / t) - (x - 1) := by
        convert congrArg (fun z : ℝ => z - (x - 1)) hu using 1; ring_nf
  rw [intervalIntegral.integral_congr hpoint] at hsource
  have hfcont : ContinuousOn (fun t : ℝ => Real.log (t - 1) / t)
      (Set.Icc (2 : ℝ) 4) := by
    apply (Real.continuousOn_log.comp
      (continuousOn_id.sub continuousOn_const) ?_).div continuousOn_id
    · intro t ht
      change t ≠ 0
      exact ne_of_gt (by linarith [ht.1] : 0 < t)
    · intro t ht
      change t - 1 ≠ 0
      exact ne_of_gt (by linarith [ht.1] : 0 < t - 1)
  have hfint : IntegrableOn (fun t : ℝ => Real.log (t - 1) / t)
      (Set.Icc (2 : ℝ) 4) volume :=
    hfcont.integrableOn_Icc
  have hJraw := intervalIntegral.continuousOn_primitive hfint
  have hJcont : ContinuousOn J (Set.Icc (2 : ℝ) 4) := by
    apply hJraw.congr
    intro y hy
    dsimp [J]
    exact intervalIntegral.integral_of_le hy.1
  have hshift : ContinuousOn (fun x : ℝ => J (x - 2)) (Set.uIcc (4 : ℝ) s) := by
    apply hJcont.comp (continuousOn_id.sub continuousOn_const)
    intro x hx
    rw [Set.uIcc_of_le hs₄] at hx
    change x - 2 ∈ Set.Icc (2 : ℝ) 4
    exact ⟨by linarith [hx.1], by linarith [hx.2, hs₆]⟩
  have hgcont : ContinuousOn g (Set.uIcc (4 : ℝ) s) := by
    dsimp [g]
    apply ((continuousOn_id.sub continuousOn_const).inv₀ ?_).mul
      (continuousOn_const.add hshift)
    intro x hx
    rw [Set.uIcc_of_le hs₄] at hx
    simpa only [id_eq, Pi.sub_apply] using
      (ne_of_gt (by linarith [hx.1] : 0 < x - 1))
  have hgint : IntervalIntegrable g volume 4 s := hgcont.intervalIntegrable
  have hone : IntervalIntegrable (fun _x : ℝ => (1 : ℝ)) volume 4 s :=
    continuousOn_const.intervalIntegrable
  rw [intervalIntegral.integral_sub
    (hgint.const_mul suzukiLowerSieveAmplitude) hone,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const] at hsource
  have hbaseId := one_sub_suzukiProposition118SourceTMinus_eq_lowerSieveFactorFirstInterval
    hH (s := (4 : ℝ)) (by norm_num) (by norm_num)
  rw [suzukiLowerSieveFactorFirstInterval_eq_log (by norm_num) (by norm_num)] at hbaseId
  have hs0 : s ≠ 0 := by linarith
  have hsmul : (s - 4) • (1 : ℝ) = s - 4 := by
    simp
  rw [hsmul] at hsource
  have hweighted :
      s * (1 - suzukiProposition118SourceTMinus s) =
        suzukiLowerSieveAmplitude *
          (Real.log 3 + ∫ x in (4 : ℝ)..s, g x) := by
    nlinarith [hsource, hbaseId]
  calc
    suzukiContinuousLowerFactor s =
        (s * (1 - suzukiProposition118SourceTMinus s)) / s := by
      rw [suzukiContinuousLowerFactor, suzukiContinuousLowerTail]
      field_simp
    _ = suzukiLowerSieveAmplitude / s *
        (Real.log 3 +
          ∫ x in (4 : ℝ)..s, (x - 1)⁻¹ *
            (1 + ∫ t in (2 : ℝ)..(x - 2), Real.log (t - 1) / t)) := by
      rw [hweighted]
      dsimp [g, J]
      ring

end

end MathlibNt.SieveTheory

end

-- Source: FirstIntervalDensity
section

-- Selected from subfish-zhou/goldbach-lean at 9d4c3a4010d42aedd9e7231bf94386019cfffccc, Apache-2.0.

open scoped Classical BigOperators Interval
open Finset

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne

theorem suzukiContinuousLowerFactor_le_adaptive_finiteLowerFactor
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {α : Type*} (carrier : Finset α) {s : ℝ} (hs : 2 ≤ s) :
    suzukiContinuousLowerFactor s ≤
      suzukiFiniteLowerFactor (2 * (carrier.card + 1)) s := by
  have htail :=
    finiteSourceLayer_adaptive_le_suzukiProposition118SourceTMinus
      hH carrier hs
  rw [suzukiContinuousLowerFactor, suzukiContinuousLowerTail,
    suzukiFiniteLowerFactor]
  linarith

theorem exists_lowerRosserDensity_continuousLowerFactor_of_suzuki_literal_allDepth_uniform_in_S_of_source
    (H : Section13HatLayers)
    {d Δ Θ : ℝ}
    (hH : Section13HatSourceContract H)
    (hsrc : SuzukiClaim145SourceParameters d Δ Θ) :
    ∃ C1min : ℝ, 0 < C1min ∧
      ∀ C1 : ℝ, C1min ≤ C1 →
        ∃ C145 Clow C : ℝ,
          0 < C145 ∧ 0 ≤ Clow ∧ 3 ≤ C ∧
          ∀ (S : BoundingSieve) (K : ℝ),
            2 ≤ K → HasDimensionOneLocalProductBound S K →
            ∀ D : ℕ, 2 ≤ D →
              ∀ s : ℝ, 2 ≤ s → s ≤ sourceSigma (D : ℝ) d →
                2 ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊ →
                let z := ⌈(D : ℝ) ^ (1 / s)⌉₊
                let N := 2 * ((suzukiSupportedBelow S z).card + 1)
                suzukiVProduct S (z : ℝ) *
                    (suzukiContinuousLowerFactor s -
                      C * Real.exp (Real.sqrt K) *
                        errorEnvelope H N (D : ℝ) d s *
                          (Real.log (D : ℝ)) ^ (-Δ)) ≤
                  lowerRosserSetDensitySum S.nu D (suzukiSupportedBelow S z) := by
  obtain ⟨C1min, hC1min, hheadline⟩ :=
    exists_lemma14_4_movingRange_rounded_allDepth_uniform_in_S_of_source
      H hH hsrc
  refine ⟨C1min, hC1min, ?_⟩
  intro C1 hC1
  obtain ⟨C145, Clow, C, hC145, hClow, hC3, hall⟩ := hheadline C1 hC1
  refine ⟨C145, Clow, C, hC145, hClow, hC3, ?_⟩
  intro S K hK hlocal D hD s hs hsSigma hz2
  let z : ℕ := ⌈(D : ℝ) ^ (1 / s)⌉₊
  let N : ℕ := 2 * ((suzukiSupportedBelow S z).card + 1)
  have hNeven : Even N := by
    dsimp [N]
    exact even_two_mul _
  have hN1 : 1 ≤ N := by
    dsimp [N]
    omega
  have hsdom : s ∈ KappaOneModel.parityDomain 2 N := by
    simp [KappaOneModel.parityDomain, Nat.even_iff.mp hNeven, hs]
  have hzD : z ≤ D := by
    dsimp [z]
    exact natCeil_rpow_le_self_on_parityDomain hD hsdom
  have hSuzuki := hall S K hK hlocal N hN1 D (by omega) hD s hsdom hsSigma hz2
  have hdensity := lowerRosserSetDensitySum_eq_euler_sub_suzukiActualT_all_supported
    S (show 1 < D by omega) hzD
  have hEuler := sourceDiscreteEuler_eq_suzukiVProduct_nat S z
  have hfactor :
      suzukiContinuousLowerFactor s ≤ suzukiFiniteLowerFactor N s := by
    dsimp only [N]
    exact suzukiContinuousLowerFactor_le_adaptive_finiteLowerFactor
      hH (suzukiSupportedBelow S z) hs
  have hV : 0 ≤ suzukiVProduct S (z : ℝ) :=
    (suzukiVProduct_pos S (z : ℝ)).le
  have hfactorV := mul_le_mul_of_nonneg_left hfactor hV
  dsimp only [z, N] at hSuzuki hdensity hEuler hfactorV ⊢
  rw [suzukiFiniteLowerFactor] at hfactorV
  rw [hdensity, hEuler]
  linarith

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.JurkatRichert.JurkatRichert1965ChenDelayFunctions
section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

def delayInitial (A : ℝ) (b : Bool) : ℝ := if b then 0 else A

def delayStep (A : ℝ) : ℕ → Bool → ℝ → ℝ
  | 0, b, _ => delayInitial A b
  | n + 1, b, u => delayInitial A b +
      ∫ t in (2 : ℝ)..max 2 u, delayStep A n (!b) (t - 1) / max 1 (t - 1)

theorem delayStep_initial (A : ℝ) (n : ℕ) (b : Bool) {u : ℝ} (hu : u ≤ 2) :
    delayStep A n b u = delayInitial A b := by
  cases n <;> simp [delayStep, max_eq_left hu]

theorem continuous_delayStep (A : ℝ) (n : ℕ) (b : Bool) :
    Continuous (delayStep A n b) := by
  induction n generalizing b with
  | zero => exact continuous_const
  | succ n ih =>
    have hc : Continuous (fun t : ℝ =>
        delayStep A n (!b) (t - 1) / max 1 (t - 1)) :=
      ((ih (!b)).comp (continuous_id.sub continuous_const)).div
        (continuous_const.max (continuous_id.sub continuous_const))
        (fun t => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
    exact continuous_const.add
      ((intervalIntegral.continuous_primitive (fun a c => hc.intervalIntegrable a c) 2).comp
        (continuous_const.max continuous_id))

theorem delayStep_succ_eq (A : ℝ) (n : ℕ) (b : Bool) {u : ℝ}
    (hu : u ≤ (n : ℝ) + 2) :
    delayStep A (n + 1) b u = delayStep A n b u := by
  induction n generalizing b u with
  | zero =>
    rw [delayStep_initial A 1 b (by simpa using hu), delayStep_initial A 0 b (by simpa using hu)]
  | succ n ih =>
    simp only [delayStep]
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ≤ max 2 u := (uIcc_of_le (le_max_left 2 u) ▸ ht).2
    have hb : t - 1 ≤ (n : ℝ) + 2 := by
      have : max 2 u ≤ (n : ℝ) + 3 := max_le (by have := Nat.cast_nonneg (α := ℝ) n; linarith) (by
        push_cast at hu
        linarith)
      linarith
    change delayStep A (n + 1) (!b) (t - 1) / max 1 (t - 1) =
      delayStep A n (!b) (t - 1) / max 1 (t - 1)
    rw [ih (!b) hb]

theorem delayStep_eq_of_le (A : ℝ) {n m : ℕ} (hnm : n ≤ m)
    (b : Bool) {u : ℝ} (hu : u ≤ (n : ℝ) + 2) :
    delayStep A m b u = delayStep A n b u := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih =>
    rw [delayStep_succ_eq A m b (le_trans hu (by exact_mod_cast Nat.add_le_add_right hnm 2))]
    exact ih

def delayWeight (A : ℝ) (b : Bool) (u : ℝ) : ℝ :=
  delayStep A ⌈u⌉₊ b u

theorem delayWeight_eq_step (A : ℝ) (n : ℕ) (b : Bool) {u : ℝ}
    (hu : u ≤ (n : ℝ) + 2) :
    delayWeight A b u = delayStep A n b u := by
  unfold delayWeight
  rcases le_total n ⌈u⌉₊ with h | h
  · exact delayStep_eq_of_le A h b hu
  · exact (delayStep_eq_of_le A h b (by linarith [Nat.le_ceil u])).symm

theorem delayWeight_initial (A : ℝ) (b : Bool) {u : ℝ} (hu : u ≤ 2) :
    delayWeight A b u = delayInitial A b := by
  rw [delayWeight_eq_step A 0 b (by simpa using hu)]
  rfl

theorem continuous_delayWeight (A : ℝ) (b : Bool) :
    Continuous (delayWeight A b) := by
  rw [continuous_iff_continuousAt]
  intro u
  apply (continuous_delayStep A ⌈u⌉₊ b).continuousAt.congr_of_eventuallyEq
  filter_upwards [eventually_lt_nhds (by linarith [Nat.le_ceil u] :
    u < (⌈u⌉₊ : ℝ) + 2)] with v hv
  exact delayWeight_eq_step A ⌈u⌉₊ b hv.le

def delayIntegrand (A : ℝ) (b : Bool) (t : ℝ) : ℝ :=
  delayWeight A (!b) (t - 1) / max 1 (t - 1)

theorem continuous_delayIntegrand (A : ℝ) (b : Bool) :
    Continuous (delayIntegrand A b) :=
  ((continuous_delayWeight A (!b)).comp (continuous_id.sub continuous_const)).div
    (continuous_const.max (continuous_id.sub continuous_const))
    (fun _t => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))

theorem delayWeight_integral (A : ℝ) (b : Bool) {u : ℝ} (hu : 2 ≤ u) :
    delayWeight A b u = delayInitial A b + ∫ t in (2 : ℝ)..u, delayIntegrand A b t := by
  rw [delayWeight_eq_step A (⌈u⌉₊ + 1) b (by
    have := Nat.le_ceil u
    push_cast
    linarith), delayStep, max_eq_right hu]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ≤ u := (uIcc_of_le hu ▸ ht).2
  unfold delayIntegrand
  rw [delayWeight_eq_step A ⌈u⌉₊ (!b) (by linarith [Nat.le_ceil u])]

def delayFunction (A : ℝ) (b : Bool) (u : ℝ) : ℝ := delayWeight A b u / u

theorem mul_delayFunction (A : ℝ) (b : Bool) {u : ℝ} (hu : u ≠ 0) :
    u * delayFunction A b u = delayWeight A b u := by
  unfold delayFunction
  field_simp

theorem delayFunction_initial (A : ℝ) (b : Bool) {u : ℝ} (hu : u ≤ 2) :
    delayFunction A b u = delayInitial A b / u := by
  rw [delayFunction, delayWeight_initial A b hu]

theorem continuousOn_delayFunction (A : ℝ) (b : Bool) :
    ContinuousOn (delayFunction A b) (Ioi 0) :=
  (continuous_delayWeight A b).continuousOn.div continuousOn_id
    (fun _ hu => ne_of_gt hu)

theorem delayIntegrand_eq (A : ℝ) (b : Bool) {t : ℝ} (ht : 2 ≤ t) :
    delayIntegrand A b t = delayFunction A (!b) (t - 1) := by
  simp only [delayIntegrand, delayFunction, max_eq_right (by linarith : 1 ≤ t - 1)]

theorem delayFunction_integral_recurrence (A : ℝ) (b : Bool) {v u : ℝ}
    (hv : 2 ≤ v) (hvu : v ≤ u) :
    u * delayFunction A b u =
      v * delayFunction A b v + ∫ t in v..u, delayFunction A (!b) (t - 1) := by
  have hu : 2 ≤ u := hv.trans hvu
  rw [mul_delayFunction A b (by linarith), mul_delayFunction A b (by linarith),
    delayWeight_integral A b hu, delayWeight_integral A b hv]
  have hc := continuous_delayIntegrand A b
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 2 v) (hc.intervalIntegrable v u)
  have heq : (∫ t in v..u, delayIntegrand A b t) =
      ∫ t in v..u, delayFunction A (!b) (t - 1) := by
    apply intervalIntegral.integral_congr
    intro t ht
    exact delayIntegrand_eq A b (hv.trans (uIcc_of_le hvu ▸ ht).1)
  rw [heq] at hadd
  linarith

theorem hasDerivAt_delayWeight (A : ℝ) (b : Bool) {u : ℝ} (hu : 2 < u) :
    HasDerivAt (delayWeight A b) (delayFunction A (!b) (u - 1)) u := by
  have hd := ((continuous_delayIntegrand A b).integral_hasStrictDerivAt 2 u).hasDerivAt
  rw [delayIntegrand_eq A b hu.le] at hd
  apply (hd.const_add (delayInitial A b)).congr_of_eventuallyEq
  filter_upwards [eventually_ge_nhds hu] with v hv
  exact delayWeight_integral A b hv

theorem hasDerivAt_mul_delayFunction (A : ℝ) (b : Bool) {u : ℝ} (hu : 2 < u) :
    HasDerivAt (fun x => x * delayFunction A b x)
      (delayFunction A (!b) (u - 1)) u := by
  apply (hasDerivAt_delayWeight A b hu).congr_of_eventuallyEq
  filter_upwards [eventually_ge_nhds hu] with v hv
  exact mul_delayFunction A b (by linarith)

theorem delayStep_nonneg {A : ℝ} (hA : 0 ≤ A) (n : ℕ) (b : Bool) (u : ℝ) :
    0 ≤ delayStep A n b u := by
  have hi : ∀ b, 0 ≤ delayInitial A b := by
    intro b
    cases b
    · exact hA
    · exact le_rfl
  induction n generalizing b u with
  | zero => exact hi b
  | succ n ih =>
    apply add_nonneg (hi b)
    apply intervalIntegral.integral_nonneg (le_max_left 2 u)
    intro t _
    exact div_nonneg (ih (!b) (t - 1)) (le_trans zero_le_one (le_max_left _ _))

theorem delayInitial_le_delayWeight {A : ℝ} (hA : 0 ≤ A) (b : Bool) (u : ℝ) :
    delayInitial A b ≤ delayWeight A b u := by
  rw [delayWeight_eq_step A (⌈u⌉₊ + 1) b (by
    push_cast
    linarith [Nat.le_ceil u])]
  change delayInitial A b ≤ delayInitial A b + _
  apply le_add_of_nonneg_right
  apply intervalIntegral.integral_nonneg (le_max_left 2 u)
  intro t _
  exact div_nonneg (delayStep_nonneg hA _ (!b) (t - 1))
    (le_trans zero_le_one (le_max_left _ _))

def jr1965DelayConstant : ℝ := 2 * Real.exp Real.eulerMascheroniConstant

def jr1965F : ℝ → ℝ := delayFunction jr1965DelayConstant false

def jr1965f : ℝ → ℝ := delayFunction jr1965DelayConstant true

theorem jr1965F_initial {u : ℝ} (hu : u ≤ 2) :
    jr1965F u = 2 * Real.exp Real.eulerMascheroniConstant / u := by
  simpa [jr1965F, jr1965DelayConstant, delayInitial] using
    delayFunction_initial jr1965DelayConstant false hu

theorem jr1965f_initial {u : ℝ} (hu : u ≤ 2) : jr1965f u = 0 := by
  simpa [jr1965f, delayInitial] using delayFunction_initial jr1965DelayConstant true hu

theorem continuousOn_jr1965F : ContinuousOn jr1965F (Ioi 0) :=
  continuousOn_delayFunction jr1965DelayConstant false

theorem continuousOn_jr1965f : ContinuousOn jr1965f (Ioi 0) :=
  continuousOn_delayFunction jr1965DelayConstant true

theorem jr1965F_integral_recurrence {v u : ℝ} (hv : 2 ≤ v) (hvu : v ≤ u) :
    u * jr1965F u = v * jr1965F v + ∫ t in v..u, jr1965f (t - 1) :=
  delayFunction_integral_recurrence jr1965DelayConstant false hv hvu

theorem jr1965f_integral_recurrence {v u : ℝ} (hv : 2 ≤ v) (hvu : v ≤ u) :
    u * jr1965f u = v * jr1965f v + ∫ t in v..u, jr1965F (t - 1) :=
  delayFunction_integral_recurrence jr1965DelayConstant true hv hvu

theorem hasDerivAt_mul_jr1965F {u : ℝ} (hu : 2 < u) :
    HasDerivAt (fun x => x * jr1965F x) (jr1965f (u - 1)) u :=
  hasDerivAt_mul_delayFunction jr1965DelayConstant false hu

theorem hasDerivAt_mul_jr1965f {u : ℝ} (hu : 2 < u) :
    HasDerivAt (fun x => x * jr1965f x) (jr1965F (u - 1)) u :=
  hasDerivAt_mul_delayFunction jr1965DelayConstant true hu

theorem jr1965F_pos {u : ℝ} (hu : 0 < u) : 0 < jr1965F u := by
  have hA : 0 < jr1965DelayConstant := by
    unfold jr1965DelayConstant
    positivity
  exact div_pos (lt_of_lt_of_le hA (delayInitial_le_delayWeight hA.le false u)) hu

theorem jr1965f_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ jr1965f u :=
  div_nonneg (delayStep_nonneg (by unfold jr1965DelayConstant; positivity) _ true u) hu.le

theorem jr1965F_eq_of_le_three {u : ℝ} (hu : u ≤ 3) :
    jr1965F u = 2 * Real.exp Real.eulerMascheroniConstant / u := by
  by_cases hsmall : u ≤ 2
  · exact jr1965F_initial hsmall
  have hlarge : 2 ≤ u := le_of_lt (lt_of_not_ge hsmall)
  have h := jr1965F_integral_recurrence le_rfl hlarge
  have hz : (∫ t in (2 : ℝ)..u, jr1965f (t - 1)) = 0 := by
    calc
      _ = ∫ _t in (2 : ℝ)..u, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        exact jr1965f_initial (by have := (uIcc_of_le hlarge ▸ ht).2; linarith)
      _ = 0 := by simp
  rw [hz, jr1965F_initial le_rfl] at h
  apply (eq_div_iff (by linarith : u ≠ 0)).2
  nlinarith

end MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

end
end

-- Source: MathlibNt.SieveTheory.LinearSieve.JurkatRichert.JurkatRichert1965ChenDelayMonotonicity
section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

def delayDifference (A : ℝ) (u : ℝ) : ℝ :=
  delayWeight A false u - delayWeight A true u

theorem continuous_delayDifference (A : ℝ) : Continuous (delayDifference A) :=
  (continuous_delayWeight A false).sub (continuous_delayWeight A true)

theorem delayDifference_initial (A : ℝ) {u : ℝ} (hu : u ≤ 2) :
    delayDifference A u = A := by
  simp [delayDifference, delayWeight_initial A _ hu, delayInitial]

theorem hasDerivAt_delayDifference (A : ℝ) {u : ℝ} (hu : 2 < u) :
    HasDerivAt (delayDifference A) (-delayDifference A (u - 1) / (u - 1)) u := by
  apply ((hasDerivAt_delayWeight A false hu).sub
    (hasDerivAt_delayWeight A true hu)).congr_deriv
  simp only [Bool.not_false, Bool.not_true, delayFunction, delayDifference]
  ring

theorem delayDifference_renewal (A : ℝ) {u : ℝ} (hu : 2 ≤ u) :
    (u - 1) * delayDifference A u = ∫ t in (u - 1)..u, delayDifference A t := by
  let P : ℝ → ℝ := fun x => ∫ t in (1 : ℝ)..x, delayDifference A t
  let R : ℝ → ℝ := fun x => (x - 1) * delayDifference A x - (P x - P (x - 1))
  have hc := continuous_delayDifference A
  have hP : Continuous P := intervalIntegral.continuous_primitive
    (fun a b => hc.intervalIntegrable a b) 1
  have hR : Continuous R := ((continuous_id.sub continuous_const).mul hc).sub
    (hP.sub (hP.comp (continuous_id.sub continuous_const)))
  have hd (x : ℝ) (hx : x ∈ interior (Icc 2 u)) : HasDerivAt R 0 x := by
    rw [interior_Icc] at hx
    have hdx := hasDerivAt_delayDifference A hx.1
    have hp := (hc.integral_hasStrictDerivAt 1 x).hasDerivAt
    have hq := ((hc.integral_hasStrictDerivAt 1 (x - 1)).hasDerivAt).comp x
      ((hasDerivAt_id x).sub_const 1)
    apply ((((hasDerivAt_id x).sub_const 1).mul hdx).sub (hp.sub hq)).congr_deriv
    dsimp
    field_simp [ne_of_gt (show 0 < x - 1 by linarith [hx.1])]
    ring
  have hanti : AntitoneOn R (Icc 2 u) := antitoneOn_of_deriv_nonpos (convex_Icc ..)
    hR.continuousOn (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv.le)
  have hmono : MonotoneOn R (Icc 2 u) := monotoneOn_of_deriv_nonneg (convex_Icc ..)
    hR.continuousOn (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv.ge)
  have heq : R u = R 2 := le_antisymm
    (hanti ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu)
    (hmono ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu)
  have hi : P 2 = A := by
    change (∫ t in (1 : ℝ)..2, delayDifference A t) = A
    calc
      _ = ∫ _t in (1 : ℝ)..2, A := by
        apply intervalIntegral.integral_congr
        intro t ht
        exact delayDifference_initial A (by
          have := (uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2) ▸ ht).2
          exact this)
      _ = A := by norm_num
  have hbase : R 2 = 0 := by
    dsimp [R]
    rw [delayDifference_initial A le_rfl, hi]
    norm_num [P]
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 1 (u - 1)) (hc.intervalIntegrable (u - 1) u)
  rw [hbase] at heq
  dsimp [R, P] at heq
  linarith

private theorem exists_first_zero_on {H : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn H (Icc a b)) (ha : 0 < H a) (hb : H b ≤ 0) :
    ∃ c ∈ Ioc a b, H c = 0 ∧ ∀ x ∈ Ico a c, 0 < H x := by
  have hex : ∃ x ∈ Icc a b, H x = 0 :=
    intermediate_value_Icc' hab hc ⟨hb, ha.le⟩
  let S := Icc a b ∩ H ⁻¹' ({0} : Set ℝ)
  have hclosed : IsClosed S := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hcompact : IsCompact S := isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
  have hne : S.Nonempty := by
    rcases hex with ⟨x, hx, hz⟩
    exact ⟨x, hx, hz⟩
  obtain ⟨c, hcS, hmin⟩ := hcompact.exists_isMinOn hne continuous_id.continuousOn
  have hcz : H c = 0 := hcS.2
  have hac : a < c := lt_of_le_of_ne hcS.1.1 (by
    intro h
    rw [← h] at hcz
    linarith)
  refine ⟨c, ⟨hac, hcS.1.2⟩, hcz, ?_⟩
  intro x hx
  by_contra hpos
  have hxnonpos : H x ≤ 0 := le_of_not_gt hpos
  obtain ⟨y, hy, hyz⟩ := intermediate_value_Icc' hx.1
    (hc.mono (Icc_subset_Icc le_rfl (hx.2.le.trans hcS.1.2))) ⟨hxnonpos, ha.le⟩
  have hcy : c ≤ y := hmin ⟨⟨hy.1, hy.2.trans (hx.2.le.trans hcS.1.2)⟩, hyz⟩
  linarith [hy.2, hx.2]

theorem delayDifference_pos {A : ℝ} (hA : 0 < A) (u : ℝ) :
    0 < delayDifference A u := by
  by_cases hu : u ≤ 2
  · simpa [delayDifference_initial A hu] using hA
  by_contra hpos
  have hu' : 2 ≤ u := (lt_of_not_ge hu).le
  obtain ⟨c, hc, hzero, hbefore⟩ := exists_first_zero_on hu'
    (continuous_delayDifference A).continuousOn
    (by simpa [delayDifference_initial A le_rfl] using hA) (le_of_not_gt hpos)
  have hposbefore (t : ℝ) (ht : t < c) : 0 < delayDifference A t := by
    by_cases ht2 : t ≤ 2
    · simpa [delayDifference_initial A ht2] using hA
    · exact hbefore t ⟨(lt_of_not_ge ht2).le, ht⟩
  have hint : 0 < ∫ t in (c - 1)..c, delayDifference A t := by
    apply intervalIntegral.integral_pos (by linarith) (continuous_delayDifference A).continuousOn
    · intro t ht
      rcases ht.2.eq_or_lt with h | h
      · rw [h, hzero]
      · exact (hposbefore t h).le
    · exact ⟨c - 1, ⟨le_rfl, by linarith⟩, hposbefore _ (by linarith)⟩
  have hrenew := delayDifference_renewal A hc.1.le
  rw [hzero, mul_zero] at hrenew
  linarith

theorem delayFunction_lower_lt_upper {A u : ℝ} (hA : 0 < A) (hu : 0 < u) :
    delayFunction A true u < delayFunction A false u := by
  have h := delayDifference_pos hA u
  exact (div_lt_div_iff_of_pos_right hu).2 (sub_pos.mp h)

theorem jr1965f_lt_jr1965F {u : ℝ} (hu : 0 < u) : jr1965f u < jr1965F u :=
  delayFunction_lower_lt_upper (by unfold jr1965DelayConstant; positivity) hu

theorem hasDerivAt_delayFunction (A : ℝ) (b : Bool) {u : ℝ} (hu : 2 < u) :
    HasDerivAt (delayFunction A b)
      ((delayFunction A (!b) (u - 1) - delayFunction A b u) / u) u := by
  apply ((hasDerivAt_delayWeight A b hu).div (hasDerivAt_id u)
    (ne_of_gt (show 0 < u by linarith))).congr_deriv
  dsimp [delayFunction]
  field_simp

theorem hasDerivAt_jr1965F {u : ℝ} (hu : 2 < u) :
    HasDerivAt jr1965F ((jr1965f (u - 1) - jr1965F u) / u) u :=
  hasDerivAt_delayFunction jr1965DelayConstant false hu

theorem hasDerivAt_jr1965f {u : ℝ} (hu : 2 < u) :
    HasDerivAt jr1965f ((jr1965F (u - 1) - jr1965f u) / u) u :=
  hasDerivAt_delayFunction jr1965DelayConstant true hu

private theorem hasDerivAt_jr1965F_initial {u : ℝ} (hu : 0 < u) (hu3 : u < 3) :
    HasDerivAt jr1965F (-jr1965DelayConstant / u ^ 2) u := by
  have hd := (hasDerivAt_const u jr1965DelayConstant).div
    (hasDerivAt_id u) (ne_of_gt hu)
  have hd' : HasDerivAt (fun x : ℝ => jr1965DelayConstant / x)
      (-jr1965DelayConstant / u ^ 2) u := hd.congr_deriv (by simp)
  apply hd'.congr_of_eventuallyEq
  filter_upwards [eventually_lt_nhds hu3] with x hx
  exact jr1965F_eq_of_le_three hx.le

private theorem jr1965F_antitoneOn_before {c : ℝ}
    (hbefore : ∀ x ∈ Ico 3 c, jr1965f (x - 1) < jr1965F x) :
    AntitoneOn jr1965F (Ioc 0 c) := by
  have hd (x : ℝ) (hx : x ∈ interior (Ioc 0 c)) :
      DifferentiableAt ℝ jr1965F x ∧ deriv jr1965F x ≤ 0 := by
    rw [interior_Ioc] at hx
    by_cases hx2 : x ≤ 2
    · have h := hasDerivAt_jr1965F_initial hx.1 (by linarith)
      refine ⟨h.differentiableAt, ?_⟩
      rw [h.deriv]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by
        unfold jr1965DelayConstant; positivity))
        (sq_nonneg x)
    · have hx2' : 2 < x := lt_of_not_ge hx2
      have h := hasDerivAt_jr1965F hx2'
      refine ⟨h.differentiableAt, ?_⟩
      rw [h.deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ hx.1.le
      apply sub_nonpos.mpr
      by_cases hx3 : x ≤ 3
      · rw [jr1965f_initial (by linarith)]
        exact (jr1965F_pos hx.1).le
      · exact (hbefore x ⟨(lt_of_not_ge hx3).le, hx.2⟩).le
  exact antitoneOn_of_deriv_nonpos (convex_Ioc ..)
    (continuousOn_jr1965F.mono (fun _ hx => hx.1))
    (fun x hx => (hd x hx).1.differentiableWithinAt) (fun x hx => (hd x hx).2)

private theorem jr1965f_monotoneOn_of_upper_antitone {c : ℝ}
    (hF : AntitoneOn jr1965F (Ioc 0 c)) : MonotoneOn jr1965f (Icc 2 c) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
    (continuousOn_jr1965f.mono (fun x (hx : x ∈ Icc (2 : ℝ) c) =>
      show x ∈ Ioi 0 from lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hx.1))
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_jr1965f hx.1).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_jr1965f hx.1).deriv]
    apply div_nonneg _ (by linarith [hx.1])
    apply sub_nonneg.mpr
    exact (jr1965f_lt_jr1965F (by linarith [hx.1])).le.trans
      (hF ⟨by linarith [hx.1], by linarith [hx.2]⟩
        ⟨by linarith [hx.1], hx.2.le⟩ (by linarith))

theorem jr1965f_sub_one_lt_jr1965F {u : ℝ} (hu : 2 ≤ u) :
    jr1965f (u - 1) < jr1965F u := by
  by_cases hu3 : u ≤ 3
  · rw [jr1965f_initial (by linarith)]
    exact jr1965F_pos (by linarith)
  let H : ℝ → ℝ := fun x => jr1965F x - jr1965f (x - 1)
  have hcont : ContinuousOn H (Icc 3 u) := by
    apply (continuousOn_jr1965F.mono (fun x (hx : x ∈ Icc (3 : ℝ) u) =>
      show x ∈ Ioi 0 from lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) hx.1)).sub
    exact continuousOn_jr1965f.comp (continuousOn_id.sub continuousOn_const)
      (fun x hx => by change 0 < x - 1; linarith [hx.1])
  have h3 : 0 < H 3 := by
    dsimp [H]
    rw [jr1965f_initial (by norm_num), sub_zero]
    exact jr1965F_pos (by norm_num)
  by_contra h
  have huH : H u ≤ 0 := sub_nonpos.mpr (le_of_not_gt h)
  obtain ⟨c, hc, hzero, hbefore⟩ :=
    exists_first_zero_on (lt_of_not_ge hu3).le hcont h3 huH
  have hF := jr1965F_antitoneOn_before
    (fun x hx => sub_pos.mp (hbefore x hx))
  have hf := jr1965f_monotoneOn_of_upper_antitone hF
  have hf' : jr1965f (c - 1) ≤ jr1965f c :=
    hf ⟨by linarith [hc.1], by linarith⟩
      ⟨by linarith [hc.1], le_rfl⟩ (by linarith)
  have hgap := jr1965f_lt_jr1965F (show 0 < c by linarith [hc.1])
  dsimp [H] at hzero
  linarith

theorem antitoneOn_jr1965F : AntitoneOn jr1965F (Ioi 0) := by
  intro x hx y hy hxy
  exact jr1965F_antitoneOn_before
    (fun z hz => jr1965f_sub_one_lt_jr1965F (by linarith [hz.1]))
    ⟨hx, hxy⟩ ⟨hy, le_rfl⟩ hxy

theorem monotoneOn_jr1965f : MonotoneOn jr1965f (Ioi 0) := by
  intro x hx y hy hxy
  by_cases hx2 : x ≤ 2
  · rw [jr1965f_initial hx2]
    exact jr1965f_nonneg hy
  · exact jr1965f_monotoneOn_of_upper_antitone
      (antitoneOn_jr1965F.mono (fun _ hz => hz.1))
      ⟨(lt_of_not_ge hx2).le, hxy⟩ ⟨by linarith, le_rfl⟩ hxy

theorem jr1965F_le_delayConstant {u : ℝ} (hu : 1 ≤ u) :
    jr1965F u ≤ jr1965DelayConstant := by
  have h := antitoneOn_jr1965F (show (1 : ℝ) ∈ Ioi 0 by norm_num)
    (show u ∈ Ioi 0 from lt_of_lt_of_le zero_lt_one hu) hu
  simpa [jr1965F_initial (by norm_num : (1 : ℝ) ≤ 2), jr1965DelayConstant] using h

theorem jr1965f_le_delayConstant {u : ℝ} (hu : 1 ≤ u) :
    jr1965f u ≤ jr1965DelayConstant :=
  (jr1965f_lt_jr1965F (lt_of_lt_of_le zero_lt_one hu)).le.trans
    (jr1965F_le_delayConstant hu)

end MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

end
end

-- Source: MathlibNt.SieveTheory.LinearSieve.JurkatRichert.JurkatRichert1965ChenDelayDecay
section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

theorem antitone_delayDifference {A : ℝ} (hA : 0 < A) :
    Antitone (delayDifference A) := by
  have hanti : AntitoneOn (delayDifference A) (Ici 2) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 2)
      (continuous_delayDifference A).continuousOn
    · intro u hu
      rw [interior_Ici, mem_Ioi] at hu
      exact (hasDerivAt_delayDifference A hu).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ici, mem_Ioi] at hu
      rw [(hasDerivAt_delayDifference A hu).deriv]
      exact div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (delayDifference_pos hA _).le) (by linarith)
  intro u v huv
  by_cases hu : 2 ≤ u
  · exact hanti hu (hu.trans huv) huv
  · by_cases hv : v ≤ 2
    · rw [delayDifference_initial A hv, delayDifference_initial A (lt_of_not_ge hu).le]
    · have h := hanti (show (2 : ℝ) ∈ Ici 2 by norm_num)
        (show v ∈ Ici 2 from (lt_of_not_ge hv).le) (lt_of_not_ge hv).le
      rw [delayDifference_initial A (lt_of_not_ge hu).le]
      simpa only [delayDifference_initial A le_rfl] using h

theorem mul_delayDifference_le_previous {A u : ℝ} (hA : 0 < A) (hu : 2 ≤ u) :
    (u - 1) * delayDifference A u ≤ delayDifference A (u - 1) := by
  rw [delayDifference_renewal A hu]
  calc
    _ ≤ ∫ _t in (u - 1)..u, delayDifference A (u - 1) := by
      apply intervalIntegral.integral_mono_on (by linarith)
        ((continuous_delayDifference A).intervalIntegrable _ _)
        (intervalIntegrable_const)
      intro t ht
      exact antitone_delayDifference hA ht.1
    _ = delayDifference A (u - 1) := by simp

theorem antitoneOn_exp_mul_delayDifference {A : ℝ} (hA : 0 < A) :
    AntitoneOn (fun u => Real.exp u * delayDifference A u) (Ici 2) := by
  have hd (u : ℝ) (hu : 2 < u) :
      HasDerivAt (fun u => Real.exp u * delayDifference A u)
        (Real.exp u * delayDifference A u +
          Real.exp u * (-delayDifference A (u - 1) / (u - 1))) u :=
    (Real.hasDerivAt_exp u).mul (hasDerivAt_delayDifference A hu)
  apply antitoneOn_of_deriv_nonpos (convex_Ici 2)
    (Real.continuous_exp.mul (continuous_delayDifference A)).continuousOn
  · intro u hu
    rw [interior_Ici, mem_Ioi] at hu
    exact (hd u hu).differentiableAt.differentiableWithinAt
  · intro u hu
    rw [interior_Ici, mem_Ioi] at hu
    change deriv (fun u => Real.exp u * delayDifference A u) u ≤ 0
    rw [(hd u hu).deriv]
    have h : delayDifference A u ≤ delayDifference A (u - 1) / (u - 1) :=
      (le_div_iff₀ (show 0 < u - 1 by linarith)).2
      (by simpa [mul_comm] using mul_delayDifference_le_previous hA hu.le)
    have := mul_le_mul_of_nonneg_left h (Real.exp_pos u).le
    rw [neg_div]
    nlinarith

theorem delayDifference_le_exp {A u : ℝ} (hA : 0 < A) :
    delayDifference A u ≤ A * Real.exp 2 * Real.exp (-u) := by
  by_cases hu2 : 2 ≤ u
  · have h := antitoneOn_exp_mul_delayDifference hA
      (show (2 : ℝ) ∈ Ici 2 by norm_num) hu2 hu2
    dsimp only at h
    rw [delayDifference_initial A le_rfl] at h
    have h' := mul_le_mul_of_nonneg_right h (Real.exp_pos (-u)).le
    have heq : Real.exp u * delayDifference A u * Real.exp (-u) =
        delayDifference A u := by
      rw [mul_right_comm, ← Real.exp_add]
      simp
    rw [heq] at h'
    simpa only [mul_comm (Real.exp 2) A] using h'
  · rw [delayDifference_initial A (lt_of_not_ge hu2).le, mul_assoc, ← Real.exp_add]
    exact le_mul_of_one_le_right hA.le
      (Real.one_le_exp_iff.mpr (by linarith))

theorem jr1965F_sub_jr1965f_le_exp {u : ℝ} (hu : 1 ≤ u) :
    jr1965F u - jr1965f u ≤
      jr1965DelayConstant * Real.exp 2 * Real.exp (-u) := by
  have hA : 0 < jr1965DelayConstant := by unfold jr1965DelayConstant; positivity
  have hgap : jr1965F u - jr1965f u = delayDifference jr1965DelayConstant u / u := by
    simp [jr1965F, jr1965f, delayFunction, delayDifference, sub_div]
  rw [hgap]
  exact (div_le_self (delayDifference_pos hA u).le hu).trans
    (delayDifference_le_exp hA)

def jr1965CommonLimit : ℝ := sSup (jr1965f '' Ici 1)

private theorem bddAbove_jr1965f_image : BddAbove (jr1965f '' Ici 1) :=
  ⟨jr1965DelayConstant, by
    rintro _ ⟨u, hu, rfl⟩
    exact jr1965f_le_delayConstant hu⟩

theorem jr1965f_le_commonLimit {u : ℝ} (hu : 1 ≤ u) :
    jr1965f u ≤ jr1965CommonLimit :=
  le_csSup bddAbove_jr1965f_image ⟨u, hu, rfl⟩

theorem commonLimit_le_jr1965F {u : ℝ} (hu : 1 ≤ u) :
    jr1965CommonLimit ≤ jr1965F u := by
  unfold jr1965CommonLimit
  apply csSup_le (s := jr1965f '' Ici 1) ⟨jr1965f 1, 1, by norm_num, rfl⟩
  rintro _ ⟨t, ht, rfl⟩
  change 1 ≤ t at ht
  rcases le_total t u with h | h
  · exact (monotoneOn_jr1965f (by change 0 < t; linarith)
      (by change 0 < u; linarith) h).trans
      (jr1965f_lt_jr1965F (by linarith)).le
  · exact (jr1965f_lt_jr1965F (by linarith : 0 < t)).le.trans
      (antitoneOn_jr1965F (by change 0 < u; linarith)
        (by change 0 < t; linarith) h)

theorem abs_jr1965F_sub_commonLimit_le_exp {u : ℝ} (hu : 1 ≤ u) :
    |jr1965F u - jr1965CommonLimit| ≤
      jr1965DelayConstant * Real.exp 2 * Real.exp (-u) := by
  rw [abs_of_nonneg (sub_nonneg.mpr (commonLimit_le_jr1965F hu))]
  exact (sub_le_sub_left (jr1965f_le_commonLimit hu) _).trans
    (jr1965F_sub_jr1965f_le_exp hu)

theorem abs_jr1965f_sub_commonLimit_le_exp {u : ℝ} (hu : 1 ≤ u) :
    |jr1965f u - jr1965CommonLimit| ≤
      jr1965DelayConstant * Real.exp 2 * Real.exp (-u) := by
  rw [abs_of_nonpos (sub_nonpos.mpr (jr1965f_le_commonLimit hu)), neg_sub]
  exact (sub_le_sub_right (commonLimit_le_jr1965F hu) _).trans
    (jr1965F_sub_jr1965f_le_exp hu)

theorem tendsto_jr1965F_commonLimit :
    Tendsto jr1965F atTop (𝓝 jr1965CommonLimit) := by
  have hbound : Tendsto (fun u : ℝ =>
      jr1965DelayConstant * Real.exp 2 * Real.exp (-u)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul
      (jr1965DelayConstant * Real.exp 2)
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) _ hbound
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
  simpa [Real.dist_eq] using abs_jr1965F_sub_commonLimit_le_exp hu

theorem tendsto_jr1965f_commonLimit :
    Tendsto jr1965f atTop (𝓝 jr1965CommonLimit) := by
  have hbound : Tendsto (fun u : ℝ =>
      jr1965DelayConstant * Real.exp 2 * Real.exp (-u)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul
      (jr1965DelayConstant * Real.exp 2)
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) _ hbound
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
  simpa [Real.dist_eq] using abs_jr1965f_sub_commonLimit_le_exp hu

end MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

end
end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiUpperSourcePairingNormalization
section

/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nous Research
-/

namespace MathlibNt.SieveTheory

open Filter Topology MeasureTheory intervalIntegral Set
open scoped Interval BigOperators
open SuzukiFiniteContinuousLayers

noncomputable section

noncomputable def suzukiUpperSourceP (s : ℝ) : ℝ :=
  if s ≤ 2 then suzukiLowerSieveAmplitude / s
  else suzukiContinuousUpperFactor s + suzukiContinuousLowerFactor s

noncomputable def suzukiUpperSourcePairing (p : ℝ → ℝ) (s : ℝ) : ℝ :=
  s * p s * suzukiUpperSourceP s +
    ∫ t in (s - 1)..s, p (t + 1) * suzukiUpperSourceP t

@[simp] theorem suzukiUpperSourceP_of_le_two {s : ℝ} (hs : s ≤ 2) :
    suzukiUpperSourceP s = suzukiLowerSieveAmplitude / s := by
  simp [suzukiUpperSourceP, hs]

theorem suzukiUpperSourceP_of_two_lt {s : ℝ} (hs : 2 < s) :
    suzukiUpperSourceP s =
      2 + suzukiProposition118SourceTPlus s - suzukiContinuousLowerTail s := by
  rw [suzukiUpperSourceP]
  simp only [if_neg (not_le_of_gt hs), suzukiContinuousUpperFactor,
    suzukiContinuousLowerFactor, suzukiContinuousLowerTail]
  ring

theorem integral_upperAdjoint_shift_div_eq_sub
    {p : ℝ → ℝ}
    (hp : ∀ t ∈ Set.uIcc (1 : ℝ) 2,
      HasDerivAt p (-p (t + 1) / t) t)
    (hint : IntervalIntegrable (fun t => p (t + 1) / t) volume 1 2) :
    (∫ t in (1 : ℝ)..2, p (t + 1) / t) = p 1 - p 2 := by
  have hderiv : ∀ t ∈ Set.uIcc (1 : ℝ) 2,
      HasDerivAt (-p) (p (t + 1) / t) t := by
    intro t ht
    simpa only [neg_div, neg_neg] using (hp t ht).neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
  · change -p 2 - -p 1 = p 1 - p 2
    ring
  · exact hint

theorem suzukiUpperSourcePairing_two_eq_amplitude_mul_adjoint_one
    {p : ℝ → ℝ}
    (hp : ∀ t ∈ Set.uIcc (1 : ℝ) 2,
      HasDerivAt p (-p (t + 1) / t) t)
    (hint : IntervalIntegrable (fun t => p (t + 1) / t) volume 1 2) :
    suzukiUpperSourcePairing p 2 = suzukiLowerSieveAmplitude * p 1 := by
  unfold suzukiUpperSourcePairing
  rw [show (2 : ℝ) - 1 = 1 by norm_num,
    suzukiUpperSourceP_of_le_two (by norm_num : (2 : ℝ) ≤ 2)]
  have hIntegral :
      (∫ t in (1 : ℝ)..2, p (t + 1) * suzukiUpperSourceP t) =
        suzukiLowerSieveAmplitude * ∫ t in (1 : ℝ)..2, p (t + 1) / t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht
    rw [suzukiUpperSourceP_of_le_two ht.2]
    ring
  rw [hIntegral, integral_upperAdjoint_shift_div_eq_sub hp hint]
  ring

theorem suzukiLowerSieveAmplitude_eq_two_mul_exp_eulerMascheroni_of_upperPairing
    {p : ℝ → ℝ}
    (hp : ∀ t ∈ Set.uIcc (1 : ℝ) 2,
      HasDerivAt p (-p (t + 1) / t) t)
    (hint : IntervalIntegrable (fun t => p (t + 1) / t) volume 1 2)
    (hpair : suzukiUpperSourcePairing p 2 = 2)
    (hpone : p 1 = Real.exp (-Real.eulerMascheroniConstant)) :
    suzukiLowerSieveAmplitude =
      2 * Real.exp Real.eulerMascheroniConstant := by
  rw [suzukiUpperSourcePairing_two_eq_amplitude_mul_adjoint_one hp hint,
    hpone] at hpair
  have hexp : Real.exp (-Real.eulerMascheroniConstant) ≠ 0 :=
    ne_of_gt (Real.exp_pos _)
  apply (mul_right_cancel₀ hexp)
  rw [hpair]
  rw [mul_assoc, ← Real.exp_add]
  simp

end

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiStandardUpperAdjoint
section

/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nous Research
-/

namespace MathlibNt.SieveTheory

open Filter Topology MeasureTheory intervalIntegral Set
open scoped Interval

noncomputable section

noncomputable def suzukiEinKernel : ℝ → ℝ :=
  Function.update (fun x : ℝ => (1 - Real.exp (-x)) / x) 0 1

@[simp] theorem suzukiEinKernel_zero : suzukiEinKernel 0 = 1 := by
  simp [suzukiEinKernel]

theorem suzukiEinKernel_of_ne {x : ℝ} (hx : x ≠ 0) :
    suzukiEinKernel x = (1 - Real.exp (-x)) / x := by
  simp [suzukiEinKernel, hx]

theorem continuous_suzukiEinKernel : Continuous suzukiEinKernel := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · have hderiv : HasDerivAt (fun y : ℝ => 1 - Real.exp (-y)) 1 0 := by
      simpa using ((hasDerivAt_neg' (0 : ℝ)).exp.const_sub 1)
    simpa [suzukiEinKernel] using hderiv.continuousAt_div
  · rw [suzukiEinKernel, continuousAt_update_of_ne hx]
    fun_prop

noncomputable def suzukiEin (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, suzukiEinKernel t

noncomputable def suzukiStandardUpperAdjoint (s : ℝ) : ℝ :=
  ∫ x : ℝ in Ioi 0, Real.exp (-s * x - suzukiEin x)

theorem mul_suzukiEinKernel {x : ℝ} (hx : x ≠ 0) :
    x * suzukiEinKernel x = 1 - Real.exp (-x) := by
  rw [suzukiEinKernel_of_ne hx]
  field_simp

theorem mul_suzukiEinKernel_all (x : ℝ) :
    x * suzukiEinKernel x = 1 - Real.exp (-x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact mul_suzukiEinKernel hx

theorem suzukiEinKernel_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ suzukiEinKernel x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  rw [suzukiEinKernel_of_ne hx0]
  exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) hx

theorem suzukiEin_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ suzukiEin x := by
  unfold suzukiEin
  apply intervalIntegral.integral_nonneg hx
  intro t ht
  exact suzukiEinKernel_nonneg ht.1

theorem hasDerivAt_suzukiEin
    {x : ℝ} :
    HasDerivAt suzukiEin (suzukiEinKernel x) x := by
  unfold suzukiEin
  exact intervalIntegral.integral_hasDerivAt_right
    (continuous_suzukiEinKernel.intervalIntegrable 0 x)
    (continuous_suzukiEinKernel.stronglyMeasurableAtFilter
      (μ := volume) (l := 𝓝 x)) continuous_suzukiEinKernel.continuousAt

theorem continuous_suzukiEin : Continuous suzukiEin := by
  rw [continuous_iff_continuousAt]
  exact fun x => (hasDerivAt_suzukiEin (x := x)).continuousAt

theorem integrableOn_standardUpperAdjoint_integrand {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x : ℝ => Real.exp (-s * x - suzukiEin x)) (Ioi 0) := by
  have hbase : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Ioi 0) :=
    integrableOn_exp_neg_Ioi 0
  have hscale : IntegrableOn (fun x : ℝ => Real.exp (-(s * x))) (Ioi 0) := by
    exact (integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ => Real.exp (-u)) 0 hs).mpr (by simpa using hbase)
  apply MeasureTheory.Integrable.mono hscale
  · have hlinear : Continuous (fun x : ℝ => -s * x) :=
      continuous_const.mul continuous_id
    have hcont : Continuous (fun x : ℝ =>
        Real.exp (-s * x - suzukiEin x)) :=
      Real.continuous_exp.comp (hlinear.sub continuous_suzukiEin)
    exact hcont.aestronglyMeasurable.restrict
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have hEin := suzukiEin_nonneg (le_of_lt hx)
    linarith

theorem hasDerivAt_mul_exp_neg_suzukiEin
    (x : ℝ) :
    HasDerivAt (fun y : ℝ => y * Real.exp (-suzukiEin y))
      (Real.exp (-x - suzukiEin x)) x := by
  have hEin := hasDerivAt_suzukiEin (x := x)
  have hneg : HasDerivAt (fun y : ℝ => Real.exp (-suzukiEin y))
      (Real.exp (-suzukiEin x) * -suzukiEinKernel x) x := by
    simpa only [Pi.neg_apply] using hEin.neg.exp
  have hid : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
  have hprod := hid.mul hneg
  have heq :
      1 * Real.exp (-suzukiEin x) +
          x * (Real.exp (-suzukiEin x) * -suzukiEinKernel x) =
        Real.exp (-x - suzukiEin x) := by
    rw [show x * (Real.exp (-suzukiEin x) * -suzukiEinKernel x) =
      Real.exp (-suzukiEin x) * -(x * suzukiEinKernel x) by ring,
      mul_suzukiEinKernel_all x]
    rw [show 1 * Real.exp (-suzukiEin x) +
        Real.exp (-suzukiEin x) * -(1 - Real.exp (-x)) =
      Real.exp (-suzukiEin x) * Real.exp (-x) by ring,
      ← Real.exp_add]
    congr 1; ring
  exact hprod.congr_deriv heq

theorem integral_exp_neg_sub_suzukiEin_zero_to (R : ℝ) :
    (∫ x in (0 : ℝ)..R, Real.exp (-x - suzukiEin x)) =
      R * Real.exp (-suzukiEin R) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_mul_exp_neg_suzukiEin x)]
  · simp [suzukiEin]
  · exact (Real.continuous_exp.comp
      ((continuous_neg.sub continuous_suzukiEin))).intervalIntegrable 0 R

def SuzukiEinEulerTailAsymptotic : Prop :=
  Tendsto (fun x : ℝ => x * Real.exp (-suzukiEin x)) atTop
    (nhds (Real.exp (-Real.eulerMascheroniConstant)))

theorem suzukiStandardUpperAdjoint_one_eq_exp_neg_eulerMascheroni
    (htail : SuzukiEinEulerTailAsymptotic) :
    suzukiStandardUpperAdjoint 1 =
      Real.exp (-Real.eulerMascheroniConstant) := by
  let f : ℝ → ℝ := fun x => Real.exp (-x - suzukiEin x)
  have hunion : (⋃ n : ℕ, Ioc (0 : ℝ) (n : ℝ)) = Ioi 0 := by
    ext x
    constructor
    · simp only [mem_iUnion, mem_Ioc, mem_Ioi]
      rintro ⟨n, hx, _⟩
      exact hx
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_gt x
      simp only [mem_iUnion, mem_Ioc]
      exact ⟨n, hx, hn.le⟩
  have hmono : Monotone (fun n : ℕ => Ioc (0 : ℝ) (n : ℝ)) := by
    intro m n hmn x hx
    exact ⟨hx.1, hx.2.trans (by exact_mod_cast hmn)⟩
  have hint : IntegrableOn f (Ioi 0) := by
    simpa [f] using
      (integrableOn_standardUpperAdjoint_integrand (s := (1 : ℝ)) zero_lt_one)
  have hlimIntegral : Tendsto
      (fun n : ℕ => ∫ x in Ioc (0 : ℝ) (n : ℝ), f x)
      atTop (nhds (∫ x in Ioi (0 : ℝ), f x)) := by
    have h := MeasureTheory.tendsto_setIntegral_of_monotone
      (f := f) (s := fun n : ℕ => Ioc (0 : ℝ) (n : ℝ))
      (fun _ => measurableSet_Ioc) hmono
      (by rwa [hunion])
    simpa only [hunion] using h
  have hfinite (n : ℕ) :
      (∫ x in Ioc (0 : ℝ) (n : ℝ), f x) =
        (n : ℝ) * Real.exp (-suzukiEin n) := by
    rw [← intervalIntegral.integral_of_le (Nat.cast_nonneg n)]
    simpa only [f] using integral_exp_neg_sub_suzukiEin_zero_to (n : ℝ)
  have hlimBoundary : Tendsto
      (fun n : ℕ => (n : ℝ) * Real.exp (-suzukiEin n)) atTop
      (nhds (Real.exp (-Real.eulerMascheroniConstant))) :=
    htail.comp tendsto_natCast_atTop_atTop
  have heqIntegral :
      (∫ x in Ioi (0 : ℝ), f x) =
        Real.exp (-Real.eulerMascheroniConstant) := by
    apply tendsto_nhds_unique hlimIntegral
    exact hlimBoundary.congr' (Filter.Eventually.of_forall fun n => (hfinite n).symm)
  simpa [suzukiStandardUpperAdjoint, f] using heqIntegral

end

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiStandardUpperAdjointScaledTail
section

/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nous Research
-/

namespace MathlibNt.SieveTheory

open Filter Topology MeasureTheory Set

noncomputable section

def SuzukiStandardUpperAdjointScaledTail : Prop :=
  Tendsto (fun s : ℝ => s * suzukiStandardUpperAdjoint s) atTop (nhds 1)

theorem suzukiStandardUpperAdjoint_scaledTail :
    SuzukiStandardUpperAdjointScaledTail := by
  change Tendsto (fun s : ℝ => s * suzukiStandardUpperAdjoint s) atTop (nhds 1)
  let F : ℝ → ℝ → ℝ := fun s u => Real.exp (-u - suzukiEin (u / s))
  let bound : ℝ → ℝ := fun u => Real.exp (-u)
  have hbound : Integrable bound (volume.restrict (Ioi (0 : ℝ))) := by
    change IntegrableOn (fun u : ℝ => Real.exp (-u)) (Ioi 0)
    exact integrableOn_exp_neg_Ioi 0
  have hmeas : ∀ᶠ s : ℝ in atTop,
      AEStronglyMeasurable (F s) (volume.restrict (Ioi (0 : ℝ))) := by
    filter_upwards with s
    apply AEStronglyMeasurable.restrict
    dsimp only [F]
    exact (Real.continuous_exp.comp
      (continuous_neg.sub (continuous_suzukiEin.comp
        (continuous_id.div_const s)))).aestronglyMeasurable
  have hdom : ∀ᶠ s : ℝ in atTop, ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)),
      ‖F s u‖ ≤ bound u := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    dsimp only [F, bound]
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have hEin : 0 ≤ suzukiEin (u / s) :=
      suzukiEin_nonneg (div_nonneg (le_of_lt hu) hs.le)
    linarith
  have hpoint : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)),
      Tendsto (fun s : ℝ => F s u) atTop (nhds (bound u)) := by
    filter_upwards with u
    have hdiv : Tendsto (fun s : ℝ => u / s) atTop (nhds 0) :=
      tendsto_id.const_div_atTop u
    have hEin : Tendsto (fun s : ℝ => suzukiEin (u / s)) atTop
        (nhds (suzukiEin 0)) :=
      continuous_suzukiEin.continuousAt.tendsto.comp hdiv
    have hneg_u : Tendsto (fun _ : ℝ => -u) atTop (nhds (-u)) :=
      tendsto_const_nhds
    have hexp := Real.continuous_exp.continuousAt.tendsto.comp (hneg_u.sub hEin)
    change Tendsto (fun s : ℝ => Real.exp (-u - suzukiEin (u / s))) atTop
      (nhds (Real.exp (-u - suzukiEin 0))) at hexp
    simpa only [F, bound, suzukiEin, intervalIntegral.integral_same, sub_zero] using hexp
  have hint : Tendsto (fun s : ℝ => ∫ u : ℝ in Ioi 0, F s u)
      atTop (nhds (∫ u : ℝ in Ioi 0, bound u)) :=
    tendsto_integral_filter_of_dominated_convergence bound hmeas hdom hbound hpoint
  have hchange : ∀ᶠ s : ℝ in atTop,
      s * suzukiStandardUpperAdjoint s = ∫ u : ℝ in Ioi 0, F s u := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have hcomp := integral_comp_mul_left_Ioi (F s) 0 hs
    have hfun : (fun x : ℝ => F s (s * x)) =
        (fun x : ℝ => Real.exp (-s * x - suzukiEin x)) := by
      funext x
      dsimp only [F]
      congr 2
      · ring
      · rw [mul_div_cancel_left₀ x hs.ne']
    rw [hfun] at hcomp
    rw [suzukiStandardUpperAdjoint, hcomp]
    simp only [mul_zero, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  have htail := hint.congr' (Filter.EventuallyEq.symm hchange)
  simpa only [bound, integral_exp_neg_Ioi_zero] using htail

end

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiUpperSourcePairingConservation
section

/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nous Research
-/

namespace MathlibNt.SieveTheory

open Filter Topology MeasureTheory intervalIntegral Set
open scoped Interval

noncomputable section

def SuzukiUpperSourcePIntegralDDE : Prop :=
  ContinuousOn suzukiUpperSourceP (Ici (1 : ℝ)) ∧
    ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      b * suzukiUpperSourceP b - a * suzukiUpperSourceP a =
        ∫ t in a..b, suzukiUpperSourceP (t - 1)

def SuzukiUpperSourcePTail : Prop :=
  Tendsto suzukiUpperSourceP atTop (nhds 2)

def SuzukiStandardUpperAdjointDDE : Prop :=
  ∀ s : ℝ, 2 ≤ s →
    HasDerivAt suzukiStandardUpperAdjoint
      (-suzukiStandardUpperAdjoint (s + 1) / s) s

def SuzukiUpperSourcePairingWindowTail : Prop :=
  Tendsto (fun s : ℝ =>
    ∫ t in (s - 1)..s,
      suzukiStandardUpperAdjoint (t + 1) * suzukiUpperSourceP t)
    atTop (nhds 0)

noncomputable def upperSourcePairingFor (P p : ℝ → ℝ) (s : ℝ) : ℝ :=
  s * p s * P s + ∫ t in (s - 1)..s, p (t + 1) * P t

set_option maxHeartbeats 800000 in

theorem upperSourcePairing_eq_of_integralDDE
    {P p : ℝ → ℝ}
    (hP : ContinuousOn P (Ici (1 : ℝ)))
    (hDDE : ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      b * P b - a * P a = ∫ t in a..b, P (t - 1))
    (hp : ∀ s : ℝ, 2 ≤ s → HasDerivAt p (-p (s + 1) / s) s)
    {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    upperSourcePairingFor P p y = upperSourcePairingFor P p x := by
  let F : ℝ → ℝ := fun s => s * P s
  let g : ℝ → ℝ := fun t => p (t + 1) * P t
  let G : ℝ → ℝ := fun u => ∫ t in (1 : ℝ)..u, g t
  have hP_Icc (a b : ℝ) (ha : 1 ≤ a) : ContinuousOn P (Icc a b) :=
    hP.mono (fun t ht => ha.trans ht.1)
  have hpOn : ContinuousOn p (Ici (2 : ℝ)) := by
    intro s hs
    exact (hp s hs).continuousAt.continuousWithinAt
  have hgOn : ContinuousOn g (Ici (1 : ℝ)) := by
    apply ContinuousOn.mul
    · exact hpOn.comp (continuousOn_id.add continuousOn_const) (by
        intro t ht
        simp only [mem_Ici] at ht ⊢
        linarith)
    · exact hP
  have hF_right (z : ℝ) (hz : 2 ≤ z) :
      HasDerivWithinAt F (P (z - 1)) (Ici z) z := by
    have hshift : ContinuousWithinAt (fun t => P (t - 1)) (Ioi z) z := by
      have hc : ContinuousOn (fun t => P (t - 1)) (Ici z) :=
        hP.comp (continuousOn_id.sub continuousOn_const) (by
          intro t ht
          simp only [mem_Ici] at ht ⊢
          linarith)
      exact (hc z (by simp)).mono Ioi_subset_Ici_self
    have hint : IntervalIntegrable (fun t => P (t - 1)) volume z z := by
      have hc : ContinuousOn (fun t => P (t - 1)) (uIcc z z) := by
        apply hP.comp (continuousOn_id.sub continuousOn_const)
        intro t ht
        simp only [uIcc_self, mem_singleton_iff] at ht
        subst t
        simp only [Pi.sub_apply, id_eq, mem_Ici]
        linarith
      exact hc.intervalIntegrable
    have hInt : HasDerivWithinAt
        (fun u => ∫ t in z..u, P (t - 1)) (P (z - 1)) (Ici z) z :=
      intervalIntegral.integral_hasDerivWithinAt_right hint
        ((hP.comp (continuousOn_id.sub continuousOn_const) (by
          intro t ht
          simp only [mem_Ioi] at ht
          simp only [Pi.sub_apply, id_eq, mem_Ici]
          linarith)).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi z)
        hshift
    have hmodel := (hasDerivWithinAt_const (x := z) (c := F z) (s := Ici z)).add hInt
    rw [zero_add] at hmodel
    apply hmodel.congr
    · intro u hu
      have hd := hDDE z u hz hu
      dsimp only [F]
      change u * P u = z * P z + ∫ t in z..u, P (t - 1)
      rw [← hd]
      ring
    · simp
  have hG_right (z : ℝ) (hz : 1 ≤ z) :
      HasDerivWithinAt G (g z) (Ici z) z := by
    have hgz : ContinuousOn g (Ici z) := hgOn.mono (by
      intro t ht
      simp only [mem_Ici] at ht ⊢
      linarith)
    have hint : IntervalIntegrable g volume 1 z :=
      (hgOn.mono (by
        intro t ht
        rw [uIcc_of_le hz] at ht
        exact ht.1)).intervalIntegrable
    exact intervalIntegral.integral_hasDerivWithinAt_right hint
      ((hgz.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin
        measurableSet_Ioi z)
      ((hgz z (by simp)).mono Ioi_subset_Ici_self)
  have hwindow_eq (s : ℝ) (hs2 : 2 ≤ s) :
      G s - G (s - 1) = ∫ t in (s - 1)..s, g t := by
    dsimp only [G]
    have h1 : IntervalIntegrable g volume 1 (s - 1) :=
      (hgOn.mono (by
        intro t ht
        rw [uIcc_of_le (by linarith [hs2] : (1 : ℝ) ≤ s - 1)] at ht
        exact ht.1)).intervalIntegrable
    have h2 : IntervalIntegrable g volume (s - 1) s :=
      (hgOn.mono (by
        intro t ht
        rw [uIcc_of_le (by linarith : s - 1 ≤ s)] at ht
        exact (show (1 : ℝ) ≤ t by linarith [hs2, ht.1]))).intervalIntegrable
    have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
    linarith
  have hpair_right (z : ℝ) (hz : 2 ≤ z) :
      HasDerivWithinAt (upperSourcePairingFor P p) 0 (Ici z) z := by
    have hpz : HasDerivWithinAt p (-p (z + 1) / z) (Ici z) z :=
      (hp z hz).hasDerivWithinAt
    have hfirst := hpz.mul (hF_right z hz)
    have hGz := hG_right z (by linarith)
    have hshift : HasDerivWithinAt (fun s : ℝ => s - 1) 1 (Ici z) z :=
      (hasDerivAt_id z).sub_const 1 |>.hasDerivWithinAt
    have hgAt : HasDerivWithinAt G (g (z-1)) (Ici (z-1)) (z-1) :=
      hG_right (z-1) (by linarith)
    have hGshift0 := HasDerivWithinAt.comp (h := fun x : ℝ => x - 1)
      (h₂ := G) (s' := Ici (z-1)) z hgAt hshift (by
      intro s hs
      change z ≤ s at hs
      change z - 1 ≤ s - 1
      exact sub_le_sub_right hs 1)
    rw [mul_one] at hGshift0
    change HasDerivWithinAt (fun s => G (s - 1)) (g (z - 1)) (Ici z) z at hGshift0
    have hwindow := hGz.sub hGshift0
    have hwindow' := hwindow.congr
      (fun s hs => (hwindow_eq s (hz.trans hs)).symm) (hwindow_eq z hz).symm
    have hraw := hfirst.add hwindow'
    have hz0 : z ≠ 0 := by linarith
    have hzero :
        (-p (z + 1) / z) * F z + p z * P (z - 1) +
          (g z - g (z - 1)) = 0 := by
      dsimp only [F, g]
      field_simp
      ring
    have hout := hraw.congr_deriv hzero
    apply hout.congr
    · intro s hs
      unfold upperSourcePairingFor
      dsimp only [F, g]
      simp only [Pi.add_apply, Pi.mul_apply]
      ring
    · unfold upperSourcePairingFor
      dsimp only [F, g]
      simp only [Pi.add_apply, Pi.mul_apply]
      ring
  have hpair_cont : ContinuousOn (upperSourcePairingFor P p) (Icc x y) := by
    have hpI : ContinuousOn p (Icc x y) := hpOn.mono (by
      intro s hs
      exact hx.trans hs.1)
    have hPI : ContinuousOn P (Icc x y) := hP_Icc x y (by linarith)
    have hfirst : ContinuousOn (fun s => p s * (s * P s)) (Icc x y) :=
      hpI.mul (continuousOn_id.mul hPI)
    have hGI : ContinuousOn G (Icc (1 : ℝ) y) := by
      have hint : IntervalIntegrable g volume 1 y :=
        (hgOn.mono (by
          intro t ht
          rw [uIcc_of_le (by linarith : (1 : ℝ) ≤ y)] at ht
          exact ht.1)).intervalIntegrable
      simpa only [G, uIcc_of_le (show (1 : ℝ) ≤ y by linarith)] using
        (intervalIntegral.continuousOn_primitive_interval'
          (a := (1 : ℝ)) (b₁ := (1 : ℝ)) (b₂ := y) hint left_mem_uIcc)
    have hGs : ContinuousOn G (Icc x y) := hGI.mono (by
      intro s hs
      exact ⟨by linarith [hx, hs.1], hs.2⟩)
    have hGshift : ContinuousOn (fun s => G (s - 1)) (Icc x y) :=
      hGI.comp (continuousOn_id.sub continuousOn_const) (by
        intro s hs
        exact ⟨by linarith [hx, hs.1], by linarith [hs.2]⟩)
    have hsum := hfirst.add (hGs.sub hGshift)
    apply hsum.congr
    intro s hs
    have hs2 : 2 ≤ s := hx.trans hs.1
    unfold upperSourcePairingFor
    rw [show s * p s * P s = p s * (s * P s) by ring]
    change p s * (s * P s) + (∫ t in (s - 1)..s, g t) =
      p s * (s * P s) + (G s - G (s - 1))
    rw [hwindow_eq s hs2]
  have hconst := constant_of_has_deriv_right_zero hpair_cont (fun z hz =>
    hpair_right z (hx.trans hz.1))
  exact hconst y ⟨hxy, le_rfl⟩

@[simp] theorem upperSourcePairingFor_actual (p : ℝ → ℝ) (s : ℝ) :
    upperSourcePairingFor suzukiUpperSourceP p s =
      suzukiUpperSourcePairing p s := rfl

theorem suzukiUpperSourcePairing_eq_of_productionDDE
    (hP : SuzukiUpperSourcePIntegralDDE)
    (hp : SuzukiStandardUpperAdjointDDE)
    {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    suzukiUpperSourcePairing suzukiStandardUpperAdjoint y =
      suzukiUpperSourcePairing suzukiStandardUpperAdjoint x := by
  rcases hP with ⟨hcont, hDDE⟩
  simpa only [upperSourcePairingFor_actual] using
    upperSourcePairing_eq_of_integralDDE hcont hDDE hp hx hxy

theorem tendsto_suzukiUpperSourcePairing_two
    (hP : SuzukiUpperSourcePTail)
    (hp : SuzukiStandardUpperAdjointScaledTail)
    (hwindow : SuzukiUpperSourcePairingWindowTail) :
    Tendsto (suzukiUpperSourcePairing suzukiStandardUpperAdjoint)
      atTop (nhds 2) := by
  have hfirst : Tendsto (fun s : ℝ =>
      s * suzukiStandardUpperAdjoint s * suzukiUpperSourceP s)
      atTop (nhds 2) := by
    have hmul := hp.mul hP
    simpa only [one_mul] using hmul
  change Tendsto (fun s : ℝ =>
    s * suzukiStandardUpperAdjoint s * suzukiUpperSourceP s +
      ∫ t in (s - 1)..s,
        suzukiStandardUpperAdjoint (t + 1) * suzukiUpperSourceP t)
    atTop (nhds 2)
  simpa only [add_zero] using hfirst.add hwindow

theorem suzukiUpperSourcePairing_eq_two
    (hDDE : SuzukiUpperSourcePIntegralDDE)
    (hpDDE : SuzukiStandardUpperAdjointDDE)
    (hPtail : SuzukiUpperSourcePTail)
    (hptail : SuzukiStandardUpperAdjointScaledTail)
    (hwindow : SuzukiUpperSourcePairingWindowTail)
    {s : ℝ} (hs : 2 ≤ s) :
    suzukiUpperSourcePairing suzukiStandardUpperAdjoint s = 2 := by
  let B := suzukiUpperSourcePairing suzukiStandardUpperAdjoint
  have hlim : Tendsto B atTop (nhds 2) :=
    tendsto_suzukiUpperSourcePairing_two hPtail hptail hwindow
  have hevent : ∀ᶠ x : ℝ in atTop, B x = B 2 := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    exact suzukiUpperSourcePairing_eq_of_productionDDE hDDE hpDDE
      (x := (2 : ℝ)) (y := x) (by norm_num) hx
  have hconst : Tendsto B atTop (nhds (B 2)) :=
    tendsto_const_nhds.congr' (hevent.mono fun _ h => h.symm)
  have hbase : B 2 = 2 := tendsto_nhds_unique hconst hlim
  rw [suzukiUpperSourcePairing_eq_of_productionDDE hDDE hpDDE
    (x := (2 : ℝ)) (y := s) (by norm_num) hs]
  exact hbase

end

end MathlibNt.SieveTheory

end
