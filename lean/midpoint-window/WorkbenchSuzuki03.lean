import WorkbenchSuzuki02
import Mathlib.Analysis.SpecialFunctions.Stirling

/-! Apache-2.0. Selected from the Goldbach workbench at 064e51fa1ca0f23779381a45da25e4ec4f2944fb. See LICENSE-workbench.txt. -/

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiSigmaElevenPrimeSumIdentification
section

open scoped Classical BigOperators
open Finset

namespace MathlibNt.SieveTheory.SwitchingPrinciple
namespace SuzukiLemma144Equation1410

open SuzukiFiniteContinuousLayers

set_option maxHeartbeats 800000 in
theorem sigmaEleven_eq_suzukiLemmaEightSevenPrimeSum
    (S : BoundingSieve) (β σ τ w v : ℝ) (N D znat : ℕ)
    (hw : w = (D : ℝ) ^ (1 / σ))
    (hv : v = (D : ℝ) ^ (1 / τ))
    (hvz : v ≤ (znat : ℝ)) :
    sigmaEleven (suzukiSupportedBelow S znat) S.nu
        (fun p => suzukiVProduct S p) (suzukiVProduct S znat)
        β N D σ τ =
      suzukiVProduct S znat *
        suzukiLemmaEightSevenPrimeSum S (D : ℝ) w v (znat : ℝ)
          (fun t => finiteSourceLayer 1 β (N - 1) (t - 1)) := by
  classical
  have hcarrier :
      sigmaOneCarrier (suzukiSupportedBelow S znat) D σ τ =
        S.prodPrimes.primeFactors.filter
          (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < v) := by
    ext p
    simp only [sigmaOneCarrier, suzukiSupportedBelow, Finset.mem_filter]
    rw [← hw, ← hv]
    constructor
    · rintro ⟨⟨hpS, _hpz⟩, hpw, hpv⟩
      exact ⟨hpS, hpw, hpv⟩
    · rintro ⟨hpS, hpw, hpv⟩
      have hpzR : (p : ℝ) < (znat : ℝ) := hpv.trans_le hvz
      have hpz : p < znat := by exact_mod_cast hpzR
      exact ⟨⟨hpS, hpz⟩, hpw, hpv⟩
  unfold sigmaEleven suzukiLemmaEightSevenPrimeSum
  rw [hcarrier]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  have hp' := Finset.mem_filter.mp hp
  have hpz : (p : ℝ) < (znat : ℝ) := hp'.2.2.trans_le hvz
  have hprod :
      suzukiVProduct S znat * suzukiLocalRatio S (p : ℝ) (znat : ℝ) =
        suzukiVProduct S p := by
    rw [suzukiVProduct_mul_localRatio_eq_sourceDiscreteEuler S hpz]
    unfold sourceDiscreteEuler suzukiVProduct suzukiSupportedBelow
    congr 1
    ext q
    simp
  have hratio :
      suzukiVProduct S p / suzukiVProduct S znat =
        suzukiLocalRatio S (p : ℝ) (znat : ℝ) := by
    apply (div_eq_iff (ne_of_gt (suzukiVProduct_pos S znat))).2
    simpa [mul_comm] using hprod.symm
  have hsuffix :
      (∏ q ∈ S.prodPrimes.primeFactors.filter
          (fun q : ℕ => p ≤ q ∧ (q : ℝ) < (znat : ℝ)),
        (1 - S.nu q)⁻¹) =
        suzukiLocalRatio S (p : ℝ) (znat : ℝ) := by
    unfold suzukiLocalRatio
    congr 2
    ext q
    simp
  simp only
  rw [mul_div_assoc, hratio, hsuffix]
  rfl

end SuzukiLemma144Equation1410
end MathlibNt.SieveTheory.SwitchingPrinciple

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiFiniteSourceLayerLemma86
section

namespace MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers

open Set

noncomputable section

private theorem suzukiParityDomainOne_upperClosed {β : ℝ} {N : ℕ} :
    ∀ {x y : ℝ}, x ∈ suzukiParityDomainOne β N → x ≤ y →
      y ∈ suzukiParityDomainOne β N := by
  intro x y hx hxy
  by_cases hpar : N % 2 = 1
  · simp [suzukiParityDomainOne, KappaOneModel.parityDomain, hpar] at hx ⊢
    exact hx.trans_le hxy
  · have hzero : N % 2 = 0 := by omega
    simp [suzukiParityDomainOne, KappaOneModel.parityDomain, hzero] at hx ⊢
    exact hx.trans hxy

noncomputable def finiteSourceLayerOneClamp
    (β : ℝ) (N : ℕ) (s : ℝ) (t : ℝ) : ℝ :=
  finiteSourceLayer 1 β N (max s t)

@[simp] theorem finiteSourceLayerOneClamp_eq_of_le
    (β : ℝ) (N : ℕ) {s t : ℝ} (hst : s ≤ t) :
    finiteSourceLayerOneClamp β N s t = finiteSourceLayer 1 β N t := by
  simp [finiteSourceLayerOneClamp, max_eq_right hst]

theorem finiteSourceLayerOneClamp_continuous
    {β s : ℝ} (hβ : 1 < β) (N : ℕ)
    (hsdom : s ∈ suzukiParityDomainOne β N) :
    Continuous (finiteSourceLayerOneClamp β N s) := by
  unfold finiteSourceLayerOneClamp
  apply (finiteSourceLayer_continuousOn_parityDomain hβ N).comp_continuous
    (continuous_const.max continuous_id)
  intro t
  exact suzukiParityDomainOne_upperClosed hsdom (le_max_left s t)

end
end MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers

namespace MathlibNt.SieveTheory.SwitchingPrinciple

open MeasureTheory intervalIntegral
open SuzukiFiniteContinuousLayers

end MathlibNt.SieveTheory.SwitchingPrinciple

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma87FiniteSourceRecursion
section

open scoped Classical BigOperators
open MeasureTheory Set

namespace MathlibNt.SieveTheory.SwitchingPrinciple

open SuzukiFiniteContinuousLayers

set_option maxHeartbeats 800000 in
noncomputable def finiteSourceLayerShiftClamp
    (β : ℝ) (M : ℕ) (τ : ℝ) (t : ℝ) : ℝ :=
  finiteSourceLayerOneClamp β M (τ - 1) (t - 1)

set_option maxHeartbeats 800000 in
@[simp] theorem finiteSourceLayerShiftClamp_eq_of_le
    (β : ℝ) (M : ℕ) {τ t : ℝ} (hτt : τ ≤ t) :
    finiteSourceLayerShiftClamp β M τ t = finiteSourceLayer 1 β M (t - 1) := by
  unfold finiteSourceLayerShiftClamp
  rw [finiteSourceLayerOneClamp_eq_of_le β M (by linarith)]

set_option maxHeartbeats 800000 in
private theorem shifted_parityDomain_mono
    {β x y : ℝ} {M : ℕ}
    (hx : x - 1 ∈ suzukiParityDomainOne β M) (hxy : x ≤ y) :
    y - 1 ∈ suzukiParityDomainOne β M := by
  by_cases hpar : M % 2 = 1
  · simp only [suzukiParityDomainOne, KappaOneModel.parityDomain, hpar,
      if_true, Set.mem_Ioi] at hx ⊢
    linarith
  · simp only [suzukiParityDomainOne, KappaOneModel.parityDomain, hpar,
      if_false, Set.mem_Ici] at hx ⊢
    linarith

set_option maxHeartbeats 800000 in
theorem finiteSourceLayerShiftClamp_lemmaEightSeven_conditions
    {β τ σ : ℝ} (hβ : 1 < β) (M : ℕ)
    (hτdom : τ - 1 ∈ suzukiParityDomainOne β M) (_hτσ : τ ≤ σ) :
    Continuous (finiteSourceLayerShiftClamp β M τ) ∧
      (∀ t ∈ Set.Icc τ σ, 0 ≤ finiteSourceLayerShiftClamp β M τ t) ∧
      AntitoneOn (fun t => finiteSourceLayerShiftClamp β M τ t * t)
        (Set.Icc τ σ) := by
  have hcont0 := finiteSourceLayerOneClamp_continuous hβ M hτdom
  have hcont : Continuous (finiteSourceLayerShiftClamp β M τ) := by
    unfold finiteSourceLayerShiftClamp
    exact hcont0.comp (continuous_id.sub continuous_const)
  refine ⟨hcont, ?_, ?_⟩
  · intro t ht
    rw [finiteSourceLayerShiftClamp_eq_of_le β M ht.1]
    exact finiteSourceLayer_nonneg_on_parityDomain hβ M
      (shifted_parityDomain_mono hτdom ht.1)
  · intro x hx y hy hxy
    change finiteSourceLayerShiftClamp β M τ y * y ≤
      finiteSourceLayerShiftClamp β M τ x * x
    rw [finiteSourceLayerShiftClamp_eq_of_le β M hx.1,
      finiteSourceLayerShiftClamp_eq_of_le β M hy.1]
    have hxdom := shifted_parityDomain_mono hτdom hx.1
    have hydom := shifted_parityDomain_mono hτdom hy.1
    have hw := finiteSourceLayer_weighted_antitoneOn_parityDomain hβ M
      hxdom hydom (by linarith : x - 1 ≤ y - 1)
    have hu := finiteSourceLayer_antitoneOn_parityDomain hβ M
      hxdom hydom (by linarith : x - 1 ≤ y - 1)
    nlinarith

set_option maxHeartbeats 800000 in
theorem suzukiLemmaEightSeven_finiteSourceLayer_shift
    {S : BoundingSieve} {D z v w s τ σ K β : ℝ} {N : ℕ}
    (hβ : 1 < β)
    (hτdom : τ - 1 ∈ suzukiParityDomainOne β (N - 1))
    (hτσ : τ ≤ σ)
    (hD : 1 < D) (hz2 : 2 ≤ z) (hv2 : 2 ≤ v) (hw2 : 2 ≤ w)
    (hwv : w ≤ v) (hvz : v ≤ z)
    (hz : z = D ^ (1 / s)) (hv : v = D ^ (1 / τ))
    (hw : w = D ^ (1 / σ))
    (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K) :
    suzukiLemmaEightSevenPrimeSum S D w v z
        (fun t => finiteSourceLayer 1 β (N - 1) (t - 1)) ≤
      (1 / s) * (∫ t in τ..σ, finiteSourceLayer 1 β (N - 1) (t - 1)) +
        (6 * K ^ 2 * finiteSourceLayer 1 β (N - 1) (τ - 1) /
          Real.log w) * (τ / s) := by
  let H : ℝ → ℝ := finiteSourceLayerShiftClamp β (N - 1) τ
  obtain ⟨hcont, hnonneg, hanti⟩ :=
    finiteSourceLayerShiftClamp_lemmaEightSeven_conditions hβ (N - 1) hτdom hτσ
  have h87 := suzukiLemmaEightSevenDimensionOne hD hz2 hv2 hw2 hwv hvz
    hz hv hw hcont hnonneg hanti hK hlocal
  have hτpos : 0 < τ := by
    have hprevpos : 0 < τ - 1 :=
      KappaOneModel.closedDomain_pos hβ
        (KappaOneModel.parityDomain_subset_closedDomain β (N - 1) hτdom)
    linarith
  have hcoord : ∀ x ∈ Set.Icc w v,
      Real.log D / Real.log x ∈ Set.Icc τ σ := by
    intro x hx
    exact SuzukiPowerCoordinates.log_div_log_mem_Icc hD hτpos hτσ hv hw hx
  have hprime : suzukiLemmaEightSevenPrimeSum S D w v z H =
      suzukiLemmaEightSevenPrimeSum S D w v z
        (fun t => finiteSourceLayer 1 β (N - 1) (t - 1)) := by
    unfold suzukiLemmaEightSevenPrimeSum
    apply Finset.sum_congr rfl
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    have ht := hcoord (p : ℝ) ⟨hp'.1, hp'.2.le⟩
    rw [show H (Real.log D / Real.log p) =
        finiteSourceLayer 1 β (N - 1) (Real.log D / Real.log p - 1) by
      exact finiteSourceLayerShiftClamp_eq_of_le β (N - 1) ht.1]
  have hint : (∫ t in τ..σ, H t) =
      ∫ t in τ..σ, finiteSourceLayer 1 β (N - 1) (t - 1) := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hτσ]
    intro t ht
    exact finiteSourceLayerShiftClamp_eq_of_le β (N - 1) ht.1
  rw [hprime, hint,
    finiteSourceLayerShiftClamp_eq_of_le β (N - 1) le_rfl] at h87
  exact h87

set_option maxHeartbeats 800000 in
def finiteSourceRecursionIndices (N : ℕ) : Finset ℕ :=
  (Finset.Icc 2 N).filter (fun n => n % 2 = N % 2)

set_option maxHeartbeats 800000 in
noncomputable def finiteSourceRecursionIntegrand
    (β : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  ∑ n ∈ finiteSourceRecursionIndices N, suzukiLayer 1 β (n - 1) (t - 1)

set_option maxHeartbeats 800000 in
theorem finiteSourceRecursionIntegrand_eq
    (β : ℝ) (N : ℕ) (t : ℝ) :
    finiteSourceRecursionIntegrand β N t =
      finiteSourceLayer 1 β (N - 1) (t - 1) := by
  classical
  unfold finiteSourceRecursionIntegrand finiteSourceRecursionIndices
    finiteSourceLayer
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun m _ => m + 1)
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    constructor
    · omega
    · omega
  · intro a ha b hb hab
    omega
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    refine ⟨n - 1, ?_, ?_⟩
    · constructor <;> omega
    · omega
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    congr 1

set_option maxHeartbeats 800000 in
theorem integral_finiteSourceLayer_shift_eq_recursionIntegrand
    (β : ℝ) (N : ℕ) (τ σ : ℝ) :
    (∫ t in τ..σ, finiteSourceLayer 1 β (N - 1) (t - 1)) =
      ∫ t in τ..σ, finiteSourceRecursionIntegrand β N t := by
  apply intervalIntegral.integral_congr
  intro t _
  exact (finiteSourceRecursionIntegrand_eq β N t).symm

set_option maxHeartbeats 800000 in
theorem suzukiLayerNumerator_eq_sourceRecursion_of_two_le
    (β s : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    suzukiLayerNumerator 1 β n s =
      ∫ t in recursionLower β s n..(β + n),
        suzukiLayer 1 β (n - 1) (t - 1) := by
  exact SuzukiFiniteContinuousLayers.suzukiLayerNumerator_eq_sourceRecursion_of_two_le
    β s hn

set_option maxHeartbeats 800000 in
private theorem one_step
    {β s τ σ : ℝ} {n : ℕ} (hβ : 1 < β) (hn : 2 ≤ n)
    (hsdom : s ∈ KappaOneModel.parityDomain β n)
    (hτdom : τ - 1 ∈ KappaOneModel.parityDomain β (n - 1))
    (hsτ : s ≤ τ) (hτσ : τ ≤ σ) :
    (1 / s) * (∫ t in τ..σ, suzukiLayer 1 β (n - 1) (t - 1)) ≤
      suzukiLayer 1 β n s := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  let f : ℝ → ℝ := fun t => suzukiLayer 1 β (k + 1) (t - 1)
  let a : ℝ := recursionLower β s (k + 2)
  let b : ℝ := β + (k + 2 : ℕ)
  have hspos : 0 < s := KappaOneModel.closedDomain_pos hβ
    (KappaOneModel.parityDomain_subset_closedDomain β (k + 2) hsdom)
  have hpred : k + 2 - 1 = k + 1 := by omega
  rw [hpred] at hτdom
  have hthreshold : β + KappaOneModel.eps (k + 2) ≤ τ := by
    unfold KappaOneModel.parityDomain at hτdom
    by_cases hp : (k + 2) % 2 = 1
    · have hprev : (k + 1) % 2 = 0 := by omega
      simp [hprev] at hτdom
      simp [KappaOneModel.eps, hp]
      linarith
    · have hp0 : (k + 2) % 2 = 0 := by omega
      have hprev : (k + 1) % 2 = 1 := by omega
      simp [hprev] at hτdom
      simp [KappaOneModel.eps, hp0]
      linarith
  have hab : a ≤ b := by
    dsimp [a, b]
    exact (KappaOneModel.lower_mem β s (k + 2)).2
  have hthra : β + KappaOneModel.eps (k + 2) ≤ a := by
    dsimp [a]
    exact (KappaOneModel.lower_mem β s (k + 2)).1
  have haτ : a ≤ τ := by
    dsimp [a]
    calc
      recursionLower β s (k + 2) ≤ max s (β + KappaOneModel.eps (k + 2)) :=
        min_le_left _ _
      _ ≤ τ := max_le hsτ hthreshold
  have hmodelcont : ContinuousOn
      (fun t : ℝ => KappaOneModel.layer β (k + 1) (t - 1))
      (Set.Icc a (max b σ)) := by
    apply (KappaOneModel.regular hβ (k + 1)).continuous.comp
      (continuous_id.sub continuous_const).continuousOn
    intro t ht
    exact KappaOneModel.shifted_mem_previous (hthra.trans ht.1)
  have hfcont : ContinuousOn f (Set.Icc a (max b σ)) := by
    apply hmodelcont.congr
    intro t ht
    exact (KappaOneModel.layer_eq_suzukiLayer β (k + 1) (t - 1)).symm
  have hfnonneg : ∀ t ∈ Set.Icc a (max b σ), 0 ≤ f t := by
    intro t ht
    rw [show f t = KappaOneModel.layer β (k + 1) (t - 1) by
      exact (KappaOneModel.layer_eq_suzukiLayer β (k + 1) (t - 1)).symm]
    exact (KappaOneModel.regular hβ (k + 1)).nonneg _
      (KappaOneModel.shifted_mem_previous (hthra.trans ht.1))
  have hfullint : IntervalIntegrable f MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact hfcont.mono (Set.Icc_subset_Icc_right (le_max_left _ _))
  have hrhs_nonneg : 0 ≤ suzukiLayer 1 β (k + 2) s := by
    rw [← KappaOneModel.layer_eq_suzukiLayer]
    exact KappaOneModel.nonneg_on_parityDomain hβ (k + 2) s hsdom
  by_cases hτb : τ ≤ b
  · have hmain : (∫ t in τ..σ, f t) ≤ ∫ t in a..b, f t := by
      by_cases hσb : σ ≤ b
      · apply intervalIntegral.integral_mono_interval haτ hτσ hσb
        · filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
          apply hfnonneg t
          exact ⟨ht.1.le, ht.2.trans (le_max_left _ _)⟩
        · exact hfullint
      · have hbσ : b ≤ σ := le_of_not_ge hσb
        have hτb_int : IntervalIntegrable f MeasureTheory.volume τ b := by
          apply ContinuousOn.intervalIntegrable
          rw [Set.uIcc_of_le hτb]
          exact hfcont.mono (by
            intro t ht
            exact ⟨haτ.trans ht.1, ht.2.trans (le_max_left _ _)⟩)
        have hbσ_int : IntervalIntegrable f MeasureTheory.volume b σ := by
          apply ContinuousOn.intervalIntegrable
          rw [Set.uIcc_of_le hbσ]
          exact hfcont.mono (by
            intro t ht
            exact ⟨hab.trans ht.1, ht.2.trans (le_max_right _ _)⟩)
        have hsuffix : (∫ t in b..σ, f t) = 0 := by
          calc
            (∫ t in b..σ, f t) = ∫ _t in b..σ, (0 : ℝ) := by
              apply intervalIntegral.integral_congr
              rw [Set.uIcc_of_le hbσ]
              intro t ht
              dsimp [f, b]
              apply suzukiLayer_eq_zero_of_le
              have hcast : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by
                push_cast
                ring
              dsimp [b] at ht
              rw [hcast] at ht
              linarith [ht.1]
            _ = 0 := intervalIntegral.integral_zero
        rw [← intervalIntegral.integral_add_adjacent_intervals hτb_int hbσ_int,
          hsuffix, add_zero]
        apply intervalIntegral.integral_mono_interval haτ hτb le_rfl
        · filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
          apply hfnonneg t
          exact ⟨ht.1.le, ht.2.trans (le_max_left _ _)⟩
        · exact hfullint
    have hraw : (∫ t in τ..σ, f t) ≤ suzukiLayerNumerator 1 β (k + 2) s := by
      calc
        (∫ t in τ..σ, f t) ≤ ∫ t in a..b, f t := hmain
        _ = suzukiLayerNumerator 1 β (k + 2) s := by
          symm
          simpa [a, b, f] using
            suzukiLayerNumerator_eq_sourceRecursion_of_two_le β s (by omega : 2 ≤ k + 2)
    have hscale := mul_le_mul_of_nonneg_left hraw (by positivity : 0 ≤ 1 / s)
    rw [← rpow_mul_suzukiLayer 1 β (k + 2) hspos] at hscale
    simpa [f, one_div, hspos.ne'] using hscale
  · have hbτ : b ≤ τ := le_of_not_ge hτb
    have hzero : (∫ t in τ..σ, f t) = 0 := by
      calc
        (∫ t in τ..σ, f t) = ∫ _t in τ..σ, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          rw [Set.uIcc_of_le hτσ]
          intro t ht
          dsimp [f, b] at hbτ ⊢
          apply suzukiLayer_eq_zero_of_le
          have hcast : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by
            push_cast
            ring
          rw [hcast] at hbτ
          linarith [ht.1]
        _ = 0 := intervalIntegral.integral_zero
    rw [hpred]
    rw [show (∫ t in τ..σ, suzukiLayer 1 β (k + 1) (t - 1)) = 0 by
      simpa [f] using hzero, mul_zero]
    exact hrhs_nonneg

set_option maxHeartbeats 800000 in
theorem parityDomain_upperClosed {β : ℝ} {m : ℕ} :
    ∀ {x y : ℝ}, x ∈ KappaOneModel.parityDomain β m → x ≤ y →
      y ∈ KappaOneModel.parityDomain β m := by
  intro x y hx hxy
  by_cases hpar : m % 2 = 1
  · simp [KappaOneModel.parityDomain, hpar] at hx ⊢
    exact hx.trans_le hxy
  · simp [KappaOneModel.parityDomain, hpar] at hx ⊢
    exact hx.trans hxy

set_option maxHeartbeats 800000 in
theorem Sigma11FiniteLayerMajorization
    {β s τ σ : ℝ} {N : ℕ} (hβ : 1 < β)
    (hsdom : s ∈ KappaOneModel.parityDomain β N)
    (hτdom : τ - 1 ∈ KappaOneModel.parityDomain β (N - 1))
    (hsτ : s ≤ τ) (hτσ : τ ≤ σ) :
    (1 / s) *
        (∫ t in τ..σ, finiteSourceLayer 1 β (N - 1) (t - 1)) ≤
      finiteSourceLayer 1 β N s := by
  classical
  rw [integral_finiteSourceLayer_shift_eq_recursionIntegrand]
  unfold finiteSourceRecursionIntegrand
  have hint : ∀ n ∈ finiteSourceRecursionIndices N,
      IntervalIntegrable (fun t => suzukiLayer 1 β (n - 1) (t - 1))
        MeasureTheory.volume τ σ := by
    intro n hn
    have hn' := Finset.mem_filter.mp hn
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn'.1).1
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn'.1).2
    have hpredpar : (n - 1) % 2 = (N - 1) % 2 := by omega
    have hdom : τ - 1 ∈ KappaOneModel.parityDomain β (n - 1) := by
      simpa [KappaOneModel.parityDomain, hpredpar] using hτdom
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hτσ]
    apply (suzukiLayer_one_continuousOn_parityDomain hβ (n - 1)).comp
      (continuous_id.sub continuous_const).continuousOn
    intro t ht
    have hm := parityDomain_upperClosed hdom (sub_le_sub_right ht.1 1)
    simpa using hm
  rw [intervalIntegral.integral_finsetSum hint, Finset.mul_sum]
  calc
    (∑ n ∈ finiteSourceRecursionIndices N,
        (1 / s) * ∫ t in τ..σ, suzukiLayer 1 β (n - 1) (t - 1)) ≤
        ∑ n ∈ finiteSourceRecursionIndices N, suzukiLayer 1 β n s := by
      apply Finset.sum_le_sum
      intro n hn
      have hn' := Finset.mem_filter.mp hn
      have hnmem := Finset.mem_Icc.mp hn'.1
      have hnpar : n % 2 = N % 2 := hn'.2
      have hpredpar : (n - 1) % 2 = (N - 1) % 2 := by omega
      apply one_step hβ hnmem.1
      · simpa [KappaOneModel.parityDomain, hnpar] using hsdom
      · simpa [KappaOneModel.parityDomain, hpredpar] using hτdom
      · exact hsτ
      · exact hτσ
    _ ≤ finiteSourceLayer 1 β N s := by
      unfold finiteSourceRecursionIndices finiteSourceLayer
      rw [← Finset.sum_filter]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
        exact ⟨⟨by omega, hn.1.2⟩, hn.2⟩
      · intro n hn hnnot
        have hn' := Finset.mem_filter.mp hn
        have hndom : s ∈ KappaOneModel.parityDomain β n := by
          simpa [KappaOneModel.parityDomain, hn'.2] using hsdom
        rw [← KappaOneModel.layer_eq_suzukiLayer]
        exact KappaOneModel.nonneg_on_parityDomain hβ n s hndom

end MathlibNt.SieveTheory.SwitchingPrinciple

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiSigma11Sigma12MiddleRange
section

open scoped Classical BigOperators
open MeasureTheory Set

namespace MathlibNt.SieveTheory.SwitchingPrinciple
namespace SuzukiLemma144KappaOne

open SuzukiFiniteContinuousLayers

set_option maxHeartbeats 800000 in
theorem sigma11_finiteSourceLayer_lemma8_7
    {S : BoundingSieve} {D z v w s τ σ K β : ℝ} {N : ℕ}
    (hβ : 1 < β)
    (hτdom : τ - 1 ∈ KappaOneModel.parityDomain β (N - 1))
    (hτσ : τ ≤ σ)
    (hD : 1 < D) (hz2 : 2 ≤ z) (hv2 : 2 ≤ v) (hw2 : 2 ≤ w)
    (hwv : w ≤ v) (hvz : v ≤ z)
    (hz : z = D ^ (1 / s)) (hv : v = D ^ (1 / τ))
    (hw : w = D ^ (1 / σ))
    (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K) :
    suzukiLemmaEightSevenPrimeSum S D w v z
        (fun t => finiteSourceLayer 1 β (N - 1) (t - 1)) ≤
      (1 / s) * (∫ t in τ..σ, finiteSourceLayer 1 β (N - 1) (t - 1)) +
        (6 * K ^ 2 * finiteSourceLayer 1 β (N - 1) (τ - 1) /
          Real.log w) * (τ / s) := by
  exact suzukiLemmaEightSeven_finiteSourceLayer_shift
    hβ hτdom hτσ hD hz2 hv2 hw2 hwv hvz hz hv hw hK hlocal

set_option maxHeartbeats 800000 in
theorem suzukiLemmaEightSevenPrimeSum_mono_on_middle
    (S : BoundingSieve) (D w v z : ℝ) (F G : ℝ → ℝ)
    (hFG : ∀ p ∈ S.prodPrimes.primeFactors,
      w ≤ (p : ℝ) → (p : ℝ) < v →
      F (Real.log D / Real.log p) ≤ G (Real.log D / Real.log p)) :
    suzukiLemmaEightSevenPrimeSum S D w v z F ≤
      suzukiLemmaEightSevenPrimeSum S D w v z G := by
  classical
  unfold suzukiLemmaEightSevenPrimeSum
  apply Finset.sum_le_sum
  intro p hp
  have hp' := Finset.mem_filter.mp hp
  have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp'.1
  have hpdiv : p ∣ S.prodPrimes := (Nat.mem_primeFactors.mp hp'.1).2.1
  have hnu : 0 ≤ S.nu p := (S.nu_pos_of_prime p hpprime hpdiv).le
  have hsuffix : 0 ≤ ∏ q ∈ S.prodPrimes.primeFactors.filter
      (fun q : ℕ => p ≤ q ∧ (q : ℝ) < z), (1 - S.nu q)⁻¹ := by
    apply Finset.prod_nonneg
    intro q hq
    have hq' := Finset.mem_filter.mp hq
    have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hq'.1
    have hqdiv : q ∣ S.prodPrimes := (Nat.mem_primeFactors.mp hq'.1).2.1
    exact inv_nonneg.mpr
      (sub_nonneg.mpr (S.nu_lt_one_of_prime q hqprime hqdiv).le)
  exact mul_le_mul_of_nonneg_left
    (hFG p hp'.1 hp'.2.1 hp'.2.2) (mul_nonneg hnu hsuffix)

set_option maxHeartbeats 800000 in
theorem sigma11_middle_le_finiteSourceLayer_add_endpoint
    {S : BoundingSieve} {D z v w s τ σ K β : ℝ} {N : ℕ}
    (hβ : 1 < β)
    (hsdom : s ∈ KappaOneModel.parityDomain β N)
    (hτdom : τ - 1 ∈ KappaOneModel.parityDomain β (N - 1))
    (hsτ : s ≤ τ) (hτσ : τ ≤ σ)
    (hD : 1 < D) (hz2 : 2 ≤ z) (hv2 : 2 ≤ v) (hw2 : 2 ≤ w)
    (hwv : w ≤ v) (hvz : v ≤ z)
    (hz : z = D ^ (1 / s)) (hv : v = D ^ (1 / τ))
    (hw : w = D ^ (1 / σ))
    (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K) :
    suzukiLemmaEightSevenPrimeSum S D w v z
        (fun t => finiteSourceLayer 1 β (N - 1) (t - 1)) ≤
      finiteSourceLayer 1 β N s +
        (6 * K ^ 2 * finiteSourceLayer 1 β (N - 1) (τ - 1) /
          Real.log w) * (τ / s) := by
  have h87 := sigma11_finiteSourceLayer_lemma8_7
    hβ hτdom hτσ hD hz2 hv2 hw2 hwv hvz hz hv hw hK hlocal
  exact h87.trans (add_le_add
    (Sigma11FiniteLayerMajorization hβ hsdom hτdom hsτ hτσ) le_rfl)

end SuzukiLemma144KappaOne
end MathlibNt.SieveTheory.SwitchingPrinciple

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiSigmaTwelveGlobalScaling
section

open scoped Classical BigOperators
open Finset MeasureTheory Set

namespace MathlibNt.SieveTheory.SwitchingPrinciple
namespace SuzukiLemma144KappaOne

open SuzukiLemma144Equation1410

set_option maxHeartbeats 800000 in
theorem suzukiVProduct_div_eq_suffix
    (S : BoundingSieve) {p : ℕ} {z : ℝ} (hpz : (p : ℝ) < z) :
    suzukiVProduct S (p : ℝ) / suzukiVProduct S z =
      ∏ q ∈ S.prodPrimes.primeFactors.filter
        (fun q : ℕ => p ≤ q ∧ (q : ℝ) < z), (1 - S.nu q)⁻¹ := by
  classical
  let B := S.prodPrimes.primeFactors.filter (fun q : ℕ => (q : ℝ) < z)
  let A := S.prodPrimes.primeFactors.filter (fun q : ℕ => (q : ℝ) < (p : ℝ))
  let C := S.prodPrimes.primeFactors.filter
    (fun q : ℕ => p ≤ q ∧ (q : ℝ) < z)
  have hA : B.filter (fun q : ℕ => (q : ℝ) < (p : ℝ)) = A := by
    ext q
    simp only [B, A, Finset.mem_filter]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · rintro ⟨hq, hqp⟩
      exact ⟨⟨hq, hqp.trans hpz⟩, hqp⟩
  have hC : B.filter (fun q : ℕ => ¬ (q : ℝ) < (p : ℝ)) = C := by
    ext q
    simp only [B, C, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hq, hqz⟩, hnqp⟩
      exact ⟨hq, (by exact_mod_cast (le_of_not_gt hnqp) : p ≤ q), hqz⟩
    · rintro ⟨hq, hpq, hqz⟩
      exact ⟨⟨hq, hqz⟩, not_lt_of_ge (by exact_mod_cast hpq : (p : ℝ) ≤ (q : ℝ))⟩
  have hpartition :
      (∏ q ∈ B, (1 - S.nu q)) =
        (∏ q ∈ A, (1 - S.nu q)) * (∏ q ∈ C, (1 - S.nu q)) := by
    rw [← hA, ← hC]
    exact (Finset.prod_filter_mul_prod_filter_not B (fun q : ℕ => (q : ℝ) < (p : ℝ))
      (fun q => 1 - S.nu q)).symm
  have hAne : (∏ q ∈ A, (1 - S.nu q)) ≠ 0 :=
    (suzukiVProduct_pos S (p : ℝ)).ne'
  unfold suzukiVProduct
  change (∏ q ∈ A, (1 - S.nu q)) / (∏ q ∈ B, (1 - S.nu q)) =
    ∏ q ∈ C, (1 - S.nu q)⁻¹
  rw [Finset.prod_inv_distrib, hpartition, div_mul_eq_div_div, div_self hAne, one_div]

set_option maxHeartbeats 800000 in
theorem naturalCeil_inherited_error_le_claim14_13
    (H : Section13HatLayers) {N D p : ℕ} {d Δ : ℝ}
    (hp : 2 ≤ p) (hDp : 2 * p ≤ D) (hΔ : 0 ≤ Δ)
    (hT : 0 ≤ H.T (ErrorSign.ofDepth (N - 1)) (inheritedCoordinate D p))
    (h1413 : Claim14_13PointwisePremise H N (D : ℝ) d Δ
      (Real.log (D : ℝ) / Real.log (p : ℝ)) ((D : ℝ) / (p : ℝ))) :
    errorEnvelope H (N - 1) ((D ⌈/⌉ p : ℕ) : ℝ) d
          (inheritedCoordinate D p) *
        (Real.log ((D ⌈/⌉ p : ℕ) : ℝ)) ^ (-Δ) ≤
      (Real.log (D : ℝ)) ^ (-Δ) *
        qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ
          (Real.log (D : ℝ) / Real.log (p : ℝ)) := by
  have hpR : (0 : ℝ) < (p : ℝ) := by positivity
  have hdiv2 : (2 : ℝ) ≤ (D : ℝ) / (p : ℝ) := by
    rw [le_div_iff₀ hpR]
    exact_mod_cast hDp
  have hceilLower : (D : ℝ) / (p : ℝ) ≤ ((D ⌈/⌉ p : ℕ) : ℝ) := by
    rw [div_le_iff₀ hpR]
    exact_mod_cast (ceilDiv_mul_bounds (D := D) (p := p) (by omega : 0 < p)).1
  have hlogdiv : 0 ≤ Real.log ((D : ℝ) / (p : ℝ)) :=
    (Real.log_pos (lt_of_lt_of_le (by norm_num) hdiv2)).le
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by
    exact_mod_cast (show 1 < p by omega))
  have hinherited_nonneg : 0 ≤ inheritedCoordinate D p := by
    rw [inheritedCoordinate_eq_log_div D p (by omega) hp]
    exact div_nonneg hlogdiv hlogp.le
  have hcutoff := errorEnvelope_antitone_cutoff H (N - 1) (d := d)
    (lt_of_lt_of_le (by norm_num) hdiv2) hceilLower hinherited_nonneg hT
  have hceil2 : (2 : ℝ) ≤ ((D ⌈/⌉ p : ℕ) : ℝ) := hdiv2.trans hceilLower
  have herror_nonneg := errorEnvelope_nonneg H (N - 1) (d := d)
    (lt_of_lt_of_le (by norm_num) hceil2) hinherited_nonneg hT
  have hdivFactor : 0 ≤ (Real.log ((D : ℝ) / (p : ℝ))) ^ (-Δ) :=
    Real.rpow_nonneg hlogdiv _
  have hfactor := ceilDiv_log_rpow_neg_le_div_log_rpow_neg hp hDp hΔ
  have hsourceCoord :
      Real.log (D : ℝ) / Real.log (p : ℝ) - 1 = inheritedCoordinate D p := rfl
  calc
    errorEnvelope H (N - 1) ((D ⌈/⌉ p : ℕ) : ℝ) d
          (inheritedCoordinate D p) *
        (Real.log ((D ⌈/⌉ p : ℕ) : ℝ)) ^ (-Δ) ≤
      errorEnvelope H (N - 1) ((D ⌈/⌉ p : ℕ) : ℝ) d
          (inheritedCoordinate D p) *
        (Real.log ((D : ℝ) / (p : ℝ))) ^ (-Δ) :=
      mul_le_mul_of_nonneg_left hfactor herror_nonneg
    _ ≤ errorEnvelope H (N - 1) ((D : ℝ) / (p : ℝ)) d
          (inheritedCoordinate D p) *
        (Real.log ((D : ℝ) / (p : ℝ))) ^ (-Δ) :=
      mul_le_mul_of_nonneg_right hcutoff hdivFactor
    _ ≤ (Real.log (D : ℝ)) ^ (-Δ) *
        qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ
          (Real.log (D : ℝ) / Real.log (p : ℝ)) := by
      rw [← hsourceCoord]
      exact h1413

end SuzukiLemma144KappaOne
end MathlibNt.SieveTheory.SwitchingPrinciple

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiSigmaTwelveCarrierEquality
section

open scoped Classical BigOperators
open Finset

namespace MathlibNt.SieveTheory.SwitchingPrinciple
namespace SuzukiLemma144Equation1410

theorem sigmaOneCarrier_filter_lt_eq
    (support : Finset ℕ) {D z : ℕ} {σ τ : ℝ}
    (hvz : (D : ℝ) ^ (1 / τ) ≤ (z : ℝ)) :
    sigmaOneCarrier (support.filter fun p => p < z) D σ τ =
      sigmaOneCarrier support D σ τ := by
  ext p
  simp only [sigmaOneCarrier, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hp, _⟩, hlow, hupp⟩
    exact ⟨hp, hlow, hupp⟩
  · rintro ⟨hp, hlow, hupp⟩
    refine ⟨⟨hp, ?_⟩, hlow, hupp⟩
    exact_mod_cast hupp.trans_le hvz

theorem sigmaTwelve_filter_lt_eq
    (support : Finset ℕ) (omega V : ℕ → ℝ) (E : ℕ → ℕ → ℝ → ℝ)
    (Vz C K Δ : ℝ) (N D z : ℕ) (σ τ : ℝ)
    (hvz : (D : ℝ) ^ (1 / τ) ≤ (z : ℝ)) :
    sigmaTwelve (support.filter fun p => p < z) omega V E
        Vz C K Δ N D σ τ =
      sigmaTwelve support omega V E Vz C K Δ N D σ τ := by
  unfold sigmaTwelve
  rw [sigmaOneCarrier_filter_lt_eq support hvz]

theorem sigmaTwelve_supportedBelow_eq_full
    (S : BoundingSieve) (V : ℕ → ℝ) (E : ℕ → ℕ → ℝ → ℝ)
    (Vz C K Δ : ℝ) (N D z : ℕ) (σ τ : ℝ)
    (hvz : (D : ℝ) ^ (1 / τ) ≤ (z : ℝ)) :
    sigmaTwelve (S.prodPrimes.primeFactors.filter fun p => p < z)
        S.nu V E Vz C K Δ N D σ τ =
      sigmaTwelve S.prodPrimes.primeFactors S.nu V E
        Vz C K Δ N D σ τ :=
  sigmaTwelve_filter_lt_eq S.prodPrimes.primeFactors S.nu V E
    Vz C K Δ N D z σ τ hvz

end SuzukiLemma144Equation1410
end MathlibNt.SieveTheory.SwitchingPrinciple

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiCaseIIEndpointFromCaseI
section

open scoped Classical BigOperators
open Finset MeasureTheory Set

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 800000 in
theorem caseITau_eq_beta_add_one_of_log_threshold
    {β D : ℝ} (hβ : 1 < β) (hD : 1 < D)
    (hDlarge : β * Real.log 2 ≤ (β - 1) * Real.log D) :
    caseITau D (β + 1) = β + 1 :=
  caseITau_eq_s_of_log_threshold hβ (by linarith) hD hDlarge

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiRoundedCaseIEndpoint
section

open scoped Classical BigOperators Interval
open Finset MeasureTheory Set

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1200000 in
theorem nat_lt_of_eq_ceil_iff {x : ℝ} {z p : ℕ} (hz : z = ⌈x⌉₊) :
    p < z ↔ (p : ℝ) < x := by
  rw [hz, Nat.lt_ceil]

set_option maxHeartbeats 1200000 in
theorem suzukiVProduct_natCeil_eq
    (S : BoundingSieve) {x : ℝ} {z : ℕ} (hz : z = ⌈x⌉₊) :
    suzukiVProduct S (z : ℝ) = suzukiVProduct S x := by
  exact SwitchingPrinciple.suzukiVProduct_natCeil_eq S hz

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiNatCeilPowerCarrier
section

open scoped Classical BigOperators
open Finset

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple

noncomputable def suzukiSupportedBelowPowerReal
    (S : BoundingSieve) (x : ℝ) : Finset ℕ :=
  S.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < x)

noncomputable def suzukiSourceOuterCarrierPowerReal
    (n D : ℕ) (x : ℝ) (P : Finset ℕ) : Finset ℕ :=
  (P.filter (fun p : ℕ => (p : ℝ) < x)).filter fun p =>
    D ≤ p ^ (n + 2) ∧ (Odd n → p ^ 3 < D)

theorem nat_lt_natCeil_iff_lt_real
    {x : ℝ} {z p : ℕ} (_hx : 0 < x) (hz : z = ⌈x⌉₊) :
    p < z ↔ (p : ℝ) < x := by
  rw [hz, Nat.lt_ceil]

theorem suzukiSupportedBelow_natCeil_eq_powerReal
    (S : BoundingSieve) {x : ℝ} {z : ℕ} (hx : 0 < x)
    (hz : z = ⌈x⌉₊) :
    suzukiSupportedBelow S z = suzukiSupportedBelowPowerReal S x := by
  ext p
  simp only [suzukiSupportedBelow, suzukiSupportedBelowPowerReal, mem_filter]
  rw [nat_lt_natCeil_iff_lt_real hx hz]

theorem suzukiSupportedBelow_filter_natCeil_eq_powerReal
    (S : BoundingSieve) (P : ℕ → Prop) [DecidablePred P]
    {x : ℝ} {z : ℕ} (hx : 0 < x) (hz : z = ⌈x⌉₊) :
    (suzukiSupportedBelow S z).filter P =
      (suzukiSupportedBelowPowerReal S x).filter P := by
  rw [suzukiSupportedBelow_natCeil_eq_powerReal S hx hz]

theorem suzukiSourceBaseCarrier_natCeil_eq_powerReal
    (S : BoundingSieve) (D : ℕ) {x : ℝ} {z : ℕ}
    (hx : 0 < x) (hz : z = ⌈x⌉₊) :
    (suzukiSupportedBelow S z).filter (fun p => D ≤ p ^ 3) =
      (suzukiSupportedBelowPowerReal S x).filter (fun p => D ≤ p ^ 3) := by
  exact suzukiSupportedBelow_filter_natCeil_eq_powerReal S _ hx hz

theorem suzukiSourceOuterCarrier_natCeil_eq_powerReal
    (n D : ℕ) (P : Finset ℕ) {x : ℝ} {z : ℕ}
    (hx : 0 < x) (hz : z = ⌈x⌉₊) :
    suzukiSourceOuterCarrier n D z P =
      suzukiSourceOuterCarrierPowerReal n D x P := by
  ext p
  simp only [suzukiSourceOuterCarrier, suzukiSourceOuterCarrierPowerReal,
    mem_filter]
  rw [nat_lt_natCeil_iff_lt_real hx hz]

theorem suzukiSourceV_succ_natCeil_eq_powerReal
    (S : BoundingSieve) {n D z : ℕ} {x : ℝ}
    (hn : 0 < n) (hx : 0 < x) (hz : z = ⌈x⌉₊) :
    suzukiSourceV S (n + 1) D z =
      ∑ p ∈ suzukiSourceOuterCarrierPowerReal
          (n + 1) D x S.prodPrimes.primeFactors,
        S.nu p * suzukiSourceV S n (D ⌈/⌉ p) p := by
  rw [suzukiSourceV_succ_of_pos S hn]
  rw [suzukiSourceOuterCarrier_natCeil_eq_powerReal _ _ _ hx hz]

theorem suzukiVProduct_natCeil_eq_power
    (S : BoundingSieve) {x : ℝ} {z : ℕ} (hx : 0 < x)
    (hz : z = ⌈x⌉₊) :
    suzukiVProduct S (z : ℝ) = suzukiVProduct S x := by
  classical
  unfold suzukiVProduct
  congr 1
  ext p
  simp only [mem_filter]
  rw [Nat.cast_lt, nat_lt_natCeil_iff_lt_real hx hz]

theorem suzukiSuffixCarrier_natCeil_eq_power
    (S : BoundingSieve) (p : ℕ) {x : ℝ} {z : ℕ}
    (hx : 0 < x) (hz : z = ⌈x⌉₊) :
    S.prodPrimes.primeFactors.filter
        (fun q : ℕ => p ≤ q ∧ (q : ℝ) < (z : ℝ)) =
      S.prodPrimes.primeFactors.filter
        (fun q : ℕ => p ≤ q ∧ (q : ℝ) < x) := by
  ext q
  simp only [mem_filter]
  rw [Nat.cast_lt, nat_lt_natCeil_iff_lt_real hx hz]

theorem natCast_rpow_one_div_pos {D : ℕ} (hD : 0 < D) (s : ℝ) :
    0 < (D : ℝ) ^ (1 / s) := by
  exact Real.rpow_pos_of_pos (by exact_mod_cast hD) _

theorem suzukiSourceV_succ_natCeil_rpow_eq
    (S : BoundingSieve) {n D z : ℕ} {s : ℝ}
    (hn : 0 < n) (hD : 0 < D)
    (hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊) :
    suzukiSourceV S (n + 1) D z =
      ∑ p ∈ suzukiSourceOuterCarrierPowerReal
          (n + 1) D ((D : ℝ) ^ (1 / s)) S.prodPrimes.primeFactors,
        S.nu p * suzukiSourceV S n (D ⌈/⌉ p) p :=
  suzukiSourceV_succ_natCeil_eq_powerReal S hn
    (natCast_rpow_one_div_pos hD s) hz

theorem rpow_one_div_mono_of_le
    {D s t : ℝ} (hD : 1 ≤ D) (hs : 0 < s) (hst : s ≤ t) :
    D ^ (1 / t) ≤ D ^ (1 / s) := by
  apply Real.rpow_le_rpow_of_exponent_le hD
  exact one_div_le_one_div_of_le hs hst

theorem natCeil_rpow_one_div_mono_of_le
    {D s t : ℝ} (hD : 1 ≤ D) (hs : 0 < s) (hst : s ≤ t) :
    ⌈D ^ (1 / t)⌉₊ ≤ ⌈D ^ (1 / s)⌉₊ :=
  Nat.ceil_mono (rpow_one_div_mono_of_le hD hs hst)

theorem natCeil_cuberoot_le_natCeil_power
    {D s : ℝ} (hD : 1 ≤ D) (hs : 0 < s) (hs3 : s ≤ 3) :
    ⌈D ^ (1 / 3 : ℝ)⌉₊ ≤ ⌈D ^ (1 / s)⌉₊ := by
  exact natCeil_rpow_one_div_mono_of_le hD hs hs3

theorem caseII_hyz_of_natCeil_powerCutoffs
    {D : ℕ} {s : ℝ} {y z : ℕ} (hD : 1 ≤ D)
    (hs : 0 < s) (hs3 : s ≤ 3)
    (hy : y = ⌈(D : ℝ) ^ (1 / 3 : ℝ)⌉₊)
    (hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊) :
    y ≤ z := by
  rw [hy, hz]
  apply natCeil_cuberoot_le_natCeil_power
  · exact_mod_cast hD
  · exact hs
  · exact hs3

theorem supported_cube_lt_of_eq_natCeil_cuberoot
    (S : BoundingSieve) {D y : ℕ} (hD : 0 < D)
    (hy : y = ⌈(D : ℝ) ^ (1 / 3 : ℝ)⌉₊) :
    ∀ p ∈ suzukiSupportedBelow S y, p ^ 3 < D := by
  intro p hp
  have hpP : p ∈ S.prodPrimes.primeFactors := (mem_filter.mp hp).1
  have hp0 : 0 < p := (Nat.prime_of_mem_primeFactors hpP).pos
  have hroot0 : 0 < (D : ℝ) ^ (1 / 3 : ℝ) := by positivity
  have hplt : (p : ℝ) < (D : ℝ) ^ (1 / 3 : ℝ) :=
    (nat_lt_natCeil_iff_lt_real hroot0 hy).1 (mem_filter.mp hp).2
  have hr := Real.lt_rpow_inv_iff_of_pos
    (x := (p : ℝ)) (y := (D : ℝ)) (z := (3 : ℝ))
    (by positivity) (by positivity) (by norm_num)
  norm_num [one_div] at hr
  have hcubeR : (p : ℝ) ^ (3 : ℕ) < (D : ℝ) := hr.mp hplt
  exact_mod_cast hcubeR

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144ActualRecurrenceStrictCeil
section

open scoped Classical BigOperators
open Finset

namespace MathlibNt.SieveTheory

open SwitchingPrinciple

theorem suzukiSourceV_one_eq_zero_of_cube_lt_below
    (S : BoundingSieve) {D z : ℕ}
    (hCube : ∀ p < z, p ^ 3 < D) :
    suzukiSourceV S 1 D z = 0 := by
  rw [suzukiSourceV_one]
  apply Finset.sum_eq_zero
  intro p hp
  simp only [Finset.mem_filter] at hp
  rcases hp with ⟨hpSupport, hDp⟩
  have hpz : p < z := (Finset.mem_filter.mp hpSupport).2
  exact (not_lt_of_ge hDp (hCube p hpz)).elim

theorem suzukiSourceV_succ_eq_unrestricted_strict
    (S : BoundingSieve) {n D z : ℕ} (hn : 0 < n)
    (hOddCarrier : Odd (n + 1) → ∀ p < z, p ^ 3 < D) :
    suzukiSourceV S (n + 1) D z =
      ∑ p ∈ suzukiSupportedBelow S z,
        S.nu p * suzukiSourceV S n (D ⌈/⌉ p) p := by
  rw [suzukiSourceV_succ_of_pos S hn]
  apply Finset.sum_subset
  · intro p hp
    simp only [suzukiSourceOuterCarrier, Finset.mem_filter] at hp
    simpa [suzukiSupportedBelow] using hp.1
  · intro p hpSupport hpNotCarrier
    have hpSupport' :
        (p ∈ S.prodPrimes.primeFactors) ∧ p < z := by
      simpa [suzukiSupportedBelow] using hpSupport
    have hpz : p < z := hpSupport'.2
    have hpPrime : Nat.Prime p := by
      apply Nat.prime_of_mem_primeFactors
      exact hpSupport'.1
    have hp0 : 0 < p := hpPrime.pos
    have hUpper : Odd (n + 1) → p ^ 3 < D := by
      intro hodd
      exact hOddCarrier hodd p hpz
    have hLowerFails : ¬ D ≤ p ^ ((n + 1) + 2) := by
      intro hLower
      apply hpNotCarrier
      simp only [suzukiSourceOuterCarrier, Finset.mem_filter]
      exact ⟨⟨hpSupport'.1, hpz⟩, hLower, hUpper⟩
    have hpowD : p ^ (n + 3) < D := by
      have h := Nat.lt_of_not_ge hLowerFails
      convert h using 1
    have hDceil : D ≤ p * (D ⌈/⌉ p) :=
      (ceilDiv_le_iff_le_mul hp0).1 le_rfl
    have hpowCeil : p ^ (n + 2) ≤ D ⌈/⌉ p := by
      by_contra h
      have hlt : D ⌈/⌉ p < p ^ (n + 2) := Nat.lt_of_not_ge h
      have hmul : p * (D ⌈/⌉ p) < p * p ^ (n + 2) :=
        (Nat.mul_lt_mul_left hp0).2 hlt
      have hpowsucc : p * p ^ (n + 2) = p ^ (n + 3) := by
        calc
          p * p ^ (n + 2) = p ^ (n + 2) * p := Nat.mul_comm _ _
          _ = p ^ ((n + 2) + 1) := (pow_succ _ _).symm
          _ = p ^ (n + 3) := by congr 1
      rw [hpowsucc] at hmul
      omega
    rw [suzukiSourceV_eq_zero_of_pow_le_allDepth S n (D ⌈/⌉ p) p hpowCeil, mul_zero]

theorem suzukiActualT_caseI_recurrence_strict
    (S : BoundingSieve) {N D z : ℕ} (hN : 2 ≤ N)
    (hOddCarrier : Odd N → ∀ p < z, p ^ 3 < D) :
    suzukiActualT S N D z =
      ∑ p ∈ suzukiSupportedBelow S z,
        S.nu p * suzukiActualT S (N - 1) (D ⌈/⌉ p) p := by
  induction N using Nat.twoStepInduction with
  | zero => omega
  | one => omega
  | more n ih ih1 =>
      cases n with
      | zero =>
          have hv := suzukiSourceV_succ_eq_unrestricted_strict
            (S := S) (n := 1) (D := D) (z := z) (by omega)
            (by simp)
          simpa [suzukiActualT] using hv
      | succ n =>
          cases n with
          | zero =>
              have hCube : ∀ p < z, p ^ 3 < D :=
                hOddCarrier (by norm_num)
              have hv1 := suzukiSourceV_one_eq_zero_of_cube_lt_below S hCube
              have hv3 := suzukiSourceV_succ_eq_unrestricted_strict
                (S := S) (n := 2) (D := D) (z := z) (by omega)
                (by intro _; exact hCube)
              simpa [suzukiActualT, hv1] using hv3
          | succ k =>
              have hOddSmall : Odd (k + 2) → ∀ p < z, p ^ 3 < D := by
                intro hk
                apply hOddCarrier
                have hk' : Odd ((k + 2) + 2) :=
                  hk.add_even (by norm_num : Even (2 : ℕ))
                convert hk' using 1
              have hrecSmall := ih (by omega : 2 ≤ k + 2) hOddSmall
              have hv := suzukiSourceV_succ_eq_unrestricted_strict
                (S := S) (n := k + 3) (D := D) (z := z) (by omega)
                (by
                  intro hk
                  apply hOddCarrier
                  convert hk using 1)
              rw [suzukiActualT_add_two, hv, hrecSmall]
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl
              intro p hp
              change S.nu p * suzukiSourceV S (k + 3) (D ⌈/⌉ p) p +
                  S.nu p * suzukiActualT S (k + 1) (D ⌈/⌉ p) p =
                S.nu p * suzukiActualT S (k + 3) (D ⌈/⌉ p) p
              rw [show k + 3 = (k + 1) + 2 by omega, suzukiActualT_add_two]
              ring

theorem suzuki_equation14_9_strict
    (S : BoundingSieve) {N D z : ℕ} (hN : 2 ≤ N)
    (hOddCarrier : Odd N → ∀ p < z, p ^ 3 < D)
    {a b : ℝ} (hab : a ≤ b) :
    suzukiActualT S N D z =
      suzukiSigmaZero S N D z a + suzukiSigmaOne S N D z a b +
        suzukiSigmaTwo S N D z b := by
  rw [suzukiActualT_caseI_recurrence_strict S hN hOddCarrier]
  unfold suzukiSigmaZero suzukiSigmaOne suzukiSigmaTwo
  let P := suzukiSupportedBelow S z
  let f : ℕ → ℝ := fun p => S.nu p * suzukiActualT S (N - 1) (D ⌈/⌉ p) p
  change (∑ p ∈ P, f p) =
    (∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) < a), f p) +
      (∑ p ∈ P.filter (fun p : ℕ => a ≤ (p : ℝ) ∧ (p : ℝ) < b), f p) +
        ∑ p ∈ P.filter (fun p : ℕ => b ≤ (p : ℝ)), f p
  calc
    (∑ p ∈ P, f p) =
        (∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) < a), f p) +
          ∑ p ∈ P.filter (fun p : ℕ => ¬ (p : ℝ) < a), f p :=
      (Finset.sum_filter_add_sum_filter_not P
        (fun p : ℕ => (p : ℝ) < a) f).symm
    _ = (∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) < a), f p) +
          ((∑ p ∈ P.filter (fun p : ℕ => a ≤ (p : ℝ) ∧ (p : ℝ) < b), f p) +
            ∑ p ∈ P.filter (fun p : ℕ => b ≤ (p : ℝ)), f p) := by
      congr 1
      have hsplit := Finset.sum_filter_add_sum_filter_not
        (P.filter (fun p : ℕ => ¬ (p : ℝ) < a))
        (fun p : ℕ => (p : ℝ) < b) f
      rw [← hsplit]
      congr 1
      · apply Finset.sum_congr
          (by ext p; simp [not_lt, and_assoc])
        intro p hp
        rfl
      · apply Finset.sum_congr
          (by
            ext p
            simp only [Finset.mem_filter, not_lt]
            constructor
            · rintro ⟨⟨hpP, hap⟩, hbp⟩
              exact ⟨hpP, hbp⟩
            · rintro ⟨hpP, hbp⟩
              exact ⟨⟨hpP, hab.trans hbp⟩, hbp⟩)
        intro p hp
        rfl
    _ = (∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) < a), f p) +
          (∑ p ∈ P.filter (fun p : ℕ => a ≤ (p : ℝ) ∧ (p : ℝ) < b), f p) +
            ∑ p ∈ P.filter (fun p : ℕ => b ≤ (p : ℝ)), f p := by ring

theorem cube_lt_of_lt_natCeil_rpow
    {D z p : ℕ} {s : ℝ} (hD : 0 < D) (hs : 3 ≤ s)
    (hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊) (hpz : p < z) :
    p ^ 3 < D := by
  have hs0 : 0 < s := by linarith
  have hx0 : 0 < (D : ℝ) ^ (1 / s) := natCast_rpow_one_div_pos hD s
  have hpRoot : (p : ℝ) < (D : ℝ) ^ (1 / s) :=
    (nat_lt_natCeil_iff_lt_real hx0 hz).1 hpz
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hroot_le : (D : ℝ) ^ (1 / s) ≤ (D : ℝ) ^ (1 / (3 : ℝ)) :=
    rpow_one_div_mono_of_le hD1 (by norm_num) hs
  have hpCubeRoot : (p : ℝ) < (D : ℝ) ^ (1 / (3 : ℝ)) :=
    hpRoot.trans_le hroot_le
  have hr := Real.lt_rpow_inv_iff_of_pos
    (x := (p : ℝ)) (y := (D : ℝ)) (z := (3 : ℝ))
    (by positivity) (by positivity) (by norm_num)
  norm_num [one_div] at hr
  have hcubeR : (p : ℝ) ^ (3 : ℕ) < (D : ℝ) := hr.mp hpCubeRoot
  exact_mod_cast hcubeR

theorem suzukiActualT_caseI_recurrence_natCeil
    (S : BoundingSieve) {N D z : ℕ} {s : ℝ} (hN : 2 ≤ N)
    (hD : 0 < D) (hs : 3 ≤ s)
    (hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊) :
    suzukiActualT S N D z =
      ∑ p ∈ suzukiSupportedBelow S z,
        S.nu p * suzukiActualT S (N - 1) (D ⌈/⌉ p) p := by
  apply suzukiActualT_caseI_recurrence_strict S hN
  intro _ p hpz
  exact cube_lt_of_lt_natCeil_rpow hD hs hz hpz

theorem suzuki_equation14_9_natCeil
    (S : BoundingSieve) {N D z : ℕ} {s : ℝ} (hN : 2 ≤ N)
    (hD : 0 < D) (hs : 3 ≤ s)
    (hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊)
    {a b : ℝ} (hab : a ≤ b) :
    suzukiActualT S N D z =
      suzukiSigmaZero S N D z a + suzukiSigmaOne S N D z a b +
        suzukiSigmaTwo S N D z b := by
  apply suzuki_equation14_9_strict S hN _ hab
  intro _ p hpz
  exact cube_lt_of_lt_natCeil_rpow hD hs hz hpz

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiSourceToLowerRosserDensityTransport
section

open scoped Classical BigOperators
open Finset

namespace MathlibNt.SieveTheory

open LinearSieve
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144Equation1410

theorem lowerRosserSetDensitySum_eq_euler_sub_boundaryAccum
    (S : BoundingSieve) {D z : ℕ} (qs : List ℕ)
    (hcarrier : qs.toFinset = suzukiSupportedBelow S z)
    (hprime : ∀ q ∈ qs, q.Prime) (hD : ∀ q ∈ qs, q < D)
    (hordered : qs.Pairwise (· < ·)) (hD1 : 1 < D) :
    lowerRosserSetDensitySum S.nu D (suzukiSupportedBelow S z) =
      sourceDiscreteEuler S z -
        lowerRosserBoundaryAccum S.nu D (∅ : Finset ℕ) qs := by
  have hfoldAll : ∀ ls : List ℕ, ls.foldr insert ∅ = ls.toFinset := by
    intro ls
    induction ls with
    | nil => simp
    | cons q ls ih => simp [ih]
  have hfold := hfoldAll qs
  have hiter := lowerRosserSetDensitySum_foldr_insert
    S.nu D (∅ : Finset ℕ) qs hprime hD hordered (by simp) (by simp)
  rw [hfold, hcarrier] at hiter
  have hbase : lowerRosserSetDensitySum S.nu D ∅ = 1 := by
    have hrel := lowerRosserSetRelativeDensity_empty S.nu hD1
    simpa [lowerRosserSetRelativeDensity] using hrel
  have hprod : (qs.map (fun q => 1 - S.nu q)).prod =
      sourceDiscreteEuler S z := by
    rw [← List.prod_toFinset (fun q => 1 - S.nu q) hordered.nodup,
      hcarrier]
    rfl
  rw [hbase, hprod, mul_one] at hiter
  exact hiter

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma141LocalProductMass
section

open scoped Classical BigOperators
open Filter Real Finset

namespace MathlibNt.SieveTheory.SwitchingPrinciple

noncomputable def suzukiPrimeMassBelow (S : BoundingSieve) (z : ℝ) : ℝ :=
  ∑ p ∈ S.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < z), S.nu p

theorem lemmaFourteenOne_localProduct_mass
    {S : BoundingSieve} {K z : ℝ}
    (hlocal : HasDimensionOneLocalProductBound S K) (hz : 2 ≤ z) :
    suzukiPrimeMassBelow S z ≤
      Real.log (Real.log z / Real.log 2) +
        Real.log (1 + K / Real.log 2) := by
  classical
  let A := S.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < z)
  have hprime (p : ℕ) (hp : p ∈ A) : p.Prime := by
    exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hdiv (p : ℕ) (hp : p ∈ A) : p ∣ S.prodPrimes := by
    exact (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).2.1
  have hnu_pos (p : ℕ) (hp : p ∈ A) : 0 < S.nu p :=
    S.nu_pos_of_prime p (hprime p hp) (hdiv p hp)
  have hone_sub_pos (p : ℕ) (hp : p ∈ A) : 0 < 1 - S.nu p :=
    sub_pos.mpr (S.nu_lt_one_of_prime p (hprime p hp) (hdiv p hp))
  have hterm (p : ℕ) (hp : p ∈ A) :
      S.nu p ≤ -Real.log (1 - S.nu p) := by
    have hlog := Real.log_le_sub_one_of_pos (hone_sub_pos p hp)
    linarith
  have hmass_log :
      (∑ p ∈ A, S.nu p) ≤
        Real.log (∏ p ∈ A, (1 - S.nu p)⁻¹) := by
    calc
      (∑ p ∈ A, S.nu p) ≤ ∑ p ∈ A, -Real.log (1 - S.nu p) := by
        exact Finset.sum_le_sum fun p hp => hterm p hp
      _ = ∑ p ∈ A, Real.log ((1 - S.nu p)⁻¹) := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [Real.log_inv]
      _ = Real.log (∏ p ∈ A, (1 - S.nu p)⁻¹) := by
        rw [Real.log_prod]
        intro p hp
        exact inv_ne_zero (ne_of_gt (hone_sub_pos p hp))
  have hA :
      S.prodPrimes.primeFactors.filter
          (fun p : ℕ => (2 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < z) = A := by
    ext p
    simp only [A, Finset.mem_filter]
    constructor
    · exact fun hp => ⟨hp.1, hp.2.2⟩
    · rintro ⟨hpS, hpz⟩
      have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hpS
      exact ⟨hpS, (by exact_mod_cast hpprime.two_le), hpz⟩
  have hprod_le :
      (∏ p ∈ A, (1 - S.nu p)⁻¹) ≤
        Real.log z / Real.log 2 * (1 + K / Real.log 2) := by
    have h := hlocal 2 z (by norm_num) hz
    simpa only [hA] using h
  have hprod_pos : 0 < ∏ p ∈ A, (1 - S.nu p)⁻¹ := by
    apply Finset.prod_pos
    intro p hp
    exact inv_pos.mpr (hone_sub_pos p hp)
  have hlog_le := Real.log_le_log hprod_pos hprod_le
  have hlog_two_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog_z_pos : 0 < Real.log z := Real.log_pos (lt_of_lt_of_le (by norm_num) hz)
  have hfirst_pos : 0 < Real.log z / Real.log 2 := div_pos hlog_z_pos hlog_two_pos
  have hbound_pos :
      0 < Real.log z / Real.log 2 * (1 + K / Real.log 2) :=
    hprod_pos.trans_le hprod_le
  have hsecond_pos : 0 < 1 + K / Real.log 2 :=
    by nlinarith
  unfold suzukiPrimeMassBelow
  change (∑ p ∈ A, S.nu p) ≤ _
  calc
    (∑ p ∈ A, S.nu p) ≤ Real.log (∏ p ∈ A, (1 - S.nu p)⁻¹) := hmass_log
    _ ≤ Real.log (Real.log z / Real.log 2 * (1 + K / Real.log 2)) := hlog_le
    _ = Real.log (Real.log z / Real.log 2) + Real.log (1 + K / Real.log 2) := by
      rw [Real.log_mul (ne_of_gt hfirst_pos) (ne_of_gt hsecond_pos)]

end MathlibNt.SieveTheory.SwitchingPrinciple

end

-- Source: MathlibNt.SieveTheory.LinearSieve.UpperRosserDensity
section

namespace MathlibNt.SieveTheory.LinearSieve

open Real BoundingSieve

open scoped Classical

noncomputable def upperRosserSetDensitySum
    (nu : ℕ → ℝ) (D : ℕ) (P : Finset ℕ) : ℝ :=
  ∑ s ∈ P.powerset, upperRosserSetWeight D s * ∏ p ∈ s, nu p

theorem upperRosserSetDensitySum_empty
    (nu : ℕ → ℝ) {D : ℕ} (hD : 1 < D) :
    upperRosserSetDensitySum nu D ∅ = 1 := by
  simp [upperRosserSetDensitySum, upperRosserSetWeight,
    UpperRosserAdmissibleSet, hD]

theorem upperRosserSetDensitySum_insert
    (nu : ℕ → ℝ) (D q : ℕ) (P : Finset ℕ) (hq : q ∉ P) :
    upperRosserSetDensitySum nu D (insert q P) =
      ∑ s ∈ P.powerset,
        (upperRosserSetWeight D s +
            nu q * upperRosserSetWeight D (insert q s)) *
          ∏ p ∈ s, nu p := by
  have hdis :
      Disjoint P.powerset (P.powerset.image (insert q)) := by
    rw [Finset.disjoint_left]
    intro s hs hsi
    have hqs : q ∉ s :=
      fun h ↦ hq (Finset.mem_powerset.mp hs h)
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hsi
    exact hqs (Finset.mem_insert_self q u)
  have hinj :
      Set.InjOn (insert q) (↑P.powerset : Set (Finset ℕ)) := by
    intro s hs u hu hsu
    have hqs : q ∉ s :=
      fun h ↦ hq (Finset.mem_powerset.mp hs h)
    have hqu : q ∉ u :=
      fun h ↦ hq (Finset.mem_powerset.mp hu h)
    have heq := congrArg (fun v : Finset ℕ ↦ v.erase q) hsu
    simpa [Finset.erase_insert, hqs, hqu] using heq
  unfold upperRosserSetDensitySum
  rw [Finset.powerset_insert, Finset.sum_union hdis,
    Finset.sum_image hinj, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  have hqs : q ∉ s :=
    fun h ↦ hq (Finset.mem_powerset.mp hs h)
  rw [Finset.prod_insert hqs]
  ring

private theorem upperRosserAdmissibleSet_insert_min_of_odd
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s)
    (hqmin : ∀ p ∈ s, q ≤ p) (hs : UpperRosserAdmissibleSet D s)
    (hodd : ¬Even s.card) :
    UpperRosserAdmissibleSet D (insert q s) := by
  intro p hp hcard
  obtain hp_eq | hp_s := Finset.mem_insert.mp hp
  · subst p
    have hfilter : (insert q s).filter (fun r ↦ q ≤ r) = insert q s :=
      Finset.filter_eq_self.mpr fun r hr ↦ by
        obtain rfl | hr_s := Finset.mem_insert.mp hr
        · exact le_rfl
        · exact hqmin r hr_s
    have hinsEven : Even (insert q s).card := by
      rw [Finset.card_insert_of_notMem hqs, Nat.even_add_one]
      exact hodd
    rw [hfilter] at hcard
    exact (hcard hinsEven).elim
  · have hpq : ¬p ≤ q := by
      rw [not_le]
      exact lt_of_le_of_ne (hqmin p hp_s) (Ne.symm fun h ↦ hqs (h ▸ hp_s))
    have hfilter : (insert q s).filter (fun r ↦ p ≤ r) =
        s.filter (fun r ↦ p ≤ r) := by
      simp [Finset.filter_insert, hpq]
    rw [hfilter] at hcard ⊢
    exact hs p hp_s hcard

private theorem upperRosserAdmissibleSet_of_insert_min
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s)
    (hqmin : ∀ p ∈ s, q ≤ p)
    (hs : UpperRosserAdmissibleSet D (insert q s)) :
    UpperRosserAdmissibleSet D s := by
  intro p hp hcard
  have hpq : ¬p ≤ q := by
    rw [not_le]
    exact lt_of_le_of_ne (hqmin p hp) (Ne.symm fun h ↦ hqs (h ▸ hp))
  have hfilter : (insert q s).filter (fun r ↦ p ≤ r) =
      s.filter (fun r ↦ p ≤ r) := by
    simp [Finset.filter_insert, hpq]
  rw [← hfilter] at hcard ⊢
  exact hs p (Finset.mem_insert_of_mem hp) hcard

private theorem prod_insert_min_lt_of_upperRosserAdmissibleSet_odd
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqD : q < D) (hqmin : ∀ p ∈ s, q ≤ p)
    (hs : UpperRosserAdmissibleSet D s) (hodd : ¬Even s.card) :
    (insert q s).prod id < D := by
  by_cases hs0 : s = ∅
  · subst s
    simpa using hqD
  · have hsne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs0
    let p := s.min' hsne
    have hp : p ∈ s := Finset.min'_mem s hsne
    have hpmin : ∀ r ∈ s, p ≤ r := fun r hr ↦ Finset.min'_le s r hr
    have hfilter : s.filter (fun r ↦ p ≤ r) = s :=
      Finset.filter_eq_self.mpr hpmin
    have htest := hs p hp (by simpa [hfilter] using hodd)
    rw [hfilter] at htest
    have hqp2 : q ≤ p ^ 2 := by
      calc
        q ≤ p := hqmin p hp
        _ ≤ p * p := Nat.le_mul_of_pos_right p
          (lt_of_lt_of_le hqprime.pos (hqmin p hp))
        _ = p ^ 2 := by ring
    rw [Finset.prod_insert hqs]
    exact lt_of_le_of_lt (by
      simpa [mul_comm] using Nat.mul_le_mul_right (s.prod id) hqp2) htest

theorem upperRosser_insert_min_active_iff_cube_lt
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqmin : ∀ p ∈ s, q ≤ p) (heven : Even s.card)
    (hs : s.prod id < D ∧ UpperRosserAdmissibleSet D s) :
    (insert q s).prod id < D ∧
        UpperRosserAdmissibleSet D (insert q s) ↔
      s.prod id * q ^ 3 < D := by
  have hfilterq :
      (insert q s).filter (fun r ↦ q ≤ r) = insert q s :=
    Finset.filter_eq_self.mpr fun r hr ↦ by
      obtain rfl | hr_s := Finset.mem_insert.mp hr
      · exact le_rfl
      · exact hqmin r hr_s
  have hodd : ¬Even (insert q s).card := by
    rw [Finset.card_insert_of_notMem hqs, Nat.even_add_one]
    exact not_not_intro heven
  constructor
  · intro hins
    have htest := hins.2 q (Finset.mem_insert_self q s) (by
      simpa [hfilterq] using hodd)
    rw [hfilterq, Finset.prod_insert hqs] at htest
    simpa only [id_eq, pow_succ, mul_assoc, mul_comm, mul_left_comm] using htest
  · intro hcube
    constructor
    · rw [Finset.prod_insert hqs]
      have hqle : q ≤ q ^ 3 := by
        exact Nat.le_pow (by norm_num)
      exact lt_of_le_of_lt
        (by simpa [mul_comm] using Nat.mul_le_mul_left (s.prod id) hqle)
        (by simpa [mul_comm] using hcube)
    · intro p hp hcard
      obtain rfl | hp_s := Finset.mem_insert.mp hp
      · rw [hfilterq, Finset.prod_insert hqs]
        simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using hcube
      · have hpq : ¬p ≤ q := by
          rw [not_le]
          exact lt_of_le_of_ne (hqmin p hp_s)
            (Ne.symm fun h ↦ hqs (h ▸ hp_s))
        have hfilter :
            (insert q s).filter (fun r ↦ p ≤ r) =
              s.filter (fun r ↦ p ≤ r) := by
          simp [Finset.filter_insert, hpq]
        rw [hfilter] at hcard ⊢
        exact hs.2 p hp_s hcard

theorem upperRosserBoundarySet_iff_cube_le
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqmin : ∀ p ∈ s, q ≤ p) :
    UpperRosserBoundarySet D q s ↔
      Even s.card ∧
        s.prod id < D ∧ UpperRosserAdmissibleSet D s ∧
        D ≤ s.prod id * q ^ 3 := by
  constructor
  · rintro ⟨heven, hsD, hsAdmissible, hins⟩
    refine ⟨heven, hsD, hsAdmissible, ?_⟩
    rw [← not_lt]
    exact fun hcube ↦ hins
      ((upperRosser_insert_min_active_iff_cube_lt hqs hqprime hqmin heven
        ⟨hsD, hsAdmissible⟩).mpr hcube)
  · rintro ⟨heven, hsD, hsAdmissible, hcube⟩
    refine ⟨heven, hsD, hsAdmissible, ?_⟩
    intro hins
    have hlt :=
      (upperRosser_insert_min_active_iff_cube_lt hqs hqprime hqmin heven
        ⟨hsD, hsAdmissible⟩).mp hins
    omega

theorem upperRosserBoundarySet_iff_sorted_chain
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqmin : ∀ p ∈ s, q ≤ p) :
    UpperRosserBoundarySet D q s ↔
      UpperRosserBoundaryChain D q (s.sort (· ≥ ·)) := by
  rw [upperRosserBoundarySet_iff_cube_le hqs hqprime hqmin]
  have hprod : (s.sort (· ≥ ·)).prod = s.prod id := by
    simpa using
      (List.prod_toFinset id (Finset.sort_nodup s (· ≥ ·))).symm
  constructor
  · rintro ⟨heven, hprodD, hadm, hcube⟩
    refine ⟨Finset.sortedGT_sort s, ?_, ?_, ?_, ?_⟩
    · simpa using heven
    · simpa [hprod] using hprodD
    · intro i hi
      exact upperRosserAdmissibleSet_iff_sorted_prefix_cube_lt.mp hadm
        i.val i.isLt hi
    · simpa [hprod] using hcube
  · rintro ⟨hsorted, heven, hprodD, hadm, hcube⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using heven
    · simpa [hprod] using hprodD
    · apply upperRosserAdmissibleSet_iff_sorted_prefix_cube_lt.mpr
      intro i hi hiEven
      exact hadm ⟨i, hi⟩ hiEven
    · simpa [hprod] using hcube

noncomputable def upperRosserBoundaryChains
    (D q : ℕ) (P : Finset ℕ) : Finset (List ℕ) :=
  (P.powerset.filter (UpperRosserBoundarySet D q)).image
    (fun s => s.sort (· ≥ ·))

theorem mem_upperRosserBoundaryChains_iff
    {D q : ℕ} {P : Finset ℕ} (hqs : q ∉ P) (hqprime : q.Prime)
    (hqmin : ∀ p ∈ P, q ≤ p) {l : List ℕ} :
    l ∈ upperRosserBoundaryChains D q P ↔
      l.Nodup ∧ l.SortedGT ∧ l.toFinset ⊆ P ∧
        UpperRosserBoundaryChain D q l := by
  constructor
  · intro hl
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hl
    have hup := Finset.mem_filter.mp hu
    refine ⟨Finset.sort_nodup u (· ≥ ·), Finset.sortedGT_sort u, ?_, ?_⟩
    · simpa using Finset.mem_powerset.mp hup.1
    · exact (upperRosserBoundarySet_iff_sorted_chain
        (fun hqu => hqs (Finset.mem_powerset.mp hup.1 hqu)) hqprime
        (fun p hp => hqmin p (Finset.mem_powerset.mp hup.1 hp))).mp hup.2
  · rintro ⟨hnodup, hsorted, hsub, hchain⟩
    let u := l.toFinset
    have hsort : u.sort (· ≥ ·) = l :=
      (List.toFinset_sort (r := (· ≥ ·)) hnodup).mpr
        hsorted.sortedGE.pairwise
    apply Finset.mem_image.mpr
    refine ⟨u, ?_, hsort⟩
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨hsub, ?_⟩
    apply (upperRosserBoundarySet_iff_sorted_chain
      (fun hqu => hqs (hsub hqu)) hqprime
      (fun p hp => hqmin p (hsub hp))).mpr
    rw [hsort]
    exact hchain

noncomputable def upperRosserBoundaryChainsFixedDepthDensity
    (nu : ℕ → ℝ) (D q : ℕ) (P : Finset ℕ) (k : ℕ) : ℝ :=
  ∑ l ∈ (upperRosserBoundaryChains D q P).filter
      (fun l => l.length = 2 * k),
    (l.map nu).prod

noncomputable def upperRosserBoundaryChainsFixedDepthRelativeDensity
    (nu : ℕ → ℝ) (D q : ℕ) (P : Finset ℕ) (k : ℕ) : ℝ :=
  upperRosserBoundaryChainsFixedDepthDensity nu D q P k /
    ∏ p ∈ P, (1 - nu p)

noncomputable def upperRosserBoundaryRelativePairTransition
    (nu : ℕ → ℝ) (P : Finset ℕ) (p₀ p₁ : ℕ) : ℝ :=
  (nu p₀ * nu p₁ *
      ∏ p ∈ P.filter (fun p => p < p₁), (1 - nu p)) /
    ∏ p ∈ P, (1 - nu p)

theorem mem_upperRosserBoundaryChains_fixedDepth_succ_iff
    {D q : ℕ} {P : Finset ℕ} (hqs : q ∉ P)
    (hqprime : q.Prime) (hprime : ∀ p ∈ P, p.Prime)
    (hqmin : ∀ p ∈ P, q ≤ p) {l : List ℕ} (k : ℕ) :
    l ∈ (upperRosserBoundaryChains D q P).filter
          (fun l => l.length = 2 * (k + 1)) ↔
      ∃ p₀ ∈ P, ∃ p₁ ∈ P, p₁ < p₀ ∧ p₀ ^ 3 < D ∧
        ∃ xs, l = p₀ :: p₁ :: xs ∧
          xs ∈ (upperRosserBoundaryChains (D ⌈/⌉ (p₀ * p₁)) q
            (P.filter (fun p => p < p₁))).filter
              (fun xs => xs.length = 2 * k) := by
  constructor
  · intro hl
    have hmem := (mem_upperRosserBoundaryChains_iff hqs hqprime hqmin).1
      (Finset.mem_filter.mp hl).1
    have hlen := (Finset.mem_filter.mp hl).2
    cases l with
    | nil => simp at hlen
    | cons p₀ tail =>
        cases tail with
        | nil =>
            simp only [List.length_cons, List.length_nil] at hlen
            omega
        | cons p₁ xs =>
            have hp₀P : p₀ ∈ P := hmem.2.2.1 (by simp)
            have hp₁P : p₁ ∈ P := hmem.2.2.1 (by simp)
            have hrec := (upperRosserBoundaryChain_cons_cons_iff
              (hprime p₀ hp₀P).pos (hprime p₁ hp₁P).pos).1 hmem.2.2.2
            refine ⟨p₀, hp₀P, p₁, hp₁P, hrec.1, hrec.2.2.1, xs, rfl, ?_⟩
            apply Finset.mem_filter.mpr
            refine ⟨(mem_upperRosserBoundaryChains_iff ?_ hqprime ?_).2 ?_, ?_⟩
            · intro hq
              exact hqs (Finset.mem_filter.mp hq).1
            · intro p hp
              exact hqmin p (Finset.mem_filter.mp hp).1
            · refine ⟨hmem.1.of_cons.of_cons, hrec.2.2.2.1, ?_, hrec.2.2.2⟩
              intro p hp
              exact Finset.mem_filter.mpr
                ⟨hmem.2.2.1 (by simp [hp]), hrec.2.1 p (by simpa using hp)⟩
            · simp only [List.length_cons] at hlen
              omega
  · rintro ⟨p₀, hp₀P, p₁, hp₁P, h10, hhead, xs, rfl, hxs⟩
    have hxsMem := (mem_upperRosserBoundaryChains_iff
      (by
        intro hq
        exact hqs (Finset.mem_filter.mp hq).1)
      hqprime
      (fun p hp => hqmin p (Finset.mem_filter.mp hp).1)).1
        (Finset.mem_filter.mp hxs).1
    have hxslt : ∀ p ∈ xs, p < p₁ := by
      intro p hp
      exact (Finset.mem_filter.mp (hxsMem.2.2.1 (by simpa using hp))).2
    have hchain : UpperRosserBoundaryChain D q (p₀ :: p₁ :: xs) :=
      (upperRosserBoundaryChain_cons_cons_iff
        (hprime p₀ hp₀P).pos (hprime p₁ hp₁P).pos).2
          ⟨h10, hxslt, hhead, hxsMem.2.2.2⟩
    apply Finset.mem_filter.mpr
    refine ⟨(mem_upperRosserBoundaryChains_iff hqs hqprime hqmin).2 ?_, ?_⟩
    · refine ⟨?_, hchain.1, ?_, hchain⟩
      · simp only [List.nodup_cons]
        constructor
        · intro hp₀
          simp only [List.mem_cons] at hp₀
          rcases hp₀ with rfl | hp₀
          · exact (Nat.ne_of_gt h10) rfl
          · exact (Nat.ne_of_gt ((hxslt p₀ hp₀).trans h10)) rfl
        · constructor
          · exact fun hp₁ => (Nat.ne_of_gt (hxslt p₁ hp₁)) rfl
          · exact hxsMem.1
      · intro p hp
        simp only [List.mem_toFinset, List.mem_cons] at hp
        rcases hp with rfl | rfl | hp
        · exact hp₀P
        · exact hp₁P
        · exact (Finset.mem_filter.mp (hxsMem.2.2.1 (by simpa using hp))).1
    · have hlen := (Finset.mem_filter.mp hxs).2
      simp only [List.length_cons]
      omega

theorem upperRosserBoundaryChainsFixedDepthDensity_succ
    (nu : ℕ → ℝ) {D q : ℕ} {P : Finset ℕ} (hqs : q ∉ P)
    (hqprime : q.Prime) (hprime : ∀ p ∈ P, p.Prime)
    (hqmin : ∀ p ∈ P, q ≤ p) (k : ℕ) :
    upperRosserBoundaryChainsFixedDepthDensity nu D q P (k + 1) =
      ∑ p₀ ∈ P, ∑ p₁ ∈ P.filter (fun p₁ => p₁ < p₀ ∧ p₀ ^ 3 < D),
        nu p₀ * nu p₁ *
          upperRosserBoundaryChainsFixedDepthDensity nu
            (D ⌈/⌉ (p₀ * p₁)) q (P.filter (fun p => p < p₁)) k := by
  classical
  let A := (upperRosserBoundaryChains D q P).filter
    (fun l => l.length = 2 * (k + 1))
  let B : Finset (Σ _p₀ : ℕ, Σ _p₁ : ℕ, List ℕ) :=
    P.sigma fun p₀ =>
      (P.filter (fun p₁ => p₁ < p₀ ∧ p₀ ^ 3 < D)).sigma fun p₁ =>
        (upperRosserBoundaryChains (D ⌈/⌉ (p₀ * p₁)) q
          (P.filter (fun p => p < p₁))).filter
            (fun xs => xs.length = 2 * k)
  let encode : List ℕ → (Σ _p₀ : ℕ, Σ _p₁ : ℕ, List ℕ) := fun l =>
    match l with
    | p₀ :: p₁ :: xs => ⟨p₀, ⟨p₁, xs⟩⟩
    | _ => ⟨0, ⟨0, []⟩⟩
  let decode : (Σ _p₀ : ℕ, Σ _p₁ : ℕ, List ℕ) → List ℕ := fun b =>
    b.1 :: b.2.1 :: b.2.2
  have hsum :
      ∑ l ∈ A, (l.map nu).prod =
        ∑ b ∈ B, nu b.1 * nu b.2.1 * (b.2.2.map nu).prod := by
    apply Finset.sum_bij' (fun l _ => encode l) (fun b _ => decode b)
    · intro l hl
      have hdecomp := (mem_upperRosserBoundaryChains_fixedDepth_succ_iff
        hqs hqprime hprime hqmin k).1 (by simpa [A] using hl)
      rcases hdecomp with ⟨p₀, hp₀, p₁, hp₁, h10, hhead, xs, rfl, hxs⟩
      simpa [encode, B, h10, hhead, hp₀, hp₁] using hxs
    · rintro ⟨p₀, p₁, xs⟩ hb
      simp only [B, Finset.mem_sigma, Finset.mem_filter] at hb
      exact (mem_upperRosserBoundaryChains_fixedDepth_succ_iff
        hqs hqprime hprime hqmin k).2
          ⟨p₀, hb.1, p₁, hb.2.1.1, hb.2.1.2.1, hb.2.1.2.2,
            xs, rfl, Finset.mem_filter.mpr hb.2.2⟩
    · intro l hl
      have hdecomp := (mem_upperRosserBoundaryChains_fixedDepth_succ_iff
        hqs hqprime hprime hqmin k).1 (by simpa [A] using hl)
      rcases hdecomp with ⟨p₀, hp₀, p₁, hp₁, h10, hhead, xs, rfl, hxs⟩
      rfl
    · rintro ⟨p₀, p₁, xs⟩ hb
      rfl
    · intro l hl
      have hdecomp := (mem_upperRosserBoundaryChains_fixedDepth_succ_iff
        hqs hqprime hprime hqmin k).1 (by simpa [A] using hl)
      rcases hdecomp with ⟨p₀, hp₀, p₁, hp₁, h10, hhead, xs, rfl, hxs⟩
      simp [encode, mul_assoc]
  rw [upperRosserBoundaryChainsFixedDepthDensity]
  change ∑ l ∈ A, (l.map nu).prod = _
  rw [hsum]
  simp only [B, Finset.sum_sigma]
  simp_rw [upperRosserBoundaryChainsFixedDepthDensity, Finset.mul_sum]

theorem upperRosserBoundaryChainsFixedDepthRelativeDensity_succ
    (nu : ℕ → ℝ) {D q : ℕ} {P : Finset ℕ} (hqs : q ∉ P)
    (hqprime : q.Prime) (hprime : ∀ p ∈ P, p.Prime)
    (hqmin : ∀ p ∈ P, q ≤ p)
    (hfactor : ∀ p ∈ P, 1 - nu p ≠ 0) (k : ℕ) :
    upperRosserBoundaryChainsFixedDepthRelativeDensity nu D q P (k + 1) =
      ∑ p₀ ∈ P, ∑ p₁ ∈ P.filter (fun p₁ => p₁ < p₀ ∧ p₀ ^ 3 < D),
        upperRosserBoundaryRelativePairTransition nu P p₀ p₁ *
          upperRosserBoundaryChainsFixedDepthRelativeDensity nu
            (D ⌈/⌉ (p₀ * p₁)) q (P.filter (fun p => p < p₁)) k := by
  rw [upperRosserBoundaryChainsFixedDepthRelativeDensity,
    upperRosserBoundaryChainsFixedDepthDensity_succ
      nu hqs hqprime hprime hqmin k,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p₀ hp₀
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p₁ hp₁
  have hres :
      (∏ p ∈ P.filter (fun p => p < p₁), (1 - nu p)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    exact hfactor p (Finset.mem_filter.mp hp).1
  unfold upperRosserBoundaryRelativePairTransition
    upperRosserBoundaryChainsFixedDepthRelativeDensity
  field_simp [hres]

theorem upperRosserBoundaryChainsFixedDepthDensity_zero
    (nu : ℕ → ℝ) {D q : ℕ} {P : Finset ℕ}
    (hD : 1 < D) (hqs : q ∉ P) (hqprime : q.Prime)
    (hqmin : ∀ p ∈ P, q ≤ p) :
    upperRosserBoundaryChainsFixedDepthDensity nu D q P 0 =
      if D ≤ q ^ 3 then 1 else 0 := by
  have hcarrier :
      (upperRosserBoundaryChains D q P).filter
          (fun l => l.length = 2 * 0) =
        if D ≤ q ^ 3 then {[]} else ∅ := by
    ext l
    rw [Finset.mem_filter]
    by_cases hcube : D ≤ q ^ 3
    · rw [if_pos hcube]
      constructor
      · rintro ⟨hl, hlen⟩
        have : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
        subst l
        simp
      · intro hl
        have hl0 : l = [] := by simpa using hl
        subst l
        refine ⟨(mem_upperRosserBoundaryChains_iff hqs hqprime hqmin).2 ?_,
          by simp⟩
        refine ⟨by simp, ?_, by simp, ?_⟩
        · intro i
          exact Fin.elim0 i
        · refine ⟨?_, by simp, by simpa using hD, ?_, by simpa using hcube⟩
          · intro i
            exact Fin.elim0 i
          · intro i
            exact Fin.elim0 i
    · rw [if_neg hcube]
      constructor
      · rintro ⟨hl, hlen⟩
        have : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
        subst l
        have hmem :=
          (mem_upperRosserBoundaryChains_iff hqs hqprime hqmin).1 hl
        have hterminal := (hmem.2.2.2).2.2.2.2
        exact (hcube (by simpa using hterminal)).elim
      · simp
  rw [upperRosserBoundaryChainsFixedDepthDensity, hcarrier]
  split_ifs <;> simp

theorem sum_upperRosserBoundary_eq_sum_chains
    (D q : ℕ) (P : Finset ℕ) (w : ℕ → ℝ) :
    ∑ u ∈ P.powerset.filter (UpperRosserBoundarySet D q),
        ∏ p ∈ u, w p =
      ∑ l ∈ upperRosserBoundaryChains D q P, (l.map w).prod := by
  rw [upperRosserBoundaryChains, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro u hu
    simpa using List.prod_toFinset w (Finset.sort_nodup u (· ≥ ·))
  · intro u hu v hv huv
    have := congrArg List.toFinset huv
    simpa using this

theorem upperRosserBoundaryChains_length_le
    {D q : ℕ} {P : Finset ℕ} {l : List ℕ}
    (hl : l ∈ upperRosserBoundaryChains D q P) :
    l.length ≤ P.card := by
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hl
  rw [Finset.length_sort]
  exact Finset.card_le_card
    (Finset.mem_powerset.mp (Finset.mem_filter.mp hu).1)

theorem upperRosserBoundaryChains_length_even
    {D q : ℕ} {P : Finset ℕ} {l : List ℕ}
    (hl : l ∈ upperRosserBoundaryChains D q P) :
    Even l.length := by
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hl
  simpa using (Finset.mem_filter.mp hu).2.1

theorem upperRosserBoundaryChainsFixedDepthDensity_eq_zero_of_card_lt
    (nu : ℕ → ℝ) {D q k : ℕ} {P : Finset ℕ} (hk : P.card < 2 * k) :
    upperRosserBoundaryChainsFixedDepthDensity nu D q P k = 0 := by
  unfold upperRosserBoundaryChainsFixedDepthDensity
  apply Finset.sum_eq_zero
  intro l hl
  have hchain := Finset.mem_filter.mp hl
  have hlen := upperRosserBoundaryChains_length_le hchain.1
  omega

theorem sum_upperRosserBoundaryChains_by_depth
   (D q : ℕ) (P : Finset ℕ) (f : List ℕ → ℝ) :
   ∑ l ∈ upperRosserBoundaryChains D q P, f l =
     ∑ k ∈ Finset.range (P.card + 1),
     ∑ l ∈ (upperRosserBoundaryChains D q P).filter
       (fun l => l.length = 2 * k), f l := by
  calc
   _ = ∑ k ∈ Finset.range (P.card + 1),
       ∑ l ∈ (upperRosserBoundaryChains D q P).filter
         (fun l => l.length / 2 = k), f l := by
     rw [Finset.sum_fiberwise_eq_sum_filter]
     congr 1
     ext l
     simp only [Finset.mem_filter, Finset.mem_range]
     constructor
     · intro hl
       refine ⟨hl, ?_⟩
       have hlen := upperRosserBoundaryChains_length_le hl
       have hdiv : l.length / 2 ≤ l.length := Nat.div_le_self _ _
       omega
     · exact fun hl => hl.1
   _ = _ := by
     apply Finset.sum_congr rfl
     intro k hk
     apply Finset.sum_congr
     · ext l
       simp only [Finset.mem_filter]
       constructor
       · rintro ⟨hl, hdiv⟩
         refine ⟨hl, ?_⟩
         obtain ⟨j, hj⟩ := upperRosserBoundaryChains_length_even hl
         omega
       · rintro ⟨hl, hlen⟩
         exact ⟨hl, by omega⟩
     · intro l hl
       rfl

theorem sum_upperRosserBoundary_eq_sum_fixedDepthDensity
   (nu : ℕ → ℝ) (D q : ℕ) (P : Finset ℕ) :
   ∑ u ∈ P.powerset.filter (UpperRosserBoundarySet D q),
     ∏ p ∈ u, nu p =
     ∑ k ∈ Finset.range (P.card + 1),
     upperRosserBoundaryChainsFixedDepthDensity nu D q P k := by
  rw [sum_upperRosserBoundary_eq_sum_chains,
   sum_upperRosserBoundaryChains_by_depth]
  rfl

theorem upperRosserBoundaryDensity_div_eulerProduct_eq_sum_fixedDepthRelativeDensity
    (nu : ℕ → ℝ) (D q : ℕ) (P : Finset ℕ) :
    (∑ u ∈ P.powerset.filter (UpperRosserBoundarySet D q),
        ∏ p ∈ u, nu p) /
        ∏ p ∈ P, (1 - nu p) =
      ∑ k ∈ Finset.range (P.card + 1),
        upperRosserBoundaryChainsFixedDepthRelativeDensity nu D q P k := by
  rw [sum_upperRosserBoundary_eq_sum_fixedDepthDensity, Finset.sum_div]
  rfl

theorem factorial_mul_sum_powersetCard_prod_le_pow_sum
    {α : Type*} [DecidableEq α] (P : Finset α) (w : α → ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p) (ell : ℕ) :
    (ell.factorial : ℝ) * (∑ u ∈ P.powersetCard ell, ∏ p ∈ u, w p) ≤
     (∑ p ∈ P, w p) ^ ell := by
  induction P using Finset.induction generalizing ell with
  | empty =>
     cases ell with
     | zero => simp
     | succ n => rw [Finset.powersetCard_eq_empty.mpr (by simp)]; simp
  | @insert a P ha ih =>
     have hwa : 0 ≤ w a := hw a (by simp)
     have hwP : ∀ p ∈ P, 0 ≤ w p := fun p hp => hw p (by simp [hp])
     cases ell with
     | zero => simp
     | succ n =>
         rw [Finset.powersetCard_succ_insert ha]
         have hdisj : Disjoint (P.powersetCard n.succ)
             ((P.powersetCard n).image (insert a)) := by
           rw [Finset.disjoint_left]
           intro u hu hu'
           obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu'
           have hva : a ∈ insert a v := Finset.mem_insert_self a v
           exact ha ((Finset.mem_powersetCard.mp hu).1 hva)
         rw [Finset.sum_union hdisj]
         have himage :
             ∑ u ∈ (P.powersetCard n).image (insert a), ∏ p ∈ u, w p =
               w a * ∑ u ∈ P.powersetCard n, ∏ p ∈ u, w p := by
           rw [Finset.sum_image]
           · rw [Finset.mul_sum]
             apply Finset.sum_congr rfl
             intro u hu
             have hau : a ∉ u :=
               fun hau => ha ((Finset.mem_powersetCard.mp hu).1 hau)
             rw [Finset.prod_insert hau]
           · intro u hu v hv huv
             have hau : a ∉ u :=
               fun hau => ha ((Finset.mem_powersetCard.mp hu).1 hau)
             have hav : a ∉ v :=
               fun hav => ha ((Finset.mem_powersetCard.mp hv).1 hav)
             have h := congrArg (fun t => t.erase a) huv
             simpa [hau, hav] using h
         rw [himage]
         have ih_succ := ih hwP n.succ
         have ih_n := ih hwP n
         have hsum_nonneg : 0 ≤ ∑ p ∈ P, w p := Finset.sum_nonneg hwP
         calc
           (n.succ.factorial : ℝ) *
               ((∑ u ∈ P.powersetCard n.succ, ∏ p ∈ u, w p) +
                 w a * ∑ u ∈ P.powersetCard n, ∏ p ∈ u, w p)
               = (n.succ.factorial : ℝ) *
                   (∑ u ∈ P.powersetCard n.succ, ∏ p ∈ u, w p) +
                 (n.succ : ℝ) * w a *
                   ((n.factorial : ℝ) *
                     ∑ u ∈ P.powersetCard n, ∏ p ∈ u, w p) := by
                   rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
                   ring
           _ ≤ (∑ p ∈ P, w p) ^ n.succ +
                 (n.succ : ℝ) * w a * (∑ p ∈ P, w p) ^ n := by
                   exact add_le_add ih_succ
                     (mul_le_mul_of_nonneg_left ih_n
                       (mul_nonneg (Nat.cast_nonneg _) hwa))
           _ ≤ ((∑ p ∈ P, w p) + w a) ^ n.succ := by
                   have hpow := pow_add_mul_le_add_pow hsum_nonneg
                     (add_nonneg (mul_nonneg (by norm_num) hsum_nonneg) hwa) n.succ
                   rw [Nat.succ_sub_one] at hpow
                   simpa [mul_assoc, mul_left_comm, mul_comm] using hpow
           _ = (∑ p ∈ insert a P, w p) ^ n.succ := by
                   rw [Finset.sum_insert ha, add_comm]

theorem upperRosserSetWeight_pair_eq_euler_add_boundary
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqD : q < D) (hqmin : ∀ p ∈ s, q ≤ p) (nuq : ℝ) :
    upperRosserSetWeight D s +
        nuq * upperRosserSetWeight D (insert q s) =
      (1 - nuq) * upperRosserSetWeight D s +
        if UpperRosserBoundarySet D q s then nuq else 0 := by
  have hcard : (insert q s).card = s.card + 1 :=
    Finset.card_insert_of_notMem hqs
  by_cases hbase :
      s.prod id < D ∧ UpperRosserAdmissibleSet D s
  · by_cases heven : Even s.card
    · have hodd : ¬Even (insert q s).card := by
        rw [hcard, Nat.even_add_one]
        exact not_not_intro heven
      have hsD : (∏ p ∈ s, p) < D := by
        simpa only [id_eq] using hbase.1
      by_cases hins :
          (insert q s).prod id < D ∧
            UpperRosserAdmissibleSet D (insert q s)
      · have hinsD : (∏ p ∈ insert q s, p) < D := by
          simpa only [id_eq] using hins.1
        simp [upperRosserSetWeight, UpperRosserBoundarySet, hsD, hbase.2,
          heven, hinsD, hins.2, hodd]
        ring
      · have hins' :
            ¬((∏ p ∈ insert q s, p) < D ∧
              UpperRosserAdmissibleSet D (insert q s)) := by
          simpa only [id_eq] using hins
        simp [upperRosserSetWeight, UpperRosserBoundarySet, hsD, hbase.2,
          heven, hins']
    · have hinsEven : Even (insert q s).card := by
        rw [hcard, Nat.even_add_one]
        exact heven
      have hins :
          (insert q s).prod id < D ∧
            UpperRosserAdmissibleSet D (insert q s) :=
        ⟨prod_insert_min_lt_of_upperRosserAdmissibleSet_odd
            hqs hqprime hqD hqmin hbase.2 heven,
          upperRosserAdmissibleSet_insert_min_of_odd
            hqs hqmin hbase.2 heven⟩
      have hsD : (∏ p ∈ s, p) < D := by
        simpa only [id_eq] using hbase.1
      have hinsD : (∏ p ∈ insert q s, p) < D := by
        simpa only [id_eq] using hins.1
      simp [upperRosserSetWeight, UpperRosserBoundarySet, hsD, hbase.2,
        heven, hinsD, hins.2, hinsEven]
      ring
  · have hins :
        ¬((insert q s).prod id < D ∧
          UpperRosserAdmissibleSet D (insert q s)) := by
      intro hins
      apply hbase
      refine ⟨?_, upperRosserAdmissibleSet_of_insert_min hqs hqmin hins.2⟩
      exact lt_of_le_of_lt (by
        rw [Finset.prod_insert hqs]
        exact Nat.le_mul_of_pos_left (s.prod id) hqprime.pos) hins.1
    have hbase' :
        ¬((∏ p ∈ s, p) < D ∧ UpperRosserAdmissibleSet D s) := by
      simpa only [id_eq] using hbase
    have hins' :
        ¬((∏ p ∈ insert q s, p) < D ∧
          UpperRosserAdmissibleSet D (insert q s)) := by
      simpa only [id_eq] using hins
    simp [upperRosserSetWeight, UpperRosserBoundarySet, hbase', hins']

theorem upperRosserSetDensitySum_insert_eq_euler_add_boundary
    (nu : ℕ → ℝ) {D q : ℕ} {P : Finset ℕ} (hq : q ∉ P)
    (hqprime : q.Prime) (hqD : q < D) (hqmin : ∀ p ∈ P, q ≤ p) :
    upperRosserSetDensitySum nu D (insert q P) =
      (1 - nu q) * upperRosserSetDensitySum nu D P +
        nu q * ∑ s ∈ P.powerset.filter (UpperRosserBoundarySet D q),
          ∏ p ∈ s, nu p := by
  rw [upperRosserSetDensitySum_insert nu D q P hq]
  unfold upperRosserSetDensitySum
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  rw [upperRosserSetWeight_pair_eq_euler_add_boundary
    (fun h ↦ hq (Finset.mem_powerset.mp hs h)) hqprime hqD
    (fun p hp ↦ hqmin p (Finset.mem_powerset.mp hs hp)) (nu q)]
  by_cases hboundary : UpperRosserBoundarySet D q s
  · simp [hboundary]
    ring
  · simp [hboundary]
    ring

theorem upperRosserSetDensityRatio_insert
    (nu : ℕ → ℝ) {D q : ℕ} {P : Finset ℕ} (hq : q ∉ P)
    (hqprime : q.Prime) (hqD : q < D) (hqmin : ∀ p ∈ P, q ≤ p)
    (hqFactor : 1 - nu q ≠ 0)
    (hPFactor : (∏ p ∈ P, (1 - nu p)) ≠ 0) :
    upperRosserSetDensitySum nu D (insert q P) /
          ∏ p ∈ insert q P, (1 - nu p) =
      upperRosserSetDensitySum nu D P / ∏ p ∈ P, (1 - nu p) +
        (nu q / (1 - nu q)) *
          ((∑ s ∈ P.powerset.filter (UpperRosserBoundarySet D q),
              ∏ p ∈ s, nu p) /
            ∏ p ∈ P, (1 - nu p)) := by
  rw [upperRosserSetDensitySum_insert_eq_euler_add_boundary nu hq
      hqprime hqD hqmin,
    Finset.prod_insert hq]
  field_simp

theorem upperRosserSetDensityRatio_eq_one_add_sum_boundary
    (nu : ℕ → ℝ) {D : ℕ} (P : Finset ℕ) (hD : 1 < D)
    (hprime : ∀ p ∈ P, p.Prime) (hpD : ∀ p ∈ P, p < D)
    (hfactor : ∀ p ∈ P, 1 - nu p ≠ 0) :
    upperRosserSetDensitySum nu D P / ∏ p ∈ P, (1 - nu p) =
      1 + ∑ q ∈ P,
        (nu q / (1 - nu q)) *
          ((∑ s ∈ (P.filter (fun p => q < p)).powerset.filter
                (UpperRosserBoundarySet D q),
              ∏ p ∈ s, nu p) /
            ∏ p ∈ P.filter (fun p => q < p), (1 - nu p)) := by
  induction P using Finset.induction_on_min with
  | empty => simp [upperRosserSetDensitySum_empty nu hD]
  | @insert q P hqmin ih =>
      have hq : q ∉ P := by
        intro hqP
        have := hqmin q hqP
        omega
      have htail : (insert q P).filter (fun p => q < p) = P := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hp, hlt⟩
          · omega
          · exact hp
        · intro hp
          exact ⟨Or.inr hp, hqmin p hp⟩
      have hfilter (r : ℕ) (hr : r ∈ P) :
          (insert q P).filter (fun p => r < p) =
            P.filter (fun p => r < p) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hp, hlt⟩
          · have := hqmin r hr
            omega
          · exact ⟨hp, hlt⟩
        · rintro ⟨hp, hlt⟩
          exact ⟨Or.inr hp, hlt⟩
      have hrec := upperRosserSetDensityRatio_insert nu hq
        (hprime q (Finset.mem_insert_self q P))
        (hpD q (Finset.mem_insert_self q P))
        (fun p hp => Nat.le_of_lt (hqmin p hp))
        (hfactor q (Finset.mem_insert_self q P))
        (Finset.prod_ne_zero_iff.mpr (fun p hp =>
          hfactor p (Finset.mem_insert_of_mem hp)))
      rw [hrec]
      rw [ih (fun p hp => hprime p (Finset.mem_insert_of_mem hp))
        (fun p hp => hpD p (Finset.mem_insert_of_mem hp))
        (fun p hp => hfactor p (Finset.mem_insert_of_mem hp))]
      rw [Finset.sum_insert hq, htail]
      have hsum :
          (∑ r ∈ P,
            nu r / (1 - nu r) *
              ((∑ s ∈ ((insert q P).filter (fun p => r < p)).powerset.filter
                    (UpperRosserBoundarySet D r),
                  ∏ p ∈ s, nu p) /
                ∏ p ∈ (insert q P).filter (fun p => r < p), (1 - nu p))) =
          ∑ r ∈ P,
            nu r / (1 - nu r) *
              ((∑ s ∈ (P.filter (fun p => r < p)).powerset.filter
                    (UpperRosserBoundarySet D r),
                  ∏ p ∈ s, nu p) /
                ∏ p ∈ P.filter (fun p => r < p), (1 - nu p)) := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [hfilter r hr]
      rw [hsum]
      ring

theorem upperRosserSetDensityRatio_eq_one_add_sum_relativeBoundaryDepths
    (nu : ℕ → ℝ) {D : ℕ} (P : Finset ℕ) (hD : 1 < D)
    (hprime : ∀ p ∈ P, p.Prime) (hpD : ∀ p ∈ P, p < D)
    (hfactor : ∀ p ∈ P, 1 - nu p ≠ 0) :
    upperRosserSetDensitySum nu D P / ∏ p ∈ P, (1 - nu p) =
      1 + ∑ q ∈ P,
        (nu q / (1 - nu q)) *
          ∑ k ∈ Finset.range ((P.filter (fun p => q < p)).card + 1),
            upperRosserBoundaryChainsFixedDepthRelativeDensity nu D q
              (P.filter (fun p => q < p)) k := by
  rw [upperRosserSetDensityRatio_eq_one_add_sum_boundary
    nu P hD hprime hpD hfactor]
  apply congrArg (fun x : ℝ => 1 + x)
  apply Finset.sum_congr rfl
  intro q hq
  congr 1
  exact upperRosserBoundaryDensity_div_eulerProduct_eq_sum_fixedDepthRelativeDensity
    nu D q (P.filter (fun p => q < p))

private theorem upperRosserSetWeight_pair_nonneg
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqD : q < D) (hqmin : ∀ p ∈ s, q ≤ p) :
    0 ≤ upperRosserSetWeight D s + upperRosserSetWeight D (insert q s) := by
  -- Specialize the Euler-factor identity to unit density: only the boundary remains.
  have hpair := upperRosserSetWeight_pair_eq_euler_add_boundary
    hqs hqprime hqD hqmin (1 : ℝ)
  simp only [one_mul, sub_self, zero_mul, zero_add] at hpair
  rw [hpair]
  split_ifs <;> norm_num

private theorem sum_upperRosserSetWeight_nonneg
    {D : ℕ} {S : Finset ℕ} (hS : S.Nonempty)
    (hprime : ∀ p ∈ S, p.Prime) (hD : ∀ p ∈ S, p < D) :
    0 ≤ ∑ s ∈ S.powerset, upperRosserSetWeight D s := by
  let q := S.min' hS
  let T := S.erase q
  have hqS : q ∈ S := Finset.min'_mem S hS
  have hqT : q ∉ T := by simp [T]
  have hST : insert q T = S := Finset.insert_erase hqS
  have hdis : Disjoint T.powerset (T.powerset.image (insert q)) := by
    rw [Finset.disjoint_left]
    intro s hs hsi
    have hqnot : q ∉ s :=
      fun hqs ↦ hqT (Finset.mem_powerset.mp hs hqs)
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hsi
    exact hqnot (Finset.mem_insert_self q u)
  have hinj :
      Set.InjOn (insert q) (↑T.powerset : Set (Finset ℕ)) := by
    intro s hs u hu hsu
    have hqs : q ∉ s :=
      fun h ↦ hqT (Finset.mem_powerset.mp hs h)
    have hqu : q ∉ u :=
      fun h ↦ hqT (Finset.mem_powerset.mp hu h)
    have heq := congrArg (fun v : Finset ℕ ↦ v.erase q) hsu
    simpa [Finset.erase_insert, hqs, hqu] using heq
  rw [← hST, Finset.powerset_insert, Finset.sum_union hdis,
    Finset.sum_image hinj, ← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro s hs
  have hsubT : s ⊆ T := Finset.mem_powerset.mp hs
  have hqs : q ∉ s := fun h ↦ hqT (hsubT h)
  apply upperRosserSetWeight_pair_nonneg hqs (hprime q hqS) (hD q hqS)
  intro p hp
  exact Finset.min'_le S p (Finset.erase_subset q S (hsubT hp))

noncomputable def upperRosserWeight (P D d : ℕ) : ℝ :=
  if d ∈ P.divisors ∧ d < D ∧ UpperRosserAdmissible D d then
    if Even d.primeFactors.card then 1 else -1
  else 0

private theorem upperRosserWeight_prod_eq_setWeight {P D : ℕ}
    (hP : Squarefree P) {s : Finset ℕ} (hsub : s ⊆ P.primeFactors) :
    upperRosserWeight P D (s.prod id) = upperRosserSetWeight D s := by
  have hprime : ∀ p ∈ s, p.Prime := fun p hp ↦
    Nat.prime_of_mem_primeFactors (hsub hp)
  have hdiv : s.prod id ∈ P.divisors := by
    rw [Nat.mem_divisors]
    refine ⟨?_, hP.ne_zero⟩
    rw [← Nat.prod_primeFactors_of_squarefree hP]
    simpa only [id_eq] using
      Finset.prod_dvd_prod_of_subset s P.primeFactors id hsub
  have hpf : (s.prod id).primeFactors = s := by
    simpa only [id_eq] using Nat.primeFactors_prod hprime
  unfold upperRosserWeight upperRosserSetWeight UpperRosserAdmissible
  rw [hpf]
  simp only [hdiv, true_and]

theorem mainSum_upperRosserWeight_eq_setDensitySum
    (S : BoundingSieve) (D : ℕ) :
    S.mainSum (upperRosserWeight S.prodPrimes D) =
      upperRosserSetDensitySum S.nu D S.prodPrimes.primeFactors := by
  unfold BoundingSieve.mainSum upperRosserSetDensitySum
  rw [Internal.sum_divisors_eq_sum_primeFactors_powerset S.prodPrimes_squarefree]
  apply Finset.sum_congr rfl
  intro s hs
  have hsub : s ⊆ S.prodPrimes.primeFactors :=
    Finset.mem_powerset.mp hs
  have hprime : ∀ p ∈ s, p.Prime :=
    fun p hp ↦ Nat.prime_of_mem_primeFactors (hsub hp)
  have hdiv : s.prod id ∣ S.prodPrimes := by
    rw [← Nat.prod_primeFactors_of_squarefree S.prodPrimes_squarefree]
    simpa only [id_eq] using
      Finset.prod_dvd_prod_of_subset s S.prodPrimes.primeFactors id hsub
  have hpf : (s.prod id).primeFactors = s := by
    simpa only [id_eq] using Nat.primeFactors_prod hprime
  rw [upperRosserWeight_prod_eq_setWeight S.prodPrimes_squarefree hsub,
    ← S.prod_primeFactors_nu hdiv, hpf]

theorem abs_upperRosserWeight_le_one (P D d : ℕ) :
    |upperRosserWeight P D d| ≤ 1 := by
  unfold upperRosserWeight
  split
  · split <;> norm_num
  · norm_num

theorem upperRosserWeight_hasUpperLevelSupport (P D : ℕ) :
    HasUpperLevelSupport P D (upperRosserWeight P D) := by
  intro d hd hD
  unfold upperRosserWeight
  simp [hD]

def IsUpperRosserCertificate (P D : ℕ) : Prop :=
  IsUpperMoebiusOn P (upperRosserWeight P D)

theorem upperRosserWeight_certificate {P D : ℕ} (hP : Squarefree P)
    (hP0 : P ≠ 0) (hD1 : 1 < D) (hD : ∀ p ∈ P.primeFactors, p < D) :
    IsUpperRosserCertificate P D := by
  intro n hn
  have hnSquarefree : Squarefree n := Squarefree.squarefree_of_dvd hn hP
  rw [Internal.sum_divisors_eq_sum_primeFactors_powerset hnSquarefree]
  by_cases hn1 : n = 1
  · subst n
    simp [upperRosserWeight, UpperRosserAdmissible,
      UpperRosserAdmissibleSet, hP0, hD1]
  · rw [if_neg hn1]
    have hnFactors : n.primeFactors.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      rcases Nat.primeFactors_eq_empty.mp hempty with hn0 | hn_one
      · exact hnSquarefree.ne_zero hn0
      · exact hn1 hn_one
    have hsub : n.primeFactors ⊆ P.primeFactors :=
      Nat.primeFactors_mono hn hP0
    calc
      0 ≤ ∑ s ∈ n.primeFactors.powerset, upperRosserSetWeight D s :=
        sum_upperRosserSetWeight_nonneg hnFactors
          (fun p hp ↦ Nat.prime_of_mem_primeFactors hp)
          (fun p hp ↦ hD p (hsub hp))
      _ = ∑ s ∈ n.primeFactors.powerset,
          upperRosserWeight P D (s.prod id) := by
        apply Finset.sum_congr rfl
        intro s hs
        symm
        exact upperRosserWeight_prod_eq_setWeight hP
          ((Finset.mem_powerset.mp hs).trans hsub)

theorem upperRosserWeight_divisor_sum {P D n : ℕ}
    (hcert : IsUpperRosserCertificate P D) (hn : n ∣ P) :
    (if n = 1 then 1 else 0) ≤
      ∑ d ∈ n.divisors, upperRosserWeight P D d :=
  hcert n hn

theorem siftedSum_le_mainSum_add_upperErrSum_upperRosser
    {S : BoundingSieve} (D : ℕ)
    (hcert : IsUpperRosserCertificate S.prodPrimes D) :
    S.siftedSum ≤
      S.totalMass * S.mainSum (upperRosserWeight S.prodPrimes D) +
        upperErrSum S D (upperRosserWeight S.prodPrimes D) :=
  siftedSum_le_mainSum_add_upperErrSum_of_upperMoebiusOn D
    (upperRosserWeight S.prodPrimes D) hcert
    (upperRosserWeight_hasUpperLevelSupport S.prodPrimes D)

end MathlibNt.SieveTheory.LinearSieve

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma141ElementaryMass
section

open scoped Classical BigOperators
open Finset

namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple

noncomputable def suzukiElementaryMass (S : BoundingSieve) (n z : ℕ) : ℝ :=
  ∑ t ∈ (suzukiSupportedBelow S z).powersetCard n,
    ∏ p ∈ t, S.nu p

private theorem nu_nonneg_of_mem_primeFactors (S : BoundingSieve) {p : ℕ}
    (hp : p ∈ S.prodPrimes.primeFactors) : 0 ≤ S.nu p := by
  exact (S.nu_pos_of_prime p (Nat.prime_of_mem_primeFactors hp)
    (Nat.mem_primeFactors.mp hp).2.1).le

private theorem elementaryMass_recurrence (S : BoundingSieve) (n z : ℕ) :
    suzukiElementaryMass S (n + 1) z =
      ∑ p ∈ suzukiSupportedBelow S z,
        S.nu p * suzukiElementaryMass S n p := by
  induction z with
  | zero =>
      unfold suzukiElementaryMass
      have hs : suzukiSupportedBelow S 0 = ∅ := by
        ext p
        simp [suzukiSupportedBelow]
      rw [hs, powersetCard_eq_empty.mpr (by simp)]
      simp
  | succ z ih =>
      by_cases hz : z ∈ S.prodPrimes.primeFactors
      · have hs : suzukiSupportedBelow S (z + 1) =
            insert z (suzukiSupportedBelow S z) := by
          ext p
          simp only [suzukiSupportedBelow, mem_filter, mem_insert]
          constructor
          · rintro ⟨hpP, hpz⟩
            rcases Nat.lt_succ_iff.mp hpz with hle
            rcases eq_or_lt_of_le hle with rfl | hlt
            · exact Or.inl rfl
            · exact Or.inr ⟨hpP, hlt⟩
          · rintro (rfl | ⟨hpP, hpz⟩)
            · exact ⟨hz, Nat.lt_succ_self _⟩
            · exact ⟨hpP, hpz.trans (Nat.lt_succ_self z)⟩
        have hnot : z ∉ suzukiSupportedBelow S z := by
          simp [suzukiSupportedBelow]
        unfold suzukiElementaryMass at ih
        unfold suzukiElementaryMass
        rw [hs, powersetCard_succ_insert hnot n]
        rw [sum_union]
        · rw [sum_insert hnot, ih]
          rw [sum_image]
          · have hsum :
                (∑ x ∈ powersetCard n (suzukiSupportedBelow S z),
                  ∏ p ∈ insert z x, S.nu p) =
                S.nu z * (∑ x ∈ powersetCard n (suzukiSupportedBelow S z),
                  ∏ p ∈ x, S.nu p) := by
              rw [Finset.mul_sum]
              apply sum_congr rfl
              intro x hx
              have hzx : z ∉ x := fun hzx =>
                hnot ((mem_powersetCard.mp hx).1 hzx)
              rw [prod_insert hzx]
            rw [hsum]
            ring
          · intro a ha b hb hab
            have hza : z ∉ a := fun hza =>
              hnot ((mem_powersetCard.mp ha).1 hza)
            have hzb : z ∉ b := fun hzb =>
              hnot ((mem_powersetCard.mp hb).1 hzb)
            have h := congrArg (fun t : Finset ℕ => t.erase z) hab
            simpa [hza, hzb] using h
        · rw [disjoint_left]
          intro t htold htnew
          rw [mem_powersetCard] at htold
          rw [mem_image] at htnew
          rcases htnew with ⟨u, hu, rfl⟩
          exact hnot (htold.1 (mem_insert_self z u))
      · have hs : suzukiSupportedBelow S (z + 1) =
            suzukiSupportedBelow S z := by
          ext p
          simp only [suzukiSupportedBelow, mem_filter]
          constructor
          · rintro ⟨hpP, hpz⟩
            have hpne : p ≠ z := fun h => hz (h ▸ hpP)
            exact ⟨hpP, lt_of_le_of_ne (Nat.lt_succ_iff.mp hpz) hpne⟩
          · rintro ⟨hpP, hpz⟩
            exact ⟨hpP, hpz.trans (Nat.lt_succ_self z)⟩
        unfold suzukiElementaryMass at ih ⊢
        rw [hs]
        exact ih

private theorem elementaryMass_nonneg (S : BoundingSieve) (n z : ℕ) :
    0 ≤ suzukiElementaryMass S n z := by
  unfold suzukiElementaryMass
  apply sum_nonneg
  intro t ht
  apply prod_nonneg
  intro p hp
  have htSub := (mem_powersetCard.mp ht).1 hp
  exact nu_nonneg_of_mem_primeFactors S (mem_filter.mp htSub).1

private theorem sourceDiscreteEuler_le_one (S : BoundingSieve) (z : ℕ) :
    sourceDiscreteEuler S z ≤ 1 := by
  unfold sourceDiscreteEuler
  apply prod_le_one₀
  · intro p hp
    have hpP := (mem_filter.mp hp).1
    have hlt := S.nu_lt_one_of_prime p (Nat.prime_of_mem_primeFactors hpP)
      (Nat.mem_primeFactors.mp hpP).2.1
    linarith
  · intro p hp
    have hnu := nu_nonneg_of_mem_primeFactors S (mem_filter.mp hp).1
    linarith

theorem suzukiSourceV_le_elementaryMass
    (S : BoundingSieve) (n D z : ℕ) :
    suzukiSourceV S n D z ≤ suzukiElementaryMass S n z := by
  induction n using Nat.twoStepInduction generalizing D z with
  | zero =>
      simp [suzukiSourceV, suzukiElementaryMass]
  | one =>
      rw [suzukiSourceV_one, elementaryMass_recurrence S 0 z]
      have hsub :
          (suzukiSupportedBelow S z).filter (fun p => D ≤ p ^ 3) ⊆
            suzukiSupportedBelow S z := filter_subset _ _
      calc
        (∑ p ∈ (suzukiSupportedBelow S z).filter (fun p => D ≤ p ^ 3),
            S.nu p * sourceDiscreteEuler S p) ≤
            ∑ p ∈ (suzukiSupportedBelow S z).filter (fun p => D ≤ p ^ 3),
              S.nu p * suzukiElementaryMass S 0 p := by
                apply sum_le_sum
                intro p hp
                have hpP := (mem_filter.mp (mem_filter.mp hp).1).1
                have hnu := nu_nonneg_of_mem_primeFactors S hpP
                have he := sourceDiscreteEuler_le_one S p
                simpa [suzukiElementaryMass, suzukiSupportedBelow] using
                  (mul_le_mul_of_nonneg_left he hnu)
        _ ≤ ∑ p ∈ suzukiSupportedBelow S z,
              S.nu p * suzukiElementaryMass S 0 p := by
                apply sum_le_sum_of_subset_of_nonneg hsub
                intro p hp _
                exact mul_nonneg
                  (nu_nonneg_of_mem_primeFactors S (mem_filter.mp hp).1)
                  (elementaryMass_nonneg S 0 p)
  | more n ih0 ih1 =>
      rw [suzukiSourceV_succ_of_pos S (n := n + 1) (by omega)]
      rw [elementaryMass_recurrence S (n + 1) z]
      have hsub :
          suzukiSourceOuterCarrier (n + 2) D z S.prodPrimes.primeFactors ⊆
            suzukiSupportedBelow S z := by
        intro p hp
        exact (mem_filter.mp hp).1
      calc
        (∑ p ∈ suzukiSourceOuterCarrier (n + 2) D z S.prodPrimes.primeFactors,
            S.nu p * suzukiSourceV S (n + 1) (D ⌈/⌉ p) p) ≤
            ∑ p ∈ suzukiSourceOuterCarrier (n + 2) D z S.prodPrimes.primeFactors,
              S.nu p * suzukiElementaryMass S (n + 1) p := by
                apply sum_le_sum
                intro p hp
                exact mul_le_mul_of_nonneg_left (ih1 (D := D ⌈/⌉ p) (z := p))
                  (nu_nonneg_of_mem_primeFactors S (mem_filter.mp (mem_filter.mp hp).1).1)
        _ ≤ ∑ p ∈ suzukiSupportedBelow S z,
              S.nu p * suzukiElementaryMass S (n + 1) p := by
                apply sum_le_sum_of_subset_of_nonneg hsub
                intro p hp _
                exact mul_nonneg
                  (nu_nonneg_of_mem_primeFactors S (mem_filter.mp hp).1)
                  (elementaryMass_nonneg S (n + 1) p)

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma141Factorial
section

open scoped Classical BigOperators
open Finset

namespace MathlibNt.SieveTheory

open SwitchingPrinciple

theorem suzukiElementaryMass_le_pow_div_factorial
    (S : BoundingSieve) (n z : ℕ) :
    suzukiElementaryMass S n z ≤
      (∑ p ∈ suzukiSupportedBelow S z, S.nu p) ^ n / n.factorial := by
  have hnu : ∀ p ∈ suzukiSupportedBelow S z, 0 ≤ S.nu p := by
    intro p hp
    have hpP := (mem_filter.mp hp).1
    exact (S.nu_pos_of_prime p (Nat.prime_of_mem_primeFactors hpP)
      (Nat.mem_primeFactors.mp hpP).2.1).le
  have hmul := LinearSieve.factorial_mul_sum_powersetCard_prod_le_pow_sum
    (suzukiSupportedBelow S z) S.nu hnu n
  have hfac : (0 : ℝ) < n.factorial := by positivity
  unfold suzukiElementaryMass
  apply (le_div_iff₀ hfac).2
  simpa [mul_comm] using hmul

theorem suzukiSourceV_le_pow_div_factorial
    (S : BoundingSieve) (n D z : ℕ) :
    suzukiSourceV S n D z ≤
      (∑ p ∈ suzukiSupportedBelow S z, S.nu p) ^ n / n.factorial :=
  (suzukiSourceV_le_elementaryMass S n D z).trans
    (suzukiElementaryMass_le_pow_div_factorial S n z)

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma142InfiniteTail
section

open scoped BigOperators

namespace MathlibNt.SieveTheory

theorem suzuki_lemma14_2_infinite_tail
    (x : ℝ) (M : ℕ) (hx : 0 ≤ x) :
    x ^ M / M.factorial ≤
        (∑' n : ℕ, if M ≤ n then x ^ n / n.factorial else 0) ∧
      (∑' n : ℕ, if M ≤ n then x ^ n / n.factorial else 0) ≤
        x ^ M / M.factorial * Real.exp x := by
  let term : ℕ → ℝ := fun n => x ^ n / n.factorial
  let s : Set ℕ := {n | M ≤ n}
  let e : ℕ ≃ s :=
    { toFun := fun k => ⟨M + k, Nat.le_add_right M k⟩
      invFun := fun n => n.1 - M
      left_inv := by
        intro k
        simp
      right_inv := by
        intro n
        apply Subtype.ext
        exact Nat.add_sub_of_le n.2 }
  have htail :
      (∑' n : ℕ, if M ≤ n then term n else 0) =
        ∑' k : ℕ, term (M + k) := by
    calc
      (∑' n : ℕ, if M ≤ n then term n else 0) =
          ∑' n : ℕ, s.indicator term n := by
            congr 1
            funext n
            classical
            by_cases h : M ≤ n <;> simp [s, h]
      _ = ∑' n : s, term n := (tsum_subtype s term).symm
      _ = ∑' k : ℕ, term (e k) :=
        (e.tsum_eq (fun n : s => term n.1)).symm
      _ = ∑' k : ℕ, term (M + k) := by
        congr 1
  have hterm : Summable term := Real.summable_pow_div_factorial x
  have hshift : Summable (fun k : ℕ => term (M + k)) :=
    hterm.comp_injective (fun _ _ h => Nat.add_left_cancel h)
  have hfactorial (k : ℕ) :
      (M.factorial : ℝ) * k.factorial ≤ (M + k).factorial := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos (M + k))
      (Nat.factorial_mul_factorial_dvd_factorial_add M k)
  have hpoint (k : ℕ) :
      term (M + k) ≤ (x ^ M / M.factorial) * (x ^ k / k.factorial) := by
    change x ^ (M + k) / (M + k).factorial ≤
      (x ^ M / M.factorial) * (x ^ k / k.factorial)
    rw [pow_add, div_mul_div_comm]
    apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < (M + k).factorial)
      (by positivity : (0 : ℝ) < M.factorial * k.factorial)).2
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_left (hfactorial k)
        (mul_nonneg (pow_nonneg hx M) (pow_nonneg hx k))
  have hexp : HasSum (fun k : ℕ => x ^ k / k.factorial) (Real.exp x) := by
    simpa [Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp x)
  have hscaled :
      HasSum (fun k : ℕ => (x ^ M / M.factorial) * (x ^ k / k.factorial))
        (x ^ M / M.factorial * Real.exp x) :=
    hexp.mul_left (x ^ M / M.factorial)
  constructor
  · rw [show (∑' n : ℕ, if M ≤ n then x ^ n / n.factorial else 0) =
        ∑' k : ℕ, term (M + k) by simpa [term] using htail]
    simpa [term] using
      hshift.le_tsum 0 (fun k hk => by positivity)
  · rw [show (∑' n : ℕ, if M ≤ n then x ^ n / n.factorial else 0) =
        ∑' k : ℕ, term (M + k) by simpa [term] using htail]
    calc
      (∑' k : ℕ, term (M + k)) ≤
          ∑' k : ℕ, (x ^ M / M.factorial) * (x ^ k / k.factorial) :=
        hshift.tsum_le_tsum hpoint hscaled.summable
      _ = x ^ M / M.factorial * Real.exp x := hscaled.tsum_eq

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma143UniformTailCore
section

open scoped Classical BigOperators
open Finset Set

namespace MathlibNt.SieveTheory

noncomputable def suzukiExponentialTail (L : ℝ) (M : ℕ) : ℝ :=
  ∑' n : ℕ, if M ≤ n then L ^ n / (n.factorial : ℝ) else 0

def SuzukiLemma141Majorant (S : BoundingSieve) (D z : ℕ) (L : ℝ) : Prop :=
  ∀ n : ℕ, suzukiSourceV S n D z ≤ L ^ n / (n.factorial : ℝ)

theorem suzukiActualT_le_exponentialTail_of_support
    (S : BoundingSieve) {N D z M : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (hzero : ∀ n : ℕ, n < M → suzukiSourceV S n D z = 0)
    (h141 : SuzukiLemma141Majorant S D z L) :
    suzukiActualT S N D z ≤ suzukiExponentialTail L M := by
  rw [suzukiActualT_eq_parity_sum]
  let f : ℕ → ℝ := fun n =>
    if M ≤ n then L ^ n / (n.factorial : ℝ) else 0
  have hf : Summable f := by
    have hfull : Summable (fun n : ℕ => L ^ n / (n.factorial : ℝ)) :=
      Real.summable_pow_div_factorial L
    have hi := hfull.indicator (Set.Ici M)
    apply hi.congr
    intro n
    by_cases hMn : M ≤ n
    · have hnmem : n ∈ Set.Ici M := hMn
      simp [f, Set.indicator, hnmem, hMn]
    · have hnmem : n ∉ Set.Ici M := by simpa using hMn
      simp [f, Set.indicator, hnmem, hMn]
  calc
    (∑ n ∈ suzukiActualParityCarrier N, suzukiSourceV S n D z) =
        ∑ n ∈ suzukiActualParityCarrier N,
          (if M ≤ n then suzukiSourceV S n D z else 0) := by
      apply Finset.sum_congr rfl
      intro n hn
      by_cases hMn : M ≤ n
      · simp [hMn]
      · rw [if_neg hMn, hzero n (Nat.lt_of_not_ge hMn)]
    _ ≤ ∑ n ∈ suzukiActualParityCarrier N, f n := by
      apply Finset.sum_le_sum
      intro n hn
      by_cases hMn : M ≤ n
      · simpa [f, hMn] using h141 n
      · simp [f, hMn]
    _ ≤ ∑' n : ℕ, f n := by
      apply hf.sum_le_tsum (suzukiActualParityCarrier N)
      intro n hn
      by_cases hMn : M ≤ n
      · simp only [f, if_pos hMn]
        exact div_nonneg (pow_nonneg hL n) (by positivity)
      · simp [f, hMn]
    _ = suzukiExponentialTail L M := by
      simp only [suzukiExponentialTail, f]

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma143NatCeilSupport
section

open scoped Classical BigOperators
open Finset Set

namespace MathlibNt.SieveTheory

open SwitchingPrinciple

private theorem nat_pow_lt_of_lt_rpow_one_div
    {p D m : ℕ} {s : ℝ} (hD : 1 < D) (hs : 0 < s)
    (hp : (p : ℝ) < (D : ℝ) ^ (1 / s)) (hp1 : 1 ≤ p)
    (hm : (m : ℝ) ≤ s) :
    p ^ m < D := by
  have hbase : (1 : ℝ) ≤ p := by exact_mod_cast hp1
  have hmono : (p : ℝ) ^ (m : ℝ) ≤ (p : ℝ) ^ s :=
    Real.rpow_le_rpow_of_exponent_le hbase hm
  have hstrict :
      (p : ℝ) ^ s < ((D : ℝ) ^ (1 / s)) ^ s :=
    Real.rpow_lt_rpow (by positivity) hp hs
  have hD0 : (0 : ℝ) ≤ D := by positivity
  rw [← Real.rpow_mul hD0] at hstrict
  have hs0 : s ≠ 0 := ne_of_gt hs
  have hone : (1 / s) * s = (1 : ℝ) := by field_simp
  rw [hone, Real.rpow_one] at hstrict
  have hcast : ((p ^ m : ℕ) : ℝ) < (D : ℝ) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast]
    exact hmono.trans_lt hstrict
  exact_mod_cast hcast

theorem suzukiSourceLowerCarrier_rpow_eq_empty
    (S : BoundingSieve) {n D : ℕ} {s : ℝ}
    (hD : 1 < D) (hs : 0 < s) (hns : (n : ℝ) + 2 ≤ s) :
    (suzukiSupportedBelowPowerReal S ((D : ℝ) ^ (1 / s))).filter
        (fun p => D ≤ p ^ (n + 2)) = ∅ := by
  ext p
  constructor
  · intro hp
    simp only [Finset.mem_filter, suzukiSupportedBelowPowerReal] at hp
    rcases hp with ⟨⟨hpP, hplt⟩, hDpow⟩
    have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hpP
    have hpowlt : p ^ (n + 2) < D :=
      nat_pow_lt_of_lt_rpow_one_div hD hs hplt hpPrime.one_le (by
        exact_mod_cast hns)
    omega
  · intro hp
    simp at hp

theorem suzukiSourceOuterCarrier_rpow_eq_empty
    (S : BoundingSieve) {n D : ℕ} {s : ℝ}
    (hD : 1 < D) (hs : 0 < s) (hns : (n : ℝ) + 2 ≤ s) :
    suzukiSourceOuterCarrierPowerReal n D ((D : ℝ) ^ (1 / s))
        S.prodPrimes.primeFactors = ∅ := by
  have hempty := suzukiSourceLowerCarrier_rpow_eq_empty S hD hs hns
  ext prime
  constructor
  · intro hp
    have hpLower : prime ∈
        (suzukiSupportedBelowPowerReal S ((D : ℝ) ^ (1 / s))).filter
          (fun p => D ≤ p ^ (n + 2)) :=
      Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩
    rw [hempty] at hpLower
    exact hpLower
  · intro hp
    simp at hp

theorem suzukiSourceV_eq_zero_below_natCeil_rpow
    (S : BoundingSieve) {n D z : ℕ} {s : ℝ}
    (hD : 1 < D) (hs : 2 ≤ s)
    (hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊)
    (hn : n ≤ ⌊s - 2⌋₊) :
    suzukiSourceV S n D z = 0 := by
  have hs0 : 0 < s := by linarith
  have hfloor : (⌊s - 2⌋₊ : ℝ) ≤ s - 2 :=
    Nat.floor_le (sub_nonneg.mpr hs)
  have hns : (n : ℝ) + 2 ≤ s := by
    have hcast : (n : ℝ) ≤ (⌊s - 2⌋₊ : ℕ) := by exact_mod_cast hn
    linarith
  cases n with
  | zero => rfl
  | succ k =>
      cases k with
      | zero =>
          rw [suzukiSourceV_one]
          rw [suzukiSourceBaseCarrier_natCeil_eq_powerReal S D
            (natCast_rpow_one_div_pos (by omega : 0 < D) s) hz]
          have hempty := suzukiSourceLowerCarrier_rpow_eq_empty
            (S := S) (n := 1) hD hs0 (by simpa using hns)
          rw [hempty]
          simp
      | succ k =>
          rw [suzukiSourceV_succ_natCeil_rpow_eq S
            (n := k + 1) (D := D) (z := z) (s := s)
            (by omega) (by omega) hz]
          have hempty := suzukiSourceOuterCarrier_rpow_eq_empty
            (S := S) (n := k + 2) hD hs0 (by
              norm_num at hns ⊢
              linarith)
          rw [hempty]
          simp

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma143FullTail
section

open scoped Classical BigOperators
open Finset

namespace MathlibNt.SieveTheory

open SwitchingPrinciple

noncomputable def suzukiSourceL (z K : ℝ) : ℝ :=
  Real.log (Real.log z / Real.log 2) +
    Real.log (1 + K / Real.log 2)

theorem suzukiPrimeMassBelow_natCast (S : BoundingSieve) (z : ℕ) :
    (∑ p ∈ suzukiSupportedBelow S z, S.nu p) =
      suzukiPrimeMassBelow S (z : ℝ) := by
  unfold suzukiSupportedBelow suzukiPrimeMassBelow
  congr 1
  ext p
  simp

theorem suzukiLemma14_1_pointwise_of_localProduct
    (S : BoundingSieve) {K : ℝ} (n D z : ℕ)
    (hlocal : HasDimensionOneLocalProductBound S K)
    (hz : 2 ≤ z) :
    suzukiSourceV S n D z ≤
      suzukiSourceL (z : ℝ) K ^ n / (n.factorial : ℝ) := by
  let A : ℝ := ∑ p ∈ suzukiSupportedBelow S z, S.nu p
  have hA : 0 ≤ A := by
    apply Finset.sum_nonneg
    intro p hp
    have hpP := (Finset.mem_filter.mp hp).1
    exact (S.nu_pos_of_prime p (Nat.prime_of_mem_primeFactors hpP)
      (Nat.mem_primeFactors.mp hpP).2.1).le
  have hzR : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hAL : A ≤ suzukiSourceL (z : ℝ) K := by
    dsimp only [A]
    rw [suzukiPrimeMassBelow_natCast S z]
    exact lemmaFourteenOne_localProduct_mass hlocal hzR
  have hpow : A ^ n ≤ suzukiSourceL (z : ℝ) K ^ n := by
    exact pow_le_pow_left₀ hA hAL n
  exact (suzukiSourceV_le_pow_div_factorial S n D z).trans
    (div_le_div_of_nonneg_right hpow (by positivity))

theorem suzukiLemma14_3_natCeil_uniform_explicit
    (S : BoundingSieve) {N D z : ℕ} {s K : ℝ}
    (hlocal : HasDimensionOneLocalProductBound S K)
    (hD : 1 < D) (hs : 2 ≤ s)
    (hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊) :
    suzukiActualT S N D z ≤
      suzukiSourceL (z : ℝ) K ^ (⌊s - 2⌋₊ + 1) /
          ((⌊s - 2⌋₊ + 1).factorial : ℝ) *
        Real.exp (suzukiSourceL (z : ℝ) K) := by
  let L := suzukiSourceL (z : ℝ) K
  let M := ⌊s - 2⌋₊ + 1
  have hs0 : 0 < s := by linarith
  have hDreal : (1 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hpow_gt_one : (1 : ℝ) < (D : ℝ) ^ (1 / s) := by
    exact Real.one_lt_rpow hDreal (one_div_pos.mpr hs0)
  have hzgt : 1 < z := by
    rw [hz, Nat.lt_ceil]
    simpa [one_div] using hpow_gt_one
  have hz2 : 2 ≤ z := by omega
  have hL : 0 ≤ L := by
    let A : ℝ := ∑ p ∈ suzukiSupportedBelow S z, S.nu p
    have hA : 0 ≤ A := by
      apply Finset.sum_nonneg
      intro p hp
      have hpP := (Finset.mem_filter.mp hp).1
      exact (S.nu_pos_of_prime p (Nat.prime_of_mem_primeFactors hpP)
        (Nat.mem_primeFactors.mp hpP).2.1).le
    have hzR : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz2
    have hAL : A ≤ L := by
      dsimp only [A, L]
      rw [suzukiPrimeMassBelow_natCast S z]
      exact lemmaFourteenOne_localProduct_mass hlocal hzR
    exact hA.trans hAL
  have htail : suzukiActualT S N D z ≤ suzukiExponentialTail L M := by
    apply suzukiActualT_le_exponentialTail_of_support S hL
    · intro n hn
      dsimp only [M] at hn
      exact suzukiSourceV_eq_zero_below_natCeil_rpow S hD hs hz (by omega)
    · intro n
      dsimp only [L]
      exact suzukiLemma14_1_pointwise_of_localProduct S n D z hlocal hz2
  have hexp :
      suzukiExponentialTail L M ≤
        L ^ M / (M.factorial : ℝ) * Real.exp L := by
    exact (suzuki_lemma14_2_infinite_tail L M hL).2
  exact htail.trans hexp

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma143LogExponent
section

open scoped Classical BigOperators

namespace MathlibNt.SieveTheory

theorem exp_nat_mul_log_sub_nat_le_factorial
    (m : ℕ) (hm : 0 < m) :
    Real.exp ((m : ℝ) * Real.log (m : ℝ) - (m : ℝ)) ≤
      (m.factorial : ℝ) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlogm : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1
  have hlog2pi : 0 ≤ Real.log (2 * Real.pi) := by
    apply Real.log_nonneg
    have hpi := Real.two_le_pi
    linarith
  have hmain :
      (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) ≤
        Real.log (m.factorial : ℝ) := by
    calc
      (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) ≤
          (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) +
            Real.log (m : ℝ) / 2 + Real.log (2 * Real.pi) / 2 := by
        linarith
      _ ≤ Real.log (m.factorial : ℝ) :=
        Stirling.le_log_factorial_stirling (Nat.ne_of_gt hm)
  rw [← Real.exp_log (show (0 : ℝ) < (m.factorial : ℝ) by positivity)]
  exact Real.exp_le_exp.mpr hmain

theorem pow_div_factorial_mul_exp_le_logExponent
    {L T : ℝ} {M : ℕ} (hL : 0 < L) (hM : 0 < M)
    (hT : T ≤ L ^ M / (M.factorial : ℝ) * Real.exp L) :
    T ≤ Real.exp
      (L + (M : ℝ) * (1 + Real.log L - Real.log (M : ℝ))) := by
  have hfac := exp_nat_mul_log_sub_nat_le_factorial M hM
  have hpow0 : 0 ≤ L ^ M := pow_nonneg hL.le M
  have hquot :
      L ^ M / (M.factorial : ℝ) ≤
        L ^ M /
          Real.exp ((M : ℝ) * Real.log (M : ℝ) - (M : ℝ)) :=
    div_le_div_of_nonneg_left hpow0 (Real.exp_pos _) hfac
  have hmul := mul_le_mul_of_nonneg_right hquot (Real.exp_pos L).le
  calc
    T ≤ L ^ M / (M.factorial : ℝ) * Real.exp L := hT
    _ ≤ L ^ M /
          Real.exp ((M : ℝ) * Real.log (M : ℝ) - (M : ℝ)) *
        Real.exp L := hmul
    _ = Real.exp
          (L + (M : ℝ) * (1 + Real.log L - Real.log (M : ℝ))) := by
      have hpowexp : L ^ M = Real.exp ((M : ℝ) * Real.log L) := by
        calc
          L ^ M = Real.exp (Real.log L) ^ M := by rw [Real.exp_log hL]
          _ = Real.exp ((M : ℝ) * Real.log L) :=
            (Real.exp_nat_mul (Real.log L) M).symm
      rw [hpowexp, ← Real.exp_sub, ← Real.exp_add]
      congr 1
      ring

theorem floorTail_le_claim145_logExponent
    {s L T : ℝ} (hL : 0 < L)
    (hlarge : Real.exp 1 * L ≤ s - 2)
    (hT : T ≤
      L ^ (⌊s - 2⌋₊ + 1) /
          (((⌊s - 2⌋₊ + 1).factorial : ℕ) : ℝ) * Real.exp L) :
    T ≤ Real.exp
      (L + (s - 2) * (1 + Real.log L - Real.log (s - 2))) := by
  let M : ℕ := ⌊s - 2⌋₊ + 1
  have hM : 0 < M := by simp [M]
  have hbasePos : 0 < Real.exp 1 * L := mul_pos (Real.exp_pos _) hL
  have hx : 0 < s - 2 := hbasePos.trans_le hlarge
  have hfloorNonneg : 0 ≤ s - 2 := hx.le
  have hxM : s - 2 < (M : ℝ) := by
    simpa [M, Nat.cast_add, Nat.cast_one] using
      (Nat.lt_floor_add_one (s - 2))
  have hMreal : 0 < (M : ℝ) := by exact_mod_cast hM
  have hlogxM : Real.log (s - 2) ≤ Real.log (M : ℝ) := by
    exact (Real.strictMonoOn_log hx hMreal hxM).le
  have hprodPos : 0 < Real.exp 1 * L := hbasePos
  have hlogLarge :
      Real.log (Real.exp 1 * L) ≤ Real.log (s - 2) :=
    Real.strictMonoOn_log.monotoneOn hprodPos hx hlarge
  have hlogProd :
      Real.log (Real.exp 1 * L) = 1 + Real.log L := by
    rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hL), Real.log_exp]
  have hcoef : 1 + Real.log L - Real.log (s - 2) ≤ 0 := by
    rw [hlogProd] at hlogLarge
    linarith
  have hMlog :
      (M : ℝ) * (1 + Real.log L - Real.log (M : ℝ)) ≤
        (M : ℝ) * (1 + Real.log L - Real.log (s - 2)) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left hlogxM _) hMreal.le
  have hfloorError :
      (M : ℝ) * (1 + Real.log L - Real.log (s - 2)) ≤
        (s - 2) * (1 + Real.log L - Real.log (s - 2)) :=
    mul_le_mul_of_nonpos_right hxM.le hcoef
  have hexact :
      T ≤ Real.exp
        (L + (M : ℝ) * (1 + Real.log L - Real.log (M : ℝ))) := by
    apply pow_div_factorial_mul_exp_le_logExponent hL hM
    simpa [M] using hT
  exact hexact.trans (Real.exp_le_exp.mpr
    (add_le_add le_rfl (hMlog.trans hfloorError)))

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiCaseIILambdaShortInterval
section

open scoped Classical BigOperators Interval
open MeasureTheory Set

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

theorem lambda_three_le_perturb_three_mul_lambda_caseII
    {H : Section13HatLayers} {D d s : ℝ}
    (hH : Section13HatContract H 2) (hD : 1 < D) (_hd : 0 ≤ d)
    (hs : 0 < s) (hs3 : s ≤ 3) :
    lambda H .plus D d 0 3 ≤
      perturbation D d 0 3 * lambda H .plus D d 0 s := by
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hbase : 1 ≤ 1 + s ^ d / Real.log D := by
    have hquot : 0 ≤ s ^ d / Real.log D :=
      div_nonneg (Real.rpow_nonneg hs.le d) hlogD.le
    linarith
  have hpert_s : 1 ≤ perturbation D d 0 s := by
    rw [perturbation]
    norm_num
    exact Real.one_le_rpow hbase hs.le
  have hpert3 : 0 ≤ perturbation D d 0 3 := by
    rw [perturbation]
    positivity
  rw [lambda_eq_perturb_mul_weightedHat,
      lambda_eq_perturb_mul_weightedHat]
  have hinit3 := hH.initial_plus 3 (by norm_num) (by norm_num)
  norm_num at hinit3
  have hinits := hH.initial_plus s hs (by norm_num at hs3 ⊢; exact hs3)
  norm_num at hinits
  rw [hinit3, hinits]
  have hm := mul_le_mul_of_nonneg_left hpert_s hpert3
  simpa only [perturbation, zero_add, mul_one] using hm

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiSourceCaseIICutoff
section

open scoped Classical BigOperators
open Finset

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple

def SuzukiSourceCubeCut
    (S : BoundingSieve) (D y z : ℕ) : Prop :=
  ∀ p ∈ suzukiSupportedBelow S z, (p < y ↔ p ^ 3 < D)

theorem suzukiSourceCubeCut_of_ceilingCube
    (S : BoundingSieve) {D y z : ℕ}
    (hyLower : (y - 1) ^ 3 < D) (hyUpper : D ≤ y ^ 3) :
    SuzukiSourceCubeCut S D y z := by
  intro p _
  constructor
  · intro hpy
    have hp : p ≤ y - 1 := by omega
    have hpow : p ^ 3 ≤ (y - 1) ^ 3 := Nat.pow_le_pow_left hp 3
    omega
  · intro hpD
    by_contra hpy
    have hyp : y ≤ p := Nat.le_of_not_gt hpy
    have hpow : y ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hyp 3
    omega

theorem suzukiSourceV_one_eq_zero_of_cubeCut
    (S : BoundingSieve) {D y z : ℕ} (hyz : y ≤ z)
    (hcut : SuzukiSourceCubeCut S D y z) :
    suzukiSourceV S 1 D y = 0 := by
  classical
  rw [suzukiSourceV_one]
  apply sum_eq_zero
  intro p hp
  have hp' := mem_filter.mp hp
  have hpy : p ∈ suzukiSupportedBelow S y := hp'.1
  have hpz : p ∈ suzukiSupportedBelow S z := by
    simp only [suzukiSupportedBelow, mem_filter] at hpy ⊢
    exact ⟨hpy.1, hpy.2.trans_le hyz⟩
  have hp3 : p ^ 3 < D := (hcut p hpz).mp ((mem_filter.mp hpy).2)
  exact False.elim ((Nat.not_lt_of_ge hp'.2) hp3)

theorem suzukiSourceV_eq_of_cubeCut_of_odd
    (S : BoundingSieve) {n D y z : ℕ} (hn2 : 2 ≤ n) (hn : Odd n)
    (hyz : y ≤ z) (hcut : SuzukiSourceCubeCut S D y z) :
    suzukiSourceV S n D z = suzukiSourceV S n D y := by
  classical
  have hpred : 0 < n - 1 := by omega
  have hnrepr : n - 1 + 1 = n := by omega
  rw [← hnrepr, suzukiSourceV_succ_of_pos S hpred,
    suzukiSourceV_succ_of_pos S hpred]
  apply sum_congr
  · ext p
    simp only [suzukiSourceOuterCarrier, mem_filter]
    constructor
    · rintro ⟨⟨hpP, hpzlt⟩, hlower, hupper⟩
      have hpz : p ∈ suzukiSupportedBelow S z := by
        exact mem_filter.mpr ⟨hpP, hpzlt⟩
      have hp3 : p ^ 3 < D := hupper (by simpa [hnrepr] using hn)
      exact ⟨⟨hpP, (hcut p hpz).mpr hp3⟩, hlower, hupper⟩
    · rintro ⟨⟨hpP, hpylt⟩, hlower, hupper⟩
      exact ⟨⟨hpP, hpylt.trans_le hyz⟩, hlower, hupper⟩
  · intro p hp
    rfl

theorem suzukiSourceParitySum_caseII_cut
    (S : BoundingSieve) {N D y z : ℕ} (hN : Odd N) (hyz : y ≤ z)
    (hcut : SuzukiSourceCubeCut S D y z) :
    (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D z) =
      (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D y) +
        suzukiSourceV S 1 D z := by
  classical
  have hN1 : 1 ≤ N := by
    obtain ⟨k, rfl⟩ := hN
    omega
  have hNmod : N % 2 = 1 := Nat.odd_iff.mp hN
  have hone : 1 ∈ sourceParityIndices N := by
    simp [sourceParityIndices, hN1, hNmod]
  have hbase : suzukiSourceV S 1 D y = 0 :=
    suzukiSourceV_one_eq_zero_of_cubeCut S hyz hcut
  rw [← Finset.sum_erase_add _ _ hone, ← Finset.sum_erase_add _ _ hone]
  rw [hbase, add_zero]
  have htail :
      (∑ n ∈ (sourceParityIndices N).erase 1, suzukiSourceV S n D z) =
        ∑ n ∈ (sourceParityIndices N).erase 1, suzukiSourceV S n D y := by
    apply sum_congr rfl
    intro n hnmem
    have hnsel : n ∈ sourceParityIndices N := mem_of_mem_erase hnmem
    have hn1 : n ≠ 1 := ne_of_mem_erase hnmem
    have hnbounds : 1 ≤ n ∧ n ≤ N := by
      exact mem_Icc.mp (mem_filter.mp hnsel).1
    have hnodd : Odd n := by
      rw [Nat.odd_iff]
      exact (mem_filter.mp hnsel).2.trans hNmod
    exact suzukiSourceV_eq_of_cubeCut_of_odd S (by omega) hnodd hyz hcut
  rw [htail]

theorem suzukiSourceParitySum_caseII_cut_of_ceilingCube
    (S : BoundingSieve) {N D y z : ℕ} (hN : Odd N) (hyz : y ≤ z)
    (hyLower : (y - 1) ^ 3 < D) (hyUpper : D ≤ y ^ 3) :
    (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D z) =
      (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D y) +
        suzukiSourceV S 1 D z :=
  suzukiSourceParitySum_caseII_cut S hN hyz
    (suzukiSourceCubeCut_of_ceilingCube S hyLower hyUpper)

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiCaseIISourceFiniteAssembly
section

open scoped Classical BigOperators Interval
open Finset

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 800000 in
theorem suzukiSourceV_one_eq_suzukiVOne_two
    (S : BoundingSieve) (D z : ℕ) :
    suzukiSourceV S 1 D z = suzukiVOne S (D : ℝ) 2 (z : ℝ) := by
  classical
  rw [suzukiSourceV_one, suzukiVOne, suzukiVOneNormalized, suzukiYOne_two,
    suzukiLemmaEightSixPrimeSum, Finset.mul_sum]
  apply Finset.sum_congr
  · ext p
    simp only [suzukiSupportedBelow, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hpP, hpz⟩, hp3⟩
      exact ⟨hpP, (cube_carrier_bridge D p).mp hp3, by exact_mod_cast hpz⟩
    · rintro ⟨hpP, hrootp, hpz⟩
      exact ⟨⟨hpP, by exact_mod_cast hpz⟩,
        (cube_carrier_bridge D p).mpr hrootp⟩
  · intro p hp
    have hpz : (p : ℝ) < (z : ℝ) := (Finset.mem_filter.mp hp).2.2
    simp only [mul_one]
    symm
    have hratio :
        (∏ q ∈ S.prodPrimes.primeFactors.filter
            (fun q : ℕ => p ≤ q ∧ (q : ℝ) < (z : ℝ)),
          (1 - S.nu q)⁻¹) = suzukiLocalRatio S (p : ℝ) (z : ℝ) := by
      unfold suzukiLocalRatio
      congr 2
      ext q
      simp
    rw [hratio]
    calc
      suzukiVProduct S (z : ℝ) *
          (S.nu p * suzukiLocalRatio S (p : ℝ) (z : ℝ)) =
          S.nu p * (suzukiVProduct S (z : ℝ) *
            suzukiLocalRatio S (p : ℝ) (z : ℝ)) := by ring
      _ = S.nu p * sourceDiscreteEuler S p := by
        rw [suzukiVProduct_mul_localRatio_eq_sourceDiscreteEuler S hpz]

set_option maxHeartbeats 800000 in
theorem caseII_source_finite_assembly
    {S : BoundingSieve} {β s K Vz endpointErr : ℝ} {N D y z : ℕ}
    (hN : Odd N) (hs : 0 < s) (hsβ : s ≤ β + 1)
    (hyz : y ≤ z) (hyLower : (y - 1) ^ 3 < D) (hyUpper : D ≤ y ^ 3)
    (hendpoint :
      (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D y) ≤
        Vz * (((β + 1) / s) * finiteSourceLayer 1 β N (β + 1)) + endpointErr)
    (hbase : suzukiSourceV S 1 D z ≤
      Vz * (finiteSourceLayer 1 β 1 s +
        K * (β + 1) ^ 2 / (s * Real.log (D : ℝ)))) :
    (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D z) ≤
      Vz * finiteSourceLayer 1 β N s + endpointErr +
        Vz * (K * (β + 1) ^ 2 / (s * Real.log (D : ℝ))) := by
  rw [suzukiSourceParitySum_caseII_cut_of_ceilingCube S hN hyz hyLower hyUpper]
  calc
    (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D y) +
        suzukiSourceV S 1 D z ≤
      Vz * (((β + 1) / s) * finiteSourceLayer 1 β N (β + 1)) + endpointErr +
        Vz * (finiteSourceLayer 1 β 1 s +
          K * (β + 1) ^ 2 / (s * Real.log (D : ℝ))) := by
      exact add_le_add hendpoint hbase
    _ = Vz * finiteSourceLayer 1 β N s + endpointErr +
          Vz * (K * (β + 1) ^ 2 / (s * Real.log (D : ℝ))) := by
      rw [← finiteSourceLayer_caseII_identity hN hs hsβ]
      ring

end MathlibNt.SieveTheory

end
