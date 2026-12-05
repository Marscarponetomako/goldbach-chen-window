import WorkbenchSuzuki07

/-! Apache-2.0. Selected from the Goldbach workbench at 064e51fa1ca0f23779381a45da25e4ec4f2944fb. See LICENSE-workbench.txt. -/

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144CaseISourceLargeCoefficientUniform
section

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
open SwitchingPrinciple.SuzukiLemma144KappaOne.Section13QhatMajorantClosure

set_option maxHeartbeats 1600000 in
theorem exists_caseISourceOrderCoefficient_sourceLargeLog_uniform
    {Amax d Δ Θ : ℝ}
    (hAmax : 0 ≤ Amax) (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hd : 7 / (1 - Δ) < d) (hΘ : 0 < Θ) :
    ∃ C1min : ℝ, 1 ≤ C1min ∧
      ∀ (C1 K D A : ℝ), C1min ≤ C1 → 2 ≤ K → 2 ≤ D →
        0 ≤ A → A ≤ Amax → C1 * K ^ Θ < Real.log D →
        ∃ q : Lemma144StrictFactor,
          q.ρ = (1 + sigma12ContractionMultiplier (sourceSigma D d) Δ) / 2 ∧
          caseISourceOrderCoefficient A D d ≤ 1 - q.ρ := by
  have hev := eventually_caseISourceOrderCoefficient_le_sameC_gap
    hAmax hΔ0 hΔ1 hd
  obtain ⟨Dpre, hpre⟩ := eventually_atTop.1 hev
  let Dcut : ℝ := max Dpre (Real.exp (Real.exp 1))
  let C1min : ℝ := max 1 (Real.log Dcut)
  have hDcut0 : 0 < Dcut :=
    (Real.exp_pos (Real.exp 1)).trans_le (le_max_right _ _)
  have hC1min1 : 1 ≤ C1min := le_max_left _ _
  refine ⟨C1min, hC1min1, ?_⟩
  intro C1 K D A hC1 hK hD2 hA hAAmax hlarge
  have hK0 : 0 < K := by linarith
  have hKpow1 : 1 ≤ K ^ Θ := Real.one_le_rpow (by linarith) hΘ.le
  have hC11 : 1 ≤ C1 := hC1min1.trans hC1
  have hbudget : C1min ≤ C1 * K ^ Θ := by
    calc
      C1min ≤ C1 := hC1
      _ = C1 * 1 := by ring
      _ ≤ C1 * K ^ Θ := mul_le_mul_of_nonneg_left hKpow1 (by linarith)
  have hlogcut : Real.log Dcut < Real.log D :=
    (le_max_right 1 (Real.log Dcut)).trans_lt (hbudget.trans_lt hlarge)
  have hD0 : 0 < D := by linarith
  have hcutD : Dcut < D := by
    have he := Real.exp_lt_exp.mpr hlogcut
    rw [Real.exp_log hDcut0, Real.exp_log hD0] at he
    exact he
  obtain ⟨q, hq, hcoefMax⟩ :=
    hpre D ((le_max_left Dpre (Real.exp (Real.exp 1))).trans hcutD.le)
  have hlogD_exp : Real.exp 1 < Real.log D := by
    have hcutExp : Real.exp (Real.exp 1) ≤ Dcut := le_max_right _ _
    have hExpD : Real.exp (Real.exp 1) < D := hcutExp.trans_lt hcutD
    exact (Real.lt_log_iff_exp_lt hD0).2 hExpD
  have hll : 0 < Real.log (Real.log D) :=
    Real.log_pos ((Real.one_lt_exp_iff.mpr zero_lt_one).trans hlogD_exp)
  have hd0 : 0 < d := by
    have hden : 0 < 1 - Δ := sub_pos.mpr hΔ1
    have : 0 < 7 / (1 - Δ) := div_pos (by norm_num) hden
    linarith
  have hlog27 : 1 < Real.log (27 * D) := by
    apply (Real.lt_log_iff_exp_lt (by positivity : 0 < 27 * D)).2
    nlinarith [Real.exp_one_lt_d9]
  have hsigma : 0 < sourceSigma D d := by
    unfold sourceSigma
    exact mul_pos (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _)
      (Real.log_pos hlog27)
  have hden : 0 < Real.log (Real.log D) * sourceSigma D d := mul_pos hll hsigma
  refine ⟨q, hq, ?_⟩
  unfold caseISourceOrderCoefficient at hcoefMax ⊢
  calc
    A / (Real.log (Real.log D) * sourceSigma D d) ≤
        Amax / (Real.log (Real.log D) * sourceSigma D d) :=
      (div_le_div_iff_of_pos_right hden).2 hAAmax
    _ ≤ 1 - q.ρ := hcoefMax

set_option maxHeartbeats 1600000 in
theorem caseISigmaZero_ratio_le_commonScale
    {A C C145 : ℝ} (hA : 0 < A) (hC : 0 < C)
    (hscale : A * C145 ≤ C) :
    C145 / C ≤ 1 / A := by
  rw [div_le_div_iff₀ hC hA]
  nlinarith

set_option maxHeartbeats 1600000 in
theorem caseI_endpointCoefficient_le_commonScale
    {A C C145 K L R : ℝ}
    (hA : 0 < A) (hC3 : 3 ≤ C) (hscale : A * C145 ≤ C)
    (hL : 0 ≤ L) (hR : 0 ≤ R) :
    C145 / C + 6 * L * R / (C * Real.exp (Real.sqrt K)) + 12 * R ≤
      1 / A + 2 * L * R + 12 * R := by
  have hC : 0 < C := by linarith
  have hzero := caseISigmaZero_ratio_le_commonScale hA hC hscale
  have hexp : 1 ≤ Real.exp (Real.sqrt K) := Real.one_le_exp (Real.sqrt_nonneg K)
  have hden : 0 < C * Real.exp (Real.sqrt K) := mul_pos hC (Real.exp_pos _)
  have hden3 : 3 ≤ C * Real.exp (Real.sqrt K) := by nlinarith
  have hmid : 6 * L * R / (C * Real.exp (Real.sqrt K)) ≤ 2 * L * R := by
    rw [div_le_iff₀ hden]
    nlinarith [mul_nonneg hL hR]
  linarith

set_option maxHeartbeats 1600000 in
theorem exists_sigmaTwelve_internal_contraction_binderUniform_in_S
    {H : Section13HatLayers}
    {d Δ : ℝ}
    (hH : Section13HatSourceContract H)
    (hd1 : 1 < d) (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) :
    ∃ D₀ : ℝ, 1 < D₀ ∧
      ∀ S : BoundingSieve,
      ∀ (C K : ℝ), 2 ≤ K → HasDimensionOneLocalProductBound S K → 0 ≤ C →
      ∀ (D N : ℕ) (s : ℝ) (z : ℕ), D₀ ≤ (D : ℝ) →
      0 < s →
      2 + (ErrorSign.ofDepth N).epsilon ≤ s →
      1 < sourceSigma (D : ℝ) d →
      s ≤ sourceSigma (D : ℝ) d →
      1 < (D : ℝ) →
      2 ≤ (D : ℝ) ^ (1 / s) →
      2 ≤ (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) →
      (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤ (D : ℝ) ^ (1 / s) →
      z = ⌈(D : ℝ) ^ (1 / s)⌉₊ →
      H.betaHat + (ErrorSign.ofDepth N).epsilon ≤ s →
      (∀ p ∈ S.prodPrimes.primeFactors,
        (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤ (p : ℝ) →
        (p : ℝ) < (D : ℝ) ^ (1 / s) → 2 ≤ p ∧ 2 * p ≤ D) →
      (∀ p ∈ S.prodPrimes.primeFactors,
        (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤ (p : ℝ) →
        (p : ℝ) < (D : ℝ) ^ (1 / s) →
        0 ≤ H.T (ErrorSign.ofDepth (N - 1)) (inheritedCoordinate D p)) →
      (∀ p ∈ S.prodPrimes.primeFactors,
        (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤ (p : ℝ) →
        (p : ℝ) < (D : ℝ) ^ (1 / s) →
        Claim14_13PointwisePremise H N (D : ℝ) d Δ
          (Real.log (D : ℝ) / Real.log (p : ℝ)) ((D : ℝ) / (p : ℝ))) →
      ∃ q : Lemma144StrictFactor,
        q.ρ = (1 + sigma12ContractionMultiplier (sourceSigma (D : ℝ) d) Δ) / 2 ∧
        sigmaTwelve S.prodPrimes.primeFactors S.nu
            (fun p => suzukiVProduct S (p : ℝ))
            (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
            (suzukiVProduct S (z : ℝ)) C K Δ N D
            (sourceSigma (D : ℝ) d) s ≤
          sigma12ContractionMultiplier (sourceSigma (D : ℝ) d) Δ *
              sigma12InheritedBudget S H N D z C K d Δ s +
            sigma12EndpointRemainder S H N D z C K d Δ s
              (sourceSigma (D : ℝ) d) ∧
        sigmaTwelve S.prodPrimes.primeFactors S.nu
            (fun p => suzukiVProduct S (p : ℝ))
            (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
            (suzukiVProduct S (z : ℝ)) C K Δ N D
            (sourceSigma (D : ℝ) d) s ≤
          q.ρ * sigma12InheritedBudget S H N D z C K d Δ s +
            sigma12EndpointRemainder S H N D z C K d Δ s
              (sourceSigma (D : ℝ) d) := by
  obtain ⟨D₀, hD₀, h146⟩ :=
    eventually_claim14_6_full_internal_at_sourceSigma hH hd1 hΔ0 hΔ1
  refine ⟨D₀, hD₀, ?_⟩
  intro S C K hK hlocal hC D N s z hDlarge hs0 hsLower hσ1 hsσ hD hv2 hw2 hwv hz
    hthreshold hCeil hT h1413
  obtain ⟨_hi, hii, hiii⟩ := h146 (D : ℝ) hDlarge
  let σ : ℝ := sourceSigma (D : ℝ) d
  let a : ℝ := sigma12ContractionMultiplier σ Δ
  let A : ℝ := C * Real.exp (Real.sqrt K) * suzukiVProduct S (z : ℝ) *
    (Real.log (D : ℝ)) ^ (-Δ)
  let B : ℝ := errorEnvelope H N (D : ℝ) d s
  let R : ℝ := (6 * K ^ 2 * qD H (ErrorSign.ofDepth N).opposite
      (D : ℝ) d Δ s / Real.log ((D : ℝ) ^ (1 / σ))) * (s / s)
  have h12 := sigmaTwelve_suzukiVProduct_le_qD_lemma8_7_natCeil_closed
    (S := S) (H := H) (β := (2 : ℝ)) (C := C) (K := K) (d := d) (Δ := Δ)
    (w := (D : ℝ) ^ (1 / σ)) (v := (D : ℝ) ^ (1 / s))
    (s := s) (τ := s) (σ := σ) (N := N) (D := D) (znat := z)
    hH.toSection13HatContract hD hv2 hw2 hwv le_rfl hz rfl rfl
    hthreshold hsσ hK hlocal (by simpa [σ] using hii) hC hΔ0.le
    (by simpa [σ] using hCeil) (by simpa [σ] using hT) (by simpa [σ] using h1413)
  have hint := hiii (ErrorSign.ofDepth N) s hsLower hsσ
  have hintScaled :
      (1 / s) * (∫ t in s..σ,
        qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ t) ≤ a * B := by
    have hmul := mul_le_mul_of_nonneg_left hint.le (one_div_nonneg.mpr hs0.le)
    calc
      (1 / s) * (∫ t in s..σ,
          qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ t) ≤
          (1 / s) * (a * lambda H (ErrorSign.ofDepth N) (D : ℝ) d 0 s) := by
            simpa [σ, a, sigma12ContractionMultiplier] using hmul
      _ = a * ((1 / s) * lambda H (ErrorSign.ofDepth N) (D : ℝ) d 0 s) := by ring
      _ = a * B := by rw [one_div_mul_lambda_eq_errorEnvelope H hs0]
  have hA : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg hC (Real.exp_nonneg _)) (suzukiVProduct_pos S (z : ℝ)).le)
      (Real.rpow_nonneg (Real.log_nonneg hD.le) _)
  have hraw :
      sigmaTwelve S.prodPrimes.primeFactors S.nu
          (fun p => suzukiVProduct S (p : ℝ))
          (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
          (suzukiVProduct S (z : ℝ)) C K Δ N D σ s ≤
        a * (A * B) + A * R := by
    apply h12.trans
    rw [show C * Real.exp (Real.sqrt K) * suzukiVProduct S (z : ℝ) *
        ((Real.log (D : ℝ)) ^ (-Δ) *
          ((1 / s) * (∫ t in s..σ,
            qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ t) +
            (6 * K ^ 2 * qD H (ErrorSign.ofDepth N).opposite
              (D : ℝ) d Δ s / Real.log ((D : ℝ) ^ (1 / σ))) * (s / s))) =
        A * ((1 / s) * (∫ t in s..σ,
          qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ t) + R) by
            dsimp [A, R]; ring]
    have hinside :
        (1 / s) * (∫ t in s..σ,
          qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ t) + R ≤
          a * B + R := add_le_add hintScaled (le_refl R)
    calc
      A * ((1 / s) * (∫ t in s..σ,
          qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ t) + R) ≤
          A * (a * B + R) := mul_le_mul_of_nonneg_left hinside hA
      _ = a * (A * B) + A * R := by ring
  obtain ⟨q, hq, haq⟩ := exists_sigma12_sameC_strictFactor hσ1 hΔ1
  have hB : 0 ≤ B := by
    apply errorEnvelope_nonneg H N hD hs0.le
    exact (hH.positive (ErrorSign.ofDepth N) s hs0).le
  have hbudget : 0 ≤ A * B := mul_nonneg hA hB
  refine ⟨q, by simpa [σ] using hq, ?_, ?_⟩
  · simpa [σ, a, A, B, R, sigma12InheritedBudget,
      sigma12EndpointRemainder, mul_assoc] using hraw
  · have hρ : a ≤ q.ρ := haq.le
    have hslack : a * (A * B) + A * R ≤ q.ρ * (A * B) + A * R := by
      exact add_le_add (mul_le_mul_of_nonneg_right hρ hbudget) le_rfl
    have hfinal := hraw.trans hslack
    simpa [σ, a, A, B, R, sigma12InheritedBudget,
      sigma12EndpointRemainder, mul_assoc] using hfinal

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144SourceLargeLogFixedThreshold
section

open scoped Classical BigOperators

namespace MathlibNt.SieveTheory

theorem exists_sourceLargeLog_fixedThreshold
    {Θ : ℝ} (hΘ : 0 < Θ) (D0 : ℝ) (hD0 : 0 < D0) :
    ∃ C1min : ℝ, 1 ≤ C1min ∧
      ∀ (C1 K D : ℝ), C1min ≤ C1 → 2 ≤ K → 0 < D →
        C1 * K ^ Θ < Real.log D → D0 < D := by
  let C1min : ℝ := max 1 (Real.log D0)
  refine ⟨C1min, le_max_left _ _, ?_⟩
  intro C1 K D hC1 hK hD hlarge
  have hC10 : 0 ≤ C1 := by
    exact (show (0 : ℝ) ≤ 1 by norm_num).trans ((le_max_left _ _).trans hC1)
  have hKpow : 1 ≤ K ^ Θ :=
    Real.one_le_rpow (by linarith) hΘ.le
  have hlog : Real.log D0 < Real.log D := by
    calc
      Real.log D0 ≤ C1min := le_max_right _ _
      _ ≤ C1 := hC1
      _ = C1 * 1 := by ring
      _ ≤ C1 * K ^ Θ := mul_le_mul_of_nonneg_left hKpow hC10
      _ < Real.log D := hlarge
  have hexp := Real.exp_lt_exp.mpr hlog
  rw [Real.exp_log hD0, Real.exp_log hD] at hexp
  exact hexp

theorem exists_sourceLargeLog_fixedThreshold_of_source
    {d Δ Θ : ℝ} (hsrc : SuzukiClaim145SourceParameters d Δ Θ)
    (D0 : ℝ) (hD0 : 0 < D0) :
    ∃ C1min : ℝ, 1 ≤ C1min ∧
      ∀ (C1 K D : ℝ), C1min ≤ C1 → 2 ≤ K → 0 < D →
        C1 * K ^ Θ < Real.log D → D0 < D :=
  exists_sourceLargeLog_fixedThreshold hsrc.hTheta_pos D0 hD0

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma132FiniteHatUniformInterface
section

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open SuzukiFiniteContinuousLayers
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne

def Section13FiniteLayerHatUniform (H : Section13HatLayers) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (M : ℕ) (x : ℝ),
    1 ≤ M →
    x ∈ KappaOneModel.parityDomain 2 M →
    x * finiteSourceLayer 1 2 M x ≤
      C * x ^ 2 * H.T (ErrorSign.ofDepth M) x

theorem finiteSourceLayer_le_uniform_mul_hat
    {H : Section13HatLayers}
    (hbridge : Section13FiniteLayerHatUniform H) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (M : ℕ) (x : ℝ),
      1 ≤ M →
      0 < x →
      x ∈ KappaOneModel.parityDomain 2 M →
      finiteSourceLayer 1 2 M x ≤
        C * (x * H.T (ErrorSign.ofDepth M) x) := by
  obtain ⟨C, hC, hmajor⟩ := hbridge
  refine ⟨C, hC, ?_⟩
  intro M x hM hx hxdom
  apply le_of_mul_le_mul_left _ hx
  calc
    x * finiteSourceLayer 1 2 M x ≤
        C * x ^ 2 * H.T (ErrorSign.ofDepth M) x := hmajor M x hM hxdom
    _ = x * (C * (x * H.T (ErrorSign.ofDepth M) x)) := by ring

theorem finiteSourceLayer_pred_le_uniform_oppositeHat
    {H : Section13HatLayers}
    (hbridge : Section13FiniteLayerHatUniform H) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N : ℕ) (s : ℝ),
      2 ≤ N →
      2 ≤ s →
      s - 1 ∈ KappaOneModel.parityDomain 2 (N - 1) →
      finiteSourceLayer 1 2 (N - 1) (s - 1) ≤
        C * ((s - 1) * H.T (ErrorSign.ofDepth N).opposite (s - 1)) := by
  obtain ⟨C, hC, hmajor⟩ := finiteSourceLayer_le_uniform_mul_hat hbridge
  refine ⟨C, hC, ?_⟩
  intro N s hN hs hsdom
  have hpred : 1 ≤ N - 1 := by omega
  have hx : 0 < s - 1 := by linarith
  have h := hmajor (N - 1) (s - 1) hpred hx hsdom
  rw [ErrorSign.ofDepth_pred_eq_opposite (by omega : 1 ≤ N)] at h
  exact h

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma132ExactParityTail
section

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open SuzukiFiniteContinuousLayers

set_option maxHeartbeats 800000 in
private def parityTailRecursionIndices (N : ℕ) : Finset ℕ :=
  (Finset.Icc 2 N).filter (fun n => n % 2 = N % 2)

set_option maxHeartbeats 800000 in
private lemma finiteSourceRecursionIntegrand_eq
    (β : ℝ) (N : ℕ) (t : ℝ) :
    (∑ n ∈ parityTailRecursionIndices N,
      suzukiLayer 1 β (n - 1) (t - 1)) =
      finiteSourceLayer 1 β (N - 1) (t - 1) := by
  classical
  unfold parityTailRecursionIndices finiteSourceLayer
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun m _ => m + 1)
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    constructor <;> omega
  · intro a ha b hb hab
    omega
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    exact ⟨n - 1, by omega, by omega⟩
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    congr 1

set_option maxHeartbeats 800000 in
private lemma shifted_predecessor_continuousOn
    {n : ℕ} (hn : 2 ≤ n) {x B : ℝ}
    (hx : 2 + ((n % 2 : ℕ) : ℝ) ≤ x) :
    ContinuousOn (fun t => suzukiLayer 1 2 (n - 1) (t - 1)) (Icc x B) := by
  have hc : ContinuousOn (suzukiLayer 1 2 (n - 1))
      (KappaOneModel.closedDomain 2 (n - 1)) := by
    apply (KappaOneModel.regular (by norm_num : (1 : ℝ) < 2) (n - 1)).continuous.congr
    intro s hs
    exact (KappaOneModel.layer_eq_suzukiLayer 2 (n - 1) s).symm
  apply hc.comp (continuous_id.sub continuous_const).continuousOn
  intro t ht
  rcases ht with ⟨hxt, htB⟩
  unfold KappaOneModel.closedDomain KappaOneModel.eps
  simp only [Set.mem_Ici]
  have hmod : (n - 1) % 2 = 1 - n % 2 := by omega
  rw [hmod]
  have hnmod : n % 2 ≤ 1 := by omega
  have hsumNat : n % 2 + (1 - n % 2) = 1 := by omega
  have hsum : ((n % 2 : ℕ) : ℝ) + ((1 - n % 2 : ℕ) : ℝ) = 1 := by
    exact_mod_cast hsumNat
  change 2 - ((1 - n % 2 : ℕ) : ℝ) ≤ t - 1
  linarith

set_option maxHeartbeats 800000 in
private lemma shifted_predecessor_zero
    {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 2 + (n : ℝ) ≤ t) :
    suzukiLayer 1 2 (n - 1) (t - 1) = 0 := by
  apply suzukiLayer_eq_zero_of_le
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    norm_num
  rw [hcast]
  linarith

set_option maxHeartbeats 800000 in
lemma compact_tail_integral
    {f : ℝ → ℝ} {x B : ℝ}
    (hcont : ContinuousOn f (Icc x B))
    (hzero : ∀ t, B ≤ t → f t = 0) :
    IntegrableOn f (Ioi x) ∧
      (∫ t in Ioi x, f t) = ∫ t in min x B..B, f t := by
  by_cases hxb : x ≤ B
  · have hIcc : IntegrableOn f (Icc x B) := hcont.integrableOn_Icc
    have hIoc : IntegrableOn f (Ioc x B) :=
      hIcc.mono_set Ioc_subset_Icc_self
    have heq : (Ioi x).indicator f = (Ioc x B).indicator f := by
      funext t
      by_cases hxt : x < t
      · by_cases htB : t ≤ B
        · simp [Set.indicator, hxt, htB]
        · have hz : f t = 0 := hzero t (le_of_not_ge htB)
          simp [Set.indicator, hxt, htB, hz]
      · simp [Set.indicator, hxt]
    have hInd : Integrable ((Ioi x).indicator f) :=
      (hIoc.integrable_indicator measurableSet_Ioc).congr
        (Filter.Eventually.of_forall fun t => congrFun heq.symm t)
    refine ⟨(integrable_indicator_iff measurableSet_Ioi).mp hInd, ?_⟩
    rw [min_eq_left hxb, intervalIntegral.integral_of_le hxb,
      ← integral_indicator measurableSet_Ioi,
      ← integral_indicator measurableSet_Ioc, heq]
  · have hBx : B ≤ x := le_of_not_ge hxb
    have hzIoi : EqOn f 0 (Ioi x) := by
      intro t ht
      exact hzero t (hBx.trans ht.le)
    have hInt : IntegrableOn f (Ioi x) :=
      (integrableOn_zero : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Ioi x)).congr_fun
        (fun t ht => (hzIoi ht).symm) measurableSet_Ioi
    refine ⟨hInt, ?_⟩
    rw [min_eq_right hBx, intervalIntegral.integral_same]
    exact integral_eq_zero_of_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hzIoi ht)

set_option maxHeartbeats 800000 in
private lemma suzukiLayer_finite_tail
    {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : 2 + ((n % 2 : ℕ) : ℝ) ≤ x) :
    IntegrableOn (fun t => suzukiLayer 1 2 (n - 1) (t - 1)) (Ioi x) ∧
      x * suzukiLayer 1 2 n x =
        ∫ t in Ioi x, suzukiLayer 1 2 (n - 1) (t - 1) := by
  let B : ℝ := 2 + (n : ℝ)
  have hcompact := compact_tail_integral
    (shifted_predecessor_continuousOn hn (B := B) hx)
    (fun t ht => shifted_predecessor_zero hn ht)
  refine ⟨hcompact.1, ?_⟩
  have hxpos : 0 < x := by
    have : (0 : ℝ) ≤ ((n % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hlower : recursionLower 2 x n = min x B := by
    unfold recursionLower B sourceEpsilon
    have hepsNat : n % 2 ≤ 1 :=
      Nat.le_of_lt_succ (Nat.mod_lt n (by norm_num : 0 < 2))
    have heps : ((n % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hepsNat
    have hmax : max x (2 + (n % 2 : ℕ)) = x := by
      apply max_eq_left
      linarith
    rw [hmax]
  rw [suzukiLayer_eq_inv_rpow_mul_numerator,
    show x ^ (1 : ℝ) = x by norm_num,
    ← mul_assoc, mul_inv_cancel₀ hxpos.ne', one_mul]
  rw [SuzukiFiniteContinuousLayers.suzukiLayerNumerator_eq_sourceRecursion_of_two_le 2 x hn, hlower]
  exact hcompact.2.symm

set_option maxHeartbeats 800000 in
private lemma finiteSourceLayer_eq_recursion_sum
    {N : ℕ} {x : ℝ}
    (hx : 2 + ((N % 2 : ℕ) : ℝ) ≤ x) :
    finiteSourceLayer 1 2 N x =
      ∑ n ∈ parityTailRecursionIndices N, suzukiLayer 1 2 n x := by
  classical
  unfold finiteSourceLayer parityTailRecursionIndices
  symm
  conv_rhs => rw [← Finset.sum_filter]
  apply Finset.sum_subset
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    exact ⟨⟨by omega, hn.1.2⟩, hn.2⟩
  · intro n hn hnsmall
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    have hn1 : n = 1 := by
      have : ¬ 2 ≤ n := by
        intro h2
        apply hnsmall
        simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨h2, hn.1.2⟩, hn.2⟩
      omega
    subst n
    apply suzukiLayer_eq_zero_of_le
    have hNodd : N % 2 = 1 := by omega
    rw [hNodd] at hx
    norm_num at hx
    norm_num
    linarith

set_option maxHeartbeats 800000 in
theorem Lemma132FiniteTailIdentity_exactRecursionThreshold :
    ∀ (N : ℕ) (x : ℝ), 2 ≤ N →
      2 + ((N % 2 : ℕ) : ℝ) ≤ x →
      IntegrableOn (fun t => finiteSourceLayer 1 2 (N - 1) (t - 1)) (Ioi x) ∧
      x * finiteSourceLayer 1 2 N x =
        ∫ t in Ioi x, finiteSourceLayer 1 2 (N - 1) (t - 1) := by
  intro N x _hN hx
  let S := parityTailRecursionIndices N
  have hterm : ∀ n ∈ S,
      IntegrableOn (fun t => suzukiLayer 1 2 (n - 1) (t - 1)) (Ioi x) ∧
        x * suzukiLayer 1 2 n x =
          ∫ t in Ioi x, suzukiLayer 1 2 (n - 1) (t - 1) := by
    intro n hn
    have hmem := Finset.mem_filter.mp hn
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hmem.1).1
    have hnpar : n % 2 = N % 2 := hmem.2
    apply suzukiLayer_finite_tail hn2
    rw [hnpar]
    exact hx
  have hsumInt : IntegrableOn
      (fun t => ∑ n ∈ S, suzukiLayer 1 2 (n - 1) (t - 1)) (Ioi x) :=
    integrable_finsetSum S (fun n hn => (hterm n hn).1)
  have hfun : (fun t => ∑ n ∈ S, suzukiLayer 1 2 (n - 1) (t - 1)) =
      (fun t => finiteSourceLayer 1 2 (N - 1) (t - 1)) := by
    funext t
    exact finiteSourceRecursionIntegrand_eq 2 N t
  have htargetInt : IntegrableOn
      (fun t => finiteSourceLayer 1 2 (N - 1) (t - 1)) (Ioi x) := by
    rwa [← hfun]
  refine ⟨htargetInt, ?_⟩
  rw [finiteSourceLayer_eq_recursion_sum hx, Finset.mul_sum]
  calc
    (∑ n ∈ S, x * suzukiLayer 1 2 n x) =
        ∑ n ∈ S, ∫ t in Ioi x, suzukiLayer 1 2 (n - 1) (t - 1) := by
          apply Finset.sum_congr rfl
          intro n hn
          exact (hterm n hn).2
    _ = ∫ t in Ioi x, ∑ n ∈ S, suzukiLayer 1 2 (n - 1) (t - 1) := by
          symm
          exact integral_finsetSum S (fun n hn => (hterm n hn).1)
    _ = ∫ t in Ioi x, finiteSourceLayer 1 2 (N - 1) (t - 1) := by
          apply integral_congr_ae
          filter_upwards [] with t
          exact finiteSourceRecursionIntegrand_eq 2 N t

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma132EndpointSlack
section

open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 800000 in
noncomputable def lemma132HatTailSlack (H : Section13HatLayers) : ℝ :=
  ∫ t in Ioi (3 : ℝ), H.T .minus (t - 1)

set_option maxHeartbeats 800000 in
theorem integral_Ioi_hatTailIntegrand_plus_three
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    IntegrableOn (hatTailIntegrand H .plus) (Ioi (3 : ℝ)) ∧
      (∫ t in Ioi (3 : ℝ), hatTailIntegrand H .plus t) =
        weightedHat H .plus 3 := by
  let f : ℝ → ℝ := weightedHat H .plus
  let f' : ℝ → ℝ := fun t => -hatTailIntegrand H .plus t
  have hTcont : ContinuousAt (H.T .plus) 3 :=
    (hH.continuous .plus).continuousAt (isOpen_Ioi.mem_nhds (by norm_num))
  have hcont : ContinuousWithinAt f (Ici (3 : ℝ)) 3 := by
    exact ((continuousAt_id.pow 2).mul hTcont).continuousWithinAt
  have hderiv : ∀ x ∈ Ioi (3 : ℝ), HasDerivAt f (f' x) x := by
    intro x hx
    simpa [f, f', hatTailIntegrand, neg_mul] using
      hH.dde .plus x (by
        have hx' : 3 < x := hx
        norm_num [ErrorSign.epsilon]
        exact hx')
  have hnonpos : ∀ x ∈ Ioi (3 : ℝ), f' x ≤ 0 := by
    intro x hx
    have hx' : 3 < x := hx
    dsimp only [f', hatTailIntegrand]
    exact neg_nonpos.mpr (mul_nonneg (by linarith [hx'] : 0 ≤ x)
      (hH.positive .minus (x - 1) (by linarith [hx'])).le)
  have hi : IntegrableOn f' (Ioi (3 : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonpos hcont hderiv hnonpos
      (by simpa only [f] using hH.weighted_tendsto_zero .plus)
  have htail : IntegrableOn (hatTailIntegrand H .plus) (Ioi (3 : ℝ)) := by
    have hineg := hi.neg
    change IntegrableOn (fun t => -f' t) (Ioi (3 : ℝ)) at hineg
    exact hineg.congr (ae_of_all _ fun t => by simp [f', hatTailIntegrand])
  refine ⟨htail, ?_⟩
  have h := integral_Ioi_of_hasDerivAt_of_nonpos hcont hderiv hnonpos
    (by simpa only [f] using hH.weighted_tendsto_zero .plus)
  simpa only [f', MeasureTheory.integral_neg, zero_sub, neg_inj] using h

set_option maxHeartbeats 800000 in
theorem integrableOn_lemma132HatTailSlack
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    IntegrableOn (fun t => H.T .minus (t - 1)) (Ioi (3 : ℝ)) := by
  have htail := (integral_Ioi_hatTailIntegrand_plus_three hH).1
  apply htail.mono'
  · apply ContinuousOn.aestronglyMeasurable
    · apply (hH.continuous .minus).comp
        (continuousOn_id.sub continuousOn_const)
      intro t ht
      have ht' : 3 < t := ht
      change 0 < t - 1
      linarith [ht']
    · exact measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 3 < t := ht
    have hpos : 0 < H.T .minus (t - 1) :=
      hH.positive .minus (t - 1) (by linarith [ht'])
    rw [Real.norm_eq_abs, abs_of_pos hpos]
    dsimp only [hatTailIntegrand, ErrorSign.opposite]
    nlinarith [ht']

set_option maxHeartbeats 800000 in
theorem lemma132HatTailSlack_pos
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    0 < lemma132HatTailSlack H := by
  let u : ℝ → ℝ := fun t => H.T .minus (t - 1)
  have hu := integrableOn_lemma132HatTailSlack hH
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi (3 : ℝ))] u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 3 < t := ht
    exact (hH.positive .minus (t - 1) (by linarith [ht'])).le
  rw [lemma132HatTailSlack]
  apply (integral_pos_iff_support_of_nonneg_ae hnonneg hu).2
  have hsubset : Ioc (3 : ℝ) 4 ⊆ Function.support u := by
    intro t ht
    exact ne_of_gt (hH.positive .minus (t - 1) (by linarith [ht.1]))
  calc
    0 < (volume.restrict (Ioi (3 : ℝ))) (Ioc 3 4) := by
      rw [Measure.restrict_apply measurableSet_Ioc]
      simp only [Ioc_inter_Ioi, max_eq_left (by norm_num : (3 : ℝ) ≤ 3)]
      rw [Real.volume_Ioc]
      norm_num
    _ ≤ (volume.restrict (Ioi (3 : ℝ))) (Function.support u) :=
      measure_mono hsubset

set_option maxHeartbeats 800000 in
theorem lemma132_weightedHat_plus_three_endpoint_slack
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    IntegrableOn (fun t => (t - 1) * H.T .minus (t - 1)) (Ioi (3 : ℝ)) ∧
      (∫ t in Ioi (3 : ℝ), (t - 1) * H.T .minus (t - 1)) =
        weightedHat H .plus 3 - lemma132HatTailSlack H ∧
      weightedHat H .plus 3 - lemma132HatTailSlack H =
        1 - lemma132HatTailSlack H := by
  let u : ℝ → ℝ := fun t => H.T .minus (t - 1)
  let v : ℝ → ℝ := fun t => (t - 1) * H.T .minus (t - 1)
  have htail := integral_Ioi_hatTailIntegrand_plus_three hH
  have hu : IntegrableOn u (Ioi (3 : ℝ)) := integrableOn_lemma132HatTailSlack hH
  have hv : IntegrableOn v (Ioi (3 : ℝ)) := by
    have hd := htail.1.sub hu
    exact hd.congr (ae_of_all _ fun t => by
      dsimp [v, u, hatTailIntegrand]
      ring)
  refine ⟨hv, ?_, ?_⟩
  · have hadd := MeasureTheory.integral_add hv hu
    have hpoint : (fun t => v t + u t) = hatTailIntegrand H .plus := by
      funext t
      dsimp [v, u, hatTailIntegrand]
      ring
    rw [hpoint] at hadd
    rw [lemma132HatTailSlack]
    dsimp only [v, u] at hadd ⊢
    linarith [htail.2]
  · have hinit := hH.initial_plus 3 (by norm_num) (by norm_num)
    have hval : weightedHat H .plus 3 = 1 := by
      norm_num at hinit ⊢
      exact hinit
    rw [hval]

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma132OddLowStrip
section

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open SuzukiFiniteContinuousLayers

private lemma weighted_suzukiLayer_odd_lowStrip
    {n : ℕ} (hn : 3 ≤ n) (hodd : n % 2 = 1)
    {x : ℝ} (hx0 : 0 < x) (hx3 : x ≤ 3) :
    x * suzukiLayer 1 2 n x = 3 * suzukiLayer 1 2 n 3 := by
  have hlowerx : recursionLower 2 x n = 3 := by
    unfold recursionLower sourceEpsilon
    rw [hodd]
    norm_num
    rw [max_eq_right hx3]
    apply min_eq_left
    have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hlower3 : recursionLower 2 3 n = 3 := by
    unfold recursionLower sourceEpsilon
    rw [hodd]
    norm_num
    have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hnum : suzukiLayerNumerator 1 2 n x =
      suzukiLayerNumerator 1 2 n 3 := by
    rw [SuzukiFiniteContinuousLayers.suzukiLayerNumerator_eq_sourceRecursion_of_two_le 2 x (by omega),
      SuzukiFiniteContinuousLayers.suzukiLayerNumerator_eq_sourceRecursion_of_two_le 2 3 (by omega),
      hlowerx, hlower3]
  rw [suzukiLayer_eq_inv_rpow_mul_numerator,
    suzukiLayer_eq_inv_rpow_mul_numerator,
    show x ^ (1 : ℝ) = x by norm_num,
    show (3 : ℝ) ^ (1 : ℝ) = 3 by norm_num,
    ← mul_assoc, mul_inv_cancel₀ hx0.ne', one_mul,
    ← mul_assoc]
  norm_num [hnum]

private lemma weighted_suzukiLayer_one_lowStrip
    {x : ℝ} (hx0 : 0 < x) (hx3 : x ≤ 3) :
    x * suzukiLayer 1 2 1 x = 3 - x := by
  rw [suzukiLayer_one]
  norm_num [baseLower, min_eq_left hx3, dPowDensity]
  field_simp

theorem finiteSourceLayer_odd_lowStrip_exact
    (N : ℕ) (x : ℝ) (hN : 3 ≤ N) (hodd : N % 2 = 1)
    (hx1 : 1 < x) (hx3 : x ≤ 3) :
    x * finiteSourceLayer 1 2 N x =
      (3 - x) + 3 * finiteSourceLayer 1 2 N 3 := by
  classical
  have hx0 : 0 < x := by linarith
  have hbase := weighted_suzukiLayer_one_lowStrip hx0 hx3
  let S : Finset ℕ := Finset.Icc 1 N
  have hmem : 1 ∈ S := by
    simp [S]
    omega
  have hpoint : ∀ n ∈ S,
      x * (if n % 2 = N % 2 then suzukiLayer 1 2 n x else 0) =
        (if n = 1 then 3 - x else 0) +
          3 * (if n % 2 = N % 2 then suzukiLayer 1 2 n 3 else 0) := by
    intro n hn
    by_cases hn1 : n = 1
    · subst n
      have hz : suzukiLayer 1 2 1 3 = 0 := by
        apply suzukiLayer_eq_zero_of_le
        norm_num
      simp only [Nat.one_mod, hodd, if_true, hz, mul_zero, add_zero]
      exact hbase
    · by_cases hnpar : n % 2 = N % 2
      · have hnodd : n % 2 = 1 := by omega
        have hnIcc : n ∈ Finset.Icc 1 N := hn
        have hn3 : 3 ≤ n := by
          have hn_ge_one : 1 ≤ n := (Finset.mem_Icc.mp hnIcc).1
          omega
        simp only [hn1, if_false, zero_add, hnpar, if_true]
        exact weighted_suzukiLayer_odd_lowStrip hn3 hnodd hx0 hx3
      · simp [hn1, hnpar]
  have hfirst : (∑ n ∈ S, if n = 1 then (3 - x) else 0) = 3 - x := by
    simp [hmem]
  unfold finiteSourceLayer
  change x * (∑ n ∈ S,
      if n % 2 = N % 2 then suzukiLayer 1 2 n x else 0) =
    (3 - x) + 3 * (∑ n ∈ S,
      if n % 2 = N % 2 then suzukiLayer 1 2 n 3 else 0)
  rw [Finset.mul_sum]
  calc
    (∑ n ∈ S,
        x * (if n % 2 = N % 2 then suzukiLayer 1 2 n x else 0)) =
        ∑ n ∈ S, ((if n = 1 then 3 - x else 0) +
          3 * (if n % 2 = N % 2 then suzukiLayer 1 2 n 3 else 0)) := by
      apply Finset.sum_congr rfl
      exact hpoint
    _ = (∑ n ∈ S, if n = 1 then 3 - x else 0) +
        ∑ n ∈ S, 3 * (if n % 2 = N % 2 then suzukiLayer 1 2 n 3 else 0) := by
      rw [Finset.sum_add_distrib]
    _ = (3 - x) + 3 * (∑ n ∈ S,
        if n % 2 = N % 2 then suzukiLayer 1 2 n 3 else 0) := by
      rw [hfirst, Finset.mul_sum]

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma132BaseOneDirect
section

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open SuzukiFiniteContinuousLayers
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne

private lemma finiteSourceLayer_one_eq_suzukiLayer_one (x : ℝ) :
    finiteSourceLayer 1 2 1 x = suzukiLayer 1 2 1 x := by
  simp [finiteSourceLayer]

private lemma weighted_finiteSourceLayer_one_of_le_three
    {x : ℝ} (hx0 : 0 < x) (hx3 : x ≤ 3) :
    x * finiteSourceLayer 1 2 1 x = 3 - x := by
  rw [finiteSourceLayer_one_eq_suzukiLayer_one]
  rw [suzukiLayer_one]
  norm_num [baseLower, min_eq_left hx3, dPowDensity]
  field_simp

theorem lemma132_base_one_direct_two
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    ∀ x : ℝ, x ∈ KappaOneModel.parityDomain 2 1 →
      x * finiteSourceLayer 1 2 1 x ≤
        2 * x ^ 2 * H.T (ErrorSign.ofDepth 1) x := by
  intro x hxdom
  have hx1 : 1 < x := by
    norm_num [KappaOneModel.parityDomain] at hxdom ⊢
    exact hxdom
  have hx0 : 0 < x := by linarith
  by_cases hx3 : x ≤ 3
  · have hfinite := weighted_finiteSourceLayer_one_of_le_three hx0 hx3
    have hhat : x ^ 2 * H.T (ErrorSign.ofDepth 1) x = 1 := by
      have hi := hH.initial_plus x hx0 (by norm_num; exact hx3)
      norm_num [weightedHat] at hi ⊢
      exact hi
    rw [hfinite]
    calc
      3 - x ≤ 2 * 1 := by linarith
      _ = 2 * (x ^ 2 * H.T (ErrorSign.ofDepth 1) x) :=
        congrArg (fun z : ℝ => 2 * z) hhat.symm
      _ = 2 * x ^ 2 * H.T (ErrorSign.ofDepth 1) x := by ring
  · have h3x : 3 ≤ x := le_of_not_ge hx3
    have hzero : finiteSourceLayer 1 2 1 x = 0 :=
      finiteSourceLayer_eq_zero_of_le 2 1 (by norm_num; exact h3x)
    rw [hzero, mul_zero]
    have hT0 : 0 ≤ H.T (ErrorSign.ofDepth 1) x :=
      (hH.positive _ x hx0).le
    positivity

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma132SlackFinal
section

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open SuzukiFiniteContinuousLayers
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 800000 in
private lemma pred_parityDomain_of_exact_threshold
    (N : ℕ) {x t : ℝ}
    (hN : 2 ≤ N) (hx : 2 + ((N % 2 : ℕ) : ℝ) ≤ x) (ht : t ∈ Ioi x) :
    t - 1 ∈ KappaOneModel.parityDomain 2 (N - 1) := by
  change x < t at ht
  have hflip : (N - 1) % 2 = 1 - N % 2 := by omega
  have hmod : N % 2 = 0 ∨ N % 2 = 1 := by omega
  rcases hmod with hmod | hmod
  · rw [hmod] at hx
    norm_num at hx
    unfold KappaOneModel.parityDomain
    rw [hflip, hmod]
    norm_num
    linarith
  · rw [hmod] at hx
    norm_num at hx
    unfold KappaOneModel.parityDomain
    rw [hflip, hmod]
    norm_num
    linarith

set_option maxHeartbeats 800000 in
private lemma integral_Ioi_hatTailIntegrand_minus_two
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    IntegrableOn (hatTailIntegrand H .minus) (Ioi (2 : ℝ)) ∧
      (∫ t in Ioi (2 : ℝ), hatTailIntegrand H .minus t) =
        weightedHat H .minus 2 := by
  let f : ℝ → ℝ := weightedHat H .minus
  let f' : ℝ → ℝ := fun t => -hatTailIntegrand H .minus t
  have hTcont : ContinuousAt (H.T .minus) 2 :=
    (hH.continuous .minus).continuousAt (isOpen_Ioi.mem_nhds (by norm_num))
  have hcont : ContinuousWithinAt f (Ici (2 : ℝ)) 2 := by
    exact ((continuousAt_id.pow 2).mul hTcont).continuousWithinAt
  have hderiv : ∀ x ∈ Ioi (2 : ℝ), HasDerivAt f (f' x) x := by
    intro x hx
    simpa [f, f', hatTailIntegrand, neg_mul] using
      hH.dde .minus x (by
        have hx' : 2 < x := hx
        norm_num [ErrorSign.epsilon]
        exact hx')
  have hnonpos : ∀ x ∈ Ioi (2 : ℝ), f' x ≤ 0 := by
    intro x hx
    have hx' : 2 < x := hx
    dsimp only [f', hatTailIntegrand]
    exact neg_nonpos.mpr (mul_nonneg (by linarith [hx'] : 0 ≤ x)
      (hH.positive .plus (x - 1) (by linarith [hx'])).le)
  have hi : IntegrableOn f' (Ioi (2 : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonpos hcont hderiv hnonpos
      (by simpa only [f] using hH.weighted_tendsto_zero .minus)
  have htail : IntegrableOn (hatTailIntegrand H .minus) (Ioi (2 : ℝ)) := by
    have hineg := hi.neg
    change IntegrableOn (fun t => -f' t) (Ioi (2 : ℝ)) at hineg
    exact hineg.congr (ae_of_all _ fun t => by simp [f', hatTailIntegrand])
  refine ⟨htail, ?_⟩
  have h := integral_Ioi_of_hasDerivAt_of_nonpos hcont hderiv hnonpos
    (by simpa only [f] using hH.weighted_tendsto_zero .minus)
  simpa only [f', MeasureTheory.integral_neg, zero_sub, neg_inj] using h

set_option maxHeartbeats 800000 in
private lemma shiftedHatTail_le_weightedHat
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    (N : ℕ) (x : ℝ) (_hN : 2 ≤ N)
    (hx : 2 + ((N % 2 : ℕ) : ℝ) ≤ x) :
    IntegrableOn
        (fun t => (t - 1) * H.T (ErrorSign.ofDepth N).opposite (t - 1))
        (Ioi x) ∧
      (∫ t in Ioi x,
          (t - 1) * H.T (ErrorSign.ofDepth N).opposite (t - 1)) ≤
        weightedHat H (ErrorSign.ofDepth N) x := by
  have hx2 : 2 ≤ x := by
    have hmod0 : (0 : ℝ) ≤ ((N % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hshift_meas : AEStronglyMeasurable
      (fun t => (t - 1) * H.T (ErrorSign.ofDepth N).opposite (t - 1))
      (volume.restrict (Ioi x)) := by
    apply ContinuousOn.aestronglyMeasurable
    · apply (continuousOn_id.sub continuousOn_const).mul
      apply (hH.continuous (ErrorSign.ofDepth N).opposite).comp
        (continuousOn_id.sub continuousOn_const)
      intro t ht
      change x < t at ht
      change 0 < t - 1
      linarith
    · exact measurableSet_Ioi
  have norm_bound : ∀ᵐ t ∂(volume.restrict (Ioi x)),
      ‖(t - 1) * H.T (ErrorSign.ofDepth N).opposite (t - 1)‖ ≤
        hatTailIntegrand H (ErrorSign.ofDepth N) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hxt : x < t := ht
    have hT0 : 0 ≤ H.T (ErrorSign.ofDepth N).opposite (t - 1) :=
      (hH.positive _ _ (by linarith)).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) hT0)]
    dsimp only [hatTailIntegrand]
    exact mul_le_mul_of_nonneg_right (by linarith) hT0
  have point_bound : ∀ᵐ t ∂(volume.restrict (Ioi x)),
      (t - 1) * H.T (ErrorSign.ofDepth N).opposite (t - 1) ≤
        hatTailIntegrand H (ErrorSign.ofDepth N) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hxt : x < t := ht
    have hT0 : 0 ≤ H.T (ErrorSign.ofDepth N).opposite (t - 1) :=
      (hH.positive _ _ (by linarith)).le
    dsimp only [hatTailIntegrand]
    exact mul_le_mul_of_nonneg_right (by linarith) hT0
  rcases Nat.even_or_odd N with hEven | hOdd
  · have hsign : ErrorSign.ofDepth N = .minus := ErrorSign.ofDepth_of_even hEven
    by_cases hxeq : x = 2
    · subst x
      rw [hsign]
      rcases integral_Ioi_hatTailIntegrand_minus_two hH with ⟨hHatInt, hHatEq⟩
      have hShiftInt : IntegrableOn
          (fun t => (t - 1) * H.T .plus (t - 1)) (Ioi (2 : ℝ)) := by
        apply hHatInt.mono'
        · simpa [hsign, ErrorSign.opposite] using hshift_meas
        · simpa [hsign, ErrorSign.opposite] using norm_bound
      refine ⟨hShiftInt, ?_⟩
      calc
        (∫ t in Ioi (2 : ℝ), (t - 1) * H.T .plus (t - 1)) ≤
            ∫ t in Ioi (2 : ℝ), hatTailIntegrand H .minus t :=
          MeasureTheory.integral_mono_ae hShiftInt hHatInt (by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            have hT0 : 0 ≤ H.T .plus (t - 1) :=
              (hH.positive _ _ (by linarith [show (2 : ℝ) < t from ht])).le
            dsimp only [hatTailIntegrand, ErrorSign.opposite]
            exact mul_le_mul_of_nonneg_right
              (by linarith [show (2 : ℝ) < t from ht]) hT0)
        _ = weightedHat H .minus 2 := hHatEq
    · have hxgt : 2 < x := lt_of_le_of_ne hx2 (Ne.symm hxeq)
      have htailCond : 2 + (ErrorSign.ofDepth N).epsilon < x := by
        rw [hsign]
        norm_num [ErrorSign.epsilon]
        exact hxgt
      have hHatInt := integrableOn_hatTailIntegrand_Ioi
        hH.toSection13HatContract (ErrorSign.ofDepth N) htailCond
      have hShiftInt := hHatInt.mono' hshift_meas norm_bound
      refine ⟨hShiftInt, ?_⟩
      calc
        (∫ t in Ioi x,
            (t - 1) * H.T (ErrorSign.ofDepth N).opposite (t - 1)) ≤
            ∫ t in Ioi x, hatTailIntegrand H (ErrorSign.ofDepth N) t :=
          MeasureTheory.integral_mono_ae hShiftInt hHatInt point_bound
        _ = weightedHat H (ErrorSign.ofDepth N) x :=
          integral_Ioi_hatTailIntegrand hH.toSection13HatContract _ htailCond
  · have hmod : N % 2 = 1 := Nat.odd_iff.mp hOdd
    have hsign : ErrorSign.ofDepth N = .plus := ErrorSign.ofDepth_of_odd hOdd
    rw [hmod] at hx
    norm_num at hx
    by_cases hx3 : x = 3
    · subst x
      rw [hsign]
      rcases lemma132_weightedHat_plus_three_endpoint_slack hH with ⟨hInt, hEq, _⟩
      refine ⟨by simpa only [ErrorSign.opposite] using hInt, ?_⟩
      change (∫ t in Ioi (3 : ℝ), (t - 1) * H.T .minus (t - 1)) ≤
        weightedHat H .plus 3
      rw [hEq]
      exact sub_le_self _ (lemma132HatTailSlack_pos hH).le
    · have hxgt : 3 < x := lt_of_le_of_ne hx (Ne.symm hx3)
      have htailCond : 2 + (ErrorSign.ofDepth N).epsilon < x := by
        rw [hsign]
        norm_num [ErrorSign.epsilon]
        exact hxgt
      have hHatInt := integrableOn_hatTailIntegrand_Ioi
        hH.toSection13HatContract (ErrorSign.ofDepth N) htailCond
      have hShiftInt := hHatInt.mono' hshift_meas norm_bound
      refine ⟨hShiftInt, ?_⟩
      calc
        (∫ t in Ioi x,
            (t - 1) * H.T (ErrorSign.ofDepth N).opposite (t - 1)) ≤
            ∫ t in Ioi x, hatTailIntegrand H (ErrorSign.ofDepth N) t :=
          MeasureTheory.integral_mono_ae hShiftInt hHatInt point_bound
        _ = weightedHat H (ErrorSign.ofDepth N) x :=
          integral_Ioi_hatTailIntegrand hH.toSection13HatContract _ htailCond

set_option maxHeartbeats 800000 in
theorem lemma132_finiteLayerHatUniform_slack
    {H : Section13HatLayers}
    (hH : Section13HatSourceContract H) :
    Section13FiniteLayerHatUniform H := by
  let δ : ℝ := lemma132HatTailSlack H
  let C : ℝ := max 2 (2 / δ)
  have hδ : 0 < δ := lemma132HatTailSlack_pos hH
  have hC2 : 2 ≤ C := le_max_left _ _
  have hC1 : 1 ≤ C := by linarith
  have hC0 : 0 ≤ C := by linarith
  have hCδ : 2 ≤ C * δ := by
    calc
      2 = (2 / δ) * δ := by field_simp
      _ ≤ C * δ := mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.le
  refine ⟨C, hC1, ?_⟩
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
      intro x hN hxdom
      by_cases hN1 : N = 1
      · subst N
        have hbase := lemma132_base_one_direct_two hH x hxdom
        have hx1 : 1 < x := by
          change 2 - 1 < x at hxdom
          norm_num at hxdom
          exact hxdom
        have hweight0 : 0 ≤ x ^ 2 * H.T (ErrorSign.ofDepth 1) x :=
          mul_nonneg (sq_nonneg x) (hH.positive _ x (by linarith)).le
        calc
          x * finiteSourceLayer 1 2 1 x ≤
              2 * (x ^ 2 * H.T (ErrorSign.ofDepth 1) x) := by
                simpa only [mul_assoc] using hbase
          _ ≤ C * (x ^ 2 * H.T (ErrorSign.ofDepth 1) x) :=
            mul_le_mul_of_nonneg_right hC2 hweight0
          _ = C * x ^ 2 * H.T (ErrorSign.ofDepth 1) x := by ring
      · have hN2 : 2 ≤ N := by omega
        have hpred : 1 ≤ N - 1 := by omega
        have hsignPred : ErrorSign.ofDepth (N - 1) =
            (ErrorSign.ofDepth N).opposite :=
          ErrorSign.ofDepth_pred_eq_opposite (by omega)
        have predecessor_bound (y : ℝ)
            (hy : 2 + ((N % 2 : ℕ) : ℝ) ≤ y) :
            ∀ t ∈ Ioi y,
              finiteSourceLayer 1 2 (N - 1) (t - 1) ≤
                C * ((t - 1) *
                  H.T (ErrorSign.ofDepth N).opposite (t - 1)) := by
          intro t ht
          have htdom := pred_parityDomain_of_exact_threshold N hN2 hy ht
          have hIH := ih (N - 1) (by omega) (t - 1) hpred htdom
          rw [hsignPred] at hIH
          have ht1 : 0 < t - 1 := by
            have hmod0 : (0 : ℝ) ≤ ((N % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
            change y < t at ht
            linarith
          apply le_of_mul_le_mul_left _ ht1
          calc
            (t - 1) * finiteSourceLayer 1 2 (N - 1) (t - 1) ≤
                C * (t - 1) ^ 2 *
                  H.T (ErrorSign.ofDepth N).opposite (t - 1) := hIH
            _ = (t - 1) *
                (C * ((t - 1) *
                  H.T (ErrorSign.ofDepth N).opposite (t - 1))) := by ring
        have high_bound : ∀ y : ℝ,
            2 + ((N % 2 : ℕ) : ℝ) ≤ y →
            y * finiteSourceLayer 1 2 N y ≤
              C * y ^ 2 * H.T (ErrorSign.ofDepth N) y := by
          intro y hy
          rcases Lemma132FiniteTailIdentity_exactRecursionThreshold N y hN2 hy with
            ⟨hFinInt, hFinTail⟩
          rcases shiftedHatTail_le_weightedHat hH N y hN2 hy with
            ⟨hShiftInt, hShiftTail⟩
          have hpoint := predecessor_bound y hy
          have hIntegral :
              (∫ t in Ioi y, finiteSourceLayer 1 2 (N - 1) (t - 1)) ≤
                ∫ t in Ioi y,
                  C * ((t - 1) *
                    H.T (ErrorSign.ofDepth N).opposite (t - 1)) := by
            apply MeasureTheory.integral_mono_ae hFinInt (hShiftInt.const_mul C)
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            exact hpoint t ht
          rw [MeasureTheory.integral_const_mul] at hIntegral
          calc
            y * finiteSourceLayer 1 2 N y =
                ∫ t in Ioi y, finiteSourceLayer 1 2 (N - 1) (t - 1) := hFinTail
            _ ≤ C * (∫ t in Ioi y,
                  (t - 1) * H.T (ErrorSign.ofDepth N).opposite (t - 1)) := hIntegral
            _ ≤ C * weightedHat H (ErrorSign.ofDepth N) y := by
              exact mul_le_mul_of_nonneg_left hShiftTail hC0
            _ = C * y ^ 2 * H.T (ErrorSign.ofDepth N) y := by
              rw [weightedHat]
              ring
        rcases Nat.even_or_odd N with hEven | hOdd
        · have hmod : N % 2 = 0 := Nat.even_iff.mp hEven
          apply high_bound x
          unfold KappaOneModel.parityDomain at hxdom
          rw [hmod] at hxdom ⊢
          norm_num at hxdom ⊢
          exact hxdom
        · have hmod : N % 2 = 1 := Nat.odd_iff.mp hOdd
          by_cases hx3 : x ≤ 3
          · have hx1 : 1 < x := by
              unfold KappaOneModel.parityDomain at hxdom
              rw [hmod] at hxdom
              norm_num at hxdom
              exact hxdom
            have hsource := finiteSourceLayer_odd_lowStrip_exact
              N x (by omega) hmod hx1 hx3
            rcases Lemma132FiniteTailIdentity_exactRecursionThreshold N 3 hN2
                (by rw [hmod]; norm_num) with ⟨hFinInt3, hFinTail3⟩
            rcases lemma132_weightedHat_plus_three_endpoint_slack hH with
              ⟨hShiftInt3, hShiftEq3, hWeightEq3⟩
            have hpoint3 := predecessor_bound 3 (by rw [hmod]; norm_num)
            have hIntegral3 :
                (∫ t in Ioi (3 : ℝ), finiteSourceLayer 1 2 (N - 1) (t - 1)) ≤
                  ∫ t in Ioi (3 : ℝ),
                    C * ((t - 1) * H.T .minus (t - 1)) := by
              apply MeasureTheory.integral_mono_ae hFinInt3
                (hShiftInt3.const_mul C)
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
              simpa [ErrorSign.ofDepth_of_odd hOdd, ErrorSign.opposite] using hpoint3 t ht
            rw [MeasureTheory.integral_const_mul, hShiftEq3, hWeightEq3] at hIntegral3
            have hAtThreeSlack :
                3 * finiteSourceLayer 1 2 N 3 ≤ C * (1 - δ) := by
              rw [hFinTail3]
              simpa [δ] using hIntegral3
            have hsign : ErrorSign.ofDepth N = .plus :=
              ErrorSign.ofDepth_of_odd hOdd
            have hhatx := hH.initial_plus x (by linarith) (by norm_num; exact hx3)
            have hweightedx : x ^ 2 * H.T .plus x = 1 := by
              norm_num [weightedHat] at hhatx ⊢
              exact hhatx
            calc
              x * finiteSourceLayer 1 2 N x =
                  (3 - x) + 3 * finiteSourceLayer 1 2 N 3 := hsource
              _ ≤ (3 - x) + C * (1 - δ) := add_le_add (le_refl _) hAtThreeSlack
              _ ≤ 2 + C * (1 - δ) := by linarith
              _ ≤ C := by nlinarith
              _ = C * (x ^ 2 * H.T .plus x) := by rw [hweightedx, mul_one]
              _ = C * x ^ 2 * H.T (ErrorSign.ofDepth N) x := by rw [hsign]; ring
          · apply high_bound x
            rw [hmod]
            norm_num
            exact le_of_not_ge hx3

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiEquation1055UniformStationary
section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval

namespace Section10Lemma1028PlusAssembly

open Section10Lemma1028
open Section10Lemma1028FirstCrossing
open Section10Equation1053
open Section10Equation1053NonCircular
open Section10Equation1053KernelExpansion
open Section10CanonicalXi

set_option maxHeartbeats 1600000 in
noncomputable def phiPlus (ξ : ℝ → ℝ) (c s : ℝ) : ℝ :=
  xiPhase ξ s + c * s

set_option maxHeartbeats 1600000 in
noncomputable def psiPlus (r ξ : ℝ → ℝ) (c s : ℝ) : ℝ :=
  phiPlus ξ c s - Real.log (r (s + 1))

set_option maxHeartbeats 1600000 in
noncomputable def envelopePlus (R ξ : ℝ → ℝ) (c s : ℝ) : ℝ :=
  R s * Real.exp (phiPlus ξ c s)

set_option maxHeartbeats 1600000 in
noncomputable def logEnvelopePlus (R ξ : ℝ → ℝ) (c s : ℝ) : ℝ :=
  Real.log (R s) + xiPhase ξ s + c * s

set_option maxHeartbeats 1600000 in
@[simp] lemma exp_neg_psiPlus
    {r ξ : ℝ → ℝ} {c t : ℝ} (hr : 0 < r (t + 1)) :
    Real.exp (-psiPlus r ξ c t) =
      r (t + 1) * Real.exp (-phiPlus ξ c t) := by
  rw [psiPlus, neg_sub, Real.exp_sub, Real.exp_log hr]
  rw [Real.exp_neg]
  rfl

set_option maxHeartbeats 1600000 in
theorem logEnvelopePlus_hasDerivAt
    {R ξ : ℝ → ℝ} (hξ : Proposition1020Xi ξ) {c s : ℝ}
    (hs : 0 < s) (hR : 0 < R s)
    (hDDE : HasDerivAt R (-(2 * R s + R (s - 1)) / s) s) :
    HasDerivAt (logEnvelopePlus R ξ c)
      (-R (s - 1) / (s * R s) + ξ s + c - 2 / s) s := by
  have hlog := hDDE.log (ne_of_gt hR)
  have hphase := xiPhase_hasDerivAt hξ s
  have hlin : HasDerivAt (fun u : ℝ => c * u) c s := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul c
  have hsum := (hlog.add hphase).add hlin
  have hcoeff :
      (-(2 * R s + R (s - 1)) / s) / R s + ξ s + c =
        -R (s - 1) / (s * R s) + ξ s + c - 2 / s := by
    field_simp [ne_of_gt hs, ne_of_gt hR]
    ring
  have hfun :
      ((fun y : ℝ => Real.log (R y)) + xiPhase ξ + fun u : ℝ => c * u) =
        logEnvelopePlus R ξ c := by
    funext u
    rfl
  rw [hfun] at hsum
  exact hsum.congr_deriv hcoeff

set_option maxHeartbeats 1600000 in
structure PlusFirstCrossing
    (R ξ : ℝ → ℝ) (c β s₀ : ℝ) where
  s : ℝ
  slope : ℝ → ℝ
  beta_lt_s₀ : β < s₀
  s₀_lt_s : s₀ < s
  beta_add_one_le_s : β + 1 ≤ s
  slope_continuousOn : ContinuousOn slope (Ioc β s)
  logEnvelope_continuousOn :
    ContinuousOn (logEnvelopePlus R ξ c) (Icc β s)
  hasDeriv : ∀ u ∈ Ioc β s,
    HasDerivAt (logEnvelopePlus R ξ c) (slope u) u
  initial_pos : ∀ u ∈ Icc β s₀, 0 < slope u
  before_crossing_pos : ∀ u, s₀ < u → u < s → 0 < slope u
  crossing_nonpos : slope s ≤ 0

set_option maxHeartbeats 1600000 in
lemma PlusFirstCrossing.slope_pos_before
    {R ξ : ℝ → ℝ} {c β s₀ : ℝ}
    (w : PlusFirstCrossing R ξ c β s₀)
    {u : ℝ} (hβu : β ≤ u) (hus : u < w.s) :
    0 < w.slope u := by
  by_cases hu : u ≤ s₀
  · exact w.initial_pos u ⟨hβu, hu⟩
  · exact w.before_crossing_pos u (lt_of_not_ge hu) hus

set_option maxHeartbeats 1600000 in
lemma PlusFirstCrossing.slope_at_crossing_eq_zero
    {R ξ : ℝ → ℝ} {c β s₀ : ℝ}
    (w : PlusFirstCrossing R ξ c β s₀) :
    w.slope w.s = 0 := by
  have hβs : β < w.s := w.beta_lt_s₀.trans w.s₀_lt_s
  have hsub : 𝓝[<] w.s ≤ 𝓝[Ioc β w.s] w.s := by
    rw [Filter.le_def]
    intro U hU
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hU ⊢
    obtain ⟨V, hV, hVU⟩ := hU
    refine ⟨V ∩ Ioi β, inter_mem hV (Ioi_mem_nhds hβs), ?_⟩
    intro u hu
    exact hVU ⟨hu.1.1, ⟨hu.1.2, hu.2.le⟩⟩
  have hsI : w.s ∈ Ioc β w.s := ⟨hβs, le_rfl⟩
  have hlim : Tendsto w.slope (𝓝[<] w.s) (𝓝 (w.slope w.s)) :=
    (w.slope_continuousOn w.s hsI).mono_left hsub
  have hevent : ∀ᶠ u in 𝓝[<] w.s, 0 ≤ w.slope u := by
    filter_upwards [eventually_mem_nhdsWithin,
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (Ioi_mem_nhds hβs)] with u hus hβu
    exact (w.slope_pos_before hβu.le hus).le
  exact le_antisymm w.crossing_nonpos (ge_of_tendsto hlim hevent)

set_option maxHeartbeats 1600000 in
lemma PlusFirstCrossing.stationary
    {R ξ : ℝ → ℝ} {c β s₀ : ℝ}
    (w : PlusFirstCrossing R ξ c β s₀) :
    HasDerivAt (logEnvelopePlus R ξ c) 0 w.s := by
  have hsI : w.s ∈ Ioc β w.s :=
    ⟨w.beta_lt_s₀.trans w.s₀_lt_s, le_rfl⟩
  simpa [w.slope_at_crossing_eq_zero] using w.hasDeriv w.s hsI

set_option maxHeartbeats 1600000 in
lemma PlusFirstCrossing.stationary_equation
    {R ξ : ℝ → ℝ} {c β s₀ : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (hξ : Proposition1020Xi ξ)
    (w : PlusFirstCrossing R ξ c β s₀) :
    ξ w.s + c - 2 / w.s = R (w.s - 1) / (w.s * R w.s) := by
  have hβs : β < w.s := w.beta_lt_s₀.trans w.s₀_lt_s
  have hs0 : 0 < w.s := by linarith [h.beta_ge_one]
  have hRs : 0 < R w.s := h.positive w.s (by
    linarith [w.beta_add_one_le_s])
  have hd := logEnvelopePlus_hasDerivAt hξ (c := c) hs0 hRs
    (h.original_dde w.s hβs)
  have hz := w.stationary
  have heq := hz.unique hd
  have hneg :
      -R (w.s - 1) / (w.s * R w.s) =
        -(R (w.s - 1) / (w.s * R w.s)) := by ring
  rw [hneg] at heq
  linarith

set_option maxHeartbeats 1600000 in
lemma PlusFirstCrossing.log_monotoneOn
    {R ξ : ℝ → ℝ} {c β s₀ : ℝ}
    (w : PlusFirstCrossing R ξ c β s₀) :
    MonotoneOn (logEnvelopePlus R ξ c) (Icc β w.s) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc β w.s)
    w.logEnvelope_continuousOn
  · intro u hu
    rw [interior_Icc] at hu
    exact (w.hasDeriv u ⟨hu.1, hu.2.le⟩).hasDerivWithinAt
  · intro u hu
    rw [interior_Icc] at hu
    exact (w.slope_pos_before hu.1.le hu.2).le

set_option maxHeartbeats 1600000 in
lemma envelopePlus_eq_exp_logEnvelopePlus_of_pos
    {R ξ : ℝ → ℝ} {c t : ℝ} (hRt : 0 < R t) :
    envelopePlus R ξ c t = Real.exp (logEnvelopePlus R ξ c t) := by
  rw [logEnvelopePlus, envelopePlus, phiPlus]
  calc
    R t * Real.exp (xiPhase ξ t + c * t) =
        Real.exp (Real.log (R t)) * Real.exp (xiPhase ξ t + c * t) := by
          rw [Real.exp_log hRt]
    _ = Real.exp (Real.log (R t) + (xiPhase ξ t + c * t)) := by
          rw [← Real.exp_add]
    _ = Real.exp (Real.log (R t) + xiPhase ξ t + c * t) := by
          congr 1
          ring

set_option maxHeartbeats 1600000 in
lemma PlusFirstCrossing.envelope_monotoneOn
    {R ξ : ℝ → ℝ} {c β s₀ : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (w : PlusFirstCrossing R ξ c β s₀) :
    MonotoneOn (envelopePlus R ξ c) (Icc β w.s) := by
  intro x hx y hy hxy
  have hRx : 0 < R x := h.positive x (by linarith [hx.1])
  have hRy : 0 < R y := h.positive y (by linarith [hy.1])
  rw [envelopePlus_eq_exp_logEnvelopePlus_of_pos hRx,
    envelopePlus_eq_exp_logEnvelopePlus_of_pos hRy]
  exact Real.exp_le_exp.mpr (w.log_monotoneOn hx hy hxy)

set_option maxHeartbeats 1600000 in
theorem PlusFirstCrossing.window_order
    {R ξ : ℝ → ℝ} {c β s₀ : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (w : PlusFirstCrossing R ξ c β s₀)
    {t : ℝ} (ht : t ∈ Icc (w.s - 1) w.s) :
    envelopePlus R ξ c (w.s - 1) ≤ envelopePlus R ξ c t ∧
      envelopePlus R ξ c t ≤ envelopePlus R ξ c w.s := by
  have hleftI : w.s - 1 ∈ Icc β w.s := by
    constructor <;> linarith [w.beta_add_one_le_s]
  have htI : t ∈ Icc β w.s :=
    ⟨by linarith [w.beta_add_one_le_s, ht.1], ht.2⟩
  have hsI : w.s ∈ Icc β w.s :=
    ⟨by linarith [w.beta_add_one_le_s], le_rfl⟩
  exact ⟨w.envelope_monotoneOn h hleftI htI ht.1,
    w.envelope_monotoneOn h htI hsI ht.2⟩

set_option maxHeartbeats 1600000 in
theorem plus_pairing_weighted_identity
    {R ξ : ℝ → ℝ} {β c s : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (hadj : h.adjoint = explicitKappaOneAdjointPlus)
    (hβs : β < s) (hs2 : 2 ≤ s) :
    s * explicitKappaOneAdjointPlus s * R s =
      ∫ t in s - 1..s,
        envelopePlus R ξ c t *
          Real.exp (-psiPlus explicitKappaOneAdjointPlus ξ c t) := by
  have hp := h.pairing_zero s hβs
  rw [hadj] at hp
  rw [hp]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (s - 1) s := by
    simpa [uIcc_of_le (by linarith : s - 1 ≤ s)] using ht
  have hr : 0 < explicitKappaOneAdjointPlus (t + 1) :=
    explicitKappaOneAdjointPlus_pos (by linarith [ht'.1])
  change explicitKappaOneAdjointPlus (t + 1) * R t =
    envelopePlus R ξ c t *
      Real.exp (-psiPlus explicitKappaOneAdjointPlus ξ c t)
  rw [exp_neg_psiPlus hr]
  dsimp [envelopePlus]
  have hexp : Real.exp (phiPlus ξ c t) * Real.exp (-phiPlus ξ c t) = 1 := by
    rw [← Real.exp_add]
    simp
  calc
    explicitKappaOneAdjointPlus (t + 1) * R t =
        explicitKappaOneAdjointPlus (t + 1) * R t *
          (Real.exp (phiPlus ξ c t) * Real.exp (-phiPlus ξ c t)) := by
            rw [hexp, mul_one]
    _ = R t * Real.exp (phiPlus ξ c t) *
          (explicitKappaOneAdjointPlus (t + 1) *
            Real.exp (-phiPlus ξ c t)) := by ring

set_option maxHeartbeats 1600000 in
theorem plus_pairing_ge_leftEndpoint_kernel
    {R ξ : ℝ → ℝ} {c β s₀ : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (hadj : h.adjoint = explicitKappaOneAdjointPlus)
    (w : PlusFirstCrossing R ξ c β s₀)
    (hs2 : 2 ≤ w.s)
    (hprodInt : IntervalIntegrable
      (fun t => envelopePlus R ξ c t *
        Real.exp (-psiPlus explicitKappaOneAdjointPlus ξ c t))
      volume (w.s - 1) w.s)
    (hkernelInt : IntervalIntegrable
      (fun t => Real.exp (-psiPlus explicitKappaOneAdjointPlus ξ c t))
      volume (w.s - 1) w.s) :
    envelopePlus R ξ c (w.s - 1) *
        (∫ t in w.s - 1..w.s,
          Real.exp (-psiPlus explicitKappaOneAdjointPlus ξ c t)) ≤
      w.s * explicitKappaOneAdjointPlus w.s * R w.s := by
  have hβs : β < w.s := w.beta_lt_s₀.trans w.s₀_lt_s
  rw [plus_pairing_weighted_identity h hadj hβs hs2]
  calc
    envelopePlus R ξ c (w.s - 1) *
        (∫ t in w.s - 1..w.s,
          Real.exp (-psiPlus explicitKappaOneAdjointPlus ξ c t)) =
      ∫ t in w.s - 1..w.s,
        envelopePlus R ξ c (w.s - 1) *
          Real.exp (-psiPlus explicitKappaOneAdjointPlus ξ c t) := by
            rw [intervalIntegral.integral_const_mul]
    _ ≤ ∫ t in w.s - 1..w.s,
        envelopePlus R ξ c t *
          Real.exp (-psiPlus explicitKappaOneAdjointPlus ξ c t) := by
            apply intervalIntegral.integral_mono_on (by linarith)
            · exact hkernelInt.const_mul _
            · exact hprodInt
            · intro t ht
              exact mul_le_mul_of_nonneg_right
                ((w.window_order h ht).1) (Real.exp_pos _).le

set_option maxHeartbeats 1600000 in
noncomputable def plusPairingScalarRatio
    (ξ : ℝ → ℝ) (c s : ℝ) : ℝ :=
  (ξ s + c - 2 / s) *
    (∫ t in s - 1..s,
      Real.exp (-psiPlus explicitKappaOneAdjointPlus ξ c t)) /
    Real.exp (-psiPlus explicitKappaOneAdjointPlus ξ c (s - 1))

set_option maxHeartbeats 1600000 in
theorem plusFirstCrossing_scalarRatio_le_one
    {R : ℝ → ℝ} {β c s₀ : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (hadj : h.adjoint = explicitKappaOneAdjointPlus)
    (w : PlusFirstCrossing R xi c β s₀) :
    plusPairingScalarRatio xi c w.s ≤ 1 := by
  have hs2 : 2 ≤ w.s := by linarith [h.beta_ge_one, w.beta_add_one_le_s]
  have hs0 : 0 < w.s := by linarith
  have hRs : 0 < R w.s := h.positive w.s (by
    linarith [w.beta_add_one_le_s])
  have hadjs : 0 < explicitKappaOneAdjointPlus w.s :=
    explicitKappaOneAdjointPlus_pos hs2
  have hkernelCont : ContinuousOn
      (fun t => Real.exp (-psiPlus explicitKappaOneAdjointPlus xi c t))
      (Icc (w.s - 1) w.s) := by
    intro t ht
    have hadjpos : 0 < explicitKappaOneAdjointPlus (t + 1) :=
      explicitKappaOneAdjointPlus_pos (by linarith [ht.1])
    have hadjcont : ContinuousAt
        (fun u : ℝ => explicitKappaOneAdjointPlus (u + 1)) t := by
      dsimp [explicitKappaOneAdjointPlus]
      fun_prop
    have hphase : ContinuousAt (phiPlus xi c) t := by
      exact ((xiPhase_hasDerivAt canonicalXi_proposition1020 t).add
        (by simpa only [id_eq, mul_one] using
          (hasDerivAt_id t).const_mul c)).continuousAt
    have hpsi : ContinuousAt (psiPlus explicitKappaOneAdjointPlus xi c) t :=
      hphase.sub (hadjcont.log (ne_of_gt hadjpos))
    exact (Real.continuous_exp.continuousAt.comp hpsi.neg).continuousWithinAt
  have hkernelInt : IntervalIntegrable
      (fun t => Real.exp (-psiPlus explicitKappaOneAdjointPlus xi c t))
      volume (w.s - 1) w.s :=
    hkernelCont.intervalIntegrable_of_Icc (by linarith)
  have hprodCont : ContinuousOn
      (fun t => envelopePlus R xi c t *
        Real.exp (-psiPlus explicitKappaOneAdjointPlus xi c t))
      (Icc (w.s - 1) w.s) := by
    intro t ht
    have hRc : ContinuousAt R t :=
      h.continuous.continuousAt
        (Ioi_mem_nhds (by linarith [w.beta_add_one_le_s, ht.1]))
    have hphase : ContinuousAt (phiPlus xi c) t := by
      exact ((xiPhase_hasDerivAt canonicalXi_proposition1020 t).add
        (by simpa only [id_eq, mul_one] using
          (hasDerivAt_id t).const_mul c)).continuousAt
    exact (hRc.mul (Real.continuous_exp.continuousAt.comp hphase)).continuousWithinAt.mul
      (hkernelCont t ht)
  have hprodInt : IntervalIntegrable
      (fun t => envelopePlus R xi c t *
        Real.exp (-psiPlus explicitKappaOneAdjointPlus xi c t))
      volume (w.s - 1) w.s :=
    hprodCont.intervalIntegrable_of_Icc (by linarith)
  have hpair := plus_pairing_ge_leftEndpoint_kernel h hadj w hs2 hprodInt hkernelInt
  have hAeq := w.stationary_equation h canonicalXi_proposition1020
  have hdenPos : 0 < w.s * explicitKappaOneAdjointPlus w.s * R w.s :=
    mul_pos (mul_pos hs0 hadjs) hRs
  have hratio : plusPairingScalarRatio xi c w.s =
      (envelopePlus R xi c (w.s - 1) *
        (∫ t in w.s - 1..w.s,
          Real.exp (-psiPlus explicitKappaOneAdjointPlus xi c t))) /
        (w.s * explicitKappaOneAdjointPlus w.s * R w.s) := by
    unfold plusPairingScalarRatio
    have hadjs' : 0 < explicitKappaOneAdjointPlus (w.s - 1 + 1) := by
      simpa only [sub_add_cancel] using hadjs
    rw [hAeq, exp_neg_psiPlus hadjs']
    simp only [sub_add_cancel]
    dsimp [envelopePlus]
    field_simp [ne_of_gt hs0, ne_of_gt hRs, ne_of_gt hadjs,
      Real.exp_ne_zero]
    have hcancel :
        Real.exp (-phiPlus xi c (w.s - 1)) *
          Real.exp (phiPlus xi c (w.s - 1)) = 1 := by
      rw [← Real.exp_add]
      simp
    let I : ℝ := R (w.s - 1) * (∫ t in w.s - 1..w.s,
      Real.exp (-psiPlus explicitKappaOneAdjointPlus xi c t))
    change I = I * Real.exp (-phiPlus xi c (w.s - 1)) *
      Real.exp (phiPlus xi c (w.s - 1))
    calc
      I = I * 1 := by ring
      _ = I * (Real.exp (-phiPlus xi c (w.s - 1)) *
            Real.exp (phiPlus xi c (w.s - 1))) := by rw [hcancel]
      _ = _ := by ring
  rw [hratio]
  exact (div_le_one hdenPos).2 hpair

set_option maxHeartbeats 1600000 in
def ProducesPlusFirstCrossing
    (R : ℝ → ℝ) (β c S : ℝ) : Prop :=
  ∀ v, S ≤ v → normalizedMinusBase R xi v + c ≤ 0 →
    ∃ w : PlusFirstCrossing R xi c β S, S ≤ w.s

set_option maxHeartbeats 1600000 in
lemma normalizedMinusBase_continuousAt
    {R : ℝ → ℝ} {β s : ℝ} (h : FirstCrossingDDEApparatus R β)
    (hβs : β < s) : ContinuousAt (normalizedMinusBase R xi) s := by
  exact Section10MinusFirstCrossingProducer.normalizedMinusBase_continuousAt h hβs

set_option maxHeartbeats 1600000 in
theorem plusFirstCrossing_of_reaches
    {R : ℝ → ℝ} {β c S v : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (hβS : β < S) (hβoneS : β + 1 ≤ S)
    (hinitial : ∀ u ∈ Icc β S, 0 < normalizedMinusBase R xi u + c)
    (hSv : S ≤ v) (hv : normalizedMinusBase R xi v + c ≤ 0) :
    ∃ w : PlusFirstCrossing R xi c β S, S ≤ w.s := by
  let f : ℝ → ℝ := fun u => normalizedMinusBase R xi u + c
  let K : Set ℝ := Icc S v ∩ f ⁻¹' Iic 0
  have hfcont : ContinuousOn f (Icc S v) := by
    intro u hu
    exact ((normalizedMinusBase_continuousAt h (hβS.trans_le hu.1)).add
      continuousAt_const).continuousWithinAt
  have hKclosed : IsClosed K :=
    hfcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hKcompact : IsCompact K :=
    isCompact_Icc.of_isClosed_subset hKclosed inter_subset_left
  have hvK : v ∈ K := ⟨⟨hSv, le_rfl⟩, hv⟩
  obtain ⟨s, hsK, hsleast⟩ := hKcompact.exists_isLeast ⟨v, hvK⟩
  have hSs : S ≤ s := hsK.1.1
  have hsv : s ≤ v := hsK.1.2
  have hcross : f s ≤ 0 := hsK.2
  have hSlt : S < s := by
    apply lt_of_le_of_ne hSs
    intro hEq
    have hfS : 0 < f S := hinitial S ⟨hβS.le, le_rfl⟩
    rw [← hEq] at hcross
    exact (not_le_of_gt hfS) hcross
  have hslopeCont : ContinuousOn f (Ioc β s) := by
    intro u hu
    exact ((normalizedMinusBase_continuousAt h hu.1).add
      continuousAt_const).continuousWithinAt
  have hlogCont : ContinuousOn (logEnvelopePlus R xi c) (Icc β s) := by
    intro u hu
    have huR : β - 1 < u := by linarith [hu.1]
    have hRu : 0 < R u := h.positive u huR
    have hRc : ContinuousAt R u :=
      h.continuous.continuousAt (Ioi_mem_nhds huR)
    have hphase : ContinuousAt (xiPhase xi) u :=
      (xiPhase_hasDerivAt canonicalXi_proposition1020 u).continuousAt
    exact ((hRc.log (ne_of_gt hRu)).add hphase |>.add
      ((hasDerivAt_id u).const_mul c).continuousAt).continuousWithinAt
  have hderiv : ∀ u ∈ Ioc β s,
      HasDerivAt (logEnvelopePlus R xi c) (f u) u := by
    intro u hu
    have hu0 : 0 < u := by linarith [h.beta_ge_one, hu.1]
    have hRu : 0 < R u := h.positive u (by linarith [hu.1])
    have hd := logEnvelopePlus_hasDerivAt canonicalXi_proposition1020
      (c := c) hu0 hRu (h.original_dde u hu.1)
    convert hd using 1
    dsimp [f, normalizedMinusBase]
    ring
  have hbefore : ∀ u, S < u → u < s → 0 < f u := by
    intro u hSu hus
    have huv : u ≤ v := le_trans hus.le hsv
    by_contra hn
    have hfu : f u ≤ 0 := le_of_not_gt hn
    have huK : u ∈ K := ⟨⟨hSu.le, huv⟩, hfu⟩
    exact (not_le_of_gt hus) (hsleast huK)
  let w : PlusFirstCrossing R xi c β S :=
    { s := s
      slope := f
      beta_lt_s₀ := hβS
      s₀_lt_s := hSlt
      beta_add_one_le_s := hβoneS.trans hSs
      slope_continuousOn := hslopeCont
      logEnvelope_continuousOn := hlogCont
      hasDeriv := hderiv
      initial_pos := hinitial
      before_crossing_pos := hbefore
      crossing_nonpos := hcross }
  exact ⟨w, hSs⟩

set_option maxHeartbeats 1600000 in
theorem producesPlusFirstCrossing
    {R : ℝ → ℝ} {β c S : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (hβS : β < S) (hβoneS : β + 1 ≤ S)
    (hinitial : ∀ u ∈ Icc β S, 0 < normalizedMinusBase R xi u + c) :
    ProducesPlusFirstCrossing R β c S := by
  intro v hSv hv
  exact plusFirstCrossing_of_reaches h hβS hβoneS hinitial hSv hv

set_option maxHeartbeats 1600000 in
structure Section10PlusCommonMajorant (R : ℝ → ℝ) where
  cPlus : ℝ
  cutoff : ℝ
  one_le_cPlus : 1 ≤ cPlus
  four_le_cutoff : 4 ≤ cutoff
  envelope_slope_nonneg : ∀ s, cutoff ≤ s →
    0 ≤ -(R (s - 1)) + s * (xi s + cPlus - 2 / s) * R s

end Section10Lemma1028PlusAssembly

namespace Section10Equation1055UniformStationary

open Section10Lemma1028
open Section10Lemma1028FirstCrossing
open Section10Equation1053NonCircular
open Section10CanonicalXi
open Section10Lemma1028PlusAssembly

end Section10Equation1055UniformStationary

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiEquation1055SourceExpansion
section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval

namespace Section10Equation1055SourceExpansion

open Section10Lemma1028
open Section10Lemma1028FirstCrossing
open Section10Equation1053NonCircular
open Section10Equation1053KernelExpansion
open Section10CanonicalXi
open Section10Lemma1028PlusAssembly
open Section10Equation1055UniformStationary
open Section10Equation1056ScalarAbsorption

set_option maxHeartbeats 2400000 in
lemma psiPlus_kappaOne_hasDerivAt
    {c s : ℝ} (hs : 1 ≤ s) :
    HasDerivAt (psiPlus explicitKappaOneAdjointPlus xi c)
      (xi s + c - kappaOneLogSlope s) s := by
  have hpos : 0 < explicitKappaOneAdjointPlus (s + 1) :=
    explicitKappaOneAdjointPlus_pos (by linarith)
  have hadj0 : HasDerivAt explicitKappaOneAdjointPlus
      (2 * (s + 1) - 2) (s + 1) := by
    have hp := ((hasDerivAt_pow 2 (s + 1)).sub
      ((hasDerivAt_id (s + 1)).const_mul 2) |>.add_const (1 / 2))
    exact hp.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun _ => rfl))
      |>.congr_deriv (by norm_num)
  have hadj := hadj0.comp s ((hasDerivAt_id s).add_const 1)
  have hlog := hadj.log (ne_of_gt hpos)
  have hphase := (xiPhase_hasDerivAt canonicalXi_proposition1020 s).add
    (by simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul c)
  have hout := hphase.sub hlog
  have hden : 2 * s ^ 2 - 1 ≠ 0 := by nlinarith [sq_nonneg s]
  have hadjNe : explicitKappaOneAdjointPlus (s + 1) ≠ 0 := ne_of_gt hpos
  have hslope : (2 * (s + 1) - 2) * 1 /
      (explicitKappaOneAdjointPlus ∘ fun x => id x + 1) s =
        kappaOneLogSlope s := by
    simp only [Function.comp_apply, id_eq]
    dsimp [explicitKappaOneAdjointPlus, kappaOneLogSlope]
    apply (div_eq_div_iff hadjNe hden).2
    dsimp [explicitKappaOneAdjointPlus]
    ring
  apply (hout.congr_deriv (by rw [hslope])).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun _ => rfl)

set_option maxHeartbeats 2400000 in
lemma one_div_le_xi_deriv {u : ℝ} (hu : 1 < u) :
    1 / u ≤ deriv xi u := by
  have hu0 : 0 < u := by linarith
  have hx0 : 0 < xi u := xi_pos hu
  have hB : 0 < u * (xi u - 1) + 1 := by
    have hD := xiSlope_pos hu
    rw [xiSlope_eq hu] at hD
    rcases div_pos_iff.mp hD with h | h
    · exact h.1
    · exfalso
      linarith [h.2, hx0]
  have hden : 0 < u * (u * (xi u - 1) + 1) := mul_pos hu0 hB
  have herr : 0 ≤ (u - 1) / (u * (u * (xi u - 1) + 1)) :=
    div_nonneg (by linarith) hden.le
  have heq := xi_deriv_sub_reciprocal_eq hu
  linarith

set_option maxHeartbeats 2400000 in
lemma xi_window_linear_lower {s t : ℝ}
    (hs : Real.exp 2 + 1 ≤ s) (ht : t ∈ Icc (s - 1) s) :
    xi t ≤ xi s - (s - t) / s := by
  let g : ℝ → ℝ := fun u => xi u - u / s
  have hs0 : 0 < s := by linarith [Real.exp_pos 2]
  have hexpOne : 1 < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hcont : ContinuousOn g (Icc (s - 1) s) :=
    (xi_continuous.sub (continuous_id.div_const s)).continuousOn
  have hmono : MonotoneOn g (Icc (s - 1) s) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (s - 1) s) hcont
    · intro u hu
      rw [interior_Icc] at hu
      have huExp : Real.exp 2 ≤ u := by linarith [hu.1]
      have hu1 : 1 < u := by linarith
      exact ((xi_hasDerivAt hu1).sub
        ((hasDerivAt_id u).div_const s)).hasDerivWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have hu1 : 1 < u := by linarith [hu.1]
      have hu0 : 0 < u := by linarith
      have hus : u ≤ s := hu.2.le
      have hrecip : 1 / s ≤ 1 / u := by
        exact one_div_le_one_div_of_le hu0 hus
      have hdx : 1 / u ≤ deriv xi u := one_div_le_xi_deriv hu1
      rw [← xi_deriv hu1]
      exact sub_nonneg.mpr (hrecip.trans hdx)
  have hm := hmono ht (by exact ⟨by linarith, le_rfl⟩) ht.2
  dsimp [g] at hm ⊢
  field_simp [ne_of_gt hs0] at hm ⊢
  linarith

set_option maxHeartbeats 2400000 in
lemma two_div_lt_kappaOneLogSlope {s : ℝ} (hs : 1 ≤ s) :
    2 / s < kappaOneLogSlope s := by
  have hs0 : 0 < s := by linarith
  have hden : 0 < 2 * s ^ 2 - 1 := by nlinarith [sq_nonneg s]
  dsimp [kappaOneLogSlope]
  apply (div_lt_div_iff₀ hs0 hden).2
  nlinarith

set_option maxHeartbeats 2400000 in
lemma psiPlus_secant_upper
    {c s t : ℝ} (hs : Real.exp 2 + 1 ≤ s)
    (ht : t ∈ Icc (s - 1) s) :
    psiPlus explicitKappaOneAdjointPlus xi c t -
        psiPlus explicitKappaOneAdjointPlus xi c (s - 1) ≤
      (xi s + c - 2 / s) * (t - (s - 1)) -
        ((t - (s - 1)) - (t - (s - 1)) ^ 2 / 2) / s := by
  let A : ℝ := xi s + c - 2 / s
  let model : ℝ → ℝ := fun u =>
    A * (u - (s - 1)) -
      ((u - (s - 1)) - (u - (s - 1)) ^ 2 / 2) / s
  let g : ℝ → ℝ := fun u => model u -
    (psiPlus explicitKappaOneAdjointPlus xi c u -
      psiPlus explicitKappaOneAdjointPlus xi c (s - 1))
  have hs0 : 0 < s := by linarith [Real.exp_pos 2]
  have hexpOne : 1 < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hexpTwo : 2 < Real.exp 2 := by
    nlinarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
  have hcont : ContinuousOn g (Icc (s - 1) s) := by
    intro u hu
    have hp := (psiPlus_kappaOne_hasDerivAt
      (c := c) (s := u) (by linarith [hu.1])).continuousAt
    exact (by fun_prop : ContinuousAt model u) |>.sub
      (hp.sub continuousAt_const) |>.continuousWithinAt
  have hmono : MonotoneOn g (Icc (s - 1) s) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (s - 1) s) hcont
    · intro u hu
      rw [interior_Icc] at hu
      have huI : u ∈ Icc (s - 1) s := ⟨hu.1.le, hu.2.le⟩
      have hu1 : 1 ≤ u := by linarith [hu.1]
      have hmodel : HasDerivAt model
          (A - (1 - (u - (s - 1))) / s) u := by
        dsimp [model]
        have hd := (((hasDerivAt_id u).sub_const (s - 1)).const_mul A).sub
          ((((hasDerivAt_id u).sub_const (s - 1)).sub
            (((((hasDerivAt_id u).sub_const (s - 1)).pow 2).div_const 2))).div_const s)
        apply hd.congr_deriv
        simp only [id_eq]
        field_simp [ne_of_gt hs0]
        ring
      exact (hmodel.sub ((psiPlus_kappaOne_hasDerivAt
        (c := c) (s := u) hu1).sub_const _)).hasDerivWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have huI : u ∈ Icc (s - 1) s := ⟨hu.1.le, hu.2.le⟩
      have hu1 : 1 ≤ u := by linarith [hu.1]
      have hxi := xi_window_linear_lower hs huI
      have hk := two_div_lt_kappaOneLogSlope hu1
      have hder := (psiPlus_kappaOne_hasDerivAt (c := c) (s := u) hu1).deriv
      change 0 ≤ (A - (1 - (u - (s - 1))) / s) -
        (xi u + c - kappaOneLogSlope u)
      dsimp [A]
      have htwo : 2 / s ≤ kappaOneLogSlope u := by
        have hks : kappaOneLogSlope s ≤ kappaOneLogSlope u :=
          kappaOneLogSlope_antitoneOn
            (show u ∈ Ici 2 by change 2 ≤ u; linarith [hu.1])
            (show s ∈ Ici 2 by change 2 ≤ s; linarith) hu.2.le
        exact (two_div_lt_kappaOneLogSlope (by linarith)).le.trans hks
      have hid : 1 - (u - (s - 1)) = s - u := by ring
      rw [hid]
      linarith
  have hout := hmono (by exact ⟨le_rfl, by linarith⟩) ht ht.1
  dsimp [g, model, A] at hout ⊢
  norm_num at hout
  linarith

set_option maxHeartbeats 2400000 in
lemma plus_expansion_integral
    {A s : ℝ} (hA : A ≠ 0) (hs : s ≠ 0) :
    (∫ t in s - 1..s,
      Real.exp (-A * (t - (s - 1))) *
        (1 + (t - (s - 1)) / (2 * s))) =
      (1 - Real.exp (-A)) / A +
        (1 - (A + 1) * Real.exp (-A)) / (2 * s * A ^ 2) := by
  let F : ℝ → ℝ := fun t =>
    -Real.exp (-A * (t - (s - 1))) / A -
      Real.exp (-A * (t - (s - 1))) *
        (A * (t - (s - 1)) + 1) / (2 * s * A ^ 2)
  have hder : ∀ t ∈ uIcc (s - 1) s,
      HasDerivAt F
        (Real.exp (-A * (t - (s - 1))) *
          (1 + (t - (s - 1)) / (2 * s))) t := by
    intro t _
    dsimp [F]
    have he := (((hasDerivAt_id t).sub_const (s - 1)).const_mul (-A)).exp
    have hd := (he.neg.div_const A).sub
      ((he.mul (((hasDerivAt_id t).sub_const (s - 1)).const_mul A |>.add_const 1)).div_const
        (2 * s * A ^ 2))
    apply hd.congr_deriv
    simp only [id_eq]
    field_simp [hA, hs]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder]
  · dsimp [F]
    rw [show s - (s - 1) = 1 by ring]
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
    field_simp [hA, hs]
    ring
  · exact ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).mul
        (continuous_const.add
          ((continuous_id.sub continuous_const).div_const (2 * s)))).intervalIntegrable _ _

set_option maxHeartbeats 2400000 in
theorem equation1055_internal_strict
    {c s : ℝ} (hc : 64 ≤ c) (hs : Real.exp 2 + 1 ≤ s) :
    1 < plusPairingScalarRatio xi c s := by
  let A : ℝ := xi s + c - 2 / s
  have hs0 : 0 < s := by linarith [Real.exp_pos 2]
  have hexpOne : 1 < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hs1 : 1 < s := by linarith
  have hx2 : 2 < xi s := two_lt_xi (by linarith)
  have htwo : 2 / s ≤ 1 := (div_le_iff₀ hs0).2 (by linarith)
  have htwo0 : 0 ≤ 2 / s := div_nonneg (by norm_num) hs0.le
  have hA64 : 64 ≤ A := by dsimp [A]; linarith
  have hA : 0 < A := by linarith
  have hA0 : A ≠ 0 := ne_of_gt hA
  have hphaseInt : IntervalIntegrable
      (fun t => Real.exp (-psiPlus explicitKappaOneAdjointPlus xi c t))
      volume (s - 1) s := by
    have hcont : ContinuousOn
        (fun t => Real.exp (-psiPlus explicitKappaOneAdjointPlus xi c t))
        (Icc (s - 1) s) := by
      intro t ht
      exact (Real.continuous_exp.continuousAt.comp
        (psiPlus_kappaOne_hasDerivAt (c := c) (s := t)
          (by linarith [ht.1])).continuousAt.neg).continuousWithinAt
    exact hcont.intervalIntegrable_of_Icc (by linarith)
  have hnorm :
      (∫ t in s - 1..s,
        Real.exp (-psiPlus explicitKappaOneAdjointPlus xi c t)) /
          Real.exp (-psiPlus explicitKappaOneAdjointPlus xi c (s - 1)) =
      ∫ t in s - 1..s,
        Real.exp (-(psiPlus explicitKappaOneAdjointPlus xi c t -
          psiPlus explicitKappaOneAdjointPlus xi c (s - 1))) := by
    rw [div_eq_iff (Real.exp_ne_zero _)]
    rw [← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [← Real.exp_add]
    congr 1
    ring
  have hpoint : ∀ t ∈ Icc (s - 1) s,
      Real.exp (-A * (t - (s - 1))) *
          (1 + (t - (s - 1)) / (2 * s)) ≤
        Real.exp (-(psiPlus explicitKappaOneAdjointPlus xi c t -
          psiPlus explicitKappaOneAdjointPlus xi c (s - 1))) := by
    intro t ht
    let u := t - (s - 1)
    have hu0 : 0 ≤ u := by dsimp [u]; linarith [ht.1]
    have hu1 : u ≤ 1 := by dsimp [u]; linarith [ht.2]
    have hquad : u / 2 ≤ u - u ^ 2 / 2 := by nlinarith
    have hcorr0 : 0 ≤ (u - u ^ 2 / 2) / s :=
      div_nonneg ((div_nonneg hu0 (by norm_num)).trans hquad) hs0.le
    have hsec := psiPlus_secant_upper (c := c) hs ht
    have hexpsec :
        Real.exp (-A * u + (u - u ^ 2 / 2) / s) ≤
          Real.exp (-(psiPlus explicitKappaOneAdjointPlus xi c t -
            psiPlus explicitKappaOneAdjointPlus xi c (s - 1))) := by
      apply Real.exp_le_exp.mpr
      dsimp [A, u] at hsec ⊢
      linarith
    have hexpcorr : 1 + u / (2 * s) ≤
        Real.exp ((u - u ^ 2 / 2) / s) := by
      have hlin := Real.add_one_le_exp ((u - u ^ 2 / 2) / s)
      have : u / (2 * s) ≤ (u - u ^ 2 / 2) / s := by
        rw [show u / (2 * s) = (u / 2) / s by ring]
        apply (div_le_div_iff_of_pos_right hs0).2
        exact hquad
      linarith
    calc
      Real.exp (-A * u) * (1 + u / (2 * s)) ≤
          Real.exp (-A * u) * Real.exp ((u - u ^ 2 / 2) / s) :=
        mul_le_mul_of_nonneg_left hexpcorr (Real.exp_pos _).le
      _ = Real.exp (-A * u + (u - u ^ 2 / 2) / s) := by rw [← Real.exp_add]
      _ ≤ _ := hexpsec
  have hleftInt : IntervalIntegrable
      (fun t => Real.exp (-A * (t - (s - 1))) *
        (1 + (t - (s - 1)) / (2 * s))) volume (s - 1) s :=
    ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).mul
        (continuous_const.add
          ((continuous_id.sub continuous_const).div_const (2 * s)))).intervalIntegrable _ _
  have hrightInt : IntervalIntegrable
      (fun t => Real.exp (-(psiPlus explicitKappaOneAdjointPlus xi c t -
        psiPlus explicitKappaOneAdjointPlus xi c (s - 1)))) volume (s - 1) s := by
    convert hphaseInt.const_mul
      (Real.exp (psiPlus explicitKappaOneAdjointPlus xi c (s - 1))) using 1
    ext t
    rw [← Real.exp_add]
    ring_nf
  have hint := intervalIntegral.integral_mono_on (by linarith)
    hleftInt hrightInt hpoint
  rw [plus_expansion_integral hA0 (ne_of_gt hs0)] at hint
  have hexpc : 4 * c < Real.exp (c - 1) := by
    have hz : 0 < (c - 1) / 2 := by linarith
    have he := Real.add_one_lt_exp (ne_of_gt hz)
    have hpoly : 4 * c < (1 + (c - 1) / 2) ^ 2 := by nlinarith
    calc
      4 * c < (1 + (c - 1) / 2) ^ 2 := hpoly
      _ < (Real.exp ((c - 1) / 2)) ^ 2 := by nlinarith [Real.exp_pos ((c - 1) / 2)]
      _ = Real.exp (c - 1) := by rw [pow_two, ← Real.exp_add]; congr 1; ring
  have hAupper : A ≤ c * xi s := by
    dsimp [A]
    have hsum : xi s + c ≤ c * xi s := by nlinarith
    linarith
  have hExpA : 2 * s * A + A + 1 < Real.exp A := by
    have hAs : A + 1 ≤ s * A := by nlinarith [hA64]
    have hlhs : 2 * s * A + A + 1 ≤ 3 * s * A := by linarith
    have hmid : 3 * s * A ≤ 3 * s * (c * xi s) :=
      mul_le_mul_of_nonneg_left hAupper (by positivity)
    have heqxi : Real.exp (xi s) = 1 + s * xi s := by
      linarith [xi_equation hs1]
    have hminus : -1 < -2 / s := by
      have : 2 / s < 1 := by
        apply (div_lt_iff₀ hs0).2
        linarith
      rw [show -2 / s = -(2 / s) by ring]
      exact neg_lt_neg this
    have hexpLower : Real.exp (c - 1) * Real.exp (xi s) < Real.exp A := by
      rw [← Real.exp_add]
      apply Real.exp_lt_exp.mpr
      have hminus' : -1 < -(2 / s) := by
        calc
          -1 < -2 / s := hminus
          _ = -(2 / s) := by ring
      dsimp [A]
      linarith
    calc
      2 * s * A + A + 1 ≤ 3 * s * A := hlhs
      _ ≤ 3 * s * (c * xi s) := hmid
      _ < 4 * c * (1 + s * xi s) := by
        have hc0 : 0 < c := by linarith
        have hx0 : 0 < xi s := by linarith
        nlinarith
      _ < Real.exp (c - 1) * Real.exp (xi s) := by
        rw [heqxi]
        exact mul_lt_mul_of_pos_right hexpc (by positivity)
      _ < Real.exp A := hexpLower
  have htail :
      Real.exp (-A) <
        (1 - (A + 1) * Real.exp (-A)) / (2 * s * A) := by
    have hden : 0 < 2 * s * A := by positivity
    apply (lt_div_iff₀ hden).2
    rw [Real.exp_neg]
    field_simp [Real.exp_ne_zero]
    nlinarith
  unfold plusPairingScalarRatio
  change 1 < A * (∫ t in s - 1..s,
    Real.exp (-psiPlus explicitKappaOneAdjointPlus xi c t)) /
      Real.exp (-psiPlus explicitKappaOneAdjointPlus xi c (s - 1))
  rw [div_eq_mul_inv]
  rw [show A * (∫ t in s - 1..s,
      Real.exp (-psiPlus explicitKappaOneAdjointPlus xi c t)) *
      (Real.exp (-psiPlus explicitKappaOneAdjointPlus xi c (s - 1)))⁻¹ =
    A * ((∫ t in s - 1..s,
      Real.exp (-psiPlus explicitKappaOneAdjointPlus xi c t)) *
      (Real.exp (-psiPlus explicitKappaOneAdjointPlus xi c (s - 1)))⁻¹) by ring]
  rw [← div_eq_mul_inv, hnorm]
  have hmul := mul_le_mul_of_nonneg_left hint hA.le
  have htail' : Real.exp (-A) * (2 * s * A) <
      1 - (A + 1) * Real.exp (-A) :=
    (lt_div_iff₀ (by positivity : 0 < 2 * s * A)).mp htail
  calc
    1 < A * ((1 - Real.exp (-A)) / A +
        (1 - (A + 1) * Real.exp (-A)) / (2 * s * A ^ 2)) := by
      field_simp [hA0]
      nlinarith [htail']
    _ ≤ _ := hmul

set_option maxHeartbeats 2400000 in
noncomputable def section10_plus_commonMajorant_internal
    {R : ℝ → ℝ} {β S₀ : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (hadj : h.adjoint = explicitKappaOneAdjointPlus)
    (hβ : β ≤ 3)
    (hS : Real.exp 2 + 1 ≤ S₀)
    (hcompact : ∃ B : ℝ, ∀ u ∈ Icc β S₀,
      -normalizedMinusBase R xi u ≤ B) :
    Section10PlusCommonMajorant R := by
  let B : ℝ := Classical.choose hcompact
  have hB := Classical.choose_spec hcompact
  let c : ℝ := max 64 (max 1 (B + 1))
  have hc64 : 64 ≤ c := le_max_left _ _
  have hc1 : 1 ≤ c := (le_max_left 1 (B + 1)).trans
    (le_max_right 64 (max 1 (B + 1)))
  have hBc : B + 1 ≤ c := (le_max_right 1 (B + 1)).trans
    (le_max_right 64 (max 1 (B + 1)))
  have hexpThree : 3 < Real.exp 2 :=
    by
      have hh := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)
      norm_num at hh ⊢
      exact hh
  have hβS : β < S₀ := by linarith
  have hβoneS : β + 1 ≤ S₀ := by linarith
  have hinitial : ∀ u ∈ Icc β S₀,
      0 < normalizedMinusBase R xi u + c := by
    intro u hu
    linarith [hB u hu]
  have hproducer : ProducesPlusFirstCrossing R β c S₀ :=
    producesPlusFirstCrossing h hβS hβoneS hinitial
  have hslope : ∀ s, S₀ ≤ s → 0 ≤ normalizedMinusBase R xi s + c := by
    intro v hvS
    by_cases hv : normalizedMinusBase R xi v + c < 0
    · obtain ⟨w, hSw⟩ := hproducer v hvS (le_of_lt hv)
      have hstrict := equation1055_internal_strict hc64 (hS.trans hSw)
      have hupper := plusFirstCrossing_scalarRatio_le_one h hadj w
      exact False.elim ((not_lt_of_ge hupper) hstrict)
    · exact le_of_not_gt hv
  refine ⟨c, S₀, hc1, ?_, ?_⟩
  · linarith
  · intro s hs
    have hs0 : 0 < s := by linarith [hS, Real.exp_pos 2]
    have hRs : 0 < R s := h.positive s (by linarith [hβ, hS, Real.exp_pos 2])
    have hn := hslope s hs
    have heq :
        -(R (s - 1)) + s * (xi s + c - 2 / s) * R s =
          (s * R s) * (normalizedMinusBase R xi s + c) := by
      dsimp [normalizedMinusBase]
      field_simp [ne_of_gt hs0, ne_of_gt hRs]
      ring
    rw [heq]
    exact mul_nonneg (mul_pos hs0 hRs).le hn

end Section10Equation1055SourceExpansion

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiProposition131iiiReverseRatio
section

open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

open BridgeAssembly
open Section10CanonicalXi

set_option maxHeartbeats 1200000 in
def Section10Lemma1028ReverseEnvelopeEdge (R : ℝ → ℝ) : Prop :=
  ∃ c S : ℝ, 1 ≤ c ∧ Real.exp 2 ≤ S ∧ 4 ≤ S ∧ ∀ s : ℝ, S ≤ s →
    0 ≤ -R (s - 1) + s * (xi s + c - 2 / s) * R s

set_option maxHeartbeats 1200000 in
private lemma xi_sub_two_log_antitone_exp_two :
    AntitoneOn (fun s : ℝ => xi s - 2 * Real.log s) (Ici (Real.exp 2)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici (Real.exp 2))
  · apply xi_continuous.continuousOn.sub
    intro s hs
    exact (Real.continuousAt_log (ne_of_gt ((Real.exp_pos 2).trans_le hs))).const_mul 2
      |>.continuousWithinAt
  · intro s hs
    rw [interior_Ici] at hs
    have hspos : 0 < s := (Real.exp_pos 2).trans hs
    have hs1 : 1 < s :=
      (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2)).trans hs
    exact ((xi_hasDerivAt hs1).differentiableAt.sub
      ((Real.hasDerivAt_log (ne_of_gt hspos)).const_mul 2).differentiableAt).differentiableWithinAt
  · intro s hs
    rw [interior_Ici] at hs
    have hs' : Real.exp 2 ≤ s := hs.le
    have hspos : 0 < s := (Real.exp_pos 2).trans_le hs'
    have hs1 : 1 < s :=
      (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2)).trans_le hs'
    have hderiv : deriv (fun u : ℝ => xi u - 2 * Real.log u) s =
        deriv xi s - 2 / s := by
      simpa only [Pi.sub_def, xi_deriv hs1, div_eq_mul_inv] using
        ((xi_hasDerivAt hs1).sub
          ((Real.hasDerivAt_log (ne_of_gt hspos)).const_mul 2)).deriv
    rw [hderiv]
    exact sub_nonpos.mpr (xi_deriv_le_two_div hs')

set_option maxHeartbeats 1200000 in
private lemma xi_le_two_log_add_exp_two {s : ℝ} (hs : Real.exp 2 ≤ s) :
    xi s ≤ xi (Real.exp 2) + 2 * Real.log s := by
  have h := xi_sub_two_log_antitone_exp_two
    (show Real.exp 2 ∈ Ici (Real.exp 2) by simp)
    (show s ∈ Ici (Real.exp 2) from hs) hs
  dsimp at h
  rw [Real.log_exp] at h
  linarith

set_option maxHeartbeats 1200000 in
lemma canonicalXi_add_const_le_log_e_mul (c : ℝ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ s : ℝ, Real.exp 2 ≤ s →
      xi s + c - 2 / s ≤ A * Real.log (Real.exp 1 * s) := by
  let A : ℝ := 2 + |xi (Real.exp 2) + c|
  have hA : 1 ≤ A := by dsimp [A]; linarith [abs_nonneg (xi (Real.exp 2) + c)]
  refine ⟨A, hA, ?_⟩
  intro s hs
  have hspos : 0 < s := (Real.exp_pos 2).trans_le hs
  have hs1 : 1 ≤ s := by
    exact (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2)).le.trans hs
  have hlogs0 : 0 ≤ Real.log s := Real.log_nonneg hs1
  have hxi : xi s ≤ xi (Real.exp 2) + 2 * Real.log s := by
    exact xi_le_two_log_add_exp_two hs
  have habs : xi (Real.exp 2) + c ≤ |xi (Real.exp 2) + c| := le_abs_self _
  have hlogeq : Real.log (Real.exp 1 * s) = 1 + Real.log s := by
    rw [Real.log_mul (Real.exp_ne_zero 1) (ne_of_gt hspos), Real.log_exp]
  rw [hlogeq]
  dsimp [A]
  have hdiv : 0 ≤ 2 / s := div_nonneg (by norm_num) hspos.le
  nlinarith [abs_nonneg (xi (Real.exp 2) + c)]

set_option maxHeartbeats 1200000 in
theorem section10_reverse_unitShift_after_cutoff
    {R : ℝ → ℝ} (hpos : ∀ s, 0 < s → 0 < R s)
    (hedge : Section10Lemma1028ReverseEnvelopeEdge R) :
    ∃ A S : ℝ, 1 ≤ A ∧ Real.exp 2 ≤ S ∧ 4 ≤ S ∧ ∀ s : ℝ, S ≤ s →
      R (s - 1) ≤ A * (s * Real.log (Real.exp 1 * s)) * R s := by
  rcases hedge with ⟨c, S, hc, hS, hS4, hedge⟩
  obtain ⟨A, hA, hxi⟩ := canonicalXi_add_const_le_log_e_mul c
  refine ⟨A, S, hA, hS, hS4, ?_⟩
  intro s hs
  have hsphase := hS.trans hs
  have hspos : 0 < s := (Real.exp_pos 2).trans_le hsphase
  have hRs : 0 ≤ R s := (hpos s hspos).le
  have hcoeff := hxi s hsphase
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcoeff hspos.le) hRs
  have henv := hedge s hs
  nlinarith

set_option maxHeartbeats 1200000 in
noncomputable def proposition131iiiReverseRatio
    (H : Section13HatLayers) (sign : ErrorSign) (s : ℝ) : ℝ :=
  H.T sign.opposite (s - 1) / H.T sign s

set_option maxHeartbeats 1200000 in
private lemma reverseRatio_continuousOn
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    (sign : ErrorSign) (S : ℝ) :
    ContinuousOn (proposition131iiiReverseRatio H sign) (Icc 2 S) := by
  intro s hs
  have hspos : 0 < s := by linarith [hs.1]
  have hsmpos : 0 < s - 1 := by linarith [hs.1]
  have hnumAt : ContinuousAt (H.T sign.opposite) (s - 1) :=
    (hH.continuous sign.opposite).continuousAt (Ioi_mem_nhds hsmpos)
  have hnum : ContinuousAt (fun t : ℝ => H.T sign.opposite (t - 1)) s :=
    hnumAt.comp_of_eq (continuousAt_id.sub continuousAt_const) rfl
  have hden : ContinuousAt (H.T sign) s :=
    (hH.continuous sign).continuousAt (Ioi_mem_nhds hspos)
  exact (hnum.div hden (ne_of_gt (hH.positive sign s hspos))).continuousWithinAt

set_option maxHeartbeats 1200000 in
private theorem reverseRatio_compact_bound
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    (sign : ErrorSign) (S : ℝ) :
    ∃ B : ℝ, ∀ s, s ∈ Icc (2 : ℝ) S →
      proposition131iiiReverseRatio H sign s ≤ B := by
  have hb := isCompact_Icc.bddAbove_image (reverseRatio_continuousOn hH sign S)
  rw [bddAbove_def] at hb
  obtain ⟨B, hB⟩ := hb
  exact ⟨B, fun s hs => hB _ ⟨s, hs, rfl⟩⟩

set_option maxHeartbeats 1200000 in
theorem proposition131iii_uniform_reverse_adjacent_ratio
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    (hedge : Section10Lemma1028ReverseEnvelopeEdge (section13Qhat H)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (sign : ErrorSign) (s σ : ℝ),
      2 ≤ s → s ≤ σ →
      proposition131iiiReverseRatio H sign s ≤
        C * (σ * Real.log (Real.exp 1 * σ)) := by
  obtain ⟨A, S, hA, hS, hS4, hshift⟩ :=
    section10_reverse_unitShift_after_cutoff
      (fun s hs => section13Qhat_pos hH.toSection13HatContract hs) hedge
  obtain ⟨Bp, hBp⟩ := reverseRatio_compact_bound hH.toSection13HatContract ErrorSign.plus S
  obtain ⟨Bm, hBm⟩ := reverseRatio_compact_bound hH.toSection13HatContract ErrorSign.minus S
  let K : ℝ := (section13_bridgeAtThree hH ErrorSign.plus).K
  let Ctail : ℝ := K ^ 2 * A
  let Ccompact : ℝ := max 1 (max Bp Bm)
  let C : ℝ := max Ctail Ccompact
  have hK1 : 1 ≤ K := (section13_bridgeAtThree hH ErrorSign.plus).one_le_K
  have hCtail1 : 1 ≤ Ctail := by
    dsimp [Ctail]
    nlinarith [sq_nonneg K]
  have hC1 : 1 ≤ C := hCtail1.trans (le_max_left _ _)
  refine ⟨C, hC1, ?_⟩
  intro sign s σ hs hsσ
  have hspos : 0 < s := by linarith
  have hσpos : 0 < σ := hspos.trans_le hsσ
  have hlogs : 0 < Real.log (Real.exp 1 * s) := by
    rw [Real.log_mul (Real.exp_ne_zero 1) (ne_of_gt hspos), Real.log_exp]
    have : 0 ≤ Real.log s := Real.log_nonneg (by linarith)
    linarith
  have hlogσ : 0 < Real.log (Real.exp 1 * σ) := by
    rw [Real.log_mul (Real.exp_ne_zero 1) (ne_of_gt hσpos), Real.log_exp]
    have : 0 ≤ Real.log σ := Real.log_nonneg (by linarith)
    linarith
  have hlogmono : Real.log (Real.exp 1 * s) ≤ Real.log (Real.exp 1 * σ) :=
    Real.log_le_log (mul_pos (Real.exp_pos 1) hspos)
      (mul_le_mul_of_nonneg_left hsσ (Real.exp_pos 1).le)
  have hprodmono : s * Real.log (Real.exp 1 * s) ≤
      σ * Real.log (Real.exp 1 * σ) :=
    mul_le_mul hsσ hlogmono hlogs.le hσpos.le
  by_cases htail : S ≤ s
  · let B := section13_bridgeAtThree hH sign
    let Bopp := section13_bridgeAtThree hH sign.opposite
    have hs4 : 4 ≤ s := hS4.trans htail
    have hs3 : 3 ≤ s := by linarith
    have hsm3 : 3 ≤ s - 1 := by linarith
    have hQshift := hshift s htail
    have hK0 : 0 ≤ K := zero_le_one.trans hK1
    have hA0 : 0 ≤ A := zero_le_one.trans hA
    have hfactor0 : 0 ≤ A * (s * Real.log (Real.exp 1 * s)) :=
      mul_nonneg hA0 (mul_nonneg hspos.le hlogs.le)
    have hraw : H.T sign.opposite (s - 1) ≤
        Ctail * (s * Real.log (Real.exp 1 * s)) * H.T sign s := by
      calc
        H.T sign.opposite (s - 1) ≤ Bopp.K * Bopp.Qhat (s - 1) := Bopp.hat_le (s - 1) hsm3
        _ ≤ Bopp.K * (A * (s * Real.log (Real.exp 1 * s)) * B.Qhat s) := by
          apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans Bopp.one_le_K)
          change section13Qhat H (s - 1) ≤
            A * (s * Real.log (Real.exp 1 * s)) * section13Qhat H s
          exact hQshift
        _ ≤ Bopp.K * (A * (s * Real.log (Real.exp 1 * s)) *
            (B.K * H.T sign s)) := by
          apply mul_le_mul_of_nonneg_left
          · exact mul_le_mul_of_nonneg_left (B.Q_le s hs3) hfactor0
          · exact zero_le_one.trans Bopp.one_le_K
        _ = Ctail * (s * Real.log (Real.exp 1 * s)) * H.T sign s := by
          change Bopp.K * (A * (s * Real.log (Real.exp 1 * s)) *
            (B.K * H.T sign s)) = K ^ 2 * A *
              (s * Real.log (Real.exp 1 * s)) * H.T sign s
          have hKB : B.K = K := by cases sign <;> rfl
          have hKBopp : Bopp.K = K := by cases sign <;> rfl
          rw [hKB, hKBopp]
          ring
    have hTpos : 0 < H.T sign s := hH.positive sign s hspos
    apply (div_le_iff₀ hTpos).2
    calc
      H.T sign.opposite (s - 1) ≤
          Ctail * (s * Real.log (Real.exp 1 * s)) * H.T sign s := hraw
      _ ≤ C * (σ * Real.log (Real.exp 1 * σ)) * H.T sign s := by
        apply mul_le_mul_of_nonneg_right _ hTpos.le
        exact mul_le_mul (le_max_left _ _) hprodmono
          (mul_nonneg hspos.le hlogs.le) (by positivity)
  · have hsS : s ≤ S := (lt_of_not_ge htail).le
    have hlocal : proposition131iiiReverseRatio H sign s ≤ Ccompact := by
      cases sign with
      | plus =>
          calc
            proposition131iiiReverseRatio H ErrorSign.plus s ≤ Bp := hBp s ⟨hs, hsS⟩
            _ ≤ max Bp Bm := le_max_left _ _
            _ ≤ Ccompact := le_max_right _ _
      | minus =>
          calc
            proposition131iiiReverseRatio H ErrorSign.minus s ≤ Bm := hBm s ⟨hs, hsS⟩
            _ ≤ max Bp Bm := le_max_right _ _
            _ ≤ Ccompact := le_max_right _ _
    have hσfactor : 1 ≤ σ * Real.log (Real.exp 1 * σ) := by
      have hlogge : 1 ≤ Real.log (Real.exp 1 * σ) := by
        rw [Real.log_mul (Real.exp_ne_zero 1) (ne_of_gt hσpos), Real.log_exp]
        exact le_add_of_nonneg_right (Real.log_nonneg (by linarith))
      nlinarith
    calc
      proposition131iiiReverseRatio H sign s ≤ Ccompact := hlocal
      _ ≤ Ccompact * (σ * Real.log (Real.exp 1 * σ)) := by
        exact le_mul_of_one_le_right (by dsimp [Ccompact]; positivity) hσfactor
      _ ≤ C * (σ * Real.log (Real.exp 1 * σ)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma1028ReverseEnvelope
section

open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

open BridgeAssembly
open Section10Lemma1028
open Section10Lemma1028FirstCrossing
open Section10CanonicalXi
open Section10Lemma1028PlusAssembly
open Section10Equation1053NonCircular
open Section10Equation1055SourceExpansion

set_option maxHeartbeats 2400000 in
lemma section13Qhat_normalizedPlusSlope_bddBelow
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    ∃ B : ℝ, ∀ u ∈ Icc (3 : ℝ) (Real.exp 2 + 1),
      -normalizedMinusBase (section13Qhat H) xi u ≤ B := by
  let f : ℝ → ℝ := fun u => -normalizedMinusBase (section13Qhat H) xi u
  have hf : ContinuousOn f (Icc (3 : ℝ) (Real.exp 2 + 1)) := by
    intro u hu
    have hu0 : 0 < u := by linarith [hu.1]
    have hum0 : 0 < u - 1 := by linarith [hu.1]
    have hQu : 0 < section13Qhat H u :=
      section13Qhat_pos hH.toSection13HatContract hu0
    have hQc : ContinuousAt (section13Qhat H) u :=
      (section13Qhat_continuousOn hH.toSection13HatContract).continuousAt
        (Ioi_mem_nhds hu0)
    have hQmc : ContinuousAt (fun v : ℝ => section13Qhat H (v - 1)) u :=
      ((section13Qhat_continuousOn hH.toSection13HatContract).continuousAt
        (Ioi_mem_nhds hum0)).comp_of_eq
          (continuousAt_id.sub continuousAt_const) (by simp)
    have hbase : ContinuousAt (normalizedMinusBase (section13Qhat H) xi) u := by
      exact (((hQmc.neg.div (continuousAt_id.mul hQc)
        (mul_ne_zero (ne_of_gt hu0) (ne_of_gt hQu))).add
          xi_continuous.continuousAt).sub
            (continuousAt_const.div continuousAt_id (ne_of_gt hu0)))
    exact hbase.neg.continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hf
  refine ⟨B, ?_⟩
  intro u hu
  exact hB ⟨u, hu, rfl⟩

set_option maxHeartbeats 2400000 in
theorem section13Qhat_reverseEnvelopeEdge
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    Section10Lemma1028ReverseEnvelopeEdge (section13Qhat H) := by
  let h : FirstCrossingDDEApparatus (section13Qhat H) 3 :=
    { adjoint := section13AdjointPlus
      beta_ge_one := by norm_num
      continuous := (section13Qhat_continuousOn hH.toSection13HatContract).mono (by
        intro s hs
        norm_num at hs ⊢
        linarith)
      positive := by
        intro s hs
        exact section13Qhat_pos hH.toSection13HatContract (by linarith)
      original_dde := by
        intro s hs
        exact section13Qhat_dde hH.toSection13HatContract hs
      adjoint_positive := by
        intro s hs
        dsimp [section13AdjointPlus]
        nlinarith [sq_nonneg (s - 1)]
      adjoint_dde := by
        intro s _hs
        exact section13AdjointPlus_dde s
      pairing_zero := by
        intro s hs
        have hz := section13Qhat_pairing_zero hH hs
        have heq := sub_eq_zero.mp hz
        simpa [section10SignedPairing, section13AdjointPlus] using heq }
  have hadj : h.adjoint = explicitKappaOneAdjointPlus := by
    funext s
    rfl
  let M := section10_plus_commonMajorant_internal h hadj (by norm_num)
    (le_rfl : Real.exp 2 + 1 ≤ Real.exp 2 + 1)
    (section13Qhat_normalizedPlusSlope_bddBelow hH)
  refine ⟨M.cPlus, M.cutoff, M.one_le_cPlus, ?_, M.four_le_cutoff, M.envelope_slope_nonneg⟩
  have : Real.exp 2 + 1 ≤ M.cutoff := by
    dsimp [M]
    exact le_rfl
  linarith

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiProposition131iiiReverseFinal
section

open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 2400000 in
theorem proposition131iii_uniform_reverse_adjacent_ratio_of_source
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (sign : ErrorSign) (s σ : ℝ),
      2 ≤ s → s ≤ σ →
      proposition131iiiReverseRatio H sign s ≤
        C * (σ * Real.log (Real.exp 1 * σ)) := by
  exact proposition131iii_uniform_reverse_adjacent_ratio hH
    (section13Qhat_reverseEnvelopeEdge hH)

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144Sigma12QDEnvelopePointwise
section

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1600000 in
noncomputable def caseISigma12QDFixedFactor
    (H : Section13HatLayers) (N : ℕ) (Δ s : ℝ) : ℝ :=
  (s / (s - 1)) ^ Δ *
    (H.T (ErrorSign.ofDepth N).opposite (s - 1) /
      H.T (ErrorSign.ofDepth N) s)

set_option maxHeartbeats 1600000 in
theorem caseISigma12_qD_le_fixedFactor_mul_errorEnvelope
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    (N : ℕ) {D d Δ s : ℝ} (hD : 1 < D) (hs : 2 ≤ s) :
    qD H (ErrorSign.ofDepth N).opposite D d Δ s ≤
      caseISigma12QDFixedFactor H N Δ s * errorEnvelope H N D d s := by
  let sign := ErrorSign.ofDepth N
  have hs0 : 0 < s := by linarith
  have hsm0 : 0 < s - 1 := by linarith
  have hlog : 0 < Real.log D := Real.log_pos hD
  have hbase : 1 ≤ 1 + s ^ d / Real.log D := by
    have hz : 0 ≤ s ^ d / Real.log D :=
      div_nonneg (Real.rpow_nonneg hs0.le _) hlog.le
    linarith
  have hbase0 : 0 ≤ 1 + s ^ d / Real.log D := zero_le_one.trans hbase
  have hpow :
      (1 + s ^ d / Real.log D) ^ (s - 1) ≤
        (1 + s ^ d / Real.log D) ^ s := by
    exact Real.rpow_le_rpow_of_exponent_le hbase (by linarith)
  have hTcur : 0 < H.T sign s := hH.positive sign s hs0
  have hTcur_ne : H.T (ErrorSign.ofDepth N) s ≠ 0 := by
    simpa [sign] using hTcur.ne'
  have hTdelay : 0 ≤ H.T sign.opposite (s - 1) :=
    (hH.positive sign.opposite (s - 1) hsm0).le
  have hratio : 0 ≤ (s / (s - 1)) ^ Δ :=
    Real.rpow_nonneg (div_nonneg hs0.le hsm0.le) _
  have hcore :
      (1 + s ^ d / Real.log D) ^ (s - 1) * (s - 1) ≤
        (1 + s ^ d / Real.log D) ^ s * s := by
    calc
      (1 + s ^ d / Real.log D) ^ (s - 1) * (s - 1) ≤
          (1 + s ^ d / Real.log D) ^ s * (s - 1) :=
        mul_le_mul_of_nonneg_right hpow hsm0.le
      _ ≤ (1 + s ^ d / Real.log D) ^ s * s :=
        mul_le_mul_of_nonneg_left (by linarith)
          (Real.rpow_nonneg hbase0 s)
  unfold qD errorEnvelope Section13HatLayers.kappaHat
  dsimp [caseISigma12QDFixedFactor, sign]
  norm_num [Real.rpow_one]
  have hscaled := mul_le_mul_of_nonneg_right hcore (mul_nonneg hTdelay hratio)
  calc
    (1 + s ^ d / Real.log D) ^ (s - 1) * (s - 1) *
          H.T (ErrorSign.ofDepth N).opposite (s - 1) *
          (s / (s - 1)) ^ Δ =
        ((1 + s ^ d / Real.log D) ^ (s - 1) * (s - 1)) *
          (H.T (ErrorSign.ofDepth N).opposite (s - 1) *
            (s / (s - 1)) ^ Δ) := by ring
    _ ≤ ((1 + s ^ d / Real.log D) ^ s * s) *
          (H.T (ErrorSign.ofDepth N).opposite (s - 1) *
            (s / (s - 1)) ^ Δ) := hscaled
    _ = ((s / (s - 1)) ^ Δ *
          (H.T (ErrorSign.ofDepth N).opposite (s - 1) /
            H.T (ErrorSign.ofDepth N) s)) *
          ((1 + s ^ d / Real.log D) ^ s * s *
            H.T (ErrorSign.ofDepth N) s) := by
      have hcancel :
          (H.T (ErrorSign.ofDepth N).opposite (s - 1) /
              H.T (ErrorSign.ofDepth N) s) *
            H.T (ErrorSign.ofDepth N) s =
          H.T (ErrorSign.ofDepth N).opposite (s - 1) :=
        div_mul_cancel₀ _ hTcur_ne
      rw [show ((s / (s - 1)) ^ Δ *
              (H.T (ErrorSign.ofDepth N).opposite (s - 1) /
                H.T (ErrorSign.ofDepth N) s)) *
            ((1 + s ^ d / Real.log D) ^ s * s *
              H.T (ErrorSign.ofDepth N) s) =
          ((1 + s ^ d / Real.log D) ^ s * s * (s / (s - 1)) ^ Δ) *
            ((H.T (ErrorSign.ofDepth N).opposite (s - 1) /
                H.T (ErrorSign.ofDepth N) s) *
              H.T (ErrorSign.ofDepth N) s) by ring, hcancel]
      ring

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiEndpointScalarBounds
section

namespace MathlibNt.SieveTheory

lemma caseI_endpoint_sigma11_normalization
    (K σ logσ logD logLog Δ : ℝ)
    (hlog : 0 < logD) (hll : 0 < logLog) (hσ : 0 < σ)
    (hscalar : K ^ 2 * σ ^ 3 * logσ * logLog ≤ logD ^ (1 - Δ))
    (hpowe : logD ^ (-Δ) * logD = logD ^ (1 - Δ)) :
    K ^ 2 * σ ^ 2 * logσ / logD ≤
      logD ^ (-Δ) / (logLog * σ) := by
  apply (div_le_div_iff₀ hlog (mul_pos hll hσ)).2
  calc
    K ^ 2 * σ ^ 2 * logσ * (logLog * σ) =
      K ^ 2 * σ ^ 3 * logσ * logLog := by ring
    _ ≤ logD ^ (1 - Δ) := hscalar
    _ = logD ^ (-Δ) * logD := hpowe.symm

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144EndpointSourceBoundsFinal
section

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open SuzukiFiniteContinuousLayers SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 2000000 in
private lemma endpoint_sigma11_front_rearrange
    (V K F logD σ : ℝ) (hlogD : 0 < logD) (hσ : 0 < σ) :
    V * (6 * K ^ 2 * F / (logD / σ)) =
      6 * V * (K ^ 2 * σ / logD) * F := by
  field_simp [ne_of_gt hlogD, ne_of_gt hσ]

set_option maxHeartbeats 2000000 in
private lemma endpoint_sigma11_collect
    (V K L R σ logσ E0 logD : ℝ) :
    6 * V * (K ^ 2 * σ / logD) *
        (L * R * (σ * logσ) * E0) =
      6 * L * R * V * E0 * (K ^ 2 * σ ^ 2 * logσ / logD) := by
  ring

set_option maxHeartbeats 2000000 in
private lemma endpoint_sigma11_budget_identity
    (L R C E V E0 logPow logLog σ : ℝ)
    (hC : 0 < C) (hE : 0 < E) (hLogLog : 0 < logLog)
    (hσ : 0 < σ) :
    6 * L * R * V * E0 * (logPow / (logLog * σ)) =
      (6 * L * R / (C * E)) *
        (C * E * V * logPow * E0 / (logLog * σ)) := by
  field_simp [ne_of_gt hC, ne_of_gt hE, ne_of_gt hLogLog, ne_of_gt hσ]

set_option maxHeartbeats 2000000 in
private lemma endpoint_sigma11_normalization
    (K σ logσ logD logLog Δ : ℝ)
    (hlog : 0 < logD) (hll : 0 < logLog) (hσ : 0 < σ)
    (hscalar : K ^ 2 * σ ^ 3 * logσ * logLog ≤ logD ^ (1 - Δ))
    (hpowe : logD ^ (-Δ) * logD = logD ^ (1 - Δ)) :
    K ^ 2 * σ ^ 2 * logσ / logD ≤
      logD ^ (-Δ) / (logLog * σ) := by
  exact MathlibNt.SieveTheory.caseI_endpoint_sigma11_normalization
    K σ logσ logD logLog Δ hlog hll hσ hscalar hpowe

set_option maxHeartbeats 2000000 in
lemma endpoint_sigma11_core
    (V K F logD σ L R logσ E0 logPow logLog C E : ℝ)
    (hlog : 0 < logD) (hσ : 0 < σ) (hC : 0 < C)
    (hE : 0 < E) (hll : 0 < logLog)
    (hV : 0 ≤ V) (hL : 0 ≤ L) (hR : 0 ≤ R) (hE0 : 0 ≤ E0)
    (htransport : F ≤ L * R * (σ * logσ) * E0)
    (hnorm : K ^ 2 * σ ^ 2 * logσ / logD ≤
      logPow / (logLog * σ)) :
    V * (6 * K ^ 2 * F / (logD / σ)) ≤
      (6 * L * R / (C * E)) *
        (C * E * V * logPow * E0 / (logLog * σ)) := by
  calc
    V * (6 * K ^ 2 * F / (logD / σ)) =
      6 * V * (K ^ 2 * σ / logD) * F :=
        endpoint_sigma11_front_rearrange _ _ _ _ _ hlog hσ
    _ ≤ 6 * V * (K ^ 2 * σ / logD) *
        (L * R * (σ * logσ) * E0) := by gcongr
    _ = 6 * L * R * V * E0 *
        (K ^ 2 * σ ^ 2 * logσ / logD) :=
          endpoint_sigma11_collect _ _ _ _ _ _ _ _
    _ ≤ 6 * L * R * V * E0 * (logPow / (logLog * σ)) := by gcongr
    _ = (6 * L * R / (C * E)) *
        (C * E * V * logPow * E0 / (logLog * σ)) :=
          endpoint_sigma11_budget_identity _ _ _ _ _ _ _ _ _ hC hE hll hσ

set_option maxHeartbeats 2000000 in
theorem caseI1423_endpoint_sigma11_bound
    (S : BoundingSieve) (H : Section13HatLayers) (C K d Δ L R : ℝ)
    (N D : ℕ) (s : ℝ)
    (hC : 0 < C) (hD : 0 < (D : ℝ))
    (hlog : 0 < Real.log (D : ℝ))
    (hll : 0 < Real.log (Real.log (D : ℝ)))
    (hσ0 : 0 < sourceSigma (D : ℝ) d)
    (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hE0 : 0 ≤ errorEnvelope H N (D : ℝ) d s)
    (htransport : finiteSourceLayer 1 2 (N - 1) (s - 1) ≤
      L * R * (sourceSigma (D : ℝ) d *
        Real.log (Real.exp 1 * sourceSigma (D : ℝ) d)) *
          errorEnvelope H N (D : ℝ) d s)
    (hscalarMul : K ^ 2 * sourceSigma (D : ℝ) d ^ 3 *
      Real.log (Real.exp 1 * sourceSigma (D : ℝ) d) *
        Real.log (Real.log (D : ℝ)) ≤ (Real.log (D : ℝ)) ^ (1 - Δ))
    (hpowe : (Real.log (D : ℝ)) ^ (-Δ) * Real.log (D : ℝ) =
      (Real.log (D : ℝ)) ^ (1 - Δ)) :
    caseI1423Sigma11Endpoint S N D ⌈(D : ℝ) ^ (1 / s)⌉₊ K s
        (sourceSigma (D : ℝ) d) ≤
      (6 * L * R / (C * Real.exp √K)) *
        caseI1423RemainderUnit
          (sigma12InheritedBudget S H N D ⌈(D : ℝ) ^ (1 / s)⌉₊ C K d Δ s)
          (D : ℝ) (sourceSigma (D : ℝ) d) := by
  unfold caseI1423Sigma11Endpoint caseI1423RemainderUnit sigma12InheritedBudget
  rw [log_rpow_one_div_sourceSigma (D := (D : ℝ)) (d := d) hD]
  have hnorm : K ^ 2 * sourceSigma (D : ℝ) d ^ 2 *
      Real.log (Real.exp 1 * sourceSigma (D : ℝ) d) / Real.log (D : ℝ) ≤
      (Real.log (D : ℝ)) ^ (-Δ) /
        (Real.log (Real.log (D : ℝ)) * sourceSigma (D : ℝ) d) := by
    exact endpoint_sigma11_normalization _ _ _ _ _ _ hlog hll hσ0
      hscalarMul hpowe
  exact endpoint_sigma11_core _ _ _ _ _ _ _ _ _ _ _ _ _
    hlog hσ0 hC (Real.exp_pos _) hll
    (suzukiVProduct_pos S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ)).le
    hL hR hE0 htransport hnorm

set_option maxHeartbeats 2000000 in
lemma caseI1423_endpoint_sigma12_final_algebra
    (q V K R σ logσ E0 logLog logD : ℝ)
    (hR : 0 ≤ R) (hσ : 0 < σ) (hE0 : 0 ≤ E0)
    (hV : 0 ≤ V) (hLogLog : 0 ≤ logLog)
    (hfront : V * q ≤ V * 2 * R * σ * logσ * E0)
    (hscalar : K ^ 2 * σ ^ 3 * logσ * logLog ≤ logD) :
    q * σ * V * 6 * K ^ 2 * logLog ≤
      R * E0 * V * logD * 12 / σ := by
  have hfactor : 0 ≤ 6 * K ^ 2 * logLog * σ := by positivity
  have hbudgetFactor : 0 ≤ 12 * R * E0 * V / σ := by positivity
  calc
    q * σ * V * 6 * K ^ 2 * logLog =
        (6 * K ^ 2 * logLog * σ) * (V * q) := by ring
    _ ≤ (6 * K ^ 2 * logLog * σ) *
        (V * 2 * R * σ * logσ * E0) :=
          mul_le_mul_of_nonneg_left hfront hfactor
    _ = (12 * R * E0 * V / σ) *
        (K ^ 2 * σ ^ 3 * logσ * logLog) := by
          field_simp [ne_of_gt hσ]
          ring
    _ ≤ (12 * R * E0 * V / σ) * logD :=
      mul_le_mul_of_nonneg_left hscalar hbudgetFactor
    _ = R * E0 * V * logD * 12 / σ := by ring

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144Sigma11Internal
section

open scoped Classical BigOperators Interval
open Finset MeasureTheory Set

namespace MathlibNt.SieveTheory
namespace SwitchingPrinciple
namespace SuzukiLemma144KappaOne

open SuzukiFiniteContinuousLayers
open SuzukiLemma144Equation1410

set_option maxHeartbeats 1200000 in
theorem sigmaEleven_eq_lemmaEightSevenPrimeSum
    (S : BoundingSieve) (β σ τ w v : ℝ) (N D z : ℕ)
    (hw : w = (D : ℝ) ^ (1 / σ))
    (hv : v = (D : ℝ) ^ (1 / τ))
    (hvz : v ≤ (z : ℝ)) :
    sigmaEleven (suzukiSupportedBelow S z) S.nu
        (fun p => suzukiVProduct S p) (suzukiVProduct S z)
        β N D σ τ =
      suzukiVProduct S z *
        suzukiLemmaEightSevenPrimeSum S (D : ℝ) w v (z : ℝ)
          (fun t => finiteSourceLayer 1 β (N - 1) (t - 1)) := by
  exact SuzukiLemma144Equation1410.sigmaEleven_eq_suzukiLemmaEightSevenPrimeSum
    S β σ τ w v N D z hw hv hvz

set_option maxHeartbeats 1200000 in
theorem sigmaEleven_eq_lemmaEightSevenPrimeSum_natCeil
    (S : BoundingSieve) (β σ τ w v r : ℝ) (N D z : ℕ)
    (hw : w = (D : ℝ) ^ (1 / σ))
    (hv : v = (D : ℝ) ^ (1 / τ))
    (hvr : v ≤ r) (hz : z = ⌈r⌉₊) :
    sigmaEleven (suzukiSupportedBelow S z) S.nu
        (fun p => suzukiVProduct S p) (suzukiVProduct S z)
        β N D σ τ =
      suzukiVProduct S z *
        suzukiLemmaEightSevenPrimeSum S (D : ℝ) w v r
          (fun t => finiteSourceLayer 1 β (N - 1) (t - 1)) := by
  have hrz : r ≤ (z : ℝ) :=
    (Nat.le_ceil r).trans_eq (congrArg Nat.cast hz).symm
  rw [sigmaEleven_eq_lemmaEightSevenPrimeSum S β σ τ w v N D z hw hv
    (hvr.trans hrz)]
  apply congrArg (fun x : ℝ => suzukiVProduct S z * x)
  classical
  unfold suzukiLemmaEightSevenPrimeSum
  apply Finset.sum_congr rfl
  intro p hp
  have hcarrier :
      S.prodPrimes.primeFactors.filter
          (fun q : ℕ => p ≤ q ∧ (q : ℝ) < (z : ℝ)) =
        S.prodPrimes.primeFactors.filter
          (fun q : ℕ => p ≤ q ∧ (q : ℝ) < r) := by
    ext q
    simp only [Finset.mem_filter]
    rw [Nat.cast_lt, hz, Nat.lt_ceil]
  rw [hcarrier]

set_option maxHeartbeats 1200000 in
theorem caseI_sigmaEleven_le_finiteSourceLayer_add_endpoint
    {S : BoundingSieve} {β s τ σ K : ℝ} {N D z : ℕ}
    (hβ : 1 < β)
    (hsdom : s ∈ KappaOneModel.parityDomain β N)
    (hτdom : τ - 1 ∈ KappaOneModel.parityDomain β (N - 1))
    (hsτ : s ≤ τ) (hτσ : τ ≤ σ)
    (hD : 1 < (D : ℝ))
    (hroot2 : 2 ≤ (D : ℝ) ^ (1 / s))
    (hv2 : 2 ≤ (D : ℝ) ^ (1 / τ))
    (hw2 : 2 ≤ (D : ℝ) ^ (1 / σ))
    (hwv : (D : ℝ) ^ (1 / σ) ≤ (D : ℝ) ^ (1 / τ))
    (hvroot : (D : ℝ) ^ (1 / τ) ≤ (D : ℝ) ^ (1 / s))
    (hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊)
    (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K) :
    sigmaEleven (suzukiSupportedBelow S z) S.nu
        (fun p => suzukiVProduct S p) (suzukiVProduct S z)
        β N D σ τ ≤
      suzukiVProduct S z * finiteSourceLayer 1 β N s +
        suzukiVProduct S z *
          ((6 * K ^ 2 * finiteSourceLayer 1 β (N - 1) (τ - 1) /
            Real.log ((D : ℝ) ^ (1 / σ))) * (τ / s)) := by
  let w : ℝ := (D : ℝ) ^ (1 / σ)
  let v : ℝ := (D : ℝ) ^ (1 / τ)
  let r : ℝ := (D : ℝ) ^ (1 / s)
  have h87 := sigma11_finiteSourceLayer_lemma8_7
    (S := S) (D := (D : ℝ)) (z := r) (v := v) (w := w)
    (s := s) (τ := τ) (σ := σ) (K := K) (β := β) (N := N)
    hβ hτdom hτσ hD hroot2 hv2 hw2 hwv hvroot rfl rfl rfl hK hlocal
  have hmain := Sigma11FiniteLayerMajorization hβ hsdom hτdom hsτ hτσ
  have hprime := h87.trans (add_le_add hmain le_rfl)
  have hscale := mul_le_mul_of_nonneg_left hprime (suzukiVProduct_pos S z).le
  rw [sigmaEleven_eq_lemmaEightSevenPrimeSum_natCeil
    S β σ τ w v r N D z rfl rfl hvroot (by simpa [r] using hz)]
  simpa only [w, mul_add, mul_assoc] using hscale

end SuzukiLemma144KappaOne
end SwitchingPrinciple
end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144SigmaTwoDichotomy
section

open scoped Classical BigOperators Interval
open Finset MeasureTheory Set

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple

set_option maxHeartbeats 1600000 in
noncomputable def lemma144RealTau (D : ℕ) (s : ℝ) : ℝ :=
  max s ((1 - Real.log 2 / Real.log (D : ℝ))⁻¹)

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144SigmaTwoZeroKappaOne
section

open scoped Classical BigOperators Interval
open Finset MeasureTheory Set

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple

set_option maxHeartbeats 1600000 in
theorem lemma144_correctedBranch_le_two
    {D : ℕ} (hD : 4 ≤ D) :
    (1 - Real.log 2 / Real.log (D : ℝ))⁻¹ ≤ (2 : ℝ) := by
  have hD1 : (1 : ℝ) < D := by exact_mod_cast (show 1 < D by omega)
  have hlogD : 0 < Real.log (D : ℝ) := Real.log_pos hD1
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  have hmono : Real.log (4 : ℝ) ≤ Real.log (D : ℝ) := by
    exact Real.strictMonoOn_log.monotoneOn
      (by norm_num : (4 : ℝ) ∈ Set.Ioi 0)
      (by
        change (0 : ℝ) < D
        exact_mod_cast (show 0 < D by omega))
      (by exact_mod_cast hD)
  have hratio : Real.log 2 / Real.log (D : ℝ) ≤ (1 / 2 : ℝ) := by
    rw [div_le_iff₀ hlogD]
    rw [hlog4] at hmono
    nlinarith
  have hden : (1 / 2 : ℝ) ≤ 1 - Real.log 2 / Real.log (D : ℝ) := by
    linarith
  have hden0 : 0 < 1 - Real.log 2 / Real.log (D : ℝ) := by
    linarith
  have hinv0 : 0 ≤ (1 - Real.log 2 / Real.log (D : ℝ))⁻¹ :=
    inv_nonneg.mpr hden0.le
  have hmul := mul_le_mul_of_nonneg_right hden hinv0
  have hcancel :
      (1 - Real.log 2 / Real.log (D : ℝ)) *
          (1 - Real.log 2 / Real.log (D : ℝ))⁻¹ = 1 := by
    exact mul_inv_cancel₀ (ne_of_gt hden0)
  rw [hcancel] at hmul
  linarith

set_option maxHeartbeats 1600000 in
theorem lemma144_realTau_eq_s_of_caseI
    {D : ℕ} {s : ℝ} (hD : 4 ≤ D) (hs : 2 ≤ s) :
    lemma144RealTau D s = s := by
  unfold lemma144RealTau
  exact max_eq_left ((lemma144_correctedBranch_le_two hD).trans hs)

set_option maxHeartbeats 1600000 in
theorem lemma144_nat_lt_z_iff_lt_root
    {D z p : ℕ} {s : ℝ} (hD : 4 ≤ D)
    (hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊) :
    p < z ↔ (p : ℝ) < (D : ℝ) ^ (1 / s) := by
  apply nat_lt_natCeil_iff_lt_real
  · exact natCast_rpow_one_div_pos (by omega) s
  · exact hz

set_option maxHeartbeats 1600000 in
theorem lemma144_sigmaTwo_eq_zero_of_kappaOne_caseI
    (S : BoundingSieve) {N D z : ℕ} {s : ℝ}
    (hD : 4 ≤ D) (hs : 2 ≤ s)
    (hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊) :
    suzukiSigmaTwo S N D z
      ((D : ℝ) ^ (1 / lemma144RealTau D s)) = 0 := by
  classical
  have htau : lemma144RealTau D s = s :=
    lemma144_realTau_eq_s_of_caseI hD hs
  unfold suzukiSigmaTwo
  apply Finset.sum_eq_zero
  intro p hp
  have hp' := Finset.mem_filter.mp hp
  have hpz : p < z := (Finset.mem_filter.mp hp'.1).2
  have hproot : (p : ℝ) < (D : ℝ) ^ (1 / s) :=
    (lemma144_nat_lt_z_iff_lt_root hD hz).1 hpz
  have hrootp : (D : ℝ) ^ (1 / s) ≤ (p : ℝ) := by
    simpa [htau] using hp'.2
  exact False.elim ((not_le_of_gt hproot) hrootp)

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144IHInstantiation
section

open scoped Classical BigOperators
open Finset Set

namespace MathlibNt.SieveTheory.SwitchingPrinciple
namespace SuzukiLemma144Equation1410

open SuzukiFiniteContinuousLayers
open SuzukiFiniteContinuousLayers.KappaOneModel

def CarrierQuotientThresholdGeometry
    (support : Finset ℕ) (D Dmin : ℕ) (σ τ : ℝ) : Prop :=
  ∀ p ∈ sigmaOneCarrier support D σ τ, Dmin * p ≤ D

theorem ceilDiv_ge_threshold_of_scale
    {D p Dmin : ℕ} (hp : 0 < p) (hscale : Dmin * p ≤ D) :
    Dmin ≤ D ⌈/⌉ p := by
  have hfloor : Dmin ≤ D / p := by
    rw [Nat.le_div_iff_mul_le hp]
    simpa [Nat.mul_comm] using hscale
  have hdivceil : D / p ≤ D ⌈/⌉ p := by
    rw [Nat.ceilDiv_eq_add_pred_div]
    apply Nat.div_le_div_right
    omega
  exact hfloor.trans hdivceil

theorem recursiveCoordinate_power_identity
    {D p : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ D ⌈/⌉ p) :
    (((D ⌈/⌉ p : ℕ) : ℝ) ^ (1 / recursiveCoordinate D p) = (p : ℝ)) := by
  have hpR : (0 : ℝ) < (p : ℝ) := by positivity
  have hqR : (0 : ℝ) < ((D ⌈/⌉ p : ℕ) : ℝ) := by positivity
  have hlogp : Real.log (p : ℝ) ≠ 0 :=
    ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < p by omega)))
  have hlogq : Real.log ((D ⌈/⌉ p : ℕ) : ℝ) ≠ 0 :=
    ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < D ⌈/⌉ p by omega)))
  rw [Real.rpow_def_of_pos hqR, recursiveCoordinate]
  field_simp [hlogp, hlogq]
  rw [Real.exp_log hpR]

theorem parityDomain_mono {β : ℝ} {n : ℕ} {x y : ℝ}
    (hx : x ∈ KappaOneModel.parityDomain β n) (hxy : x ≤ y) :
    y ∈ KappaOneModel.parityDomain β n := by
  exact MathlibNt.SieveTheory.SwitchingPrinciple.parityDomain_upperClosed hx hxy

end SuzukiLemma144Equation1410
end MathlibNt.SieveTheory.SwitchingPrinciple

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144CaseIGeometryPacket
section

open scoped Classical BigOperators
open Filter Finset Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1200000 in
structure CaseIPreThresholdGeometryPacket
    (D : ℕ) (d s : ℝ) : Prop where
  hD4 : 4 ≤ D
  hsigma : 1 < sourceSigma (D : ℝ) d
  hpowerSigma : 2 ≤ (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d)
  hpowerS : 2 ≤ (D : ℝ) ^ (1 / s)
  hpowerOrder :
    (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤ (D : ℝ) ^ (1 / s)

set_option maxHeartbeats 1200000 in
theorem exists_caseI_preThreshold_geometry_packet
    (d : ℝ) (hd : 1 < d) :
    ∃ D0 : ℝ, 1 < D0 ∧
      ∀ (D _N : ℕ), D0 ≤ (D : ℝ) →
      ∀ s : ℝ, 2 ≤ s → s ≤ sourceSigma (D : ℝ) d →
        CaseIPreThresholdGeometryPacket D d s := by
  obtain ⟨Dσ, hDσ, hσ⟩ :=
    exists_sourceSigma_geometry_threshold d hd
  let D0 : ℝ := max Dσ 4
  refine ⟨D0, hDσ.trans_le (le_max_left _ _), ?_⟩
  intro D N hD s hs hsσ
  have hDσD : Dσ ≤ (D : ℝ) := (le_max_left Dσ 4).trans hD
  have hD4R : (4 : ℝ) ≤ (D : ℝ) := (le_max_right Dσ 4).trans hD
  have hD4 : 4 ≤ D := by exact_mod_cast hD4R
  obtain ⟨hσ3aux, _hroot, hpowσaux⟩ := hσ (D : ℝ) hDσD
  have hσ3 : 3 ≤ sourceSigma (D : ℝ) d := by
    simpa [sourceSigma] using hσ3aux
  have hpowσ : 2 ≤ (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) := by
    simpa [sourceSigma] using hpowσaux
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) hs
  have horder := rpow_one_div_mono_of_le hD1 hs0 hsσ
  exact {
    hD4 := hD4
    hsigma := (by linarith : 1 < sourceSigma (D : ℝ) d)
    hpowerSigma := hpowσ
    hpowerS := hpowσ.trans horder
    hpowerOrder := horder }

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiClaim146iErrorEnvelopeTransport
section

open Set

namespace MathlibNt.SieveTheory.SwitchingPrinciple
namespace SuzukiLemma144KappaOne

open SuzukiFiniteContinuousLayers

theorem errorEnvelope_eq_lambda_div_internal
    (H : Section13HatLayers) {N : ℕ} {D d s : ℝ} (hs : 0 < s) :
    errorEnvelope H N D d s =
      lambda H (ErrorSign.ofDepth N) D d 0 s / s := by
  exact errorEnvelope_eq_lambda_div H hs

theorem errorEnvelope_antitoneOn_of_claim14_6_internal
    {H : Section13HatLayers} {β D d σ : ℝ} (N : ℕ)
    (hH : Section13HatContract H β) (hD : 1 < D)
    (hi : Claim14_6_MonotoneLambdaPremise H D d σ) :
    AntitoneOn (errorEnvelope H N D d)
      (Icc (H.betaHat + (ErrorSign.ofDepth N).epsilon) σ) := by
  exact errorEnvelope_antitoneOn_of_claim14_6 N hH hD hi

theorem errorEnvelope_endpoint_le_of_claim14_6
    {H : Section13HatLayers} {β D d σ s : ℝ} {N : ℕ}
    (hH : Section13HatContract H β) (hD : 1 < D)
    (hi : Claim14_6_MonotoneLambdaPremise H D d σ)
    (hs : s ∈ Icc (H.betaHat + (ErrorSign.ofDepth N).epsilon) σ) :
    errorEnvelope H N D d σ ≤ errorEnvelope H N D d s := by
  have hanti := errorEnvelope_antitoneOn_of_claim14_6_internal N hH hD hi
  exact hanti hs ⟨hs.1.trans hs.2, le_rfl⟩ hs.2

end SuzukiLemma144KappaOne
end MathlibNt.SieveTheory.SwitchingPrinciple

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144ErrorEnvelopeTransportFull
section

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 2000000 in
private theorem perturbation_div_antitoneOn_lowStrip
    {D d : ℝ} (hd : 0 ≤ d) (hD : 1 < D)
    (hlarge : (1 + 3 * d) * (4 : ℝ) ^ d ≤ (1 / 3 : ℝ) * Real.log D) :
    AntitoneOn (fun t : ℝ => perturbation D d 0 t / t) (Icc 1 3) := by
  have hlog : 0 < Real.log D := Real.log_pos hD
  apply antitoneOn_of_deriv_nonpos (convex_Icc (1 : ℝ) 3)
  · intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
    exact ((hasDerivAt_perturbation (D := D) (d := d) (ε := 0) hlog
      (by simpa using ht0)).div (hasDerivAt_id t) ht0.ne').continuousAt.continuousWithinAt
  · intro t ht
    have htI : t ∈ Icc (1 : ℝ) 3 := interior_subset ht
    have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) htI.1
    exact ((hasDerivAt_perturbation (D := D) (d := d) (ε := 0) hlog
      (by simpa using ht0)).div (hasDerivAt_id t) ht0.ne').differentiableAt.differentiableWithinAt
  · intro t ht
    have htI : t ∈ Icc (1 : ℝ) 3 := interior_subset ht
    have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) htI.1
    have hslope := perturbationSlope_le (D := D) (d := d) (ε := 0)
      (t := t) (σ := 3) hlog hd htI.1 htI.2 (by norm_num) (by norm_num)
    have hslopeThird : perturbationSlope D d 0 t ≤ (1 / 3 : ℝ) := by
      apply hslope.trans
      rw [div_le_iff₀ hlog]
      simpa only [show (3 + 1 : ℝ) = 4 by norm_num] using hlarge
    have hthirdInv : (1 / 3 : ℝ) ≤ 1 / t := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) ht0]
      nlinarith [htI.2]
    have hP0 : 0 ≤ perturbation D d 0 t := by
      apply Real.rpow_nonneg
      have hz : 0 ≤ t ^ d / Real.log D :=
        div_nonneg (Real.rpow_nonneg ht0.le _) hlog.le
      simpa [perturbation] using (show 0 ≤ 1 + t ^ d / Real.log D by linarith)
    have hderiv := ((hasDerivAt_perturbation (D := D) (d := d) (ε := 0) hlog
      (by simpa using ht0)).div (hasDerivAt_id t) ht0.ne').deriv
    have hfun : (fun z => perturbation D d 0 z / z) = perturbation D d 0 / id := by
      funext z
      rfl
    have hderiv' : deriv (fun z => perturbation D d 0 z / z) t =
        (perturbation D d 0 t * perturbationSlope D d 0 t * t -
          perturbation D d 0 t * 1) / t ^ 2 := by
      rw [hfun]
      simpa [perturbationSlope] using hderiv
    rw [hderiv']
    change (perturbation D d 0 t * perturbationSlope D d 0 t * t -
      perturbation D d 0 t * 1) / t ^ 2 ≤ 0
    have hs : perturbationSlope D d 0 t ≤ 1 / t := hslopeThird.trans hthirdInv
    have hnum : perturbation D d 0 t * perturbationSlope D d 0 t * t -
        perturbation D d 0 t * 1 ≤ 0 := by
      have := mul_le_mul_of_nonneg_left hs hP0
      have hmul := mul_le_mul_of_nonneg_right this ht0.le
      calc
        perturbation D d 0 t * perturbationSlope D d 0 t * t -
            perturbation D d 0 t * 1 ≤
          perturbation D d 0 t * (1 / t) * t -
            perturbation D d 0 t * 1 := sub_le_sub_right hmul _
        _ = 0 := by field_simp [ht0.ne']; ring
    exact div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg t)

set_option maxHeartbeats 2000000 in
theorem errorEnvelope_antitoneOn_plus_lowStrip
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    {N : ℕ} {D d : ℝ} (hsign : ErrorSign.ofDepth N = .plus)
    (hd : 0 ≤ d) (hD : 1 < D)
    (hlarge : (1 + 3 * d) * (4 : ℝ) ^ d ≤ (1 / 3 : ℝ) * Real.log D) :
    AntitoneOn (errorEnvelope H N D d) (Icc 1 3) := by
  have hpert := perturbation_div_antitoneOn_lowStrip hd hD hlarge
  intro x hx y hy hxy
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
  have hy0 : 0 < y := lt_of_lt_of_le (by norm_num) hy.1
  have hWx : weightedHat H (ErrorSign.ofDepth N) x = 1 := by
    rw [hsign]
    have hi := hH.initial_plus x hx0 (by norm_num at hx ⊢; exact hx.2)
    norm_num at hi ⊢
    exact hi
  have hWy : weightedHat H (ErrorSign.ofDepth N) y = 1 := by
    rw [hsign]
    have hi := hH.initial_plus y hy0 (by norm_num at hy ⊢; exact hy.2)
    norm_num at hi ⊢
    exact hi
  rw [errorEnvelope_eq_lambda_div_internal H hy0,
    errorEnvelope_eq_lambda_div_internal H hx0,
    lambda_eq_perturb_mul_weightedHat,
    lambda_eq_perturb_mul_weightedHat, hWy, hWx, mul_one, mul_one]
  exact hpert hx hy hxy

set_option maxHeartbeats 2000000 in
theorem errorEnvelope_coordinate_transport_full
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    {N : ℕ} {D d σ x y : ℝ}
    (hd : 0 ≤ d) (hD : 1 < D)
    (hlarge : (1 + 3 * d) * (4 : ℝ) ^ d ≤ (1 / 3 : ℝ) * Real.log D)
    (hi : Claim14_6_MonotoneLambdaPremise H D d σ)
    (hxdom : x ∈ KappaOneModel.parityDomain 2 N)
    (hxy : x ≤ y) (hyσ : y ≤ σ) :
    errorEnvelope H N D d y ≤ errorEnvelope H N D d x := by
  rcases Nat.even_or_odd N with hNeven | hNodd
  · have hsign : ErrorSign.ofDepth N = .minus := ErrorSign.ofDepth_of_even hNeven
    have hnmod : N % 2 = 0 := Nat.even_iff.mp hNeven
    have hx2 : 2 ≤ x := by
      simpa [KappaOneModel.parityDomain, hnmod] using hxdom
    have hanti := errorEnvelope_antitoneOn_of_claim14_6_internal N hH hD hi
    apply hanti
    · constructor
      · simpa [hH.betaHat_eq, hsign, ErrorSign.epsilon] using hx2
      · exact hxy.trans hyσ
    · constructor
      · exact (by simpa [hH.betaHat_eq, hsign, ErrorSign.epsilon] using hx2.trans hxy)
      · exact hyσ
    · exact hxy
  · have hsign : ErrorSign.ofDepth N = .plus := ErrorSign.ofDepth_of_odd hNodd
    have hnmod : N % 2 = 1 := Nat.odd_iff.mp hNodd
    have hx1 : 1 < x := by
      simp [KappaOneModel.parityDomain, hnmod] at hxdom
      norm_num at hxdom ⊢
      exact hxdom
    have hlow := errorEnvelope_antitoneOn_plus_lowStrip hH hsign hd hD hlarge
    by_cases hy3 : y ≤ 3
    · exact hlow ⟨hx1.le, hxy.trans hy3⟩ ⟨hx1.le.trans hxy, hy3⟩ hxy
    · have h3y : 3 < y := lt_of_not_ge hy3
      have hanti := errorEnvelope_antitoneOn_of_claim14_6_internal N hH hD hi
      by_cases h3x : 3 ≤ x
      · apply hanti
        · constructor
          · rw [hH.betaHat_eq, hsign]
            norm_num [ErrorSign.epsilon]
            exact h3x
          · exact hxy.trans hyσ
        · constructor
          · rw [hH.betaHat_eq, hsign]
            norm_num [ErrorSign.epsilon]
            exact h3y.le
          · exact hyσ
        · exact hxy
      · have hx3 : x < 3 := lt_of_not_ge h3x
        have hlowPart : errorEnvelope H N D d 3 ≤ errorEnvelope H N D d x :=
          hlow ⟨hx1.le, hx3.le⟩ ⟨by norm_num, le_rfl⟩ hx3.le
        have hhighPart : errorEnvelope H N D d y ≤ errorEnvelope H N D d 3 := by
          apply hanti
          · constructor
            · rw [hH.betaHat_eq, hsign]
              norm_num [ErrorSign.epsilon]
            · exact h3y.le.trans hyσ
          · constructor
            · rw [hH.betaHat_eq, hsign]
              norm_num [ErrorSign.epsilon]
              exact h3y.le
            · exact hyσ
          · exact h3y.le
        exact hhighPart.trans hlowPart

end MathlibNt.SieveTheory

end
