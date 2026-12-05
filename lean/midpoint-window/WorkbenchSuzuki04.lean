import WorkbenchSuzuki03

/-! Apache-2.0. Selected from the Goldbach workbench at 064e51fa1ca0f23779381a45da25e4ec4f2944fb. See LICENSE-workbench.txt. -/

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiCaseIIEndpointTransport
section

open scoped Classical BigOperators Interval
open Finset MeasureTheory Set

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 800000 in
noncomputable def caseIIEndpointSigma11
    (K : ℝ) (N : ℕ) (D σ : ℝ) : ℝ :=
  (6 * K ^ 2 * finiteSourceLayer 1 2 (N - 1) 2 /
    Real.log (D ^ (1 / σ))) * (3 / 3)

set_option maxHeartbeats 800000 in
noncomputable def caseIIEndpointQD
    (H : Section13HatLayers) (N : ℕ) (D d Δ σ C K : ℝ) : ℝ :=
  C * Real.exp (Real.sqrt K) * (Real.log D) ^ (-Δ) *
    ((1 / 3) * (∫ t in (3 : ℝ)..σ,
      qD H (ErrorSign.ofDepth N).opposite D d Δ t) +
      (6 * K ^ 2 * qD H (ErrorSign.ofDepth N).opposite D d Δ 3 /
        Real.log (D ^ (1 / σ))) * (3 / 3))

set_option maxHeartbeats 800000 in
theorem caseII_finiteSourceLayer_three_nonneg {N : ℕ} (hN : Odd N) :
    0 ≤ finiteSourceLayer 1 2 N 3 := by
  apply finiteSourceLayer_nonneg_on_parityDomain (by norm_num) N
  have hmod : N % 2 = 1 := Nat.odd_iff.mp hN
  simp [KappaOneModel.parityDomain, hmod]
  norm_num

set_option maxHeartbeats 800000 in
theorem caseIIEndpointSigma11_nonneg {N D : ℕ} {K σ : ℝ}
    (hN : Odd N) (hw2 : 2 ≤ (D : ℝ) ^ (1 / σ)) :
    0 ≤ caseIIEndpointSigma11 K N (D : ℝ) σ := by
  have hFprev : 0 ≤ finiteSourceLayer 1 2 (N - 1) 2 := by
    apply finiteSourceLayer_nonneg_on_parityDomain (by norm_num) (N - 1)
    have hmod : N % 2 = 1 := Nat.odd_iff.mp hN
    have hprev : (N - 1) % 2 = 0 := by omega
    simp [KappaOneModel.parityDomain, hprev]
  have hlogw : 0 < Real.log ((D : ℝ) ^ (1 / σ)) :=
    Real.log_pos (by linarith)
  unfold caseIIEndpointSigma11
  positivity

set_option maxHeartbeats 800000 in
theorem caseIIEndpointQD_nonneg
    {H : Section13HatLayers} {N D : ℕ} {d Δ σ C K : ℝ}
    (hH : Section13HatContract H 2) (hD : 1 < (D : ℝ))
    (h3σ : 3 ≤ σ) (hw2 : 2 ≤ (D : ℝ) ^ (1 / σ)) (hC : 0 ≤ C) :
    0 ≤ caseIIEndpointQD H N (D : ℝ) d Δ σ C K := by
  have hqnonneg : ∀ t ∈ Set.Icc (3 : ℝ) σ,
      0 ≤ qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ t := by
    intro t ht
    rcases ht with ⟨ht3, _htσ⟩
    exact (qD_pos H (ErrorSign.ofDepth N).opposite hD (by linarith)
      (hH.positive (ErrorSign.ofDepth N).opposite (t - 1) (by linarith))).le
  have hint : 0 ≤ ∫ t in (3 : ℝ)..σ,
      qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ t :=
    intervalIntegral.integral_nonneg h3σ hqnonneg
  have hq3 : 0 ≤ qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ 3 :=
    (qD_pos H (ErrorSign.ofDepth N).opposite hD (by norm_num)
      (hH.positive (ErrorSign.ofDepth N).opposite (3 - 1) (by norm_num))).le
  have hlogw : 0 < Real.log ((D : ℝ) ^ (1 / σ)) :=
    Real.log_pos (by linarith)
  unfold caseIIEndpointQD
  positivity

set_option maxHeartbeats 800000 in
theorem caseII_log_ratio_of_power_identities
    {D y z s : ℝ} (hD : Real.exp 1 ≤ D) (hs : 0 < s)
    (hy : y = D ^ (1 / 3 : ℝ)) (hz : z = D ^ (1 / s)) :
    Real.log z / Real.log y = 3 / s := by
  have hDpos : 0 < D := (Real.exp_pos 1).trans_le hD
  have hDgt1 : 1 < D := by
    have hexp : Real.exp 0 < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
    simpa using hexp.trans_le hD
  have hlogD : 0 < Real.log D := Real.log_pos hDgt1
  have hlogy : Real.log y = (1 / 3 : ℝ) * Real.log D := by
    rw [hy, Real.log_rpow hDpos]
  have hlogz : Real.log z = (1 / s) * Real.log D := by
    rw [hz, Real.log_rpow hDpos]
  rw [hlogz, hlogy]
  field_simp

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiCaseIIEndpointQuantitative
section

open scoped Classical BigOperators Interval
open MeasureTheory Set

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

theorem one_third_le_errorEnvelope_caseII
    {H : Section13HatLayers} {N : ℕ} {D d s : ℝ}
    (hH : Section13HatContract H 2) (hN : Odd N)
    (hD : 1 < D) (hs1 : 1 < s) (hs3 : s ≤ 3) :
    (1 / 3 : ℝ) ≤ errorEnvelope H N D d s := by
  have hs : 0 < s := zero_lt_one.trans hs1
  have hlog : 0 < Real.log D := Real.log_pos hD
  have hbase : 1 ≤ 1 + s ^ d / Real.log D := by
    have hq : 0 ≤ s ^ d / Real.log D :=
      div_nonneg (Real.rpow_nonneg hs.le d) hlog.le
    linarith
  have hpert : 1 ≤ perturbation D d 0 s := by
    rw [perturbation]
    norm_num
    exact Real.one_le_rpow hbase hs.le
  have hinit := hH.initial_plus s hs (by norm_num at hs3 ⊢; exact hs3)
  norm_num at hinit
  rw [errorEnvelope_eq_lambda_div H hs,
      lambda_eq_perturb_mul_weightedHat,
      ErrorSign.ofDepth_of_odd hN, hinit]
  have hinv : (1 / 3 : ℝ) ≤ 1 / s := by
    exact one_div_le_one_div_of_le hs hs3
  have hmul : 1 / s ≤ perturbation D d 0 s / s := by
    exact (div_le_div_iff_of_pos_right hs).2 hpert
  exact hinv.trans (by simpa only [perturbation, zero_add, mul_one] using hmul)

theorem qD_minus_three_eq
    {H : Section13HatLayers} {D d Δ : ℝ}
    (hH : Section13HatContract H 2) :
    qD H .minus D d Δ 3 =
      (1 + (3 : ℝ) ^ d / Real.log D) ^ (2 : ℕ) * ((3 : ℝ) / 2) ^ Δ := by
  have hinit := hH.initial_minus 2 (by norm_num) (by norm_num)
  simp only [qD, Section13HatLayers.kappaHat]
  norm_num [Real.rpow_one]
  have hT : H.T .minus 2 = 1 / 2 := by
    rw [weightedHat] at hinit
    norm_num [Real.rpow_two] at hinit ⊢
    linarith
  rw [hT]
  have hc : (1 + (3 : ℝ) ^ d / Real.log D) ^ (2 : ℕ) * 2 * (1 / 2) =
      (1 + (3 : ℝ) ^ d / Real.log D) ^ (2 : ℕ) := by ring
  exact Or.inl hc

theorem qD_opposite_three_eq_of_odd
    {H : Section13HatLayers} {N : ℕ} {D d Δ : ℝ}
    (hH : Section13HatContract H 2) (hN : Odd N) :
    qD H (ErrorSign.ofDepth N).opposite D d Δ 3 =
      (1 + (3 : ℝ) ^ d / Real.log D) ^ (2 : ℕ) * ((3 : ℝ) / 2) ^ Δ := by
  rw [ErrorSign.ofDepth_of_odd hN]
  exact qD_minus_three_eq hH

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiCaseIISourceSigmaDecay
section

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

noncomputable def sourceSigma (D d : ℝ) : ℝ :=
  (Real.log D) ^ (1 / d) * Real.log (Real.log (27 * D))

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiMovingSigmaClaim146SourceAssembly
section

open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 800000 in
def Proposition131TailDecayContract (H : Section13HatLayers) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (sign : ErrorSign) (M s : ℝ),
    4 ≤ M → 2 + sign.epsilon ≤ s → s ≤ M →
    weightedHat H sign (M + 2) ≤
      (C / M ^ 2) * weightedHat H sign s

set_option maxHeartbeats 800000 in
def FixedCompactPerturbationContract (d M : ℝ) : Prop :=
  ∃ D₀ : ℝ, 1 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
    ∀ (sign : ErrorSign) (s : ℝ), 2 + sign.epsilon ≤ s → s ≤ M →
      perturbation D d 0 (M + 2) ≤ 2 * perturbation D d 0 s

set_option maxHeartbeats 800000 in
def Lemma133WeightedHeadContract
    (H : Section13HatLayers) (d Δ gap M : ℝ) : Prop :=
  ∃ D₀ : ℝ, 1 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
    ∀ (sign : ErrorSign) (s : ℝ), 2 + sign.epsilon ≤ s → s ≤ M →
      (∫ t in s..M + 2, qD H sign.opposite D d Δ t) ≤
        (1 - 1 / sourceSigma D d) ^ (1 - Δ) *
          (1 - gap / (4 * M)) * lambda H sign D d 0 s

set_option maxHeartbeats 800000 in
noncomputable def claim146iiiFixedM (C gap : ℝ) : ℝ :=
  max 4 (16 * C / gap + 1)

set_option maxHeartbeats 800000 in
lemma tendsto_source_weight (gap : ℝ) :
    Tendsto (fun σ : ℝ => (1 - 1 / σ) ^ gap) atTop (𝓝 1) := by
  have hinv : Tendsto (fun σ : ℝ => 1 / σ) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_inv_atTop_zero
  have hbase : Tendsto (fun σ : ℝ => 1 - 1 / σ) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hinv
  simpa using hbase.rpow_const (Or.inl one_ne_zero)

set_option maxHeartbeats 800000 in
lemma lambda_pos_of_source_range
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    (sign : ErrorSign) {D d s : ℝ} (hD : 1 < D)
    (hs : 2 + sign.epsilon ≤ s) :
    0 < lambda H sign D d 0 s := by
  have hs1 : 1 < s := by
    cases sign <;> simp [ErrorSign.epsilon] at hs ⊢ <;> linarith
  have hlog : 0 < Real.log D := Real.log_pos hD
  rw [lambda_eq_perturb_mul_weightedHat]
  apply mul_pos
  · apply Real.rpow_pos_of_pos
    have : 0 ≤ s ^ d / Real.log D :=
      div_nonneg (Real.rpow_nonneg (zero_le_one.trans hs1.le) _) hlog.le
    simpa only [add_zero] using (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 1) this)
  · exact mul_pos (sq_pos_of_pos (zero_lt_one.trans hs1))
      (hH.positive sign s (zero_lt_one.trans hs1))

set_option maxHeartbeats 800000 in
lemma lambda_fixed_endpoint_decay
    {H : Section13HatLayers} {d C M D s : ℝ}
    (sign : ErrorSign) (hM : 4 ≤ M) (hD : 1 < D)
    (hs : 2 + sign.epsilon ≤ s)
    (h131 : weightedHat H sign (M + 2) ≤
      (C / M ^ 2) * weightedHat H sign s)
    (hpert : perturbation D d 0 (M + 2) ≤
      2 * perturbation D d 0 s)
    (hpos : ∀ sign t, 0 < t → 0 < H.T sign t) :
    lambda H sign D d 0 (M + 2) ≤
      (2 * C / M ^ 2) * lambda H sign D d 0 s := by
  have hMpos : 0 < M := by linarith
  have hspos : 0 < s := by
    cases sign <;> simp [ErrorSign.epsilon] at hs <;> linarith
  have hWend : 0 ≤ weightedHat H sign (M + 2) := by
    exact mul_nonneg (sq_nonneg _) (hpos sign (M + 2) (by linarith)).le
  have hPs : 0 ≤ perturbation D d 0 s := by
    exact Real.rpow_nonneg (by
      have hlog := (Real.log_pos hD).le
      have hu : 0 ≤ s ^ d / Real.log D :=
        div_nonneg (Real.rpow_nonneg hspos.le _) hlog
      simpa [perturbation] using (show 0 ≤ 1 + s ^ d / Real.log D by linarith)) _
  rw [lambda_eq_perturb_mul_weightedHat, lambda_eq_perturb_mul_weightedHat]
  calc
    perturbation D d 0 (M + 2) * weightedHat H sign (M + 2) ≤
        (2 * perturbation D d 0 s) * weightedHat H sign (M + 2) :=
      mul_le_mul_of_nonneg_right hpert hWend
    _ ≤ (2 * perturbation D d 0 s) *
        ((C / M ^ 2) * weightedHat H sign s) :=
      mul_le_mul_of_nonneg_left h131 (mul_nonneg (by norm_num) hPs)
    _ = (2 * C / M ^ 2) *
        (perturbation D d 0 s * weightedHat H sign s) := by ring

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiProposition131TailDecay
section

open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 400000 in
def Section13HatAsymptoticContract (H : Section13HatLayers) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (sign : ErrorSign) (M : ℝ), 4 ≤ M →
    weightedHat H sign (M + 2) ≤
      (C / (M * Real.log (Real.exp 1 * M)) ^ 2) *
        weightedHat H sign M

set_option maxHeartbeats 400000 in
theorem weightedHat_antitoneOn_Icc_closed
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    (sign : ErrorSign) {s M : ℝ}
    (hs : 2 + sign.epsilon ≤ s) :
    AntitoneOn (weightedHat H sign) (Icc s M) := by
  have heps : 0 ≤ sign.epsilon := by
    cases sign <;> simp [ErrorSign.epsilon]
  have hs0 : 0 < s := by linarith
  apply antitoneOn_of_deriv_nonpos (convex_Icc s M)
  · exact (continuousOn_id.pow 2).mul
      ((hH.continuous sign).mono (by
        intro x hx
        exact hs0.trans_le hx.1))
  · intro x hx
    have hx' : x ∈ Ioo s M := by simpa only [interior_Icc] using hx
    exact (hH.dde sign x (lt_of_le_of_lt hs hx'.1)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : x ∈ Ioo s M := by simpa only [interior_Icc] using hx
    rw [(hH.dde sign x (lt_of_le_of_lt hs hx'.1)).deriv]
    have hx0 : 0 ≤ x := (hs0.trans hx'.1).le
    have hs2 : 2 ≤ s := by linarith
    have hxm1 : 0 < x - 1 := by linarith [hs2, hx'.1]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx0)
      (le_of_lt (hH.positive sign.opposite (x - 1) hxm1))

set_option maxHeartbeats 400000 in
private lemma log_e_mul_ge_one {M : ℝ} (hM : 4 ≤ M) :
    1 ≤ Real.log (Real.exp 1 * M) := by
  have hM1 : 1 ≤ M := by linarith
  have hMne : M ≠ 0 := by linarith
  rw [Real.log_mul (Real.exp_ne_zero 1) hMne, Real.log_exp]
  linarith [Real.log_nonneg hM1]

set_option maxHeartbeats 400000 in
theorem proposition131_source_strength_tail_decay
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    (hAsymp : Section13HatAsymptoticContract H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (sign : ErrorSign) (M s : ℝ),
      4 ≤ M → 2 + sign.epsilon ≤ s → s ≤ M →
      weightedHat H sign (M + 2) ≤
        (C / (M * Real.log (Real.exp 1 * M)) ^ 2) *
          weightedHat H sign s := by
  obtain ⟨C, hC, hAdjacent⟩ := hAsymp
  refine ⟨C, hC, ?_⟩
  intro sign M s hM hs hsM
  have hmono : weightedHat H sign M ≤ weightedHat H sign s :=
    weightedHat_antitoneOn_Icc_closed hH sign hs
      (show s ∈ Icc s M by exact ⟨le_rfl, hsM⟩)
      (show M ∈ Icc s M by exact ⟨hsM, le_rfl⟩) hsM
  have hMpos : 0 < M := by linarith
  have hlog : 0 < Real.log (Real.exp 1 * M) :=
    lt_of_lt_of_le zero_lt_one (log_e_mul_ge_one hM)
  have hcoef : 0 ≤ C /
      (M * Real.log (Real.exp 1 * M)) ^ 2 :=
    div_nonneg hC (sq_nonneg _)
  exact (hAdjacent sign M hM).trans
    (mul_le_mul_of_nonneg_left hmono hcoef)

set_option maxHeartbeats 400000 in
theorem section13HatAsymptoticContract_implies_proposition131TailDecay
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    (hAsymp : Section13HatAsymptoticContract H) :
    Proposition131TailDecayContract H := by
  obtain ⟨C, hC, hstrong⟩ :=
    proposition131_source_strength_tail_decay hH hAsymp
  refine ⟨C, hC, ?_⟩
  intro sign M s hM hs hsM
  have hMpos : 0 < M := by linarith
  have hL : 1 ≤ Real.log (Real.exp 1 * M) := log_e_mul_ge_one hM
  have hML : M ≤ M * Real.log (Real.exp 1 * M) := by
    nlinarith
  have hsq : M ^ 2 ≤ (M * Real.log (Real.exp 1 * M)) ^ 2 :=
    (sq_le_sq₀ hMpos.le (mul_nonneg hMpos.le (zero_le_one.trans hL))).2 hML
  have hcoef : C / (M * Real.log (Real.exp 1 * M)) ^ 2 ≤ C / M ^ 2 :=
    div_le_div_of_nonneg_left hC (sq_pos_of_pos hMpos) hsq
  have hWs : 0 ≤ weightedHat H sign s := by
    have hs0 : 0 < s := by
      have heps : 0 ≤ sign.epsilon := by
        cases sign <;> simp [ErrorSign.epsilon]
      linarith
    exact (mul_pos (sq_pos_of_pos hs0) (hH.positive sign s hs0)).le
  exact (hstrong sign M s hM hs hsM).trans
    (mul_le_mul_of_nonneg_right hcoef hWs)

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiDDEUnitShiftRatioSanitized
section

open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 800000 in
noncomputable def section10Pairing
    (R r : ℝ → ℝ) (s : ℝ) : ℝ :=
  s * r s * R s - ∫ t in s - 1..s, r (t + 1) * R t

set_option maxHeartbeats 800000 in
structure Section10DDEApparatus (R : ℝ → ℝ) (β : ℝ) where
  adjoint : ℝ → ℝ
  beta_ge_one : 1 ≤ β
  continuous : ContinuousOn R (Ioi (β - 1))
  positive : ∀ s, β - 1 < s → 0 < R s
  adjoint_positive : ∀ s, β ≤ s → 0 < adjoint s
  original_dde : ∀ s, β < s →
    HasDerivAt R (-(2 * R s + R (s - 1)) / s) s
  adjoint_dde : ∀ s, 0 < s →
    HasDerivAt (fun u => u * adjoint u)
      (2 * adjoint s + adjoint (s + 1)) s
  pairing_zero : ∀ s, β < s → section10Pairing R adjoint s = 0

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiSection13PQBridge
section

open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 800000 in
def section13Phat (H : Section13HatLayers) (s : ℝ) : ℝ :=
  H.T .plus s - H.T .minus s

set_option maxHeartbeats 800000 in
def section13Qhat (H : Section13HatLayers) (s : ℝ) : ℝ :=
  H.T .plus s + H.T .minus s

set_option maxHeartbeats 800000 in
theorem section13Hat_hasDerivAt
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    (sign : ErrorSign) {s : ℝ} (hs : 2 + sign.epsilon < s) :
    HasDerivAt (H.T sign)
      (-(2 * H.T sign s + H.T sign.opposite (s - 1)) / s) s := by
  have hs0 : s ≠ 0 := by
    cases sign <;> simp [ErrorSign.epsilon] at hs <;> linarith
  have hw := hH.dde sign s hs
  have hsquare : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s)
  have hquot := hw.div hsquare (pow_ne_zero 2 hs0)
  have hfun : H.T sign =ᶠ[𝓝 s] weightedHat H sign / (fun x : ℝ => x ^ 2) := by
    filter_upwards [eventually_ne_nhds hs0] with x hx
    simp [weightedHat, hx]
  have hT := hquot.congr_of_eventuallyEq hfun
  apply hT.congr_deriv
  change
    ((-s * H.T sign.opposite (s - 1)) * s ^ 2 -
      (s ^ 2 * H.T sign s) * (2 * s)) / (s ^ 2) ^ 2 =
    -(2 * H.T sign s + H.T sign.opposite (s - 1)) / s
  field_simp [hs0]
  ring

set_option maxHeartbeats 800000 in
theorem section13Qhat_dde
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    {s : ℝ} (hs : 3 < s) :
    HasDerivAt (section13Qhat H)
      (-(2 * section13Qhat H s + section13Qhat H (s - 1)) / s) s := by
  have hp := section13Hat_hasDerivAt hH .plus (by
    show 2 + ErrorSign.epsilon .plus < s
    norm_num [ErrorSign.epsilon]
    exact hs)
  have hm := section13Hat_hasDerivAt hH .minus (by simp [ErrorSign.epsilon]; linarith)
  change HasDerivAt (fun x => H.T .plus x + H.T .minus x) _ s
  apply (hp.add hm).congr_deriv
  dsimp [section13Qhat]
  ring

set_option maxHeartbeats 800000 in
theorem section13Phat_dde
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    {s : ℝ} (hs : 3 < s) :
    HasDerivAt (section13Phat H)
      (-(2 * section13Phat H s - section13Phat H (s - 1)) / s) s := by
  have hp := section13Hat_hasDerivAt hH .plus (by
    show 2 + ErrorSign.epsilon .plus < s
    norm_num [ErrorSign.epsilon]
    exact hs)
  have hm := section13Hat_hasDerivAt hH .minus (by simp [ErrorSign.epsilon]; linarith)
  change HasDerivAt (fun x => H.T .plus x - H.T .minus x) _ s
  apply (hp.sub hm).congr_deriv
  dsimp [section13Phat]
  ring

set_option maxHeartbeats 800000 in
theorem section13Qhat_continuousOn
    {H : Section13HatLayers} (hH : Section13HatContract H 2) :
    ContinuousOn (section13Qhat H) (Ioi 0) := by
  change ContinuousOn (fun s => H.T .plus s + H.T .minus s) (Ioi 0)
  exact (hH.continuous .plus).add (hH.continuous .minus)

set_option maxHeartbeats 800000 in
theorem section13Qhat_pos
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    {s : ℝ} (hs : 0 < s) : 0 < section13Qhat H s := by
  exact add_pos (hH.positive .plus s hs) (hH.positive .minus s hs)

set_option maxHeartbeats 800000 in
theorem section13_comparison_of_P_abs_le
    {H : Section13HatLayers} {ρ s : ℝ} (_hρ0 : 0 ≤ ρ) (_hρ1 : ρ < 1)
    (hP : |section13Phat H s| ≤ ρ * section13Qhat H s) :
    ((1 - ρ) / 2) * section13Qhat H s ≤ H.T .plus s ∧
      H.T .plus s ≤ ((1 + ρ) / 2) * section13Qhat H s ∧
    ((1 - ρ) / 2) * section13Qhat H s ≤ H.T .minus s ∧
      H.T .minus s ≤ ((1 + ρ) / 2) * section13Qhat H s := by
  have habs := (abs_le).mp hP
  have hlo : -(ρ * section13Qhat H s) ≤ section13Phat H s := habs.1
  have hhi : section13Phat H s ≤ ρ * section13Qhat H s := habs.2
  have hplus : H.T .plus s = (section13Qhat H s + section13Phat H s) / 2 := by
    simp [section13Qhat, section13Phat]
  have hminus : H.T .minus s = (section13Qhat H s - section13Phat H s) / 2 := by
    simp [section13Qhat, section13Phat]
  rw [hplus, hminus]
  constructor
  · ring_nf at ⊢
    nlinarith
  constructor
  · ring_nf at ⊢
    nlinarith
  constructor
  · ring_nf at ⊢
    nlinarith
  · ring_nf at ⊢
    nlinarith

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiSection13PairingComparison
section

open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 800000 in
noncomputable def section10SignedPairing (b : ℝ) (R r : ℝ → ℝ) (s : ℝ) : ℝ :=
  s * r s * R s - b * ∫ t in s - 1..s, r (t + 1) * R t

set_option maxHeartbeats 800000 in
private theorem movingWindow_hasDerivAt
    {f : ℝ → ℝ} (hf : Continuous f) (s : ℝ) :
    HasDerivAt (fun u => ∫ t in u - 1..u, f t) (f s - f (s - 1)) s := by
  have hi₁ : IntervalIntegrable f volume (s - 1) s := hf.intervalIntegrable _ _
  have hi₂ : IntervalIntegrable f volume s s := hf.intervalIntegrable _ _
  have hl0 := intervalIntegral.integral_hasDerivAt_left hi₁
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hl := hl0.comp s ((hasDerivAt_id s).sub_const 1)
  have hr := intervalIntegral.integral_hasDerivAt_right hi₂
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hsum := hl.add hr
  have heq : (fun u => (∫ t in u - 1..s, f t) + ∫ t in s..u, f t) =
      (fun u => ∫ t in u - 1..u, f t) := by
    funext u
    exact intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
  have hev :
      (((fun u => ∫ t in u..s, f t) ∘ fun x => id x - 1) +
          fun u => ∫ t in s..u, f t) =ᶠ[𝓝 s]
        (fun u => ∫ t in u - 1..u, f t) := by
    filter_upwards [] with u
    simp only [Pi.add_apply, Function.comp_apply, id_eq]
    exact congrFun heq u
  have hsum' := hsum.congr_of_eventuallyEq hev.symm
  apply hsum'.congr_deriv
  ring

set_option maxHeartbeats 800000 in
theorem section10SignedPairing_hasDerivAt_zero
    {a b β s : ℝ} {R r : ℝ → ℝ}
    (hRcont : Continuous R) (hrcont : Continuous r)
    (_hs : β < s) (hs0 : s ≠ 0)
    (hR : HasDerivAt R (-(a * R s + b * R (s - 1)) / s) s)
    (hr : HasDerivAt (fun u => u * r u) (a * r s + b * r (s + 1)) s) :
    HasDerivAt (section10SignedPairing b R r) 0 s := by
  let f : ℝ → ℝ := fun t => r (t + 1) * R t
  have hf : Continuous f := (hrcont.comp (continuous_id.add continuous_const)).mul hRcont
  have hint := movingWindow_hasDerivAt hf s
  have hprod := hr.mul hR
  have hout := hprod.sub (hint.const_mul b)
  have hev :
      ((fun u => u * r u) * R - fun y => b * ∫ t in y - 1..y, f t) =ᶠ[𝓝 s]
        section10SignedPairing b R r := by
    filter_upwards [] with u
    rfl
  have hout' := hout.congr_of_eventuallyEq hev.symm
  apply hout'.congr_deriv
  simp only [f, sub_add_cancel]
  field_simp [hs0]
  ring

set_option maxHeartbeats 800000 in
theorem section10SignedPairing_eq_of_dde
    {a b β x y : ℝ} {R r : ℝ → ℝ}
    (hxy : x ≤ y) (hβ : 1 ≤ β) (hx : β < x)
    (hRcont : Continuous R) (hrcont : Continuous r)
    (hR : ∀ s, β < s →
      HasDerivAt R (-(a * R s + b * R (s - 1)) / s) s)
    (hr : ∀ s, 0 < s →
      HasDerivAt (fun u => u * r u) (a * r s + b * r (s + 1)) s) :
    section10SignedPairing b R r y = section10SignedPairing b R r x := by
  have hx0 : 0 < x := by
    linarith
  have hd : ∀ s ∈ Icc x y, HasDerivAt (section10SignedPairing b R r) 0 s := by
    intro s hs
    have hβs : β < s := hx.trans_le hs.1
    exact section10SignedPairing_hasDerivAt_zero hRcont hrcont hβs
      (ne_of_gt (hx0.trans_le hs.1)) (hR s hβs) (hr s (hx0.trans_le hs.1))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy
    (HasDerivAt.continuousOn hd)
    (fun s hs => hd s ⟨hs.1.le, hs.2.le⟩)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume x y)
  norm_num at hFTC
  linarith

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiSection13PairingZero
section

open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 800000 in
def Section13HatExponentialDecay (H : Section13HatLayers) : Prop :=
  ∀ sign, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in atTop, |H.T sign s| ≤ C * Real.exp (-s)

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiSection13PairingZeroSpecialized
section

open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 800000 in
noncomputable def section13AdjointPlus (s : ℝ) : ℝ := s ^ 2 - 2 * s + 1 / 2

set_option maxHeartbeats 800000 in
def section13AdjointMinus (_s : ℝ) : ℝ := 1

set_option maxHeartbeats 800000 in
theorem section13AdjointPlus_dde (s : ℝ) :
    HasDerivAt (fun u => u * section13AdjointPlus u)
      (2 * section13AdjointPlus s + section13AdjointPlus (s + 1)) s := by
  have h := (hasDerivAt_id s).mul
    (((hasDerivAt_pow 2 s).sub ((hasDerivAt_id s).const_mul 2)).add_const (1 / 2))
  change HasDerivAt (id * fun u : ℝ => u ^ 2 - 2 * u + 1 / 2)
    (2 * section13AdjointPlus s + section13AdjointPlus (s + 1)) s
  apply h.congr_deriv
  norm_num [section13AdjointPlus]
  ring

set_option maxHeartbeats 800000 in
theorem section13AdjointMinus_dde (s : ℝ) :
    HasDerivAt (fun u => u * section13AdjointMinus u)
      (2 * section13AdjointMinus s - section13AdjointMinus (s + 1)) s := by
  have heq : (fun u : ℝ => u * section13AdjointMinus u) = id := by
    funext u
    simp [section13AdjointMinus]
  rw [heq]
  apply (hasDerivAt_id s).congr_deriv
  norm_num [section13AdjointMinus]

set_option maxHeartbeats 800000 in
structure Section13HatSourceContract (H : Section13HatLayers) : Prop
    extends Section13HatContract H 2 where
  t5 : Section13HatExponentialDecay H

set_option maxHeartbeats 800000 in
theorem section13AdjointPlus_eventual_bounds :
    (∀ᶠ s : ℝ in atTop, |section13AdjointPlus s| ≤ 4 * s ^ 2) ∧
    (∀ᶠ s : ℝ in atTop, ∀ t ∈ Ι (s - 1) s,
      |section13AdjointPlus (t + 1)| ≤ 4 * s ^ 2) := by
  constructor
  · filter_upwards [eventually_ge_atTop (3 : ℝ)] with s hs
    rw [abs_of_nonneg]
    · dsimp [section13AdjointPlus]
      nlinarith
    · dsimp [section13AdjointPlus]
      nlinarith [sq_nonneg (s - 1)]
  · filter_upwards [eventually_ge_atTop (3 : ℝ)] with s hs
    intro t ht
    have hab : s - 1 ≤ s := by linarith
    have ht' : t ∈ Ioc (s - 1) s := by
      simpa [uIoc_of_le hab] using ht
    rw [abs_of_nonneg]
    · norm_num [section13AdjointPlus]
      have hprod : 0 ≤ (s - t) * (s + t) :=
        mul_nonneg (by linarith [ht'.2]) (by linarith [ht'.1])
      nlinarith
    · norm_num [section13AdjointPlus]
      ring_nf
      have ht1 : (1 : ℝ) ≤ t := by linarith [ht'.1]
      have hsq : (1 : ℝ) ≤ t ^ 2 := by
        calc
          (1 : ℝ) = 1 * 1 := by ring
          _ ≤ t * t := mul_le_mul ht1 ht1 (by norm_num) (by linarith)
          _ = t ^ 2 := by ring
      linarith

set_option maxHeartbeats 800000 in
theorem section13AdjointMinus_eventual_bounds :
    (∀ᶠ s : ℝ in atTop, |section13AdjointMinus s| ≤ 1 * s ^ 2) ∧
    (∀ᶠ s : ℝ in atTop, ∀ t ∈ Ι (s - 1) s,
      |section13AdjointMinus (t + 1)| ≤ 1 * s ^ 2) := by
  constructor
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    rw [section13AdjointMinus, abs_one, one_mul]
    nlinarith [sq_nonneg (s - 1)]
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    intro t _ht
    rw [section13AdjointMinus, abs_one, one_mul]
    nlinarith [sq_nonneg (s - 1)]

set_option maxHeartbeats 800000 in
theorem section13Qhat_exponential_decay
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ s : ℝ in atTop, |section13Qhat H s| ≤ C * Real.exp (-s) := by
  rcases hH.t5 .plus with ⟨Cp, hCp, hp⟩
  rcases hH.t5 .minus with ⟨Cm, hCm, hm⟩
  refine ⟨Cp + Cm, add_nonneg hCp hCm, ?_⟩
  filter_upwards [hp, hm] with s hps hms
  calc
    |section13Qhat H s| ≤ |H.T .plus s| + |H.T .minus s| := by
      exact abs_add_le _ _
    _ ≤ Cp * Real.exp (-s) + Cm * Real.exp (-s) := add_le_add hps hms
    _ = (Cp + Cm) * Real.exp (-s) := by ring

set_option maxHeartbeats 800000 in
theorem section13Phat_exponential_decay
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ s : ℝ in atTop, |section13Phat H s| ≤ C * Real.exp (-s) := by
  rcases hH.t5 .plus with ⟨Cp, hCp, hp⟩
  rcases hH.t5 .minus with ⟨Cm, hCm, hm⟩
  refine ⟨Cp + Cm, add_nonneg hCp hCm, ?_⟩
  filter_upwards [hp, hm] with s hps hms
  calc
    |section13Phat H s| ≤ |H.T .plus s| + |H.T .minus s| := abs_sub _ _
    _ ≤ Cp * Real.exp (-s) + Cm * Real.exp (-s) := add_le_add hps hms
    _ = (Cp + Cm) * Real.exp (-s) := by ring

set_option maxHeartbeats 800000 in
theorem section10SignedPairing_tendsto_zero_of_exp_bound
    {R q : ℝ → ℝ} {b C K : ℝ}
    (hb : |b| ≤ 1) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hR : ∀ᶠ s in atTop, |R s| ≤ C * Real.exp (-s))
    (hq : ∀ᶠ s in atTop, |q s| ≤ K * s ^ 2)
    (hqwin : ∀ᶠ s in atTop, ∀ t ∈ Ι (s - 1) s, |q (t + 1)| ≤ K * s ^ 2) :
    Tendsto (section10SignedPairing b R q) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hrhs : Tendsto (fun s : ℝ =>
      (C * K) * (s ^ 3 * Real.exp (-s) + Real.exp 1 * (s ^ 2 * Real.exp (-s))))
      atTop (𝓝 0) := by
    have h2 : Tendsto (fun s : ℝ => Real.exp 1 * (s ^ 2 * Real.exp (-s)))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2) :
          Tendsto (fun s : ℝ => Real.exp 1 * (s ^ 2 * Real.exp (-s))) atTop
            (𝓝 (Real.exp 1 * 0)))
    have hsum := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).add h2
    have hmul : Tendsto (fun s : ℝ => (C * K) *
        (s ^ 3 * Real.exp (-s) + Real.exp 1 * (s ^ 2 * Real.exp (-s))))
        atTop (𝓝 ((C * K) * (0 + 0))) := tendsto_const_nhds.mul hsum
    simpa using hmul
  apply squeeze_zero' (Eventually.of_forall fun s => norm_nonneg _)
    (show ∀ᶠ s in atTop,
      ‖section10SignedPairing b R q s‖ ≤
        (C * K) * (s ^ 3 * Real.exp (-s) + Real.exp 1 * (s ^ 2 * Real.exp (-s))) from ?_)
    hrhs
  rcases eventually_atTop.1 hR with ⟨A, hA⟩
  filter_upwards [hq, hqwin, eventually_ge_atTop (max 1 (A + 1))] with s hqs hqw hs
  have hs1 : 1 ≤ s := le_trans (le_max_left _ _) hs
  have hAs : A + 1 ≤ s := le_trans (le_max_right _ _) hs
  have hs0 : 0 ≤ s := by linarith
  have hab : s - 1 ≤ s := by linarith
  have hint :
      ‖∫ t in s - 1..s, q (t + 1) * R t‖ ≤
        (K * s ^ 2 * (C * Real.exp 1 * Real.exp (-s))) * |s - (s - 1)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    have ht' : t ∈ Ioc (s - 1) s := by simpa [uIoc_of_le hab] using ht
    have hRt' : |R t| ≤ C * Real.exp (-t) := hA t (by linarith [ht'.1])
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |q (t + 1)| * |R t| ≤ (K * s ^ 2) * (C * Real.exp (-t)) :=
        mul_le_mul (hqw t ht) hRt' (abs_nonneg _) (mul_nonneg hK (sq_nonneg s))
      _ ≤ (K * s ^ 2) * (C * Real.exp 1 * Real.exp (-s)) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hK (sq_nonneg s))
        calc
          C * Real.exp (-t) ≤ C * (Real.exp 1 * Real.exp (-s)) := by
            apply mul_le_mul_of_nonneg_left _ hC
            rw [← Real.exp_add]
            exact Real.exp_le_exp.mpr (by linarith [ht'.1])
          _ = C * Real.exp 1 * Real.exp (-s) := by ring
  rw [show |s - (s - 1)| = 1 by rw [abs_eq_self.mpr] <;> linarith, mul_one] at hint
  simp only [section10SignedPairing]
  calc
    ‖s * q s * R s - b * ∫ t in s - 1..s, q (t + 1) * R t‖ ≤
        ‖s * q s * R s‖ + ‖b * ∫ t in s - 1..s, q (t + 1) * R t‖ := norm_sub_le _ _
    _ ≤ (s * (K * s ^ 2) * (C * Real.exp (-s))) +
        (K * s ^ 2 * (C * Real.exp 1 * Real.exp (-s))) := by
      gcongr
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hs0]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hqs hs0) (hA s (by linarith))
          (abs_nonneg _) (mul_nonneg hs0 (mul_nonneg hK (sq_nonneg s)))
      · rw [norm_mul, Real.norm_eq_abs]
        calc
          |b| * ‖∫ t in s - 1..s, q (t + 1) * R t‖ ≤
              1 * ‖∫ t in s - 1..s, q (t + 1) * R t‖ :=
            mul_le_mul_of_nonneg_right hb (norm_nonneg _)
          _ ≤ K * s ^ 2 * (C * Real.exp 1 * Real.exp (-s)) := by simpa using hint
    _ = (C * K) * (s ^ 3 * Real.exp (-s) + Real.exp 1 * (s ^ 2 * Real.exp (-s))) := by ring

set_option maxHeartbeats 800000 in
private def clampAboveTwo (R : ℝ → ℝ) (s : ℝ) : ℝ := R (max s 2)

set_option maxHeartbeats 800000 in
private theorem clampAboveTwo_continuous {R : ℝ → ℝ}
    (hR : ContinuousOn R (Ioi 0)) : Continuous (clampAboveTwo R) := by
  change Continuous (R ∘ fun s : ℝ => max s 2)
  apply hR.comp_continuous (continuous_id.max continuous_const)
  intro s
  exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_right s 2)

set_option maxHeartbeats 800000 in
private theorem pairing_clampAboveTwo {R q : ℝ → ℝ} {b s : ℝ} (hs : 3 < s) :
    section10SignedPairing b (clampAboveTwo R) q s = section10SignedPairing b R q s := by
  have hs2 : 2 ≤ s := by linarith
  simp only [section10SignedPairing, clampAboveTwo, max_eq_left hs2]
  have hi :
      (∫ t in s - 1..s, q (t + 1) * R (max t 2)) =
        ∫ t in s - 1..s, q (t + 1) * R t := by
    apply intervalIntegral.integral_congr
    intro t ht
    have hab : s - 1 ≤ s := by linarith
    have ht' : t ∈ Icc (s - 1) s := by simpa [uIcc_of_le hab] using ht
    have ht2 : 2 ≤ t := by linarith [ht'.1]
    simp [max_eq_left ht2]
  rw [hi]

set_option maxHeartbeats 800000 in
theorem section10SignedPairing_eq_of_dde_on_section13_range
    {b x y : ℝ} {R q : ℝ → ℝ}
    (hxy : x ≤ y) (hx : 3 < x)
    (hRcont : ContinuousOn R (Ioi 0)) (hqcont : Continuous q)
    (hR : ∀ s, 3 < s → HasDerivAt R (-(2 * R s + b * R (s - 1)) / s) s)
    (hq : ∀ s, 0 < s → HasDerivAt (fun u => u * q u) (2 * q s + b * q (s + 1)) s) :
    section10SignedPairing b R q y = section10SignedPairing b R q x := by
  let Rc := clampAboveTwo R
  have hRccont : Continuous Rc := clampAboveTwo_continuous hRcont
  have hRc : ∀ s, 3 < s →
      HasDerivAt Rc (-(2 * Rc s + b * Rc (s - 1)) / s) s := by
    intro s hs
    have hs2 : 2 < s := by linarith
    have hsm2 : 2 < s - 1 := by linarith
    have hev : Rc =ᶠ[𝓝 s] R := by
      filter_upwards [eventually_gt_nhds hs2] with z hz
      simp [Rc, clampAboveTwo, max_eq_left hz.le]
    have hd := (hR s hs).congr_of_eventuallyEq hev
    apply hd.congr_deriv
    simp [Rc, clampAboveTwo, max_eq_left hs2.le, max_eq_left hsm2.le]
  have hc := section10SignedPairing_eq_of_dde hxy (by norm_num : (1 : ℝ) ≤ 3) hx
    hRccont hqcont hRc hq
  rw [pairing_clampAboveTwo (R := R) (q := q) (b := b) (s := y) (hx.trans_le hxy),
      pairing_clampAboveTwo (R := R) (q := q) (b := b) (s := x) hx] at hc
  exact hc

set_option maxHeartbeats 800000 in
theorem section13Qhat_pairing_tendsto_zero
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    Tendsto (section10SignedPairing 1 (section13Qhat H) section13AdjointPlus)
      atTop (𝓝 0) := by
  rcases section13Qhat_exponential_decay hH with ⟨C, hC, hdec⟩
  rcases section13AdjointPlus_eventual_bounds with ⟨hq, hqwin⟩
  exact section10SignedPairing_tendsto_zero_of_exp_bound (by norm_num) hC
    (by norm_num : (0 : ℝ) ≤ 4) hdec hq hqwin

set_option maxHeartbeats 800000 in
theorem section13Phat_pairing_tendsto_zero
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    Tendsto (section10SignedPairing (-1) (section13Phat H) section13AdjointMinus)
      atTop (𝓝 0) := by
  rcases section13Phat_exponential_decay hH with ⟨C, hC, hdec⟩
  rcases section13AdjointMinus_eventual_bounds with ⟨hq, hqwin⟩
  exact section10SignedPairing_tendsto_zero_of_exp_bound (by norm_num) hC
    (by norm_num : (0 : ℝ) ≤ 1) hdec hq hqwin

set_option maxHeartbeats 800000 in
theorem section13Qhat_pairing_zero
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs : 3 < s) :
    section10SignedPairing 1 (section13Qhat H) section13AdjointPlus s = 0 := by
  let F := section10SignedPairing 1 (section13Qhat H) section13AdjointPlus
  have hzero : Tendsto F atTop (𝓝 0) := section13Qhat_pairing_tendsto_zero hH
  have hev : F =ᶠ[atTop] fun _ => F s := by
    filter_upwards [eventually_ge_atTop s] with y hy
    exact section10SignedPairing_eq_of_dde_on_section13_range hy hs
      (section13Qhat_continuousOn hH.toSection13HatContract)
      ((continuous_id.pow 2).sub (continuous_const.mul continuous_id) |>.add continuous_const)
      (fun u hu => (section13Qhat_dde hH.toSection13HatContract hu).congr_deriv (by ring))
      (fun u hu => (section13AdjointPlus_dde u).congr_deriv (by ring))
  have hconst : Tendsto F atTop (𝓝 (F s)) := tendsto_const_nhds.congr' hev.symm
  exact (tendsto_nhds_unique hzero hconst).symm

set_option maxHeartbeats 800000 in
theorem section13Phat_pairing_zero
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs : 3 < s) :
    section10SignedPairing (-1) (section13Phat H) section13AdjointMinus s = 0 := by
  let F := section10SignedPairing (-1) (section13Phat H) section13AdjointMinus
  have hzero : Tendsto F atTop (𝓝 0) := section13Phat_pairing_tendsto_zero hH
  have hPcont : ContinuousOn (section13Phat H) (Ioi 0) :=
    (hH.continuous .plus).sub (hH.continuous .minus)
  have hqcont : Continuous section13AdjointMinus := continuous_const
  have hev : F =ᶠ[atTop] fun _ => F s := by
    filter_upwards [eventually_ge_atTop s] with y hy
    exact section10SignedPairing_eq_of_dde_on_section13_range hy hs hPcont hqcont
      (fun u hu => (section13Phat_dde hH.toSection13HatContract hu).congr_deriv (by ring))
      (fun u hu => (section13AdjointMinus_dde u).congr_deriv (by ring))
  have hconst : Tendsto F atTop (𝓝 (F s)) := tendsto_const_nhds.congr' hev.symm
  exact (tendsto_nhds_unique hzero hconst).symm

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiProposition131iiLowerInternal
section

open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 800000 in
noncomputable def proposition131iiLowerProfile (C s : ℝ) : ℝ :=
  Real.exp (-s * Real.log s - s * Real.log (Real.log (3 * s)) - C * s)

set_option maxHeartbeats 800000 in
def Proposition131iiUniformQuantitativeLower (H : Section13HatLayers) : Prop :=
  ∃ C M : ℝ, 0 ≤ C ∧ 3 ≤ M ∧
    ∀ (sign : ErrorSign) (s : ℝ), M ≤ s →
      proposition131iiLowerProfile C s ≤ H.T sign s

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiClaim145ComparisonInternal
section

open scoped Classical BigOperators
open Finset

namespace MathlibNt.SieveTheory

open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1200000 in
theorem claim145_natCeil_rpow_le
    {D : ℕ} {s : ℝ} (hD : 2 ≤ D) (hs : 2 ≤ s) :
    ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤ D := by
  have hDR : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
  have hs0 : 0 < s := by linarith
  have hexp : 1 / s ≤ (1 : ℝ) := by
    have : 1 ≤ s := by linarith
    simpa using (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) this)
  have hrpow : (D : ℝ) ^ (1 / s) ≤ (D : ℝ) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hDR hexp
  have hrpowD : (D : ℝ) ^ (1 / s) ≤ (D : ℝ) := by
    simpa using hrpow
  exact Nat.ceil_le.mpr hrpowD

set_option maxHeartbeats 1200000 in
theorem suzukiSourceL_mono
    {x y K : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    suzukiSourceL x K ≤ suzukiSourceL y K := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hy0 : 0 < y := hx0.trans_le hxy
  have hlogxy : Real.log x ≤ Real.log y :=
    Real.strictMonoOn_log.monotoneOn hx0 hy0 hxy
  have hquotxy : Real.log x / Real.log 2 ≤ Real.log y / Real.log 2 := by
    exact div_le_div_of_nonneg_right hlogxy hlog2.le
  have hquotx : 0 < Real.log x / Real.log 2 :=
    div_pos (Real.log_pos hx) hlog2
  have hquoty : 0 < Real.log y / Real.log 2 := hquotx.trans_le hquotxy
  unfold suzukiSourceL
  gcongr

set_option maxHeartbeats 1200000 in
theorem suzukiSourceL_natCeil_rpow_le
    {D : ℕ} {s K : ℝ} (hD : 2 ≤ D) (hs : 2 ≤ s) :
    suzukiSourceL (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) K ≤
      suzukiSourceL (D : ℝ) K := by
  have hpow : (1 : ℝ) < (D : ℝ) ^ (1 / s) := by
    have hD1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast (show 1 < D by omega)
    exact Real.one_lt_rpow hD1 (one_div_pos.mpr (by linarith))
  have hz1 : (1 : ℝ) < (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℕ) := by
    have hpow' : ((1 : ℕ) : ℝ) < (D : ℝ) ^ (1 / s) := by simpa using hpow
    exact_mod_cast ((Nat.lt_ceil).mpr hpow' : 1 < ⌈(D : ℝ) ^ (1 / s)⌉₊)
  apply suzukiSourceL_mono hz1
  exact_mod_cast claim145_natCeil_rpow_le hD hs

set_option maxHeartbeats 1200000 in
theorem claim14_5Scale_lower_of_proposition131ii
    (S : BoundingSieve) (H : Section13HatLayers)
    {N : ℕ} {D d Δ σ K C M s : ℝ}
    (hD : 1 < D) (hσ : 0 < σ) (hs : 0 < s)
    (hM : M ≤ s)
    (hprop : ∀ (sign : ErrorSign) (t : ℝ), M ≤ t →
      proposition131iiLowerProfile C t ≤ H.T sign t) :
    claim14_5VProduct S D * (Real.exp (Real.sqrt K) / (Real.log D * σ)) *
          ((1 + s ^ d / Real.log D) ^ s * s *
            proposition131iiLowerProfile C s) *
          (Real.log D) ^ (-Δ) ≤
      claim14_5Scale S H N D d Δ σ K s := by
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hbase : 0 < 1 + s ^ d / Real.log D := by
    have hpow : 0 ≤ s ^ d := Real.rpow_nonneg hs.le _
    have : 0 ≤ s ^ d / Real.log D := div_nonneg hpow hlogD.le
    linarith
  have hV : 0 ≤ claim14_5VProduct S D := by
    unfold claim14_5VProduct
    apply Finset.prod_nonneg
    intro p hp
    have hpS : p ∈ S.prodPrimes.primeFactors := (Finset.mem_filter.mp hp).1
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hpS
    have hpdiv : p ∣ S.prodPrimes := (Nat.mem_primeFactors.mp hpS).2.1
    exact sub_nonneg.mpr (S.nu_lt_one_of_prime p hpprime hpdiv).le
  have hfront : 0 ≤
      claim14_5VProduct S D *
        (Real.exp (Real.sqrt K) / (Real.log D * σ)) := by
    positivity
  have htail : 0 ≤ (Real.log D) ^ (-Δ) := Real.rpow_nonneg hlogD.le _
  have hpowbase : 0 ≤ (1 + s ^ d / Real.log D) ^ s :=
    Real.rpow_nonneg hbase.le _
  have hT := hprop (ErrorSign.ofDepth N) s hM
  unfold claim14_5Scale errorEnvelope
  norm_num [Section13HatLayers.kappaHat, Real.rpow_one]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hT (mul_nonneg hpowbase hs.le)) hfront)
    htail

set_option maxHeartbeats 1200000 in
theorem suzukiLemma14_3_le_claim145Scale_of_scalar_at
    (S : BoundingSieve) (H : Section13HatLayers)
    {N D : ℕ} {d Δ σ K C M C145 s : ℝ}
    (hlocal : HasDimensionOneLocalProductBound S K)
    (hD : 2 ≤ D) (hσ : 0 < σ) (hs : 2 ≤ s) (hM : M ≤ s)
    (hKpos : 0 < K) (hC145 : 0 ≤ C145)
    (hprop : ∀ (sign : ErrorSign) (t : ℝ), M ≤ t →
      proposition131iiLowerProfile C t ≤ H.T sign t)
    (hsourceLarge : Real.exp 1 * suzukiSourceL (D : ℝ) K ≤ s - 2)
    (hscalar :
      Real.exp
          (suzukiSourceL (D : ℝ) K +
            (s - 2) *
              (1 + Real.log (suzukiSourceL (D : ℝ) K) - Real.log (s - 2))) ≤
        C145 *
          (claim14_5VProduct S (D : ℝ) *
            (Real.exp (Real.sqrt K) / (Real.log (D : ℝ) * σ)) *
            ((1 + s ^ d / Real.log (D : ℝ)) ^ s * s *
              proposition131iiLowerProfile C s) *
            (Real.log (D : ℝ)) ^ (-Δ))) :
    suzukiActualT S N D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
      C145 * claim14_5Scale S H N (D : ℝ) d Δ σ K s := by
  let z : ℕ := ⌈(D : ℝ) ^ (1 / s)⌉₊
  let LD : ℝ := suzukiSourceL (D : ℝ) K
  let Lz : ℝ := suzukiSourceL (z : ℝ) K
  have hD1 : 1 < D := by omega
  have hLzle : Lz ≤ LD := by
    simpa [z, Lz, LD] using
      suzukiSourceL_natCeil_rpow_le (D := D) (s := s) (K := K) hD hs
  have hLz0 : 0 < Lz := by
    have hz2 : 2 ≤ z := by
      have hp : (1 : ℝ) < (D : ℝ) ^ (1 / s) :=
        Real.one_lt_rpow (by exact_mod_cast hD1)
          (one_div_pos.mpr (by linarith))
      have hz1nat : 1 < z := by
        dsimp [z]
        apply (Nat.lt_ceil).mpr
        simpa using hp
      omega
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogz : Real.log 2 ≤ Real.log (z : ℝ) := by
      exact Real.strictMonoOn_log.monotoneOn (by norm_num)
        (show (0 : ℝ) < (z : ℝ) by positivity) (by exact_mod_cast hz2)
    have hfirst : 0 ≤ Real.log (Real.log (z : ℝ) / Real.log 2) := by
      apply Real.log_nonneg
      exact (le_div_iff₀ hlog2).2 (by simpa using hlogz)
    have hsecond : 0 < Real.log (1 + K / Real.log 2) := by
      apply Real.log_pos
      have : 0 < K / Real.log 2 := div_pos hKpos hlog2
      linarith
    dsimp [Lz, suzukiSourceL]
    linarith
  have hlargeZ : Real.exp 1 * Lz ≤ s - 2 :=
    (mul_le_mul_of_nonneg_left hLzle (Real.exp_pos 1).le).trans hsourceLarge
  have htail := suzukiLemma14_3_natCeil_uniform_explicit
    (S := S) (N := N) (D := D) (z := z) (s := s) (K := K)
    hlocal hD1 hs rfl
  have hlog := floorTail_le_claim145_logExponent hLz0 hlargeZ htail
  have hlogmono :
      Real.exp
          (Lz + (s - 2) * (1 + Real.log Lz - Real.log (s - 2))) ≤
        Real.exp
          (LD + (s - 2) * (1 + Real.log LD - Real.log (s - 2))) := by
    apply Real.exp_le_exp.mpr
    have hLD0 : 0 < LD := hLz0.trans_le hLzle
    have hlogs : Real.log Lz ≤ Real.log LD :=
      Real.strictMonoOn_log.monotoneOn hLz0 hLD0 hLzle
    have hsnonneg : 0 ≤ s - 2 := sub_nonneg.mpr hs
    nlinarith [mul_le_mul_of_nonneg_left hlogs hsnonneg]
  have hlower := claim14_5Scale_lower_of_proposition131ii
    S H (N := N) (D := (D : ℝ)) (d := d) (Δ := Δ) (σ := σ)
      (K := K) (C := C) (M := M) (s := s)
      (by exact_mod_cast hD1) hσ (by linarith) hM hprop
  change suzukiActualT S N D z ≤ _
  exact hlog.trans (hlogmono.trans (hscalar.trans
    (mul_le_mul_of_nonneg_left hlower hC145)))

set_option maxHeartbeats 1200000 in
theorem claim14_5VProduct_lower_of_localProduct
    {S : BoundingSieve} {D K : ℝ} (hD : 2 ≤ D)
    (hlocal : HasDimensionOneLocalProductBound S K) :
    1 ≤ claim14_5VProduct S D *
      ((Real.log D / Real.log 2) * (1 + K / Real.log 2)) := by
  have hraw := hlocal 2 D (by norm_num) hD
  have hsets :
      S.prodPrimes.primeFactors.filter
          (fun p : ℕ => (2 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < D) =
        S.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < D) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hp, _hp2, hpD⟩
      exact ⟨hp, hpD⟩
    · rintro ⟨hp, hpD⟩
      have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
      exact ⟨hp, by exact_mod_cast hpprime.two_le, hpD⟩
  have hrewrite : suzukiLocalRatio S 2 D =
      (claim14_5VProduct S D)⁻¹ := by
    unfold suzukiLocalRatio claim14_5VProduct
    rw [hsets, Finset.prod_inv_distrib]
  have hraw' : (claim14_5VProduct S D)⁻¹ ≤
      (Real.log D / Real.log 2) * (1 + K / Real.log 2) := by
    rw [← hrewrite]
    exact hlocal 2 D (by norm_num) hD
  have hVpos : 0 < claim14_5VProduct S D := by
    unfold claim14_5VProduct
    apply Finset.prod_pos
    intro p hp
    have hpS : p ∈ S.prodPrimes.primeFactors := (Finset.mem_filter.mp hp).1
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hpS
    have hpdiv : p ∣ S.prodPrimes := (Nat.mem_primeFactors.mp hpS).2.1
    exact sub_pos.mpr (S.nu_lt_one_of_prime p hpprime hpdiv)
  have hmul := mul_le_mul_of_nonneg_left hraw' hVpos.le
  rw [mul_inv_cancel₀ (ne_of_gt hVpos)] at hmul
  simpa [mul_assoc] using hmul

set_option maxHeartbeats 1200000 in
theorem claim145_caseB_scalar_exponent_comparison
    {x q L s b C Q : ℝ}
    (hx : 0 < x) (_hq : 0 < q) (hL : 1 ≤ L) (hs : 4 ≤ s)
    (hQ : 0 < Q) (hqlog : q = Real.log x)
    (habsorb : L + 2 * Real.log s + 3 * q + |Real.log Q| ≤ s)
    (hgap : Real.log L + Real.log (Real.log (3 * s)) + C + 2 + Real.log 2 ≤
      Real.log b) :
    Real.exp
        (L + (s - 2) * (1 + Real.log L - Real.log (s - 2))) ≤
      Q / x ^ 3 *
        Real.exp (s * Real.log b - s * Real.log s -
          s * Real.log (Real.log (3 * s)) - C * s) := by
  have hs0 : 0 < s := by linarith
  have hsHalf : s / 2 ≤ s - 2 := by linarith
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg hL
  have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have hlogHalf : Real.log s - Real.log 2 ≤ Real.log (s - 2) := by
    rw [← Real.log_div (ne_of_gt hs0) (by norm_num : (2 : ℝ) ≠ 0)]
    exact Real.log_le_log (by positivity) hsHalf
  have hleft :
      L + (s - 2) * (1 + Real.log L - Real.log (s - 2)) ≤
        L + s * (1 + Real.log L - Real.log s + Real.log 2) +
          2 * Real.log s := by
    have hmul := mul_le_mul_of_nonneg_left
      (sub_le_sub_left hlogHalf (1 + Real.log L))
      (sub_nonneg.mpr (by linarith : 2 ≤ s))
    nlinarith
  have hmain :
      L + s * (1 + Real.log L - Real.log s + Real.log 2) +
          2 * Real.log s + 3 * q - Real.log Q ≤
        s * Real.log b - s * Real.log s -
          s * Real.log (Real.log (3 * s)) - C * s := by
    have hgap' := mul_le_mul_of_nonneg_left hgap (show 0 ≤ s by linarith)
    have hlogQ : -Real.log Q ≤ |Real.log Q| := neg_le_abs _
    nlinarith
  have hexp :
      Real.exp
          (L + (s - 2) * (1 + Real.log L - Real.log (s - 2))) ≤
        Real.exp
          (s * Real.log b - s * Real.log s -
            s * Real.log (Real.log (3 * s)) - C * s - 3 * q + Real.log Q) := by
    apply Real.exp_le_exp.mpr
    linarith
  calc
    _ ≤ Real.exp (s * Real.log b - s * Real.log s -
          s * Real.log (Real.log (3 * s)) - C * s - 3 * q + Real.log Q) := hexp
    _ = Q / x ^ 3 *
        Real.exp (s * Real.log b - s * Real.log s -
          s * Real.log (Real.log (3 * s)) - C * s) := by
      rw [Real.exp_add, Real.exp_log hQ]
      rw [show s * Real.log b - s * Real.log s -
          s * Real.log (Real.log (3 * s)) - C * s - 3 * q =
          -3 * q + (s * Real.log b - s * Real.log s -
            s * Real.log (Real.log (3 * s)) - C * s) by ring]
      rw [Real.exp_add, hqlog]
      rw [show -3 * Real.log x = -Real.log x + (-Real.log x + -Real.log x) by ring,
        Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log hx]
      field_simp

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma1028CommonMajorant
section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval

namespace Section10Lemma1028

set_option maxHeartbeats 800000 in
structure Proposition1020Xi (ξ : ℝ → ℝ) : Prop where
  continuous : Continuous ξ
  positive : ∀ s, 1 < s → 0 < ξ s
  equation : ∀ s, 1 < s → Real.exp (ξ s) - 1 = s * ξ s
  differentiableAt : ∀ s, 1 < s → DifferentiableAt ℝ ξ s
  etaSlopeLower : ∀ s, 1 < s → (1 / 2 : ℝ) < s - (s - 1) / ξ s

set_option maxHeartbeats 800000 in
theorem Proposition1020Xi.hasDerivAt
    {ξ : ℝ → ℝ} (hξ : Proposition1020Xi ξ) {s : ℝ} (hs : 1 < s) :
    HasDerivAt ξ (1 / (s - (s - 1) / ξ s)) s := by
  have hpos : 0 < ξ s := hξ.positive s hs
  have hne : ξ s ≠ 0 := ne_of_gt hpos
  have hqpos : 0 < s - (s - 1) / ξ s :=
    lt_trans (by norm_num : (0 : ℝ) < 1 / 2) (hξ.etaSlopeLower s hs)
  have hqne : s - (s - 1) / ξ s ≠ 0 := ne_of_gt hqpos
  have hd : HasDerivAt ξ (deriv ξ s) s := (hξ.differentiableAt s hs).hasDerivAt
  have heq :
      (fun u : ℝ => Real.exp (ξ u) - 1) =ᶠ[𝓝 s]
        (fun u : ℝ => u * ξ u) := by
    filter_upwards [Ioi_mem_nhds hs] with u hu
    exact hξ.equation u hu
  have hleft : HasDerivAt (fun u : ℝ => Real.exp (ξ u) - 1)
      (Real.exp (ξ s) * deriv ξ s) s :=
    hd.exp.sub_const 1
  have hright : HasDerivAt (fun u : ℝ => u * ξ u)
      (ξ s + s * deriv ξ s) s := by
    simpa only [Pi.mul_def, id_eq, one_mul] using
      (hasDerivAt_id s).mul hd
  have hderivEq : Real.exp (ξ s) * deriv ξ s = ξ s + s * deriv ξ s := by
    exact hleft.unique (hright.congr_of_eventuallyEq heq)
  have hsourceEq := hξ.equation s hs
  have hexp : Real.exp (ξ s) = s * ξ s + 1 := by linarith
  have hmul : (deriv ξ s) * (s * ξ s - (s - 1)) = ξ s := by
    rw [hexp] at hderivEq
    linear_combination hderivEq
  have hdenEq : s * ξ s - (s - 1) = ξ s * (s - (s - 1) / ξ s) := by
    field_simp [hne]
  have hdenNe : s * ξ s - (s - 1) ≠ 0 := by
    rw [hdenEq]
    exact mul_ne_zero hne hqne
  have hdform : deriv ξ s = ξ s / (s * ξ s - (s - 1)) := by
    apply (eq_div_iff hdenNe).2
    simpa only [mul_comm] using hmul
  apply hd.congr_deriv
  rw [hdform]
  field_simp [hne, hqne, hdenNe]

set_option maxHeartbeats 800000 in
theorem Proposition1020Xi.deriv_pos
    {ξ : ℝ → ℝ} (hξ : Proposition1020Xi ξ) {s : ℝ} (hs : 1 < s) :
    0 < deriv ξ s := by
  rw [(hξ.hasDerivAt hs).deriv]
  exact one_div_pos.mpr
    (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) (hξ.etaSlopeLower s hs))

set_option maxHeartbeats 800000 in
theorem proposition1020_secant_nonneg
    {ξ : ℝ → ℝ} (hξ : Proposition1020Xi ξ) {t s : ℝ}
    (ht : 2 ≤ t) (hts : t ≤ s) :
    0 ≤ ξ s - ξ t := by
  rcases hts.eq_or_lt with rfl | hlt
  · simp
  · obtain ⟨c, hc, hcderiv⟩ := exists_hasDerivAt_eq_slope
      ξ (deriv ξ) hlt hξ.continuous.continuousOn
      (fun u hu => (hξ.differentiableAt u (by linarith [hu.1, ht])).hasDerivAt)
    have hcPos : 0 < deriv ξ c := hξ.deriv_pos (by linarith [hc.1, ht])
    rw [hcderiv] at hcPos
    exact ((div_pos_iff_of_pos_right (sub_pos.mpr hlt)).mp hcPos).le

set_option maxHeartbeats 800000 in
noncomputable def xiPhase (ξ : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t in (1 : ℝ)..s, ξ t

set_option maxHeartbeats 800000 in
theorem xiPhase_hasDerivAt
    {ξ : ℝ → ℝ} (hξ : Proposition1020Xi ξ) (s : ℝ) :
    HasDerivAt (xiPhase ξ) (ξ s) s := by
  exact (hξ.continuous.integral_hasStrictDerivAt 1 s).hasDerivAt

set_option maxHeartbeats 800000 in
noncomputable def logEnvelopeMinus
    (R ξ : ℝ → ℝ) (c : ℝ) (s : ℝ) : ℝ :=
  Real.log (R s) + xiPhase ξ s - c * s

set_option maxHeartbeats 800000 in
theorem lemma1028_logEnvelopeMinus_hasDerivAt
    {R ξ : ℝ → ℝ} (hξ : Proposition1020Xi ξ) {c s : ℝ}
    (hs : 0 < s) (hR : 0 < R s)
    (hDDE : HasDerivAt R (-(2 * R s + R (s - 1)) / s) s) :
    HasDerivAt (logEnvelopeMinus R ξ c)
      (-R (s - 1) / (s * R s) + ξ s - c - 2 / s) s := by
  have hlog := hDDE.log (ne_of_gt hR)
  have hphase := xiPhase_hasDerivAt hξ s
  have hlin : HasDerivAt (fun u : ℝ => c * u) c s :=
    by simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul c
  have hsum := hlog.add hphase |>.sub hlin
  have hcoeff :
      (-(2 * R s + R (s - 1)) / s) / R s + ξ s - c =
        -R (s - 1) / (s * R s) + ξ s - c - 2 / s := by
    field_simp [ne_of_gt hs, ne_of_gt hR]
    ring
  exact hsum.congr_deriv hcoeff

end Section10Lemma1028

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiCanonicalXiConstruction
section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval

namespace Section10CanonicalXi

set_option maxHeartbeats 800000 in
noncomputable def eta (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, Real.exp (t * x)

set_option maxHeartbeats 800000 in
lemma eta_eq_div {x : ℝ} (hx : x ≠ 0) : eta x = (Real.exp x - 1) / x := by
  rw [eta]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => Real.exp (u * x) / x) (Real.exp (t * x)) t := by
    intro t _
    have h := ((hasDerivAt_id t).mul_const x).exp.div_const x
    have h' : HasDerivAt (fun u : ℝ => Real.exp (u * x) / x)
        (Real.exp (t * x) * x / x) t := by
      simpa only [id_eq, one_mul] using h
    apply h'.congr_deriv
    field_simp [hx]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 1)]
  norm_num only [one_mul, zero_mul, Real.exp_zero]
  field_simp [hx]

set_option maxHeartbeats 800000 in
@[simp] lemma eta_zero : eta 0 = 1 := by
  simp [eta, intervalIntegral.integral_const]

set_option maxHeartbeats 800000 in
lemma eta_continuous : Continuous eta := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst x
    rw [continuousAt_iff_punctured_nhds, eta_zero]
    have h := (Real.hasDerivAt_exp 0).tendsto_slope_zero
    have ht : Tendsto eta (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
      apply tendsto_congr' _ |>.mpr
        (show Tendsto (fun y : ℝ => y⁻¹ * (Real.exp y - 1)) (𝓝[≠] 0) (𝓝 1) by
          simpa only [zero_add, Real.exp_zero, inv_smul_eq_iff₀, smul_eq_mul] using h)
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [eta_eq_div hy]
      simp only [div_eq_mul_inv, mul_comm]
    exact ht
  · have hevent : eta =ᶠ[𝓝 x] (fun y : ℝ => (Real.exp y - 1) / y) := by
      filter_upwards [eventually_ne_nhds hx] with y hy
      exact eta_eq_div hy
    exact ((Real.continuous_exp.sub continuous_const).continuousAt.div continuousAt_id hx).congr_of_eventuallyEq
      hevent

set_option maxHeartbeats 800000 in
lemma eta_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt eta (eta x - (eta x - 1) / x) x := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hevent : eta =ᶠ[𝓝 x] (fun y : ℝ => (Real.exp y - 1) / y) := by
    filter_upwards [eventually_ne_nhds hx0] with y hy
    exact eta_eq_div hy
  have hd := (Real.hasDerivAt_exp x).sub_const 1 |>.div (hasDerivAt_id x) hx0
  apply (hd.congr_of_eventuallyEq hevent).congr_deriv
  rw [eta_eq_div hx0]
  simp only [id_eq]
  field_simp [hx0]
  ring

set_option maxHeartbeats 800000 in
lemma eta_slope_gt_half {x : ℝ} (hx : 0 < x) :
    (1 / 2 : ℝ) < eta x - (eta x - 1) / x := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  let F : ℝ → ℝ := fun t => Real.exp (t * x) * (t * x - 1) / x ^ 2
  have hF : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt F (t * Real.exp (t * x)) t := by
    intro t _
    dsimp [F]
    have h := ((((hasDerivAt_id t).mul_const x).exp.mul
      (((hasDerivAt_id t).mul_const x).sub_const 1)).div_const (x ^ 2))
    have h' : HasDerivAt F
        ((Real.exp (t * x) * x * (t * x - 1) + Real.exp (t * x) * x) / x ^ 2) t := by
      simpa only [F, Pi.mul_apply, id_eq, one_mul] using h
    apply h'.congr_deriv
    field_simp [hx0]
    ring
  have hint : (∫ t in (0 : ℝ)..1, t * Real.exp (t * x)) =
      eta x - (eta x - 1) / x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((continuous_id.mul (Real.continuous_exp.comp
        (continuous_id.mul continuous_const))).intervalIntegrable 0 1)]
    rw [eta_eq_div hx0]
    dsimp [F]
    norm_num only [one_mul, zero_mul, Real.exp_zero]
    field_simp [hx0]
    ring
  rw [← hint]
  have hpos : 0 < ∫ t in (0 : ℝ)..1, t * (Real.exp (t * x) - 1) := by
    apply intervalIntegral.integral_pos (by norm_num)
    · fun_prop
    · intro t ht
      exact mul_nonneg ht.1.le
        (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg ht.1.le hx.le)))
    · refine ⟨1, by simp, ?_⟩
      simpa using Real.one_lt_exp_iff.mpr hx
  have hid : (∫ t in (0 : ℝ)..1, t) = (1 / 2 : ℝ) := by
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => t * t / 2) (f' := fun t : ℝ => t)
      (fun t _ => by
        have h := ((hasDerivAt_id t).mul (hasDerivAt_id t)).div_const 2
        simpa [Pi.mul_apply] using h)
      (continuous_id.intervalIntegrable 0 1)
    norm_num at hi ⊢ <;> exact hi
  rw [← hid]
  have hdecomp : (∫ t in (0 : ℝ)..1, t * Real.exp (t * x)) -
      (∫ t in (0 : ℝ)..1, t) =
      ∫ t in (0 : ℝ)..1, t * (Real.exp (t * x) - 1) := by
    have hi := intervalIntegral.integral_sub
      (f := fun t : ℝ => t * Real.exp (t * x)) (g := fun t : ℝ => t)
      ((continuous_id.mul (Real.continuous_exp.comp
        (continuous_id.mul continuous_const))).intervalIntegrable (μ := volume) 0 1)
      (continuous_id.intervalIntegrable (μ := volume) 0 1)
    rw [← hi]
    apply intervalIntegral.integral_congr
    intro t _
    ring
  linarith

set_option maxHeartbeats 800000 in
lemma eta_strictMonoOn : StrictMonoOn eta (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0) eta_continuous.continuousOn
  intro x hx
  rw [interior_Ici] at hx
  rw [(eta_hasDerivAt hx).deriv]
  linarith [eta_slope_gt_half hx]

set_option maxHeartbeats 800000 in
lemma eta_tendsto_atTop : Tendsto eta atTop atTop := by
  have hquot := Real.tendsto_exp_div_pow_atTop 1
  have hbase : Tendsto (fun x : ℝ => Real.exp x / x ^ 1 - 1) atTop atTop := by
    simpa only [sub_eq_add_neg] using
      (tendsto_atTop_add_const_right atTop (-1 : ℝ) hquot)
  apply tendsto_atTop_mono' atTop ?_ hbase
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : x ≠ 0 := by linarith
  rw [eta_eq_div hx0]
  have hxinv : 1 / x ≤ 1 := by
    rw [div_le_one (by linarith : 0 < x)]
    exact hx
  simp only [pow_one]
  calc
    Real.exp x / x - 1 ≤ Real.exp x / x - 1 / x := sub_le_sub_left hxinv _
    _ = (Real.exp x - 1) / x := by ring

set_option maxHeartbeats 800000 in
lemma eta_image_Ici : eta '' Ici (0 : ℝ) = Ici 1 := by
  apply Set.Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    simpa using eta_strictMonoOn.monotoneOn (by simp : (0 : ℝ) ∈ Ici 0) hx hx
  · intro y hy
    obtain ⟨b, hb⟩ : ∃ b : ℝ, 0 ≤ b ∧ y ≤ eta b := by
      have he := (tendsto_atTop.1 eta_tendsto_atTop y).and (eventually_ge_atTop (0 : ℝ))
      rcases he.exists with ⟨b, hby, hb0⟩
      exact ⟨b, hb0, hby⟩
    rcases hb with ⟨hb0, hby⟩
    have hy' : y ∈ Icc (eta 0) (eta b) := by simpa using ⟨hy, hby⟩
    rcases intermediate_value_Icc hb0 eta_continuous.continuousOn hy' with ⟨x, hx, hxy⟩
    exact ⟨x, hx.1, hxy⟩

set_option maxHeartbeats 800000 in
noncomputable def etaOrderIso : (Ici (0 : ℝ)) ≃o (Ici (1 : ℝ)) :=
  (eta_strictMonoOn.orderIso eta (Ici 0)).trans
    (OrderIso.setCongr (eta '' Ici (0 : ℝ)) (Ici 1) eta_image_Ici)

set_option maxHeartbeats 800000 in
noncomputable def xi (s : ℝ) : ℝ :=
  ((etaOrderIso.symm ⟨max s 1, le_max_right s 1⟩ : Ici (0 : ℝ)) : ℝ)

set_option maxHeartbeats 800000 in
lemma xi_continuous : Continuous xi := by
  exact continuous_subtype_val.comp
    (etaOrderIso.symm.continuous.comp
      ((continuous_id.max continuous_const).subtype_mk _))

set_option maxHeartbeats 800000 in
lemma eta_xi (s : ℝ) : eta (xi s) = max s 1 := by
  change (etaOrderIso (etaOrderIso.symm ⟨max s 1, le_max_right s 1⟩) : ℝ) = _
  rw [etaOrderIso.apply_symm_apply]

set_option maxHeartbeats 800000 in
lemma xi_pos {s : ℝ} (hs : 1 < s) : 0 < xi s := by
  have hmono := eta_strictMonoOn
  have hxi0 : 0 ≤ xi s := (etaOrderIso.symm ⟨max s 1, le_max_right s 1⟩).property
  refine lt_of_le_of_ne hxi0 ?_
  intro hzero
  have hxiz : xi s = 0 := hzero.symm
  have : eta (xi s) = 1 := by rw [hxiz, eta_zero]
  rw [eta_xi, max_eq_left hs.le] at this
  linarith

set_option maxHeartbeats 800000 in
lemma xi_equation {s : ℝ} (hs : 1 < s) :
    Real.exp (xi s) - 1 = s * xi s := by
  have hxp := xi_pos hs
  have h := eta_xi s
  rw [max_eq_left hs.le, eta_eq_div (ne_of_gt hxp)] at h
  field_simp [ne_of_gt hxp] at h
  linarith

set_option maxHeartbeats 800000 in
lemma xi_differentiableAt {s : ℝ} (hs : 1 < s) : DifferentiableAt ℝ xi s := by
  have hxp := xi_pos hs
  have hd := eta_hasDerivAt hxp
  apply (hd.of_local_left_inverse xi_continuous.continuousAt ?_ ?_).differentiableAt
  · linarith [eta_slope_gt_half hxp]
  · filter_upwards [Ioi_mem_nhds hs] with y hy
    rw [eta_xi, max_eq_left hy.le]

set_option maxHeartbeats 800000 in
lemma xi_etaSlopeLower {s : ℝ} (hs : 1 < s) :
    (1 / 2 : ℝ) < s - (s - 1) / xi s := by
  have hxp := xi_pos hs
  have heta : eta (xi s) = s := by rw [eta_xi, max_eq_left hs.le]
  have h := eta_slope_gt_half hxp
  rw [heta] at h
  exact h

set_option maxHeartbeats 800000 in
theorem canonicalXi_proposition1020 : Section10Lemma1028.Proposition1020Xi xi where
  continuous := xi_continuous
  positive := fun s hs => @xi_pos s hs
  equation := fun s hs => @xi_equation s hs
  differentiableAt := fun s hs => @xi_differentiableAt s hs
  etaSlopeLower := fun s hs => @xi_etaSlopeLower s hs

end Section10CanonicalXi

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiCanonicalXiQuantitativeDerivatives
section

open Set Filter Topology

namespace Section10CanonicalXi

set_option maxHeartbeats 800000 in
noncomputable def xiSlope (s : ℝ) : ℝ :=
  s - (s - 1) / xi s

set_option maxHeartbeats 800000 in
lemma xi_hasDerivAt {s : ℝ} (hs : 1 < s) :
    HasDerivAt xi (xiSlope s)⁻¹ s := by
  have hxp := xi_pos hs
  have hd := eta_hasDerivAt hxp
  have hi := hd.of_local_left_inverse xi_continuous.continuousAt
    (by linarith [eta_slope_gt_half hxp]) (by
      filter_upwards [Ioi_mem_nhds hs] with y hy
      rw [eta_xi, max_eq_left hy.le])
  apply hi.congr_deriv
  change (eta (xi s) - (eta (xi s) - 1) / xi s)⁻¹ =
    (xiSlope s)⁻¹
  rw [eta_xi, max_eq_left hs.le]
  rfl

set_option maxHeartbeats 800000 in
lemma xi_deriv {s : ℝ} (hs : 1 < s) :
    deriv xi s = (xiSlope s)⁻¹ :=
  (xi_hasDerivAt hs).deriv

set_option maxHeartbeats 800000 in
lemma xiSlope_pos {s : ℝ} (hs : 1 < s) : 0 < xiSlope s := by
  dsimp only [xiSlope]
  linarith [xi_etaSlopeLower hs]

set_option maxHeartbeats 800000 in
lemma xi_gt_one {s : ℝ} (hs : Real.exp 1 ≤ s) : 1 < xi s := by
  have hs1 : 1 < s := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by norm_num)) hs
  have hx0 : 0 ≤ xi s := (xi_pos hs1).le
  by_contra h
  have hx1 : xi s ≤ 1 := le_of_not_gt h
  have heta_le := eta_strictMonoOn.monotoneOn hx0 (by norm_num : (0 : ℝ) ≤ 1) hx1
  have heta_s : eta (xi s) = s := by rw [eta_xi, max_eq_left hs1.le]
  have heta_one : eta 1 = Real.exp 1 - 1 := by
    rw [eta_eq_div (by norm_num : (1 : ℝ) ≠ 0)]
    ring
  rw [heta_s, heta_one] at heta_le
  linarith

set_option maxHeartbeats 800000 in
lemma log_lt_xi {s : ℝ} (hs : Real.exp 1 ≤ s) : Real.log s < xi s := by
  have hspos : 0 < s := lt_of_lt_of_le (Real.exp_pos 1) hs
  have hs1 : 1 < s := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by norm_num)) hs
  have hx1 := xi_gt_one hs
  have heq := xi_equation hs1
  have hexp : s < Real.exp (xi s) := by nlinarith
  exact Real.exp_lt_exp.mp (by simpa only [Real.exp_log hspos] using hexp)

set_option maxHeartbeats 800000 in
private lemma one_lt_of_exp_two_le {s : ℝ} (hs : Real.exp 2 ≤ s) : 1 < s :=
  (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2)).trans_le hs

set_option maxHeartbeats 800000 in
lemma two_le_log {s : ℝ} (hs : Real.exp 2 ≤ s) : 2 ≤ Real.log s := by
  have hspos : 0 < s := lt_of_lt_of_le (Real.exp_pos 2) hs
  rw [← Real.exp_log hspos] at hs
  exact Real.exp_le_exp.mp hs

set_option maxHeartbeats 800000 in
lemma two_lt_xi {s : ℝ} (hs : Real.exp 2 ≤ s) : 2 < xi s := by
  have he21 : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
  exact lt_of_le_of_lt (two_le_log hs) (log_lt_xi (he21.trans hs))

set_option maxHeartbeats 800000 in
lemma xiSlope_eq {s : ℝ} (hs : 1 < s) :
    xiSlope s = (s * (xi s - 1) + 1) / xi s := by
  have hx0 : xi s ≠ 0 := ne_of_gt (xi_pos hs)
  dsimp only [xiSlope]
  field_simp [hx0]
  ring

set_option maxHeartbeats 800000 in
lemma xi_deriv_sub_reciprocal_eq {s : ℝ} (hs : 1 < s) :
    deriv xi s - 1 / s =
      (s - 1) / (s * (s * (xi s - 1) + 1)) := by
  have hs0 : s ≠ 0 := by linarith
  have hx0 : xi s ≠ 0 := ne_of_gt (xi_pos hs)
  have hB : s * (xi s - 1) + 1 ≠ 0 := by
    intro h
    have := xiSlope_pos hs
    rw [xiSlope_eq hs, h] at this
    simp at this
  rw [xi_deriv hs, xiSlope_eq hs]
  field_simp [hs0, hx0, hB]
  ring

set_option maxHeartbeats 800000 in
lemma xiSlope_ge_half {s : ℝ} (hs : Real.exp 2 ≤ s) : s / 2 ≤ xiSlope s := by
  have hspos : 0 < s := lt_of_lt_of_le (Real.exp_pos 2) hs
  have hs1 : 1 < s := one_lt_of_exp_two_le hs
  have hx2 : 2 < xi s := two_lt_xi hs
  rw [xiSlope_eq hs1]
  apply (le_div_iff₀ (by linarith : 0 < xi s)).2
  nlinarith

set_option maxHeartbeats 800000 in
lemma xi_deriv_le_two_div {s : ℝ} (hs : Real.exp 2 ≤ s) :
    deriv xi s ≤ 2 / s := by
  have hspos : 0 < s := lt_of_lt_of_le (Real.exp_pos 2) hs
  have hs1 : 1 < s := one_lt_of_exp_two_le hs
  rw [xi_deriv hs1]
  rw [inv_eq_one_div]
  apply (div_le_div_iff₀ (xiSlope_pos hs1) hspos).2
  nlinarith [xiSlope_ge_half hs]

end Section10CanonicalXi

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiProposition1023Phase
section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval

namespace Section10CanonicalXi

set_option maxHeartbeats 800000 in
private noncomputable def phaseThreshold : ℝ := Real.exp 2
set_option maxHeartbeats 800000 in
private noncomputable def phaseLogConstant : ℝ := xi phaseThreshold + 3
set_option maxHeartbeats 800000 in
private noncomputable def phaseConstant : ℝ :=
  xi phaseThreshold + Real.log phaseLogConstant

set_option maxHeartbeats 800000 in
lemma xi_monotone : Monotone xi := by
  intro a b hab
  change ((etaOrderIso.symm ⟨max a 1, le_max_right a 1⟩ : Ici (0 : ℝ)) : ℝ) ≤
    ((etaOrderIso.symm ⟨max b 1, le_max_right b 1⟩ : Ici (0 : ℝ)) : ℝ)
  exact etaOrderIso.symm.monotone (max_le_max hab le_rfl)

set_option maxHeartbeats 800000 in
lemma xi_sub_two_log_antitone :
    AntitoneOn (fun s : ℝ => xi s - 2 * Real.log s) (Ici phaseThreshold) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici phaseThreshold)
  · apply xi_continuous.continuousOn.sub
    intro s hs
    exact (Real.continuousAt_log (ne_of_gt (lt_of_lt_of_le (by
      dsimp [phaseThreshold]
      exact Real.exp_pos 2) hs))).const_mul 2 |>.continuousWithinAt
  · intro s hs
    rw [interior_Ici] at hs
    have hspos : 0 < s := lt_trans (by
      dsimp [phaseThreshold]
      exact Real.exp_pos 2) hs
    exact ((xi_hasDerivAt (lt_trans (by
      dsimp [phaseThreshold]
      exact Real.one_lt_exp_iff.mpr (by norm_num)) hs)).differentiableAt.sub
        ((Real.hasDerivAt_log (ne_of_gt hspos)).const_mul 2).differentiableAt).differentiableWithinAt
  · intro s hs
    rw [interior_Ici] at hs
    have hs' : phaseThreshold ≤ s := hs.le
    have hspos : 0 < s := lt_of_lt_of_le (by
      dsimp [phaseThreshold]
      exact Real.exp_pos 2) hs'
    have hs0 : s ≠ 0 := ne_of_gt hspos
    have hderiv : deriv (fun u : ℝ => xi u - 2 * Real.log u) s =
        deriv xi s - 2 / s := by
      have hd := ((xi_hasDerivAt (lt_trans (by
        dsimp [phaseThreshold]
        exact Real.one_lt_exp_iff.mpr (by norm_num)) hs)).sub
          ((Real.hasDerivAt_log hs0).const_mul 2)).deriv
      have hfun : (xi - fun u : ℝ => 2 * Real.log u) =
          (fun u : ℝ => xi u - 2 * Real.log u) := by
        funext u
        rfl
      have hd' : deriv (fun u : ℝ => xi u - 2 * Real.log u) s =
          (xiSlope s)⁻¹ - 2 * s⁻¹ := by
        rw [← hfun]
        exact hd
      rw [hd', ← xi_deriv (lt_trans (by
        dsimp [phaseThreshold]
        exact Real.one_lt_exp_iff.mpr (by norm_num)) hs)]
      field_simp [hs0]
    rw [hderiv]
    exact sub_nonpos.mpr (xi_deriv_le_two_div hs')

set_option maxHeartbeats 800000 in
lemma xi_le_two_log_add {s : ℝ} (hs : phaseThreshold ≤ s) :
    xi s ≤ xi phaseThreshold + 2 * Real.log s := by
  have h := xi_sub_two_log_antitone (show phaseThreshold ∈ Ici phaseThreshold by simp)
    (show s ∈ Ici phaseThreshold from hs) hs
  have hlogA : Real.log phaseThreshold = 2 := by
    dsimp [phaseThreshold]
    rw [Real.log_exp]
  simp only at h
  rw [hlogA] at h
  linarith

set_option maxHeartbeats 800000 in
lemma phaseLogConstant_gt_one : 1 < phaseLogConstant := by
  have hA1 : 1 < phaseThreshold := by
    dsimp [phaseThreshold]
    exact Real.one_lt_exp_iff.mpr (by norm_num)
  have hx : 0 < xi phaseThreshold := xi_pos hA1
  dsimp [phaseLogConstant]
  linarith

set_option maxHeartbeats 800000 in
lemma xi_le_coarse_phase {s : ℝ} (hs : phaseThreshold ≤ s) :
    xi s ≤ Real.log s + Real.log (Real.log (3 * s)) +
      Real.log phaseLogConstant := by
  have hspos : 0 < s := lt_of_lt_of_le (by
    dsimp [phaseThreshold]
    exact Real.exp_pos 2) hs
  have hs1 : 1 < s := lt_of_lt_of_le (by
    dsimp [phaseThreshold]
    exact Real.one_lt_exp_iff.mpr (by norm_num)) hs
  have hlogs : 2 ≤ Real.log s := by
    rw [← Real.exp_log hspos] at hs
    dsimp [phaseThreshold] at hs
    exact Real.exp_le_exp.mp hs
  have h3spos : 0 < 3 * s := mul_pos (by norm_num) hspos
  have hlogmono : Real.log s ≤ Real.log (3 * s) :=
    Real.strictMonoOn_log.monotoneOn hspos h3spos (by nlinarith)
  have hlog3s : 1 < Real.log (3 * s) := lt_of_lt_of_le (by norm_num) hlogs |>.trans_le hlogmono
  have hxA0 : 0 ≤ xi phaseThreshold := (xi_pos (by
    dsimp [phaseThreshold]
    exact Real.one_lt_exp_iff.mpr (by norm_num))).le
  have hinv : 1 / s ≤ 1 := (div_le_one hspos).2 (by linarith)
  have hxi := xi_le_two_log_add hs
  have hprod : xi phaseThreshold + 2 * Real.log s + 1 ≤
      phaseLogConstant * Real.log (3 * s) := by
    dsimp [phaseLogConstant]
    nlinarith [mul_nonneg hxA0 (sub_nonneg.mpr hlog3s.le)]
  have harg : xi s + 1 / s ≤ phaseLogConstant * Real.log (3 * s) := by
    linarith
  have hargpos : 0 < xi s + 1 / s := add_pos (xi_pos hs1) (by positivity)
  have hLpos : 0 < phaseLogConstant := lt_trans (by norm_num) phaseLogConstant_gt_one
  have hlogpos : 0 < Real.log (3 * s) := lt_trans (by norm_num) hlog3s
  have hlogarg : Real.log (xi s + 1 / s) ≤
      Real.log (phaseLogConstant * Real.log (3 * s)) :=
    Real.strictMonoOn_log.monotoneOn hargpos (mul_pos hLpos hlogpos) harg
  have heq : Real.exp (xi s) = s * (xi s + 1 / s) := by
    calc
      Real.exp (xi s) = s * xi s + 1 := by linarith [xi_equation hs1]
      _ = s * (xi s + 1 / s) := by field_simp [ne_of_gt hspos]
  have hlogeq := congrArg Real.log heq
  rw [Real.log_exp, Real.log_mul (ne_of_gt hspos) (ne_of_gt hargpos)] at hlogeq
  rw [Real.log_mul (ne_of_gt hLpos) (ne_of_gt hlogpos)] at hlogarg
  linarith

set_option maxHeartbeats 800000 in
lemma coarse_phase_uniform_on_Icc {s t : ℝ} (hs : phaseThreshold ≤ s)
    (ht : t ∈ Icc 1 s) :
    xi t ≤ Real.log s + Real.log (Real.log (3 * s)) + phaseConstant := by
  have hxA0 : 0 ≤ xi phaseThreshold := (xi_pos (by
    dsimp [phaseThreshold]
    exact Real.one_lt_exp_iff.mpr (by norm_num))).le
  have hbound := (xi_monotone ht.2).trans (xi_le_coarse_phase hs)
  dsimp [phaseConstant]
  linarith

end Section10CanonicalXi

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma1022DownwardCrossingCore
section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval

namespace Section10Lemma1022

open Section10CanonicalXi

set_option maxHeartbeats 800000 in
noncomputable def lowerPhase (b c s : ℝ) : ℝ :=
  (∫ t in b..s, xi (t / b)) + c * Real.log (s + Real.exp 1)

set_option maxHeartbeats 800000 in
lemma lowerPhase_continuousOn {s₀ b c : ℝ} (hs₀ : 0 ≤ s₀) :
    ContinuousOn (lowerPhase b c) (Ici s₀) := by
  have hxi : Continuous (fun t : ℝ => xi (t / b)) :=
    xi_continuous.comp (continuous_id.div_const b)
  have hprimitive : Continuous (fun s : ℝ => ∫ t in b..s, xi (t / b)) :=
    intervalIntegral.continuous_primitive
      (fun a d => hxi.intervalIntegrable a d) b
  have harg : Continuous (fun s : ℝ => s + Real.exp 1) :=
    continuous_id.add continuous_const
  intro s hs
  have hne : s + Real.exp 1 ≠ 0 := by
    have : 0 < s + Real.exp 1 := add_pos_of_nonneg_of_pos (hs₀.trans hs) (Real.exp_pos 1)
    exact ne_of_gt this
  exact hprimitive.continuousAt.add
    ((harg.continuousAt.log hne).const_mul c) |>.continuousWithinAt

set_option maxHeartbeats 800000 in
noncomputable def lowerWeighted (f : ℝ → ℝ) (b c s : ℝ) : ℝ :=
  f s * Real.exp (lowerPhase b c s)

set_option maxHeartbeats 800000 in
lemma lowerWeighted_continuousOn {f : ℝ → ℝ} {s₀ b c : ℝ}
    (hs₀ : 0 ≤ s₀) (hf : ContinuousOn f (Ici s₀)) :
    ContinuousOn (lowerWeighted f b c) (Ici s₀) := by
  exact hf.mul ((Real.continuous_exp.comp_continuousOn
    (lowerPhase_continuousOn hs₀)))

set_option maxHeartbeats 800000 in
lemma least_downward_crossing
    {g : ℝ → ℝ} {S L : ℝ}
    (hcont : ContinuousOn g (Ici (S - 1)))
    (hinit : ∀ t ∈ Icc (S - 1) S, L ≤ g t)
    (hboost : ∀ s, S ≤ s →
      (∀ t ∈ Icc (s - 1) s, L ≤ g t) → L < g s) :
    ∀ s, S ≤ s → L < g s := by
  intro x hx
  by_contra hnot
  have hxL : g x ≤ L := le_of_not_gt hnot
  have hGS : L < g S := hboost S le_rfl hinit
  have hcont_Icc (y : ℝ) : ContinuousOn g (Icc S y) :=
    hcont.mono (fun u hu => (sub_le_self S zero_le_one).trans hu.1)
  have hcross : ∃ z ∈ Icc S x, g z = L := by
    have himage := intermediate_value_Icc' hx (hcont_Icc x)
    have hLI : L ∈ Icc (g x) (g S) := ⟨hxL, hGS.le⟩
    rcases himage hLI with ⟨z, hz, hzeq⟩
    exact ⟨z, hz, hzeq⟩
  let B : Set ℝ := Icc S x ∩ g ⁻¹' {L}
  have hBne : B.Nonempty := by
    rcases hcross with ⟨z, hz, hzeq⟩
    exact ⟨z, hz, hzeq⟩
  have hBclosed : IsClosed B :=
    (hcont_Icc x).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hBcompact : IsCompact B :=
    isCompact_Icc.of_isClosed_subset hBclosed inter_subset_left
  obtain ⟨z, hzleast⟩ := hBcompact.exists_isLeast hBne
  have hzB := hzleast.1
  have hzS : S ≤ z := hzB.1.1
  have hzg : g z = L := hzB.2
  have hwindow : ∀ t ∈ Icc (z - 1) z, L ≤ g t := by
    intro t ht
    by_cases htS : t < S
    · exact hinit t ⟨by linarith [ht.1, hzS], le_of_lt htS⟩
    · have htS' : S ≤ t := le_of_not_gt htS
      by_cases htz : t = z
      · subst t
        exact hzg.ge
      · have htz' : t < z := lt_of_le_of_ne ht.2 htz
        by_contra htbad
        have htbad' : g t < L := lt_of_not_ge htbad
        have himage := intermediate_value_Icc' htS' (hcont_Icc t)
        have hLI : L ∈ Icc (g t) (g S) := ⟨htbad'.le, hGS.le⟩
        rcases himage hLI with ⟨y, hy, hyeq⟩
        have hyB : y ∈ B :=
          ⟨⟨hy.1, hy.2.trans (ht.2.trans hzB.1.2)⟩, hyeq⟩
        have hzy := hzleast.2 hyB
        linarith [hy.2]
  exact (not_lt_of_ge hzg.le) (hboost z hzS hwindow)

end Section10Lemma1022

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma1022CanonicalKernel
section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval

namespace Section10Lemma1022

open Section10CanonicalXi

set_option maxHeartbeats 800000 in
noncomputable def lowerKernel (b E c s : ℝ) : ℝ :=
  b / (s + E) *
    ∫ t in s - 1..s, Real.exp (lowerPhase b c s - lowerPhase b c t)

set_option maxHeartbeats 800000 in
def CanonicalKernelGrowth (b E : ℝ) : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧ ∀ᶠ s in atTop,
    0 < s + E ∧ 1 < lowerKernel b E c s

set_option maxHeartbeats 800000 in
lemma log_sub_log_ge_endpoint_slope {t s : ℝ}
    (ht : 0 < t + Real.exp 1) (hts : t ≤ s) :
    (s - t) / (s + Real.exp 1) ≤
      Real.log (s + Real.exp 1) - Real.log (t + Real.exp 1) := by
  have hs : 0 < s + Real.exp 1 := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos ht hs)
  rw [Real.log_div (ne_of_gt ht) (ne_of_gt hs)] at h
  have hratio :
      (t + Real.exp 1) / (s + Real.exp 1) - 1 =
        -((s - t) / (s + Real.exp 1)) := by
    field_simp [ne_of_gt hs]
    ring
  rw [hratio] at h
  linarith

set_option maxHeartbeats 800000 in
lemma integral_exp_endpoint (A s : ℝ) (hA : A ≠ 0) :
    (∫ t in s - 1..s, Real.exp (A * (s - t))) =
      (Real.exp A - 1) / A := by
  rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ => Real.exp (A * u)) s]
  have hderiv : ∀ u ∈ uIcc (s - s) (s - (s - 1)),
      HasDerivAt (fun v : ℝ => Real.exp (A * v) / A)
        (Real.exp (A * u)) u := by
    intro u _
    apply (((hasDerivAt_const u A).mul (hasDerivAt_id u)).exp.div_const A).congr_deriv
    simp only [Pi.mul_apply, id_eq, zero_mul, zero_add]
    field_simp [hA]
  have hint : IntervalIntegrable (fun u : ℝ => Real.exp (A * u)) volume
      (s - s) (s - (s - 1)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num
  field_simp [hA]

set_option maxHeartbeats 800000 in
lemma lowerPhase_increment_ge {c s t : ℝ}
    (hc : 0 ≤ c) (hs : Real.exp 1 + 2 ≤ s)
    (ht : t ∈ Icc (s - 1) s) :
    xi (s - 1) * (s - t) + c / (s + Real.exp 1) * (s - t) ≤
      lowerPhase 1 c s - lowerPhase 1 c t := by
  have htpos : 0 < t + Real.exp 1 := by
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    linarith [ht.1]
  have hlog := log_sub_log_ge_endpoint_slope htpos ht.2
  have hxiInt_t : IntervalIntegrable xi volume 1 t :=
    xi_continuous.intervalIntegrable 1 t
  have hxiInt_ts : IntervalIntegrable xi volume t s :=
    xi_continuous.intervalIntegrable t s
  have hadd := intervalIntegral.integral_add_adjacent_intervals hxiInt_t hxiInt_ts
  have hsplit :
      (∫ u in (1 : ℝ)..s, xi u) - (∫ u in (1 : ℝ)..t, xi u) =
        ∫ u in t..s, xi u := by linarith
  have hconstInt : IntervalIntegrable (fun _ : ℝ => xi (s - 1)) volume t s :=
    continuous_const.intervalIntegrable t s
  have hmono : (s - t) * xi (s - 1) ≤ ∫ u in t..s, xi u := by
    have hi := intervalIntegral.integral_mono_on ht.2 hconstInt hxiInt_ts (by
      intro u hu
      exact xi_monotone (le_trans ht.1 hu.1))
    simpa [intervalIntegral.integral_const, mul_comm] using hi
  simp only [lowerPhase, div_one]
  have hclog := mul_le_mul_of_nonneg_left hlog hc
  calc
    xi (s - 1) * (s - t) + c / (s + Real.exp 1) * (s - t)
        ≤ (∫ u in t..s, xi u) +
            c * (Real.log (s + Real.exp 1) - Real.log (t + Real.exp 1)) := by
              have hcoeff : c / (s + Real.exp 1) * (s - t) =
                  c * ((s - t) / (s + Real.exp 1)) := by ring
              rw [hcoeff]
              exact add_le_add (by simpa [mul_comm] using hmono) hclog
    _ = (∫ u in (1 : ℝ)..s, xi u) + c * Real.log (s + Real.exp 1) -
          ((∫ u in (1 : ℝ)..t, xi u) + c * Real.log (t + Real.exp 1)) := by
            rw [← hsplit]
            ring

set_option maxHeartbeats 800000 in
theorem canonicalKernelGrowth_one {E : ℝ} (hE : 1 ≤ E) :
    CanonicalKernelGrowth 1 E := by
  let c : ℝ := 4 * (E + 2)
  refine ⟨c, ?_, ?_⟩
  · dsimp [c]
    linarith
  filter_upwards [eventually_ge_atTop
      (max E (Real.exp 9 + Real.exp 1 + 2))] with s hs
  have hsE : E ≤ s := le_trans (le_max_left _ _) hs
  have hsbig : Real.exp 9 + Real.exp 1 + 2 ≤ s :=
    le_trans (le_max_right _ _) hs
  have hsbase : Real.exp 1 + 2 ≤ s := by
    have he9 : 0 < Real.exp 9 := Real.exp_pos 9
    linarith
  have hspos : 0 < s := by
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    linarith
  have hdenE : 0 < s + E := by linarith
  have hdene : 0 < s + Real.exp 1 := add_pos hspos (Real.exp_pos 1)
  have hcpos : 0 < c := by dsimp [c]; linarith
  let x : ℝ := xi (s - 1)
  let d : ℝ := c / (s + Real.exp 1)
  let A : ℝ := x + d
  have hsxm1 : Real.exp 9 ≤ s - 1 := by
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    linarith
  have hsxm1one : 1 < s - 1 := by
    have he9one : 1 < Real.exp 9 := Real.one_lt_exp_iff.mpr (by norm_num)
    linarith
  have hx9 : 9 < x := by
    dsimp [x]
    have hlog := log_lt_xi
      ((Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 9)).trans hsxm1)
    have hlog9 : 9 ≤ Real.log (s - 1) := by
      have hp : 0 < s - 1 := lt_of_lt_of_le (Real.exp_pos 9) hsxm1
      rw [← Real.exp_log hp] at hsxm1
      exact Real.exp_le_exp.mp hsxm1
    linarith
  have hdpos : 0 < d := by dsimp [d]; positivity
  have hApos : 0 < A := by dsimp [A]; linarith
  have hratioLower : (1 / 2 : ℝ) ≤ (s - 1) / (s + Real.exp 1) := by
    apply (le_div_iff₀ hdene).2
    linarith [hsbase]
  have hdsm1 : 2 * (E + 2) ≤ d * (s - 1) := by
    have hm := mul_le_mul_of_nonneg_left hratioLower hcpos.le
    have heq : c * ((s - 1) / (s + Real.exp 1)) = d * (s - 1) := by
      dsimp [d]
      field_simp [ne_of_gt hdene]
    rw [heq] at hm
    dsimp [c] at hm
    linarith
  have hratioUpper : (s + E - 1) / (s + Real.exp 1) ≤ 2 := by
    apply (div_le_iff₀ hdene).2
    linarith [hsE, Real.exp_pos 1]
  have hdterm : d * (s + E - 1) ≤ 2 * c := by
    have hm := mul_le_mul_of_nonneg_left hratioUpper hcpos.le
    have heq : c * ((s + E - 1) / (s + Real.exp 1)) = d * (s + E - 1) := by
      dsimp [d]
      field_simp [ne_of_gt hdene]
    rw [heq] at hm
    simpa [mul_comm] using hm
  let q : ℝ := d * (s - 1) - (E + 1)
  have hq : E + 3 ≤ q := by dsimp [q]; linarith
  have hqpos : 0 < q := by linarith
  have hxq : 9 * (E + 3) < x * q := by
    have h1 := mul_lt_mul_of_pos_right hx9 hqpos
    have h2 := mul_le_mul_of_nonneg_left hq (by norm_num : (0 : ℝ) ≤ 9)
    nlinarith
  have hmain : (s + E) * A < (1 + d) * (1 + (s - 1) * x) - 1 := by
    have hgap : d * (s + E - 1) < x * q := by
      have hcval : 2 * c = 8 * (E + 2) := by dsimp [c]; ring
      rw [hcval] at hdterm
      nlinarith
    dsimp [A, q] at hgap ⊢
    nlinarith
  have hxEq : Real.exp x - 1 = (s - 1) * x := by
    dsimp [x]
    exact xi_equation hsxm1one
  have hexpLower : (1 + d) * Real.exp x ≤ Real.exp A := by
    have h := Real.add_one_le_exp d
    have hm := mul_le_mul_of_nonneg_left h (Real.exp_pos x).le
    rw [mul_comm (Real.exp x), ← Real.exp_add] at hm
    simpa [A, add_comm] using hm
  have hnumerator : (s + E) * A < Real.exp A - 1 := by
    calc
      (s + E) * A < (1 + d) * (1 + (s - 1) * x) - 1 := hmain
      _ = (1 + d) * Real.exp x - 1 := by rw [← hxEq]; ring
      _ ≤ Real.exp A - 1 := by linarith
  have hquotient : s + E < (Real.exp A - 1) / A :=
    (lt_div_iff₀ hApos).2 (by simpa [mul_comm] using hnumerator)
  have hphaseInt :
      (Real.exp A - 1) / A ≤
        ∫ t in s - 1..s, Real.exp (lowerPhase 1 c s - lowerPhase 1 c t) := by
    rw [← integral_exp_endpoint A s (ne_of_gt hApos)]
    apply intervalIntegral.integral_mono_on (by linarith)
    · exact (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable _ _
    · have hpcont : ContinuousOn (lowerPhase 1 c) (Icc (s - 1) s) :=
        (lowerPhase_continuousOn (show 0 ≤ s - 1 by linarith)).mono
          (by intro t ht; exact ht.1)
      have hpcontU : ContinuousOn (lowerPhase 1 c) (uIcc (s - 1) s) := by
        simpa [uIcc_of_le (by linarith : s - 1 ≤ s)] using hpcont
      have hdiff : ContinuousOn
          (fun u : ℝ => lowerPhase 1 c s - lowerPhase 1 c u)
          (uIcc (s - 1) s) :=
        continuousOn_const.sub hpcontU
      have hccomp : ContinuousOn
          (fun u : ℝ => Real.exp (lowerPhase 1 c s - lowerPhase 1 c u))
          (uIcc (s - 1) s) := by
        change ContinuousOn
          (Real.exp ∘ fun u : ℝ => lowerPhase 1 c s - lowerPhase 1 c u)
          (uIcc (s - 1) s)
        exact Real.continuous_exp.comp_continuousOn hdiff
      exact hccomp.intervalIntegrable
    · intro t ht
      apply Real.exp_le_exp.mpr
      have hinc := lowerPhase_increment_ge hcpos.le hsbase ht
      simpa [A, x, d, add_mul] using hinc
  have hintgt : s + E <
      ∫ t in s - 1..s, Real.exp (lowerPhase 1 c s - lowerPhase 1 c t) :=
    lt_of_lt_of_le hquotient hphaseInt
  refine ⟨hdenE, ?_⟩
  rw [lowerKernel]
  norm_num only [one_div]
  simpa [div_eq_inv_mul] using (one_lt_div hdenE).2 hintgt

end Section10Lemma1022

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma1022LowerBarrier
section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval

namespace Section10Lemma1022

open Section10CanonicalXi

set_option maxHeartbeats 800000 in
lemma weighted_strict_growth
    {b E c s L : ℝ} {f : ℝ → ℝ}
    (hb : 0 < b) (hden : 0 < s + E)
    (hs : 0 ≤ s - 1)
    (hfcont : ContinuousOn f (Icc (s - 1) s))
    (hlocal : (s + E) * f s ≥ b * ∫ t in s - 1..s, f t)
    (hkernel : 1 < lowerKernel b E c s)
    (hfloor : ∀ t ∈ Icc (s - 1) s, L ≤ lowerWeighted f b c t)
    (hL : 0 < L) :
    L < lowerWeighted f b c s := by
  have hphasecont : ContinuousOn (lowerPhase b c) (Icc (s - 1) s) :=
    (lowerPhase_continuousOn hs).mono (by intro t ht; exact ht.1)
  have hintegrableF : IntervalIntegrable f volume (s - 1) s :=
    by
      rw [← uIcc_of_le (by linarith : s - 1 ≤ s)] at hfcont
      exact hfcont.intervalIntegrable
  have hminor : ∀ t ∈ Icc (s - 1) s,
      L * Real.exp (-lowerPhase b c t) ≤ f t := by
    intro t ht
    have hmul := mul_le_mul_of_nonneg_right (hfloor t ht)
      (Real.exp_pos (-lowerPhase b c t)).le
    simpa [lowerWeighted, mul_assoc, ← Real.exp_add] using hmul
  have hminorCont : ContinuousOn
      (fun t : ℝ => L * Real.exp (-lowerPhase b c t)) (Icc (s - 1) s) :=
    (continuousOn_const.mul
      (Real.continuous_exp.comp_continuousOn hphasecont.neg))
  have hminorIntegrable : IntervalIntegrable
      (fun t : ℝ => L * Real.exp (-lowerPhase b c t)) volume (s - 1) s := by
    rw [← uIcc_of_le (by linarith : s - 1 ≤ s)] at hminorCont
    exact hminorCont.intervalIntegrable
  have hminorInt := intervalIntegral.integral_mono_on (by linarith)
    hminorIntegrable hintegrableF hminor
  have hdiv : b * (∫ t in s - 1..s, f t) / (s + E) ≤ f s := by
    apply (div_le_iff₀ hden).2
    linarith
  have hweighted : lowerKernel b E c s * L ≤ lowerWeighted f b c s := by
    rw [lowerKernel, lowerWeighted]
    have hexpPos : 0 < Real.exp (lowerPhase b c s) := Real.exp_pos _
    have hfactor :
        (∫ t in s - 1..s, Real.exp (lowerPhase b c s - lowerPhase b c t)) =
          Real.exp (lowerPhase b c s) *
            ∫ t in s - 1..s, Real.exp (-lowerPhase b c t) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      rw [← Real.exp_add]
      ring_nf
    rw [hfactor]
    calc
      (b / (s + E) *
          (Real.exp (lowerPhase b c s) *
            ∫ t in s - 1..s, Real.exp (-lowerPhase b c t))) * L
          = (b * (∫ t in s - 1..s,
              L * Real.exp (-lowerPhase b c t)) / (s + E)) *
              Real.exp (lowerPhase b c s) := by
                rw [intervalIntegral.integral_const_mul]
                ring
      _ ≤ (b * (∫ t in s - 1..s, f t) / (s + E)) *
              Real.exp (lowerPhase b c s) := by
                exact mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hminorInt hb.le)
                    hden.le) hexpPos.le
      _ ≤ f s * Real.exp (lowerPhase b c s) :=
        mul_le_mul_of_nonneg_right hdiv hexpPos.le
  nlinarith [mul_lt_mul_of_pos_right hkernel hL]

set_option maxHeartbeats 800000 in
theorem lemma10_22_lower_barrier_eventually_of_kernel
    {b E s₀ : ℝ} {f : ℝ → ℝ}
    (hb : 0 < b) (_hE : 1 ≤ E)
    (hcanonical : CanonicalKernelGrowth b E) (hs₀ : 0 ≤ s₀)
    (hcont : ContinuousOn f (Ici s₀))
    (hpos : ∀ s, s₀ ≤ s → 0 < f s)
    (hlocal : ∀ᶠ s in atTop,
      (s + E) * f s ≥ b * ∫ t in s - 1..s, f t) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ᶠ s in atTop,
      Real.exp (-(∫ t in b..s, xi (t / b)) -
        c * Real.log (s + Real.exp 1)) < f s := by
  rcases hcanonical with ⟨c, hc, hk⟩
  have hfuture : ∀ᶠ s in atTop,
      (s + E) * f s ≥ b * ∫ t in s - 1..s, f t ∧
      (0 < s + E ∧ 1 < lowerKernel b E c s) := hlocal.and hk
  rcases (eventually_atTop.1 hfuture) with ⟨S₁, hS₁⟩
  let S : ℝ := max S₁ (max (s₀ + 1) 1)
  have hSfuture : ∀ s, S ≤ s →
      (s + E) * f s ≥ b * ∫ t in s - 1..s, f t ∧
      (0 < s + E ∧ 1 < lowerKernel b E c s) := by
    intro s hs
    exact hS₁ s (le_trans (le_max_left _ _) hs)
  have hSbig : max (s₀ + 1) 1 ≤ S := le_max_right _ _
  have hSm1 : s₀ ≤ S - 1 := by
    linarith [le_trans (le_max_left (s₀ + 1) 1) hSbig]
  let g : ℝ → ℝ := lowerWeighted f b c
  have hgcont : ContinuousOn g (Ici (S - 1)) := by
    exact (lowerWeighted_continuousOn hs₀ hcont).mono
      (by intro t ht; exact hSm1.trans ht)
  obtain ⟨u, hu, humin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by linarith : S - 1 ≤ S))
    (hgcont.mono (by intro t ht; exact ht.1))
  let L : ℝ := g u
  have hLpos : 0 < L := by
    dsimp only [L, g, lowerWeighted]
    exact mul_pos (hpos u (hSm1.trans hu.1)) (Real.exp_pos _)
  have hinit : ∀ t ∈ Icc (S - 1) S, L ≤ g t := by
    intro t ht
    exact humin ht
  have hboost : ∀ s, S ≤ s →
      (∀ t ∈ Icc (s - 1) s, L ≤ g t) → L < g s := by
    intro s hs hfloor
    have hsdata := hSfuture s hs
    have hs₀' : s₀ ≤ s - 1 := by linarith
    have hsnonneg : 0 ≤ s - 1 := hs₀.trans hs₀'
    exact weighted_strict_growth hb hsdata.2.1 hsnonneg
      (hcont.mono (by intro t ht; exact hs₀'.trans ht.1)) hsdata.1 hsdata.2.2
      hfloor hLpos
  have htail : ∀ s, S ≤ s → L < g s :=
    least_downward_crossing hgcont hinit hboost
  let d : ℝ := max 0 (-Real.log L / Real.log (S + Real.exp 1))
  refine ⟨c + d, by dsimp [d]; linarith [le_max_left 0 (-Real.log L / Real.log (S + Real.exp 1))], ?_⟩
  filter_upwards [eventually_ge_atTop S] with s hs
  have hlogpos : 0 < Real.log (s + Real.exp 1) := Real.log_pos (by
    have : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
    linarith [le_trans (le_max_right (s₀ + 1) 1) hSbig])
  have hdnonneg : 0 ≤ d := le_max_left _ _
  have hbar := htail s hs
  dsimp only [g, lowerWeighted, lowerPhase] at hbar
  have hLlog : -d * Real.log (s + Real.exp 1) ≤ Real.log L := by
    have hSlog : 0 < Real.log (S + Real.exp 1) := Real.log_pos (by
      have : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
      linarith [le_trans (le_max_right (s₀ + 1) 1) hSbig])
    have hlogs : Real.log (S + Real.exp 1) ≤ Real.log (s + Real.exp 1) :=
      Real.strictMonoOn_log.monotoneOn
        (by
          have hSone : 1 ≤ S := le_trans (le_max_right (s₀ + 1) 1) hSbig
          show 0 < S + Real.exp 1
          linarith [Real.exp_pos (1 : ℝ)])
        (by
          have hSone : 1 ≤ S := le_trans (le_max_right (s₀ + 1) 1) hSbig
          show 0 < s + Real.exp 1
          linarith [Real.exp_pos (1 : ℝ)])
        (by linarith)
    dsimp only [d]
    have hd : -Real.log L / Real.log (S + Real.exp 1) ≤ d := le_max_right _ _
    have hd' : -Real.log L ≤ d * Real.log (S + Real.exp 1) :=
      (div_le_iff₀ hSlog).mp hd
    have hmul := mul_le_mul_of_nonneg_left hlogs hdnonneg
    linarith
  have hrewrite :
      Real.exp (-(∫ t in b..s, xi (t / b)) - (c + d) * Real.log (s + Real.exp 1)) ≤
      L * Real.exp (-(∫ t in b..s, xi (t / b)) - c * Real.log (s + Real.exp 1)) := by
    rw [← Real.exp_log hLpos]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have hfromWeighted :
      L * Real.exp (-(∫ t in b..s, xi (t / b)) - c * Real.log (s + Real.exp 1)) < f s := by
    have hepos := Real.exp_pos ((∫ t in b..s, xi (t / b)) + c * Real.log (s + Real.exp 1))
    have hmul :
        (L * Real.exp (-(∫ t in b..s, xi (t / b)) -
          c * Real.log (s + Real.exp 1))) *
            Real.exp ((∫ t in b..s, xi (t / b)) +
              c * Real.log (s + Real.exp 1)) <
          f s * Real.exp ((∫ t in b..s, xi (t / b)) +
            c * Real.log (s + Real.exp 1)) := by
      have hcancel :
          (L * Real.exp (-(∫ t in b..s, xi (t / b)) -
            c * Real.log (s + Real.exp 1))) *
              Real.exp ((∫ t in b..s, xi (t / b)) +
                c * Real.log (s + Real.exp 1)) = L := by
        let phase : ℝ := (∫ t in b..s, xi (t / b)) +
          c * Real.log (s + Real.exp 1)
        have hneg : -(∫ t in b..s, xi (t / b)) -
            c * Real.log (s + Real.exp 1) = -phase := by
          dsimp [phase]
          ring
        rw [hneg]
        change (L * Real.exp (-phase)) * Real.exp phase = L
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      rw [hcancel]
      exact hbar
    exact lt_of_mul_lt_mul_right hmul hepos.le
  exact lt_of_le_of_lt hrewrite hfromWeighted

set_option maxHeartbeats 800000 in
theorem lemma10_22_lower_barrier_one
    {E s₀ : ℝ} {f : ℝ → ℝ}
    (hE : 1 ≤ E) (hs₀ : 0 ≤ s₀)
    (hcont : ContinuousOn f (Ici s₀))
    (hpos : ∀ s, s₀ ≤ s → 0 < f s)
    (hlocal : ∀ᶠ s in atTop,
      (s + E) * f s ≥ ∫ t in s - 1..s, f t) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ᶠ s in atTop,
      Real.exp (-(∫ t in (1 : ℝ)..s, xi t) -
        c * Real.log (s + Real.exp 1)) < f s := by
  simpa using lemma10_22_lower_barrier_eventually_of_kernel
    (b := (1 : ℝ)) (E := E) (s₀ := s₀) (f := f)
    (by norm_num) hE (canonicalKernelGrowth_one hE) hs₀ hcont hpos (by simpa using hlocal)

end Section10Lemma1022

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma1017Comparison
section

open Set MeasureTheory intervalIntegral
open scoped Interval

namespace Section10Lemma1017Comparison

set_option maxHeartbeats 800000 in
noncomputable def adjointPlus (s : ℝ) : ℝ := s ^ 2 - 2 * s + 1 / 2

set_option maxHeartbeats 800000 in
def adjointMinus (_s : ℝ) : ℝ := 1

set_option maxHeartbeats 800000 in
theorem adjointPlus_pos {s : ℝ} (hs : 2 ≤ s) : 0 < adjointPlus s := by
  dsimp [adjointPlus]
  nlinarith [sq_nonneg (s - 1)]

set_option maxHeartbeats 800000 in
structure SignedPQData (P Q : ℝ → ℝ) : Prop where
  continuousP : Continuous P
  continuousQ : Continuous Q
  positiveQ : ∀ s, 0 < s → 0 < Q s
  ddeP : ∀ s, 3 < s →
    HasDerivAt P (-(2 * P s - P (s - 1)) / s) s
  ddeQ : ∀ s, 3 < s →
    HasDerivAt Q (-(2 * Q s + Q (s - 1)) / s) s
  pairingP_zero : ∀ s, 3 ≤ s →
    s * adjointMinus s * P s +
      (∫ t in s - 1..s, adjointMinus (t + 1) * P t) = 0
  pairingQ_zero : ∀ s, 3 ≤ s →
    s * adjointPlus s * Q s -
      (∫ t in s - 1..s, adjointPlus (t + 1) * Q t) = 0

set_option maxHeartbeats 800000 in
theorem strict_adjoint_window
    {Q : ℝ → ℝ} (hQ : Continuous Q) (hQpos : ∀ t, 0 < t → 0 < Q t)
    {s : ℝ} (hs : 3 ≤ s) :
    adjointPlus s * (∫ t in s - 1..s, Q t) <
      ∫ t in s - 1..s, adjointPlus (t + 1) * Q t := by
  let g : ℝ → ℝ := fun t => (adjointPlus (t + 1) - adjointPlus s) * Q t
  have hcont : ContinuousOn g (Icc (s - 1) s) := by
    dsimp [g, adjointPlus]
    fun_prop
  have hnonneg : ∀ t ∈ Ioc (s - 1) s, 0 ≤ g t := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hdiff : 0 ≤ adjointPlus (t + 1) - adjointPlus s := by
      have h₁ : 0 ≤ t - (s - 1) := by linarith [ht.1]
      have h₂ : 0 ≤ t + (s - 1) := by linarith [ht.1]
      dsimp [adjointPlus]
      nlinarith [mul_nonneg h₁ h₂]
    exact mul_nonneg hdiff (hQpos t ht0).le
  have hc_mem : s - 1 / 2 ∈ Icc (s - 1) s := by constructor <;> linarith
  have hc_pos : 0 < g (s - 1 / 2) := by
    apply mul_pos
    · dsimp [adjointPlus]
      nlinarith
    · apply hQpos
      linarith
  have hgap : 0 < ∫ t in s - 1..s, g t :=
    intervalIntegral.integral_pos (by linarith) hcont hnonneg
      ⟨s - 1 / 2, hc_mem, hc_pos⟩
  have hQint : IntervalIntegrable Q volume (s - 1) s := hQ.intervalIntegrable _ _
  have hWint : IntervalIntegrable (fun t => adjointPlus (t + 1) * Q t)
      volume (s - 1) s := by
    apply Continuous.intervalIntegrable
    dsimp [adjointPlus]
    fun_prop
  have heq :
      (∫ t in s - 1..s, g t) =
        (∫ t in s - 1..s, adjointPlus (t + 1) * Q t) -
          adjointPlus s * (∫ t in s - 1..s, Q t) := by
    rw [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_sub hWint (hQint.const_mul (adjointPlus s))]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [g]
    ring
  rw [heq] at hgap
  linarith

set_option maxHeartbeats 800000 in
theorem claim10_18_one_step_strict
    {P Q : ℝ → ℝ} (h : SignedPQData P Q) {ρ s : ℝ}
    (hρ : 0 < ρ) (hs : 3 ≤ s)
    (hwindow : ∀ t ∈ Icc (s - 1) s, |P t| ≤ ρ * Q t) :
    |P s| < ρ * Q s := by
  have hs0 : 0 < s := by linarith
  have hq : 0 < adjointPlus s := adjointPlus_pos (by linarith)
  have hQint : IntervalIntegrable Q volume (s - 1) s := h.continuousQ.intervalIntegrable _ _
  have hPint : IntervalIntegrable P volume (s - 1) s := h.continuousP.intervalIntegrable _ _
  have habsint : IntervalIntegrable (fun t => |P t|) volume (s - 1) s := hPint.norm
  have hrQint : IntervalIntegrable (fun t => ρ * Q t) volume (s - 1) s := hQint.const_mul ρ
  have hmono : (∫ t in s - 1..s, |P t|) ≤ ρ * (∫ t in s - 1..s, Q t) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by linarith) habsint hrQint hwindow
  have habs : |∫ t in s - 1..s, P t| ≤ ∫ t in s - 1..s, |P t| :=
    intervalIntegral.abs_integral_le_integral_abs (by linarith)
  have hQstrict := strict_adjoint_window h.continuousQ h.positiveQ hs
  have hQpair := h.pairingQ_zero s hs
  have hQwindow : (∫ t in s - 1..s, Q t) < s * Q s := by
    have hw : (∫ t in s - 1..s, adjointPlus (t + 1) * Q t) =
        s * adjointPlus s * Q s := by linarith
    rw [hw] at hQstrict
    nlinarith
  have hPpair := h.pairingP_zero s hs
  simp only [adjointMinus, one_mul, mul_one] at hPpair
  have hPeq : s * |P s| = |∫ t in s - 1..s, P t| := by
    have heq : s * P s = -(∫ t in s - 1..s, P t) := by linarith
    calc
      s * |P s| = |s * P s| := by rw [abs_mul, abs_of_pos hs0]
      _ = |∫ t in s - 1..s, P t| := by rw [heq, abs_neg]
  have hchain : s * |P s| < ρ * (s * Q s) := by
    rw [hPeq]
    calc
      |∫ t in s - 1..s, P t| ≤ ∫ t in s - 1..s, |P t| := habs
      _ ≤ ρ * (∫ t in s - 1..s, Q t) := hmono
      _ < ρ * (s * Q s) := mul_lt_mul_of_pos_left hQwindow hρ
  exact (mul_lt_mul_iff_right₀ hs0).mp (by simpa only [mul_left_comm ρ s] using hchain)

set_option maxHeartbeats 800000 in
theorem compact_eta_extraction
    {P Q : ℝ → ℝ} (hP : Continuous P) (hQ : Continuous Q)
    {a b : ℝ} (hab : a ≤ b) (hQpos : ∀ s ∈ Icc a b, 0 < Q s)
    (hpoint : ∀ s ∈ Icc a b, |P s| < Q s) :
    ∃ η : ℝ, 0 ≤ η ∧ η < 1 ∧
      ∀ s ∈ Icc a b, |P s| ≤ η * Q s := by
  let r : ℝ → ℝ := fun s => |P s| / Q s
  have hrcont : ContinuousOn r (Icc a b) := by
    apply ContinuousOn.div hP.abs.continuousOn hQ.continuousOn
    intro s hs
    exact ne_of_gt (hQpos s hs)
  have hne : (Icc a b).Nonempty := ⟨a, le_rfl, hab⟩
  obtain ⟨x, hx, hxmax⟩ := isCompact_Icc.exists_isMaxOn hne hrcont
  refine ⟨r x, ?_, ?_, ?_⟩
  · exact div_nonneg (abs_nonneg _) (hQpos x hx).le
  · exact (div_lt_one (hQpos x hx)).mpr (hpoint x hx)
  · intro s hs
    have hrs : r s ≤ r x := hxmax hs
    exact (div_le_iff₀ (hQpos s hs)).mp hrs

set_option maxHeartbeats 800000 in
theorem compact_eta_and_one_step
    {P Q : ℝ → ℝ} (h : SignedPQData P Q) {a : ℝ} (ha : 4 ≤ a)
    (hpoint : ∀ t ∈ Icc (a - 1) a, |P t| < Q t) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧
      (∀ t ∈ Icc (a - 1) a, |P t| ≤ η * Q t) ∧
      |P a| < η * Q a := by
  obtain ⟨η₀, hη₀, hη₀1, hseed₀⟩ := compact_eta_extraction
    h.continuousP h.continuousQ (by linarith)
    (fun t ht => h.positiveQ t (by linarith [ht.1])) hpoint
  let η : ℝ := (η₀ + 1) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  have hη1 : η < 1 := by dsimp [η]; linarith
  have hseed : ∀ t ∈ Icc (a - 1) a, |P t| ≤ η * Q t := by
    intro t ht
    have hQt := h.positiveQ t (by linarith [ht.1])
    have hη₀η : η₀ ≤ η := by dsimp [η]; linarith
    exact (hseed₀ t ht).trans (mul_le_mul_of_nonneg_right hη₀η hQt.le)
  exact ⟨η, hη, hη1, hseed, claim10_18_one_step_strict h hη (by linarith) hseed⟩

end Section10Lemma1017Comparison

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma1017GlobalPropagation
section

open Set MeasureTheory intervalIntegral
open scoped Interval

namespace Section10Lemma1017Comparison

set_option maxHeartbeats 800000 in
theorem propagate_one_unit
    {P Q : ℝ → ℝ} (h : SignedPQData P Q) {ρ a : ℝ}
    (hρ : 0 < ρ) (ha : 4 ≤ a)
    (hprev : ∀ t ∈ Icc (a - 1) a, |P t| ≤ ρ * Q t) :
    ∀ t ∈ Icc a (a + 1), |P t| ≤ ρ * Q t := by
  let F : ℝ → ℝ := fun t => |P t| - ρ * Q t
  have hFcont : Continuous F :=
    h.continuousP.abs.sub (continuous_const.mul h.continuousQ)
  have ha_strict : F a < 0 := by
    dsimp [F]
    have := claim10_18_one_step_strict h hρ (by linarith) hprev
    linarith
  intro x hx
  by_contra hfail
  have hFx : 0 < F x := by
    dsimp [F]
    push Not at hfail
    linarith
  let B : Set ℝ := Icc a x ∩ F ⁻¹' Ici 0
  have hBcompact : IsCompact B :=
    isCompact_Icc.inter_right (isClosed_Ici.preimage hFcont)
  have hxB : x ∈ B := by
    constructor
    · exact ⟨hx.1, le_rfl⟩
    · exact hFx.le
  obtain ⟨c, hcB, hcmin⟩ :=
    hBcompact.exists_isMinOn ⟨x, hxB⟩ continuousOn_id
  have hcax : c ∈ Icc a x := hcB.1
  have hFc_nonneg : 0 ≤ F c := hcB.2
  have hac : a < c := by
    rcases lt_or_eq_of_le hcax.1 with hac | rfl
    · exact hac
    · linarith
  have hFc_nonpos : F c ≤ 0 := by
    by_contra hposnot
    have hFcpos : 0 < F c := lt_of_not_ge hposnot
    have hzmem : (0 : ℝ) ∈ Icc (F a) (F c) := ⟨ha_strict.le, hFcpos.le⟩
    obtain ⟨d, hdac, hFd⟩ :=
      (intermediate_value_Icc hac.le (hFcont.continuousOn)) hzmem
    have hdB : d ∈ B := by
      constructor
      · exact ⟨hdac.1, hdac.2.trans hcax.2⟩
      · simp [hFd]
    have hcd : c ≤ d := hcmin hdB
    have hdc : d < c := lt_of_le_of_ne hdac.2 (by
      intro hdc
      subst d
      linarith)
    linarith
  have hFc : F c = 0 := le_antisymm hFc_nonpos hFc_nonneg
  have hc_upper : c ≤ a + 1 := hcax.2.trans hx.2
  have hcwindow : ∀ t ∈ Icc (c - 1) c, |P t| ≤ ρ * Q t := by
    intro t ht
    have hFt : F t ≤ 0 := by
      by_cases hta : t ≤ a
      · have htprev : t ∈ Icc (a - 1) a := by
          constructor
          · linarith [ht.1, hc_upper]
          · exact hta
        dsimp [F]
        linarith [hprev t htprev]
      · have hat : a < t := lt_of_not_ge hta
        by_cases htc : t = c
        · simp [htc, hFc]
        · have htc_lt : t < c := lt_of_le_of_ne ht.2 htc
          by_contra hnot
          have hFt0 : 0 ≤ F t := le_of_not_ge hnot
          have htB : t ∈ B := by
            constructor
            · exact ⟨hat.le, htc_lt.le.trans hcax.2⟩
            · exact hFt0
          exact (not_le_of_gt htc_lt) (hcmin htB)
    dsimp [F] at hFt
    linarith
  have hc3 : 3 ≤ c := by linarith
  have hcstrict := claim10_18_one_step_strict h hρ hc3 hcwindow
  dsimp [F] at hFc
  linarith

set_option maxHeartbeats 800000 in
theorem global_eta_of_compact_seed
    {P Q : ℝ → ℝ} (h : SignedPQData P Q)
    (hpoint : ∀ t ∈ Icc (3 : ℝ) 4, |P t| < Q t) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ s, 3 ≤ s → |P s| ≤ η * Q s := by
  obtain ⟨η, hη, hη1, hseed, _⟩ :=
    compact_eta_and_one_step h (a := (4 : ℝ)) (by norm_num) (by
      intro t ht
      apply hpoint t
      constructor <;> linarith [ht.1, ht.2])
  refine ⟨η, hη, hη1, ?_⟩
  have hcovered : ∀ n : ℕ, ∀ t ∈ Icc (3 : ℝ) (4 + n), |P t| ≤ η * Q t := by
    intro n
    induction n with
    | zero =>
        intro t ht
        norm_num at ht
        apply hseed t
        constructor
        · norm_num
          exact ht.1
        · exact ht.2
    | succ n ih =>
        have ha : (4 : ℝ) ≤ 4 + n := by
          exact le_add_of_nonneg_right (Nat.cast_nonneg n)
        have hprev : ∀ t ∈ Icc ((4 + (n : ℝ)) - 1) (4 + n),
            |P t| ≤ η * Q t := by
          intro t ht
          apply ih t
          constructor
          · linarith [ht.1]
          · exact ht.2
        have hnext := propagate_one_unit h hη ha hprev
        intro t ht
        rw [Nat.cast_succ] at ht
        by_cases hta : t ≤ 4 + (n : ℝ)
        · exact ih t ⟨ht.1, hta⟩
        · apply hnext t
          constructor
          · exact le_of_not_ge hta
          · linarith [ht.2]
  intro s hs
  obtain ⟨n : ℕ, hn⟩ := exists_nat_ge (s - 4)
  exact hcovered n s ⟨hs, by exact_mod_cast (show s ≤ 4 + (n : ℝ) by linarith)⟩

set_option maxHeartbeats 800000 in
theorem lemma10_17_global_uniform_eta
    {Tplus Tminus P Q : ℝ → ℝ} (h : SignedPQData P Q)
    (hP : P = fun s => Tplus s - Tminus s)
    (hQ : Q = fun s => Tplus s + Tminus s)
    (hp_pos : ∀ s ∈ Icc (3 : ℝ) 4, 0 < Tplus s)
    (hm_pos : ∀ s ∈ Icc (3 : ℝ) 4, 0 < Tminus s) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ s, 3 ≤ s → |P s| ≤ η * Q s := by
  apply global_eta_of_compact_seed h
  intro s hs
  rw [hP, hQ, abs_lt]
  constructor <;> linarith [hp_pos s hs, hm_pos s hs]

end Section10Lemma1017Comparison

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiSection13BridgeAssembly
section

open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

namespace BridgeAssembly

open Section10Lemma1017Comparison

set_option maxHeartbeats 800000 in
def clampTwo (R : ℝ → ℝ) (s : ℝ) : ℝ := R (max s 2)

set_option maxHeartbeats 800000 in
lemma clampTwo_continuous {R : ℝ → ℝ} (hR : ContinuousOn R (Ioi 0)) :
    Continuous (clampTwo R) := by
  change Continuous (R ∘ fun s : ℝ => max s 2)
  exact hR.comp_continuous (continuous_id.max continuous_const)
    (fun s => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_right s 2))

set_option maxHeartbeats 800000 in
lemma clampTwo_eq {R : ℝ → ℝ} {s : ℝ} (hs : 2 ≤ s) : clampTwo R s = R s := by
  simp [clampTwo, max_eq_left hs]

set_option maxHeartbeats 800000 in
lemma movingWindow_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun s => ∫ t in s - 1..s, f t) := by
  let A : ℝ → ℝ := fun s => ∫ t in 0..s, f t
  have hA : Continuous A :=
    intervalIntegral.continuous_primitive (μ := volume)
      (fun a b => hf.intervalIntegrable a b) 0
  have heq : (fun s => ∫ t in s - 1..s, f t) =
      fun s => A s - A (s - 1) := by
    funext s
    have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf.intervalIntegrable 0 (s - 1)) (hf.intervalIntegrable (s - 1) s)
    dsimp [A]
    linarith
  rw [heq]
  exact hA.sub (hA.comp (continuous_id.sub continuous_const))

set_option maxHeartbeats 800000 in
lemma signedPairing_continuous {b : ℝ} {R q : ℝ → ℝ}
    (hR : Continuous R) (hq : Continuous q) :
    Continuous (section10SignedPairing b R q) := by
  have hf : Continuous (fun t => q (t + 1) * R t) :=
    (hq.comp (continuous_id.add continuous_const)).mul hR
  change Continuous (fun s => s * q s * R s -
    b * ∫ t in s - 1..s, q (t + 1) * R t)
  exact ((continuous_id.mul hq).mul hR).sub
    (continuous_const.mul (movingWindow_continuous hf))

set_option maxHeartbeats 800000 in
lemma continuous_zero_at_three {F : ℝ → ℝ} (hF : Continuous F)
    (hz : ∀ s, 3 < s → F s = 0) : F 3 = 0 := by
  have hlimF : Tendsto F (𝓝[Ioi (3 : ℝ)] 3) (𝓝 (F 3)) :=
    hF.continuousAt.mono_left inf_le_left
  have hlim0 : Tendsto F (𝓝[Ioi (3 : ℝ)] 3) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hz s hs).symm
  exact tendsto_nhds_unique hlimF hlim0

set_option maxHeartbeats 800000 in
lemma pairing_clampTwo {b s : ℝ} {R q : ℝ → ℝ} (hs : 3 ≤ s) :
    section10SignedPairing b (clampTwo R) q s = section10SignedPairing b R q s := by
  have hs2 : 2 ≤ s := by linarith
  simp only [section10SignedPairing, clampTwo_eq hs2]
  have hi : (∫ t in s - 1..s, q (t + 1) * clampTwo R t) =
      ∫ t in s - 1..s, q (t + 1) * R t := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc (s - 1) s := by
      simpa [uIcc_of_le (by linarith : s - 1 ≤ s)] using ht
    change q (t + 1) * clampTwo R t = q (t + 1) * R t
    rw [clampTwo_eq (by linarith [ht'.1] : 2 ≤ t)]
  rw [hi]

set_option maxHeartbeats 800000 in
lemma clampTwo_hasDerivAt_P {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs : 3 < s) :
    HasDerivAt (clampTwo (section13Phat H))
      (-(2 * clampTwo (section13Phat H) s - clampTwo (section13Phat H) (s - 1)) / s) s := by
  have hev : clampTwo (section13Phat H) =ᶠ[𝓝 s] section13Phat H := by
    filter_upwards [eventually_gt_nhds (by linarith : 2 < s)] with z hz
    exact clampTwo_eq hz.le
  have hd := (section13Phat_dde hH.toSection13HatContract hs).congr_of_eventuallyEq hev
  apply hd.congr_deriv
  rw [clampTwo_eq (by linarith : 2 ≤ s), clampTwo_eq (by linarith : 2 ≤ s - 1)]

set_option maxHeartbeats 800000 in
lemma clampTwo_hasDerivAt_Q {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs : 3 < s) :
    HasDerivAt (clampTwo (section13Qhat H))
      (-(2 * clampTwo (section13Qhat H) s + clampTwo (section13Qhat H) (s - 1)) / s) s := by
  have hev : clampTwo (section13Qhat H) =ᶠ[𝓝 s] section13Qhat H := by
    filter_upwards [eventually_gt_nhds (by linarith : 2 < s)] with z hz
    exact clampTwo_eq hz.le
  have hd := (section13Qhat_dde hH.toSection13HatContract hs).congr_of_eventuallyEq hev
  apply hd.congr_deriv
  rw [clampTwo_eq (by linarith : 2 ≤ s), clampTwo_eq (by linarith : 2 ≤ s - 1)]

set_option maxHeartbeats 800000 in
theorem section13_signedPQData {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    SignedPQData (clampTwo (section13Phat H)) (clampTwo (section13Qhat H)) := by
  let P := clampTwo (section13Phat H)
  let Q := clampTwo (section13Qhat H)
  have hPc : Continuous P := clampTwo_continuous
    ((hH.continuous .plus).sub (hH.continuous .minus))
  have hQc : Continuous Q := clampTwo_continuous (section13Qhat_continuousOn hH.toSection13HatContract)
  refine ⟨hPc, hQc, ?_, ?_, ?_, ?_, ?_⟩
  · intro s _
    change 0 < section13Qhat H (max s 2)
    exact section13Qhat_pos hH.toSection13HatContract
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_right s 2))
  · intro s hs
    exact clampTwo_hasDerivAt_P hH hs
  · intro s hs
    exact clampTwo_hasDerivAt_Q hH hs
  · intro s hs
    have hz : ∀ u, 3 < u →
        section10SignedPairing (-1) P adjointMinus u = 0 := by
      intro u hu
      rw [pairing_clampTwo hu.le]
      change section10SignedPairing (-1) (section13Phat H) section13AdjointMinus u = 0
      exact section13Phat_pairing_zero hH hu
    have hzero : section10SignedPairing (-1) P adjointMinus 3 = 0 :=
      continuous_zero_at_three (signedPairing_continuous hPc continuous_const) hz
    have hall : section10SignedPairing (-1) P adjointMinus s = 0 := by
      rcases hs.eq_or_lt with rfl | hslt
      · exact hzero
      · exact hz s hslt
    simpa [section10SignedPairing] using hall
  · intro s hs
    have hqcont : Continuous adjointPlus :=
      (continuous_id.pow 2).sub (continuous_const.mul continuous_id) |>.add continuous_const
    have hz : ∀ u, 3 < u → section10SignedPairing 1 Q adjointPlus u = 0 := by
      intro u hu
      rw [pairing_clampTwo hu.le]
      change section10SignedPairing 1 (section13Qhat H) section13AdjointPlus u = 0
      exact section13Qhat_pairing_zero hH hu
    have hzero : section10SignedPairing 1 Q adjointPlus 3 = 0 :=
      continuous_zero_at_three (signedPairing_continuous hQc hqcont) hz
    have hall : section10SignedPairing 1 Q adjointPlus s = 0 := by
      rcases hs.eq_or_lt with rfl | hslt
      · exact hzero
      · exact hz s hslt
    simpa [section10SignedPairing] using hall

set_option maxHeartbeats 800000 in
theorem section13_global_uniform_eta {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ s, 3 ≤ s →
      |section13Phat H s| ≤ η * section13Qhat H s := by
  let Tp := clampTwo (H.T .plus)
  let Tm := clampTwo (H.T .minus)
  let P := clampTwo (section13Phat H)
  let Q := clampTwo (section13Qhat H)
  have hP : P = fun s => Tp s - Tm s := by
    funext s
    simp [P, Tp, Tm, clampTwo, section13Phat]
  have hQ : Q = fun s => Tp s + Tm s := by
    funext s
    simp [Q, Tp, Tm, clampTwo, section13Qhat]
  obtain ⟨η, hη, hη1, hbound⟩ :=
    lemma10_17_global_uniform_eta (section13_signedPQData hH) hP hQ
      (fun s _ => hH.positive .plus (max s 2) (by
        exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_right s 2)))
      (fun s _ => hH.positive .minus (max s 2) (by
        exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_right s 2)))
  refine ⟨η, hη, hη1, ?_⟩
  intro s hs
  simpa [P, Q, clampTwo_eq (by linarith : 2 ≤ s)] using hbound s hs

set_option maxHeartbeats 800000 in
structure Section13HatSection10BridgeAtThree (H : Section13HatLayers) (sign : ErrorSign) where
  Qhat : ℝ → ℝ
  dde : Section10DDEApparatus Qhat 3
  K : ℝ
  one_le_K : 1 ≤ K
  hat_le : ∀ s, 3 ≤ s → H.T sign s ≤ K * Qhat s
  Q_le : ∀ s, 3 ≤ s → Qhat s ≤ K * H.T sign s

set_option maxHeartbeats 800000 in
noncomputable def section13_bridgeAtThree {H : Section13HatLayers}
    (hH : Section13HatSourceContract H) (sign : ErrorSign) :
    Section13HatSection10BridgeAtThree H sign := by
  let hex := section13_global_uniform_eta hH
  let η := Classical.choose hex
  have hspec := Classical.choose_spec hex
  have hη : 0 < η := hspec.1
  have hη1 : η < 1 := hspec.2.1
  have hbound : ∀ s, 3 ≤ s →
      |section13Phat H s| ≤ η * section13Qhat H s := hspec.2.2
  let K : ℝ := 2 / (1 - η)
  have hden : 0 < 1 - η := by linarith
  have hK1 : 1 ≤ K := by dsimp [K]; apply (le_div_iff₀ hden).2; linarith
  have hcmp := fun s (hs : 3 ≤ s) => section13_comparison_of_P_abs_le hη.le hη1 (hbound s hs)
  refine ⟨section13Qhat H, ?_, K, hK1, ?_, ?_⟩
  · refine ⟨section13AdjointPlus, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (section13Qhat_continuousOn hH.toSection13HatContract).mono
        (by intro s hs; norm_num at hs ⊢; linarith)
    · intro s hs; exact section13Qhat_pos hH.toSection13HatContract (by linarith)
    · intro s hs; dsimp [section13AdjointPlus]; nlinarith [sq_nonneg (s - 1)]
    · intro s hs; exact section13Qhat_dde hH.toSection13HatContract hs
    · intro s _; exact section13AdjointPlus_dde s
    · intro s hs
      simpa [section10Pairing, section10SignedPairing] using section13Qhat_pairing_zero hH hs
  · intro s hs
    have hc := hcmp s hs
    have hupperK : (1 + η) / 2 ≤ 2 / (1 - η) := by
      apply (le_div_iff₀ hden).2
      nlinarith [sq_nonneg η]
    cases sign with
    | plus =>
        have hQ := section13Qhat_pos hH.toSection13HatContract (by linarith : 0 < s)
        have hu := hc.2.1
        dsimp [K]
        apply hu.trans
        apply mul_le_mul_of_nonneg_right _ hQ.le
        exact hupperK
    | minus =>
        have hQ := section13Qhat_pos hH.toSection13HatContract (by linarith : 0 < s)
        have hu := hc.2.2.2
        dsimp [K]
        apply hu.trans
        apply mul_le_mul_of_nonneg_right _ hQ.le
        exact hupperK
  · intro s hs
    have hc := hcmp s hs
    cases sign with
    | plus =>
        have hl := hc.1
        dsimp [K]
        have := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2 / (1 - η))
        field_simp [ne_of_gt hden] at this ⊢
        nlinarith
    | minus =>
        have hl := hc.2.2.1
        dsimp [K]
        have := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2 / (1 - η))
        field_simp [ne_of_gt hden] at this ⊢
        nlinarith

end BridgeAssembly

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiProposition131iiQhatLocal
section

open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1200000 in
lemma section13AdjointPlus_window_lower
    {s t : ℝ} (hs : 4 ≤ s) (ht : t ∈ Icc (s - 1) s) :
    section13AdjointPlus s ≤ section13AdjointPlus (t + 1) := by
  dsimp [section13AdjointPlus]
  have hprod : 0 ≤ (t - (s - 1)) * (t + (s - 1)) :=
    mul_nonneg (by linarith [ht.1]) (by linarith [ht.1, hs])
  nlinarith

set_option maxHeartbeats 1200000 in
theorem section13Qhat_lemma1022_local_premise
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    ∀ᶠ s : ℝ in atTop,
      (s + 1) * section13Qhat H s ≥
        ∫ t in s - 1..s, section13Qhat H t := by
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with s hs
  have hab : s - 1 ≤ s := by linarith
  have hqpos : 0 < section13AdjointPlus s := by
    dsimp [section13AdjointPlus]
    nlinarith [sq_nonneg (s - 1)]
  have hQcont : ContinuousOn (section13Qhat H) (Icc (s - 1) s) :=
    (section13Qhat_continuousOn hH.toSection13HatContract).mono (by
      intro t ht
      exact (by linarith [ht.1] : 0 < t))
  have hleftInt : IntervalIntegrable
      (fun t => section13AdjointPlus s * section13Qhat H t) volume (s - 1) s :=
    by
      have hc : ContinuousOn
          (fun t : ℝ => section13AdjointPlus s * section13Qhat H t)
          (Icc (s - 1) s) :=
        (continuousOn_const : ContinuousOn
          (fun _t : ℝ => section13AdjointPlus s) (Icc (s - 1) s)).mul hQcont
      rw [← uIcc_of_le hab] at hc
      exact hc.intervalIntegrable
  have hrightInt : IntervalIntegrable
      (fun t => section13AdjointPlus (t + 1) * section13Qhat H t) volume (s - 1) s := by
    have hqcont : ContinuousOn (fun t : ℝ => section13AdjointPlus (t + 1))
        (Icc (s - 1) s) :=
      ((continuous_id.add continuous_const).pow 2 |>.sub
        (continuous_const.mul (continuous_id.add continuous_const)) |>.add
        continuous_const).continuousOn
    have hc := hqcont.mul hQcont
    rw [← uIcc_of_le hab] at hc
    exact hc.intervalIntegrable
  have hweighted :
      section13AdjointPlus s *
          (∫ t in s - 1..s, section13Qhat H t) ≤
        ∫ t in s - 1..s,
          section13AdjointPlus (t + 1) * section13Qhat H t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hab hleftInt hrightInt
    intro t ht
    exact mul_le_mul_of_nonneg_right
      (section13AdjointPlus_window_lower hs ht)
      (section13Qhat_pos hH.toSection13HatContract (by linarith [ht.1])).le
  have hpair := section13Qhat_pairing_zero hH (by linarith : 3 < s)
  simp only [section10SignedPairing, one_mul, sub_eq_zero] at hpair
  have hsQ :
      (∫ t in s - 1..s, section13Qhat H t) ≤ s * section13Qhat H s := by
    apply (mul_le_mul_iff_of_pos_left hqpos).mp
    calc
      section13AdjointPlus s *
          (∫ t in s - 1..s, section13Qhat H t) ≤
          ∫ t in s - 1..s,
            section13AdjointPlus (t + 1) * section13Qhat H t := hweighted
      _ = section13AdjointPlus s * (s * section13Qhat H s) := by
        rw [← hpair]
        ring
  have hQpos := section13Qhat_pos hH.toSection13HatContract (by linarith : 0 < s)
  nlinarith

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiProposition131iiLowerFinal
section

open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory

open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1600000 in
noncomputable def proposition131iiPhaseConstant : ℝ :=
  Section10CanonicalXi.xi (Real.exp 2) +
    Real.log (Section10CanonicalXi.xi (Real.exp 2) + 3)

set_option maxHeartbeats 1600000 in
lemma proposition1023_coarse_phase_exported :
    ∀ᶠ s : ℝ in atTop,
      (∫ t in (1 : ℝ)..s, Section10CanonicalXi.xi t) ≤
        s * Real.log s + s * Real.log (Real.log (3 * s)) +
          proposition131iiPhaseConstant * s := by
  filter_upwards [eventually_ge_atTop (Real.exp 2)] with s hs
  have hs1 : 1 ≤ s := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2)).le.trans hs
  have hxiInt : IntervalIntegrable Section10CanonicalXi.xi volume (1 : ℝ) s :=
    Section10CanonicalXi.xi_continuous.intervalIntegrable 1 s
  let M := Real.log s + Real.log (Real.log (3 * s)) + proposition131iiPhaseConstant
  have hMInt : IntervalIntegrable (fun _ : ℝ => M) volume 1 s :=
    continuous_const.intervalIntegrable 1 s
  have hmono : (∫ t in (1 : ℝ)..s, Section10CanonicalXi.xi t) ≤
      ∫ _t in (1 : ℝ)..s, M := by
    apply intervalIntegral.integral_mono_on hs1 hxiInt hMInt
    intro t ht
    have h := Section10CanonicalXi.coarse_phase_uniform_on_Icc hs ht
    change Section10CanonicalXi.xi t ≤
      Real.log s + Real.log (Real.log (3 * s)) + proposition131iiPhaseConstant at h
    exact h
  rw [intervalIntegral.integral_const] at hmono
  change (∫ t in (1 : ℝ)..s, Section10CanonicalXi.xi t) ≤ (s - 1) * M at hmono
  have hspos : 0 < s := (Real.exp_pos 2).trans_le hs
  have hlogs : 0 ≤ Real.log s := Real.log_nonneg (by linarith)
  have hloglog : 0 ≤ Real.log (Real.log (3 * s)) := by
    apply Real.log_nonneg
    have hlogs2 : 2 ≤ Real.log s := by
      rw [← Real.exp_log hspos] at hs
      exact Real.exp_le_exp.mp hs
    have hm := Real.log_le_log hspos (by nlinarith : s ≤ 3 * s)
    linarith
  have hA0 : 0 ≤ proposition131iiPhaseConstant := by
    unfold proposition131iiPhaseConstant
    have hx := Section10CanonicalXi.xi_pos
      (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2))
    have hl : 0 ≤ Real.log (Section10CanonicalXi.xi (Real.exp 2) + 3) :=
      Real.log_nonneg (by linarith)
    linarith
  have hM : 0 ≤ M := by dsimp [M]; positivity
  calc
    (∫ t in (1 : ℝ)..s, Section10CanonicalXi.xi t) ≤ (s - 1) * M := hmono
    _ ≤ s * M := by nlinarith
    _ = s * Real.log s + s * Real.log (Real.log (3 * s)) +
        proposition131iiPhaseConstant * s := by dsimp [M]; ring

set_option maxHeartbeats 1600000 in
theorem proposition131iiUniformQuantitativeLower_of_source
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    Proposition131iiUniformQuantitativeLower H := by
  have hlocal := section13Qhat_lemma1022_local_premise hH
  have hlocal' : ∀ᶠ s : ℝ in atTop,
      (s + 1) * section13Qhat H s ≥
        1 * ∫ t in s - 1..s, section13Qhat H t := by
    simpa only [one_mul] using hlocal
  obtain ⟨c, hc, hbarrier⟩ :=
    Section10Lemma1022.lemma10_22_lower_barrier_one
      (E := (1 : ℝ)) (s₀ := (1 : ℝ))
      (f := section13Qhat H) (by norm_num) (by norm_num)
      (section13Qhat_continuousOn hH.toSection13HatContract |>.mono (by
        intro s hs
        exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hs))
      (fun s hs => section13Qhat_pos hH.toSection13HatContract
        (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hs))
      (by simpa only [one_mul] using hlocal')
  let A : ℝ := proposition131iiPhaseConstant
  have hphase : ∀ᶠ s : ℝ in atTop,
      (∫ t in (1 : ℝ)..s, Section10CanonicalXi.xi t) ≤
        s * Real.log s + s * Real.log (Real.log (3 * s)) + A * s := by
    simpa [A] using proposition1023_coarse_phase_exported
  obtain ⟨η, hη, hη1, hcomparison⟩ :=
    BridgeAssembly.section13_global_uniform_eta hH
  let a : ℝ := (1 - η) / 2
  have ha : 0 < a := by dsimp [a]; linarith
  let C : ℝ := max 0 A + c * (1 + Real.exp 1) + |Real.log a|
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have htail : ∀ᶠ s : ℝ in atTop,
      ∀ sign : ErrorSign, proposition131iiLowerProfile C s ≤ H.T sign s := by
    filter_upwards [hbarrier, hphase, eventually_ge_atTop (3 : ℝ)] with s hbar hph hs
    have hspos : 0 < s := by linarith
    have harg : 0 < s + Real.exp 1 := add_pos hspos (Real.exp_pos 1)
    have hlogarg : Real.log (s + Real.exp 1) ≤ s + Real.exp 1 := by
      have h := Real.log_le_sub_one_of_pos harg
      linarith
    have hc0 : 0 ≤ c := le_trans (by norm_num) hc
    have hclog : c * Real.log (s + Real.exp 1) ≤ c * (1 + Real.exp 1) * s := by
      have hmul := mul_le_mul_of_nonneg_left hlogarg hc0
      have hce : c * Real.exp 1 ≤ c * Real.exp 1 * s := by
        nlinarith [mul_nonneg hc0 (Real.exp_pos 1).le]
      nlinarith
    have hA : A ≤ max 0 A := le_max_right 0 A
    have hmaxA0 : 0 ≤ max 0 A := le_max_left 0 A
    have habs0 : 0 ≤ |Real.log a| := abs_nonneg _
    have hlogA : -Real.log a ≤ |Real.log a| := neg_le_abs _
    have hlogScaled : -Real.log a ≤ |Real.log a| * s := by
      calc
        -Real.log a ≤ |Real.log a| := hlogA
        _ ≤ |Real.log a| * s := by nlinarith
    have hexponent :
        -s * Real.log s - s * Real.log (Real.log (3 * s)) - C * s ≤
          Real.log a -
            ((∫ t in (1 : ℝ)..s, Section10CanonicalXi.xi t) +
              c * Real.log (s + Real.exp 1)) := by
      dsimp [C]
      nlinarith [mul_le_mul_of_nonneg_right hA hspos.le]
    have hbar' :
        Real.exp (-(∫ t in (1 : ℝ)..s, Section10CanonicalXi.xi t) -
          c * Real.log (s + Real.exp 1)) < section13Qhat H s := by
      simpa using hbar
    have hprofileQ : proposition131iiLowerProfile C s <
        a * section13Qhat H s := by
      have hexp := Real.exp_le_exp.mpr hexponent
      have halog : Real.exp (Real.log a -
            ((∫ t in (1 : ℝ)..s, Section10CanonicalXi.xi t) +
              c * Real.log (s + Real.exp 1))) =
          a * Real.exp (-(∫ t in (1 : ℝ)..s, Section10CanonicalXi.xi t) -
              c * Real.log (s + Real.exp 1)) := by
        rw [Real.exp_sub, Real.exp_log ha]
        rw [div_eq_mul_inv, ← Real.exp_neg]
        congr 2
        ring
      unfold proposition131iiLowerProfile
      rw [halog] at hexp
      exact hexp.trans_lt (mul_lt_mul_of_pos_left hbar' ha)
    intro sign
    have hcmp := section13_comparison_of_P_abs_le hη.le hη1 (hcomparison s hs)
    cases sign with
    | plus =>
        exact hprofileQ.le.trans hcmp.1
    | minus =>
        exact hprofileQ.le.trans hcmp.2.2.1
  rcases eventually_atTop.1 htail with ⟨M₀, hM₀⟩
  let M : ℝ := max 3 M₀
  refine ⟨C, M, hC, le_max_left _ _, ?_⟩
  intro sign s hs
  exact hM₀ s (le_trans (le_max_right 3 M₀) hs) sign

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma1028FirstCrossing
section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval

namespace Section10Lemma1028FirstCrossing

set_option maxHeartbeats 800000 in
noncomputable def normalizedMinusBase
    (R ξ : ℝ → ℝ) (s : ℝ) : ℝ :=
  -R (s - 1) / (s * R s) + ξ s - 2 / s

set_option maxHeartbeats 800000 in
structure FirstCrossingDDEApparatus (R : ℝ → ℝ) (β : ℝ) where
  adjoint : ℝ → ℝ
  beta_ge_one : 1 ≤ β
  continuous : ContinuousOn R (Ioi (β - 1))
  positive : ∀ s, β - 1 < s → 0 < R s
  original_dde : ∀ s, β < s →
    HasDerivAt R (-(2 * R s + R (s - 1)) / s) s
  adjoint_positive : ∀ s, β ≤ s → 0 < adjoint s
  adjoint_dde : ∀ s, 0 < s →
    HasDerivAt (fun u => u * adjoint u)
      (2 * adjoint s + adjoint (s + 1)) s
  pairing_zero : ∀ s, β < s →
    s * adjoint s * R s = ∫ t in s - 1..s, adjoint (t + 1) * R t

set_option maxHeartbeats 800000 in
structure Section10CommonMajorant (R : ℝ → ℝ) where
  xi : ℝ → ℝ
  cMinus : ℝ
  cutoff : ℝ
  A : ℝ
  four_le_cutoff : 4 ≤ cutoff
  one_le_A : 1 ≤ A
  majorizes_log : ∀ s, cutoff ≤ s →
    (1 / A) * Real.log (Real.exp 1 * s) ≤ xi s - cMinus - 2 / s
  envelope_slope_nonpos : ∀ s, cutoff ≤ s →
    -(R (s - 1)) + s * (xi s - cMinus - 2 / s) * R s ≤ 0

end Section10Lemma1028FirstCrossing

end
