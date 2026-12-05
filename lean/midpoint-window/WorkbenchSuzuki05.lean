import WorkbenchSuzuki04

/-! Apache-2.0. Selected from the Goldbach workbench at 064e51fa1ca0f23779381a45da25e4ec4f2944fb. See LICENSE-workbench.txt. -/

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiSection10CutoffCorrectedRatio
section

open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

open BridgeAssembly
namespace CutoffCorrectedRatio

set_option maxHeartbeats 800000 in
abbrev CutoffMajorant := Section10Lemma1028FirstCrossing.Section10CommonMajorant

set_option maxHeartbeats 800000 in
private lemma log_e_mul_pos {s : ℝ} (hs : 3 ≤ s) :
    0 < Real.log (Real.exp 1 * s) := by
  have hs1 : 1 ≤ s := by linarith
  have hsne : s ≠ 0 := by linarith
  rw [Real.log_mul (Real.exp_ne_zero 1) hsne, Real.log_exp]
  linarith [Real.log_nonneg hs1]

set_option maxHeartbeats 800000 in
theorem section10_unitShift_after_cutoff
    {R : ℝ → ℝ} (hDDE : Section10DDEApparatus R 3)
    (Q : CutoffMajorant R) {s : ℝ} (hs : Q.cutoff ≤ s) :
    R s ≤ Q.A / (s * Real.log (Real.exp 1 * s)) * R (s - 1) := by
  have hs4 : 4 ≤ s := Q.four_le_cutoff.trans hs
  have hs0 : 0 < s := by linarith
  have hR : 0 < R s := hDDE.positive s (by linarith)
  have hA : 0 < Q.A := zero_lt_one.trans_le Q.one_le_A
  have hlog : 0 < Real.log (Real.exp 1 * s) := log_e_mul_pos (by linarith)
  have hden : 0 < s * Real.log (Real.exp 1 * s) := mul_pos hs0 hlog
  have hmaj := Q.majorizes_log s hs
  have henv := Q.envelope_slope_nonpos s hs
  have hscaled :
      s * ((1 / Q.A) * Real.log (Real.exp 1 * s)) * R s ≤ R (s - 1) := by
    have hm := mul_le_mul_of_nonneg_left hmaj hs0.le
    have hm' := mul_le_mul_of_nonneg_right hm hR.le
    nlinarith
  have hraw : s * Real.log (Real.exp 1 * s) * R s ≤ Q.A * R (s - 1) := by
    calc
      s * Real.log (Real.exp 1 * s) * R s =
          Q.A * (s * ((1 / Q.A) * Real.log (Real.exp 1 * s)) * R s) := by
            field_simp [ne_of_gt hA]
      _ ≤ Q.A * R (s - 1) := mul_le_mul_of_nonneg_left hscaled hA.le
  calc
    R s ≤ (Q.A * R (s - 1)) / (s * Real.log (Real.exp 1 * s)) := by
      apply (le_div_iff₀ hden).2
      simpa only [mul_assoc, mul_comm, mul_left_comm] using hraw
    _ = Q.A / (s * Real.log (Real.exp 1 * s)) * R (s - 1) := by ring

set_option maxHeartbeats 800000 in
theorem section13Hat_unitShift_after_cutoff
    {H : Section13HatLayers} (sign : ErrorSign)
    (B : Section13HatSection10BridgeAtThree H sign)
    (Q : CutoffMajorant B.Qhat) {s : ℝ} (hs : Q.cutoff ≤ s) :
    H.T sign s ≤
      (B.K ^ 2 * Q.A) / (s * Real.log (Real.exp 1 * s)) * H.T sign (s - 1) := by
  have hs4 : 4 ≤ s := Q.four_le_cutoff.trans hs
  have hs3 : 3 ≤ s := by linarith
  have hsm3 : 3 ≤ s - 1 := by linarith
  have hq := section10_unitShift_after_cutoff B.dde Q hs
  have hK0 : 0 ≤ B.K := zero_le_one.trans B.one_le_K
  have hcoef0 : 0 ≤ Q.A / (s * Real.log (Real.exp 1 * s)) :=
    div_nonneg (zero_le_one.trans Q.one_le_A)
      (mul_nonneg (by linarith) (log_e_mul_pos hs3).le)
  calc
    H.T sign s ≤ B.K * B.Qhat s := B.hat_le s hs3
    _ ≤ B.K * (Q.A / (s * Real.log (Real.exp 1 * s)) * B.Qhat (s - 1)) :=
      mul_le_mul_of_nonneg_left hq hK0
    _ ≤ B.K * (Q.A / (s * Real.log (Real.exp 1 * s)) *
        (B.K * H.T sign (s - 1))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (B.Q_le (s - 1) hsm3) hcoef0) hK0
    _ = (B.K ^ 2 * Q.A) / (s * Real.log (Real.exp 1 * s)) *
        H.T sign (s - 1) := by ring

set_option maxHeartbeats 800000 in
theorem section13Hat_twoStep_after_cutoff
    {H : Section13HatLayers} (sign : ErrorSign)
    (B : Section13HatSection10BridgeAtThree H sign)
    (Q : CutoffMajorant B.Qhat) {M : ℝ} (hM : Q.cutoff ≤ M + 1) :
    H.T sign (M + 2) ≤
      (B.K ^ 2 * Q.A) ^ 2 /
        (((M + 1) * Real.log (Real.exp 1 * (M + 1))) *
          ((M + 2) * Real.log (Real.exp 1 * (M + 2)))) * H.T sign M := by
  have hM4 : 4 ≤ M + 1 := Q.four_le_cutoff.trans hM
  have h1 := section13Hat_unitShift_after_cutoff sign B Q hM
  have h2 := section13Hat_unitShift_after_cutoff sign B Q
    (hM.trans (by linarith : M + 1 ≤ M + 2))
  have hd1 : 0 < (M + 1) * Real.log (Real.exp 1 * (M + 1)) :=
    mul_pos (by linarith) (log_e_mul_pos (by linarith))
  have hd2 : 0 < (M + 2) * Real.log (Real.exp 1 * (M + 2)) :=
    mul_pos (by linarith) (log_e_mul_pos (by linarith))
  have hc2 : 0 ≤ (B.K ^ 2 * Q.A) /
      ((M + 2) * Real.log (Real.exp 1 * (M + 2))) := by
    exact div_nonneg
      (mul_nonneg (sq_nonneg _) (zero_le_one.trans Q.one_le_A)) hd2.le
  have hchain : H.T sign (M + 2) ≤
      ((B.K ^ 2 * Q.A) / ((M + 2) * Real.log (Real.exp 1 * (M + 2)))) *
        (((B.K ^ 2 * Q.A) / ((M + 1) * Real.log (Real.exp 1 * (M + 1)))) *
          H.T sign M) := by
    calc
      H.T sign (M + 2) ≤
          ((B.K ^ 2 * Q.A) / ((M + 2) * Real.log (Real.exp 1 * (M + 2)))) *
            H.T sign (M + 1) := by
        convert h2 using 1
        ring_nf
      _ ≤ ((B.K ^ 2 * Q.A) / ((M + 2) * Real.log (Real.exp 1 * (M + 2)))) *
          (((B.K ^ 2 * Q.A) / ((M + 1) * Real.log (Real.exp 1 * (M + 1)))) *
            H.T sign M) := by
        apply mul_le_mul_of_nonneg_left _ hc2
        simpa only [add_sub_cancel_right] using h1
  calc
    H.T sign (M + 2) ≤ _ := hchain
    _ = (B.K ^ 2 * Q.A) ^ 2 /
        (((M + 1) * Real.log (Real.exp 1 * (M + 1))) *
          ((M + 2) * Real.log (Real.exp 1 * (M + 2)))) * H.T sign M := by
      field_simp [ne_of_gt hd1, ne_of_gt hd2]

set_option maxHeartbeats 800000 in
private noncomputable def compactRatio
    (H : Section13HatLayers) (sign : ErrorSign) (M : ℝ) : ℝ :=
  weightedHat H sign (M + 2) *
      (M * Real.log (Real.exp 1 * M)) ^ 2 / weightedHat H sign M

set_option maxHeartbeats 800000 in
private lemma compactRatio_continuousOn
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    (sign : ErrorSign) (S : ℝ) :
    ContinuousOn (compactRatio H sign) (Icc 3 S) := by
  have hT : ContinuousOn (H.T sign) (Ioi 0) := hH.continuous sign
  intro x hx
  have hx0 : 0 < x := by linarith [hx.1]
  have hx20 : 0 < x + 2 := by linarith [hx.1]
  have hTx : ContinuousAt (H.T sign) x :=
    hT.continuousAt (Ioi_mem_nhds hx0)
  have hTx2 : ContinuousAt (H.T sign) (x + 2) :=
    hT.continuousAt (Ioi_mem_nhds hx20)
  have hshift : ContinuousAt (fun y : ℝ => H.T sign (y + 2)) x :=
    hTx2.comp_of_eq (continuousAt_id.add continuousAt_const) rfl
  have harg : ContinuousAt (fun y : ℝ => Real.exp 1 * y) x :=
    continuousAt_const.mul continuousAt_id
  have hlog : ContinuousAt (fun y : ℝ => Real.log (Real.exp 1 * y)) x :=
    harg.log (mul_ne_zero (Real.exp_ne_zero 1) (ne_of_gt hx0))
  have hw0 : ContinuousAt (weightedHat H sign) x := by
    change ContinuousAt (fun y : ℝ => y ^ 2 * H.T sign y) x
    exact (continuousAt_id.pow 2).mul hTx
  have hw2 : ContinuousAt (fun y : ℝ => weightedHat H sign (y + 2)) x := by
    change ContinuousAt (fun y : ℝ => (y + 2) ^ 2 * H.T sign (y + 2)) x
    exact ((continuousAt_id.add continuousAt_const).pow 2).mul hshift
  have hden : weightedHat H sign x ≠ 0 := by
    exact mul_ne_zero (pow_ne_zero 2 (ne_of_gt hx0))
      (ne_of_gt (hH.positive sign x hx0))
  exact ((hw2.mul ((continuousAt_id.mul hlog).pow 2)).div hw0 hden).continuousWithinAt

set_option maxHeartbeats 800000 in
private theorem compactRatio_bound
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    (sign : ErrorSign) (S : ℝ) :
    ∃ B : ℝ, ∀ M, M ∈ Icc (3 : ℝ) S → compactRatio H sign M ≤ B := by
  have hb := isCompact_Icc.bddAbove_image (compactRatio_continuousOn hH sign S)
  rw [bddAbove_def] at hb
  obtain ⟨B, hB⟩ := hb
  refine ⟨B, ?_⟩
  intro M hM
  exact hB _ ⟨M, hM, rfl⟩

set_option maxHeartbeats 800000 in
theorem section13HatAsymptoticContract_of_atThree_cutoff
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    (bridge : ∀ sign, Section13HatSection10BridgeAtThree H sign)
    (majorant : ∀ sign, CutoffMajorant (bridge sign).Qhat) :
    Section13HatAsymptoticContract H := by
  let bp := bridge ErrorSign.plus
  let bm := bridge ErrorSign.minus
  let qp := majorant ErrorSign.plus
  let qm := majorant ErrorSign.minus
  let S : ℝ := max qp.cutoff qm.cutoff
  have hS4 : 4 ≤ S := qp.four_le_cutoff.trans (le_max_left _ _)
  obtain ⟨Bp, hBp⟩ := compactRatio_bound hH ErrorSign.plus S
  obtain ⟨Bm, hBm⟩ := compactRatio_bound hH ErrorSign.minus S
  let Ap : ℝ := bp.K ^ 2 * qp.A
  let Am : ℝ := bm.K ^ 2 * qm.A
  let A : ℝ := max Ap Am
  let Ctail : ℝ := 3 * A ^ 2
  let Ccompact : ℝ := max 1 (max Bp Bm)
  let C : ℝ := max Ctail Ccompact
  have hAp1 : 1 ≤ Ap := by dsimp [Ap]; nlinarith [bp.one_le_K, qp.one_le_A]
  have hA1 : 1 ≤ A := hAp1.trans (le_max_left _ _)
  have hCtail0 : 0 < Ctail := by dsimp [Ctail]; positivity
  have hCpos : 0 < C := hCtail0.trans_le (le_max_left _ _)
  refine ⟨C, hCpos.le, ?_⟩
  intro sign M hM
  have hM0 : 0 < M := by linarith
  have hL : 0 < Real.log (Real.exp 1 * M) := log_e_mul_pos (by linarith)
  have hd0 : 0 < M * Real.log (Real.exp 1 * M) := mul_pos hM0 hL
  have hTM0 : 0 < H.T sign M := hH.positive sign M hM0
  have hW0 : 0 < weightedHat H sign M :=
    mul_pos (sq_pos_of_pos hM0) hTM0
  by_cases htail : S ≤ M + 1
  · let B := bridge sign
    let Q := majorant sign
    let E : ℝ := B.K ^ 2 * Q.A
    have hQS : Q.cutoff ≤ S := by
      cases sign with
      | plus => exact le_max_left _ _
      | minus => exact le_max_right _ _
    have hcut1 : Q.cutoff ≤ M + 1 := hQS.trans htail
    have hEA : E ≤ A := by
      cases sign with
      | plus => exact le_max_left _ _
      | minus => exact le_max_right _ _
    have hE0 : 0 ≤ E := mul_nonneg (sq_nonneg _) (zero_le_one.trans Q.one_le_A)
    have htwo := section13Hat_twoStep_after_cutoff sign B Q hcut1
    have hlog1 : Real.log (Real.exp 1 * M) ≤ Real.log (Real.exp 1 * (M + 1)) :=
      Real.log_le_log (by positivity) (by gcongr; linarith)
    have hlog2 : Real.log (Real.exp 1 * M) ≤ Real.log (Real.exp 1 * (M + 2)) :=
      Real.log_le_log (by positivity) (by gcongr; linarith)
    have hd1 : M * Real.log (Real.exp 1 * M) ≤
        (M + 1) * Real.log (Real.exp 1 * (M + 1)) :=
      mul_le_mul (by linarith) hlog1 hL.le (by linarith)
    have hd2 : M * Real.log (Real.exp 1 * M) ≤
        (M + 2) * Real.log (Real.exp 1 * (M + 2)) :=
      mul_le_mul (by linarith) hlog2 hL.le (by linarith)
    have hden : (M * Real.log (Real.exp 1 * M)) ^ 2 ≤
        ((M + 1) * Real.log (Real.exp 1 * (M + 1))) *
          ((M + 2) * Real.log (Real.exp 1 * (M + 2))) := by
      simpa only [pow_two] using
        mul_le_mul hd1 hd2 hd0.le (hd0.le.trans hd1)
    have hsq : E ^ 2 ≤ A ^ 2 := by
      simpa only [pow_two] using mul_le_mul hEA hEA hE0 (hE0.trans hEA)
    have hcoeff : E ^ 2 /
        (((M + 1) * Real.log (Real.exp 1 * (M + 1))) *
          ((M + 2) * Real.log (Real.exp 1 * (M + 2)))) ≤
        (A / (M * Real.log (Real.exp 1 * M))) ^ 2 := by
      calc
        _ ≤ E ^ 2 / (M * Real.log (Real.exp 1 * M)) ^ 2 :=
          div_le_div_of_nonneg_left (sq_nonneg E) (sq_pos_of_pos hd0) hden
        _ ≤ A ^ 2 / (M * Real.log (Real.exp 1 * M)) ^ 2 :=
          div_le_div_of_nonneg_right hsq (sq_nonneg _)
        _ = _ := (div_pow _ _ 2).symm
    have hchain : H.T sign (M + 2) ≤
        (A / (M * Real.log (Real.exp 1 * M))) ^ 2 * H.T sign M :=
      htwo.trans (mul_le_mul_of_nonneg_right hcoeff hTM0.le)
    have hratio : (M + 2) ^ 2 ≤ 3 * M ^ 2 := by nlinarith
    have hweighted := mul_le_mul_of_nonneg_left hchain (sq_nonneg (M + 2))
    have htailfinal : weightedHat H sign (M + 2) ≤
        (Ctail / (M * Real.log (Real.exp 1 * M)) ^ 2) * weightedHat H sign M := by
      calc
        weightedHat H sign (M + 2) ≤ (M + 2) ^ 2 *
            ((A / (M * Real.log (Real.exp 1 * M))) ^ 2 * H.T sign M) := by
          simpa only [weightedHat] using hweighted
        _ ≤ (3 * M ^ 2) * ((A / (M * Real.log (Real.exp 1 * M))) ^ 2 * H.T sign M) :=
          mul_le_mul_of_nonneg_right hratio (mul_nonneg (sq_nonneg _) hTM0.le)
        _ = (Ctail / (M * Real.log (Real.exp 1 * M)) ^ 2) * weightedHat H sign M := by
          dsimp [Ctail, weightedHat]
          field_simp [ne_of_gt hM0, ne_of_gt hL]
    exact htailfinal.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) hW0.le)
  · have hMS : M ≤ S := by linarith
    have hlocal : compactRatio H sign M ≤ Ccompact := by
      cases sign with
      | plus => exact (hBp M ⟨by linarith, hMS⟩).trans ((le_max_left Bp Bm).trans (le_max_right 1 _))
      | minus => exact (hBm M ⟨by linarith, hMS⟩).trans ((le_max_right Bp Bm).trans (le_max_right 1 _))
    have hlocalC : compactRatio H sign M ≤ C := hlocal.trans (le_max_right _ _)
    change weightedHat H sign (M + 2) ≤
      (C / (M * Real.log (Real.exp 1 * M)) ^ 2) * weightedHat H sign M
    dsimp [compactRatio] at hlocalC
    have hmul : weightedHat H sign (M + 2) *
        (M * Real.log (Real.exp 1 * M)) ^ 2 ≤ C * weightedHat H sign M :=
      (div_le_iff₀ hW0).1 hlocalC
    calc
      weightedHat H sign (M + 2) =
          (weightedHat H sign (M + 2) * (M * Real.log (Real.exp 1 * M)) ^ 2) /
            (M * Real.log (Real.exp 1 * M)) ^ 2 := by
              apply (eq_div_iff (ne_of_gt (sq_pos_of_pos hd0))).2
              ring
      _ ≤ (C * weightedHat H sign M) / (M * Real.log (Real.exp 1 * M)) ^ 2 :=
        (div_le_div_iff_of_pos_right (sq_pos_of_pos hd0)).2 hmul
      _ = (C / (M * Real.log (Real.exp 1 * M)) ^ 2) * weightedHat H sign M := by ring

end CutoffCorrectedRatio
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiCaseIISourceSigmaGeometryEventually
section

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

theorem exists_sourceSigma_three_threshold (d : ℝ) (hd : 0 < d) :
    ∃ D0 : ℝ, 1 < D0 ∧ ∀ D : ℝ, D0 ≤ D → 3 ≤ sourceSigma D d := by
  let D0 : ℝ := Real.exp (Real.exp 3)
  have hD0 : 1 < D0 := Real.one_lt_exp_iff.mpr (Real.exp_pos 3)
  refine ⟨D0, hD0, ?_⟩
  intro D hD
  have hDpos : 0 < D := (Real.exp_pos (Real.exp 3)).trans_le hD
  have hx : Real.exp 3 ≤ Real.log D :=
    (Real.le_log_iff_exp_le hDpos).2 hD
  have hxone : 1 ≤ Real.log D := by
    have : 1 ≤ Real.exp 3 := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 3))
    linarith
  have hpow : 1 ≤ (Real.log D) ^ (1 / d) := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hxone
        (by positivity : 0 ≤ 1 / d)
  have hlog27D : Real.log (27 * D) = Real.log 27 + Real.log D := by
    rw [Real.log_mul (by norm_num : (27 : ℝ) ≠ 0) (ne_of_gt hDpos)]
  have hinner : Real.exp 3 ≤ Real.log (27 * D) := by
    rw [hlog27D]
    have hlog27 : 0 ≤ Real.log (27 : ℝ) := (Real.log_pos (by norm_num)).le
    linarith
  have hll : 3 ≤ Real.log (Real.log (27 * D)) := by
    rw [← Real.log_exp 3]
    exact Real.log_le_log (Real.exp_pos 3) hinner
  unfold sourceSigma
  nlinarith [mul_nonneg (sub_nonneg.mpr hpow) (sub_nonneg.mpr hll)]

theorem sourceSigma_rpow_le_cubeRoot
    {D d : ℝ} (hD : 1 ≤ D) (hσ : 3 ≤ sourceSigma D d) :
    D ^ (1 / sourceSigma D d) ≤ D ^ (1 / 3 : ℝ) := by
  have hσpos : 0 < sourceSigma D d := lt_of_lt_of_le (by norm_num) hσ
  have hexp : 1 / sourceSigma D d ≤ 1 / (3 : ℝ) := by
    exact one_div_le_one_div_of_le (by norm_num) hσ
  exact Real.rpow_le_rpow_of_exponent_le hD hexp

theorem exists_two_le_rpow_inv_sourceSigma_threshold
    (d : ℝ) (hd : 1 < d) :
    ∃ D0 : ℝ, 1 < D0 ∧ ∀ D : ℝ, D0 ≤ D →
      2 ≤ D ^ (1 / sourceSigma D d) := by
  let a : ℝ := (1 - 1 / d) / 2
  have hd0 : 0 < d := zero_lt_one.trans hd
  have ha : 0 < a := by
    dsimp [a]
    have hrecip := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 1) hd
    have : 1 / d < 1 := by norm_num at hrecip ⊢; exact hrecip
    linarith
  let C : ℝ := max 1 (2 * Real.log 2 / a)
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCpos : 0 < C := zero_lt_one.trans_le hC1
  let X : ℝ := max 2 (max (Real.log 27) (C ^ (1 / a)))
  have hX2 : 2 ≤ X := le_max_left _ _
  have hXpos : 0 < X := by linarith
  refine ⟨Real.exp X, Real.one_lt_exp_iff.mpr hXpos, ?_⟩
  intro D hD
  have hDpos : 0 < D := (Real.exp_pos X).trans_le hD
  have hxX : X ≤ Real.log D := (Real.le_log_iff_exp_le hDpos).2 hD
  let x : ℝ := Real.log D
  have hx2 : 2 ≤ x := hX2.trans hxX
  have hxpos : 0 < x := by linarith
  have hlog27x : Real.log 27 ≤ x := by
    exact ((le_max_left (Real.log 27) (C ^ (1 / a))).trans
      (le_max_right 2 _)).trans hxX
  have hlog27D : Real.log (27 * D) = Real.log 27 + x := by
    rw [Real.log_mul (by norm_num : (27 : ℝ) ≠ 0) (ne_of_gt hDpos)]
  have hinner_le : Real.log (27 * D) ≤ 2 * x := by
    rw [hlog27D]
    linarith
  have hinner_pos : 0 < Real.log (27 * D) := by
    rw [hlog27D]
    have : 0 < Real.log (27 : ℝ) := Real.log_pos (by norm_num)
    positivity
  have hll_le : Real.log (Real.log (27 * D)) ≤ 2 * Real.log x := by
    have h : Real.log (Real.log (27 * D)) ≤ Real.log (2 * x) :=
      Real.log_le_log hinner_pos hinner_le
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hxpos)] at h
    have hlog2 : Real.log 2 ≤ Real.log x :=
      Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx2
    linarith
  have hlogx : Real.log x ≤ x ^ a / a := Real.log_le_rpow_div hxpos.le ha
  have hll_bound : Real.log (Real.log (27 * D)) ≤ (2 / a) * x ^ a := by
    calc
      _ ≤ 2 * Real.log x := hll_le
      _ ≤ 2 * (x ^ a / a) := mul_le_mul_of_nonneg_left hlogx (by norm_num)
      _ = (2 / a) * x ^ a := by ring
  have hCroot : C ^ (1 / a) ≤ x := by
    exact ((le_max_right (Real.log 27) (C ^ (1 / a))).trans
      (le_max_right 2 _)).trans hxX
  have hCa : C ≤ x ^ a := by
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg hCpos.le _) hCroot ha.le
    have hp : (C ^ (1 / a)) ^ a = C := by
      rw [← Real.rpow_mul hCpos.le]
      have : (1 / a) * a = 1 := by field_simp
      rw [this, Real.rpow_one]
    rwa [hp] at hr
  have htargeta : 2 * Real.log 2 / a ≤ x ^ a :=
    (le_max_right (1 : ℝ) _).trans hCa
  have hllpos : 0 < Real.log (Real.log (27 * D)) := by
    apply Real.log_pos
    rw [hlog27D]
    have : 0 < Real.log (27 : ℝ) := Real.log_pos (by norm_num)
    linarith
  have hsigpos : 0 < sourceSigma D d := by
    unfold sourceSigma
    exact mul_pos (Real.rpow_pos_of_pos hxpos _) hllpos
  have hexponents : 1 / d + a + a = 1 := by
    dsimp [a]
    ring
  have hlog2sigma : Real.log 2 * sourceSigma D d ≤ x := by
    unfold sourceSigma
    have hnonneg : 0 ≤ Real.log 2 * x ^ (1 / d) := by positivity
    calc
      Real.log 2 * (x ^ (1 / d) * Real.log (Real.log (27 * D))) ≤
          Real.log 2 * (x ^ (1 / d) * ((2 / a) * x ^ a)) := by
            gcongr
      _ = (2 * Real.log 2 / a) * (x ^ (1 / d) * x ^ a) := by ring
      _ ≤ x ^ a * (x ^ (1 / d) * x ^ a) := by gcongr
      _ = x := by
        rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
        have he : a + (1 / d + a) = 1 := by linarith [hexponents]
        rw [he, Real.rpow_one]
  have hquot : Real.log 2 ≤ Real.log D / sourceSigma D d := by
    rw [le_div_iff₀ hsigpos]
    simpa [x, mul_comm] using hlog2sigma
  rw [Real.rpow_def_of_pos hDpos]
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  exact Real.exp_le_exp.mpr (by simpa [div_eq_mul_inv] using hquot)

theorem exists_sourceSigma_geometry_threshold (d : ℝ) (hd : 1 < d) :
    ∃ D0 : ℝ, 1 < D0 ∧ ∀ D : ℝ, D0 ≤ D →
      3 ≤ sourceSigma D d ∧
      D ^ (1 / sourceSigma D d) ≤ D ^ (1 / 3 : ℝ) ∧
      2 ≤ D ^ (1 / sourceSigma D d) := by
  obtain ⟨D3, hD3, hthree⟩ := exists_sourceSigma_three_threshold d (zero_lt_one.trans hd)
  obtain ⟨D2, hD2, htwo⟩ := exists_two_le_rpow_inv_sourceSigma_threshold d hd
  let D0 := max D3 D2
  refine ⟨D0, hD3.trans_le (le_max_left _ _), ?_⟩
  intro D hD
  have h3D : D3 ≤ D := (le_max_left _ _).trans hD
  have h2D : D2 ≤ D := (le_max_right _ _).trans hD
  have hDone : 1 ≤ D := (le_of_lt hD3).trans h3D
  exact ⟨hthree D h3D, sourceSigma_rpow_le_cubeRoot hDone (hthree D h3D), htwo D h2D⟩

theorem cubeRoot_le_of_nat_cubic_upper {D y : ℕ} (hyUpper : D ≤ y ^ 3) :
    (D : ℝ) ^ (1 / 3 : ℝ) ≤ (y : ℝ) := by
  have hcast : (D : ℝ) ≤ (y : ℝ) ^ (3 : ℕ) := by exact_mod_cast hyUpper
  have hnonneg : 0 ≤ (D : ℝ) := Nat.cast_nonneg D
  have hy0 : 0 ≤ (y : ℝ) := Nat.cast_nonneg y
  have := Real.rpow_le_rpow hnonneg hcast (by norm_num : (0 : ℝ) ≤ 1 / 3)
  calc
    (D : ℝ) ^ (1 / 3 : ℝ) ≤ ((y : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := this
    _ = (y : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy0]
      norm_num

theorem nat_pred_lt_cubeRoot_of_cubic_lower {D y : ℕ} (hyLower : (y - 1) ^ 3 < D) :
    ((y - 1 : ℕ) : ℝ) < (D : ℝ) ^ (1 / 3 : ℝ) := by
  have hcast : (((y - 1 : ℕ) : ℝ) ^ (3 : ℕ)) < (D : ℝ) := by exact_mod_cast hyLower
  have hbase0 : 0 ≤ (((y - 1 : ℕ) : ℝ)) := Nat.cast_nonneg _
  have hD0 : 0 ≤ (D : ℝ) := Nat.cast_nonneg D
  have hcub0 : 0 ≤ (((y - 1 : ℕ) : ℝ) ^ (3 : ℕ)) := by positivity
  have h := Real.rpow_lt_rpow hcub0 hcast (by norm_num : (0 : ℝ) < 1 / 3)
  calc
    ((y - 1 : ℕ) : ℝ) = ((((y - 1 : ℕ) : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase0]
      norm_num
    _ < (D : ℝ) ^ (1 / 3 : ℝ) := h

theorem two_le_nat_cutoff_of_cubic_upper {D y : ℕ}
    (hD8 : 8 ≤ D) (hyUpper : D ≤ y ^ 3) : 2 ≤ y := by
  by_contra h
  have hy : y ≤ 1 := by omega
  interval_cases y <;> norm_num at hyUpper <;> omega

theorem nat_cutoff_le_half_of_cubic_lower {D y : ℕ}
    (hD8 : 8 ≤ D) (hyLower : (y - 1) ^ 3 < D)
    (hyUpper : D ≤ y ^ 3) :
    (y : ℝ) ≤ (D : ℝ) / 2 := by
  have hy2 : 2 ≤ y := two_le_nat_cutoff_of_cubic_upper hD8 hyUpper
  by_cases hy : y = 2
  · subst y
    have hD8R : (8 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD8
    norm_num
    linarith
  have hy3 : 3 ≤ y := by omega
  have hcubic : (y - 1) ^ 3 + 1 ≤ D := by omega
  have halg : 2 * y ≤ (y - 1) ^ 3 + 1 := by
    let t : ℝ := ((y - 1 : ℕ) : ℝ)
    have ht2 : 2 ≤ t := by
      dsimp [t]
      exact_mod_cast (show 2 ≤ y - 1 by omega)
    have hpoly : 2 * (t + 1) ≤ t ^ 3 + 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr ht2) (sq_nonneg (t + 1))]
    have hyt : (y : ℝ) = t + 1 := by
      dsimp [t]
      rw [Nat.cast_sub (by omega : 1 ≤ y)]
      norm_num
    have halgR : 2 * (y : ℝ) ≤ ((y - 1 : ℕ) : ℝ) ^ 3 + 1 := by
      calc
        2 * (y : ℝ) = 2 * (t + 1) := by rw [hyt]
        _ ≤ t ^ 3 + 1 := hpoly
        _ = ((y - 1 : ℕ) : ℝ) ^ 3 + 1 := by rfl
    exact_mod_cast halgR
  have h2y : 2 * y ≤ D := halg.trans hcubic
  have h2yR : (2 : ℝ) * (y : ℝ) ≤ (D : ℝ) := by exact_mod_cast h2y
  linarith

theorem nat_cubic_cutoff_real_geometry {D y : ℕ}
    (hD8 : 8 ≤ D) (hyLower : (y - 1) ^ 3 < D) (hyUpper : D ≤ y ^ 3) :
    ((y - 1 : ℕ) : ℝ) < (D : ℝ) ^ (1 / 3 : ℝ) ∧
    (D : ℝ) ^ (1 / 3 : ℝ) ≤ (y : ℝ) ∧
    2 ≤ (y : ℝ) ∧ (y : ℝ) ≤ (D : ℝ) / 2 := by
  refine ⟨nat_pred_lt_cubeRoot_of_cubic_lower hyLower,
    cubeRoot_le_of_nat_cubic_upper hyUpper, ?_,
    nat_cutoff_le_half_of_cubic_lower hD8 hyLower hyUpper⟩
  exact_mod_cast two_le_nat_cutoff_of_cubic_upper hD8 hyUpper

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiMovingSigmaDifferentialTail
section

open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 800000 in
lemma qD_eq_dde_main
    {H : Section13HatLayers} {D d Δ t : ℝ} (sign : ErrorSign)
    (hlog : 0 < Real.log D) (ht : 1 < t) :
    qD H sign.opposite D d Δ t =
      (perturbation D d 0 t * (t * H.T sign.opposite (t - 1)) /
          (1 + t ^ d / Real.log D)) *
        ((t - 1) / t) ^ (1 - Δ) := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have htm0 : 0 < t - 1 := sub_pos.mpr ht
  have hbase : 0 < 1 + t ^ d / Real.log D := by
    have : 0 ≤ t ^ d / Real.log D :=
      div_nonneg (Real.rpow_nonneg ht0.le _) hlog.le
    linarith
  simp only [qD, Section13HatLayers.kappaHat, perturbation]
  norm_num [Real.rpow_one]
  rw [show t / (t - 1) = ((t - 1) / t)⁻¹ by rw [inv_div],
      Real.inv_rpow (div_pos htm0 ht0).le, ← Real.rpow_neg (div_pos htm0 ht0).le]
  rw [Real.rpow_sub_one hbase.ne']
  rw [show 1 - Δ = 1 + (-Δ) by ring,
      Real.rpow_add (div_pos htm0 ht0), Real.rpow_one]
  field_simp [hbase.ne', ne_of_gt ht0, ne_of_gt htm0]

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiMovingDDEAsymptoticClosure
section

open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 800000 in
lemma moving_perturbationSlope_le_log
    {D d t : ℝ} (hlog : 0 < Real.log D) (hd : 0 ≤ d) (ht : 0 < t) :
    perturbationSlope D d 0 t ≤
      (d + 1) * Real.log (1 + t ^ d / Real.log D) := by
  let z : ℝ := t ^ d / Real.log D
  have hz0 : 0 ≤ z := div_nonneg (Real.rpow_nonneg ht.le _) hlog.le
  have hb : 0 < 1 + z := by linarith
  have hzlog : z / (1 + z) ≤ Real.log (1 + z) := by
    have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hb)
    rw [Real.log_inv] at hi
    have heq : z / (1 + z) = 1 - (1 + z)⁻¹ := by
      field_simp [hb.ne']
      ring
    rw [heq]
    linarith
  have htpow : t * t ^ (d - 1) = t ^ d := by
    calc
      t * t ^ (d - 1) = t ^ (1 : ℝ) * t ^ (d - 1) := by rw [Real.rpow_one]
      _ = t ^ ((1 : ℝ) + (d - 1)) := (Real.rpow_add ht _ _).symm
      _ = t ^ d := by ring_nf
  have hterm : t * (d * t ^ (d - 1) / Real.log D) /
        (1 + t ^ d / Real.log D) = d * (z / (1 + z)) := by
    dsimp [z]
    rw [show t * (d * t ^ (d - 1) / Real.log D) =
      d * (t * t ^ (d - 1)) / Real.log D by ring, htpow]
    ring
  rw [perturbationSlope]
  simp only [add_zero]
  rw [hterm]
  calc
    Real.log (1 + z) + d * (z / (1 + z)) ≤
        Real.log (1 + z) + d * Real.log (1 + z) := by gcongr
    _ = (d + 1) * Real.log (1 + z) := by ring

set_option maxHeartbeats 800000 in
lemma moving_below_cutoff_z_le_one
    {D d t : ℝ} (hlog : 0 < Real.log D) (hd : 0 < d) (ht : 0 < t)
    (hcut : t ≤ (Real.log D) ^ (1 / d)) :
    t ^ d / Real.log D ≤ 1 := by
  have hp := Real.rpow_le_rpow ht.le hcut hd.le
  have hc : ((Real.log D) ^ (1 / d)) ^ d = Real.log D := by
    simpa only [one_div] using Real.rpow_inv_rpow hlog.le hd.ne'
  rw [hc] at hp
  exact (div_le_one hlog).2 hp

set_option maxHeartbeats 800000 in
lemma moving_above_cutoff_one_lt_z
    {D d t : ℝ} (hlog : 0 < Real.log D) (hd : 0 < d)
    (hcut : (Real.log D) ^ (1 / d) < t) :
    1 < t ^ d / Real.log D := by
  have hp := Real.rpow_lt_rpow (Real.rpow_nonneg hlog.le _) hcut hd
  have hc : ((Real.log D) ^ (1 / d)) ^ d = Real.log D := by
    simpa only [one_div] using Real.rpow_inv_rpow hlog.le hd.ne'
  rw [hc] at hp
  exact (one_lt_div hlog).2 hp

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiSourceClaim146AssemblyNext
section

open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

namespace SourceClaim146AssemblyNext

open BridgeAssembly

set_option maxHeartbeats 800000 in
def SourceCutoffLogDomination
    (K A d M : ℝ) : Prop :=
  0 < d ∧
  ∃ D₀ : ℝ, 1 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
    M ≤ sourceSigma D d ∧ ∀ t : ℝ, M ≤ t → t ≤ sourceSigma D d →
      2 * (d + 1) * K ^ 2 * A *
          max 1 (Real.log (1 + t ^ d / Real.log D)) ≤
        Real.log (Real.exp 1 * t)

set_option maxHeartbeats 800000 in
def Proposition131MovingDelayedCurrentRatioOnSource
    (H : Section13HatLayers) (sign : ErrorSign) (d M : ℝ) : Prop :=
  0 < d ∧ 1 < M ∧
  ∃ D₀ : ℝ, 1 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
    M ≤ sourceSigma D d ∧
    ∀ t : ℝ, M ≤ t → t ≤ sourceSigma D d →
      2 * (d + 1) * max 1 (Real.log (1 + t ^ d / Real.log D)) *
          weightedHat H sign t ≤ t * H.T sign.opposite (t - 1)

end SourceClaim146AssemblyNext
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiMovingCertificateOnSource
section

open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne.SourceClaim146AssemblyNext

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 800000 in
def MovingDDEAsymptoticCertificateOnSource
    (H : Section13HatLayers) (sign : ErrorSign) (d M : ℝ) : Prop :=
  ∃ D₀ : ℝ, 1 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
    M ≤ sourceSigma D d ∧
    (∀ t, M ≤ t → t ≤ (Real.log D) ^ (1 / d) →
      t ≤ sourceSigma D d →
      weightedHat H sign t * perturbationSlope D d 0 t ≤
        t * H.T sign.opposite (t - 1) *
          ((t ^ d / Real.log D) / (1 + t ^ d / Real.log D))) ∧
    (∀ t, (Real.log D) ^ (1 / d) < t → t ≤ sourceSigma D d →
      weightedHat H sign t * perturbationSlope D d 0 t ≤
        t * H.T sign.opposite (t - 1) *
          ((t ^ d / Real.log D) / (1 + t ^ d / Real.log D)))

set_option maxHeartbeats 800000 in
private lemma slope_le_log
    {D d t : ℝ} (hlog : 0 < Real.log D) (hd : 0 ≤ d) (ht : 0 < t) :
    perturbationSlope D d 0 t ≤
      (d + 1) * Real.log (1 + t ^ d / Real.log D) := by
  exact moving_perturbationSlope_le_log hlog hd ht

set_option maxHeartbeats 800000 in
private lemma below_cutoff_z_le_one
    {D d t : ℝ} (hlog : 0 < Real.log D) (hd : 0 < d) (ht : 0 < t)
    (hcut : t ≤ (Real.log D) ^ (1 / d)) :
    t ^ d / Real.log D ≤ 1 := by
  exact moving_below_cutoff_z_le_one hlog hd ht hcut

set_option maxHeartbeats 800000 in
private lemma above_cutoff_one_lt_z
    {D d t : ℝ} (hlog : 0 < Real.log D) (hd : 0 < d)
    (hcut : (Real.log D) ^ (1 / d) < t) :
    1 < t ^ d / Real.log D := by
  exact moving_above_cutoff_one_lt_z hlog hd hcut

set_option maxHeartbeats 800000 in
theorem movingDDEAsymptoticCertificateOnSource_of_proposition131_ratioOnSource
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    (sign : ErrorSign) {d M : ℝ}
    (hratio : Proposition131MovingDelayedCurrentRatioOnSource H sign d M) :
    MovingDDEAsymptoticCertificateOnSource H sign d M := by
  rcases hratio with ⟨hd, hM, D₀, hD₀, hratio⟩
  let Dm : ℝ := Real.exp (M ^ d)
  have hDm : 1 < Dm := by
    dsimp [Dm]
    exact Real.one_lt_exp_iff.mpr (Real.rpow_pos_of_pos (by linarith) _)
  let D₁ : ℝ := max D₀ Dm
  refine ⟨D₁, hD₀.trans_le (le_max_left _ _), ?_⟩
  intro D hD
  have hD₀D : D₀ ≤ D := (le_max_left D₀ Dm).trans hD
  have hDmD : Dm ≤ D := (le_max_right D₀ Dm).trans hD
  have hD1 : 1 < D := hD₀.trans_le hD₀D
  have hlog : 0 < Real.log D := Real.log_pos hD1
  have hMdlog : M ^ d ≤ Real.log D := by
    have hm := Real.log_le_log (Real.exp_pos (M ^ d)) hDmD
    simpa [Dm] using hm
  have hMcut : M ≤ (Real.log D) ^ (1 / d) := by
    have hp := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith : 0 ≤ M) d)
      hMdlog (by positivity : 0 ≤ 1 / d)
    have hc : (M ^ d) ^ (1 / d) = M := by
      rw [← Real.rpow_mul (by linarith : 0 ≤ M)]
      have : d * (1 / d) = 1 := by field_simp
      rw [this, Real.rpow_one]
    rwa [hc] at hp
  rcases hratio D hD₀D with ⟨hMσ, hratioD⟩
  refine ⟨hMσ, ?_, ?_⟩
  · intro t hMt hcut htσ
    have ht : 0 < t := by linarith
    let z : ℝ := t ^ d / Real.log D
    let W : ℝ := weightedHat H sign t
    let A : ℝ := t * H.T sign.opposite (t - 1)
    have hz0 : 0 ≤ z := div_nonneg (Real.rpow_nonneg ht.le _) hlog.le
    have hz1 : z ≤ 1 := below_cutoff_z_le_one hlog hd ht hcut
    have hb : 0 < 1 + z := by linarith
    have hW0 : 0 ≤ W := by
      dsimp [W, weightedHat]
      exact mul_nonneg (sq_nonneg t) (hH.positive sign t ht).le
    have hratioRaw := hratioD t hMt htσ
    have hratioOne : 2 * ((d + 1) * W) ≤ A := by
      dsimp [z, W, A] at hratioRaw ⊢
      calc
        2 * ((d + 1) * weightedHat H sign t) =
            2 * (d + 1) * 1 * weightedHat H sign t := by ring
        _ ≤ 2 * (d + 1) * max 1
            (Real.log (1 + t ^ d / Real.log D)) * weightedHat H sign t := by
              gcongr
              exact le_max_left _ _
        _ ≤ t * H.T sign.opposite (t - 1) := hratioRaw
    have hden : (d + 1) * W * (1 + z) ≤ A := by
      have hx0 : 0 ≤ (d + 1) * W := mul_nonneg (by linarith) hW0
      nlinarith
    have hs := slope_le_log hlog hd.le ht
    have hlogz : Real.log (1 + z) ≤ z := by
      linarith [Real.log_le_sub_one_of_pos hb]
    have hsW : W * perturbationSlope D d 0 t ≤ (d + 1) * W * z := by
      calc
        W * perturbationSlope D d 0 t ≤
            W * ((d + 1) * Real.log (1 + z)) := by
              apply mul_le_mul_of_nonneg_left _ hW0
              simpa [z] using hs
        _ ≤ W * ((d + 1) * z) := by gcongr
        _ = (d + 1) * W * z := by ring
    calc
      weightedHat H sign t * perturbationSlope D d 0 t ≤
          (d + 1) * weightedHat H sign t * (t ^ d / Real.log D) := hsW
      _ ≤ t * H.T sign.opposite (t - 1) *
          ((t ^ d / Real.log D) / (1 + t ^ d / Real.log D)) := by
            change (d + 1) * W * z ≤ A * (z / (1 + z))
            rw [show A * (z / (1 + z)) = (A * z) / (1 + z) by ring]
            apply (le_div_iff₀ hb).2
            have hm := mul_le_mul_of_nonneg_right hden hz0
            nlinarith
  · intro t hcut htσ
    have ht : 0 < t := (Real.rpow_pos_of_pos hlog _).trans hcut
    have hMt : M ≤ t := hMcut.trans hcut.le
    let z : ℝ := t ^ d / Real.log D
    let W : ℝ := weightedHat H sign t
    let A : ℝ := t * H.T sign.opposite (t - 1)
    have hz1 : 1 < z := by dsimp [z]; exact above_cutoff_one_lt_z hlog hd hcut
    have hb : 0 < 1 + z := by linarith
    have hW0 : 0 ≤ W := by
      dsimp [W, weightedHat]
      exact mul_nonneg (sq_nonneg t) (hH.positive sign t ht).le
    have hA0 : 0 ≤ A := by
      dsimp [A]
      exact (mul_pos ht (hH.positive sign.opposite (t - 1) (by linarith))).le
    have hratioRaw := hratioD t hMt htσ
    have hratioLog : 2 * ((d + 1) * Real.log (1 + z) * W) ≤ A := by
      dsimp [z, W, A] at hratioRaw ⊢
      calc
        2 * ((d + 1) * Real.log (1 + t ^ d / Real.log D) * weightedHat H sign t) =
            2 * (d + 1) * Real.log (1 + t ^ d / Real.log D) * weightedHat H sign t := by ring
        _ ≤ 2 * (d + 1) * max 1
            (Real.log (1 + t ^ d / Real.log D)) * weightedHat H sign t := by
              gcongr
              exact le_max_right _ _
        _ ≤ t * H.T sign.opposite (t - 1) := hratioRaw
    have hhalf : (1 / 2 : ℝ) ≤ z / (1 + z) := by
      apply (le_div_iff₀ hb).2
      linarith
    have hs := slope_le_log hlog hd.le ht
    have hsW : W * perturbationSlope D d 0 t ≤
        (d + 1) * Real.log (1 + z) * W := by
      calc
        W * perturbationSlope D d 0 t ≤
            W * ((d + 1) * Real.log (1 + z)) := by
              apply mul_le_mul_of_nonneg_left _ hW0
              simpa [z] using hs
        _ = (d + 1) * Real.log (1 + z) * W := by ring
    dsimp [z, W, A] at hsW hratioLog hhalf ⊢
    calc
      weightedHat H sign t * perturbationSlope D d 0 t ≤
          (d + 1) * Real.log (1 + t ^ d / Real.log D) * weightedHat H sign t := hsW
      _ ≤ (1 / 2) * (t * H.T sign.opposite (t - 1)) := by linarith
      _ ≤ t * H.T sign.opposite (t - 1) *
          ((t ^ d / Real.log D) / (1 + t ^ d / Real.log D)) := by
            nlinarith

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiFixedGapRpowMargin
section

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

lemma fixedGap_rpow_margin
    {gap M : ℝ} (hgap0 : 0 < gap) (hgap1 : gap < 1) (hM : 4 ≤ M) :
    (1 - 1 / (M + 2)) ^ (gap / 2) < 1 - gap / (4 * M) := by
  let base : ℝ := 1 - 1 / (M + 2)
  let exponent : ℝ := gap / 2
  have hMpos : 0 < M := by linarith
  have hMp2 : 0 < M + 2 := by linarith
  have hbase0 : 0 < base := by
    dsimp [base]
    exact sub_pos.mpr ((div_lt_one hMp2).mpr (by linarith))
  have hexponent0 : 0 ≤ exponent := by dsimp [exponent]; positivity
  have hexponent1 : exponent ≤ 1 := by dsimp [exponent]; linarith
  have hamgm := Real.geom_mean_le_arith_mean2_weighted
    hexponent0 (sub_nonneg.mpr hexponent1) hbase0.le (by norm_num : (0 : ℝ) ≤ 1)
    (show exponent + (1 - exponent) = 1 by ring)
  have hlinear : base ^ exponent ≤ 1 - gap / (2 * (M + 2)) := by
    simp only [Real.one_rpow, mul_one] at hamgm
    dsimp [base, exponent] at hamgm ⊢
    convert hamgm using 1; field_simp [ne_of_gt hMp2]; ring
  have hstrict : 1 - gap / (2 * (M + 2)) < 1 - gap / (4 * M) := by
    rw [sub_lt_sub_iff_left]
    rw [div_lt_div_iff₀ (mul_pos (by norm_num) hMpos) (mul_pos (by norm_num) hMp2)]
    nlinarith
  simpa [base, exponent] using hlinear.trans_lt hstrict

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiMovingSigmaElementaryHead
section

open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 800000 in
theorem exists_sourceSigma_fixed_lower_threshold
    (d L : ℝ) (hd : 0 ≤ d) :
    ∃ D₀ : ℝ, 1 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D → L ≤ sourceSigma D d := by
  let X : ℝ := max 1 L
  have hX1 : 1 ≤ X := le_max_left _ _
  have hLX : L ≤ X := le_max_right _ _
  have hXpos : 0 < X := zero_lt_one.trans_le hX1
  let D₀ : ℝ := Real.exp (Real.exp X)
  have hD₀ : 1 < D₀ := Real.one_lt_exp_iff.mpr (Real.exp_pos X)
  refine ⟨D₀, hD₀, ?_⟩
  intro D hD
  have hDpos : 0 < D := (Real.exp_pos (Real.exp X)).trans_le hD
  have hlogD : Real.exp X ≤ Real.log D :=
    (Real.le_log_iff_exp_le hDpos).2 hD
  have hlogD1 : 1 ≤ Real.log D :=
    (Real.one_le_exp hXpos.le).trans hlogD
  have hpow1 : 1 ≤ (Real.log D) ^ (1 / d) := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hlogD1
        (by positivity : 0 ≤ 1 / d)
  have hlog27D : Real.log (27 * D) = Real.log 27 + Real.log D := by
    rw [Real.log_mul (by norm_num : (27 : ℝ) ≠ 0) (ne_of_gt hDpos)]
  have hinner : Real.exp X ≤ Real.log (27 * D) := by
    rw [hlog27D]
    have hlog27 : 0 ≤ Real.log (27 : ℝ) := (Real.log_pos (by norm_num)).le
    linarith
  have hll : X ≤ Real.log (Real.log (27 * D)) := by
    rw [← Real.log_exp X]
    exact Real.log_le_log (Real.exp_pos X) hinner
  unfold sourceSigma
  have hll0 : 0 ≤ Real.log (Real.log (27 * D)) := hXpos.le.trans hll
  calc
    L ≤ X := hLX
    _ ≤ Real.log (Real.log (27 * D)) := hll
    _ ≤ (Real.log D) ^ (1 / d) * Real.log (Real.log (27 * D)) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hpow1 hll0

set_option maxHeartbeats 800000 in
private lemma one_le_fixed_perturbation
    {cutoff exponent point : ℝ}
    (hlog : 0 ≤ Real.log cutoff) (hpoint : 0 ≤ point) :
    1 ≤ perturbation cutoff exponent 0 point := by
  unfold perturbation
  simp only [add_zero]
  apply Real.one_le_rpow
  · exact le_add_of_nonneg_right
      (div_nonneg (Real.rpow_nonneg hpoint _) hlog)
  · exact hpoint

set_option maxHeartbeats 800000 in
theorem fixedCompactPerturbationContract
    {d M : ℝ} (_hd : 0 ≤ d) (hM : 4 ≤ M) :
    FixedCompactPerturbationContract d M := by
  have htpos : 0 < M + 2 := by linarith
  have hev : ∀ᶠ D : ℝ in atTop, perturbation D d 0 (M + 2) < 2 :=
    (tendsto_order.1 (tendsto_fixed_perturbation d (M + 2))).2 2 (by norm_num)
  obtain ⟨D₁, hD₁⟩ := (eventually_atTop.1 hev)
  let D₀ : ℝ := max 2 D₁
  refine ⟨D₀, by dsimp [D₀]; linarith [le_max_left (2 : ℝ) D₁], ?_⟩
  intro D hD sign s hs hsM
  have hD₁D : D₁ ≤ D := (le_max_right (2 : ℝ) D₁).trans hD
  have hD1 : 1 < D := by dsimp [D₀] at hD; linarith [le_max_left (2 : ℝ) D₁]
  have hlog : 0 < Real.log D := Real.log_pos hD1
  have hspos : 0 < s := by
    cases sign <;> simp [ErrorSign.epsilon] at hs <;> linarith
  have hs1 : 1 < s := by
    cases sign <;> simp [ErrorSign.epsilon] at hs <;> linarith
  have hPs : 1 ≤ perturbation D d 0 s :=
    one_le_fixed_perturbation hlog.le hspos.le
  calc
    perturbation D d 0 (M + 2) ≤ 2 := (hD₁ D hD₁D).le
    _ ≤ 2 * perturbation D d 0 s := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hPs (by norm_num : (0 : ℝ) ≤ 2)

set_option maxHeartbeats 800000 in
private lemma fixed_gap_rpow_margin
    {gap M : ℝ} (hgap0 : 0 < gap) (hgap1 : gap < 1) (hM : 4 ≤ M) :
    (1 - 1 / (M + 2)) ^ (gap / 2) < 1 - gap / (4 * M) := by
  exact fixedGap_rpow_margin hgap0 hgap1 hM

set_option maxHeartbeats 800000 in
theorem lemma133WeightedHeadContract_corrected
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    {d Δ M : ℝ} (hd : 0 ≤ d) (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hM : 4 ≤ M) :
    Lemma133WeightedHeadContract H d Δ (1 - Δ) M := by
  let gap : ℝ := 1 - Δ
  let θ : ℝ := gap / 2
  let a : ℝ := (1 - 1 / (M + 2)) ^ θ
  let R : ℝ := 1 - gap / (4 * M)
  have hgap0 : 0 < gap := by dsimp [gap]; linarith
  have hgap1 : gap < 1 := by dsimp [gap]; linarith
  have ha0 : 0 < a := by
    dsimp [a, θ]
    apply Real.rpow_pos_of_pos
    have hMp2 : 0 < M + 2 := by linarith
    exact sub_pos.mpr ((div_lt_one hMp2).mpr (by linarith))
  have haR : a < R := by
    simpa [a, θ, R, gap] using fixed_gap_rpow_margin hgap0 hgap1 hM
  have hR0 : 0 < R := ha0.trans haR
  let q : ℝ := (R + a) / (2 * a)
  let k : ℝ := (R + a) / (2 * R)
  have hq1 : 1 < q := by dsimp [q]; rw [lt_div_iff₀ (mul_pos (by norm_num) ha0)]; nlinarith
  have hk1 : k < 1 := by dsimp [k]; rw [div_lt_one (mul_pos (by norm_num) hR0)]; nlinarith
  have hqa : q * a = (R + a) / 2 := by dsimp [q]; field_simp [ne_of_gt ha0]
  have hkR : k * R = (R + a) / 2 := by dsimp [k]; field_simp [ne_of_gt hR0]
  have hpertEv : ∀ᶠ D : ℝ in atTop, perturbation D d 0 (M + 2) < q :=
    (tendsto_order.1 (tendsto_fixed_perturbation d (M + 2))).2 q hq1
  obtain ⟨Dp, hDpEv⟩ := eventually_atTop.1 hpertEv
  have hweightEv : ∀ᶠ σ : ℝ in atTop, k < (1 - 1 / σ) ^ gap :=
    (tendsto_order.1 (tendsto_source_weight gap)).1 k hk1
  obtain ⟨S, hSEv⟩ := eventually_atTop.1 hweightEv
  obtain ⟨Ds, hDs1, hsource⟩ :=
    exists_sourceSigma_fixed_lower_threshold d S hd
  let D₀ : ℝ := max (max 2 Dp) Ds
  have hD₀1 : 1 < D₀ := by
    dsimp [D₀]
    have htwo : (2 : ℝ) ≤ max 2 Dp := le_max_left _ _
    have hinner : max 2 Dp ≤ max (max 2 Dp) Ds := le_max_left _ _
    linarith
  refine ⟨D₀, hD₀1, ?_⟩
  intro D hD sign s hs hsM
  have hDpD : Dp ≤ D :=
    (le_max_right (2 : ℝ) Dp).trans ((le_max_left (max 2 Dp) Ds).trans hD)
  have hDsD : Ds ≤ D := (le_max_right (max 2 Dp) Ds).trans hD
  have hD1 : 1 < D := by
    have : (2 : ℝ) ≤ D := (le_max_left (2 : ℝ) Dp).trans
      ((le_max_left (max 2 Dp) Ds).trans hD)
    linarith
  have hlog : 0 < Real.log D := Real.log_pos hD1
  have hσS : S ≤ sourceSigma D d := hsource D hDsD
  have hK : k < (1 - 1 / sourceSigma D d) ^ gap := hSEv _ hσS
  have hP : perturbation D d 0 (M + 2) < q := hDpEv D hDpD
  have hfactor : perturbation D d 0 (M + 2) * a <
      (1 - 1 / sourceSigma D d) ^ gap * R := by
    calc
      perturbation D d 0 (M + 2) * a < q * a :=
        mul_lt_mul_of_pos_right hP ha0
      _ = k * R := hqa.trans hkR.symm
      _ < (1 - 1 / sourceSigma D d) ^ gap * R :=
        mul_lt_mul_of_pos_right hK hR0
  have hspos : 0 < s := by
    cases sign <;> simp [ErrorSign.epsilon] at hs <;> linarith
  have hs1 : 1 < s := by
    cases sign <;> simp [ErrorSign.epsilon] at hs <;> linarith
  have hPs : 1 ≤ perturbation D d 0 s :=
    one_le_fixed_perturbation hlog.le hspos.le
  have htail := lemma13_3_weightedTail_strict_closedRange hH sign
    (show 0 ≤ θ by dsimp [θ]; positivity) hs (show s ≤ M + 2 by linarith)
  have hqcont := continuousOn_qD_Icc_of_contract (d := d) hH sign.opposite hD1
    hs1 (σ := M + 2) (Δ := Δ)
  have htailcont : ContinuousOn (hatTailIntegrand H sign) (Icc s (M + 2)) := by
    apply continuousOn_id.mul
    exact (hH.continuous sign.opposite).comp
      (continuousOn_id.sub continuousOn_const) (by
        intro t ht
        exact sub_pos.mpr (hs1.trans_le ht.1))
  have hratio : ContinuousOn (fun t : ℝ => (t - 1) / t) (Icc s (M + 2)) :=
    (continuousOn_id.sub continuousOn_const).div continuousOn_id (by
      intro t ht
      exact ne_of_gt (hspos.trans_le ht.1))
  have hwcont : ContinuousOn
      (fun t : ℝ => ((t - 1) / t) ^ θ * hatTailIntegrand H sign t)
      (Icc s (M + 2)) := by
    apply (hratio.rpow continuousOn_const _).mul htailcont
    intro t ht
    left
    exact ne_of_gt (div_pos (sub_pos.mpr (hs1.trans_le ht.1)) (hspos.trans_le ht.1))
  let K : ℝ := (1 - 1 / sourceSigma D d) ^ gap
  let C : ℝ := K * R * perturbation D d 0 s
  have hk0 : 0 < k := by
    dsimp [k]
    positivity
  have hKpos : 0 < K := by simpa [K] using hk0.trans hK
  have hK0 : 0 ≤ K := hKpos.le
  have hCpos : 0 < C := by
    dsimp [C]
    exact mul_pos (mul_pos hKpos hR0)
      (lt_of_lt_of_le zero_lt_one hPs)
  have hpoint : ∀ t ∈ Icc s (M + 2),
      qD H sign.opposite D d Δ t ≤
        C * (((t - 1) / t) ^ θ * hatTailIntegrand H sign t) := by
    intro t ht
    have ht1 : 1 < t := by linarith [ht.1]
    have ht0 : 0 < t := zero_lt_one.trans ht1
    have htm0 : 0 < t - 1 := sub_pos.mpr ht1
    have htM : t ≤ M + 2 := ht.2
    have htd : t ^ d ≤ (M + 2) ^ d :=
      Real.rpow_le_rpow ht0.le htM hd
    have hbase : 1 + t ^ d / Real.log D ≤ 1 + (M + 2) ^ d / Real.log D := by
      exact add_le_add le_rfl (div_le_div_of_nonneg_right htd hlog.le)
    have hbase0 : 1 ≤ 1 + t ^ d / Real.log D := by
      have : 0 ≤ t ^ d / Real.log D :=
        div_nonneg (Real.rpow_nonneg ht0.le _) hlog.le
      linarith
    have hbaseM0 : 0 ≤ 1 + (M + 2) ^ d / Real.log D := by
      have : 0 ≤ (M + 2) ^ d / Real.log D :=
        div_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ M + 2) _) hlog.le
      linarith
    have houter : (1 + t ^ d / Real.log D) ^ (t - 1) ≤
        perturbation D d 0 (M + 2) := by
      calc
        (1 + t ^ d / Real.log D) ^ (t - 1) ≤
            (1 + (M + 2) ^ d / Real.log D) ^ (t - 1) :=
          Real.rpow_le_rpow (zero_le_one.trans hbase0) hbase (by linarith)
        _ ≤ (1 + (M + 2) ^ d / Real.log D) ^ (M + 2) :=
          Real.rpow_le_rpow_of_exponent_le (hbase0.trans hbase) (by linarith)
        _ = perturbation D d 0 (M + 2) := by simp [perturbation]
    let b : ℝ := (t - 1) / t
    have hb0 : 0 < b := div_pos htm0 ht0
    have hbM : b ≤ 1 - 1 / (M + 2) := by
      dsimp [b]
      calc
        (t - 1) / t = 1 - 1 / t := by field_simp [ne_of_gt ht0]
        _ ≤ 1 - 1 / (M + 2) := by
          gcongr
    have hbpow : b ^ θ ≤ a := by
      dsimp [a]
      exact Real.rpow_le_rpow hb0.le hbM (by dsimp [θ]; positivity)
    have hsmall : (1 + t ^ d / Real.log D) ^ (t - 1) * b ^ θ ≤
        perturbation D d 0 (M + 2) * a :=
      mul_le_mul houter hbpow (Real.rpow_nonneg hb0.le _) (by
        rw [perturbation]
        simpa only [add_zero] using Real.rpow_nonneg hbaseM0 (M + 2))
    have hbudget : perturbation D d 0 (M + 2) * a < C := by
      dsimp [C]
      calc
        perturbation D d 0 (M + 2) * a < K * R := by simpa [K] using hfactor
        _ = K * R * 1 := by ring
        _ ≤ K * R * perturbation D d 0 s :=
          mul_le_mul_of_nonneg_left hPs (mul_nonneg hK0 hR0.le)
    have htail0 : 0 ≤ hatTailIntegrand H sign t :=
      (mul_pos ht0 (hH.positive sign.opposite (t - 1) htm0)).le
    have hfac :
        (1 + t ^ d / Real.log D) ^ (t - 1) * b ^ gap ≤ C * b ^ θ := by
      have hsplit : b ^ gap = b ^ θ * b ^ θ := by
        rw [← Real.rpow_add hb0]
        congr 1
        dsimp [θ]
        ring
      rw [hsplit]
      calc
        (1 + t ^ d / Real.log D) ^ (t - 1) * (b ^ θ * b ^ θ) =
            ((1 + t ^ d / Real.log D) ^ (t - 1) * b ^ θ) * b ^ θ := by ring
        _ ≤ (perturbation D d 0 (M + 2) * a) * b ^ θ :=
          mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hb0.le _)
        _ ≤ C * b ^ θ :=
          mul_le_mul_of_nonneg_right hbudget.le (Real.rpow_nonneg hb0.le _)
    calc
      qD H sign.opposite D d Δ t =
          ((1 + t ^ d / Real.log D) ^ (t - 1) * b ^ gap) *
            hatTailIntegrand H sign t := by
        simp only [qD, Section13HatLayers.kappaHat]
        norm_num [Real.rpow_one]
        dsimp [b, gap, hatTailIntegrand]
        rw [show t / (t - 1) = ((t - 1) / t)⁻¹ by rw [inv_div],
          Real.inv_rpow (div_pos htm0 ht0).le, ← Real.rpow_neg (div_pos htm0 ht0).le]
        rw [show 1 - Δ = 1 + (-Δ) by ring,
          Real.rpow_add (div_pos htm0 ht0), Real.rpow_one]
        field_simp [ne_of_gt ht0, ne_of_gt htm0]

      _ ≤ (C * b ^ θ) * hatTailIntegrand H sign t :=
        mul_le_mul_of_nonneg_right hfac htail0
      _ = C * (b ^ θ * hatTailIntegrand H sign t) := by ring
  have hmono : (∫ t in s..M + 2, qD H sign.opposite D d Δ t) ≤
      ∫ t in s..M + 2, C * (((t - 1) / t) ^ θ * hatTailIntegrand H sign t) :=
    intervalIntegral.integral_mono_on (by linarith)
      (hqcont.intervalIntegrable_of_Icc (by linarith))
      ((continuousOn_const.mul hwcont).intervalIntegrable_of_Icc (by linarith)) hpoint
  apply le_of_lt
  calc
    (∫ t in s..M + 2, qD H sign.opposite D d Δ t) ≤
        ∫ t in s..M + 2, C * (((t - 1) / t) ^ θ * hatTailIntegrand H sign t) := hmono
    _ = C * (∫ t in s..M + 2,
        ((t - 1) / t) ^ θ * hatTailIntegrand H sign t) :=
      by rw [intervalIntegral.integral_const_mul]
    _ < C * weightedHat H sign s := mul_lt_mul_of_pos_left htail hCpos
    _ = (1 - 1 / sourceSigma D d) ^ (1 - Δ) *
        (1 - (1 - Δ) / (4 * M)) * lambda H sign D d 0 s := by
      rw [lambda_eq_perturb_mul_weightedHat]
      dsimp [C, K, R, gap]
      simp only [perturbation, add_zero]
      ring

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiCutoffClaim146iiiSanitized
section

open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

open BridgeAssembly CutoffCorrectedRatio SourceClaim146AssemblyNext

set_option maxHeartbeats 1200000 in
def SourceCutoffLogDomination
    (K A d M : ℝ) : Prop :=
  0 < d ∧ 1 < M ∧
  ∃ D₀ : ℝ, 1 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
    M ≤ sourceSigma D d ∧ ∀ t : ℝ, M ≤ t → t ≤ sourceSigma D d →
      2 * (d + 1) * K ^ 2 * A *
          max 1 (Real.log (1 + t ^ d / Real.log D)) ≤
        Real.log (Real.exp 1 * t)

set_option maxHeartbeats 1200000 in
private lemma source_bridge_K_opposite_rfl
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    (sign : ErrorSign) :
    (section13_bridgeAtThree hH sign.opposite).K =
      (section13_bridgeAtThree hH sign).K := rfl

set_option maxHeartbeats 1200000 in
theorem exists_sourceCutoffLogDomination
    {K A d : ℝ} (hd : 0 < d) (hK : 1 ≤ K) (hA : 1 ≤ A) :
    ∃ M : ℝ, SourceCutoffLogDomination K A d M := by
  let C := 2 * (d + 1) * K ^ 2 * A
  have hC : 0 < C := by dsimp [C]; positivity
  let e := min (d / 2) (1 / (4 * C))
  have he : 0 < e := lt_min (by positivity) (by positivity)
  have hed : e < d := (min_le_left _ _).trans_lt (by linarith)
  have heC : C * e ≤ 1 / 4 := by
    calc
      C * e ≤ C * (1 / (4 * C)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le
      _ = 1 / 4 := by field_simp
  let q := d - e
  have hq : 0 < q := sub_pos.mpr hed
  let r := 1 / q - 1 / d
  have hr : 0 < r := by
    dsimp [r]
    exact sub_pos.mpr (one_div_lt_one_div_of_lt hq (by dsimp [q]; linarith))
  let X := max 2 (max (Real.log 27) ((4 / r) ^ (1 / (r / 2))))
  let M := Real.exp (4 * C + 1)
  have hM : 1 < M := Real.one_lt_exp_iff.mpr (by positivity)
  obtain ⟨D₁, hD₁, hlower⟩ := exists_sourceSigma_fixed_lower_threshold d M hd.le
  refine ⟨M, hd, hM, max D₁ (Real.exp X), hD₁.trans_le (le_max_left _ _), ?_⟩
  intro D hD
  refine ⟨hlower D ((le_max_left _ _).trans hD), ?_⟩
  have hDX : Real.exp X ≤ D := (le_max_right _ _).trans hD
  have hDpos : 0 < D := (Real.exp_pos X).trans_le hDX
  have hX : X ≤ Real.log D := (Real.le_log_iff_exp_le hDpos).mpr hDX
  let x := Real.log D
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hX
  have hx : 0 < x := by linarith
  have hx27 : Real.log 27 ≤ x :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hxroot : (4 / r) ^ (1 / (r / 2)) ≤ x :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  have hxpow : 4 / r ≤ x ^ (r / 2) := by
    apply (Real.rpow_inv_le_iff_of_pos (by positivity) hx.le (by positivity)).mp
    simpa only [one_div] using hxroot
  -- A positive power absorbs the iterated logarithm at the actual source cutoff.
  have hlog : 2 * Real.log x ≤ x ^ r := by
    calc
      2 * Real.log x ≤ 2 * (x ^ (r / 2) / (r / 2)) :=
        mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hx.le (by positivity)) (by norm_num)
      _ = (4 / r) * x ^ (r / 2) := by ring
      _ ≤ x ^ (r / 2) * x ^ (r / 2) :=
        mul_le_mul_of_nonneg_right hxpow (Real.rpow_nonneg hx.le _)
      _ = x ^ r := by rw [← Real.rpow_add hx]; congr 1; ring
  have hinner : Real.log (27 * D) = Real.log 27 + x :=
    Real.log_mul (by norm_num) hDpos.ne'
  have hinnerpos : 0 < Real.log (27 * D) := by
    rw [hinner]
    exact add_pos (Real.log_pos (by norm_num)) hx
  have hll : Real.log (Real.log (27 * D)) ≤ x ^ r := by
    calc
      Real.log (Real.log (27 * D)) ≤ Real.log (2 * x) :=
        Real.log_le_log hinnerpos (by rw [hinner]; linarith)
      _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hx.ne'
      _ ≤ 2 * Real.log x := by
        have := Real.log_le_log (by norm_num : (0:ℝ) < 2) hx2
        linarith
      _ ≤ x ^ r := hlog
  have hsigma : sourceSigma D d ≤ x ^ (1 / q) := by
    calc
      sourceSigma D d ≤ x ^ (1 / d) * x ^ r := by
        simpa only [sourceSigma] using
          mul_le_mul_of_nonneg_left hll (Real.rpow_nonneg hx.le _)
      _ = x ^ (1 / q) := by
        rw [← Real.rpow_add hx]
        congr 1
        dsimp [r]
        ring
  intro t ht hts
  have ht1 : 1 < t := hM.trans_le ht
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hlt : 4 * C + 1 ≤ Real.log t := (Real.le_log_iff_exp_le ht0).mpr ht
  have hlogt : 0 ≤ Real.log t := (Real.log_pos ht1).le
  have htpow : t ^ q ≤ x := by
    have := Real.rpow_le_rpow ht0.le (hts.trans hsigma) hq.le
    simpa only [← Real.rpow_mul hx.le, one_div_mul_cancel hq.ne', Real.rpow_one] using this
  have hratio : t ^ d / Real.log D ≤ t ^ e := by
    apply (div_le_iff₀ hx).mpr
    calc
      t ^ d = t ^ e * t ^ q := by
        rw [← Real.rpow_add ht0]
        congr 1
        dsimp [q]
        ring
      _ ≤ t ^ e * x := mul_le_mul_of_nonneg_left htpow (Real.rpow_nonneg ht0.le _)
  have hte : 1 ≤ t ^ e := Real.one_le_rpow ht1.le he.le
  have hlogratio : Real.log (1 + t ^ d / Real.log D) ≤ Real.log 2 + e * Real.log t := by
    calc
      Real.log (1 + t ^ d / Real.log D) ≤ Real.log (2 * t ^ e) :=
        Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 2 + e * Real.log t := by
        rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos ht0 e).ne', Real.log_rpow ht0]
  have hC1 : C ≤ Real.log t := by linarith only [hlt, hC]
  have hClog : C * Real.log (1 + t ^ d / Real.log D) ≤ Real.log t := by
    have hce := mul_le_mul_of_nonneg_right heC hlogt
    have hcb := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)) hC.le
    have hmain := mul_le_mul_of_nonneg_left hlogratio hC.le
    linarith only [hce, hcb, hmain, hlt, hlogt]
  change C * max 1 (Real.log (1 + t ^ d / Real.log D)) ≤ _
  rw [mul_max_of_nonneg _ _ hC.le, mul_one]
  have hmax := max_le hC1 hClog
  rw [Real.log_mul (Real.exp_ne_zero 1) ht0.ne', Real.log_exp]
  exact hmax.trans (le_add_of_nonneg_left zero_le_one)

set_option maxHeartbeats 1200000 in
theorem proposition131MovingDelayedCurrentRatioOnSource_mono
    {H : Section13HatLayers} (sign : ErrorSign) {d M₀ M : ℝ} (hd : 0 < d)
    (hM : M₀ ≤ M)
    (hratio : Proposition131MovingDelayedCurrentRatioOnSource H sign d M₀) :
    Proposition131MovingDelayedCurrentRatioOnSource H sign d M := by
  rcases hratio with ⟨hd', hM₀1, D₀, hD₀, hratio⟩
  obtain ⟨Ds, hDs, hsource⟩ :=
    exists_sourceSigma_fixed_lower_threshold d M hd.le
  refine ⟨hd', lt_of_lt_of_le hM₀1 hM, max D₀ Ds, hD₀.trans_le (le_max_left _ _), ?_⟩
  intro D hD
  have hD₀D : D₀ ≤ D := (le_max_left D₀ Ds).trans hD
  have hDsD : Ds ≤ D := (le_max_right D₀ Ds).trans hD
  rcases hratio D hD₀D with ⟨hM₀σ, hratioD⟩
  refine ⟨hsource D hDsD, ?_⟩
  intro t hMt htσ
  exact hratioD t (hM.trans hMt) htσ

set_option maxHeartbeats 1200000 in
theorem exists_ratioOnSource_of_cutoffMajorant
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    (sign : ErrorSign) {d : ℝ} (hd : 0 < d)
    (majorant : CutoffMajorant (section13_bridgeAtThree hH sign).Qhat) :
    ∃ M : ℝ, Proposition131MovingDelayedCurrentRatioOnSource H sign d M := by
  let B := section13_bridgeAtThree hH sign
  let Bopp := section13_bridgeAtThree hH sign.opposite
  obtain ⟨Mlog, hlog⟩ :=
    exists_sourceCutoffLogDomination hd B.one_le_K majorant.one_le_A
  rcases hlog with ⟨_, hMlog, Dlog, hDlog, hlogD⟩
  let M : ℝ := max majorant.cutoff Mlog
  obtain ⟨Ds, hDs, hsource⟩ :=
    exists_sourceSigma_fixed_lower_threshold d M hd.le
  let D₀ : ℝ := max Dlog Ds
  have hM1 : 1 < M := lt_of_lt_of_le hMlog (le_max_right _ _)
  refine ⟨M, hd, hM1, D₀, hDlog.trans_le (le_max_left _ _), ?_⟩
  intro D hD
  have hDlogD : Dlog ≤ D := (le_max_left Dlog Ds).trans hD
  have hDsD : Ds ≤ D := (le_max_right Dlog Ds).trans hD
  refine ⟨hsource D hDsD, ?_⟩
  intro t hMt htσ
  rcases hlogD D hDlogD with ⟨_, hlogt⟩
  have hcut : majorant.cutoff ≤ t := (le_max_left _ _).trans hMt
  have hMlogt : Mlog ≤ t := (le_max_right _ _).trans hMt
  have ht3 : 3 ≤ t := by
    linarith [majorant.four_le_cutoff, hcut]
  have htm13 : 3 ≤ t - 1 := by
    nlinarith [majorant.four_le_cutoff, hcut]
  have ht0 : 0 < t := by linarith
  have hloget : 0 < Real.log (Real.exp 1 * t) := by
    have ht1 : 1 ≤ t := by linarith
    have htne : t ≠ 0 := ne_of_gt ht0
    rw [Real.log_mul (Real.exp_ne_zero 1) htne, Real.log_exp]
    linarith [Real.log_nonneg ht1]
  have hTopp0 : 0 ≤ H.T sign.opposite (t - 1) := by
    exact (hH.toSection13HatContract.positive sign.opposite (t - 1) (by linarith)).le
  have hratioT :
      H.T sign t ≤
        (B.K ^ 2 * majorant.A) / (t * Real.log (Real.exp 1 * t)) *
          H.T sign.opposite (t - 1) := by
    calc
      H.T sign t ≤ B.K * B.Qhat t := B.hat_le t ht3
      _ ≤ B.K *
            (majorant.A / (t * Real.log (Real.exp 1 * t)) * B.Qhat (t - 1)) := by
              exact mul_le_mul_of_nonneg_left
                (section10_unitShift_after_cutoff B.dde majorant hcut)
                (zero_le_one.trans B.one_le_K)
      _ ≤ B.K *
            (majorant.A / (t * Real.log (Real.exp 1 * t)) *
              (Bopp.K * H.T sign.opposite (t - 1))) := by
              apply mul_le_mul_of_nonneg_left
              exact mul_le_mul_of_nonneg_left
                (Bopp.Q_le (t - 1) htm13)
                (div_nonneg (zero_le_one.trans majorant.one_le_A)
                  (mul_nonneg ht0.le hloget.le))
              exact zero_le_one.trans B.one_le_K
      _ =
          (B.K ^ 2 * majorant.A) / (t * Real.log (Real.exp 1 * t)) *
            H.T sign.opposite (t - 1) := by
              rw [source_bridge_K_opposite_rfl hH sign]
              ring
  have hWbound :
      weightedHat H sign t ≤
        ((B.K ^ 2 * majorant.A) / Real.log (Real.exp 1 * t)) *
          (t * H.T sign.opposite (t - 1)) := by
    calc
      weightedHat H sign t =
          t ^ 2 * H.T sign t := by rfl
      _ ≤ t ^ 2 *
            (((B.K ^ 2 * majorant.A) / (t * Real.log (Real.exp 1 * t))) *
              H.T sign.opposite (t - 1)) := by
              exact mul_le_mul_of_nonneg_left hratioT (sq_nonneg t)
      _ =
          ((B.K ^ 2 * majorant.A) / Real.log (Real.exp 1 * t)) *
            (t * H.T sign.opposite (t - 1)) := by
              field_simp [ne_of_gt ht0, ne_of_gt hloget]
  have hcoef0 :
      0 ≤ 2 * (d + 1) * max 1 (Real.log (1 + t ^ d / Real.log D)) := by
    have : 0 ≤ max 1 (Real.log (1 + t ^ d / Real.log D)) := by
      linarith [le_max_left (1 : ℝ) (Real.log (1 + t ^ d / Real.log D))]
    nlinarith
  have hlogcoef :
      (2 * (d + 1) * B.K ^ 2 * majorant.A *
          max 1 (Real.log (1 + t ^ d / Real.log D))) /
        Real.log (Real.exp 1 * t) ≤ 1 := by
    apply (div_le_iff₀ hloget).2
    simpa using hlogt t hMlogt htσ
  calc
    2 * (d + 1) * max 1 (Real.log (1 + t ^ d / Real.log D)) *
        weightedHat H sign t
        ≤
          2 * (d + 1) * max 1 (Real.log (1 + t ^ d / Real.log D)) *
            (((B.K ^ 2 * majorant.A) / Real.log (Real.exp 1 * t)) *
              (t * H.T sign.opposite (t - 1))) := by
                exact mul_le_mul_of_nonneg_left hWbound hcoef0
    _ =
        (((2 * (d + 1) * B.K ^ 2 * majorant.A *
              max 1 (Real.log (1 + t ^ d / Real.log D))) /
            Real.log (Real.exp 1 * t))) *
          (t * H.T sign.opposite (t - 1)) := by ring
    _ ≤ 1 * (t * H.T sign.opposite (t - 1)) := by
      exact mul_le_mul_of_nonneg_right hlogcoef (mul_nonneg ht0.le hTopp0)
    _ = t * H.T sign.opposite (t - 1) := by ring

set_option maxHeartbeats 1200000 in
theorem exists_common_ratioOnSource_of_cutoffMajorants
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {d : ℝ} (hd : 0 < d)
    (majorant : ∀ sign, CutoffMajorant (section13_bridgeAtThree hH sign).Qhat) :
    ∃ M : ℝ, 1 < M ∧ ∀ sign,
      Proposition131MovingDelayedCurrentRatioOnSource H sign d M := by
  obtain ⟨Mplus, hplus⟩ :=
    exists_ratioOnSource_of_cutoffMajorant hH ErrorSign.plus hd (majorant ErrorSign.plus)
  obtain ⟨Mminus, hminus⟩ :=
    exists_ratioOnSource_of_cutoffMajorant hH ErrorSign.minus hd (majorant ErrorSign.minus)
  let M : ℝ := max Mplus Mminus
  have hM1 : 1 < M := by
    rcases hplus with ⟨_, hplus1, _⟩
    exact lt_of_lt_of_le hplus1 (le_max_left _ _)
  refine ⟨M, hM1, ?_⟩
  intro sign
  cases sign with
  | plus =>
      exact proposition131MovingDelayedCurrentRatioOnSource_mono ErrorSign.plus hd
        (le_max_left _ _) hplus
  | minus =>
      exact proposition131MovingDelayedCurrentRatioOnSource_mono ErrorSign.minus hd
        (le_max_right _ _) hminus

set_option maxHeartbeats 1200000 in
private noncomputable def lambdaNegDerivStrict
    (H : Section13HatLayers) (sign : ErrorSign) (D d t : ℝ) : ℝ :=
  perturbation D d 0 t *
    (t * H.T sign.opposite (t - 1) -
      weightedHat H sign t * perturbationSlope D d 0 t)

set_option maxHeartbeats 1200000 in
private lemma hasDerivAt_lambdaNegStrict
    {H : Section13HatLayers} {β D d t : ℝ}
    (hH : Section13HatContract H β) (sign : ErrorSign)
    (hlog : 0 < Real.log D) (ht0 : 0 < t)
    (ht : β + sign.epsilon < t) :
    HasDerivAt (-lambda H sign D d 0)
      (lambdaNegDerivStrict H sign D d t) t := by
  have h := (hasDerivAt_lambda_of_contract (d := d) hH sign hlog
    (show 0 < t + 0 by linarith) ht).neg
  have heq : lambdaNegDerivStrict H sign D d t =
      -(perturbation D d 0 t *
        (weightedHat H sign t * perturbationSlope D d 0 t -
          t * H.T sign.opposite (t - 1))) := by
    unfold lambdaNegDerivStrict
    ring
  rw [heq]
  simpa only [Pi.neg_apply, perturbationSlope] using h

set_option maxHeartbeats 1200000 in
private lemma qD_eq_dde_mainStrict
    {H : Section13HatLayers} {D d Δ t : ℝ} (sign : ErrorSign)
    (hlog : 0 < Real.log D) (ht : 1 < t) :
    qD H sign.opposite D d Δ t =
      (perturbation D d 0 t * (t * H.T sign.opposite (t - 1)) /
          (1 + t ^ d / Real.log D)) *
        ((t - 1) / t) ^ (1 - Δ) := by
  exact qD_eq_dde_main sign hlog ht

set_option maxHeartbeats 1200000 in
private lemma qD_le_lambdaNegDeriv_mul_weightStrict
    {H : Section13HatLayers} {β D d Δ t : ℝ}
    (_hH : Section13HatContract H β) (sign : ErrorSign)
    (hlog : 0 < Real.log D) (ht : 1 < t)
    (hasymp : weightedHat H sign t * perturbationSlope D d 0 t ≤
      t * H.T sign.opposite (t - 1) *
        ((t ^ d / Real.log D) / (1 + t ^ d / Real.log D))) :
    qD H sign.opposite D d Δ t ≤
      lambdaNegDerivStrict H sign D d t * ((t - 1) / t) ^ (1 - Δ) := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  let z : ℝ := t ^ d / Real.log D
  have hz0 : 0 ≤ z := div_nonneg (Real.rpow_nonneg ht0.le _) hlog.le
  have hb : 0 < 1 + z := by linarith
  have hmain : t * H.T sign.opposite (t - 1) / (1 + z) ≤
      t * H.T sign.opposite (t - 1) -
        weightedHat H sign t * perturbationSlope D d 0 t := by
    dsimp [z] at hasymp ⊢
    calc
      t * H.T sign.opposite (t - 1) / (1 + t ^ d / Real.log D) =
          t * H.T sign.opposite (t - 1) -
            t * H.T sign.opposite (t - 1) *
              ((t ^ d / Real.log D) / (1 + t ^ d / Real.log D)) := by
            field_simp [hb.ne']
            ring
      _ ≤ t * H.T sign.opposite (t - 1) -
            weightedHat H sign t * perturbationSlope D d 0 t := by
              exact sub_le_sub_left hasymp _
  have hp0 : 0 ≤ perturbation D d 0 t := by
    rw [perturbation]
    simpa [z] using Real.rpow_nonneg hb.le t
  have hw0 : 0 ≤ ((t - 1) / t) ^ (1 - Δ) :=
    Real.rpow_nonneg (div_pos (sub_pos.mpr ht) ht0).le _
  rw [qD_eq_dde_mainStrict sign hlog ht]
  dsimp [lambdaNegDerivStrict]
  apply mul_le_mul_of_nonneg_right _ hw0
  convert mul_le_mul_of_nonneg_left hmain hp0 using 1; ring

set_option maxHeartbeats 1200000 in
private lemma continuousOn_lambdaNegDerivStrict
    {H : Section13HatLayers} {β D d a b : ℝ}
    (hH : Section13HatContract H β) (sign : ErrorSign)
    (hlog : 0 < Real.log D) (ha : β + sign.epsilon < a) :
    ContinuousOn (lambdaNegDerivStrict H sign D d) (Icc a b) := by
  have heps : 0 ≤ sign.epsilon := by
    cases sign <;> simp [ErrorSign.epsilon]
  have ha0 : 0 < a := by linarith [hH.beta_gt_one]
  have hp : ContinuousOn (perturbation D d 0) (Icc a b) := by
    intro t ht
    exact (hasDerivAt_perturbation (d := d) hlog
      (by simpa using ha0.trans_le ht.1)).continuousAt.continuousWithinAt
  have hT : ContinuousOn (fun t => t * H.T sign.opposite (t - 1)) (Icc a b) :=
    continuousOn_id.mul ((hH.continuous sign.opposite).comp
      (continuousOn_id.sub continuousOn_const) (by
        intro t ht
        have : 1 < t := by linarith [hH.beta_gt_one, heps, ha, ht.1]
        exact sub_pos.mpr this))
  have hw : ContinuousOn (weightedHat H sign) (Icc a b) :=
    (continuousOn_id.pow 2).mul ((hH.continuous sign).mono (by
      intro t ht
      exact ha0.trans_le ht.1))
  have hs : ContinuousOn (perturbationSlope D d 0) (Icc a b) := by
    intro t ht
    have ht0 : 0 < t := ha0.trans_le ht.1
    have hden : 0 < 1 + (t + 0) ^ d / Real.log D := by
      have : 0 ≤ (t + 0) ^ d / Real.log D :=
        div_nonneg (by simpa [add_zero] using Real.rpow_nonneg (ha0.trans_le ht.1).le d) hlog.le
      linarith
    unfold perturbationSlope
    fun_prop (disch := aesop)
  exact hp.mul (hT.sub (hw.mul hs))

set_option maxHeartbeats 1200000 in
private lemma continuousOn_qD_tailStrict
    {H : Section13HatLayers} {β D d Δ s σ : ℝ}
    (hH : Section13HatContract H β) (sign : ErrorSign)
    (hD : 1 < D) (hs : 1 < s) :
    ContinuousOn (qD H sign D d Δ) (Icc s σ) := by
  exact continuousOn_qD_Icc_of_contract hH sign hD hs

set_option maxHeartbeats 1200000 in
theorem eventually_movingSigma_large_s_differential_tail_onSource_strict
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    (sign : ErrorSign) {d Δ M : ℝ}
    (hM : 4 ≤ M) (hΔ : Δ < 1)
    (hcert : MovingDDEAsymptoticCertificateOnSource H sign d M) :
    ∃ D₀ : ℝ, 1 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
      M ≤ sourceSigma D d ∧
      ∀ s : ℝ, M ≤ s → s ≤ sourceSigma D d →
        (∫ t in s..sourceSigma D d, qD H sign.opposite D d Δ t) <
          (1 - 1 / sourceSigma D d) ^ (1 - Δ) *
            lambda H sign D d 0 s := by
  rcases hcert with ⟨D₀, hD₀, hcert⟩
  refine ⟨D₀, hD₀, ?_⟩
  intro D hD
  rcases hcert D hD with ⟨hMσ, hlo, hhi⟩
  refine ⟨hMσ, ?_⟩
  intro s hs hssigma
  let σ := sourceSigma D d
  have hD1 : 1 < D := hD₀.trans_le hD
  have hlog : 0 < Real.log D := Real.log_pos hD1
  have hs2 : 2 < s := by linarith
  have hs0 : 0 < s := by linarith
  have hσ2 : 2 < σ := hs2.trans_le hssigma
  have hσ0 : 0 < σ := by linarith
  let c : ℝ := (1 - 1 / σ) ^ (1 - Δ)
  have hc0 : 0 < c := by
    apply Real.rpow_pos_of_pos
    exact sub_pos.mpr ((div_lt_one hσ0).mpr (by linarith : 1 < σ))
  have hp : 0 < 1 - Δ := sub_pos.mpr hΔ
  have hweight : ∀ t ∈ Icc s σ,
      ((t - 1) / t) ^ (1 - Δ) ≤ c := by
    intro t ht
    have ht0 : 0 < t := hs0.trans_le ht.1
    have ht1 : 1 < t := by linarith [hs2, ht.1]
    have hb0 : 0 ≤ (t - 1) / t := (div_pos (sub_pos.mpr ht1) ht0).le
    have hinv : 1 / σ ≤ 1 / t := one_div_le_one_div_of_le ht0 ht.2
    have hbase : (t - 1) / t ≤ 1 - 1 / σ := by
      calc
        (t - 1) / t = 1 - 1 / t := by field_simp [ne_of_gt ht0]
        _ ≤ 1 - 1 / σ := sub_le_sub_left hinv 1
    dsimp [c]
    exact Real.rpow_le_rpow hb0 hbase hp.le
  have hasymp : ∀ t ∈ Icc s σ,
      weightedHat H sign t * perturbationSlope D d 0 t ≤
        t * H.T sign.opposite (t - 1) *
          ((t ^ d / Real.log D) / (1 + t ^ d / Real.log D)) := by
    intro t ht
    by_cases hr : t ≤ (Real.log D) ^ (1 / d)
    · exact hlo t (hs.trans ht.1) hr ht.2
    · exact hhi t (lt_of_not_ge hr) ht.2
  have hpoint : ∀ t ∈ Icc s σ,
      qD H sign.opposite D d Δ t ≤
        c * lambdaNegDerivStrict H sign D d t := by
    intro t ht
    have ht1 : 1 < t := by linarith [hs2, ht.1]
    have hd0 :=
      qD_le_lambdaNegDeriv_mul_weightStrict (Δ := Δ) hH sign hlog ht1 (hasymp t ht)
    have hneg0 : 0 ≤ lambdaNegDerivStrict H sign D d t := by
      have hp0 : 0 ≤ perturbation D d 0 t := by
        rw [perturbation]
        apply Real.rpow_nonneg
        have : 0 ≤ t ^ d / Real.log D :=
          div_nonneg (Real.rpow_nonneg (by linarith) _) hlog.le
        have : 0 ≤ (t + 0) ^ d / Real.log D := by simpa using this
        linarith
      unfold lambdaNegDerivStrict
      apply mul_nonneg hp0
      have hzfrac : (t ^ d / Real.log D) / (1 + t ^ d / Real.log D) ≤ 1 := by
        apply (div_le_one (by
          have : 0 ≤ t ^ d / Real.log D :=
            div_nonneg (Real.rpow_nonneg (by linarith) _) hlog.le
          linarith)).2
        linarith
      have hmain0 : 0 ≤ t * H.T sign.opposite (t - 1) :=
        (mul_pos (by linarith)
          (hH.positive sign.opposite (t - 1) (by linarith))).le
      rw [sub_nonneg]
      calc
        weightedHat H sign t * perturbationSlope D d 0 t ≤
            t * H.T sign.opposite (t - 1) *
              ((t ^ d / Real.log D) / (1 + t ^ d / Real.log D)) := hasymp t ht
        _ ≤ t * H.T sign.opposite (t - 1) := by
          exact mul_le_of_le_one_right hmain0 hzfrac
    exact hd0.trans (by
      rw [mul_comm c]
      exact mul_le_mul_of_nonneg_left (hweight t ht) hneg0)
  have hqcont : ContinuousOn (qD H sign.opposite D d Δ) (Icc s σ) :=
    continuousOn_qD_tailStrict hH sign.opposite hD1 (by linarith)
  have hdcont : ContinuousOn (lambdaNegDerivStrict H sign D d) (Icc s σ) :=
    continuousOn_lambdaNegDerivStrict (a := s) (b := σ) hH sign hlog (by
      cases sign <;> simp [ErrorSign.epsilon] <;> linarith [hs2])
  have hmono : (∫ t in s..σ, qD H sign.opposite D d Δ t) ≤
      ∫ t in s..σ, c * lambdaNegDerivStrict H sign D d t := by
    exact intervalIntegral.integral_mono_on hssigma
      (hqcont.intervalIntegrable_of_Icc hssigma)
      ((continuousOn_const.mul hdcont).intervalIntegrable_of_Icc hssigma) hpoint
  have hFTC : (∫ t in s..σ, lambdaNegDerivStrict H sign D d t) =
      lambda H sign D d 0 s - lambda H sign D d 0 σ := by
    have hderiv : ∀ t ∈ Ioo s σ,
        HasDerivAt (-lambda H sign D d 0)
          (lambdaNegDerivStrict H sign D d t) t := by
      intro t ht
      apply hasDerivAt_lambdaNegStrict hH sign hlog (by linarith [hs0, ht.1])
      cases sign <;> simp [ErrorSign.epsilon] <;> linarith [hs2, ht.1]
    have hfcont : ContinuousOn (-lambda H sign D d 0) (Icc s σ) := by
      intro t ht
      exact (hasDerivAt_lambdaNegStrict hH sign hlog (by linarith [hs0, ht.1]) (by
        cases sign <;> simp [ErrorSign.epsilon] <;> linarith [hs2, ht.1])).continuousAt.continuousWithinAt
    have hraw := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hssigma
      hfcont hderiv (hdcont.intervalIntegrable_of_Icc hssigma)
    simpa [add_comm, σ, lambda_eq_perturb_mul_weightedHat, perturbation, sub_eq_add_neg] using hraw
  have hlamσ : 0 < lambda H sign D d 0 σ := by
    exact lambda_pos H sign hD1 (by norm_num) hσ0 (hH.positive sign σ hσ0)
  calc
    (∫ t in s..σ, qD H sign.opposite D d Δ t) ≤
        ∫ t in s..σ, c * lambdaNegDerivStrict H sign D d t := hmono
    _ = c * (lambda H sign D d 0 s - lambda H sign D d 0 σ) := by
      rw [intervalIntegral.integral_const_mul, hFTC]
    _ < c * lambda H sign D d 0 s := by
      nlinarith [hc0, hlamσ]
    _ = (1 - 1 / sourceSigma D d) ^ (1 - Δ) *
          lambda H sign D d 0 s := by
            rfl

set_option maxHeartbeats 1200000 in
private lemma qD_split_at_fixed_source_point
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    (sign : ErrorSign) {D d Δ M s : ℝ} (hD : 1 < D)
    (hs : 2 + sign.epsilon ≤ s) (hsM : s ≤ M)
    (hMσ : M + 2 ≤ sourceSigma D d) :
    (∫ t in s..sourceSigma D d, qD H sign.opposite D d Δ t) =
      (∫ t in s..M + 2, qD H sign.opposite D d Δ t) +
      (∫ t in M + 2..sourceSigma D d, qD H sign.opposite D d Δ t) := by
  have hs1 : 1 < s := by
    cases sign <;> simp [ErrorSign.epsilon] at hs ⊢ <;> linarith
  have hcont : ContinuousOn (qD H sign.opposite D d Δ)
      (Icc s (sourceSigma D d)) :=
    continuousOn_qD_Icc_of_contract hH sign.opposite hD hs1
  have hintLeft :
      IntervalIntegrable (qD H sign.opposite D d Δ) volume s (M + 2) :=
    (hcont.mono (Icc_subset_Icc_right hMσ)).intervalIntegrable_of_Icc (by linarith)
  have hintRight :
      IntervalIntegrable (qD H sign.opposite D d Δ) volume (M + 2) (sourceSigma D d) :=
    (hcont.mono (Icc_subset_Icc_left (by linarith : s ≤ M + 2))).intervalIntegrable_of_Icc hMσ
  exact (intervalIntegral.integral_add_adjacent_intervals hintLeft hintRight).symm

set_option maxHeartbeats 1200000 in
private lemma claim146iii_margin_of_le
    {C gap M : ℝ} (hC : 0 ≤ C) (hgap : 0 < gap)
    (hM : claim146iiiFixedM C gap ≤ M) :
    4 ≤ M ∧ 2 * C / M ^ 2 < gap / (4 * M) := by
  have hM4 : 4 ≤ M := (le_max_left 4 (16 * C / gap + 1)).trans hM
  have hMpos : 0 < M := by linarith
  have hMlower : 16 * C / gap + 1 ≤ M := (le_max_right 4 (16 * C / gap + 1)).trans hM
  have hcross : 16 * C < gap * M := by
    have hscaled := mul_le_mul_of_nonneg_left hMlower hgap.le
    have hident : gap * (16 * C / gap + 1) = 16 * C + gap := by
      field_simp [ne_of_gt hgap]
    rw [hident] at hscaled
    linarith
  refine ⟨hM4, ?_⟩
  rw [div_lt_div_iff₀ (sq_pos_of_pos hMpos) (mul_pos (by norm_num) hMpos)]
  nlinarith [sq_nonneg M]

set_option maxHeartbeats 1200000 in
theorem moving_claim14_6_iii_of_source_contract_and_cutoffMajorants
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {d Δ : ℝ} (hd : 0 < d) (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (majorant : ∀ sign,
      CutoffMajorant (section13_bridgeAtThree hH sign).Qhat) :
    ∃ D₀ : ℝ, 1 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
      ∀ (sign : ErrorSign) (s : ℝ),
        2 + sign.epsilon ≤ s → s ≤ sourceSigma D d →
        (∫ t in s..sourceSigma D d, qD H sign.opposite D d Δ t) <
          (1 - 1 / sourceSigma D d) ^ (1 - Δ) *
            lambda H sign D d 0 s := by
  let hAsymp :=
    CutoffCorrectedRatio.section13HatAsymptoticContract_of_atThree_cutoff
      hH.toSection13HatContract (section13_bridgeAtThree hH) majorant
  let h131 :=
    section13HatAsymptoticContract_implies_proposition131TailDecay
      hH.toSection13HatContract hAsymp
  obtain ⟨C, hC, h131C⟩ := h131
  let gap : ℝ := 1 - Δ
  have hgap : 0 < gap := sub_pos.mpr hΔ1
  obtain ⟨Mratio, hMratio1, hratioBase⟩ :=
    exists_common_ratioOnSource_of_cutoffMajorants hH hd majorant
  let Mcore : ℝ := claim146iiiFixedM C gap
  let M : ℝ := max Mcore Mratio
  have hMMcore : Mcore ≤ M := le_max_left _ _
  have hMMratio : Mratio ≤ M := le_max_right _ _
  have hM4 : 4 ≤ M := (claim146iii_margin_of_le hC hgap hMMcore).1
  have hcoef : 2 * C / M ^ 2 < gap / (4 * M) :=
    (claim146iii_margin_of_le hC hgap hMMcore).2
  have hratio : ∀ sign, Proposition131MovingDelayedCurrentRatioOnSource H sign d M := by
    intro sign
    exact proposition131MovingDelayedCurrentRatioOnSource_mono sign hd hMMratio
      (hratioBase sign)
  obtain ⟨Dp, hDp, hpert⟩ :=
    fixedCompactPerturbationContract (d := d) (M := M) hd.le hM4
  obtain ⟨Dh, hDh, hhead⟩ :=
    lemma133WeightedHeadContract_corrected hH.toSection13HatContract
      (d := d) (Δ := Δ) (M := M) hd.le hΔ0 hΔ1 hM4
  obtain ⟨DtPlus, hDtPlus, htailPlus⟩ :=
    eventually_movingSigma_large_s_differential_tail_onSource_strict
      hH.toSection13HatContract ErrorSign.plus hM4 hΔ1
      (movingDDEAsymptoticCertificateOnSource_of_proposition131_ratioOnSource
        hH.toSection13HatContract ErrorSign.plus (hratio ErrorSign.plus))
  obtain ⟨DtMinus, hDtMinus, htailMinus⟩ :=
    eventually_movingSigma_large_s_differential_tail_onSource_strict
      hH.toSection13HatContract ErrorSign.minus hM4 hΔ1
      (movingDDEAsymptoticCertificateOnSource_of_proposition131_ratioOnSource
        hH.toSection13HatContract ErrorSign.minus (hratio ErrorSign.minus))
  obtain ⟨Dσ, hDσ, hsourceσ⟩ :=
    exists_sourceSigma_fixed_lower_threshold d (M + 2) hd.le
  let D₀ : ℝ := max Dp (max Dh (max DtPlus (max DtMinus Dσ)))
  refine ⟨D₀, hDp.trans_le (le_max_left _ _), ?_⟩
  intro D hD sign s hs hsσ
  have hDpD : Dp ≤ D := (le_max_left Dp _).trans hD
  have hDhD : Dh ≤ D :=
    (le_max_left Dh _).trans ((le_max_right Dp _).trans hD)
  have hDtPlusD : DtPlus ≤ D :=
    (le_max_left DtPlus _).trans ((le_max_right Dh _).trans ((le_max_right Dp _).trans hD))
  have hDtMinusD : DtMinus ≤ D := by
    exact (le_max_left DtMinus Dσ).trans
      ((le_max_right DtPlus (max DtMinus Dσ)).trans
        ((le_max_right Dh _).trans ((le_max_right Dp _).trans hD)))
  have hDσD : Dσ ≤ D := by
    exact (le_max_right DtMinus Dσ).trans
      ((le_max_right DtPlus (max DtMinus Dσ)).trans
        ((le_max_right Dh _).trans ((le_max_right Dp _).trans hD)))
  have hD1 : 1 < D := hDp.trans_le hDpD
  have hM2σ : M + 2 ≤ sourceSigma D d := hsourceσ D hDσD
  have hlarge :
      ∀ sign : ErrorSign, ∀ s : ℝ, M ≤ s → s ≤ sourceSigma D d →
        (∫ t in s..sourceSigma D d, qD H sign.opposite D d Δ t) <
          (1 - 1 / sourceSigma D d) ^ (1 - Δ) *
            lambda H sign D d 0 s := by
    intro sign s hsM hsσ'
    cases sign with
    | plus =>
        exact htailPlus D hDtPlusD |>.2 s hsM hsσ'
    | minus =>
        exact htailMinus D hDtMinusD |>.2 s hsM hsσ'
  by_cases hMs : M ≤ s
  · exact hlarge sign s hMs hsσ
  · have hsM : s ≤ M := (lt_of_not_ge hMs).le
    have hheadD := hhead D hDhD sign s hs hsM
    have hpertD := hpert D hDpD sign s hs hsM
    have hlambdaDecay :
        lambda H sign D d 0 (M + 2) ≤
          (2 * C / M ^ 2) * lambda H sign D d 0 s :=
      lambda_fixed_endpoint_decay sign hM4 hD1 hs
        (h131C sign M s hM4 hs hsM) hpertD hH.toSection13HatContract.positive
    have htailD := hlarge sign (M + 2) (by linarith) hM2σ
    have hsplitD :
        (∫ t in s..sourceSigma D d, qD H sign.opposite D d Δ t) =
          (∫ t in s..M + 2, qD H sign.opposite D d Δ t) +
          (∫ t in M + 2..sourceSigma D d, qD H sign.opposite D d Δ t) :=
      qD_split_at_fixed_source_point (Δ := Δ) hH.toSection13HatContract
        sign hD1 hs hsM hM2σ
    let K : ℝ := (1 - 1 / sourceSigma D d) ^ (1 - Δ)
    let L : ℝ := lambda H sign D d 0 s
    have hKpos : 0 < K := by
      dsimp [K]
      apply Real.rpow_pos_of_pos
      have hσ1 : 1 < sourceSigma D d := by linarith [hM4, hM2σ]
      have hσ0 : 0 < sourceSigma D d := zero_lt_one.trans hσ1
      exact sub_pos.mpr ((div_lt_one hσ0).mpr hσ1)
    have hL : 0 < L := by
      dsimp [L]
      exact lambda_pos_of_source_range hH.toSection13HatContract sign hD1 hs
    have htailBound :
        (∫ t in M + 2..sourceSigma D d,
            qD H sign.opposite D d Δ t) <
          K * ((2 * C / M ^ 2) * L) := by
      exact htailD.trans_le (mul_le_mul_of_nonneg_left hlambdaDecay hKpos.le)
    rw [hsplitD]
    have hsum :
        K * (1 - gap / (4 * M)) * L +
            K * ((2 * C / M ^ 2) * L) < K * L := by
      have hcoefsum : 1 - gap / (4 * M) + 2 * C / M ^ 2 < 1 := by
        linarith
      calc
        K * (1 - gap / (4 * M)) * L + K * ((2 * C / M ^ 2) * L) =
            (K * L) * (1 - gap / (4 * M) + 2 * C / M ^ 2) := by ring
        _ < (K * L) * 1 := by
          exact mul_lt_mul_of_pos_left hcoefsum (mul_pos hKpos hL)
        _ = K * L := by ring
    change (∫ t in s..M + 2, qD H sign.opposite D d Δ t) +
        (∫ t in M + 2..sourceSigma D d, qD H sign.opposite D d Δ t) < K * L
    exact (add_lt_add_of_le_of_lt (by simpa [K, L, gap, mul_assoc] using hheadD)
      htailBound).trans hsum

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiSection13QhatMajorantClosure
section

open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

open BridgeAssembly CutoffCorrectedRatio
open Section10Lemma1028
open Section10Lemma1028FirstCrossing
open Section10CanonicalXi

namespace Section13QhatMajorantClosure

set_option maxHeartbeats 1200000 in
noncomputable def section13QhatFirstCrossingData
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    FirstCrossingDDEApparatus (section13Qhat H) 3 where
  adjoint := section13AdjointPlus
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
    simpa [section10SignedPairing, section13AdjointPlus] using heq

end Section13QhatMajorantClosure
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiEquation1053MinusExclusion
section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval

namespace Section10Equation1053

open Section10Lemma1028
open Section10Lemma1028FirstCrossing

set_option maxHeartbeats 800000 in
noncomputable def phiMinus (ξ : ℝ → ℝ) (c s : ℝ) : ℝ :=
  xiPhase ξ s - c * s

set_option maxHeartbeats 800000 in
noncomputable def psiMinus (r ξ : ℝ → ℝ) (c s : ℝ) : ℝ :=
  phiMinus ξ c s - Real.log (r (s + 1))

set_option maxHeartbeats 800000 in
noncomputable def envelopeMinus (R ξ : ℝ → ℝ) (c s : ℝ) : ℝ :=
  R s * Real.exp (phiMinus ξ c s)

set_option maxHeartbeats 800000 in
@[simp] lemma exp_neg_psiMinus
    {r ξ : ℝ → ℝ} {c t : ℝ} (hr : 0 < r (t + 1)) :
    Real.exp (-psiMinus r ξ c t) =
      r (t + 1) * Real.exp (-phiMinus ξ c t) := by
  rw [psiMinus, neg_sub, Real.exp_sub, Real.exp_log hr]
  rw [Real.exp_neg]
  rfl

set_option maxHeartbeats 800000 in
theorem pairing_zero_weighted_identity
    {R ξ : ℝ → ℝ} {β c s : ℝ} (h : FirstCrossingDDEApparatus R β)
    (hs : β < s)
    (hr : ∀ t ∈ Icc (s - 1) s, 0 < h.adjoint (t + 1)) :
    s * h.adjoint s * R s =
      ∫ t in s - 1..s,
        envelopeMinus R ξ c t * Real.exp (-psiMinus h.adjoint ξ c t) := by
  rw [h.pairing_zero s hs]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (s - 1) s := by
    simpa [uIcc_of_le (by linarith : s - 1 ≤ s)] using ht
  change h.adjoint (t + 1) * R t =
    envelopeMinus R ξ c t * Real.exp (-psiMinus h.adjoint ξ c t)
  rw [exp_neg_psiMinus (hr t ht')]
  dsimp [envelopeMinus]
  have hexp : Real.exp (phiMinus ξ c t) * Real.exp (-phiMinus ξ c t) = 1 := by
    rw [← Real.exp_add]
    simp
  symm
  calc
    R t * Real.exp (phiMinus ξ c t) *
        (h.adjoint (t + 1) * Real.exp (-phiMinus ξ c t)) =
      h.adjoint (t + 1) * R t *
        (Real.exp (phiMinus ξ c t) * Real.exp (-phiMinus ξ c t)) := by ring
    _ = h.adjoint (t + 1) * R t := by rw [hexp, mul_one]

end Section10Equation1053

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiEquation1053NonCircular
section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval

namespace Section10Equation1053NonCircular

open Section10Lemma1028
open Section10Lemma1028FirstCrossing
open Section10Equation1053

set_option maxHeartbeats 800000 in
noncomputable def explicitKappaOneAdjointPlus (s : ℝ) : ℝ :=
  s ^ 2 - 2 * s + 1 / 2

set_option maxHeartbeats 800000 in
lemma explicitKappaOneAdjointPlus_pos {s : ℝ} (hs : 2 ≤ s) :
    0 < explicitKappaOneAdjointPlus s := by
  dsimp [explicitKappaOneAdjointPlus]
  nlinarith [sq_nonneg (s - 1)]

set_option maxHeartbeats 800000 in
noncomputable def kappaOneLogSlope (s : ℝ) : ℝ :=
  4 * s / (2 * s ^ 2 - 1)

set_option maxHeartbeats 800000 in
lemma kappaOneLogSlope_hasDerivAt {s : ℝ} (hs : 1 ≤ s) :
    HasDerivAt kappaOneLogSlope
      (-4 * (2 * s ^ 2 + 1) / (2 * s ^ 2 - 1) ^ 2) s := by
  have hden : 2 * s ^ 2 - 1 ≠ 0 := by nlinarith [sq_nonneg s]
  have hnum : HasDerivAt (fun u : ℝ => 4 * u) 4 s := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul 4
  have hden' : HasDerivAt (fun u : ℝ => 2 * u ^ 2 - 1) (4 * s) s := by
    exact (((hasDerivAt_pow 2 s).const_mul 2).sub_const 1).congr_deriv (by norm_num; ring)
  have h := hnum.div hden' hden
  change HasDerivAt ((fun u : ℝ => 4 * u) / fun u => 2 * u ^ 2 - 1) _ s
  apply h.congr_deriv
  field_simp [hden]
  ring

set_option maxHeartbeats 800000 in
lemma explicit_pairing_weighted_identity
    {R ξ : ℝ → ℝ} {β c s : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (hadj : h.adjoint = explicitKappaOneAdjointPlus)
    (hsβ : β < s) (hs2 : 2 ≤ s) :
    s * explicitKappaOneAdjointPlus s * R s =
      ∫ t in s - 1..s,
        envelopeMinus R ξ c t *
          Real.exp (-psiMinus explicitKappaOneAdjointPlus ξ c t) := by
  have hr : ∀ t ∈ Icc (s - 1) s, 0 < h.adjoint (t + 1) := by
    intro t ht
    rw [hadj]
    exact explicitKappaOneAdjointPlus_pos (by linarith [ht.1])
  have hp := pairing_zero_weighted_identity h (ξ := ξ) (c := c) hsβ hr
  rw [hadj] at hp
  exact hp

end Section10Equation1053NonCircular

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiEquation1053MinusFirstCrossing
section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval

namespace Section10Equation1053MinusFirstCrossing

open Section10Lemma1028
open Section10Lemma1028FirstCrossing
open Section10Equation1053
open Section10Equation1053NonCircular

set_option maxHeartbeats 1200000 in
structure MinusFirstCrossing
    (R ξ : ℝ → ℝ) (c β s₀ : ℝ) where
  s : ℝ
  slope : ℝ → ℝ
  beta_lt_s₀ : β < s₀
  s₀_lt_s : s₀ < s
  beta_add_one_le_s : β + 1 ≤ s
  slope_continuousAt : ContinuousAt slope s
  log_continuousOn : ContinuousOn (logEnvelopeMinus R ξ c) (Icc β s)
  hasDeriv : ∀ u ∈ Ioc β s,
    HasDerivAt (logEnvelopeMinus R ξ c) (slope u) u
  initial_neg : ∀ u ∈ Icc β s₀, slope u < 0
  before_crossing_neg : ∀ u, s₀ < u → u < s → slope u < 0
  crossing_nonneg : 0 ≤ slope s

set_option maxHeartbeats 1200000 in
lemma MinusFirstCrossing.slope_neg_before
    {R ξ : ℝ → ℝ} {c β s₀ : ℝ}
    (w : MinusFirstCrossing R ξ c β s₀)
    {u : ℝ} (hβu : β ≤ u) (hus : u < w.s) :
    w.slope u < 0 := by
  by_cases hu : u ≤ s₀
  · exact w.initial_neg u ⟨hβu, hu⟩
  · exact w.before_crossing_neg u (lt_of_not_ge hu) hus

set_option maxHeartbeats 1200000 in
lemma MinusFirstCrossing.slope_at_crossing_eq_zero
    {R ξ : ℝ → ℝ} {c β s₀ : ℝ}
    (w : MinusFirstCrossing R ξ c β s₀) :
    w.slope w.s = 0 := by
  have hβs : β < w.s := w.beta_lt_s₀.trans w.s₀_lt_s
  have hlim : Tendsto w.slope (𝓝[<] w.s) (𝓝 (w.slope w.s)) :=
    w.slope_continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hevent : ∀ᶠ u in 𝓝[<] w.s, w.slope u ≤ 0 := by
    filter_upwards [eventually_mem_nhdsWithin,
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (Ioi_mem_nhds hβs)] with u hus hβu
    exact (w.slope_neg_before hβu.le hus).le
  exact le_antisymm (le_of_tendsto hlim hevent) w.crossing_nonneg

set_option maxHeartbeats 1200000 in
lemma MinusFirstCrossing.stationary
    {R ξ : ℝ → ℝ} {c β s₀ : ℝ}
    (w : MinusFirstCrossing R ξ c β s₀) :
    HasDerivAt (logEnvelopeMinus R ξ c) 0 w.s := by
  have hsI : w.s ∈ Ioc β w.s :=
    ⟨w.beta_lt_s₀.trans w.s₀_lt_s, le_rfl⟩
  simpa [w.slope_at_crossing_eq_zero] using w.hasDeriv w.s hsI

set_option maxHeartbeats 1200000 in
lemma MinusFirstCrossing.normalizedMinusBase_eq
    {R ξ : ℝ → ℝ} {c β s₀ : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (hξ : Proposition1020Xi ξ)
    (w : MinusFirstCrossing R ξ c β s₀) :
    normalizedMinusBase R ξ w.s = c := by
  have hβs : β < w.s := w.beta_lt_s₀.trans w.s₀_lt_s
  have hs0 : 0 < w.s := lt_of_lt_of_le
    (by linarith [h.beta_ge_one]) hβs.le
  have hRs : 0 < R w.s := h.positive w.s (by linarith)
  have hd := lemma1028_logEnvelopeMinus_hasDerivAt hξ (c := c) hs0 hRs
    (h.original_dde w.s hβs)
  have hz := w.stationary
  have heq := hz.unique hd
  dsimp [normalizedMinusBase] at *
  linarith

set_option maxHeartbeats 1200000 in
lemma MinusFirstCrossing.log_antitoneOn
    {R ξ : ℝ → ℝ} {c β s₀ : ℝ}
    (w : MinusFirstCrossing R ξ c β s₀) :
    AntitoneOn (logEnvelopeMinus R ξ c) (Icc β w.s) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc β w.s) w.log_continuousOn
  · intro u hu
    have huIoo : u ∈ Ioo β w.s := by
      simpa only [interior_Icc] using hu
    exact (w.hasDeriv u ⟨huIoo.1, huIoo.2.le⟩).hasDerivWithinAt
  · intro u hu
    rw [interior_Icc] at hu
    exact (w.slope_neg_before hu.1.le hu.2).le

set_option maxHeartbeats 1200000 in
lemma envelopeMinus_eq_exp_logEnvelopeMinus_of_pos
    {R ξ : ℝ → ℝ} {c t : ℝ} (hRt : 0 < R t) :
    envelopeMinus R ξ c t = Real.exp (logEnvelopeMinus R ξ c t) := by
  rw [logEnvelopeMinus, envelopeMinus, phiMinus]
  calc
    R t * Real.exp (xiPhase ξ t - c * t) =
        Real.exp (Real.log (R t)) * Real.exp (xiPhase ξ t - c * t) := by
          rw [Real.exp_log hRt]
    _ = Real.exp (Real.log (R t) + (xiPhase ξ t - c * t)) := by
          rw [Real.exp_add]
    _ = Real.exp (Real.log (R t) + xiPhase ξ t - c * t) := by
          congr 1
          ring

set_option maxHeartbeats 1200000 in
lemma MinusFirstCrossing.envelope_antitoneOn
    {R ξ : ℝ → ℝ} {c β s₀ : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (w : MinusFirstCrossing R ξ c β s₀) :
    AntitoneOn (envelopeMinus R ξ c) (Icc β w.s) := by
  intro x hx y hy hxy
  have hRx : 0 < R x := h.positive x (by linarith [hx.1])
  have hRy : 0 < R y := h.positive y (by linarith [hy.1])
  rw [envelopeMinus_eq_exp_logEnvelopeMinus_of_pos hRx,
    envelopeMinus_eq_exp_logEnvelopeMinus_of_pos hRy]
  exact Real.exp_le_exp.mpr (w.log_antitoneOn hx hy hxy)

set_option maxHeartbeats 1200000 in
theorem MinusFirstCrossing.window_order
    {R ξ : ℝ → ℝ} {c β s₀ : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (w : MinusFirstCrossing R ξ c β s₀)
    {t : ℝ} (ht : t ∈ Icc (w.s - 1) w.s) :
    envelopeMinus R ξ c t ≤ envelopeMinus R ξ c (w.s - 1) ∧
      envelopeMinus R ξ c w.s ≤ envelopeMinus R ξ c t := by
  have hleftI : w.s - 1 ∈ Icc β w.s := by
    constructor <;> linarith [w.beta_add_one_le_s]
  have htI : t ∈ Icc β w.s := by
    exact ⟨by linarith [w.beta_add_one_le_s, ht.1], ht.2⟩
  have hsI : w.s ∈ Icc β w.s :=
    ⟨by linarith [w.beta_add_one_le_s], le_rfl⟩
  exact ⟨w.envelope_antitoneOn h hleftI htI ht.1,
    w.envelope_antitoneOn h htI hsI ht.2⟩

set_option maxHeartbeats 1200000 in
theorem pairing_le_leftEndpoint_kernel
    {R ξ : ℝ → ℝ} {c β s₀ : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (hadj : h.adjoint = explicitKappaOneAdjointPlus)
    (w : MinusFirstCrossing R ξ c β s₀)
    (hs2 : 2 ≤ w.s)
    (hprodInt : IntervalIntegrable
      (fun t => envelopeMinus R ξ c t *
        Real.exp (-psiMinus explicitKappaOneAdjointPlus ξ c t))
      volume (w.s - 1) w.s)
    (hkernelInt : IntervalIntegrable
      (fun t => Real.exp (-psiMinus explicitKappaOneAdjointPlus ξ c t))
      volume (w.s - 1) w.s) :
    w.s * explicitKappaOneAdjointPlus w.s * R w.s ≤
      envelopeMinus R ξ c (w.s - 1) *
        (∫ t in w.s - 1..w.s,
          Real.exp (-psiMinus explicitKappaOneAdjointPlus ξ c t)) := by
  have hβs : β < w.s := w.beta_lt_s₀.trans w.s₀_lt_s
  rw [explicit_pairing_weighted_identity h hadj hβs hs2 (ξ := ξ) (c := c)]
  calc
    (∫ t in w.s - 1..w.s,
        envelopeMinus R ξ c t *
          Real.exp (-psiMinus explicitKappaOneAdjointPlus ξ c t)) ≤
      ∫ t in w.s - 1..w.s,
        envelopeMinus R ξ c (w.s - 1) *
          Real.exp (-psiMinus explicitKappaOneAdjointPlus ξ c t) := by
            apply intervalIntegral.integral_mono_on (by linarith)
            · exact hprodInt
            · exact hkernelInt.const_mul _
            · intro t ht
              exact mul_le_mul_of_nonneg_right
                ((w.window_order h ht).1) (Real.exp_pos _).le
    _ = envelopeMinus R ξ c (w.s - 1) *
        (∫ t in w.s - 1..w.s,
          Real.exp (-psiMinus explicitKappaOneAdjointPlus ξ c t)) := by
            rw [intervalIntegral.integral_const_mul]

end Section10Equation1053MinusFirstCrossing

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiMinusFirstCrossingProducer
section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval

namespace Section10MinusFirstCrossingProducer

open Section10Lemma1028
open Section10Lemma1028FirstCrossing
open Section10Equation1053MinusFirstCrossing
open Section10CanonicalXi

set_option maxHeartbeats 1200000 in
lemma normalizedMinusBase_continuousAt
    {R : ℝ → ℝ} {β s : ℝ} (h : FirstCrossingDDEApparatus R β)
    (hβs : β < s) :
    ContinuousAt (normalizedMinusBase R xi) s := by
  have hsR : β - 1 < s := by linarith
  have hsmR : β - 1 < s - 1 := by linarith
  have hs0 : s ≠ 0 := by linarith [h.beta_ge_one]
  have hRs : 0 < R s := h.positive s hsR
  have hRc : ContinuousAt R s :=
    h.continuous.continuousAt (Ioi_mem_nhds hsR)
  have hRmc : ContinuousAt (fun u : ℝ => R (u - 1)) s :=
    (h.continuous.continuousAt (Ioi_mem_nhds hsmR)).comp_of_eq
      (continuousAt_id.sub continuousAt_const) (by simp)
  exact (((hRmc.neg.div (continuousAt_id.mul hRc)
    (mul_ne_zero hs0 (ne_of_gt hRs))).add xi_continuous.continuousAt).sub
      (continuousAt_const.div continuousAt_id hs0))

set_option maxHeartbeats 1200000 in
theorem minusFirstCrossing_of_reaches
    {R : ℝ → ℝ} {β c S v : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (hβS : β < S) (hβoneS : β + 1 ≤ S)
    (hinitial : ∀ u ∈ Icc β S, normalizedMinusBase R xi u < c)
    (hSv : S ≤ v) (hv : c ≤ normalizedMinusBase R xi v) :
    ∃ w : MinusFirstCrossing R xi c β S, S ≤ w.s := by
  let f : ℝ → ℝ := normalizedMinusBase R xi
  let K : Set ℝ := Icc S v ∩ f ⁻¹' Ici c
  have hfcont : ContinuousOn f (Icc S v) := by
    intro u hu
    exact (normalizedMinusBase_continuousAt h (hβS.trans_le hu.1)).continuousWithinAt
  have hKclosed : IsClosed K :=
    hfcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hKcompact : IsCompact K :=
    isCompact_Icc.of_isClosed_subset hKclosed inter_subset_left
  have hvK : v ∈ K := by
    exact ⟨⟨hSv, le_rfl⟩, hv⟩
  obtain ⟨s, hsK, hsleast⟩ := hKcompact.exists_isLeast ⟨v, hvK⟩
  have hSs : S ≤ s := hsK.1.1
  have hsv : s ≤ v := hsK.1.2
  have hcross : c ≤ f s := hsK.2
  have hSlt : S < s := by
    apply lt_of_le_of_ne hSs
    intro hEq
    have hfs : f S < c := hinitial S ⟨hβS.le, le_rfl⟩
    rw [← hEq] at hcross
    exact (not_le_of_gt hfs) hcross
  let slope : ℝ → ℝ := fun u => f u - c
  have hslope_cont : ContinuousAt slope s := by
    exact (normalizedMinusBase_continuousAt h (hβS.trans hSlt)).sub continuousAt_const
  have hlogCont : ContinuousOn (logEnvelopeMinus R xi c) (Icc β s) := by
    intro u hu
    have huR : β - 1 < u := by linarith [hu.1]
    have hRu : 0 < R u := h.positive u huR
    have hRc : ContinuousAt R u :=
      h.continuous.continuousAt (Ioi_mem_nhds huR)
    exact ((hRc.log (ne_of_gt hRu)).add
      (xiPhase_hasDerivAt canonicalXi_proposition1020 u).continuousAt |>.sub
        ((hasDerivAt_id u).const_mul c).continuousAt).continuousWithinAt
  have hderiv : ∀ u ∈ Ioc β s,
      HasDerivAt (logEnvelopeMinus R xi c) (slope u) u := by
    intro u hu
    have hβ0 : 0 < β := zero_lt_one.trans_le h.beta_ge_one
    have hu0 : 0 < u := hβ0.trans hu.1
    have hRu : 0 < R u := h.positive u
      ((sub_lt_self β one_pos).trans hu.1)
    have hdde : HasDerivAt R (-(2 * R u + R (u - 1)) / u) u :=
      h.original_dde u hu.1
    have hlog := lemma1028_logEnvelopeMinus_hasDerivAt
      canonicalXi_proposition1020 (c := c) hu0 hRu hdde
    convert hlog using 1
    dsimp [slope, f, normalizedMinusBase]
    ring
  have hinitialSlope : ∀ u ∈ Icc β S, slope u < 0 := by
    intro u hu
    dsimp [slope, f]
    linarith [hinitial u hu]
  have hbefore : ∀ u, S < u → u < s → slope u < 0 := by
    intro u hSu hus
    have huv : u ≤ v := le_trans hus.le hsv
    have hnotK : u ∉ K := by
      intro huK
      exact (not_le_of_gt hus) (hsleast huK)
    have hfc : f u < c := by
      by_contra hn
      have hcf : c ≤ f u := le_of_not_gt hn
      exact hnotK ⟨⟨hSu.le, huv⟩, hcf⟩
    dsimp [slope]
    linarith
  have hcrossSlope : 0 ≤ slope s := by
    dsimp [slope]
    exact sub_nonneg.mpr hcross
  let w : MinusFirstCrossing R xi c β S :=
    { s := s
      slope := slope
      beta_lt_s₀ := hβS
      s₀_lt_s := hSlt
      beta_add_one_le_s := hβoneS.trans hSs
      slope_continuousAt := hslope_cont
      log_continuousOn := hlogCont
      hasDeriv := hderiv
      initial_neg := hinitialSlope
      before_crossing_neg := hbefore
      crossing_nonneg := hcrossSlope }
  exact ⟨w, hSs⟩

end Section10MinusFirstCrossingProducer

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiEquation1053KernelExpansion
section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval

namespace Section10Equation1053KernelExpansion

open Section10Lemma1028
open Section10Lemma1028FirstCrossing
open Section10Equation1053
open Section10Equation1053NonCircular

set_option maxHeartbeats 1200000 in
noncomputable def equation1056ScalarRatio
    (ξ : ℝ → ℝ) (c s : ℝ) : ℝ :=
  (ξ s - c - 2 / s) *
    (∫ t in s - 1..s,
      Real.exp (-psiMinus explicitKappaOneAdjointPlus ξ c t)) /
    Real.exp (-psiMinus explicitKappaOneAdjointPlus ξ c (s - 1))

set_option maxHeartbeats 1200000 in
def Equation1053EarliestScalarInequality (ξ : ℝ → ℝ) (c s : ℝ) : Prop :=
  equation1056ScalarRatio ξ c s < 1

end Section10Equation1053KernelExpansion

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiEquation1056ScalarAbsorption
section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval

namespace Section10Equation1056ScalarAbsorption

open Section10Lemma1028
open Section10Equation1053
open Section10Equation1053NonCircular
open Section10Equation1053KernelExpansion
open Section10CanonicalXi

set_option maxHeartbeats 1600000 in
lemma kappaOneLogSlope_antitoneOn :
    AntitoneOn kappaOneLogSlope (Ici 2) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 2)
    (fun x hx => (kappaOneLogSlope_hasDerivAt (by change 2 ≤ x at hx; linarith)).continuousAt.continuousWithinAt)
  · intro x hx
    rw [interior_Ici] at hx
    change 2 < x at hx
    exact (kappaOneLogSlope_hasDerivAt (by linarith [hx])).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 2 < x at hx
    have hnum : 0 ≤ 2 * x ^ 2 + 1 := by positivity
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hnum) (sq_nonneg _)

set_option maxHeartbeats 1600000 in
lemma psiMinus_kappaOne_hasDerivAt_local
    {c s : ℝ} (hs : 1 ≤ s) :
    HasDerivAt (psiMinus explicitKappaOneAdjointPlus xi c)
      (xi s - c - kappaOneLogSlope s) s := by
  have hpos : 0 < explicitKappaOneAdjointPlus (s + 1) :=
    explicitKappaOneAdjointPlus_pos (by linarith)
  have hadj0 : HasDerivAt explicitKappaOneAdjointPlus (2 * (s + 1) - 2) (s + 1) := by
    have hp :=
      ((hasDerivAt_pow 2 (s + 1)).sub
        ((hasDerivAt_id (s + 1)).const_mul 2) |>.add_const (1 / 2))
    exact hp.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun _ => rfl)) |>.congr_deriv (by norm_num)
  have hadj := hadj0.comp s ((hasDerivAt_id s).add_const 1)
  have hlog := hadj.log (ne_of_gt hpos)
  have hphase := (xiPhase_hasDerivAt canonicalXi_proposition1020 s).sub
    (by simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul c)
  have hout := hphase.sub hlog
  have hden : 2 * s ^ 2 - 1 ≠ 0 := by nlinarith [sq_nonneg s]
  have hadjNe : explicitKappaOneAdjointPlus (s + 1) ≠ 0 := ne_of_gt hpos
  have hslope : (2 * (s + 1) - 2) * 1 /
      (explicitKappaOneAdjointPlus ∘ fun x => id x + 1) s = kappaOneLogSlope s := by
    simp only [Function.comp_apply, id_eq]
    dsimp [explicitKappaOneAdjointPlus, kappaOneLogSlope]
    apply (div_eq_div_iff hadjNe hden).2
    dsimp [explicitKappaOneAdjointPlus]
    ring
  apply (hout.congr_deriv (by rw [hslope])).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun _ => rfl)

set_option maxHeartbeats 1600000 in
lemma psiMinus_secant_lower
    {c s t : ℝ} (hs : 3 ≤ s) (ht : t ∈ Icc (s - 1) s) :
    (xi (s - 1) - c - kappaOneLogSlope (s - 1)) * (t - (s - 1)) ≤
      psiMinus explicitKappaOneAdjointPlus xi c t -
        psiMinus explicitKappaOneAdjointPlus xi c (s - 1) := by
  let m := xi (s - 1) - c - kappaOneLogSlope (s - 1)
  let g : ℝ → ℝ := fun u => psiMinus explicitKappaOneAdjointPlus xi c u - m * u
  have hgcont : ContinuousOn g (Icc (s - 1) s) := by
    intro u hu
    have hd := psiMinus_kappaOne_hasDerivAt_local
      (c := c) (s := u) (by linarith [hu.1])
    exact (hd.sub ((hasDerivAt_id u).const_mul m)).continuousAt.continuousWithinAt
  have hgmono : MonotoneOn g (Icc (s - 1) s) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (s - 1) s) hgcont
    · intro u hu
      have huI : u ∈ Icc (s - 1) s := by
        rw [interior_Icc] at hu
        exact ⟨hu.1.le, hu.2.le⟩
      exact (psiMinus_kappaOne_hasDerivAt_local
        (c := c) (s := u) (by linarith [huI.1])).sub
          ((hasDerivAt_id u).const_mul m) |>.hasDerivWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have hxi : xi (s - 1) ≤ xi u := by
        have hsec := proposition1020_secant_nonneg canonicalXi_proposition1020
          (t := s - 1) (s := u) (by linarith) hu.1.le
        linarith
      have hk : kappaOneLogSlope u ≤ kappaOneLogSlope (s - 1) :=
        kappaOneLogSlope_antitoneOn (by change 2 ≤ s - 1; linarith)
          (by change 2 ≤ u; linarith [hu.1])
          hu.1.le
      dsimp [m]
      linarith
  have hmono := hgmono (by exact ⟨le_rfl, by linarith⟩) ht ht.1
  dsimp [g, m] at hmono ⊢
  linarith

set_option maxHeartbeats 1600000 in
lemma normalized_kernel_le
    {c s : ℝ} (hs : 3 ≤ s)
    (hm : 0 < xi (s - 1) - c - kappaOneLogSlope (s - 1)) :
    (∫ t in s - 1..s,
      Real.exp (-psiMinus explicitKappaOneAdjointPlus xi c t)) /
        Real.exp (-psiMinus explicitKappaOneAdjointPlus xi c (s - 1)) ≤
      (1 - Real.exp (-(xi (s - 1) - c - kappaOneLogSlope (s - 1)))) /
        (xi (s - 1) - c - kappaOneLogSlope (s - 1)) := by
  let m := xi (s - 1) - c - kappaOneLogSlope (s - 1)
  let q := psiMinus explicitKappaOneAdjointPlus xi c (s - 1)
  have hm' : 0 < m := hm
  have hcontL : ContinuousOn
      (fun t => Real.exp (-psiMinus explicitKappaOneAdjointPlus xi c t))
      (Icc (s - 1) s) := by
    intro t ht
    exact (Real.continuous_exp.continuousAt.comp_of_eq
      (psiMinus_kappaOne_hasDerivAt_local
        (c := c) (s := t) (by linarith [ht.1])).continuousAt.neg rfl).continuousWithinAt
  have hcontR : ContinuousOn
      (fun t => Real.exp (-q) * Real.exp (-m * (t - (s - 1))))
      (Icc (s - 1) s) := by fun_prop
  have hint :
      (∫ t in s - 1..s,
        Real.exp (-psiMinus explicitKappaOneAdjointPlus xi c t)) ≤
      ∫ t in s - 1..s,
        Real.exp (-q) * Real.exp (-m * (t - (s - 1))) := by
    apply intervalIntegral.integral_mono_on (by linarith)
    · exact hcontL.intervalIntegrable_of_Icc (by linarith)
    · exact hcontR.intervalIntegrable_of_Icc (by linarith)
    · intro t ht
      have hsec := psiMinus_secant_lower (c := c) hs ht
      dsimp [m, q]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith
  have hcalc :
      (∫ t in s - 1..s,
        Real.exp (-q) * Real.exp (-m * (t - (s - 1)))) =
      Real.exp (-q) * ((1 - Real.exp (-m)) / m) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hderiv : ∀ t ∈ uIcc (s - 1) s,
        HasDerivAt (fun u : ℝ => Real.exp (-m * (u - (s - 1))) / (-m))
          (Real.exp (-m * (t - (s - 1)))) t := by
      intro t _
      have h := (((hasDerivAt_id t).sub_const (s - 1)).const_mul (-m)).exp
      have hh := h.div_const (-m)
      have hc : (Real.exp (-m * (t - (s - 1))) * (-m * 1)) / (-m) =
          Real.exp (-m * (t - (s - 1))) := by
        rw [mul_one, mul_div_cancel_right₀ _ (neg_ne_zero.mpr (ne_of_gt hm'))]
      simpa only [id_eq] using hh.congr_deriv hc
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable _ _)]
    rw [show s - (s - 1) = 1 by ring]
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
    have hm0 : m ≠ 0 := ne_of_gt hm'
    field_simp [hm0]
    ring
  rw [hcalc] at hint
  have hqpos : 0 < Real.exp (-q) := Real.exp_pos _
  have hdiv :
      (∫ t in s - 1..s, Real.exp (-psiMinus explicitKappaOneAdjointPlus xi c t)) /
          Real.exp (-q) ≤ (1 - Real.exp (-m)) / m := by
    apply (div_le_iff₀ hqpos).2
    calc
      (∫ t in s - 1..s, Real.exp (-psiMinus explicitKappaOneAdjointPlus xi c t)) ≤
          Real.exp (-q) * ((1 - Real.exp (-m)) / m) := hint
      _ = ((1 - Real.exp (-m)) / m) * Real.exp (-q) := mul_comm _ _
  simpa [q, m] using hdiv

set_option maxHeartbeats 1600000 in
lemma scalar_absorption_of_elementary_bounds
    {c s : ℝ} (hs : 3 ≤ s)
    (hm : 0 < xi (s - 1) - c - kappaOneLogSlope (s - 1))
    (hA : 0 < xi s - c - 2 / s)
    (hgap :
      (xi s - c - 2 / s) -
          (xi (s - 1) - c - kappaOneLogSlope (s - 1)) <
        (xi s - c - 2 / s) *
          Real.exp (-(xi (s - 1) - c - kappaOneLogSlope (s - 1)))) :
    Equation1053EarliestScalarInequality xi c s := by
  let A := xi s - c - 2 / s
  let m := xi (s - 1) - c - kappaOneLogSlope (s - 1)
  have hm' : 0 < m := hm
  have hK := normalized_kernel_le (c := c) hs hm
  have hfactor : A * ((1 - Real.exp (-m)) / m) < 1 := by
    have hh : A * (1 - Real.exp (-m)) / m < 1 := by
      apply (div_lt_iff₀ hm').2
      dsimp [A, m] at hgap ⊢
      nlinarith
    convert hh using 1; ring
  unfold Equation1053EarliestScalarInequality equation1056ScalarRatio
  have hmul := mul_le_mul_of_nonneg_left hK hA.le
  apply lt_of_le_of_lt _ hfactor
  dsimp [A, m] at hmul ⊢
  convert hmul using 1; ring

set_option maxHeartbeats 1600000 in
lemma xi_unit_increment_le
    {s : ℝ} (hs : 4 ≤ s) (hx : 2 ≤ xi (s - 1)) :
    xi s - xi (s - 1) ≤ 2 / (s - 1) := by
  have hlt : s - 1 < s := by linarith
  obtain ⟨u, hu, hdu⟩ := exists_hasDerivAt_eq_slope
    xi (deriv xi) hlt xi_continuous.continuousOn
    (fun v hv => (xi_differentiableAt (by linarith [hv.1, hs])).hasDerivAt)
  have hmono : xi (s - 1) ≤ xi u := by
    have hsec := proposition1020_secant_nonneg canonicalXi_proposition1020
      (t := s - 1) (s := u) (by linarith) hu.1.le
    linarith
  have hxu : 2 ≤ xi u := hx.trans hmono
  have hu0 : 0 < u := by linarith [hu.1, hs]
  have hden : u / 2 ≤ u - (u - 1) / xi u := by
    have hxupos : 0 < xi u := by linarith
    have hq : (u - 1) / xi u ≤ u / 2 := by
      apply (div_le_iff₀ hxupos).2
      nlinarith
    linarith
  have hdenpos : 0 < u - (u - 1) / xi u := by linarith
  have hdle : deriv xi u ≤ 2 / u := by
    rw [(canonicalXi_proposition1020.hasDerivAt (by linarith [hu.1, hs])).deriv]
    apply (div_le_div_iff₀ hdenpos hu0).2
    nlinarith
  have hfrac : 2 / u ≤ 2 / (s - 1) := by
    exact div_le_div_of_nonneg_left (by norm_num)
      (sub_pos.mpr (lt_of_lt_of_le (by norm_num) hs)) hu.1.le
  rw [hdu] at hdle
  have hslope := hdle.trans hfrac
  have hpos : 0 < s - (s - 1) := by linarith
  have hout := (div_le_iff₀ hpos).1 hslope
  have hone : s - (s - 1) = 1 := by ring
  rw [hone, mul_one] at hout
  exact hout

set_option maxHeartbeats 1600000 in
lemma kappaOneLogSlope_nonneg {u : ℝ} (hu : 2 ≤ u) :
    0 ≤ kappaOneLogSlope u := by
  have hden : 0 < 2 * u ^ 2 - 1 := by nlinarith [sq_nonneg u]
  exact div_nonneg (by positivity) hden.le

set_option maxHeartbeats 1600000 in
lemma kappaOneLogSlope_le_three_div {u : ℝ} (hu : 2 ≤ u) :
    kappaOneLogSlope u ≤ 3 / u := by
  have hu0 : 0 < u := by linarith
  have hden : 0 < 2 * u ^ 2 - 1 := by nlinarith [sq_nonneg u]
  dsimp [kappaOneLogSlope]
  apply (div_le_div_iff₀ hden hu0).2
  nlinarith [sq_nonneg (u - 2)]

end Section10Equation1056ScalarAbsorption

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiEquation1056UniformStationary
section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval

namespace Section10Equation1056UniformStationary

open Section10Lemma1028
open Section10Lemma1028FirstCrossing
open Section10Equation1053
open Section10Equation1053NonCircular
open Section10Equation1053MinusFirstCrossing
open Section10Equation1053KernelExpansion
open Section10Equation1056ScalarAbsorption
open Section10MinusFirstCrossingProducer
open Section10CanonicalXi

set_option maxHeartbeats 2400000 in
structure Lemma1027AdjointRComparison (R : ℝ → ℝ) where
  K : ℝ
  cutoff : ℝ
  K_nonneg : 0 ≤ K
  comparison : ∀ s, cutoff ≤ s →
    (1 - K / s) * (s * R s) ≤ R (s - 1)

set_option maxHeartbeats 2400000 in
structure QhatMinusMajorant (R : ℝ → ℝ) where
  cMinus : ℝ
  cutoff : ℝ
  A : ℝ
  four_le_cutoff : 4 ≤ cutoff
  one_le_A : 1 ≤ A
  majorizes_log : ∀ s, cutoff ≤ s →
    (1 / A) * Real.log (Real.exp 1 * s) ≤ xi s - cMinus - 2 / s
  envelope_slope_nonpos : ∀ s, cutoff ≤ s →
    -(R (s - 1)) + s * (xi s - cMinus - 2 / s) * R s ≤ 0

set_option maxHeartbeats 2400000 in
noncomputable def stationaryCutoff {R : ℝ → ℝ}
    (h27 : Lemma1027AdjointRComparison R) : ℝ :=
  max h27.cutoff (max (2 * h27.K + 2) (Real.exp 2 + 21))

set_option maxHeartbeats 2400000 in
lemma stationaryCutoff_ge_comparison {R : ℝ → ℝ}
    (h27 : Lemma1027AdjointRComparison R) :
    h27.cutoff ≤ stationaryCutoff h27 :=
  le_max_left _ _

set_option maxHeartbeats 2400000 in
lemma stationaryCutoff_ge_K {R : ℝ → ℝ}
    (h27 : Lemma1027AdjointRComparison R) :
    2 * h27.K + 2 ≤ stationaryCutoff h27 :=
  (le_max_left _ _).trans (le_max_right _ _)

set_option maxHeartbeats 2400000 in
lemma stationaryCutoff_ge_numeric {R : ℝ → ℝ}
    (h27 : Lemma1027AdjointRComparison R) :
    Real.exp 2 + 21 ≤ stationaryCutoff h27 :=
  (le_max_right _ _).trans (le_max_right _ _)

set_option maxHeartbeats 2400000 in
lemma equation1046_of_stationary_and_comparison
    {R : ℝ → ℝ} {β c s : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (hβ : β ≤ 3)
    (h27 : Lemma1027AdjointRComparison R)
    (hs : stationaryCutoff h27 ≤ s)
    (hstat : normalizedMinusBase R xi s = c) :
    1 - h27.K / s ≤ xi s - c - 2 / s := by
  have hsnum := stationaryCutoff_ge_numeric h27 |>.trans hs
  have hs0 : 0 < s := by linarith [Real.exp_pos 2]
  have hdom : β - 1 < s := by
    have hleft : β - 1 ≤ 2 := by linarith
    have hright : 2 < s := by nlinarith [Real.exp_pos 2]
    exact hleft.trans_lt hright
  have hRs : 0 < R s := h.positive s hdom
  have hden : 0 < s * R s := mul_pos hs0 hRs
  have hcmp := h27.comparison s ((stationaryCutoff_ge_comparison h27).trans hs)
  have hratio : 1 - h27.K / s ≤ R (s - 1) / (s * R s) :=
    (le_div_iff₀ hden).2 hcmp
  dsimp [normalizedMinusBase] at hstat
  rw [neg_div] at hstat
  have heq : xi s - c - 2 / s = R (s - 1) / (s * R s) := by
    linarith
  rwa [heq]

set_option maxHeartbeats 2400000 in
lemma stationary_prefactor_ge_half
    {R : ℝ → ℝ} {β c s : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (hβ : β ≤ 3)
    (h27 : Lemma1027AdjointRComparison R)
    (hs : stationaryCutoff h27 ≤ s)
    (hstat : normalizedMinusBase R xi s = c) :
    (1 / 2 : ℝ) ≤ xi s - c - 2 / s := by
  have hsK := stationaryCutoff_ge_K h27 |>.trans hs
  have hsnum := stationaryCutoff_ge_numeric h27 |>.trans hs
  have hs0 : 0 < s := by linarith [Real.exp_pos 2]
  have hKdiv : h27.K / s ≤ 1 / 2 := by
    apply (div_le_iff₀ hs0).2
    linarith [h27.K_nonneg]
  linarith [equation1046_of_stationary_and_comparison h hβ h27 hs hstat]

set_option maxHeartbeats 2400000 in
lemma exp_parameter_dominates (c : ℝ) (hc : 1152 ≤ c) :
    20 * c + 40 < Real.exp c := by
  have hc0 : 0 < c / 2 := by linarith
  have he := Real.add_one_lt_exp (ne_of_gt hc0)
  have hb0 : 0 < 1 + c / 2 := by linarith
  have hexp0 : 0 < Real.exp (c / 2) := Real.exp_pos _
  calc
    20 * c + 40 < (1 + c / 2) ^ 2 := by nlinarith
    _ < (Real.exp (c / 2)) ^ 2 := by nlinarith
    _ = Real.exp c := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring

set_option maxHeartbeats 2400000 in
theorem scalarRatio_lt_one_of_stationary
    {R : ℝ → ℝ} {β c s : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (hβ : β ≤ 3)
    (h27 : Lemma1027AdjointRComparison R)
    (hc : 1152 ≤ c)
    (hs : stationaryCutoff h27 ≤ s)
    (hstat : normalizedMinusBase R xi s = c) :
    Equation1053EarliestScalarInequality xi c s := by
  have hsnum := stationaryCutoff_ge_numeric h27 |>.trans hs
  have hs4 : 4 ≤ s := by linarith [Real.exp_pos 2]
  have hs3 : 3 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  have hsm0 : 0 < s - 1 := by linarith
  have hsexp : Real.exp 2 ≤ s - 1 := by linarith
  have hx2 : 2 ≤ xi (s - 1) := (two_lt_xi hsexp).le
  let A : ℝ := xi s - c - 2 / s
  let m : ℝ := xi (s - 1) - c - kappaOneLogSlope (s - 1)
  have hAhalf : (1 / 2 : ℝ) ≤ A := by
    exact stationary_prefactor_ge_half h hβ h27 hs hstat
  have hApos : 0 < A := lt_of_lt_of_le (by norm_num) hAhalf
  have hdelta0 := proposition1020_secant_nonneg canonicalXi_proposition1020
    (t := s - 1) (s := s) (by linarith) (by linarith)
  have hdelta := xi_unit_increment_le hs4 hx2
  have hk0 := kappaOneLogSlope_nonneg (u := s - 1) (by linarith)
  have hk := kappaOneLogSlope_le_three_div (u := s - 1) (by linarith)
  have htwo' : 2 / (s - 1) ≤ 4 / s := by
    apply (div_le_div_iff₀ hsm0 hs0).2
    nlinarith
  have hthree : 3 / (s - 1) ≤ 6 / s := by
    apply (div_le_div_iff₀ hsm0 hs0).2
    nlinarith
  have hsmall : 10 / s < 1 / 2 := by
    apply (div_lt_iff₀ hs0).2
    nlinarith [Real.exp_pos 2]
  have hgapUpper : A - m ≤ 10 / s := by
    have hd := hdelta.trans htwo'
    have hkk := hk.trans hthree
    have hsum : (xi s - xi (s - 1)) + kappaOneLogSlope (s - 1) ≤ 10 / s := by
      calc
        _ ≤ 4 / s + 6 / s := add_le_add hd hkk
        _ = 10 / s := by ring
    have htwo0 : 0 ≤ 2 / s := div_nonneg (by norm_num) hs0.le
    have heq : A - m = (xi s - xi (s - 1)) - 2 / s +
        kappaOneLogSlope (s - 1) := by
      dsimp [A, m]
      ring
    rw [heq]
    linarith
  have hmpos : 0 < m := by
    linarith only [hgapUpper, hAhalf, hsmall]
  have hxprev_pos : 0 < xi (s - 1) := by linarith
  have hEqXi := xi_equation (by linarith : 1 < s - 1)
  have hnegxi : Real.exp (-(xi (s - 1))) =
      1 / (1 + (s - 1) * xi (s - 1)) := by
    have he : Real.exp (xi (s - 1)) = 1 + (s - 1) * xi (s - 1) := by
      linarith
    rw [Real.exp_neg, he, one_div]
  have hdenpos : 0 < 1 + (s - 1) * xi (s - 1) := by positivity
  have hdenle : 1 + (s - 1) * xi (s - 1) ≤ s * xi (s - 1) := by
    nlinarith
  have hbase : 1 / (s * xi (s - 1)) ≤ Real.exp (-(xi (s - 1))) := by
    rw [hnegxi]
    exact one_div_le_one_div_of_le hdenpos hdenle
  have htwoS : 2 / s ≤ 1 := by
    apply (div_le_iff₀ hs0).2
    nlinarith
  have hxprev_le : xi (s - 1) ≤ A + c + 1 := by
    dsimp [A]
    linarith
  have hfactor : xi (s - 1) ≤ (2 * c + 4) * A := by
    have hc0 : 0 ≤ c := by linarith
    nlinarith
  have hcp : 0 < 2 * c + 4 := by linarith
  have hexpc : 10 * (2 * c + 4) < Real.exp c := by
    nlinarith [exp_parameter_dominates c hc]
  have hratioConst : 10 / s < A * (Real.exp c * (1 / (s * xi (s - 1)))) := by
    have hdenall : 0 < s * xi (s - 1) := mul_pos hs0 hxprev_pos
    apply (div_lt_iff₀ hs0).2
    have hscaled : (2 * c + 4) * A / xi (s - 1) ≥ 1 := by
      apply (le_div_iff₀ hxprev_pos).2
      simpa [mul_assoc, mul_comm, mul_left_comm] using hfactor
    have hAc : 10 * (2 * c + 4) * A < Real.exp c * A :=
      mul_lt_mul_of_pos_right hexpc hApos
    have hdiv : 10 < Real.exp c * A / xi (s - 1) := by
      apply (lt_div_iff₀ hxprev_pos).2
      calc
        10 * xi (s - 1) ≤ 10 * ((2 * c + 4) * A) :=
          mul_le_mul_of_nonneg_left hfactor (by norm_num)
        _ < Real.exp c * A := by
          simpa [mul_assoc] using hAc
    field_simp [ne_of_gt hxprev_pos]
    nlinarith
  have heqc : Real.exp (-m) =
      Real.exp c * Real.exp (kappaOneLogSlope (s - 1)) *
        Real.exp (-(xi (s - 1))) := by
    dsimp [m]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hexpk : 1 ≤ Real.exp (kappaOneLogSlope (s - 1)) :=
    Real.one_le_exp hk0
  have hExpLower : Real.exp c * (1 / (s * xi (s - 1))) ≤ Real.exp (-m) := by
    rw [heqc]
    have h1 := mul_le_mul_of_nonneg_left hbase (Real.exp_pos c).le
    have h2 := mul_le_mul_of_nonneg_right hexpk
      (Real.exp_pos (-(xi (s - 1)))).le
    simp only [one_mul] at h2
    calc
      Real.exp c * (1 / (s * xi (s - 1))) ≤
          Real.exp c * Real.exp (-(xi (s - 1))) := h1
      _ ≤ Real.exp c * (Real.exp (kappaOneLogSlope (s - 1)) *
            Real.exp (-(xi (s - 1)))) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos c).le
      _ = _ := by ring
  have hrhs : 10 / s < A * Real.exp (-m) :=
    hratioConst.trans_le (mul_le_mul_of_nonneg_left hExpLower hApos.le)
  apply scalar_absorption_of_elementary_bounds hs3 (by simpa [m] using hmpos)
    (by simpa [A] using hApos)
  dsimp [A, m] at hgapUpper hrhs ⊢
  exact hgapUpper.trans_lt hrhs

set_option maxHeartbeats 2400000 in
lemma minusFirstCrossing_scalarRatio_ge_one_local
    {R : ℝ → ℝ} {β c s₀ : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (hadj : h.adjoint = explicitKappaOneAdjointPlus)
    (w : MinusFirstCrossing R xi c β s₀) :
    1 ≤ equation1056ScalarRatio xi c w.s := by
  have hs2 : 2 ≤ w.s := by linarith [h.beta_ge_one, w.beta_add_one_le_s]
  have hs0 : 0 < w.s := by linarith
  have hRs : 0 < R w.s := h.positive w.s (by linarith [w.beta_lt_s₀, w.s₀_lt_s])
  have hadjs : 0 < explicitKappaOneAdjointPlus w.s :=
    explicitKappaOneAdjointPlus_pos (by linarith)
  have hkernelCont : ContinuousOn
      (fun t => Real.exp (-psiMinus explicitKappaOneAdjointPlus xi c t))
      (Icc (w.s - 1) w.s) := by
    intro t ht
    have hd := (psiMinus_kappaOne_hasDerivAt_local
      (c := c) (s := t) (by linarith [ht.1])).continuousAt.neg
    exact (Real.continuous_exp.continuousAt.comp hd).continuousWithinAt
  have hkernelInt : IntervalIntegrable
      (fun t => Real.exp (-psiMinus explicitKappaOneAdjointPlus xi c t))
      volume (w.s - 1) w.s :=
    hkernelCont.intervalIntegrable_of_Icc (by linarith)
  have hprodCont : ContinuousOn
      (fun t => envelopeMinus R xi c t *
        Real.exp (-psiMinus explicitKappaOneAdjointPlus xi c t))
      (Icc (w.s - 1) w.s) := by
    intro t ht
    have hRc : ContinuousAt R t := h.continuous.continuousAt
      (Ioi_mem_nhds (by linarith [ht.1, w.beta_add_one_le_s]))
    have hphase : ContinuousAt (phiMinus xi c) t :=
      ((xiPhase_hasDerivAt canonicalXi_proposition1020 t).sub
        (by simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul c)).continuousAt
    have hkneg := (psiMinus_kappaOne_hasDerivAt_local
      (c := c) (s := t) (by linarith [ht.1])).continuousAt.neg
    exact ((hRc.mul (Real.continuous_exp.continuousAt.comp hphase)).mul
      (Real.continuous_exp.continuousAt.comp hkneg)).continuousWithinAt
  have hprodInt : IntervalIntegrable
      (fun t => envelopeMinus R xi c t *
        Real.exp (-psiMinus explicitKappaOneAdjointPlus xi c t))
      volume (w.s - 1) w.s :=
    hprodCont.intervalIntegrable_of_Icc (by linarith)
  have hpair := Section10Equation1053MinusFirstCrossing.pairing_le_leftEndpoint_kernel
    h hadj w hs2 hprodInt hkernelInt
  have hstat := w.normalizedMinusBase_eq h canonicalXi_proposition1020
  have hAeq : xi w.s - c - 2 / w.s = R (w.s - 1) / (w.s * R w.s) := by
    dsimp [normalizedMinusBase] at hstat
    have hden : w.s * R w.s ≠ 0 := mul_ne_zero (ne_of_gt hs0) (ne_of_gt hRs)
    rw [neg_div] at hstat
    linarith
  have hleftPos : 0 < w.s * explicitKappaOneAdjointPlus w.s * R w.s :=
    mul_pos (mul_pos hs0 hadjs) hRs
  have hratio : equation1056ScalarRatio xi c w.s =
      (envelopeMinus R xi c (w.s - 1) *
        (∫ t in w.s - 1..w.s,
          Real.exp (-psiMinus explicitKappaOneAdjointPlus xi c t))) /
        (w.s * explicitKappaOneAdjointPlus w.s * R w.s) := by
    unfold equation1056ScalarRatio
    rw [hAeq]
    have hadjshift : 0 < explicitKappaOneAdjointPlus (w.s - 1 + 1) := by
      convert hadjs using 1; ring
    rw [exp_neg_psiMinus hadjshift]
    dsimp [envelopeMinus]
    field_simp [ne_of_gt hs0, ne_of_gt hRs, ne_of_gt hadjs, Real.exp_ne_zero]
    rw [show w.s - 1 + 1 = w.s by ring]
    have hcancel : Real.exp (-phiMinus xi c (w.s - 1)) *
        Real.exp (phiMinus xi c (w.s - 1)) = 1 := by
      rw [← Real.exp_add]
      simp
    calc
      (R (w.s - 1) * (∫ t in w.s - 1..w.s,
          Real.exp (-psiMinus explicitKappaOneAdjointPlus xi c t))) *
          explicitKappaOneAdjointPlus w.s =
        (R (w.s - 1) * (∫ t in w.s - 1..w.s,
          Real.exp (-psiMinus explicitKappaOneAdjointPlus xi c t))) *
          explicitKappaOneAdjointPlus w.s * 1 := by ring
      _ = (R (w.s - 1) * (∫ t in w.s - 1..w.s,
          Real.exp (-psiMinus explicitKappaOneAdjointPlus xi c t))) *
          explicitKappaOneAdjointPlus w.s *
          (Real.exp (-phiMinus xi c (w.s - 1)) *
            Real.exp (phiMinus xi c (w.s - 1))) := by rw [hcancel]
      _ = _ := by ring
  rw [hratio]
  exact (le_div_iff₀ hleftPos).2 (by simpa only [one_mul] using hpair)

set_option maxHeartbeats 2400000 in
theorem no_uniform_minusFirstCrossing
    {R : ℝ → ℝ} {β c s₀ : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (hadj : h.adjoint = explicitKappaOneAdjointPlus)
    (h27 : Lemma1027AdjointRComparison R)
    (hβ : β ≤ 3)
    (hc : 1152 ≤ c)
    (w : MinusFirstCrossing R xi c β s₀)
    (hs : stationaryCutoff h27 ≤ w.s) : False := by
  have hstat := w.normalizedMinusBase_eq h canonicalXi_proposition1020
  have hupper := scalarRatio_lt_one_of_stationary h hβ h27 hc hs hstat
  have hlower := minusFirstCrossing_scalarRatio_ge_one_local h hadj w
  exact (not_lt_of_ge hlower) hupper

set_option maxHeartbeats 2400000 in
lemma canonical_eventual_log_lower_local (c : ℝ) :
    ∃ T : ℝ, ∀ s, T ≤ s →
      (1 / 2 : ℝ) * Real.log (Real.exp 1 * s) ≤ xi s - c - 2 / s := by
  let L : ℝ := max 2 (2 * c + 5)
  let T : ℝ := Real.exp L
  refine ⟨T, ?_⟩
  intro s hs
  have hL2 : 2 ≤ L := le_max_left _ _
  have hLc : 2 * c + 5 ≤ L := le_max_right _ _
  have hTpos : 0 < T := Real.exp_pos L
  have hspos : 0 < s := hTpos.trans_le hs
  have hlog : L ≤ Real.log s := by
    rw [← Real.log_exp L]
    exact Real.strictMonoOn_log.monotoneOn hTpos hspos hs
  have hexp1s : Real.exp 1 ≤ s :=
    (Real.exp_le_exp.mpr (by linarith)).trans hs
  have hxi : Real.log s < xi s := log_lt_xi hexp1s
  have hsone : 1 ≤ s := by
    exact (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)).le.trans hexp1s
  have htwo : 2 / s ≤ 2 := (div_le_iff₀ hspos).2 (by nlinarith)
  rw [Real.log_mul (Real.exp_ne_zero 1) (ne_of_gt hspos), Real.log_exp]
  norm_num
  nlinarith

set_option maxHeartbeats 2400000 in
noncomputable def qhatMinusMajorant_of_uniform_stationary
    {R : ℝ → ℝ} {β : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (hadj : h.adjoint = explicitKappaOneAdjointPlus)
    (h27 : Lemma1027AdjointRComparison R)
    (hβ : β ≤ 3)
    (hcompact : ContinuousOn (normalizedMinusBase R xi)
      (Icc β (stationaryCutoff h27))) :
    QhatMinusMajorant R := by
  let S := stationaryCutoff h27
  have hSnum : Real.exp 2 + 21 ≤ S := stationaryCutoff_ge_numeric h27
  have hβS : β < S := by linarith [Real.exp_pos 2]
  have hβoneS : β + 1 ≤ S := by linarith [Real.exp_pos 2]
  have hb := isCompact_Icc.bddAbove_image hcompact
  have hbex : ∃ B : ℝ, ∀ z ∈ normalizedMinusBase R xi '' Icc β S, z ≤ B := by
    rw [bddAbove_def] at hb
    simpa [S] using hb
  let B : ℝ := Classical.choose hbex
  have hB : ∀ z ∈ normalizedMinusBase R xi '' Icc β S, z ≤ B :=
    Classical.choose_spec hbex
  let c : ℝ := max 1152 (B + 1)
  have hc : 1152 ≤ c := le_max_left _ _
  have hinitial : ∀ u ∈ Icc β S, normalizedMinusBase R xi u < c := by
    intro u hu
    have huB : normalizedMinusBase R xi u ≤ B := hB _ ⟨u, hu, rfl⟩
    have hBc : B + 1 ≤ c := le_max_right _ _
    linarith
  have hglobal : ∀ s, 4 ≤ s → normalizedMinusBase R xi s - c ≤ 0 := by
    intro v hv4
    by_cases hvS : v ≤ S
    · have hβv : β ≤ v := hβ.trans (by linarith)
      linarith [hinitial v ⟨hβv, hvS⟩]
    · have hSv : S ≤ v := (lt_of_not_ge hvS).le
      by_contra hn
      have hvreach : c ≤ normalizedMinusBase R xi v := by linarith
      obtain ⟨w, hSw⟩ := minusFirstCrossing_of_reaches h hβS hβoneS
        hinitial hSv hvreach
      exact no_uniform_minusFirstCrossing h hadj h27 hβ hc w hSw
  let hw := canonical_eventual_log_lower_local c
  let T : ℝ := Classical.choose hw
  have hlog := Classical.choose_spec hw
  let U : ℝ := max 4 T
  refine ⟨c, U, 2, le_max_left _ _, by norm_num, ?_, ?_⟩
  · intro s hs
    exact hlog s ((le_max_right 4 T).trans hs)
  · intro s hs
    have hs4 : 4 ≤ s := (le_max_left 4 T).trans hs
    have hs0 : 0 < s := by linarith
    have hRs : 0 < R s := h.positive s (by linarith [hβ])
    have hn := hglobal s hs4
    have hscale : 0 < s * R s := mul_pos hs0 hRs
    have heq :
        -(R (s - 1)) + s * (xi s - c - 2 / s) * R s =
          (s * R s) * (normalizedMinusBase R xi s - c) := by
      dsimp [normalizedMinusBase]
      field_simp [ne_of_gt hs0, ne_of_gt hRs]
      ring
    rw [heq]
    exact mul_nonpos_of_nonneg_of_nonpos hscale.le hn

end Section10Equation1056UniformStationary

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma1027ExplicitAdjoint
section

open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

open Section10Lemma1028FirstCrossing
open Section13QhatMajorantClosure
open Section10Equation1056UniformStationary

set_option maxHeartbeats 1200000 in
noncomputable def explicitLemma1027AdjointPlus (s : ℝ) : ℝ :=
  s ^ 2 - 2 * s + 1 / 2

set_option maxHeartbeats 1200000 in
lemma explicitLemma1027AdjointPlus_pos {s : ℝ} (hs : 2 ≤ s) :
    0 < explicitLemma1027AdjointPlus s := by
  dsimp [explicitLemma1027AdjointPlus]
  nlinarith [sq_nonneg (s - 1)]

set_option maxHeartbeats 1200000 in
noncomputable def lemma1027AdjointRComparison_of_firstCrossingDDEApparatus
    {R : ℝ → ℝ} (h : FirstCrossingDDEApparatus R 3)
    (hadj : h.adjoint = explicitLemma1027AdjointPlus) :
    Lemma1027AdjointRComparison R := by
  refine
    { K := 2
      cutoff := 5
      K_nonneg := by norm_num
      comparison := ?_ }
  intro s hs
  have hs0 : 0 < s := by linarith
  have hsm1 : 3 < s - 1 := by linarith
  have hab : s - 1 ≤ s := by linarith
  have hRanti : AntitoneOn R (Icc (s - 1) s) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (s - 1) s)
    · exact h.continuous.mono (by
        intro u hu
        norm_num at hu ⊢
        linarith [hu.1])
    · intro u hu
      rw [interior_Icc] at hu
      exact (h.original_dde u (by linarith [hu.1])).hasDerivWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have hu0 : 0 < u := by linarith [hu.1]
      have hRu : 0 < R u := h.positive u (by linarith [hu.1])
      have hRum : 0 < R (u - 1) := h.positive (u - 1) (by linarith [hu.1])
      have hnum : 0 < 2 * R u + R (u - 1) := by positivity
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnum.le) hu0.le
  have hqcont : Continuous explicitLemma1027AdjointPlus := by
    unfold explicitLemma1027AdjointPlus
    fun_prop
  have hRcont : ContinuousOn R (Icc (s - 1) s) :=
    h.continuous.mono (by
      intro u hu
      norm_num at hu ⊢
      linarith [hu.1])
  have hint : IntervalIntegrable
      (fun t => explicitLemma1027AdjointPlus (t + 1) * R t)
      volume (s - 1) s := by
    apply ContinuousOn.intervalIntegrable_of_Icc (hab)
    exact (hqcont.comp (continuous_id.add continuous_const)).continuousOn.mul hRcont
  have hconstInt : IntervalIntegrable
      (fun _t : ℝ => explicitLemma1027AdjointPlus (s + 1) * R (s - 1))
      volume (s - 1) s := intervalIntegrable_const
  have hpairBound :
      s * explicitLemma1027AdjointPlus s * R s ≤
        explicitLemma1027AdjointPlus (s + 1) * R (s - 1) := by
    have hp := h.pairing_zero s (by linarith)
    rw [hadj] at hp
    rw [hp]
    calc
      (∫ t in s - 1..s, explicitLemma1027AdjointPlus (t + 1) * R t) ≤
          ∫ _t in s - 1..s,
            explicitLemma1027AdjointPlus (s + 1) * R (s - 1) := by
        apply intervalIntegral.integral_mono_on hab hint hconstInt
        intro t ht
        have htI : t ∈ Icc (s - 1) s := ht
        have hRt : R t ≤ R (s - 1) :=
          hRanti ⟨le_rfl, hab⟩ htI htI.1
        have hqt : explicitLemma1027AdjointPlus (t + 1) ≤
            explicitLemma1027AdjointPlus (s + 1) := by
          dsimp [explicitLemma1027AdjointPlus]
          nlinarith [htI.1, htI.2]
        have hqt0 : 0 ≤ explicitLemma1027AdjointPlus (t + 1) :=
          (explicitLemma1027AdjointPlus_pos (by linarith [htI.1])).le
        have hqnext0 : 0 ≤ explicitLemma1027AdjointPlus (s + 1) :=
          (explicitLemma1027AdjointPlus_pos (by linarith)).le
        exact mul_le_mul hqt hRt (h.positive t (by linarith [htI.1])).le hqnext0
      _ = explicitLemma1027AdjointPlus (s + 1) * R (s - 1) := by
        simp
  have hqnext : 0 < explicitLemma1027AdjointPlus (s + 1) :=
    explicitLemma1027AdjointPlus_pos (by linarith)
  have hRs : 0 < R s := h.positive s (by linarith)
  have hfactor :
      (1 - 2 / s) * explicitLemma1027AdjointPlus (s + 1) ≤
        explicitLemma1027AdjointPlus s := by
    dsimp [explicitLemma1027AdjointPlus]
    field_simp [ne_of_gt hs0]
    nlinarith
  apply le_of_mul_le_mul_left ?_ hqnext
  calc
    explicitLemma1027AdjointPlus (s + 1) * ((1 - 2 / s) * (s * R s)) =
        ((1 - 2 / s) * explicitLemma1027AdjointPlus (s + 1)) * (s * R s) := by ring
    _ ≤ explicitLemma1027AdjointPlus s * (s * R s) :=
      mul_le_mul_of_nonneg_right hfactor (mul_nonneg hs0.le hRs.le)
    _ = s * explicitLemma1027AdjointPlus s * R s := by ring
    _ ≤ explicitLemma1027AdjointPlus (s + 1) * R (s - 1) := hpairBound

set_option maxHeartbeats 1200000 in
noncomputable def section13Qhat_lemma1027AdjointRComparison
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    Lemma1027AdjointRComparison (section13Qhat H) := by
  apply lemma1027AdjointRComparison_of_firstCrossingDDEApparatus
    (section13QhatFirstCrossingData hH)
  rfl

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiSection13MajorantsFinal
section

open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

open BridgeAssembly CutoffCorrectedRatio

namespace Section13MajorantsFinal

def MovingClaim146iiiConclusion
    (H : Section13HatLayers) (d Δ : ℝ) : Prop :=
  ∃ D₀ : ℝ, 1 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
    ∀ (sign : ErrorSign) (s : ℝ),
      2 + sign.epsilon ≤ s → s ≤ sourceSigma D d →
      (∫ t in s..sourceSigma D d, qD H sign.opposite D d Δ t) <
        (1 - 1 / sourceSigma D d) ^ (1 - Δ) *
          lambda H sign D d 0 s

noncomputable def duplicateQhatMajorant
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    (Q : CutoffMajorant (section13Qhat H)) :
    ∀ sign, CutoffMajorant (section13_bridgeAtThree hH sign).Qhat :=
  fun _ => Q

theorem moving_claim14_6_iii_of_singleQhatMajorant
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {d Δ : ℝ} (hd : 0 < d) (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (Q : CutoffMajorant (section13Qhat H)) :
    MovingClaim146iiiConclusion H d Δ := by
  exact moving_claim14_6_iii_of_source_contract_and_cutoffMajorants
    hH hd hΔ0 hΔ1 (duplicateQhatMajorant hH Q)

end Section13MajorantsFinal
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end
