import WorkbenchSuzuki09

/-! Apache-2.0. Selected from the Goldbach workbench at 064e51fa1ca0f23779381a45da25e4ec4f2944fb. See LICENSE-workbench.txt. -/

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144CaseIEvenEndpointSourceLargeLogPointwise
section

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 3000000 in
theorem exists_lemma14_4_caseI_evenEndpoint_sourceLargeLog_pointwise_uniform_in_S
    (H : Section13HatLayers) {d Δ Θ : ℝ}
    (hH : Section13HatSourceContract H)
    (hsrc : SuzukiClaim145SourceParameters d Δ Θ) :
    ∃ C1min CB : ℝ, 1 ≤ C1min ∧ 0 < CB ∧
      ∀ (S : BoundingSieve) (C1 C K : ℝ) (M D : ℕ),
        C1min ≤ C1 → max 3 CB ≤ C → 2 ≤ K →
        HasDimensionOneLocalProductBound S K →
        Even M → 2 ≤ M →
        C1 * K ^ Θ < Real.log (D : ℝ) →
        Lemma144MovingDomainGlobalDepthAt S H C K d Δ (M - 1) 2 →
        suzukiActualT S M D ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊ ≤
          suzukiVProduct S ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊ *
            finiteSourceLayer 1 2 M 2 +
          sigma12InheritedBudget S H M D
            ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊ C K d Δ 2 := by
  have hd1 : 1 < d := by
    have hden : 0 < 1 - Δ := sub_pos.mpr hsrc.hDelta_lt
    have hdenlt : 1 - Δ < 1 := by linarith [hsrc.hDelta_pos]
    have hseven : 7 < 7 / (1 - Δ) := by
      apply (lt_div_iff₀ hden).2
      nlinarith
    linarith [hsrc.h14_1]
  obtain ⟨L, hL, hfinite⟩ :=
    lemma132_finiteSourceLayer_evenEndpoint_uniform_sourceLargeConsumer hH
  obtain ⟨R, hR, _hratio⟩ :=
    proposition131iii_uniform_reverse_adjacent_ratio_of_source hH
  let Amax : ℝ := 1 + 2 * L * R + 12 * R
  have hAmax : 0 ≤ Amax := by dsimp [Amax]; positivity
  obtain ⟨C1coef, hC1coef, hcoef⟩ :=
    exists_caseISourceOrderCoefficient_sourceLargeLog_uniform
      hAmax hsrc.hDelta_pos hsrc.hDelta_lt hsrc.h14_1 hsrc.hTheta_pos
  obtain ⟨C1scalar, hC1scalar, hscalar⟩ :=
    exists_caseI1423_sourceScalar_sourceLargeLog_uniform_of_source hsrc
  obtain ⟨C1B, CB, hC1B, hCB, hcaseB⟩ :=
    claim145_caseB_sigmaZero_uniform_even_in_S H hsrc.hDelta_pos
      hsrc.hDelta_lt hsrc.h14_1 hsrc.one_le_theta hH
  obtain ⟨D12, hD12pos, h12⟩ :=
    exists_sigmaTwelve_internal_contraction_binderUniform_in_S
      (H := H) hH hd1 hsrc.hDelta_pos hsrc.hDelta_lt
  obtain ⟨D146, hD146pos, h146⟩ :=
    eventually_claim14_6_full_internal_at_sourceSigma
      hH hd1 hsrc.hDelta_pos hsrc.hDelta_lt
  obtain ⟨Dg, hDgpos, hg⟩ := exists_caseI_preThreshold_geometry_packet d hd1
  obtain ⟨Dσ, hDσpos, hσlarge⟩ := exists_sourceSigma_three_threshold d hsrc.d_pos
  obtain ⟨Drec, hrec⟩ := eventually_atTop.1
    (eventually_recursiveCoordinate_le_quotient_sourceSigma_uniform hd1)
  obtain ⟨Derr, herr⟩ := eventually_atTop.1
    (eventually_caseI_errorEnvelope_transport_uniform_in_S
      H hH hd1 hsrc.hDelta_pos hsrc.hDelta_lt)
  let Dcut : ℝ := max 4 (max D12 (max D146
    (max Dg (max Dσ (max (Drec : ℝ) (Derr : ℝ))))))
  have hDcut : 0 < Dcut := (by norm_num : (0 : ℝ) < 4).trans_le (le_max_left _ _)
  obtain ⟨C1cut, hC1cut, hcut⟩ :=
    exists_sourceLargeLog_fixedThreshold_of_source hsrc Dcut hDcut
  let C1min : ℝ := max 1 (max C1coef (max C1scalar (max C1B C1cut)))
  have hC1min : 1 ≤ C1min := le_max_left _ _
  refine ⟨C1min, CB, hC1min, hCB, ?_⟩
  intro S C1 C K M D hC1 hCcommon hK hlocal hM hM2 hlarge hglobal
  have hCBC : CB ≤ C := (le_max_right 3 CB).trans hCcommon
  have hC3 : (3 : ℝ) ≤ C := (le_max_left 3 CB).trans hCcommon
  have hCpos : 0 < C := by linarith
  obtain ⟨hC1one, hcoefC1, hscalarC1, hcaseBC1, hcutC1⟩ :
      1 ≤ C1 ∧ C1coef ≤ C1 ∧ C1scalar ≤ C1 ∧ C1B ≤ C1 ∧ C1cut ≤ C1 := by
    simpa only [C1min, max_le_iff] using hC1
  have hDpos : 0 < (D : ℝ) := by
    exact_mod_cast (show 0 < D by
      by_contra hn
      have hD0 : D = 0 := by omega
      subst D
      norm_num at hlarge
      have hC10 : 0 ≤ C1 :=
        (show (0 : ℝ) ≤ 1 by norm_num).trans (hC1min.trans hC1)
      have hKpow : 0 ≤ K ^ Θ := Real.rpow_nonneg (by linarith) _
      nlinarith [mul_nonneg hC10 hKpow])
  have hDcutD : Dcut < (D : ℝ) := hcut C1 K (D : ℝ) hcutC1 hK hDpos hlarge
  obtain ⟨hD4real, hD12, hD146, hDg, hDσ, hDrecReal, hDerrReal⟩ :
      (4 : ℝ) ≤ D ∧ D12 ≤ D ∧ D146 ≤ D ∧ Dg ≤ D ∧ Dσ ≤ D ∧
        (Drec : ℝ) ≤ D ∧ (Derr : ℝ) ≤ D := by
    simpa only [Dcut, max_le_iff] using hDcutD.le
  have hD4 : 4 ≤ D := by exact_mod_cast hD4real
  have hD3 : 3 ≤ D := by omega
  have hD2 : 2 ≤ D := by omega
  have hDrec : Drec ≤ D := by exact_mod_cast hDrecReal
  have hDerr : Derr ≤ D := by exact_mod_cast hDerrReal
  have hσ3 : (3 : ℝ) ≤ sourceSigma (D : ℝ) d := hσlarge _ hDσ
  have h2σ : (2 : ℝ) ≤ sourceSigma (D : ℝ) d := by linarith
  have g := hg D M hDg 2 (by norm_num) h2σ
  let σ : ℝ := sourceSigma (D : ℝ) d
  let z : ℕ := ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊
  have hz : z = ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊ := rfl
  have hDreal : 1 < (D : ℝ) := by exact_mod_cast (show 1 < D by omega)
  have hprime : ∀ p ∈ suzukiSupportedBelow S z, p.Prime := by
    intro p hp
    exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have toFull : ∀ p, p ∈ sigmaOneCarrier (suzukiSupportedBelow S z) D σ 2 →
      p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D σ 2 := by
    intro p hp
    simpa only [sigmaOneCarrier, suzukiSupportedBelow, Finset.mem_filter] using
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1,
        (Finset.mem_filter.mp hp).2⟩
  have hscale : CarrierQuotientThresholdGeometry
      (suzukiSupportedBelow S z) D 2 σ 2 := by
    intro p hp
    exact evenEndpoint_carrier_scale S (by norm_num) (by norm_num [show 4 ≤ D from hD4])
      p (toFull p hp)
  have hrecursiveD := hrec D hDrec S
  have hrecursiveSigma : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S z) D σ 2,
      recursiveCoordinate D p ≤ sourceSigma ((D ⌈/⌉ p : ℕ) : ℝ) d := by
    intro p hp
    exact hrecursiveD 2 (by norm_num) p (toFull p hp)
  have hinheritedFull : ∀ p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D σ 2,
      inheritedCoordinate D p ∈ KappaOneModel.parityDomain 2 (M - 1) := by
    intro p hp
    apply lemma144_caseI_even_endpoint_inherited_domain S hM hM2 hD4 hz p
    apply Finset.mem_filter.mpr
    exact ⟨(Finset.mem_filter.mp hp).1,
      (nat_lt_natCeil_iff_lt_real (natCast_rpow_one_div_pos (by omega) (2 : ℝ)) hz).2
        (Finset.mem_filter.mp hp).2.2⟩
  have herrorD := herr D hDerr S
  have herror : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S z) D σ 2,
      errorEnvelope H (M - 1) (D ⌈/⌉ p : ℕ) d (recursiveCoordinate D p) ≤
        errorEnvelope H (M - 1) (D ⌈/⌉ p : ℕ) d (inheritedCoordinate D p) := by
    intro p hp
    exact herrorD M 2 (by norm_num) hinheritedFull
      (hrecursiveD 2 (by norm_num)) p (toFull p hp)
  have hpoint := evenEndpoint_pointwiseContract_of_movingIH_sourceLargeConsumer
    S H C K d Δ M D 2 (by norm_num) hM hM2 hD4 hscale hrecursiveSigma herror
      (by
        have hC3' : (3 : ℝ) ≤ C := (le_max_left 3 CB).trans hCcommon
        linarith) hglobal
  have h10 := equation14_10_finset_assembly
    (suzukiSupportedBelow S z) S.nu (fun p => suzukiVProduct S p)
    (suzukiActualT S) (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
    (suzukiVProduct S z) 2 C K Δ M D σ 2
    (ne_of_gt (suzukiVProduct_pos S z))
    (by intro p hp; have hpS := (Finset.mem_filter.mp hp).1
        exact (S.nu_pos_of_prime p (hprime p hpS)
          ((Nat.mem_primeFactors.mp (Finset.mem_filter.mp hpS).1).2.1)).le) hpoint
  have h149 : suzukiActualT S M D z =
      suzukiSigmaZero S M D z ((D : ℝ) ^ (1 / σ)) +
        suzukiSigmaOne S M D z ((D : ℝ) ^ (1 / σ)) ((D : ℝ) ^ (1 / (2 : ℝ))) +
          suzukiSigmaTwo S M D z ((D : ℝ) ^ (1 / (2 : ℝ))) := by
    simpa [σ] using suzuki_equation14_9_strict (D := D) (z := z) S hM2
      (fun hOdd => (Nat.not_even_iff_odd.mpr hOdd hM).elim) g.hpowerOrder
  have h11 := caseI_evenEndpointSigma11Edge S hM hM2 h2σ hDreal
    g.hpowerS g.hpowerSigma g.hpowerOrder hK hlocal
  have hceil : ∀ p ∈ S.prodPrimes.primeFactors,
      (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
      (p : ℝ) < (D : ℝ) ^ (1 / (2 : ℝ)) → 2 ≤ p ∧ 2 * p ≤ D := by
    intro p hp hpw hpv
    have hpc : p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D σ 2 := by
      simp only [sigmaOneCarrier, Finset.mem_filter]
      exact ⟨hp, hpw, hpv⟩
    exact ⟨(Nat.prime_of_mem_primeFactors hp).two_le,
      evenEndpoint_carrier_scale S (by norm_num)
        (by norm_num [show 4 ≤ D from hD4]) p hpc⟩
  have hT : ∀ p ∈ S.prodPrimes.primeFactors,
      (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
      (p : ℝ) < (D : ℝ) ^ (1 / (2 : ℝ)) →
      0 ≤ H.T (ErrorSign.ofDepth (M - 1)) (inheritedCoordinate D p) := by
    intro p hp hpw hpv
    have hpc : p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D σ 2 := by
      simp only [sigmaOneCarrier, Finset.mem_filter]
      exact ⟨hp, hpw, hpv⟩
    have hcoord := hinheritedFull p hpc
    have hpred : (M - 1) % 2 = 1 := by
      have hm0 : M % 2 = 0 := Nat.even_iff.mp hM
      omega
    have hcoord0 : 0 < inheritedCoordinate D p := by
      simp only [KappaOneModel.parityDomain, hpred, if_pos, Set.mem_Ioi] at hcoord
      norm_num at hcoord
      linarith
    exact (hH.positive _ _ hcoord0).le
  have hEvenLower : 2 + (ErrorSign.ofDepth M).epsilon ≤ (2 : ℝ) := by
    have hnotOdd : ¬ Odd M := fun ho => (Nat.not_even_iff_odd.mpr ho) hM
    simp [ErrorSign.ofDepth, hnotOdd, ErrorSign.epsilon]
  have hthreshold : H.betaHat + (ErrorSign.ofDepth M).epsilon ≤ (2 : ℝ) := by
    rw [hH.betaHat_eq]
    exact hEvenLower
  obtain ⟨q12, hq12, _h12raw, h12q⟩ :=
    h12 S C K hK hlocal (by linarith [hCcommon]) D M 2 z hD12
      (by norm_num) hEvenLower (by linarith [hσ3]) h2σ hDreal
      g.hpowerS g.hpowerSigma g.hpowerOrder hz hthreshold hceil hT
      (by
        intro p hp hpw hpv
        have hcp := hceil p hp hpw hpv
        exact claim14_13_pointwise_carrier H (by omega) hcp.1 hcp.2 hd1
          hsrc.hDelta_pos (hT p hp hpw hpv))
  have h12qSupported :
      sigmaTwelve (suzukiSupportedBelow S z) S.nu
          (fun p => suzukiVProduct S (p : ℝ))
          (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
          (suzukiVProduct S (z : ℝ)) C K Δ M D σ 2 ≤
        q12.ρ * sigma12InheritedBudget S H M D z C K d Δ 2 +
          caseI1423Sigma12Endpoint S H M D z C K d Δ 2 σ := by
    rw [show suzukiSupportedBelow S z =
      S.prodPrimes.primeFactors.filter (fun p => p < z) from rfl]
    rw [sigmaTwelve_supportedBelow_eq_full S
      (fun p => suzukiVProduct S (p : ℝ))
      (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
      (suzukiVProduct S (z : ℝ)) C K Δ M D z σ 2
      (by dsimp [z]; exact Nat.le_ceil _)]
    simpa [sigma12EndpointRemainder, caseI1423Sigma12Endpoint] using h12q
  have hscalarD := hscalar C1 K (D : ℝ) hscalarC1 hK
    (by exact_mod_cast hD2) hlarge
  have hend := caseI1423EndpointSourceBounds_evenEndpoint_explicit
    S H C K d Δ L R hH hCpos hsrc.hDelta_pos
      hsrc.hDelta_lt hsrc.h14_1 hL hfinite hR _hratio
      D M hD3 hscalarD hM hM2 h2σ
  have hzσ : (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤ (z : ℝ) := by
    simpa [z, σ] using g.hpowerOrder.trans (Nat.le_ceil _)
  have hzeroRaw := hcaseB S C1 C K M D z hcaseBC1 hCBC hK hlocal hD2
    hlarge hM hM2 hzσ
  have hi := (h146 (D : ℝ) hD146).1
  have hEtransport : errorEnvelope H M (D : ℝ) d σ ≤
      errorEnvelope H M (D : ℝ) d 2 := by
    apply errorEnvelope_endpoint_le_of_claim14_6 hH.toSection13HatContract hDreal hi
    rw [hH.betaHat_eq]
    exact ⟨hEvenLower, by simpa [σ] using h2σ⟩
  have hzeroUnit : suzukiSigmaZero S M D z ((D : ℝ) ^ (1 / σ)) ≤
      (CB / C) * caseI1423RemainderUnit
        (sigma12InheritedBudget S H M D z C K d Δ 2) (D : ℝ) σ := by
    apply hzeroRaw.trans
    have hscale := caseI_claim145Scale_le_transported_remainderUnit S H
      (K := K) (Δ := Δ)
      hH hD3 hCpos hCB.le (by norm_num : (1 : ℝ) ≤ 2) h2σ hEtransport
    simpa only [← mul_assoc, div_mul_cancel₀ _ hCpos.ne'] using hscale
  have hAactual : 0 ≤ CB / C + 6 * L * R /
      (C * Real.exp (Real.sqrt K)) + 12 * R := by
    positivity
  have hAupper : CB / C + 6 * L * R /
      (C * Real.exp (Real.sqrt K)) + 12 * R ≤ Amax := by
    have hb := caseI_endpointCoefficient_le_commonScale
      (A := (1 : ℝ)) (C := C) (C145 := CB) (K := K) (L := L) (R := R)
      (by norm_num) hC3 (by simpa using hCBC) (by linarith [hL]) (by linarith [hR])
    norm_num at hb
    simpa [Amax] using hb
  obtain ⟨qgap, hqgap, hcoefGap⟩ := hcoef C1 K (D : ℝ)
    (CB / C + 6 * L * R / (C * Real.exp (Real.sqrt K)) + 12 * R)
    hcoefC1 hK (by exact_mod_cast hD2) hAactual hAupper hlarge
  have hqrho : q12.ρ = qgap.ρ := by rw [hq12, hqgap]
  have hbudget : 0 ≤ sigma12InheritedBudget S H M D z C K d Δ 2 := by
    unfold sigma12InheritedBudget
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg
          (mul_nonneg hCpos.le (Real.exp_pos _).le)
          (suzukiVProduct_pos S (z : ℝ)).le)
        (Real.rpow_nonneg (Real.log_nonneg hDreal.le) _))
      (errorEnvelope_nonneg H M hDreal (by norm_num)
        (hH.positive _ _ (by norm_num)).le)
  have hside : suzukiSigmaZero S M D z ((D : ℝ) ^ (1 / σ)) +
        suzukiVProduct S z * (6 * K ^ 2 * finiteSourceLayer 1 2 (M - 1) 1 /
          Real.log ((D : ℝ) ^ (1 / σ))) +
        caseI1423Sigma12Endpoint S H M D z C K d Δ 2 σ ≤
      (1 - q12.ρ) * sigma12InheritedBudget S H M D z C K d Δ 2 := by
    rw [hqrho]
    exact caseI_three_remainders_le_gap hbudget hzeroUnit hend.1 hend.2 hcoefGap
  have h2raw := lemma144_sigmaTwo_eq_zero_of_kappaOne_caseI
    (N := M) S hD4 (by norm_num : (2 : ℝ) ≤ 2) hz
  have h2 : suzukiSigmaTwo S M D z ((D : ℝ) ^ (1 / (2 : ℝ))) = 0 := by
    simpa [lemma144_realTau_eq_s_of_caseI hD4 (by norm_num : (2 : ℝ) ≤ 2)] using h2raw
  have hmiddle : suzukiSigmaOne S M D z ((D : ℝ) ^ (1 / σ))
      ((D : ℝ) ^ (1 / (2 : ℝ))) ≤
      sigmaEleven (suzukiSupportedBelow S z) S.nu (fun p => suzukiVProduct S p)
          (suzukiVProduct S z) 2 M D σ 2 +
        sigmaTwelve (suzukiSupportedBelow S z) S.nu (fun p => suzukiVProduct S p)
          (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
          (suzukiVProduct S z) C K Δ M D σ 2 := by
    change sigmaOne (suzukiSupportedBelow S z) S.nu (suzukiActualT S) M D σ 2 ≤ _
    exact h10
  dsimp [CaseIEvenEndpointSigma11Edge] at h11
  rw [h149, h2]
  linarith [hmiddle, h11, h12qSupported, hside]

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiCaseIIEndpointCoefficientUniform
section

open scoped Classical BigOperators Interval
open Finset MeasureTheory Set

namespace MathlibNt.SieveTheory

open SuzukiFiniteContinuousLayers
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne

theorem caseII_endpoint_source_layers_uniform
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    ∃ L3 L2 : ℝ, 0 ≤ L3 ∧ 0 ≤ L2 ∧
      ∀ N : ℕ, Odd N → 3 ≤ N →
        finiteSourceLayer 1 2 N 3 ≤ L3 ∧
        finiteSourceLayer 1 2 (N - 1) 2 ≤ L2 := by
  obtain ⟨C, hC, hfinite⟩ :=
    finiteSourceLayer_le_uniform_mul_hat (lemma132_finiteLayerHatUniform_slack hH)
  let L3 : ℝ := C * (3 * max (H.T .plus 3) (H.T .minus 3))
  let L2 : ℝ := C * (2 * max (H.T .plus 2) (H.T .minus 2))
  have hT3p : 0 ≤ H.T .plus 3 := (hH.positive .plus 3 (by norm_num)).le
  have hT3m : 0 ≤ H.T .minus 3 := (hH.positive .minus 3 (by norm_num)).le
  have hT2p : 0 ≤ H.T .plus 2 := (hH.positive .plus 2 (by norm_num)).le
  have hT2m : 0 ≤ H.T .minus 2 := (hH.positive .minus 2 (by norm_num)).le
  refine ⟨L3, L2, ?_, ?_, ?_⟩
  · dsimp [L3]
    positivity
  · dsimp [L2]
    positivity
  · intro N hN hN3
    have hNmod : N % 2 = 1 := Nat.odd_iff.mp hN
    have hpredmod : (N - 1) % 2 = 0 := by omega
    have h3dom : (3 : ℝ) ∈ KappaOneModel.parityDomain 2 N := by
      rw [KappaOneModel.parityDomain, if_pos hNmod]
      norm_num
    have h2dom : (2 : ℝ) ∈ KappaOneModel.parityDomain 2 (N - 1) := by
      rw [KappaOneModel.parityDomain, if_neg (by omega : (N - 1) % 2 ≠ 1)]
      norm_num
    have h3 := hfinite N 3 (by omega) (by norm_num) h3dom
    have h2 := hfinite (N - 1) 2 (by omega) (by norm_num) h2dom
    have hsign3 :
        H.T (ErrorSign.ofDepth N) 3 ≤ max (H.T .plus 3) (H.T .minus 3) := by
      cases ErrorSign.ofDepth N with
      | plus => exact le_max_left _ _
      | minus => exact le_max_right _ _
    have hsign2 :
        H.T (ErrorSign.ofDepth (N - 1)) 2 ≤
          max (H.T .plus 2) (H.T .minus 2) := by
      cases ErrorSign.ofDepth (N - 1) with
      | plus => exact le_max_left _ _
      | minus => exact le_max_right _ _
    constructor
    · calc
        finiteSourceLayer 1 2 N 3 ≤ C * (3 * H.T (ErrorSign.ofDepth N) 3) := h3
        _ ≤ L3 := by
          dsimp [L3]
          gcongr
    · calc
        finiteSourceLayer 1 2 (N - 1) 2 ≤
            C * (2 * H.T (ErrorSign.ofDepth (N - 1)) 2) := h2
        _ ≤ L2 := by
          dsimp [L2]
          gcongr

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiCaseIIExactRatioCoefficients
section

open scoped Classical BigOperators Interval
open Finset MeasureTheory Set

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144KappaOne

noncomputable def caseIIAlgebraicEndpointCoeffSourceLarge
    (N : ℕ) (D σ K : ℝ) : ℝ :=
  9 * K * finiteSourceLayer 1 2 N 3 +
    18 * K ^ 2 * σ * (1 + 3 * K / Real.log D) *
      finiteSourceLayer 1 2 (N - 1) 2

noncomputable def caseIIQDRelativeEndpointCoeffSourceLarge
    (D Δ K : ℝ) : ℝ :=
  216 * K ^ 2 * (1 + 3 * K / Real.log D) * ((3 : ℝ) / 2) ^ Δ

noncomputable def caseIIEndpointRelativeCoeffSourceLarge
    (N : ℕ) (D Δ σ K : ℝ) : ℝ :=
  caseIIAlgebraicEndpointCoeffSourceLarge N D σ K * (Real.log D) ^ (Δ - 1) +
    σ * caseIIQDRelativeEndpointCoeffSourceLarge D Δ K / Real.log D +
    27 * K * (Real.log D) ^ (Δ - 1)

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiRoundedTransportExactRatio
section

open scoped Classical BigOperators Interval
open Finset MeasureTheory Set

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1200000 in
theorem caseII_rounded_transportErr_le_positiveDelta_relative_packet_sourceLarge_coefficients
    (S : BoundingSieve) (H : Section13HatLayers)
    {N D z : ℕ} {yr zr d Δ σ C K B0 s : ℝ}
    (hH : Section13HatContract H 2) (hN : Odd N)
    (hD : Real.exp 1 ≤ (D : ℝ))
    (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hσ : 3 ≤ σ) (hs1 : 1 < s)
    (hK : 0 ≤ K) (_hC : 0 ≤ C)
    (hsmall : (3 : ℝ) ^ d ≤ Real.log (D : ℝ))
    (hE : (1 / 3 : ℝ) ≤ errorEnvelope H N (D : ℝ) d s)
    (hP : 3 ≤ C * Real.exp (Real.sqrt K))
    (hyr : yr = (D : ℝ) ^ (1 / (3 : ℝ)))
    (_hzr : zr = (D : ℝ) ^ (1 / s))
    (hz : z = ⌈zr⌉₊) :
    caseIIRoundedTransportErr S H N (D : ℝ) yr zr d Δ σ C K B0 s +
        suzukiVProduct S (z : ℝ) *
          (K * 3 ^ 2 / (s * Real.log (D : ℝ))) ≤
      B0 + suzukiVProduct S (z : ℝ) *
        (caseIIPositiveDeltaIntegralPart H N (D : ℝ) yr d Δ σ C K s +
          (C * Real.exp (Real.sqrt K)) * errorEnvelope H N (D : ℝ) d s *
            (Real.log (D : ℝ)) ^ (-Δ) *
            caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K) := by
  have hD1 : 1 < (D : ℝ) := (Real.one_lt_exp_iff.mpr (by norm_num)).trans_le hD
  have hD0 : 0 < (D : ℝ) := zero_lt_one.trans hD1
  have hlog1 : 1 ≤ Real.log (D : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.strictMonoOn_log.monotoneOn (Real.exp_pos 1) hD0 hD
  have hlog : 0 < Real.log (D : ℝ) := zero_lt_one.trans_le hlog1
  have hs : 0 < s := zero_lt_one.trans hs1
  have hσ0 : 0 < σ := by linarith
  have hF : 0 ≤ finiteSourceLayer 1 2 N 3 := caseII_finiteSourceLayer_three_nonneg hN
  have hNm : (N - 1) % 2 = 0 := by
    have hnmod : N % 2 = 1 := Nat.odd_iff.mp hN
    omega
  have hFp : 0 ≤ finiteSourceLayer 1 2 (N - 1) 2 := by
    apply finiteSourceLayer_nonneg_on_parityDomain (by norm_num) (N - 1)
    simp [KappaOneModel.parityDomain, hNm]
  have hL : 0 ≤ (Real.log (D : ℝ)) ^ (-Δ) := Real.rpow_nonneg hlog.le _
  have hlogyr : Real.log yr = (1 / 3 : ℝ) * Real.log (D : ℝ) := by
    rw [hyr, Real.log_rpow hD0]
  have hlogw : Real.log ((D : ℝ) ^ (1 / σ)) = (1 / σ) * Real.log (D : ℝ) := by
    rw [Real.log_rpow hD0]
  have hratio : 1 + K / Real.log yr = 1 + 3 * K / Real.log (D : ℝ) := by
    rw [hlogyr]; field_simp [ne_of_gt hlog]
  have hthree : 3 / s ≤ (3 : ℝ) := by
    simpa using div_le_self (by norm_num : (0 : ℝ) ≤ 3) hs1.le
  have hSigma : caseIIEndpointSigma11 K N (D : ℝ) σ =
      6 * K ^ 2 * finiteSourceLayer 1 2 (N - 1) 2 * σ / Real.log (D : ℝ) := by
    unfold caseIIEndpointSigma11; rw [hlogw]; field_simp [ne_of_gt hσ0, ne_of_gt hlog]
  let P : ℝ := C * Real.exp (Real.sqrt K)
  let E : ℝ := errorEnvelope H N (D : ℝ) d s
  have hP0 : 0 ≤ P := by positivity
  have hE0 : 0 ≤ E := by linarith
  have hPE : 1 ≤ P * E := by
    have hP3 : 3 ≤ P := by simpa [P] using hP
    calc 1 = 3 * (1 / 3 : ℝ) := by norm_num
      _ ≤ P * E := mul_le_mul hP3 hE (by norm_num) hP0
  have hmain :
      (3 / s) * (K / Real.log yr) * finiteSourceLayer 1 2 N 3 ≤
        P * E * (9 * K * finiteSourceLayer 1 2 N 3 / Real.log (D : ℝ)) := by
    rw [hlogyr]
    have hbase : 0 ≤ 9 * K * finiteSourceLayer 1 2 N 3 / Real.log (D : ℝ) := by positivity
    calc
      (3 / s) * (K / ((1 / 3 : ℝ) * Real.log (D : ℝ))) * finiteSourceLayer 1 2 N 3 =
          (9 * K * finiteSourceLayer 1 2 N 3 / Real.log (D : ℝ)) / s := by ring
      _ ≤ 9 * K * finiteSourceLayer 1 2 N 3 / Real.log (D : ℝ) := div_le_self hbase hs1.le
      _ = 1 * (9 * K * finiteSourceLayer 1 2 N 3 / Real.log (D : ℝ)) := by ring
      _ ≤ P * E * (9 * K * finiteSourceLayer 1 2 N 3 / Real.log (D : ℝ)) := mul_le_mul_of_nonneg_right hPE hbase
  have h11 :
      (3 / s) * (1 + K / Real.log yr) * caseIIEndpointSigma11 K N (D : ℝ) σ ≤
        P * E * (σ * (18 * K ^ 2 * (1 + 3 * K / Real.log (D : ℝ)) * finiteSourceLayer 1 2 (N - 1) 2) / Real.log (D : ℝ)) := by
    rw [hratio, hSigma]
    let X : ℝ := 6 * K ^ 2 * finiteSourceLayer 1 2 (N - 1) 2 * σ / Real.log (D : ℝ)
    have hX : 0 ≤ X := by dsimp [X]; positivity
    have hratio_pos : 0 ≤ 1 + 3 * K / Real.log (D : ℝ) := by positivity
    have hbase : 0 ≤ σ * (18 * K ^ 2 * (1 + 3 * K / Real.log (D : ℝ)) * finiteSourceLayer 1 2 (N - 1) 2) / Real.log (D : ℝ) := by positivity
    calc
      (3 / s) * (1 + 3 * K / Real.log (D : ℝ)) * X ≤ 3 * (1 + 3 * K / Real.log (D : ℝ)) * X := by gcongr
      _ = σ * (18 * K ^ 2 * (1 + 3 * K / Real.log (D : ℝ)) * finiteSourceLayer 1 2 (N - 1) 2) / Real.log (D : ℝ) := by dsimp [X]; ring
      _ = 1 * (σ * (18 * K ^ 2 * (1 + 3 * K / Real.log (D : ℝ)) * finiteSourceLayer 1 2 (N - 1) 2) / Real.log (D : ℝ)) := by ring
      _ ≤ P * E * (σ * (18 * K ^ 2 * (1 + 3 * K / Real.log (D : ℝ)) * finiteSourceLayer 1 2 (N - 1) 2) / Real.log (D : ℝ)) := mul_le_mul_of_nonneg_right hPE hbase
  have hq3eq : qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ 3 =
      (1 + (3 : ℝ) ^ d / Real.log (D : ℝ)) ^ 2 * ((3 : ℝ) / 2) ^ Δ := qD_opposite_three_eq_of_odd hH hN
  have hx0 : 0 ≤ (3 : ℝ) ^ d / Real.log (D : ℝ) := by positivity
  have hx1 : (3 : ℝ) ^ d / Real.log (D : ℝ) ≤ 1 := (div_le_one hlog).2 hsmall
  have hq3 : qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ 3 ≤ 4 * ((3 : ℝ) / 2) ^ Δ := by
    rw [hq3eq]
    have hp : 0 ≤ ((3 : ℝ) / 2) ^ Δ := Real.rpow_nonneg (by norm_num) _
    apply mul_le_mul_of_nonneg_right _ hp
    nlinarith [sq_nonneg ((3 : ℝ) ^ d / Real.log (D : ℝ))]
  have hq3nonneg : 0 ≤ qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ 3 := by rw [hq3eq]; positivity
  have hqend :
      (3 / s) * (1 + K / Real.log yr) *
          (P * (Real.log (D : ℝ)) ^ (-Δ) *
            (6 * K ^ 2 * qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ 3 /
                Real.log ((D : ℝ) ^ (1 / σ)) * (3 / 3))) ≤
        P * E * ((σ * caseIIQDRelativeEndpointCoeffSourceLarge (D : ℝ) Δ K / Real.log (D : ℝ)) * (Real.log (D : ℝ)) ^ (-Δ)) := by
    rw [hratio, hlogw]
    unfold caseIIQDRelativeEndpointCoeffSourceLarge
    let X : ℝ := P * (Real.log (D : ℝ)) ^ (-Δ)
    have hX : 0 ≤ X := by dsimp [X, P]; positivity
    have htail : 0 ≤ 6 * K ^ 2 * σ / Real.log (D : ℝ) := by positivity
    calc
      (3 / s) * (1 + 3 * K / Real.log (D : ℝ)) *
          (X * (6 * K ^ 2 * qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ 3 /
              ((1 / σ) * Real.log (D : ℝ)) * (3 / 3))) =
          (3 / s) * (1 + 3 * K / Real.log (D : ℝ)) * X *
            (6 * K ^ 2 * σ / Real.log (D : ℝ)) * qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ 3 := by field_simp [ne_of_gt hσ0, ne_of_gt hlog]
      _ ≤ 3 * (1 + 3 * K / Real.log (D : ℝ)) * X *
            (6 * K ^ 2 * σ / Real.log (D : ℝ)) * (4 * ((3 : ℝ) / 2) ^ Δ) := by gcongr
      _ = (σ * (72 * K ^ 2 * (1 + 3 * K / Real.log (D : ℝ)) * P * ((3 : ℝ) / 2) ^ Δ) / Real.log (D : ℝ)) * (Real.log (D : ℝ)) ^ (-Δ) := by dsimp [X]; ring
      _ = P * 1 * (σ * (72 * K ^ 2 * (1 + 3 * K / Real.log (D : ℝ)) * ((3 : ℝ) / 2) ^ Δ) / Real.log (D : ℝ)) * (Real.log (D : ℝ)) ^ (-Δ) := by ring
      _ ≤ P * (3 * E) * (σ * (72 * K ^ 2 * (1 + 3 * K / Real.log (D : ℝ)) * ((3 : ℝ) / 2) ^ Δ) / Real.log (D : ℝ)) * (Real.log (D : ℝ)) ^ (-Δ) := by
        have hbase2 : 0 ≤ P * (σ * (72 * K ^ 2 * (1 + 3 * K / Real.log (D : ℝ)) * ((3 : ℝ) / 2) ^ Δ) / Real.log (D : ℝ)) * (Real.log (D : ℝ)) ^ (-Δ) := by positivity
        have h13 : (1 : ℝ) ≤ 3 * E := by
          calc (1 : ℝ) = 3 * (1 / 3 : ℝ) := by norm_num
            _ ≤ 3 * E := mul_le_mul_of_nonneg_left hE (by norm_num)
        nlinarith
      _ = P * E * ((σ * (216 * K ^ 2 * (1 + 3 * K / Real.log (D : ℝ)) * ((3 : ℝ) / 2) ^ Δ) / Real.log (D : ℝ)) * (Real.log (D : ℝ)) ^ (-Δ)) := by ring
  have hlog_cancel :
      (Real.log (D : ℝ)) ^ (Δ - 1) * (Real.log (D : ℝ)) ^ (-Δ) =
        (Real.log (D : ℝ))⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hlog]
    congr 1
    ring
  have hbracket :
      (3 / s) * (K / Real.log yr) * finiteSourceLayer 1 2 N 3 +
          (3 / s) * (1 + K / Real.log yr) * caseIIEndpointSigma11 K N (D : ℝ) σ +
        (3 / s) * (1 + K / Real.log yr) * caseIIEndpointQD H N (D : ℝ) d Δ σ C K ≤
      caseIIPositiveDeltaIntegralPart H N (D : ℝ) yr d Δ σ C K s +
          P * E * (Real.log (D : ℝ)) ^ (-Δ) *
            caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K -
        P * E * (Real.log (D : ℝ)) ^ (-Δ) *
          (27 * K * (Real.log (D : ℝ)) ^ (Δ - 1)) := by
    have hqsplit :
        (3 / s) * (1 + K / Real.log yr) * caseIIEndpointQD H N (D : ℝ) d Δ σ C K =
          caseIIPositiveDeltaIntegralPart H N (D : ℝ) yr d Δ σ C K s +
            (3 / s) * (1 + K / Real.log yr) *
              (P * (Real.log (D : ℝ)) ^ (-Δ) *
                (6 * K ^ 2 * qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ 3 /
                    Real.log ((D : ℝ) ^ (1 / σ)) * (3 / 3))) := by
      unfold caseIIEndpointQD caseIIPositiveDeltaIntegralPart P
      ring
    rw [hqsplit]
    have ht :
        P * E * (9 * K * finiteSourceLayer 1 2 N 3 / Real.log (D : ℝ)) +
        P * E * (σ * (18 * K ^ 2 * (1 + 3 * K / Real.log (D : ℝ)) * finiteSourceLayer 1 2 (N - 1) 2) / Real.log (D : ℝ)) +
        P * E * ((σ * caseIIQDRelativeEndpointCoeffSourceLarge (D : ℝ) Δ K / Real.log (D : ℝ)) * (Real.log (D : ℝ)) ^ (-Δ)) =
        P * E * (Real.log (D : ℝ)) ^ (-Δ) * caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K -
        P * E * (Real.log (D : ℝ)) ^ (-Δ) * (27 * K * (Real.log (D : ℝ)) ^ (Δ - 1)) := by
      unfold caseIIEndpointRelativeCoeffSourceLarge caseIIAlgebraicEndpointCoeffSourceLarge
      simp only [div_eq_mul_inv]
      rw [← hlog_cancel]
      ring
    linarith [hmain, h11, hqend, ht]
  have hsource :
      K * 3 ^ 2 / (s * Real.log (D : ℝ)) ≤
        P * E * (Real.log (D : ℝ)) ^ (-Δ) *
          (27 * K * (Real.log (D : ℝ)) ^ (Δ - 1)) := by
    have hbase : 0 ≤ 9 * K / Real.log (D : ℝ) := by positivity
    calc
      K * 3 ^ 2 / (s * Real.log (D : ℝ)) =
          (9 * K / Real.log (D : ℝ)) / s := by ring
      _ ≤ 9 * K / Real.log (D : ℝ) := div_le_self hbase hs1.le
      _ ≤ P * E * (9 * K / Real.log (D : ℝ)) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hPE hbase
      _ ≤ P * E * (27 * K / Real.log (D : ℝ)) := by
        have hPE0 : 0 ≤ P * E := hPE.trans' zero_le_one
        apply mul_le_mul_of_nonneg_left _ hPE0
        have : 9 * K / Real.log (D : ℝ) ≤ 27 * K / Real.log (D : ℝ) := by
          apply (div_le_div_iff_of_pos_right hlog).2
          nlinarith
        exact this
      _ = P * E * (Real.log (D : ℝ)) ^ (-Δ) *
          (27 * K * (Real.log (D : ℝ)) ^ (Δ - 1)) := by
        calc
          P * E * (27 * K / Real.log (D : ℝ)) =
              P * E * (27 * K) * (Real.log (D : ℝ))⁻¹ := by
                simp only [div_eq_mul_inv]
                ring
          _ = P * E * (27 * K) *
              ((Real.log (D : ℝ)) ^ (Δ - 1) *
                (Real.log (D : ℝ)) ^ (-Δ)) := by rw [hlog_cancel]
          _ = P * E * (Real.log (D : ℝ)) ^ (-Δ) *
              (27 * K * (Real.log (D : ℝ)) ^ (Δ - 1)) := by ring
  have hbracket_source :
      (3 / s) * (K / Real.log yr) * finiteSourceLayer 1 2 N 3 +
          (3 / s) * (1 + K / Real.log yr) * caseIIEndpointSigma11 K N (D : ℝ) σ +
        (3 / s) * (1 + K / Real.log yr) * caseIIEndpointQD H N (D : ℝ) d Δ σ C K +
        K * 3 ^ 2 / (s * Real.log (D : ℝ)) ≤
      caseIIPositiveDeltaIntegralPart H N (D : ℝ) yr d Δ σ C K s +
        P * E * (Real.log (D : ℝ)) ^ (-Δ) *
          caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K := by
    linarith
  have hVz : suzukiVProduct S (z : ℝ) = suzukiVProduct S zr :=
    suzukiVProduct_natCeil_real_eq S hz
  unfold caseIIRoundedTransportErr
  rw [hVz]
  dsimp [P, E] at hbracket_source ⊢
  simpa only [mul_add, add_assoc, add_left_comm, add_comm] using add_le_add_left
    (mul_le_mul_of_nonneg_left hbracket_source (suzukiVProduct_pos S zr).le) B0

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144CaseIISourceLargeLogUniform
section

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology Asymptotics

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 3600000 in
noncomputable def caseIIConcreteRoundedRelativeBracketSourceLarge
    (N : ℕ) (D d Δ σ K : ℝ) : ℝ :=
  (1 + 3 * K / Real.log D) *
      (1 - 1 / σ) ^ (1 - Δ) * perturbation D d 0 3 +
    caseIIEndpointRelativeCoeffSourceLarge N D Δ σ K

set_option maxHeartbeats 3600000 in
private theorem sourceLargeLog_core_decay
    {d Δ Θ : ℝ} (hsrc : SuzukiClaim145SourceParameters d Δ Θ)
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ C1min : ℝ, 1 ≤ C1min ∧ ∀ (C1 K D : ℝ),
      C1min ≤ C1 → 2 ≤ K → 2 ≤ D → C1 * K ^ Θ < Real.log D →
      M * K ^ 2 * sourceSigma D d ^ 2 * (Real.log D) ^ (Δ - 1) ≤
        5 * (1 - Δ) / 32 := by
  let β : ℝ := 1 - Δ
  have hβ : 0 < β := sub_pos.mpr hsrc.hDelta_lt
  have hd : 0 < d := hsrc.d_pos
  have hΘ : 0 < Θ := hsrc.hTheta_pos
  let η : ℝ := β - (2 / Θ + 3 / d)
  have hη : 0 < η := by
    dsimp [η, β]
    linarith [hsrc.h14_4]
  let B : ℝ := max 1 (128 * M / (5 * β))
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB0 : 0 < B := zero_lt_one.trans_le hB1
  let Xpow : ℝ := B ^ (1 / η)
  have hXpow0 : 0 ≤ Xpow := Real.rpow_nonneg hB0.le _
  have hdom0 :=
    (isLittleO_log_rpow_rpow_atTop 2 (show 0 < 1 / d by positivity)).bound
      (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨Xlog, hXlog⟩ := eventually_atTop.1 hdom0
  let C1min : ℝ := max (max 2 (Real.log 27)) (max Xlog Xpow)
  have hC1 : 1 ≤ C1min := by
    exact (show (1 : ℝ) ≤ 2 by norm_num).trans
      ((le_max_left 2 (Real.log 27)).trans (le_max_left _ _))
  refine ⟨C1min, hC1, ?_⟩
  intro C1 K D hC1C hK hD2 hlarge
  let x : ℝ := Real.log D
  have hK0 : 0 < K := by linarith
  have hK1 : 1 ≤ K := by linarith
  have hKΘ1 : 1 ≤ K ^ Θ := Real.one_le_rpow hK1 hΘ.le
  have hxC1 : C1 < x := by
    calc
      C1 ≤ C1 * K ^ Θ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hKΘ1
          (zero_le_one.trans (hC1.trans hC1C))
      _ < x := by simpa [x] using hlarge
  have hxMin : C1min < x := hC1C.trans_lt hxC1
  have hx2 : 2 < x :=
    (le_max_left 2 (Real.log 27)).trans_lt
      ((le_max_left (max 2 (Real.log 27)) _).trans_lt hxMin)
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hlog27x : Real.log 27 ≤ x :=
    (le_max_right 2 (Real.log 27)).trans
      ((le_max_left (max 2 (Real.log 27)) _).trans hxMin.le)
  have hD1 : 1 < D := by linarith
  have hD0 : 0 < D := zero_lt_one.trans hD1
  have hlog27D : Real.log (27 * D) = Real.log 27 + x := by
    rw [Real.log_mul (by norm_num : (27 : ℝ) ≠ 0) (ne_of_gt hD0)]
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
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hx0)] at h
    have hlog2 : Real.log 2 ≤ Real.log x :=
      Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx2.le
    linarith
  have hlogdom : (Real.log x) ^ 2 ≤ x ^ (1 / d) := by
    have hXlogMin : Xlog ≤ C1min :=
      (le_max_left Xlog Xpow).trans (le_max_right _ _)
    have h := hXlog x (hXlogMin.trans hxMin.le)
    change |Real.log x ^ (2 : ℝ)| ≤ 1 * |x ^ (1 / d)| at h
    rw [Real.rpow_two, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (Real.rpow_nonneg hx0.le _), one_mul] at h
    exact h
  have hll0 : 0 ≤ Real.log (Real.log (27 * D)) := by
    have hinner1 : 1 ≤ Real.log (27 * D) := by
      rw [hlog27D]
      have : 0 < Real.log (27 : ℝ) := Real.log_pos (by norm_num)
      linarith
    exact Real.log_nonneg hinner1
  have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hllsq : Real.log (Real.log (27 * D)) ^ 2 ≤
      4 * (Real.log x) ^ 2 := by
    nlinarith [sq_nonneg (Real.log (Real.log (27 * D)) - 2 * Real.log x)]
  have hsigSq : sourceSigma D d ^ 2 ≤ 4 * x ^ (3 / d) := by
    calc
      sourceSigma D d ^ 2 =
          (x ^ (1 / d)) ^ 2 * Real.log (Real.log (27 * D)) ^ 2 := by
        simp only [sourceSigma, x]
        ring
      _ ≤ (x ^ (1 / d)) ^ 2 * (4 * (Real.log x) ^ 2) := by
        gcongr
      _ ≤ (x ^ (1 / d)) ^ 2 * (4 * x ^ (1 / d)) := by
        gcongr
      _ = 4 * x ^ (3 / d) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
        calc
          x ^ (1 / d * (2 : ℝ)) * (4 * x ^ (1 / d)) =
              4 * (x ^ (1 / d * 2) * x ^ (1 / d)) := by ring
          _ = 4 * x ^ (1 / d * 2 + 1 / d) := by rw [Real.rpow_add hx0]
          _ = 4 * x ^ (3 / d) := by congr 2; ring
  have hKTheta : K ^ Θ < x := by
    calc
      K ^ Θ ≤ C1 * K ^ Θ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (hC1.trans hC1C) (Real.rpow_nonneg hK0.le _)
      _ < x := by simpa [x] using hlarge
  have hKsq : K ^ 2 ≤ x ^ (2 / Θ) := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hK0.le Θ) hKTheta.le
      (show 0 ≤ 2 / Θ by positivity)
    calc
      K ^ 2 = (K ^ Θ) ^ (2 / Θ) := by
        rw [← Real.rpow_mul hK0.le]
        have : Θ * (2 / Θ) = 2 := by field_simp
        rw [this, Real.rpow_two]
      _ ≤ x ^ (2 / Θ) := hpow
  have hprod : K ^ 2 * sourceSigma D d ^ 2 ≤
      4 * x ^ (2 / Θ + 3 / d) := by
    calc
      K ^ 2 * sourceSigma D d ^ 2 ≤
          x ^ (2 / Θ) * (4 * x ^ (3 / d)) :=
        mul_le_mul hKsq hsigSq (sq_nonneg _) (Real.rpow_nonneg hx0.le _)
      _ = 4 * x ^ (2 / Θ + 3 / d) := by
        calc
          x ^ (2 / Θ) * (4 * x ^ (3 / d)) =
              4 * (x ^ (2 / Θ) * x ^ (3 / d)) := by ring
          _ = 4 * x ^ (2 / Θ + 3 / d) := by rw [Real.rpow_add hx0]
  have hdecay : x ^ (-η) ≤ 1 / B := by
    have hXpowMin : Xpow ≤ C1min :=
      (le_max_right Xlog Xpow).trans (le_max_right _ _)
    have hXpowx : Xpow ≤ x := hXpowMin.trans hxMin.le
    have hp := Real.rpow_le_rpow hXpow0 hXpowx hη.le
    have hpId : Xpow ^ η = B := by
      dsimp [Xpow]
      rw [← Real.rpow_mul hB0.le]
      have : (1 / η) * η = 1 := by field_simp
      rw [this, Real.rpow_one]
    rw [hpId] at hp
    have hxη : 0 < x ^ η := Real.rpow_pos_of_pos hx0 _
    rw [Real.rpow_neg hx0.le]
    simpa only [one_div] using one_div_le_one_div_of_le hB0 hp
  have hpowid :
      x ^ (2 / Θ + 3 / d) * x ^ (Δ - 1) = x ^ (-η) := by
    rw [← Real.rpow_add hx0]
    congr 1
    dsimp [η, β]
    ring
  have hMB : 4 * M / B ≤ 5 * β / 32 := by
    have hcoef : 128 * M / (5 * β) ≤ B := le_max_right _ _
    have hscaled := mul_le_mul_of_nonneg_right hcoef
      (show 0 ≤ 5 * β / 32 by positivity)
    have hBpos : 0 < B := hB0
    apply (div_le_iff₀ hBpos).2
    calc
      4 * M = (128 * M / (5 * β)) * (5 * β / 32) := by
        field_simp
        ring
      _ ≤ B * (5 * β / 32) := hscaled
    nlinarith
  change M * K ^ 2 * sourceSigma D d ^ 2 * x ^ (Δ - 1) ≤ _
  calc
    M * K ^ 2 * sourceSigma D d ^ 2 * x ^ (Δ - 1) =
        M * (K ^ 2 * sourceSigma D d ^ 2) * x ^ (Δ - 1) := by ring
    _ ≤ M * (4 * x ^ (2 / Θ + 3 / d)) * x ^ (Δ - 1) := by
      gcongr
    _ = 4 * M * x ^ (-η) := by rw [← hpowid]; ring
    _ ≤ 4 * M * (1 / B) := by gcongr
    _ = 4 * M / B := by ring
    _ ≤ 5 * (1 - Δ) / 32 := by simpa [β] using hMB

set_option maxHeartbeats 3600000 in
private theorem perturbation_three_le_one_add_seven_ratio_sourceLarge
    {D d : ℝ} (hlog : 0 < Real.log D) (hd : 0 ≤ d)
    (hsmall : 3 ^ d ≤ Real.log D) :
    perturbation D d 0 3 ≤ 1 + 7 * (3 ^ d / Real.log D) := by
  exact perturbation_three_le_one_add_seven_ratio hlog hd hsmall

set_option maxHeartbeats 3600000 in
theorem exists_caseIIConcreteRoundedRelativeBracketSourceLarge_gap_uniform
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {d Δ Θ : ℝ} (hsrc : SuzukiClaim145SourceParameters d Δ Θ) :
    ∃ C1min : ℝ, 1 ≤ C1min ∧
      ∀ (C1 K : ℝ) (N D : ℕ),
        C1min ≤ C1 → 2 ≤ K → 2 ≤ D →
        C1 * K ^ Θ < Real.log (D : ℝ) → Odd N → 3 ≤ N →
        27 * (1 - Δ) / (32 * sourceSigma (D : ℝ) d) ≤
          1 - caseIIConcreteRoundedRelativeBracketSourceLarge
            N (D : ℝ) d Δ (sourceSigma (D : ℝ) d) K := by
  obtain ⟨L3, L2, hL3, hL2, hLayers⟩ := caseII_endpoint_source_layers_uniform hH
  let rΔ : ℝ := ((3 : ℝ) / 2) ^ Δ
  let p : ℝ := 3 ^ d
  let J : ℝ := 3 + 28 * p
  let M : ℝ := 9 * L3 + 72 * L2 + 864 * rΔ + 27 + J
  have hr0 : 0 ≤ rΔ := by dsimp [rΔ]; positivity
  have hp0 : 0 < p := by dsimp [p]; positivity
  have hJ0 : 0 ≤ J := by dsimp [J]; positivity
  have hM0 : 0 ≤ M := by dsimp [M]; positivity
  obtain ⟨Cdec, hCdec, hdec⟩ := sourceLargeLog_core_decay hsrc M hM0
  let C1min : ℝ := max Cdec (max (Real.exp 1) p)
  have hCmin : 1 ≤ C1min := hCdec.trans (le_max_left _ _)
  refine ⟨C1min, hCmin, ?_⟩
  intro C1 K N D hC1 hK hD hlarge hN hN3
  let x : ℝ := Real.log (D : ℝ)
  let σ : ℝ := sourceSigma (D : ℝ) d
  let c : ℝ := (1 - 1 / σ) ^ (1 - Δ)
  have hDreal : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hD1 : (1 : ℝ) < D := by exact_mod_cast (show 1 < D by omega)
  have hDreal1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast hD1
  have hx0 : 0 < x := by simpa [x] using Real.log_pos hDreal1
  have hCdecC : Cdec ≤ C1 := (le_max_left _ _).trans hC1
  have hxC : C1 < x := by
    have hK0 : 0 < K := by linarith
    have hKΘ1 : 1 ≤ K ^ Θ := Real.one_le_rpow (by linarith) hsrc.hTheta_pos.le
    calc
      C1 ≤ C1 * K ^ Θ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hKΘ1
          (zero_le_one.trans (hCmin.trans hC1))
      _ < x := by simpa [x] using hlarge
  have hxExp : Real.exp 1 < x :=
    ((le_max_left (Real.exp 1) p).trans (le_max_right Cdec _)).trans_lt
      (hC1.trans_lt hxC)
  have hxp : p < x :=
    ((le_max_right (Real.exp 1) p).trans (le_max_right Cdec _)).trans_lt
      (hC1.trans_lt hxC)
  have hx1 : 1 ≤ x := (Real.one_lt_exp_iff.mpr zero_lt_one).le.trans hxExp.le
  have hK0 : 0 < K := by linarith
  have hK1 : 1 ≤ K := by linarith
  have hKΘ : K ^ Θ < x := by
    calc
      K ^ Θ ≤ C1 * K ^ Θ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (hCmin.trans hC1) (Real.rpow_nonneg hK0.le _)
      _ < x := by simpa [x] using hlarge
  have hTheta1 : 1 ≤ Θ := hsrc.one_le_theta
  have hKlePow : K ≤ K ^ Θ := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hK1 hTheta1
  have hKx : K ≤ x := hKlePow.trans hKΘ.le
  have hfac : 1 + 3 * K / x ≤ 4 := by
    have hratio : K / x ≤ 1 := (div_le_one hx0).2 hKx
    calc
      1 + 3 * K / x = 1 + 3 * (K / x) := by ring
      _ ≤ 1 + 3 * 1 := by gcongr
      _ = 4 := by norm_num
  have hfac0 : 0 ≤ 1 + 3 * K / x := by positivity
  have hDexp : Real.exp (Real.exp 1) ≤ (D : ℝ) := by
    apply (Real.le_log_iff_exp_le (by positivity : (0 : ℝ) < (D : ℝ))).mp
    simpa [x] using hxExp.le
  have hσ1 : 1 < σ := by
    simpa [σ, sourceSigma, SwitchingPrinciple.SuzukiLemma144KappaOne.sourceSigma] using
      SwitchingPrinciple.SuzukiLemma144KappaOne.sourceSigma_gt_one_of_large hsrc.d_pos hDexp
  have hσ0 : 0 < σ := zero_lt_one.trans hσ1
  have hc0 : 0 ≤ c := by
    dsimp [c]
    apply Real.rpow_nonneg
    rw [sub_nonneg, div_le_one hσ0]
    exact hσ1.le
  have hc1 : c ≤ 1 := by
    dsimp [c]
    apply Real.rpow_le_one
    · rw [sub_nonneg, div_le_one hσ0]
      exact hσ1.le
    · linarith [one_div_pos.mpr hσ0]
    · linarith [hsrc.hDelta_lt]
  have hpow0 : 0 ≤ x ^ (Δ - 1) := Real.rpow_nonneg hx0.le _
  have hinvpow : x⁻¹ ≤ x ^ (Δ - 1) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hsrc.hDelta_pos])
  obtain ⟨hLayer3, hLayer2⟩ := hLayers N hN hN3
  have hNm : (N - 1) % 2 = 0 := by
    have := Nat.odd_iff.mp hN
    omega
  have hLayer2nonneg : 0 ≤ finiteSourceLayer 1 2 (N - 1) 2 := by
    apply finiteSourceLayer_nonneg_on_parityDomain (by norm_num) (N - 1)
    simp [KappaOneModel.parityDomain, hNm]
  have hA0 :
      caseIIAlgebraicEndpointCoeffSourceLarge N (D : ℝ) σ K ≤
        9 * K * L3 + 72 * K ^ 2 * σ * L2 := by
    unfold caseIIAlgebraicEndpointCoeffSourceLarge
    change 9 * K * finiteSourceLayer 1 2 N 3 +
      18 * K ^ 2 * σ * (1 + 3 * K / x) * finiteSourceLayer 1 2 (N - 1) 2 ≤ _
    have hfirst : 9 * K * finiteSourceLayer 1 2 N 3 ≤ 9 * K * L3 := by
      exact mul_le_mul_of_nonneg_left hLayer3 (by positivity)
    have hsecond :
        18 * K ^ 2 * σ * (1 + 3 * K / x) * finiteSourceLayer 1 2 (N - 1) 2 ≤
          72 * K ^ 2 * σ * L2 := by
      calc
        _ ≤ 18 * K ^ 2 * σ * 4 * L2 := by
          have hpos : 0 ≤ 18 * K ^ 2 * σ := by positivity
          have hterm2 : (1 + 3 * K / x) * finiteSourceLayer 1 2 (N - 1) 2 ≤ 4 * L2 :=
            mul_le_mul hfac hLayer2 hLayer2nonneg (by norm_num : (0 : ℝ) ≤ 4)
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hterm2 hpos
        _ = 72 * K ^ 2 * σ * L2 := by ring
    exact add_le_add hfirst hsecond
  have hQ :
      caseIIQDRelativeEndpointCoeffSourceLarge (D : ℝ) Δ K ≤
        864 * K ^ 2 * rΔ := by
    unfold caseIIQDRelativeEndpointCoeffSourceLarge
    change 216 * K ^ 2 * (1 + 3 * K / x) * ((3 : ℝ) / 2) ^ Δ ≤ _
    calc
      _ ≤ 216 * K ^ 2 * 4 * rΔ := by gcongr
      _ = 864 * K ^ 2 * rΔ := by ring
  have hbaseUnit : 1 ≤ K * σ := by
    calc
      1 ≤ σ := hσ1.le
      _ ≤ K * σ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hK1 hσ0.le
  have hKsigma : K * σ ≤ K ^ 2 * σ ^ 2 := by
    calc
      K * σ = (K * σ) * 1 := by ring
      _ ≤ (K * σ) * (K * σ) :=
        mul_le_mul_of_nonneg_left hbaseUnit (mul_nonneg hK0.le hσ0.le)
      _ = K ^ 2 * σ ^ 2 := by ring
  let T : ℝ := K ^ 2 * σ ^ 2 * x ^ (Δ - 1)
  have hT0 : 0 ≤ T := by dsimp [T]; positivity
  have hEndScaled :
      caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K * σ ≤
        (9 * L3 + 72 * L2 + 864 * rΔ + 27) * T := by
    unfold caseIIEndpointRelativeCoeffSourceLarge
    change (caseIIAlgebraicEndpointCoeffSourceLarge N (D : ℝ) σ K * x ^ (Δ - 1) +
      σ * caseIIQDRelativeEndpointCoeffSourceLarge (D : ℝ) Δ K / x +
      27 * K * x ^ (Δ - 1)) * σ ≤ _
    have h0 : 9 * K * L3 * x ^ (Δ - 1) * σ ≤ 9 * L3 * T := by
      dsimp [T]
      have hL3pos : 0 ≤ 9 * L3 * x ^ (Δ - 1) := by positivity
      calc
        9 * K * L3 * x ^ (Δ - 1) * σ = (9 * L3 * x ^ (Δ - 1)) * (K * σ) := by ring
        _ ≤ (9 * L3 * x ^ (Δ - 1)) * (K ^ 2 * σ ^ 2) := mul_le_mul_of_nonneg_left hKsigma hL3pos
        _ = 9 * L3 * (K ^ 2 * σ ^ 2 * x ^ (Δ - 1)) := by ring
    have h1 : 72 * K ^ 2 * σ * L2 * x ^ (Δ - 1) * σ = 72 * L2 * T := by
      dsimp [T]
      ring
    have hqinv :
        σ * (864 * K ^ 2 * rΔ) / x * σ ≤ 864 * rΔ * T := by
      rw [div_eq_mul_inv]
      dsimp [T]
      have h864pos : 0 ≤ 864 * rΔ * K ^ 2 * σ ^ 2 := by positivity
      calc
        σ * (864 * K ^ 2 * rΔ) * x⁻¹ * σ =
            864 * rΔ * K ^ 2 * σ ^ 2 * x⁻¹ := by ring
        _ ≤ 864 * rΔ * K ^ 2 * σ ^ 2 * x ^ (Δ - 1) := mul_le_mul_of_nonneg_left hinvpow h864pos
        _ = 864 * rΔ * (K ^ 2 * σ ^ 2 * x ^ (Δ - 1)) := by ring
    have h2 : 27 * K * x ^ (Δ - 1) * σ ≤ 27 * T := by
      dsimp [T]
      have h27pos : 0 ≤ 27 * x ^ (Δ - 1) := by positivity
      calc
        27 * K * x ^ (Δ - 1) * σ = (27 * x ^ (Δ - 1)) * (K * σ) := by ring
        _ ≤ (27 * x ^ (Δ - 1)) * (K ^ 2 * σ ^ 2) := mul_le_mul_of_nonneg_left hKsigma h27pos
        _ = 27 * (K ^ 2 * σ ^ 2 * x ^ (Δ - 1)) := by ring
    calc
      (caseIIAlgebraicEndpointCoeffSourceLarge N (D : ℝ) σ K * x ^ (Δ - 1) +
          σ * caseIIQDRelativeEndpointCoeffSourceLarge (D : ℝ) Δ K / x +
          27 * K * x ^ (Δ - 1)) * σ =
        caseIIAlgebraicEndpointCoeffSourceLarge N (D : ℝ) σ K * x ^ (Δ - 1) * σ +
          σ * caseIIQDRelativeEndpointCoeffSourceLarge (D : ℝ) Δ K / x * σ +
          27 * K * x ^ (Δ - 1) * σ := by ring
      _ ≤ (9 * K * L3 + 72 * K ^ 2 * σ * L2) * x ^ (Δ - 1) * σ +
          σ * (864 * K ^ 2 * rΔ) / x * σ +
          27 * K * x ^ (Δ - 1) * σ := by
        gcongr
      _ = 9 * K * L3 * x ^ (Δ - 1) * σ +
          72 * K ^ 2 * σ * L2 * x ^ (Δ - 1) * σ +
          σ * (864 * K ^ 2 * rΔ) / x * σ +
          27 * K * x ^ (Δ - 1) * σ := by ring
      _ ≤ 9 * L3 * T + 72 * L2 * T + 864 * rΔ * T + 27 * T := by
        exact add_le_add (add_le_add (add_le_add h0 h1.le) hqinv) h2
      _ = (9 * L3 + 72 * L2 + 864 * rΔ + 27) * T := by ring
  have hpLog : 3 ^ d ≤ Real.log (D : ℝ) := by simpa [p, x] using hxp.le
  have hpert := perturbation_three_le_one_add_seven_ratio_sourceLarge
    (D := (D : ℝ)) (d := d) (by simpa [x] using hx0) hsrc.d_pos.le hpLog
  let fac : ℝ := 1 + 3 * K / x
  have hmainPert : fac * c * perturbation (D : ℝ) d 0 3 ≤
      fac * c * (1 + 7 * (p / x)) := by
    exact mul_le_mul_of_nonneg_left hpert (mul_nonneg hfac0 hc0)
  have hexcess : fac * (1 + 7 * (p / x)) - 1 ≤ J * K / x := by
    have hxinv0 : 0 ≤ x⁻¹ := inv_nonneg.mpr hx0.le
    have hxinv1 : x⁻¹ ≤ 1 := (inv_le_one₀ hx0).2 hx1
    have hcross : x⁻¹ * x⁻¹ ≤ x⁻¹ := mul_le_of_le_one_left hxinv0 hxinv1
    dsimp [fac, J]
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    have hcros := mul_le_mul_of_nonneg_left hcross
      (show 0 ≤ 21 * K * p by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hK1 (show 0 ≤ 7 * p by positivity)]
  have hIntegral :
      ((1 + 3 * K / x) * c * perturbation (D : ℝ) d 0 3 - c) * σ ≤
        J * T := by
    have hraw :
        (1 + 3 * K / x) * c * perturbation (D : ℝ) d 0 3 - c ≤ J * K / x := by
      calc
        _ ≤ fac * c * (1 + 7 * (p / x)) - c := by
          simpa [fac] using sub_le_sub_right hmainPert c
        _ = c * (fac * (1 + 7 * (p / x)) - 1) := by ring
        _ ≤ fac * (1 + 7 * (p / x)) - 1 := by
          apply mul_le_of_le_one_left _ hc1
          have hfac1 : 1 ≤ fac := by
            have : 0 ≤ 3 * K / x := by positivity
            dsimp [fac]; linarith
          have hsecond1 : 1 ≤ 1 + 7 * (p / x) := by
            have : 0 ≤ 7 * (p / x) := by positivity
            linarith
          have := mul_le_mul hfac1 hsecond1 (by norm_num : (0 : ℝ) ≤ 1) (by linarith)
          nlinarith
        _ ≤ J * K / x := hexcess
    have hs := mul_le_mul_of_nonneg_right hraw hσ0.le
    dsimp [T]
    calc
      ((1 + 3 * K / x) * c * perturbation (D : ℝ) d 0 3 - c) * σ ≤
          (J * K / x) * σ := hs
      _ = J * (K * σ) * x⁻¹ := by rw [div_eq_mul_inv]; ring
      _ ≤ J * (K ^ 2 * σ ^ 2) * x⁻¹ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKsigma (by positivity)) (by positivity)
      _ ≤ J * (K ^ 2 * σ ^ 2) * x ^ (Δ - 1) := mul_le_mul_of_nonneg_left hinvpow (by positivity)
      _ = J * (K ^ 2 * σ ^ 2 * x ^ (Δ - 1)) := by ring
  have hTotalScaled :
      (caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K +
        ((1 + 3 * K / x) * c * perturbation (D : ℝ) d 0 3 - c)) * σ ≤
          M * T := by
    have hEnd2 : caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K * σ ≤
        (9 * L3 + 72 * L2 + 864 * rΔ + 27) * T := hEndScaled
    have hInt2 : ((1 + 3 * K / x) * c * perturbation (D : ℝ) d 0 3 - c) * σ ≤ J * T := hIntegral
    calc
      (caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K +
        ((1 + 3 * K / x) * c * perturbation (D : ℝ) d 0 3 - c)) * σ =
        caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K * σ +
          ((1 + 3 * K / x) * c * perturbation (D : ℝ) d 0 3 - c) * σ := by ring
      _ ≤ (9 * L3 + 72 * L2 + 864 * rΔ + 27) * T + J * T := add_le_add hEnd2 hInt2
      _ = (9 * L3 + 72 * L2 + 864 * rΔ + 27 + J) * T := by ring
      _ = M * T := by rfl
  have hCore := hdec C1 K (D : ℝ) hCdecC hK hDreal hlarge
  have hCore' : M * T ≤ 5 * (1 - Δ) / 32 := by
    have hTotal : M * T = M * (K ^ 2 * σ ^ 2) * x ^ (Δ - 1) := by
      dsimp [T]
      ring
    have hCoreRe : M * (K ^ 2 * σ ^ 2) * x ^ (Δ - 1) ≤ 5 * (1 - Δ) / 32 := by
      have hd1 : M * (K ^ 2 * σ ^ 2) * x ^ (Δ - 1) = M * K ^ 2 * σ ^ 2 * x ^ (Δ - 1) := by ring
      rw [hd1]
      exact hCore
    rw [hTotal]
    exact hCoreRe
  have hExcess :
      caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K +
          ((1 + 3 * K / x) * c * perturbation (D : ℝ) d 0 3 - c) ≤
        5 * (1 - Δ) / (32 * σ) := by
    apply (le_div_iff₀ (show 0 < 32 * σ by positivity)).2
    nlinarith [hTotalScaled.trans hCore']
  have hGap : (1 - Δ) / σ ≤ 1 - c := by
    simpa [c] using rpow_contraction_gap
      hsrc.hDelta_pos hsrc.hDelta_lt hσ1
  change 27 * (1 - Δ) / (32 * σ) ≤
    1 - ((1 + 3 * K / x) * c * perturbation (D : ℝ) d 0 3 +
      caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K)
  have ht : caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K +
          ((1 + 3 * K / x) * c * perturbation (D : ℝ) d 0 3 - c) ≤
        5 * (1 - Δ) / (32 * σ) := hExcess
  calc
    27 * (1 - Δ) / (32 * σ) = (1 - Δ) / σ - 5 * (1 - Δ) / (32 * σ) := by ring
    _ ≤ 1 - c - 5 * (1 - Δ) / (32 * σ) := by linarith [hGap]
    _ ≤ 1 - c - (caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K + ((1 + 3 * K / x) * c * perturbation (D : ℝ) d 0 3 - c)) := by linarith [ht]
    _ = 1 - ((1 + 3 * K / x) * c * perturbation (D : ℝ) d 0 3 + caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K) := by ring

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiCaseIIExactRatioDirectAssembly
section

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 3000000 in
theorem caseII_total_le_doubleRounded_direct_sourceLarge_relative_natCeil_of_errorTransport
    (S : BoundingSieve) (H : Section13HatLayers)
    {N D y z : ℕ} {σ C C1 K ΘK Δ d B0 s : ℝ}
    (hH : Section13HatContract H 2)
    (hN : Odd N) (hN2 : 2 ≤ N)
    (hycube : ∀ p ∈ suzukiSupportedBelow S y, p ^ 3 < D)
    (hyceil : y = ⌈(D : ℝ) ^ (1 / (3 : ℝ))⌉₊)
    (hyDhalf : (y : ℝ) ≤ (D : ℝ) / 2)
    (h3σ : 3 ≤ σ)
    (hD : Real.exp 1 ≤ (D : ℝ))
    (hDlarge : 2 * Real.log 2 ≤ Real.log (D : ℝ))
    (hwy : (D : ℝ) ^ (1 / σ) ≤ (D : ℝ) ^ (1 / (3 : ℝ)))
    (hy2 : 2 ≤ (y : ℝ))
    (hyr2 : 2 ≤ (D : ℝ) ^ (1 / (3 : ℝ)))
    (hw2 : 2 ≤ (D : ℝ) ^ (1 / σ))
    (hEndpoint : Claim14_5Regime 2 (D : ℝ) σ C1 K ΘK σ →
      (∑ p ∈ suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / σ)⌉₊,
        S.nu p * (∑ m ∈ sourceParityIndices (N - 1),
          suzukiSourceV S m (D ⌈/⌉ p) p)) ≤ B0)
    (hnu : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S y) D σ 3,
      0 ≤ S.nu p)
    (hC : 0 ≤ C)
    (hlog : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S y) D σ 3,
      0 ≤ Real.log ((D ⌈/⌉ p : ℕ) : ℝ))
    (hSourceDomain : ∀ p ∈ sigmaOneCarrier
        (suzukiSupportedBelow S y) D σ 3,
      inheritedCoordinate D p ∈ KappaOneModel.parityDomain 2 (N - 1) ∧
      recursiveCoordinate D p ∈ KappaOneModel.parityDomain 2 (N - 1))
    (hErrorTransport : ∀ p ∈ sigmaOneCarrier
        (suzukiSupportedBelow S y) D σ 3,
      errorEnvelope H (N - 1) ((D ⌈/⌉ p : ℕ) : ℝ) d
          (recursiveCoordinate D p) ≤
        errorEnvelope H (N - 1) ((D ⌈/⌉ p : ℕ) : ℝ) d
          (inheritedCoordinate D p))
    (hIH : NaturalCeilPointwiseInductionContract
      (suzukiSupportedBelow S y)
      (fun n D' p => ∑ m ∈ sourceParityIndices n, suzukiSourceV S m D' p)
      (fun p => suzukiVProduct S p)
      (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
      2 C K Δ N D σ 3)
    (hErrorThreshold : H.betaHat + (ErrorSign.ofDepth N).epsilon ≤ 3)
    (hK : 2 ≤ K)
    (hlocal : HasDimensionOneLocalProductBound S K)
    (hClaim14_6_ii : Claim14_6_MonotoneQPremise H (D : ℝ) d Δ σ)
    (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hCeilFull : ∀ p ∈ S.prodPrimes.primeFactors,
      (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
      (p : ℝ) < (D : ℝ) ^ (1 / (3 : ℝ)) → 2 ≤ p ∧ 2 * p ≤ D)
    (hT : ∀ p ∈ S.prodPrimes.primeFactors,
      (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
      (p : ℝ) < (D : ℝ) ^ (1 / (3 : ℝ)) →
      0 ≤ H.T (ErrorSign.ofDepth (N - 1)) (inheritedCoordinate D p))
    (hClaim14_13 : ∀ p ∈ S.prodPrimes.primeFactors,
      (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
      (p : ℝ) < (D : ℝ) ^ (1 / (3 : ℝ)) →
      Claim14_13PointwisePremise H N (D : ℝ) d Δ
        (Real.log (D : ℝ) / Real.log (p : ℝ)) ((D : ℝ) / (p : ℝ)))
    (hs1 : 1 < s) (hs3 : s ≤ 3)
    (hyrzr : (D : ℝ) ^ (1 / (3 : ℝ)) ≤ (D : ℝ) ^ (1 / s))
    (hyz : y ≤ z) (hyLower : (y - 1) ^ 3 < D) (hyUpper : D ≤ y ^ 3)
    (hzceil : z = ⌈(D : ℝ) ^ (1 / s)⌉₊)
    (hzr2 : 2 ≤ (D : ℝ) ^ (1 / s))
    (hsmall : (3 : ℝ) ^ d ≤ Real.log (D : ℝ))
    (hE : (1 / 3 : ℝ) ≤ errorEnvelope H N (D : ℝ) d s)
    (hcut : 0 ≤ (1 - 1 / σ) ^ (1 - Δ))
    (hClaim14_6_iii : (∫ t in (3 : ℝ)..σ,
        qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ t) ≤
      (1 - 1 / σ) ^ (1 - Δ) *
        lambda H (ErrorSign.ofDepth N) (D : ℝ) d 0 3)
    (hLambdaCubic : lambda H (ErrorSign.ofDepth N) (D : ℝ) d 0 3 ≤
      perturbation (D : ℝ) d 0 3 *
        lambda H (ErrorSign.ofDepth N) (D : ℝ) d 0 s)
    (hP : 3 ≤ C * Real.exp (Real.sqrt K))
    (_hPE : 1 ≤ (C * Real.exp (Real.sqrt K)) *
      errorEnvelope H N (D : ℝ) d s) :
    (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D z) ≤
      B0 + suzukiVProduct S (z : ℝ) *
        (finiteSourceLayer 1 2 N s +
          (C * Real.exp (Real.sqrt K)) *
            errorEnvelope H N (D : ℝ) d s *
            (Real.log (D : ℝ)) ^ (-Δ) *
            caseIIConcreteRoundedRelativeBracketSourceLarge
              N (D : ℝ) d Δ σ K) := by

  let yr : ℝ := (D : ℝ) ^ (1 / (3 : ℝ))
  let zr : ℝ := (D : ℝ) ^ (1 / s)
  have hs : 0 < s := zero_lt_one.trans hs1
  have hK0 : 0 ≤ K := by linarith
  have hσ0 : 0 ≤ σ := by linarith
  have hF0 : 0 ≤ finiteSourceLayer 1 2 N 3 := caseII_finiteSourceLayer_three_nonneg hN
  have hNm : (N - 1) % 2 = 0 := by
    have hnmod : N % 2 = 1 := Nat.odd_iff.mp hN
    omega
  have hF1 : 0 ≤ finiteSourceLayer 1 2 (N - 1) 2 := by
    apply finiteSourceLayer_nonneg_on_parityDomain (by norm_num) (N - 1)
    simp [KappaOneModel.parityDomain, hNm]
  have hSharp :=
    caseII_total_le_from_caseI_endpoint_explicit_rawBase_natCeil_of_errorTransport
      (S := S) (H := H) (N := N) (D := D) (y := y) (z := z)
      (σ := σ) (C := C) (C1 := C1) (K := K) (ΘK := ΘK)
      (Δ := Δ) (d := d) (B0 := B0) (s := s)
      hH hN hN2 hycube hyceil hyDhalf h3σ hD hDlarge hwy hy2 hyr2 hw2
      hEndpoint hnu hC hlog hSourceDomain hErrorTransport hIH
      hErrorThreshold hK hlocal hClaim14_6_ii hΔ0.le hCeilFull hT
      hClaim14_13 hs hs3 hyrzr hyz hyLower hyUpper hzceil hzr2
  have hPacket :=
    caseII_rounded_transportErr_le_positiveDelta_relative_packet_sourceLarge_coefficients
      (S := S) (H := H) (N := N) (D := D) (z := z)
      (yr := yr) (zr := zr) (d := d) (Δ := Δ) (σ := σ)
      (C := C) (K := K) (B0 := B0) (s := s)
      hH hN hD hΔ0 hΔ1 h3σ hs1 hK0 hC hsmall hE hP rfl rfl
      (by simpa [zr] using hzceil)
  have hIntegral := caseIIRoundedIntegralPart_source_relative
    (H := H) (N := N) (D := (D : ℝ)) (yr := yr)
    (d := d) (Δ := Δ) (σ := σ) (C := C) (K := K) (s := s)
    rfl ((Real.one_lt_exp_iff.mpr (by norm_num)).trans_le hD) hs hC hK0
    hcut hClaim14_6_iii hLambdaCubic
  let P : ℝ := C * Real.exp (Real.sqrt K)
  let E : ℝ := errorEnvelope H N (D : ℝ) d s
  let L : ℝ := (Real.log (D : ℝ)) ^ (-Δ)
  let R : ℝ := (1 + 3 * K / Real.log (D : ℝ)) *
    (1 - 1 / σ) ^ (1 - Δ) * perturbation (D : ℝ) d 0 3
  let C_end := caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K
  have hEndpointScaled :
      caseIIRoundedTransportErr S H N (D : ℝ) yr zr d Δ σ C K B0 s +
          suzukiVProduct S (z : ℝ) *
            (K * 3 ^ 2 / (s * Real.log (D : ℝ))) ≤
        B0 + suzukiVProduct S (z : ℝ) *
          (P * E * L * R + P * E * L * C_end) := by
    calc
      _ ≤ B0 + suzukiVProduct S (z : ℝ) *
          (caseIIPositiveDeltaIntegralPart H N (D : ℝ) yr d Δ σ C K s +
            P * E * L * C_end) := by
              simpa [P, E, L, C_end, yr, zr] using hPacket
      _ ≤ B0 + suzukiVProduct S (z : ℝ) *
          (P * E * L * R + P * E * L * C_end) := by
        apply add_le_add le_rfl
        apply mul_le_mul_of_nonneg_left _ (suzukiVProduct_pos S (z : ℝ)).le
        exact add_le_add (by simpa [P, E, L, R] using hIntegral) le_rfl
  calc
    (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D z) ≤
        suzukiVProduct S (z : ℝ) * finiteSourceLayer 1 2 N s +
          (caseIIRoundedTransportErr S H N (D : ℝ) yr zr
            d Δ σ C K B0 s + suzukiVProduct S (z : ℝ) *
              (K * 3 ^ 2 / (s * Real.log (D : ℝ)))) := by
        convert hSharp using 1; ring
    _ ≤ suzukiVProduct S (z : ℝ) * finiteSourceLayer 1 2 N s +
          (B0 + suzukiVProduct S (z : ℝ) *
            (P * E * L * R + P * E * L * C_end)) := by
        linarith [hEndpointScaled]
    _ = B0 + suzukiVProduct S (z : ℝ) *
        (finiteSourceLayer 1 2 N s +
          (C * Real.exp (Real.sqrt K)) *
            errorEnvelope H N (D : ℝ) d s *
            (Real.log (D : ℝ)) ^ (-Δ) *
            caseIIConcreteRoundedRelativeBracketSourceLarge N (D : ℝ) d Δ σ K) := by
      dsimp [P, E, L, R, C_end, caseIIConcreteRoundedRelativeBracketSourceLarge]
      ring

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144CaseIISourceLargeLogMoving
section

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 5000000 in
private theorem caseII_raw_cubic_scale
    (S : BoundingSieve) {D Dmin : ℕ} {d : ℝ}
    (hDmin : 2 ≤ Dmin) (hD : Dmin ^ 2 ≤ D) :
    CarrierQuotientThresholdGeometry
      (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / (3 : ℝ))⌉₊)
      D Dmin (sourceSigma (D : ℝ) d) 3 := by
  exact MathlibNt.SieveTheory.caseII_cubic_carrier_quotient_scale
    (D := D) (Dmin := Dmin) (d := d) S hDmin hD

set_option maxHeartbeats 5000000 in
theorem caseII_sameCAt_to_literal_moving
    (S : BoundingSieve) (H : Section13HatLayers)
    {M D : ℕ} {d Δ C K s : ℝ}
    (h : Lemma144CaseIISameCAt S H M D d Δ C K s) :
    suzukiActualT S M D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
      suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
        (finiteSourceLayer 1 2 M s +
          C * Real.exp (Real.sqrt K) * errorEnvelope H M (D : ℝ) d s *
            (Real.log (D : ℝ)) ^ (-Δ)) := by
  dsimp [Lemma144CaseIISameCAt] at h
  rw [suzukiActualT_eq_parity_sum, ← sourceParityIndices_eq_actualParityCarrier]
  exact h

set_option maxHeartbeats 5000000 in
theorem exists_lemma144_caseII_odd_sameC_sourceLargeLog_uniform_moving_uniform_in_S
    (H : Section13HatLayers)
    {Dmin : ℕ} {d Δ Θ : ℝ}
    (hH : Section13HatSourceContract H)
    (hsrc : SuzukiClaim145SourceParameters d Δ Θ)
    (hDmin : 2 ≤ Dmin) :
    ∃ C1min : ℝ, 1 ≤ C1min ∧
      ∀ (S : BoundingSieve) (C1 C K : ℝ) (N D : ℕ) (s : ℝ),
        C1min ≤ C1 → 3 ≤ C → 2 ≤ K → 2 ≤ D →
        HasDimensionOneLocalProductBound S K →
        C1 * K ^ Θ < Real.log (D : ℝ) →
        Odd N → 3 ≤ N → 1 < s → s ≤ 3 →
        Lemma144MovingDomainGlobalDepthAt S H C K d Δ (N - 1) Dmin →
        Lemma144CaseIISameCAt S H N D d Δ C K s := by
  have hbeta : 0 < 1 - Δ := sub_pos.mpr hsrc.hDelta_lt
  have hd7 : 7 < d := by
    have hfrac : 7 ≤ 7 / (1 - Δ) := by
      rw [le_div_iff₀ hbeta]
      nlinarith [hsrc.hDelta_pos]
    exact hfrac.trans_lt hsrc.h14_1
  have hd1 : 1 < d := by linarith
  obtain ⟨Dg, _hDg, hg⟩ :=
    exists_sourceSigma_doubleRounded_geometry_threshold d hd1
  obtain ⟨Derr, herrorAt⟩ := eventually_atTop.1
    (eventually_caseII_errorEnvelope_transport_uniform_in_S H hH hd1)
  obtain ⟨Dcoord, hcoordinateAt⟩ := eventually_atTop.1
    (eventually_recursiveCoordinate_le_quotient_sourceSigma_uniform hd1)
  obtain ⟨D146, _hD146, h146⟩ :=
    eventually_claim14_6_full_internal_at_sourceSigma
      hH hd1 hsrc.hDelta_pos hsrc.hDelta_lt
  obtain ⟨Cgap, hCgap1, hgap⟩ :=
    exists_caseIIConcreteRoundedRelativeBracketSourceLarge_gap_uniform hH hsrc
  obtain ⟨Ccase, CB, hCcase0, hCB0, hCaseBAll⟩ :=
    claim145_caseB_uniform_in_S H hsrc.hDelta_pos hsrc.hDelta_lt hsrc.h14_1
      hsrc.one_le_theta hH
  obtain ⟨Dconst, _hDconst, hconst3⟩ :=
    exists_claim145_gap_constant_threshold (C := (3 : ℝ)) (C145 := CB)
      (by norm_num) hsrc.hDelta_lt
  let A : ℝ := (1 + 3 * d) * (4 : ℝ) ^ d
  let Dlarge : ℝ := Real.exp (max 1 (3 * A))
  let C1min : ℝ :=
    3 + max 0 Cgap + max 0 Ccase + max 0 Dg +
      (Derr : ℝ) + (Dcoord : ℝ) + max 0 D146 + max 0 Dconst +
      max 0 Dlarge + (Dmin ^ 2 : ℝ)
  have hmGap : 0 ≤ max (0 : ℝ) Cgap := le_max_left _ _
  have hmCase : 0 ≤ max (0 : ℝ) Ccase := le_max_left _ _
  have hmDg : 0 ≤ max (0 : ℝ) Dg := le_max_left _ _
  have hm146 : 0 ≤ max (0 : ℝ) D146 := le_max_left _ _
  have hmConst : 0 ≤ max (0 : ℝ) Dconst := le_max_left _ _
  have hmLarge : 0 ≤ max (0 : ℝ) Dlarge := le_max_left _ _
  have hCmin1 : 1 ≤ C1min := by
    dsimp [C1min]
    nlinarith [hmGap, hmCase, hmDg, hm146, hmConst, hmLarge]
  refine ⟨C1min, hCmin1, ?_⟩
  intro S C1 C K N D s hCmin hC3 hK hD2 hlocal hlarge hN hN3 hs1 hs3 hglobal
  have hCaseB := hCaseBAll S
  have hC10 : 0 ≤ C1 := hCmin1.trans hCmin |>.trans' zero_le_one
  have hK1 : 1 ≤ K := by linarith
  have hKpow : 1 ≤ K ^ Θ := Real.one_le_rpow hK1 hsrc.hTheta_pos.le
  have hC1log : C1 < Real.log (D : ℝ) := by
    calc
      C1 = C1 * 1 := by ring
      _ ≤ C1 * K ^ Θ := mul_le_mul_of_nonneg_left hKpow hC10
      _ < Real.log (D : ℝ) := hlarge
  have hCminlog : C1min < Real.log (D : ℝ) := hCmin.trans_lt hC1log
  have hDnat1 : 1 < D := by omega
  have hDreal1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast hDnat1
  have hD0 : (0 : ℝ) < (D : ℝ) := zero_lt_one.trans hDreal1
  have hlogDlt : Real.log (D : ℝ) < (D : ℝ) := by
    exact (Real.log_le_sub_one_of_pos hD0).trans_lt
      (sub_lt_self _ zero_lt_one)
  have hCminD : C1min < (D : ℝ) := hCminlog.trans hlogDlt
  have hcuts : Cgap ≤ C1min ∧ Ccase ≤ C1min ∧ Dg ≤ C1min ∧
      (Derr : ℝ) ≤ C1min ∧ (Dcoord : ℝ) ≤ C1min ∧ D146 ≤ C1min ∧
      Dconst ≤ C1min ∧ Dlarge ≤ C1min ∧ (Dmin ^ 2 : ℝ) ≤ C1min := by
    dsimp [C1min]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith [le_max_right (0 : ℝ) Cgap, le_max_right (0 : ℝ) Ccase,
        le_max_right (0 : ℝ) Dg, le_max_right (0 : ℝ) D146,
        le_max_right (0 : ℝ) Dconst, le_max_right (0 : ℝ) Dlarge,
        Nat.cast_nonneg (α := ℝ) Derr, Nat.cast_nonneg (α := ℝ) Dcoord,
        sq_nonneg (Dmin : ℝ)]
  obtain ⟨hCgap, hCcase, hDg, hDerrR, hDcoordR, hD146, hDconst, hDlarge, hDsqR⟩ := hcuts
  have hDg := hDg.trans hCminD.le
  have hDerrR := hDerrR.trans hCminD.le
  have hDcoordR := hDcoordR.trans hCminD.le
  have hD146 := hD146.trans hCminD.le
  have hDconst := hDconst.trans hCminD.le
  have hDlarge := hDlarge.trans hCminD.le
  have hDsq : Dmin ^ 2 ≤ D := by exact_mod_cast hDsqR.trans hCminD.le
  have herrorD := herrorAt D (by exact_mod_cast hDerrR) S
  have hcoordinateD := hcoordinateAt D (by exact_mod_cast hDcoordR) S
  have hCgap := hCgap.trans hCmin
  have hCcase := hCcase.trans hCmin
  have hD4 : 4 ≤ D := by
    have : 4 ≤ Dmin ^ 2 := by nlinarith
    exact this.trans hDsq
  have hDnat1 : 1 < D := by omega
  have hDreal1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast hDnat1
  let y : ℕ := ⌈(D : ℝ) ^ (1 / (3 : ℝ))⌉₊
  let z : ℕ := ⌈(D : ℝ) ^ (1 / s)⌉₊
  let σ : ℝ := sourceSigma (D : ℝ) d
  have g := hg S D hDg s hs1 hs3
  have hscale : CarrierQuotientThresholdGeometry
      (suzukiSupportedBelow S y) D Dmin σ 3 := by
    simpa [y, σ] using caseII_raw_cubic_scale (d := d) S hDmin hDsq
  have hceil : ∀ p ∈ S.prodPrimes.primeFactors,
      (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
      (p : ℝ) < (D : ℝ) ^ (1 / (3 : ℝ)) → 2 ≤ p ∧ 2 * p ≤ D := by
    intro p hp _hpl hpu
    have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
    have hrootle : (D : ℝ) ^ (1 / (3 : ℝ)) ≤ (y : ℝ) := by
      simpa [y] using Nat.le_ceil ((D : ℝ) ^ (1 / (3 : ℝ)))
    have hpD : (2 : ℝ) * p ≤ (D : ℝ) := by
      have hpyle : (p : ℝ) ≤ (y : ℝ) := hpu.le.trans hrootle
      linarith [g.hyDhalf]
    exact ⟨hp2, by exact_mod_cast hpD⟩
  have hdomains : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S y) D σ 3,
      inheritedCoordinate D p ∈ KappaOneModel.parityDomain 2 (N - 1) ∧
      recursiveCoordinate D p ∈ KappaOneModel.parityDomain 2 (N - 1) := by
    intro p hpCarrier
    have hp' := hpCarrier
    simp only [sigmaOneCarrier, Finset.mem_filter] at hp'
    have hpFull : p ∈ S.prodPrimes.primeFactors :=
      (Finset.mem_filter.mp hp'.1).1
    obtain ⟨hp2, h2p⟩ := hceil p hpFull hp'.2.1 (by simpa [y] using hp'.2.2)
    have hinherited2 : 2 ≤ inheritedCoordinate D p :=
      (caseII_raw_inherited_gt_two hp2 (by omega) (by simpa [y] using hp'.2.2)).le
    have hrec2 : 2 ≤ recursiveCoordinate D p :=
      hinherited2.trans (coordinate_bounds hp2 h2p).1
    have hNm : (N - 1) % 2 = 0 := by
      have hmod : N % 2 = 1 := Nat.odd_iff.mp hN
      omega
    constructor <;> simp [KappaOneModel.parityDomain, *]
  have herror : CaseIIErrorEnvelopeTransport S H N D d :=
    herrorD N s hN hs1 hs3 (by simpa [y, σ] using hdomains)
  have hsource : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S y) D σ 3,
      finiteSourceLayer 1 2 (N - 1) (recursiveCoordinate D p) ≤
        finiteSourceLayer 1 2 (N - 1) (inheritedCoordinate D p) := by
    intro p hpCarrier
    have hp' := hpCarrier
    simp only [sigmaOneCarrier, Finset.mem_filter] at hp'
    have hpFull : p ∈ S.prodPrimes.primeFactors :=
      (Finset.mem_filter.mp hp'.1).1
    obtain ⟨hp2, h2p⟩ := hceil p hpFull hp'.2.1 (by simpa [y] using hp'.2.2)
    exact finiteSourceLayer_recursive_le_inherited (by norm_num) (N - 1) D p
      hp2 h2p (hdomains p hpCarrier).1 (hdomains p hpCarrier).2
  have hIH : NaturalCeilPointwiseInductionContract
      (suzukiSupportedBelow S y)
      (fun n D' p => ∑ m ∈ sourceParityIndices n, suzukiSourceV S m D' p)
      (fun p => suzukiVProduct S p)
      (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
      2 C K Δ N D σ 3 := by
    intro p hpCarrier
    have hpSupport : p ∈ suzukiSupportedBelow S y :=
      (Finset.mem_filter.mp hpCarrier).1
    have hpPrime : p.Prime :=
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpSupport).1
    have hqmin := ceilDiv_ge_threshold_of_scale hpPrime.pos (hscale p hpCarrier)
    have hq2 : 2 ≤ D ⌈/⌉ p := hDmin.trans hqmin
    change (∑ m ∈ sourceParityIndices (N - 1),
      suzukiSourceV S m (D ⌈/⌉ p) p) ≤ _
    rw [sourceParityIndices_eq_actualParityCarrier,
      ← suzukiActualT_eq_parity_sum]
    have hpCarrierFull : p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D σ 3 := by
      exact Finset.mem_filter.mpr ⟨
        (Finset.mem_filter.mp hpSupport).1, (Finset.mem_filter.mp hpCarrier).2⟩
    exact hglobal (D ⌈/⌉ p) p hqmin hq2 hpPrime.two_le
      (recursiveCoordinate D p) (hdomains p hpCarrier).2
      (by simpa [σ] using hcoordinateD 3 (by norm_num) p hpCarrierFull)
      (recursiveCoordinate_power_identity hpPrime.two_le hq2)
  have hEndpoint : Claim14_5Regime 2 (D : ℝ) σ C K σ σ →
      (∑ p ∈ suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / σ)⌉₊,
        S.nu p * (∑ m ∈ sourceParityIndices (N - 1),
          suzukiSourceV S m (D ⌈/⌉ p) p)) ≤
        caseIIOddClaim145Endpoint S d N D := by
    intro _
    have hrec := suzukiActualT_caseI_recurrence_natCeil
      (S := S) (N := N) (D := D) (s := σ)
      (by omega) (by omega) (by simpa [σ] using g.h3σ) rfl
    rw [caseIIOddClaim145Endpoint]
    simp_rw [sourceParityIndices_eq_actualParityCarrier,
      ← suzukiActualT_eq_parity_sum]
    simpa [σ] using le_of_eq hrec.symm
  have hnu : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S y) D σ 3,
      0 ≤ S.nu p := by
    intro p hp
    have hpf : p ∈ S.prodPrimes.primeFactors :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    exact (S.nu_pos_of_prime p (Nat.mem_primeFactors.mp hpf).1
      (Nat.mem_primeFactors.mp hpf).2.1).le
  have hlog : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S y) D σ 3,
      0 ≤ Real.log ((D ⌈/⌉ p : ℕ) : ℝ) := by
    intro p hp
    have hps : p ∈ suzukiSupportedBelow S y := (Finset.mem_filter.mp hp).1
    have hpPrime : p.Prime :=
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hps).1
    have hqmin := ceilDiv_ge_threshold_of_scale hpPrime.pos (hscale p hp)
    have hq2 : 2 ≤ D ⌈/⌉ p := hDmin.trans hqmin
    exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ D ⌈/⌉ p by omega))
  have hT : ∀ p ∈ S.prodPrimes.primeFactors,
      (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
      (p : ℝ) < (D : ℝ) ^ (1 / (3 : ℝ)) →
      0 ≤ H.T (ErrorSign.ofDepth (N - 1)) (inheritedCoordinate D p) := by
    intro p hp _hpl hpu
    have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
    exact (hH.positive _ _ (by
      have := caseII_raw_inherited_gt_two hp2 hDnat1 hpu
      linarith)).le
  have h1413 : ∀ p ∈ S.prodPrimes.primeFactors,
      (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
      (p : ℝ) < (D : ℝ) ^ (1 / (3 : ℝ)) →
      Claim14_13PointwisePremise H N (D : ℝ) d Δ
        (Real.log (D : ℝ) / Real.log (p : ℝ)) ((D : ℝ) / (p : ℝ)) := by
    intro p hp hpl hpu
    obtain ⟨hp2, h2p⟩ := hceil p hp (by simpa [σ] using hpl) hpu
    exact claim14_13_pointwise_carrier H (by omega) hp2 h2p hd1 hsrc.hDelta_pos
      (by simpa [inheritedCoordinate] using hT p hp hpl hpu)
  obtain ⟨hi, hii, hiiiAll⟩ := h146 (D : ℝ) hD146
  have hsign3 : 2 + (ErrorSign.ofDepth N).epsilon ≤ (3 : ℝ) := by
    rw [ErrorSign.ofDepth_of_odd hN]
    norm_num [ErrorSign.epsilon]
  have hiii := (hiiiAll (ErrorSign.ofDepth N) 3 hsign3 g.h3σ).le
  have hcut : 0 ≤ (1 - 1 / σ) ^ (1 - Δ) := by
    apply Real.rpow_nonneg
    have hσ0 : 0 < σ := by dsimp [σ]; linarith [g.h3σ]
    have : 1 / σ ≤ 1 := (div_le_one hσ0).2 (by linarith [g.h3σ])
    linarith
  have hLambda := lambda_three_le_perturb_three_mul_lambda_caseII
    hH.toSection13HatContract hDreal1 (by linarith : 0 ≤ d)
    (zero_lt_one.trans hs1) hs3
  have hE := one_third_le_errorEnvelope_caseII
    (d := d) hH.toSection13HatContract hN hDreal1 hs1 hs3
  have hP : 3 ≤ C * Real.exp (Real.sqrt K) := by
    have hexp : 1 ≤ Real.exp (Real.sqrt K) := Real.one_le_exp (Real.sqrt_nonneg K)
    calc
      3 ≤ C := hC3
      _ = C * 1 := by ring
      _ ≤ C * Real.exp (Real.sqrt K) :=
        mul_le_mul_of_nonneg_left hexp (by linarith)
  have hPE : 1 ≤ C * Real.exp (Real.sqrt K) * errorEnvelope H N (D : ℝ) d s := by
    nlinarith [mul_le_mul hP hE (by norm_num : (0 : ℝ) ≤ 1 / 3)
      (by positivity : 0 ≤ C * Real.exp (Real.sqrt K))]

  have hrelative :
      (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D z) ≤
        caseIIOddClaim145Endpoint S d N D + suzukiVProduct S (z : ℝ) *
          (finiteSourceLayer 1 2 N s +
            (C * Real.exp (Real.sqrt K)) * errorEnvelope H N (D : ℝ) d s *
              (Real.log (D : ℝ)) ^ (-Δ) *
              caseIIConcreteRoundedRelativeBracketSourceLarge N (D : ℝ) d Δ
                (sourceSigma (D : ℝ) d) K) := by
    exact caseII_total_le_doubleRounded_direct_sourceLarge_relative_natCeil_of_errorTransport
      (S := S) (H := H) (N := N) (D := D) (y := y) (z := z)
      (σ := σ) (C := C) (C1 := C) (K := K) (ΘK := σ)
      (Δ := Δ) (d := d) (B0 := caseIIOddClaim145Endpoint S d N D) (s := s)
      hH.toSection13HatContract hN (by omega) g.hycube g.hyceil g.hyDhalf
      g.h3σ g.hD g.hDlarge g.hwy g.hy2 g.hyr2 g.hw2 hEndpoint hnu
      (by linarith) hlog hdomains herror hIH
      (by
        rw [hH.toSection13HatContract.betaHat_eq, ErrorSign.ofDepth_of_odd hN]
        norm_num [ErrorSign.epsilon])
      hK hlocal (by simpa [σ] using hii) hsrc.hDelta_pos hsrc.hDelta_lt
      (by simpa [σ] using hceil) hT h1413 hs1 hs3 g.hyrzr g.hyz
      g.hyLower g.hyUpper g.hzceil g.hzr2 g.h3dlog hE hcut hiii
      (by rw [ErrorSign.ofDepth_of_odd hN]; exact hLambda) hP hPE
  have hB := hCaseB C1 K N D (sourceSigma (D : ℝ) d)
    hCcase hK hlocal hD2 (by linarith [g.h3σ]) hlarge le_rfl
  have hendpointClaim : caseIIOddClaim145Endpoint S d N D ≤
      CB * claim14_5Scale S H N (D : ℝ) d Δ
        (sourceSigma (D : ℝ) d) K (sourceSigma (D : ℝ) d) := by
    simpa [ActualClaim145BoundAt, caseIIOddClaim145Endpoint] using hB
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have hlogLarge : 3 * A ≤ Real.log (D : ℝ) := by
    have hmax : max 1 (3 * A) ≤ Real.log (D : ℝ) := by
      apply (Real.le_log_iff_exp_le hD0).2
      exact hDlarge
    exact (le_max_right 1 (3 * A)).trans hmax
  have hcoordLarge : A ≤ (1 / 3 : ℝ) * Real.log (D : ℝ) := by linarith
  have hs0 : 0 < s := zero_lt_one.trans hs1
  have hrootD : (D : ℝ) ^ (1 / s) ≤ (D : ℝ) := by
    have hexp : 1 / s ≤ (1 : ℝ) := by rw [div_le_one hs0]; exact hs1.le
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hDreal1.le hexp
  have hzDnat : z ≤ D := by dsimp [z]; exact Nat.ceil_le.mpr hrootD
  have hzD : (z : ℝ) ≤ (D : ℝ) := by exact_mod_cast hzDnat
  have hV := suzukiVProduct_mono_antitone S hzD
  have hsdomain : s ∈ KappaOneModel.parityDomain 2 N := by
    rw [KappaOneModel.parityDomain, Nat.odd_iff.mp hN]
    norm_num
    exact hs1
  have hEtransport := errorEnvelope_coordinate_transport_full
    hH.toSection13HatContract
    (N := N) (D := (D : ℝ)) (d := d) (σ := sourceSigma (D : ℝ) d)
    (x := s) (y := sourceSigma (D : ℝ) d)
    (by linarith) hDreal1 (by simpa [A] using hcoordLarge) hi hsdomain
    (hs3.trans g.h3σ) le_rfl
  have hEσ0 : 0 ≤ errorEnvelope H N (D : ℝ) d (sourceSigma (D : ℝ) d) :=
    errorEnvelope_nonneg H N hDreal1 (by linarith [g.h3σ])
      (hH.positive (ErrorSign.ofDepth N) _ (by linarith [g.h3σ])).le
  have hL : 0 ≤ (Real.log (D : ℝ)) ^ (-Δ) :=
    Real.rpow_nonneg (Real.log_pos hDreal1).le _
  have hVD : 0 ≤ claim14_5VProduct S (D : ℝ) := by
    simpa [claim14_5VProduct, suzukiVProduct] using
      (suzukiVProduct_pos S (D : ℝ)).le
  have hVz : claim14_5VProduct S (D : ℝ) ≤ suzukiVProduct S (z : ℝ) := by
    simpa [claim14_5VProduct, suzukiVProduct] using hV
  have hconstBase := hconst3 (D : ℝ) hDconst
  have hconstant : CB ≤ 27 * C * (1 - Δ) * Real.log (D : ℝ) / 32 := by
    calc
      CB ≤ 27 * 3 * (1 - Δ) * Real.log (D : ℝ) / 32 := hconstBase
      _ ≤ 27 * C * (1 - Δ) * Real.log (D : ℝ) / 32 := by
        gcongr
  have hgapD := hgap C1 K N D hCgap hK hD2 hlarge hN hN3
  have hscale :
      CB * claim14_5Scale S H N (D : ℝ) d Δ
          (sourceSigma (D : ℝ) d) K (sourceSigma (D : ℝ) d) ≤
        suzukiVProduct S (z : ℝ) *
          ((C * Real.exp (Real.sqrt K) * errorEnvelope H N (D : ℝ) d s *
              (Real.log (D : ℝ)) ^ (-Δ)) *
            (1 - caseIIConcreteRoundedRelativeBracketSourceLarge N (D : ℝ)
              d Δ (sourceSigma (D : ℝ) d) K)) := by
    unfold claim14_5Scale
    simpa [z, mul_assoc] using claim145_endpoint_absorbed_by_caseII_gap
      hVD hVz (Real.exp_pos (Real.sqrt K)).le hEσ0 hEtransport hL
      (Real.log_pos hDreal1) (by linarith [g.h3σ]) hsrc.hDelta_lt.le
      hCB0.le (by linarith : 0 ≤ C) hgapD hconstant
  have hendpoint : caseIIOddClaim145Endpoint S d N D ≤
      suzukiVProduct S (z : ℝ) *
        ((C * Real.exp (Real.sqrt K) * errorEnvelope H N (D : ℝ) d s *
            (Real.log (D : ℝ)) ^ (-Δ)) *
          (1 - caseIIConcreteRoundedRelativeBracketSourceLarge N (D : ℝ)
            d Δ (sourceSigma (D : ℝ) d) K)) := hendpointClaim.trans hscale
  dsimp [Lemma144CaseIISameCAt]
  simpa [sourceParityIndices, z] using
    (caseII_sameC_of_relative_and_endpoint_gap
      (scale := C * Real.exp (Real.sqrt K) * errorEnvelope H N (D : ℝ) d s *
        (Real.log (D : ℝ)) ^ (-Δ))
      (bracket := caseIIConcreteRoundedRelativeBracketSourceLarge N (D : ℝ)
        d Δ (sourceSigma (D : ℝ) d) K)
      hendpoint hrelative)

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144NoDminMovingBridge
section

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1200000 in
theorem claim14_5VProduct_le_suzukiVProduct
    (S : BoundingSieve) {z D : ℝ} (hzD : z ≤ D) :
    claim14_5VProduct S D ≤ suzukiVProduct S z := by
  simpa only [claim14_5VProduct, suzukiVProduct] using
    (suzukiVProduct_mono_antitone S hzD)

set_option maxHeartbeats 1200000 in
theorem ActualClaim145BoundAt.to_lemma144_moving_of_scalar
    (S : BoundingSieve) (H : Section13HatLayers)
    {C C145 K d Δ s : ℝ} {N D : ℕ}
    (hC145 : 0 ≤ C145)
    (hH : Section13HatSourceContract H)
    (hD : 2 ≤ D) (hs : s ∈ KappaOneModel.parityDomain 2 N)
    (hzD : (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) ≤ (D : ℝ))
    (hscalar : C145 / (Real.log (D : ℝ) * sourceSigma (D : ℝ) d) ≤ C)
    (hclaim : ActualClaim145BoundAt S H N D d Δ K s C145) :
    suzukiActualT S N D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
      suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
        (finiteSourceLayer 1 2 N s +
          C * Real.exp (Real.sqrt K) * errorEnvelope H N (D : ℝ) d s *
            (Real.log (D : ℝ)) ^ (-Δ)) := by
  have hD1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast (show 1 < D by omega)
  have hlog : 0 < Real.log (D : ℝ) := Real.log_pos hD1
  have hsig : 0 < sourceSigma (D : ℝ) d := sourceSigma_pos_of_nat_two_le hD
  have hs0 : 0 < s := by
    by_cases hodd : N % 2 = 1
    · rw [KappaOneModel.parityDomain, if_pos hodd] at hs
      norm_num at hs
      exact lt_trans zero_lt_one hs
    · rw [KappaOneModel.parityDomain, if_neg hodd] at hs
      exact lt_of_lt_of_le (by norm_num) hs
  have hE : 0 ≤ errorEnvelope H N (D : ℝ) d s :=
    errorEnvelope_nonneg H N hD1 hs0.le
      (hH.toSection13HatContract.positive _ s hs0).le
  have hL : 0 ≤ (Real.log (D : ℝ)) ^ (-Δ) := Real.rpow_nonneg hlog.le _
  have hV := claim14_5VProduct_le_suzukiVProduct S hzD
  have hV0 : 0 ≤ claim14_5VProduct S (D : ℝ) := by
    simpa [claim14_5VProduct, suzukiVProduct] using
      (suzukiVProduct_pos S (D : ℝ)).le
  have hVz0 : 0 ≤ suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) :=
    (suzukiVProduct_pos S _).le
  have hratio0 : 0 ≤ C145 / (Real.log (D : ℝ) * sourceSigma (D : ℝ) d) :=
    div_nonneg hC145 (mul_pos hlog hsig).le
  have hmain := finiteSourceLayer_nonneg_on_parityDomain (by norm_num : (1 : ℝ) < 2) N hs
  change suzukiActualT S N D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
    C145 * claim14_5Scale S H N (D : ℝ) d Δ (sourceSigma (D : ℝ) d) K s at hclaim
  apply hclaim.trans
  unfold claim14_5Scale
  calc
    C145 * (claim14_5VProduct S (D : ℝ) *
          (Real.exp (Real.sqrt K) /
            (Real.log (D : ℝ) * sourceSigma (D : ℝ) d)) *
          errorEnvelope H N (D : ℝ) d s * (Real.log (D : ℝ)) ^ (-Δ))
        = claim14_5VProduct S (D : ℝ) *
            (C145 / (Real.log (D : ℝ) * sourceSigma (D : ℝ) d) *
              Real.exp (Real.sqrt K) * errorEnvelope H N (D : ℝ) d s *
                (Real.log (D : ℝ)) ^ (-Δ)) := by ring
    _ ≤ suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
          (C * Real.exp (Real.sqrt K) * errorEnvelope H N (D : ℝ) d s *
            (Real.log (D : ℝ)) ^ (-Δ)) := by
      gcongr
    _ ≤ suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
          (finiteSourceLayer 1 2 N s +
            C * Real.exp (Real.sqrt K) * errorEnvelope H N (D : ℝ) d s *
              (Real.log (D : ℝ)) ^ (-Δ)) := by
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hmain) hVz0

set_option maxHeartbeats 1200000 in
noncomputable def claim145UniformNormalizationConstant (C145 d : ℝ) : ℝ :=
  C145 / (Real.log 2 * sourceSigma 2 d)

set_option maxHeartbeats 1200000 in
theorem claim145_uniform_scalar_normalization
    (C145 d : ℝ) (hC145 : 0 ≤ C145) (hd : 0 < d) :
    0 ≤ claim145UniformNormalizationConstant C145 d ∧
      ∀ D : ℕ, 2 ≤ D →
        C145 / (Real.log (D : ℝ) * sourceSigma (D : ℝ) d) ≤
          claim145UniformNormalizationConstant C145 d := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hinner2 : 1 < Real.log (27 * (2 : ℝ)) := by
    have harg : 0 < 27 * (2 : ℝ) := by norm_num
    apply (Real.lt_log_iff_exp_lt harg).2
    exact Real.exp_one_lt_d9.trans (by norm_num)
  have hsigma2 : 0 < sourceSigma 2 d := by
    unfold sourceSigma
    exact mul_pos (Real.rpow_pos_of_pos hlog2 _) (Real.log_pos hinner2)
  have hden2 : 0 < Real.log 2 * sourceSigma 2 d := mul_pos hlog2 hsigma2
  constructor
  · exact div_nonneg hC145 hden2.le
  intro D hD
  have hDreal : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hDpos : 0 < (D : ℝ) := by positivity
  have hlogD : 0 < Real.log (D : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < D by omega))
  have hlog_mono : Real.log (2 : ℝ) ≤ Real.log (D : ℝ) :=
    Real.strictMonoOn_log.monotoneOn (by norm_num) hDpos hDreal
  have hrpow_mono :
      (Real.log (2 : ℝ)) ^ (1 / d) ≤
        (Real.log (D : ℝ)) ^ (1 / d) :=
    Real.rpow_le_rpow hlog2.le hlog_mono (by positivity)
  have h27mono : (27 : ℝ) * 2 ≤ 27 * (D : ℝ) := by nlinarith
  have hlog27Dpos : 0 < Real.log (27 * (D : ℝ)) :=
    Real.log_pos (by nlinarith)
  have hlog27mono :
      Real.log (27 * (2 : ℝ)) ≤ Real.log (27 * (D : ℝ)) :=
    Real.strictMonoOn_log.monotoneOn
      (show 0 < 27 * (2 : ℝ) by norm_num)
      (show 0 < 27 * (D : ℝ) by positivity) h27mono
  have hloglog_mono :
      Real.log (Real.log (27 * (2 : ℝ))) ≤
        Real.log (Real.log (27 * (D : ℝ))) :=
    Real.strictMonoOn_log.monotoneOn
      (show 0 < Real.log (27 * (2 : ℝ)) by linarith [hinner2])
      hlog27Dpos hlog27mono
  have hsigma_mono : sourceSigma 2 d ≤ sourceSigma (D : ℝ) d := by
    unfold sourceSigma
    exact mul_le_mul hrpow_mono hloglog_mono
      (Real.log_pos hinner2).le (Real.rpow_nonneg hlogD.le _)
  have hden_mono :
      Real.log 2 * sourceSigma 2 d ≤
        Real.log (D : ℝ) * sourceSigma (D : ℝ) d :=
    mul_le_mul hlog_mono hsigma_mono hsigma2.le hlogD.le
  exact div_le_div_of_nonneg_left hC145 hden2 hden_mono

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144NoDminFullInduction
section

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1200000 in
theorem natCeil_rpow_le_self_on_parityDomain
    {N D : ℕ} {s : ℝ} (hD : 2 ≤ D)
    (hs : s ∈ KappaOneModel.parityDomain 2 N) :
    ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤ D := by
  have hs1 : 1 < s := by
    by_cases hodd : N % 2 = 1
    · simp [KappaOneModel.parityDomain, hodd] at hs
      norm_num at hs ⊢
      exact hs
    · have hs2 : 2 ≤ s := by
        simpa [KappaOneModel.parityDomain, hodd] using hs
      linarith
  have hs0 : 0 < s := zero_lt_one.trans hs1
  apply Nat.ceil_le.mpr
  calc
    (D : ℝ) ^ (1 / s) ≤ (D : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ D by omega))
        ((div_le_one hs0).2 hs1.le)
    _ = (D : ℝ) := Real.rpow_one _

set_option maxHeartbeats 1200000 in
theorem actualClaim145_to_moving_at_common_constant
    (S : BoundingSieve) (H : Section13HatLayers)
    {C C145 K d Δ s : ℝ} {N D : ℕ}
    (hC145 : 0 ≤ C145) (hd : 0 < d)
    (hCnorm : claim145UniformNormalizationConstant C145 d ≤ C)
    (hH : Section13HatSourceContract H)
    (hD : 2 ≤ D) (hs : s ∈ KappaOneModel.parityDomain 2 N)
    (hclaim : ActualClaim145BoundAt S H N D d Δ K s C145) :
    suzukiActualT S N D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
      suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
        (finiteSourceLayer 1 2 N s +
          C * Real.exp (Real.sqrt K) * errorEnvelope H N (D : ℝ) d s *
            (Real.log (D : ℝ)) ^ (-Δ)) := by
  apply ActualClaim145BoundAt.to_lemma144_moving_of_scalar S H hC145 hH hD hs
    (by exact_mod_cast natCeil_rpow_le_self_on_parityDomain hD hs)
  · exact (claim145_uniform_scalar_normalization C145 d hC145 hd).2 D hD |>.trans hCnorm
  · exact hclaim

set_option maxHeartbeats 1200000 in
theorem lemma14_4_noDmin_successor_of_actual_cases
    (S : BoundingSieve) (H : Section13HatLayers)
    {C C145 K d Δ C1 Θ : ℝ} (N : ℕ)
    (hC145 : 0 ≤ C145) (hd : 0 < d)
    (hCnorm : claim145UniformNormalizationConstant C145 d ≤ C)
    (hH : Section13HatSourceContract H)
    (_hK : 2 ≤ K) (_hlocal : HasDimensionOneLocalProductBound S K)
    (hpred : Lemma144MovingDomainNatCeilAt S H C K d Δ N 2)
    (hclaim : ∀ (D : ℕ) (s : ℝ),
      2 ≤ D → 2 ≤ s →
      (Real.log (D : ℝ) ≤ C1 * K ^ Θ ∨ sourceSigma (D : ℝ) d ≤ s) →
      ActualClaim145BoundAt S H (N + 1) D d Δ K s C145)
    (hcaseI : ∀ (D : ℕ) (s : ℝ),
      2 ≤ D → s ∈ KappaOneModel.parityDomain 2 (N + 1) →
      s ≤ sourceSigma (D : ℝ) d →
      2 ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊ →
      ¬ (Real.log (D : ℝ) ≤ C1 * K ^ Θ ∨ sourceSigma (D : ℝ) d ≤ s) →
      ¬ Lemma144CaseIIFinalSide (N + 1) s →
      Lemma144MovingDomainGlobalDepthAt S H C K d Δ N 2 →
      suzukiActualT S (N + 1) D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
        suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
          (finiteSourceLayer 1 2 (N + 1) s +
            C * Real.exp (Real.sqrt K) * errorEnvelope H (N + 1) (D : ℝ) d s *
              (Real.log (D : ℝ)) ^ (-Δ)))
    (hcaseII : ∀ (D : ℕ) (s : ℝ),
      2 ≤ D → s ∈ KappaOneModel.parityDomain 2 (N + 1) →
      s ≤ sourceSigma (D : ℝ) d →
      2 ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊ →
      Lemma144CaseIIFinalSide (N + 1) s →
      Lemma144MovingDomainGlobalDepthAt S H C K d Δ N 2 →
      suzukiActualT S (N + 1) D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
        suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
          (finiteSourceLayer 1 2 (N + 1) s +
            C * Real.exp (Real.sqrt K) * errorEnvelope H (N + 1) (D : ℝ) d s *
              (Real.log (D : ℝ)) ^ (-Δ))) :
    Lemma144MovingDomainNatCeilAt S H C K d Δ (N + 1) 2 := by
  have hpredGlobal := lemma144MovingDomainGlobalDepthAt_of_natCeil
    S H C K d Δ N 2 hpred
  intro D _hcut hD s hs hsSigma hz
  by_cases hs2 : 2 ≤ s
  · by_cases hregime :
        Real.log (D : ℝ) ≤ C1 * K ^ Θ ∨ sourceSigma (D : ℝ) d ≤ s
    · exact actualClaim145_to_moving_at_common_constant S H hC145 hd hCnorm hH hD hs
        (hclaim D s hD hs2 hregime)
    · by_cases hII : Lemma144CaseIIFinalSide (N + 1) s
      · exact hcaseII D s hD hs hsSigma hz hII hpredGlobal
      · exact hcaseI D s hD hs hsSigma hz hregime hII hpredGlobal
  · have hodd : Odd (N + 1) := by
      by_contra heven
      have hmod : (N + 1) % 2 ≠ 1 := by simpa [Nat.odd_iff] using heven
      have : 2 ≤ s := by simpa [KappaOneModel.parityDomain, hmod] using hs
      exact hs2 this
    have hII : Lemma144CaseIIFinalSide (N + 1) s :=
      ⟨hodd, le_trans (le_of_not_ge hs2) (by norm_num)⟩
    exact hcaseII D s hD hs hsSigma hz hII hpredGlobal

set_option maxHeartbeats 1200000 in
theorem lemma14_4_noDmin_allDepth_induction
    (S : BoundingSieve) (H : Section13HatLayers)
    (C K d Δ : ℝ)
    (hbase : Lemma144MovingDomainNatCeilAt S H C K d Δ 1 2)
    (hsucc : ∀ N : ℕ, 1 ≤ N →
      Lemma144MovingDomainNatCeilAt S H C K d Δ N 2 →
      Lemma144MovingDomainNatCeilAt S H C K d Δ (N + 1) 2) :
    ∀ N : ℕ, 1 ≤ N →
      Lemma144MovingDomainNatCeilAt S H C K d Δ N 2 := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => exact hbase
  | succ N hN ih => exact hsucc N hN ih

set_option maxHeartbeats 1200000 in
theorem lemma14_4_noDmin_allDepth_of_actualClaim145_and_cases
    (S : BoundingSieve) (H : Section13HatLayers)
    {C C145 K d Δ C1 Θ : ℝ}
    (hC145 : 0 ≤ C145) (hd : 0 < d)
    (hCnorm : claim145UniformNormalizationConstant C145 d ≤ C)
    (hH : Section13HatSourceContract H)
    (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K)
    (hbase : Lemma144MovingDomainNatCeilAt S H C K d Δ 1 2)
    (hclaim : ∀ (N D : ℕ) (s : ℝ),
      1 ≤ N → 2 ≤ D → 2 ≤ s →
      (Real.log (D : ℝ) ≤ C1 * K ^ Θ ∨ sourceSigma (D : ℝ) d ≤ s) →
      ActualClaim145BoundAt S H N D d Δ K s C145)
    (hcaseI : ∀ (N D : ℕ) (s : ℝ),
      1 ≤ N → 2 ≤ D →
      s ∈ KappaOneModel.parityDomain 2 (N + 1) →
      s ≤ sourceSigma (D : ℝ) d →
      2 ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊ →
      ¬ (Real.log (D : ℝ) ≤ C1 * K ^ Θ ∨ sourceSigma (D : ℝ) d ≤ s) →
      ¬ Lemma144CaseIIFinalSide (N + 1) s →
      Lemma144MovingDomainGlobalDepthAt S H C K d Δ N 2 →
      suzukiActualT S (N + 1) D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
        suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
          (finiteSourceLayer 1 2 (N + 1) s +
            C * Real.exp (Real.sqrt K) * errorEnvelope H (N + 1) (D : ℝ) d s *
              (Real.log (D : ℝ)) ^ (-Δ)))
    (hcaseII : ∀ (N D : ℕ) (s : ℝ),
      1 ≤ N → 2 ≤ D →
      s ∈ KappaOneModel.parityDomain 2 (N + 1) →
      s ≤ sourceSigma (D : ℝ) d →
      2 ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊ →
      Lemma144CaseIIFinalSide (N + 1) s →
      Lemma144MovingDomainGlobalDepthAt S H C K d Δ N 2 →
      suzukiActualT S (N + 1) D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
        suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
          (finiteSourceLayer 1 2 (N + 1) s +
            C * Real.exp (Real.sqrt K) * errorEnvelope H (N + 1) (D : ℝ) d s *
              (Real.log (D : ℝ)) ^ (-Δ))) :
    ∀ N : ℕ, 1 ≤ N →
      Lemma144MovingDomainNatCeilAt S H C K d Δ N 2 := by
  apply lemma14_4_noDmin_allDepth_induction S H C K d Δ hbase
  intro N hN hpred
  exact lemma14_4_noDmin_successor_of_actual_cases S H N hC145 hd hCnorm
    hH hK hlocal hpred
    (fun D s hD hs hregime => hclaim (N + 1) D s (by omega) hD hs hregime)
    (fun D s hD hs hsSigma hz hregime hside hglobal =>
      hcaseI N D s hN hD hs hsSigma hz hregime hside hglobal)
    (fun D s hD hs hsSigma hz hside hglobal =>
      hcaseII N D s hN hD hs hsSigma hz hside hglobal)

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144BaseOneAllD
section

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1200000 in
noncomputable def lemma144BaseOneUniformConstant (K Δ : ℝ) : ℝ :=
  9 * K * (Real.log 2) ^ (Δ - 1) / Real.exp (Real.sqrt K)

set_option maxHeartbeats 1200000 in
noncomputable def lemma144BaseOneGlobalConstant (Δ : ℝ) : ℝ :=
  18 * (Real.log 2) ^ (Δ - 1)

set_option maxHeartbeats 1200000 in
theorem lemma144BaseOneUniformConstant_le_global
    {K Δ : ℝ} (hK : 0 ≤ K) :
    lemma144BaseOneUniformConstant K Δ ≤ lemma144BaseOneGlobalConstant Δ := by
  have hsqrt : 0 ≤ Real.sqrt K := Real.sqrt_nonneg K
  have hsquare : (Real.sqrt K) ^ 2 = K := Real.sq_sqrt hK
  have hseries := Real.pow_div_factorial_le_exp (Real.sqrt K) hsqrt 2
  norm_num [Nat.factorial] at hseries
  rw [hsquare] at hseries
  have hexp : 0 < Real.exp (Real.sqrt K) := Real.exp_pos _
  have hratio : K / Real.exp (Real.sqrt K) ≤ 2 := by
    apply (div_le_iff₀ hexp).2
    linarith
  have hpow : 0 ≤ (Real.log 2) ^ (Δ - 1) := Real.rpow_nonneg (Real.log_pos (by norm_num)).le _
  unfold lemma144BaseOneUniformConstant lemma144BaseOneGlobalConstant
  calc
    9 * K * (Real.log 2) ^ (Δ - 1) / Real.exp (Real.sqrt K) =
        9 * (Real.log 2) ^ (Δ - 1) * (K / Real.exp (Real.sqrt K)) := by ring
    _ ≤ 9 * (Real.log 2) ^ (Δ - 1) * 2 := by gcongr
    _ = 18 * (Real.log 2) ^ (Δ - 1) := by ring

set_option maxHeartbeats 1200000 in
private theorem baseOne_localError_le_uniformEnvelope
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    {D : ℕ} {d Δ C K s : ℝ}
    (hD : 2 ≤ D) (hΔ1 : Δ < 1) (hC : lemma144BaseOneUniformConstant K Δ ≤ C)
    (hK : 2 ≤ K) (hs : 1 < s) (hs3 : s ≤ 3) :
    9 * K / (s * Real.log (D : ℝ)) ≤
      C * Real.exp (Real.sqrt K) * errorEnvelope H 1 (D : ℝ) d s *
        (Real.log (D : ℝ)) ^ (-Δ) := by
  have hD1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast (show 1 < D by omega)
  have hlog : 0 < Real.log (D : ℝ) := Real.log_pos hD1
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogmono : Real.log (2 : ℝ) ≤ Real.log (D : ℝ) := by
    exact Real.strictMonoOn_log.monotoneOn
      (show (0 : ℝ) < 2 by norm_num) (zero_lt_one.trans hD1)
      (by exact_mod_cast hD)
  have hexp0 : 0 < Real.exp (Real.sqrt K) := Real.exp_pos _
  have hK0 : 0 ≤ K := le_trans (by norm_num) hK
  have hpow :
      (Real.log (D : ℝ)) ^ (Δ - 1) ≤ (Real.log 2) ^ (Δ - 1) :=
    Real.rpow_le_rpow_of_nonpos hlog2 hlogmono (by linarith)
  have hcoef0 :
      9 * K * (Real.log 2) ^ (Δ - 1) ≤
        C * Real.exp (Real.sqrt K) := by
    have hm := mul_le_mul_of_nonneg_right hC hexp0.le
    simpa [lemma144BaseOneUniformConstant, div_eq_mul_inv] using hm
  have hcoef :
      9 * K * (Real.log (D : ℝ)) ^ (Δ - 1) ≤
        C * Real.exp (Real.sqrt K) := by
    exact (mul_le_mul_of_nonneg_left hpow (mul_nonneg (by norm_num) hK0)).trans hcoef0
  have hraw :
      9 * K / (s * Real.log (D : ℝ)) ≤
        C * Real.exp (Real.sqrt K) * (1 / s) *
          (Real.log (D : ℝ)) ^ (-Δ) := by
    rw [div_le_iff₀ (mul_pos (zero_lt_one.trans hs) hlog)]
    have hp := mul_le_mul_of_nonneg_right hcoef
      (Real.rpow_nonneg hlog.le (1 - Δ))
    have hpowcancel :
        (Real.log (D : ℝ)) ^ (Δ - 1) *
          (Real.log (D : ℝ)) ^ (1 - Δ) = 1 := by
      rw [← Real.rpow_add hlog]
      norm_num
    calc
      9 * K ≤
          (9 * K * (Real.log (D : ℝ)) ^ (Δ - 1)) *
            (Real.log (D : ℝ)) ^ (1 - Δ) := by
              rw [mul_assoc, hpowcancel, mul_one]
      _ ≤ (C * Real.exp (Real.sqrt K)) *
            (Real.log (D : ℝ)) ^ (1 - Δ) := hp
      _ = (C * Real.exp (Real.sqrt K) * (1 / s) *
            (Real.log (D : ℝ)) ^ (-Δ)) *
              (s * Real.log (D : ℝ)) := by
            rw [show (1 - Δ : ℝ) = -Δ + 1 by ring, Real.rpow_add hlog,
              Real.rpow_one]
            field_simp [ne_of_gt (zero_lt_one.trans hs)]
  have hE : 1 / s ≤ errorEnvelope H 1 (D : ℝ) d s :=
    one_div_le_errorEnvelope_one_lowStrip hH hD1 (zero_lt_one.trans hs) hs3
  have hC0 : 0 ≤ C := by
    have hconst0 : 0 ≤ lemma144BaseOneUniformConstant K Δ := by
      unfold lemma144BaseOneUniformConstant
      positivity
    exact hconst0.trans hC
  exact hraw.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hE (mul_nonneg hC0 hexp0.le))
    (Real.rpow_nonneg hlog.le _))

set_option maxHeartbeats 1200000 in
private theorem baseOne_lowStrip_le_uniformEnvelope
    {S : BoundingSieve} {H : Section13HatLayers}
    (hH : Section13HatContract H 2)
    {d Δ C K : ℝ} (hΔ1 : Δ < 1)
    (hC : lemma144BaseOneUniformConstant K Δ ≤ C)
    (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K)
    (D : ℕ) (s : ℝ) (hD : 2 ≤ D)
    (hs : s ∈ KappaOneModel.parityDomain 2 1) (hs3 : s ≤ 3)
    (hz2 : 2 ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊) :
    suzukiActualT S 1 D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
      suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
        (finiteSourceLayer 1 2 1 s +
          C * Real.exp (Real.sqrt K) * errorEnvelope H 1 (D : ℝ) d s *
            (Real.log (D : ℝ)) ^ (-Δ)) := by
  have hs1 : 1 < s := by
    norm_num [KappaOneModel.parityDomain] at hs ⊢
    exact hs
  have hs0 : 0 < s := zero_lt_one.trans hs1
  have hD1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast (show 1 < D by omega)
  by_cases hroot : 2 ≤ (D : ℝ) ^ (1 / s)
  · have hdom : s ∈ suzukiParityDomainOne 2 1 := by
      simpa [suzukiParityDomainOne] using hs
    have hbase := lemma14_4_base_one_natCeil
      (S := S) (D := D) (z := ⌈(D : ℝ) ^ (1 / s)⌉₊)
      (s := s) (K := K) rfl hD1 hdom hs3 hroot
      (le_trans (by norm_num) hK) hlocal
    have habs := baseOne_localError_le_uniformEnvelope
      (d := d) hH hD hΔ1 hC hK hs1 hs3
    exact hbase.trans (mul_le_mul_of_nonneg_left
      (add_le_add (le_refl _) habs) (suzukiVProduct_nonneg S _))
  · have hrootlt : (D : ℝ) ^ (1 / s) < 2 := lt_of_not_ge hroot
    have hzle : ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤ 2 := Nat.ceil_le.mpr hrootlt.le
    have hzEq : ⌈(D : ℝ) ^ (1 / s)⌉₊ = 2 := by omega
    rw [suzukiActualT_one]
    rw [suzukiSourceV_one_eq_zero_of_cube_lt_below S (by
      intro p hp
      rw [hzEq] at hp
      interval_cases p <;> norm_num <;> omega)]
    apply mul_nonneg (suzukiVProduct_nonneg S _)
    have hmain : 0 ≤ finiteSourceLayer 1 2 1 s := by
      rw [finiteSourceLayer_one_eq_lowStrip hs3]
      positivity
    have hE : 0 ≤ errorEnvelope H 1 (D : ℝ) d s :=
      errorEnvelope_nonneg H 1 hD1 hs0.le
        (hH.positive _ s hs0).le
    have hC0 : 0 ≤ C := by
      have hconst0 : 0 ≤ lemma144BaseOneUniformConstant K Δ := by
        unfold lemma144BaseOneUniformConstant
        positivity
      exact hconst0.trans hC
    exact add_nonneg hmain (by positivity)

set_option maxHeartbeats 1200000 in
theorem lemma14_4_base_one_lowStrip_global_allD
    {S : BoundingSieve} {H : Section13HatLayers}
    (hH : Section13HatContract H 2)
    {d Δ C K : ℝ} (hΔ1 : Δ < 1)
    (hC : lemma144BaseOneGlobalConstant Δ ≤ C)
    (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K) :
    ∀ (D : ℕ) (s : ℝ),
      2 ≤ D → s ∈ KappaOneModel.parityDomain 2 1 → s ≤ 3 →
      2 ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊ →
      suzukiActualT S 1 D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
        suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
          (finiteSourceLayer 1 2 1 s +
            C * Real.exp (Real.sqrt K) * errorEnvelope H 1 (D : ℝ) d s *
              (Real.log (D : ℝ)) ^ (-Δ)) := by
  intro D s hD hs hs3 hz2
  exact baseOne_lowStrip_le_uniformEnvelope hH hΔ1
    ((lemma144BaseOneUniformConstant_le_global (by linarith : 0 ≤ K)).trans hC)
    hK hlocal D s hD hs hs3 hz2

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144BaseFullUniform
section

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1200000 in
theorem finiteSourceLayer_one_eq_zero_of_three_le
    {s : ℝ} (hs3 : 3 ≤ s) :
    finiteSourceLayer 1 2 1 s = 0 := by
  simp [finiteSourceLayer, suzukiLayer, baseLower, dPowDensity,
    intervalIntegral.integral_const]
  norm_num at hs3 ⊢
  rw [min_eq_right hs3]
  ring
  exact Or.inr trivial

set_option maxHeartbeats 1200000 in
theorem suzukiActualT_one_natCeil_eq_zero_of_three_lt
    (S : BoundingSieve) {D : ℕ} {s : ℝ}
    (hD : 1 ≤ D) (hs3 : 3 < s) :
    suzukiActualT S 1 D ⌈(D : ℝ) ^ (1 / s)⌉₊ = 0 := by
  rw [suzukiActualT_one]
  apply suzukiSourceV_one_eq_zero_of_cube_lt_below
  intro p hp
  have hDreal : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hs0 : 0 < (3 : ℝ) := by norm_num
  have hcut : (D : ℝ) ^ (1 / s) ≤ (D : ℝ) ^ (1 / 3 : ℝ) :=
    rpow_one_div_mono_of_le hDreal hs0 hs3.le
  have hroot0 : 0 < (D : ℝ) ^ (1 / s) := by positivity
  have hpRoot : (p : ℝ) < (D : ℝ) ^ (1 / s) := by
    rw [← Nat.lt_ceil]
    exact hp
  have hpCubeRoot : (p : ℝ) < (D : ℝ) ^ (1 / 3 : ℝ) :=
    hpRoot.trans_le hcut
  by_cases hp0 : p = 0
  · subst p
    simp
    omega
  have hpReal0 : 0 < (p : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hp0)
  have hDpos : 0 < (D : ℝ) := lt_of_lt_of_le zero_lt_one hDreal
  have hr := Real.lt_rpow_inv_iff_of_pos
    (x := (p : ℝ)) (y := (D : ℝ)) (z := (3 : ℝ))
    hpReal0.le hDpos.le (by norm_num)
  norm_num [one_div] at hr
  have hpCubeReal : (p : ℝ) ^ (3 : ℕ) < (D : ℝ) := hr.mp hpCubeRoot
  exact_mod_cast hpCubeReal

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144NoDminAllDepthGlue
section

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1200000 in
theorem lemma14_4_base_one_full_global_allD
    {S : BoundingSieve} {H : Section13HatLayers}
    (hH : Section13HatContract H 2)
    {d Δ C K : ℝ} (hΔ1 : Δ < 1)
    (hCbase : lemma144BaseOneGlobalConstant Δ ≤ C)
    (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K) :
    Lemma144MovingDomainNatCeilAt S H C K d Δ 1 2 := by
  intro D _hcut hD s hs hsSigma hz2
  by_cases hs3 : s ≤ 3
  · exact lemma14_4_base_one_lowStrip_global_allD hH hΔ1 hCbase hK hlocal
      D s hD hs hs3 hz2
  · have hs3' : 3 < s := lt_of_not_ge hs3
    rw [suzukiActualT_one_natCeil_eq_zero_of_three_lt S (by omega) hs3']
    rw [finiteSourceLayer_one_eq_zero_of_three_le hs3'.le, zero_add]
    have hs1 : 1 < s := by
      norm_num [KappaOneModel.parityDomain] at hs ⊢
      exact hs
    have hD1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast (show 1 < D by omega)
    have hE : 0 ≤ errorEnvelope H 1 (D : ℝ) d s :=
      errorEnvelope_nonneg H 1 hD1 (by linarith) (hH.positive _ s (by linarith)).le
    have hC0 : 0 ≤ C :=
      (by unfold lemma144BaseOneGlobalConstant; positivity :
        0 ≤ lemma144BaseOneGlobalConstant Δ) |>.trans hCbase
    exact mul_nonneg (suzukiVProduct_nonneg S _) (by positivity)

set_option maxHeartbeats 1200000 in
theorem lemma144_caseI_additive_to_moving
    (S : BoundingSieve) (H : Section13HatLayers)
    {C K d Δ s : ℝ} {M D : ℕ}
    (h : suzukiActualT S M D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
      suzukiVProduct S ⌈(D : ℝ) ^ (1 / s)⌉₊ * finiteSourceLayer 1 2 M s +
        sigma12InheritedBudget S H M D ⌈(D : ℝ) ^ (1 / s)⌉₊ C K d Δ s) :
    suzukiActualT S M D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
      suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
        (finiteSourceLayer 1 2 M s +
          C * Real.exp (Real.sqrt K) * errorEnvelope H M (D : ℝ) d s *
            (Real.log (D : ℝ)) ^ (-Δ)) := by
  apply h.trans_eq
  unfold sigma12InheritedBudget
  ring

set_option maxHeartbeats 1200000 in
theorem lemma14_4_noDmin_allDepth_of_sourceLarge_strict_even
    (S : BoundingSieve) (H : Section13HatLayers)
    {C C145 K d Δ C1 Θ : ℝ}
    (hC145 : 0 ≤ C145) (hd : 0 < d)
    (hCnorm : claim145UniformNormalizationConstant C145 d ≤ C)
    (hH : Section13HatSourceContract H)
    (hΔ1 : Δ < 1)
    (hCbase : lemma144BaseOneGlobalConstant Δ ≤ C)
    (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K)
    (hclaim : ∀ (N D : ℕ) (s : ℝ),
      1 ≤ N → 2 ≤ D → 2 ≤ s →
      (Real.log (D : ℝ) ≤ C1 * K ^ Θ ∨ sourceSigma (D : ℝ) d ≤ s) →
      ActualClaim145BoundAt S H N D d Δ K s C145)
    (hstrict : ∀ (M D : ℕ) (s : ℝ),
      2 ≤ M → s ∈ KappaOneModel.parityDomain 2 M →
      s - 1 ∈ KappaOneModel.parityDomain 2 (M - 1) →
      2 ≤ s → 2 + (ErrorSign.ofDepth M).epsilon ≤ s →
      C1 * K ^ Θ < Real.log (D : ℝ) →
      s ≤ sourceSigma (D : ℝ) d →
      H.betaHat + (ErrorSign.ofDepth M).epsilon < s →
      Lemma144MovingDomainGlobalDepthAt S H C K d Δ (M - 1) 2 →
      suzukiActualT S M D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
        suzukiVProduct S ⌈(D : ℝ) ^ (1 / s)⌉₊ * finiteSourceLayer 1 2 M s +
          sigma12InheritedBudget S H M D
            ⌈(D : ℝ) ^ (1 / s)⌉₊ C K d Δ s)
    (heven : ∀ (M D : ℕ),
      Even M → 2 ≤ M → (2 : ℝ) ≤ sourceSigma (D : ℝ) d →
      C1 * K ^ Θ < Real.log (D : ℝ) →
      Lemma144MovingDomainGlobalDepthAt S H C K d Δ (M - 1) 2 →
      suzukiActualT S M D ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊ ≤
        suzukiVProduct S ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊ *
          finiteSourceLayer 1 2 M 2 +
        sigma12InheritedBudget S H M D
          ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊ C K d Δ 2)
    (hcaseII : ∀ (N D : ℕ) (s : ℝ),
      1 ≤ N → 2 ≤ D →
      s ∈ KappaOneModel.parityDomain 2 (N + 1) →
      s ≤ sourceSigma (D : ℝ) d →
      2 ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊ →
      Lemma144CaseIIFinalSide (N + 1) s →
      Lemma144MovingDomainGlobalDepthAt S H C K d Δ N 2 →
      suzukiActualT S (N + 1) D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
        suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
          (finiteSourceLayer 1 2 (N + 1) s +
            C * Real.exp (Real.sqrt K) * errorEnvelope H (N + 1) (D : ℝ) d s *
              (Real.log (D : ℝ)) ^ (-Δ))) :
    ∀ N : ℕ, 1 ≤ N →
      Lemma144MovingDomainNatCeilAt S H C K d Δ N 2 := by
  apply lemma14_4_noDmin_allDepth_of_actualClaim145_and_cases S H
    hC145 hd hCnorm hH hK hlocal
    (lemma14_4_base_one_full_global_allD hH.toSection13HatContract hΔ1 hCbase hK hlocal)
    hclaim
  · intro N D s hN hD hs hsSigma hz hregime hnotII hglobal
    have hlarge : C1 * K ^ Θ < Real.log (D : ℝ) :=
      lt_of_not_ge (fun hsmall => hregime (Or.inl hsmall))
    let M := N + 1
    have hM2 : 2 ≤ M := by dsimp [M]; omega
    by_cases hMeven : Even M
    · by_cases hsEq : s = 2
      · subst s
        exact lemma144_caseI_additive_to_moving S H
          (heven M D hMeven hM2 hsSigma hlarge (by simpa [M] using hglobal))
      · have hs2lt : (2 : ℝ) < s := lt_of_le_of_ne (by
          simpa [M, KappaOneModel.parityDomain, Nat.even_iff.mp hMeven] using hs) (Ne.symm hsEq)
        have hpredMod : (M - 1) % 2 = 1 := by
          have hm := Nat.even_iff.mp hMeven
          omega
        have hspred : s - 1 ∈ KappaOneModel.parityDomain 2 (M - 1) := by
          simp [KappaOneModel.parityDomain, hpredMod]
          linarith
        have hnotOdd : ¬ Odd M := Nat.not_odd_iff_even.mpr hMeven
        have hlower : 2 + (ErrorSign.ofDepth M).epsilon ≤ s := by
          simp [ErrorSign.ofDepth, hnotOdd, ErrorSign.epsilon]
          exact hs2lt.le
        have hthreshold : H.betaHat + (ErrorSign.ofDepth M).epsilon < s := by
          rw [hH.betaHat_eq]
          simpa [ErrorSign.ofDepth, hnotOdd, ErrorSign.epsilon] using hs2lt
        exact lemma144_caseI_additive_to_moving S H
          (hstrict M D s hM2 (by simpa [M] using hs) hspred hs2lt.le hlower
            hlarge hsSigma hthreshold (by simpa [M] using hglobal))
    · have hModd : Odd M := Nat.not_even_iff_odd.mp hMeven
      have hs3 : (3 : ℝ) < s := by
        apply lt_of_not_ge
        intro hsle
        exact hnotII ⟨by simpa [M] using hModd, hsle⟩
      have hpredMod : (M - 1) % 2 = 0 := by
        have hm := Nat.odd_iff.mp hModd
        omega
      have hspred : s - 1 ∈ KappaOneModel.parityDomain 2 (M - 1) := by
        simp [KappaOneModel.parityDomain, hpredMod]
        linarith
      have hlower : 2 + (ErrorSign.ofDepth M).epsilon ≤ s := by
        rw [ErrorSign.ofDepth_of_odd hModd]
        norm_num [ErrorSign.epsilon]
        exact hs3.le
      have hthreshold : H.betaHat + (ErrorSign.ofDepth M).epsilon < s := by
        rw [hH.betaHat_eq, ErrorSign.ofDepth_of_odd hModd]
        norm_num [ErrorSign.epsilon]
        exact hs3
      exact lemma144_caseI_additive_to_moving S H
        (hstrict M D s hM2 (by simpa [M] using hs) hspred (by linarith) hlower
          hlarge hsSigma hthreshold (by simpa [M] using hglobal))
  · exact hcaseII

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLiteralAllDepthLowerRosserExact
section

open scoped Classical BigOperators Interval
open Finset MeasureTheory Set

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne

theorem lowerRosserSetDensitySum_eq_euler_sub_suzukiActualT_all_supported
    (S : BoundingSieve) {D z : ℕ} (hD1 : 1 < D) (hzD : z ≤ D) :
    lowerRosserSetDensitySum S.nu D (suzukiSupportedBelow S z) =
      sourceDiscreteEuler S z -
        suzukiActualT S (2 * ((suzukiSupportedBelow S z).card + 1)) D z := by
  let qs := suzukiSupportedBelowList S z
  have hcarrier : qs.toFinset = suzukiSupportedBelow S z := by
    exact suzukiSupportedBelowList_toFinset S z
  have hprime : ∀ q ∈ qs, q.Prime := by
    intro q hq
    have hq' : q ∈ suzukiSupportedBelow S z := by
      rw [← hcarrier]
      exact List.mem_toFinset.mpr hq
    exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq').1
  have hqD : ∀ q ∈ qs, q < D := by
    intro q hq
    have hq' : q ∈ suzukiSupportedBelow S z := by
      rw [← hcarrier]
      exact List.mem_toFinset.mpr hq
    exact (Finset.mem_filter.mp hq').2.trans_le hzD
  have hordered : qs.Pairwise (· < ·) := by
    exact (Finset.sortedLT_sort (suzukiSupportedBelow S z)).pairwise
  rw [lowerRosserSetDensitySum_eq_euler_sub_boundaryAccum S qs hcarrier
    hprime hqD hordered hD1]
  rw [← suzukiActualT_all_supported_depths_eq_lowerRosserBoundaryAccum
    S D z hzD]

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma147LowerFiniteFactor
section

open scoped Classical BigOperators Interval
open Finset MeasureTheory Set

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne

noncomputable def suzukiFiniteLowerFactor (N : ℕ) (s : ℝ) : ℝ :=
  1 - finiteSourceLayer 1 2 N s

theorem finiteSourceLayer_two_mul_eq_sum_evenLayers (m : ℕ) (s : ℝ) :
    finiteSourceLayer 1 2 (2 * m) s =
      ∑ k ∈ Finset.range m, suzukiLayer 1 2 (2 * (k + 1)) s := by
  classical
  have hcarrier :
      (Finset.Icc 1 (2 * m)).filter (fun n => n % 2 = 0) =
        (Finset.range m).image (fun k => 2 * (k + 1)) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ⟨⟨hn1, hnm⟩, hnEven⟩
      refine ⟨n / 2 - 1, ?_, ?_⟩
      · omega
      · omega
    · rintro ⟨k, hk, rfl⟩
      constructor <;> omega
  unfold finiteSourceLayer
  rw [Nat.even_iff.mp (even_two_mul m)]
  rw [← Finset.sum_filter]
  rw [hcarrier, Finset.sum_image]
  intro a ha b hb hab
  change 2 * (a + 1) = 2 * (b + 1) at hab
  omega

theorem sourceDiscreteEuler_eq_suzukiVProduct_nat
    (S : BoundingSieve) (z : ℕ) :
    sourceDiscreteEuler S z = suzukiVProduct S (z : ℝ) := by
  unfold sourceDiscreteEuler suzukiVProduct suzukiSupportedBelow
  congr 1
  ext p
  simp

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiFiniteSourceLayerEvenLimit
section

open scoped Classical BigOperators ENNReal
open Finset

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

noncomputable def suzukiEvenSourceLowerPartialSum (m : ℕ) (s : ℝ) : ℝ :=
  ∑ k ∈ Finset.range m, suzukiLayer 1 2 (2 * (k + 1)) s

theorem suzukiEvenSourceLowerPartialSum_eq_finiteSourceLayer (m : ℕ) (s : ℝ) :
    suzukiEvenSourceLowerPartialSum m s = finiteSourceLayer 1 2 (2 * m) s := by
  exact (finiteSourceLayer_two_mul_eq_sum_evenLayers m s).symm

theorem suzukiLayer_one_two_even_nonneg {s : ℝ} (hs : 2 ≤ s) (k : ℕ) :
    0 ≤ suzukiLayer 1 2 (2 * (k + 1)) s := by
  apply suzukiLayer_one_nonneg_on_parityDomain (by norm_num : (1 : ℝ) < 2)
  simp [suzukiParityDomainOne,
    SuzukiFiniteContinuousLayers.KappaOneModel.parityDomain, hs]

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiEvenSourceLayerRealLimit
section

open scoped Classical BigOperators ENNReal
open Finset Filter Topology Set

namespace MathlibNt.SieveTheory

open SuzukiFiniteContinuousLayers
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne

theorem suzukiEvenSourceLowerPartialSum_bounded_of_sourceContract
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs : 2 ≤ s) :
    ∃ B : ℝ, ∀ m : ℕ, suzukiEvenSourceLowerPartialSum m s ≤ B := by
  obtain ⟨C, hC, hall⟩ := lemma132_finiteLayerHatUniform_slack hH
  refine ⟨C * s * H.T .minus s, ?_⟩
  intro m
  cases m with
  | zero =>
      simp [suzukiEvenSourceLowerPartialSum]
      exact mul_nonneg
        (mul_nonneg (le_trans (by norm_num) hC) (le_trans (by norm_num) hs))
        (le_of_lt (hH.positive .minus s (by linarith)))
  | succ m =>
      have hEven : Even (2 * (m + 1)) := even_two_mul (m + 1)
      have hdom : s ∈ KappaOneModel.parityDomain 2 (2 * (m + 1)) := by
        simp [KappaOneModel.parityDomain, Nat.even_iff.mp hEven, hs]
      have hbound := hall (2 * (m + 1)) s (by omega) hdom
      rw [ErrorSign.ofDepth_of_even hEven] at hbound
      rw [suzukiEvenSourceLowerPartialSum_eq_finiteSourceLayer]
      have hspos : 0 < s := by linarith
      apply le_of_mul_le_mul_left _ hspos
      calc
        s * finiteSourceLayer 1 2 (2 * (m + 1)) s ≤
            C * s ^ 2 * H.T .minus s := hbound
        _ = s * (C * s * H.T .minus s) := by ring

theorem summable_suzukiLayer_one_two_even_of_sourceContract
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs : 2 ≤ s) :
    Summable (fun k : ℕ => suzukiLayer 1 2 (2 * (k + 1)) s) := by
  obtain ⟨B, hB⟩ :=
    suzukiEvenSourceLowerPartialSum_bounded_of_sourceContract hH hs
  apply summable_of_sum_range_le (fun k => suzukiLayer_one_two_even_nonneg hs k)
  intro m
  simpa [suzukiEvenSourceLowerPartialSum] using hB m

noncomputable def suzukiEvenSourceLowerLayerLimit (s : ℝ) : ℝ :=
  ∑' k : ℕ, suzukiLayer 1 2 (2 * (k + 1)) s

theorem tendsto_suzukiEvenSourceLowerPartialSum_real
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs : 2 ≤ s) :
    Tendsto (fun m => suzukiEvenSourceLowerPartialSum m s) atTop
      (𝓝 (suzukiEvenSourceLowerLayerLimit s)) := by
  exact (summable_suzukiLayer_one_two_even_of_sourceContract hH hs).hasSum.tendsto_sum_nat

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLowerSieveFactorFirstInterval
section

/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nous Research
-/

namespace MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers

open MeasureTheory intervalIntegral
open scoped Interval

noncomputable section

noncomputable def suzukiLowerSieveAmplitude : ℝ :=
  3 * (1 + ∑' k : ℕ, suzukiLayer 1 2 (2 * k + 1) 3)

noncomputable def suzukiLowerSieveFactorFirstInterval (s : ℝ) : ℝ :=
  suzukiLowerSieveAmplitude / s * ∫ t in (2 : ℝ)..s, (t - 1)⁻¹

theorem suzuki_oddLayer_at_three_nonneg (k : ℕ) :
    0 ≤ suzukiLayer 1 2 (2 * k + 1) 3 := by
  apply suzukiLayer_one_nonneg_on_parityDomain (β := (2 : ℝ)) (by norm_num)
  simp only [suzukiParityDomainOne, KappaOneModel.parityDomain]
  have hodd : (2 * k + 1) % 2 = 1 := by omega
  rw [hodd]
  norm_num

theorem suzukiLayer_one_one_two {s : ℝ} (hs₀ : 0 < s) (hs₃ : s ≤ 3) :
    suzukiLayer 1 2 1 s = (3 - s) / s := by
  rw [suzukiLayer_one]
  have hmin : baseLower 2 s = s := by
    unfold baseLower
    apply min_eq_left
    norm_num at hs₃ ⊢
    exact hs₃
  rw [hmin]
  norm_num [dPowDensity, intervalIntegral.integral_const, div_eq_mul_inv]
  field_simp

@[simp] theorem suzukiLayer_one_one_two_eq_zero_of_three_le {s : ℝ} (hs : 3 ≤ s) :
    suzukiLayer 1 2 1 s = 0 := by
  exact suzukiLayer_eq_zero_of_le 1 2 1 (by norm_num at hs ⊢; exact hs)

theorem integral_inv_sub_one_two {s : ℝ} (hs : 2 ≤ s) :
    (∫ t in (2 : ℝ)..s, (t - 1)⁻¹) = Real.log (s - 1) := by
  have hderiv : ∀ x ∈ Set.uIcc (2 : ℝ) s,
      HasDerivAt (fun y : ℝ => Real.log (y - 1)) ((x - 1)⁻¹) x := by
    intro x hx
    have hx2 : 2 ≤ x := by
      rw [Set.uIcc_of_le hs] at hx
      exact hx.1
    simpa [one_div] using
      ((hasDerivAt_id x).sub_const 1).log (by linarith : x - 1 ≠ 0)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
  · norm_num
  · exact ((continuousOn_id.sub continuousOn_const).inv₀
      (fun x hx => by
        rw [Set.uIcc_of_le hs] at hx
        change x - 1 ≠ 0
        exact ne_of_gt (by linarith [hx.1]))).intervalIntegrable

theorem suzukiLowerSieveFactorFirstInterval_eq_log {s : ℝ}
    (hs₂ : 2 ≤ s) (_hs₄ : s ≤ 4) :
    suzukiLowerSieveFactorFirstInterval s =
      suzukiLowerSieveAmplitude * Real.log (s - 1) / s := by
  rw [suzukiLowerSieveFactorFirstInterval, integral_inv_sub_one_two hs₂]
  ring

end

end MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLowerSieveFactorEvenLimitBridge
section

/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nous Research
-/

open scoped Classical BigOperators Interval
open Finset MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory

open SuzukiFiniteContinuousLayers

noncomputable def suzukiOddSourceUpperPartialSum (m : ℕ) (s : ℝ) : ℝ :=
  ∑ k ∈ Finset.range m, suzukiLayer 1 2 (2 * k + 1) s

noncomputable def suzukiFiniteLowerAmplitude (m : ℕ) : ℝ :=
  3 * (1 + suzukiOddSourceUpperPartialSum m 3)

noncomputable def suzukiFiniteLowerBoundary (m : ℕ) : ℝ :=
  2 * (1 - suzukiEvenSourceLowerPartialSum m 2)

theorem mul_suzukiLayer_one_two_odd_eq_three_mul_at_three
    {n : ℕ} (hn : n % 2 = 1) (hn3 : 3 ≤ n) {u : ℝ}
    (hu1 : 1 ≤ u) (hu3 : u ≤ 3) :
    u * suzukiLayer 1 2 n u = 3 * suzukiLayer 1 2 n 3 := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := by
    exact ⟨n - 2, (Nat.sub_add_cancel (by omega)).symm⟩
  have heps : sourceEpsilon (j + 2) = 1 := by
    unfold sourceEpsilon
    omega
  have hlower_u : recursionLower 2 u (j + 2) = 3 := by
    unfold recursionLower
    rw [heps]
    norm_num
    rw [max_eq_right hu3]
    apply min_eq_left
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  have hlower_three : recursionLower 2 3 (j + 2) = 3 := by
    unfold recursionLower
    rw [heps]
    norm_num
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  rw [suzukiLayer_succ_succ, suzukiLayer_succ_succ, hlower_u, hlower_three]
  have hu0 : u ≠ 0 := ne_of_gt (by linarith)
  norm_num [Real.rpow_one, hu0]
  ring_nf

theorem mul_suzukiOddSourceUpperPartialSum_eq_finiteAmplitude_sub
    {m : ℕ} (hm : 1 ≤ m) {u : ℝ} (hu1 : 1 ≤ u) (hu3 : u ≤ 3) :
    u * suzukiOddSourceUpperPartialSum m u =
      suzukiFiniteLowerAmplitude m - u := by
  rw [suzukiOddSourceUpperPartialSum, mul_sum]
  have hterm (k : ℕ) (hk : k ∈ Finset.range m) :
      u * suzukiLayer 1 2 (2 * k + 1) u =
        3 * suzukiLayer 1 2 (2 * k + 1) 3 +
          (if k = 0 then 3 - u else 0) := by
    by_cases hk0 : k = 0
    · subst k
      simp only [mul_zero, zero_add]
      rw [SuzukiFiniteContinuousLayers.suzukiLayer_one_one_two
        (by linarith) hu3,
        SuzukiFiniteContinuousLayers.suzukiLayer_one_one_two_eq_zero_of_three_le
          (by norm_num : (3 : ℝ) ≤ 3)]
      simp only [mul_zero, zero_add, if_pos]
      field_simp
    · rw [if_neg hk0, add_zero]
      apply mul_suzukiLayer_one_two_odd_eq_three_mul_at_three
      · omega
      · omega
      · exact hu1
      · exact hu3
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hzero : 0 ∈ Finset.range m := by
    simp only [Finset.mem_range]
    omega
  rw [Finset.sum_ite_eq', if_pos hzero]
  unfold suzukiFiniteLowerAmplitude suzukiOddSourceUpperPartialSum
  rw [← Finset.mul_sum]
  ring

theorem suzukiOddSourceUpperPartialSum_sub_one
    {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht2 : 2 ≤ t) (ht4 : t ≤ 4) :
    suzukiOddSourceUpperPartialSum m (t - 1) =
      suzukiFiniteLowerAmplitude m / (t - 1) - 1 := by
  have hweighted := mul_suzukiOddSourceUpperPartialSum_eq_finiteAmplitude_sub
    hm (u := t - 1) (by linarith) (by linarith)
  have ht0 : t - 1 ≠ 0 := ne_of_gt (by linarith)
  apply (mul_left_cancel₀ ht0)
  field_simp
  nlinarith

theorem mul_suzukiLayer_one_two_even_eq_integral
    (k : ℕ) {s : ℝ} (hs2 : 2 ≤ s) (hs4 : s ≤ 4) :
    s * suzukiLayer 1 2 (2 * (k + 1)) s =
      ∫ t in s..(2 + (2 * (k + 1) : ℕ)),
        suzukiLayer 1 2 (2 * k + 1) (t - 1) := by
  rw [show 2 * (k + 1) = (2 * k) + 2 by omega,
    suzukiLayer_succ_succ]
  have heps : sourceEpsilon (2 * k + 2) = 0 := by
    unfold sourceEpsilon
    omega
  have hlower : recursionLower 2 s (2 * k + 2) = s := by
    unfold recursionLower
    rw [heps]
    norm_num
    rw [max_eq_left hs2]
    apply min_eq_left
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  rw [hlower]
  have hs0 : s ≠ 0 := ne_of_gt (by linarith)
  norm_num [dPowDensity, Real.rpow_one, hs0]

private theorem shifted_odd_layer_continuousOn_Icc (k : ℕ) (b : ℝ) :
    ContinuousOn (fun t : ℝ => suzukiLayer 1 2 (2 * k + 1) (t - 1))
      (Set.Icc (2 : ℝ) b) := by
  have hc : ContinuousOn (suzukiLayer 1 2 (2 * k + 1))
      (SuzukiFiniteContinuousLayers.KappaOneModel.closedDomain 2 (2 * k + 1)) := by
    exact (SuzukiFiniteContinuousLayers.KappaOneModel.regular
        (β := (2 : ℝ)) (by norm_num) (2 * k + 1)).continuous.congr
      (fun u _ =>
        (SuzukiFiniteContinuousLayers.KappaOneModel.layer_eq_suzukiLayer
          2 (2 * k + 1) u).symm)
  change ContinuousOn
    ((fun u => suzukiLayer 1 2 (2 * k + 1) u) ∘ fun t => t - 1)
    (Set.Icc (2 : ℝ) b)
  apply hc.comp (continuous_id.sub continuous_const).continuousOn
  intro t ht
  unfold SuzukiFiniteContinuousLayers.KappaOneModel.closedDomain
  simp only [Set.mem_Ici, SuzukiFiniteContinuousLayers.KappaOneModel.eps]
  have hodd : (2 * k + 1) % 2 = 1 := by omega
  rw [hodd]
  norm_num
  linarith [ht.1]

theorem mul_suzukiLayer_one_two_even_eq_at_two_sub_integral
    (k : ℕ) {s : ℝ} (hs2 : 2 ≤ s) (hs4 : s ≤ 4) :
    s * suzukiLayer 1 2 (2 * (k + 1)) s =
      2 * suzukiLayer 1 2 (2 * (k + 1)) 2 -
        ∫ t in (2 : ℝ)..s, suzukiLayer 1 2 (2 * k + 1) (t - 1) := by
  let f : ℝ → ℝ := fun t => suzukiLayer 1 2 (2 * k + 1) (t - 1)
  let b : ℝ := 2 + (2 * (k + 1) : ℕ)
  have hsb : s ≤ b := by
    dsimp [b]
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    norm_num [Nat.cast_add, Nat.cast_mul]
    linarith
  have hcont : ContinuousOn f (Set.Icc (2 : ℝ) b) :=
    shifted_odd_layer_continuousOn_Icc k b
  have hInt2b : IntervalIntegrable f MeasureTheory.volume 2 b :=
    by
      apply ContinuousOn.intervalIntegrable
      rwa [Set.uIcc_of_le (by linarith : (2 : ℝ) ≤ b)]
  have hInt2s : IntervalIntegrable f MeasureTheory.volume 2 s :=
    hInt2b.mono_set (by
      rw [Set.uIcc_of_le (by linarith : (2 : ℝ) ≤ b), Set.uIcc_of_le hs2]
      exact Set.Icc_subset_Icc_right hsb)
  have hIntsb : IntervalIntegrable f MeasureTheory.volume s b :=
    hInt2b.mono_set (by
      rw [Set.uIcc_of_le (by linarith : (2 : ℝ) ≤ b), Set.uIcc_of_le hsb]
      exact Set.Icc_subset_Icc_left hs2)
  rw [mul_suzukiLayer_one_two_even_eq_integral k hs2 hs4,
    mul_suzukiLayer_one_two_even_eq_integral k (by norm_num) (by norm_num)]
  change (∫ t in s..b, f t) = (∫ t in (2 : ℝ)..b, f t) - ∫ t in (2 : ℝ)..s, f t
  rw [eq_sub_iff_add_eq]
  simpa [add_comm] using intervalIntegral.integral_add_adjacent_intervals hInt2s hIntsb

theorem suzuki_even_partial_finite_conservation
    {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs2 : 2 ≤ s) (hs4 : s ≤ 4) :
    s * suzukiEvenSourceLowerPartialSum m s =
      -suzukiFiniteLowerBoundary m + s -
        suzukiFiniteLowerAmplitude m *
          (∫ t in (2 : ℝ)..s, (t - 1)⁻¹) := by
  rw [suzukiEvenSourceLowerPartialSum, mul_sum]
  have hterm (k : ℕ) (hk : k ∈ Finset.range m) :=
    mul_suzukiLayer_one_two_even_eq_at_two_sub_integral k hs2 hs4
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  have hInts : ∀ k ∈ Finset.range m,
      IntervalIntegrable (fun t : ℝ => suzukiLayer 1 2 (2 * k + 1) (t - 1))
        MeasureTheory.volume 2 s := by
    intro k _hk
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hs2]
    exact shifted_odd_layer_continuousOn_Icc k s
  rw [← intervalIntegral.integral_finsetSum hInts]
  have hsumfun : (fun t : ℝ => ∑ k ∈ Finset.range m,
      suzukiLayer 1 2 (2 * k + 1) (t - 1)) =
      fun t => suzukiOddSourceUpperPartialSum m (t - 1) := by
    funext t
    rfl
  rw [hsumfun]
  have hcongr :
      (∫ t in (2 : ℝ)..s, suzukiOddSourceUpperPartialSum m (t - 1)) =
        ∫ t in (2 : ℝ)..s,
          suzukiFiniteLowerAmplitude m * (t - 1)⁻¹ - 1 := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Set.Icc (2 : ℝ) s := by
      simpa [Set.uIcc_of_le hs2] using ht
    change suzukiOddSourceUpperPartialSum m (t - 1) =
      suzukiFiniteLowerAmplitude m * (t - 1)⁻¹ - 1
    rw [suzukiOddSourceUpperPartialSum_sub_one hm ht'.1 (ht'.2.trans hs4)]
    ring
  rw [hcongr]
  have hInvInt : IntervalIntegrable (fun t : ℝ => (t - 1)⁻¹)
      MeasureTheory.volume 2 s := by
    exact ((continuousOn_id.sub continuousOn_const).inv₀
      (fun t ht => by
        rw [Set.uIcc_of_le hs2] at ht
        change t - 1 ≠ 0
        exact ne_of_gt (by linarith [ht.1]))).intervalIntegrable
  rw [intervalIntegral.integral_sub
      (hInvInt.const_mul (suzukiFiniteLowerAmplitude m))
      intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
  unfold suzukiFiniteLowerBoundary suzukiEvenSourceLowerPartialSum
  simp only [smul_eq_mul, mul_one]
  rw [← Finset.mul_sum]
  ring

theorem one_sub_evenPartialSum_eq_firstInterval_add_residuals
    {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs2 : 2 ≤ s) (hs4 : s ≤ 4) :
    1 - suzukiEvenSourceLowerPartialSum m s =
      SuzukiFiniteContinuousLayers.suzukiLowerSieveFactorFirstInterval s +
        suzukiFiniteLowerBoundary m / s +
        (suzukiFiniteLowerAmplitude m -
            SuzukiFiniteContinuousLayers.suzukiLowerSieveAmplitude) / s *
          (∫ t in (2 : ℝ)..s, (t - 1)⁻¹) := by
  have hcon := suzuki_even_partial_finite_conservation hm hs2 hs4
  rw [SuzukiFiniteContinuousLayers.suzukiLowerSieveFactorFirstInterval]
  change 1 - suzukiEvenSourceLowerPartialSum m s =
    SuzukiFiniteContinuousLayers.suzukiLowerSieveAmplitude / s *
        (∫ t in (2 : ℝ)..s, (t - 1)⁻¹) +
      suzukiFiniteLowerBoundary m / s +
      (suzukiFiniteLowerAmplitude m -
          SuzukiFiniteContinuousLayers.suzukiLowerSieveAmplitude) / s *
        (∫ t in (2 : ℝ)..s, (t - 1)⁻¹)
  have hs0 : s ≠ 0 := ne_of_gt (by linarith)
  simp only [inv_eq_one_div] at hcon
  field_simp
  linear_combination -hcon

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLowerSieveAmplitudeLimit
section

open scoped Classical BigOperators
open Finset Filter Topology

namespace MathlibNt.SieveTheory

open SuzukiFiniteContinuousLayers
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne

theorem suzukiOddSourceUpperPartialSum_succ (m : ℕ) (s : ℝ) :
    suzukiOddSourceUpperPartialSum (m + 1) s =
      suzukiOddSourceUpperPartialSum m s + suzukiLayer 1 2 (2 * m + 1) s := by
  unfold suzukiOddSourceUpperPartialSum
  rw [Finset.sum_range_succ]

theorem finiteSourceLayer_two_mul_add_one_eq_oddPartialSum
    (m : ℕ) (s : ℝ) :
    finiteSourceLayer 1 2 (2 * m + 1) s =
      suzukiOddSourceUpperPartialSum (m + 1) s := by
  induction m with
  | zero =>
      simp [finiteSourceLayer, suzukiOddSourceUpperPartialSum]
  | succ m ih =>
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega,
        finiteSourceLayer_add_two, ih]
      rw [suzukiOddSourceUpperPartialSum_succ (m + 1)]
      congr 1

theorem suzukiOddSourceUpperPartialSum_bounded_of_sourceContract
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    ∃ B : ℝ, ∀ m : ℕ, suzukiOddSourceUpperPartialSum m 3 ≤ B := by
  obtain ⟨C, hC, hall⟩ := lemma132_finiteLayerHatUniform_slack hH
  refine ⟨C * 3 * H.T .plus 3, ?_⟩
  intro m
  cases m with
  | zero =>
      simp [suzukiOddSourceUpperPartialSum]
      exact mul_nonneg
        (mul_nonneg (le_trans (by norm_num) hC) (by norm_num))
        (le_of_lt (hH.positive .plus 3 (by norm_num)))
  | succ m =>
      have hOdd : Odd (2 * m + 1) :=
        Nat.odd_iff.mpr (by omega)
      have hdom : (3 : ℝ) ∈ KappaOneModel.parityDomain 2 (2 * m + 1) := by
        simp [KappaOneModel.parityDomain]
        norm_num
      have hbound := hall (2 * m + 1) 3 (by omega) hdom
      rw [ErrorSign.ofDepth_of_odd hOdd] at hbound
      apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 3)
      rw [← finiteSourceLayer_two_mul_add_one_eq_oddPartialSum]
      calc
        3 * finiteSourceLayer 1 2 (2 * m + 1) 3 ≤
            C * 3 ^ 2 * H.T .plus 3 := hbound
        _ = 3 * (C * 3 * H.T .plus 3) := by ring

theorem summable_suzukiLayer_one_two_odd_at_three_of_sourceContract
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    Summable (fun k : ℕ => suzukiLayer 1 2 (2 * k + 1) 3) := by
  obtain ⟨B, hB⟩ :=
    suzukiOddSourceUpperPartialSum_bounded_of_sourceContract hH
  apply summable_of_sum_range_le
    SuzukiFiniteContinuousLayers.suzuki_oddLayer_at_three_nonneg
  intro m
  simpa [suzukiOddSourceUpperPartialSum] using hB m

theorem tendsto_suzukiOddSourceUpperPartialSum
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    Tendsto (fun m => suzukiOddSourceUpperPartialSum m 3) atTop
      (𝓝 (∑' k : ℕ, suzukiLayer 1 2 (2 * k + 1) 3)) := by
  exact
    (summable_suzukiLayer_one_two_odd_at_three_of_sourceContract hH).hasSum.tendsto_sum_nat

theorem tendsto_suzukiFiniteLowerAmplitude
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    Tendsto suzukiFiniteLowerAmplitude atTop
      (𝓝 SuzukiFiniteContinuousLayers.suzukiLowerSieveAmplitude) := by
  have hsum := tendsto_suzukiOddSourceUpperPartialSum hH
  change Tendsto
    (fun m => 3 * (1 + suzukiOddSourceUpperPartialSum m 3)) atTop
    (𝓝 (3 * (1 + ∑' k : ℕ, suzukiLayer 1 2 (2 * k + 1) 3)))
  exact (tendsto_const_nhds.add hsum).const_mul 3

theorem tendsto_suzukiFiniteLowerAmplitude_residual_zero
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) (s : ℝ) :
    Tendsto
      (fun m =>
        (suzukiFiniteLowerAmplitude m -
            SuzukiFiniteContinuousLayers.suzukiLowerSieveAmplitude) / s *
          (∫ t in (2 : ℝ)..s, (t - 1)⁻¹))
      atTop (𝓝 0) := by
  have hsub : Tendsto
      (fun m => suzukiFiniteLowerAmplitude m -
        SuzukiFiniteContinuousLayers.suzukiLowerSieveAmplitude)
      atTop
      (𝓝 (SuzukiFiniteContinuousLayers.suzukiLowerSieveAmplitude -
        SuzukiFiniteContinuousLayers.suzukiLowerSieveAmplitude)) :=
    (tendsto_suzukiFiniteLowerAmplitude hH).sub tendsto_const_nhds
  simpa using (hsub.div_const s).mul_const
    (∫ t in (2 : ℝ)..s, (t - 1)⁻¹)

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiFiniteLowerBoundaryLimit
section

open scoped Classical BigOperators
open Filter Topology

namespace MathlibNt.SieveTheory

open SuzukiFiniteContinuousLayers
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne

noncomputable def suzukiLowerBoundaryLimit : ℝ :=
  2 * (1 - suzukiEvenSourceLowerLayerLimit 2)

theorem tendsto_suzukiFiniteLowerBoundary
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    Tendsto suzukiFiniteLowerBoundary atTop (𝓝 suzukiLowerBoundaryLimit) := by
  have hmass := tendsto_suzukiEvenSourceLowerPartialSum_real hH
    (s := (2 : ℝ)) (by norm_num)
  unfold suzukiFiniteLowerBoundary suzukiLowerBoundaryLimit
  simpa only [] using ((tendsto_const_nhds.sub hmass).const_mul (2 : ℝ))

theorem suzukiLowerBoundaryLimit_eq_zero_iff :
    suzukiLowerBoundaryLimit = 0 ↔ suzukiEvenSourceLowerLayerLimit 2 = 1 := by
  unfold suzukiLowerBoundaryLimit
  constructor <;> intro h <;> linarith

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiProposition118KappaOneBoundaryAdjoint
section

open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory

open SuzukiFiniteContinuousLayers
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne

def suzukiProposition118KappaOneSourceAdjoint (s : ℝ) : ℝ := s - 1

def suzukiProposition118KappaOneRho : ℝ := 1

def suzukiProposition118KappaOneBeta : ℝ :=
  suzukiProposition118KappaOneRho + 1

noncomputable def suzukiProposition118LowerBoundaryPairingScalar (A : ℝ) : ℝ :=
  -suzukiProposition118KappaOneSourceAdjoint
      suzukiProposition118KappaOneBeta * suzukiLowerBoundaryLimit +
    A * suzukiProposition118KappaOneSourceAdjoint
      (suzukiProposition118KappaOneBeta - 1)

theorem suzukiProposition118LowerBoundaryPairingScalar_eq_neg (A : ℝ) :
    suzukiProposition118LowerBoundaryPairingScalar A =
      -suzukiLowerBoundaryLimit := by
  simp [suzukiProposition118LowerBoundaryPairingScalar,
    suzukiProposition118KappaOneSourceAdjoint,
    suzukiProposition118KappaOneBeta,
    suzukiProposition118KappaOneRho]

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiProposition118SourceSeriesPairing
section

open scoped Classical BigOperators Interval
open Finset Set Filter Topology MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory

open SuzukiFiniteContinuousLayers
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne

noncomputable def suzukiProposition118SourceTPlus (s : ℝ) : ℝ :=
  ∑' k : ℕ, suzukiLayer 1 2 (2 * k + 1) s

noncomputable def suzukiProposition118SourceTMinus (s : ℝ) : ℝ :=
  ∑' k : ℕ, suzukiLayer 1 2 (2 * (k + 1)) s

@[simp] theorem suzukiProposition118SourceTMinus_eq (s : ℝ) :
    suzukiProposition118SourceTMinus s = suzukiEvenSourceLowerLayerLimit s := rfl

theorem suzukiLayer_one_two_odd_nonneg {s : ℝ} (hs : 1 < s) (k : ℕ) :
    0 ≤ suzukiLayer 1 2 (2 * k + 1) s := by
  apply suzukiLayer_one_nonneg_on_parityDomain (by norm_num : (1 : ℝ) < 2)
  simp [suzukiParityDomainOne, KappaOneModel.parityDomain]
  linarith

theorem suzukiOddSourceUpperPartialSum_bounded_of_sourceContract_at
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs : 1 < s) :
    ∃ B : ℝ, ∀ m : ℕ, suzukiOddSourceUpperPartialSum m s ≤ B := by
  obtain ⟨C, hC, hall⟩ := lemma132_finiteLayerHatUniform_slack hH
  refine ⟨C * s * H.T .plus s, ?_⟩
  intro m
  cases m with
  | zero =>
      simp [suzukiOddSourceUpperPartialSum]
      exact mul_nonneg
        (mul_nonneg (le_trans (by norm_num) hC) (le_of_lt (by linarith : 0 < s)))
        (le_of_lt (hH.positive .plus s (by linarith)))
  | succ m =>
      have hOdd : Odd (2 * m + 1) := Nat.odd_iff.mpr (by omega)
      have hdom : s ∈ KappaOneModel.parityDomain 2 (2 * m + 1) := by
        simp [KappaOneModel.parityDomain]
        linarith
      have hbound := hall (2 * m + 1) s (by omega) hdom
      rw [ErrorSign.ofDepth_of_odd hOdd] at hbound
      apply le_of_mul_le_mul_left _ (by linarith : 0 < s)
      rw [← finiteSourceLayer_two_mul_add_one_eq_oddPartialSum]
      calc
        s * finiteSourceLayer 1 2 (2 * m + 1) s ≤
            C * s ^ 2 * H.T .plus s := hbound
        _ = s * (C * s * H.T .plus s) := by ring

theorem summable_suzukiProposition118SourceTPlus_of_sourceContract
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs : 1 < s) :
    Summable (fun k : ℕ => suzukiLayer 1 2 (2 * k + 1) s) := by
  obtain ⟨B, hB⟩ :=
    suzukiOddSourceUpperPartialSum_bounded_of_sourceContract_at hH hs
  apply summable_of_sum_range_le (fun k => suzukiLayer_one_two_odd_nonneg hs k)
  intro m
  simpa [suzukiOddSourceUpperPartialSum] using hB m

theorem summable_suzukiProposition118SourceTMinus_of_sourceContract
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs : 2 ≤ s) :
    Summable (fun k : ℕ => suzukiLayer 1 2 (2 * (k + 1)) s) :=
  summable_suzukiLayer_one_two_even_of_sourceContract hH hs

theorem mul_suzukiProposition118SourceTPlus_eq_amplitude_sub
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs1 : 1 < s) (hs3 : s ≤ 3) :
    s * suzukiProposition118SourceTPlus s =
      SuzukiFiniteContinuousLayers.suzukiLowerSieveAmplitude - s := by
  have hsSum :=
    (summable_suzukiProposition118SourceTPlus_of_sourceContract hH hs1).hasSum.tendsto_sum_nat
  have hAmp := tendsto_suzukiFiniteLowerAmplitude hH
  have hfinite : ∀ m : ℕ, 1 ≤ m →
      s * suzukiOddSourceUpperPartialSum m s = suzukiFiniteLowerAmplitude m - s := by
    intro m hm
    exact mul_suzukiOddSourceUpperPartialSum_eq_finiteAmplitude_sub hm hs1.le hs3
  have hevent : ∀ᶠ m in atTop,
      s * suzukiOddSourceUpperPartialSum m s = suzukiFiniteLowerAmplitude m - s := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    exact hfinite m hm
  have hleft : Tendsto (fun m => s * suzukiOddSourceUpperPartialSum m s) atTop
      (𝓝 (s * suzukiProposition118SourceTPlus s)) :=
    tendsto_const_nhds.mul hsSum
  have hright : Tendsto (fun m => suzukiFiniteLowerAmplitude m - s) atTop
      (𝓝 (SuzukiFiniteContinuousLayers.suzukiLowerSieveAmplitude - s)) :=
    hAmp.sub tendsto_const_nhds
  have hevent' : ∀ᶠ m in atTop,
      suzukiFiniteLowerAmplitude m - s =
        s * suzukiOddSourceUpperPartialSum m s :=
    hevent.mono (fun _ h => h.symm)
  exact tendsto_nhds_unique hleft (hright.congr' hevent')

noncomputable def suzukiProposition118SourceQ (s : ℝ) : ℝ :=
  if s < 2 then SuzukiFiniteContinuousLayers.suzukiLowerSieveAmplitude / s
  else suzukiProposition118SourceTPlus s + suzukiProposition118SourceTMinus s

theorem suzukiProposition118SourceQ_at_two
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    suzukiProposition118SourceQ 2 =
      (SuzukiFiniteContinuousLayers.suzukiLowerSieveAmplitude -
        suzukiLowerBoundaryLimit) / 2 := by
  rw [suzukiProposition118SourceQ, if_neg (by norm_num : ¬ (2 : ℝ) < 2)]
  have hplus := mul_suzukiProposition118SourceTPlus_eq_amplitude_sub hH
    (s := (2 : ℝ)) (by norm_num) (by norm_num)
  simp only [suzukiProposition118SourceTMinus_eq]
  unfold suzukiLowerBoundaryLimit at ⊢
  linarith

noncomputable def suzukiProposition118SourceQPairing (s : ℝ) : ℝ :=
  section10SignedPairing 1 suzukiProposition118SourceQ
    suzukiProposition118KappaOneSourceAdjoint s

theorem suzukiProposition118SourceQ_initialWindowIntegral :
    (∫ t in (1 : ℝ)..2,
      suzukiProposition118KappaOneSourceAdjoint (t + 1) *
        suzukiProposition118SourceQ t) =
      SuzukiFiniteContinuousLayers.suzukiLowerSieveAmplitude := by
  let A : ℝ := SuzukiFiniteContinuousLayers.suzukiLowerSieveAmplitude
  have hcongr :
      (∫ t in (1 : ℝ)..2,
        suzukiProposition118KappaOneSourceAdjoint (t + 1) *
          suzukiProposition118SourceQ t) = ∫ _t in (1 : ℝ)..2, A := by
    apply intervalIntegral.integral_congr_ae
    have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 2 := by
      rw [ae_iff]
      simpa only [not_ne_iff, Set.ofPred_eq_eq_singleton] using
        (measure_singleton (μ := volume) (2 : ℝ))
    filter_upwards [hne] with t ht2
    intro ht
    rw [uIoc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht
    have htlt : t < 2 := lt_of_le_of_ne ht.2 (fun h => ht2 h)
    rw [suzukiProposition118SourceQ, if_pos htlt]
    dsimp [suzukiProposition118KappaOneSourceAdjoint, A]
    have ht0 : t ≠ 0 := ne_of_gt (by linarith [ht.1])
    field_simp
    ring
  rw [hcongr, intervalIntegral.integral_const]
  norm_num [A]

theorem suzukiProposition118SourceQPairing_at_lowerBoundary
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    suzukiProposition118SourceQPairing 2 =
      suzukiProposition118LowerBoundaryPairingScalar
        SuzukiFiniteContinuousLayers.suzukiLowerSieveAmplitude := by
  rw [suzukiProposition118SourceQPairing, section10SignedPairing,
    show (2 : ℝ) - 1 = 1 by norm_num,
    suzukiProposition118SourceQ_initialWindowIntegral,
    suzukiProposition118SourceQ_at_two hH,
    suzukiProposition118LowerBoundaryPairingScalar_eq_neg]
  norm_num [suzukiProposition118KappaOneSourceAdjoint]
  ring

end MathlibNt.SieveTheory

end
