import WorkbenchSuzuki08

/-! Apache-2.0. Selected from the Goldbach workbench at 064e51fa1ca0f23779381a45da25e4ec4f2944fb. See LICENSE-workbench.txt. -/

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144CaseIErrorTransportUniform
section

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 2000000 in
def CaseIErrorEnvelopeTransport
    (S : BoundingSieve) (H : Section13HatLayers)
    (N D : ℕ) (d σ s : ℝ) : Prop :=
  ∀ p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D σ s,
    errorEnvelope H (N - 1) (D ⌈/⌉ p : ℕ) d (recursiveCoordinate D p) ≤
      errorEnvelope H (N - 1) (D ⌈/⌉ p : ℕ) d (inheritedCoordinate D p)

set_option maxHeartbeats 2000000 in
theorem exists_caseI_errorEnvelope_transport_quotient_cutoff_uniform_in_S
    (H : Section13HatLayers) {d Δ : ℝ}
    (hH : Section13HatSourceContract H) (hd1 : 1 < d)
    (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) :
    ∃ Dmin : ℕ, 2 ≤ Dmin ∧
      ∀ (S : BoundingSieve) (D N : ℕ) (s : ℝ),
        CarrierQuotientThresholdGeometry S.prodPrimes.primeFactors D Dmin
          (sourceSigma (D : ℝ) d) s →
        (∀ p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D
            (sourceSigma (D : ℝ) d) s,
          inheritedCoordinate D p ∈ KappaOneModel.parityDomain 2 (N - 1)) →
        (∀ p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D
            (sourceSigma (D : ℝ) d) s,
          recursiveCoordinate D p ≤
            sourceSigma ((D ⌈/⌉ p : ℕ) : ℝ) d) →
        CaseIErrorEnvelopeTransport S H N D d (sourceSigma (D : ℝ) d) s := by
  obtain ⟨D146, hD146, h146⟩ :=
    eventually_claim14_6_full_internal_at_sourceSigma
      hH hd1 hΔ0 hΔ1
  let C : ℝ := (1 + 3 * d) * (4 : ℝ) ^ d
  let A : ℝ := max D146 (Real.exp (3 * C))
  obtain ⟨Dmin, hDminA⟩ := exists_nat_gt A
  have hA1 : 1 < A := hD146.trans_le (le_max_left _ _)
  have hDmin2 : 2 ≤ Dmin := by
    have : (1 : ℝ) < (Dmin : ℝ) := hA1.trans hDminA
    exact_mod_cast this
  refine ⟨Dmin, hDmin2, ?_⟩
  intro S D N s hscale hinherited hrecursiveUpper p hpCarrier
  have hpSupport : p ∈ S.prodPrimes.primeFactors :=
    (Finset.mem_filter.mp hpCarrier).1
  have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hpSupport
  have hp2 : 2 ≤ p := hpPrime.two_le
  have hp0 : 0 < p := hpPrime.pos
  have hqThreshold : Dmin ≤ D ⌈/⌉ p :=
    ceilDiv_ge_threshold_of_scale hp0 (hscale p hpCarrier)
  have hq2 : 2 ≤ D ⌈/⌉ p := hDmin2.trans hqThreshold
  have h2pD : 2 * p ≤ D :=
    (Nat.mul_le_mul_right p hDmin2).trans (hscale p hpCarrier)
  have hD146A : D146 ≤ A := le_max_left _ _
  have hD146min : D146 ≤ (Dmin : ℝ) :=
    hD146A.trans (le_of_lt hDminA)
  have hD146q : D146 ≤ ((D ⌈/⌉ p : ℕ) : ℝ) := by
    exact hD146min.trans (by exact_mod_cast hqThreshold)
  have hi : Claim14_6_MonotoneLambdaPremise H
      ((D ⌈/⌉ p : ℕ) : ℝ) d
      (sourceSigma ((D ⌈/⌉ p : ℕ) : ℝ) d) :=
    (h146 ((D ⌈/⌉ p : ℕ) : ℝ) hD146q).1
  have hq1 : 1 < ((D ⌈/⌉ p : ℕ) : ℝ) := by exact_mod_cast (show 1 < D ⌈/⌉ p by omega)
  have hC0 : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (by nlinarith) (Real.rpow_nonneg (by norm_num) _)
  have hExpA : Real.exp (3 * C) ≤ A := le_max_right _ _
  have hExpq : Real.exp (3 * C) ≤ ((D ⌈/⌉ p : ℕ) : ℝ) :=
    hExpA.trans ((le_of_lt hDminA).trans (by exact_mod_cast hqThreshold))
  have hlogLarge : 3 * C ≤ Real.log ((D ⌈/⌉ p : ℕ) : ℝ) :=
    (Real.le_log_iff_exp_le (by positivity)).2 hExpq
  have hlarge : (1 + 3 * d) * (4 : ℝ) ^ d ≤
      (1 / 3 : ℝ) * Real.log ((D ⌈/⌉ p : ℕ) : ℝ) := by
    dsimp [C] at hlogLarge ⊢
    nlinarith
  exact errorEnvelope_coordinate_transport_full hH.toSection13HatContract
    (zero_le_one.trans hd1.le) hq1 hlarge hi
    (hinherited p hpCarrier) (coordinate_bounds hp2 h2pD).1
    (hrecursiveUpper p hpCarrier)

set_option maxHeartbeats 2000000 in
theorem caseI_carrier_quotient_scale
    (S : BoundingSieve) {D Dmin : ℕ} {σ s : ℝ}
    (hDmin : 2 ≤ Dmin) (hD : Dmin ^ 2 ≤ D) (hs : 2 ≤ s) :
    CarrierQuotientThresholdGeometry S.prodPrimes.primeFactors D Dmin σ s := by
  intro p hp
  have hp' := hp
  simp only [sigmaOneCarrier, Finset.mem_filter] at hp'
  have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hp'.1
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by
    exact_mod_cast (show 1 ≤ D by nlinarith)
  have hrootOrder : (D : ℝ) ^ (1 / s) ≤ (D : ℝ) ^ (1 / (2 : ℝ)) :=
    rpow_one_div_mono_of_le hD1 (by norm_num) hs
  have hpRoot : (p : ℝ) < (D : ℝ) ^ (1 / (2 : ℝ)) :=
    hp'.2.2.trans_le hrootOrder
  have hsquareR : (p : ℝ) ^ (2 : ℕ) < (D : ℝ) := by
    have hiff := Real.lt_rpow_inv_iff_of_pos
      (x := (p : ℝ)) (y := (D : ℝ)) (z := (2 : ℝ))
      (by positivity) (by positivity) (by norm_num)
    norm_num [one_div] at hiff hpRoot ⊢
    exact hiff.mp hpRoot
  have hsquare : p ^ 2 < D := by exact_mod_cast hsquareR
  by_cases hminp : Dmin ≤ p
  · calc
      Dmin * p ≤ p * p := Nat.mul_le_mul_right p hminp
      _ = p ^ 2 := by ring
      _ ≤ D := Nat.le_of_lt hsquare
  · have hpmin : p < Dmin := Nat.lt_of_not_ge hminp
    calc
      Dmin * p ≤ Dmin * Dmin := Nat.mul_le_mul_left Dmin (Nat.le_of_lt hpmin)
      _ = Dmin ^ 2 := by ring
      _ ≤ D := hD

set_option maxHeartbeats 2000000 in
theorem eventually_caseI_errorEnvelope_transport_uniform_in_S
    (H : Section13HatLayers) {d Δ : ℝ}
    (hH : Section13HatSourceContract H) (hd1 : 1 < d)
    (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) :
    ∀ᶠ D : ℕ in atTop, ∀ (S : BoundingSieve) (N : ℕ) (s : ℝ), 2 ≤ s →
      (∀ p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D
          (sourceSigma (D : ℝ) d) s,
        inheritedCoordinate D p ∈ KappaOneModel.parityDomain 2 (N - 1)) →
      (∀ p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D
          (sourceSigma (D : ℝ) d) s,
        recursiveCoordinate D p ≤
          sourceSigma ((D ⌈/⌉ p : ℕ) : ℝ) d) →
      CaseIErrorEnvelopeTransport S H N D d (sourceSigma (D : ℝ) d) s := by
  obtain ⟨Dmin, hDmin, htransport⟩ :=
    exists_caseI_errorEnvelope_transport_quotient_cutoff_uniform_in_S
      H hH hd1 hΔ0 hΔ1
  filter_upwards [eventually_ge_atTop (Dmin ^ 2)] with D hD
  intro S N s hs hinherited hrecursiveUpper
  exact htransport S D N s
    (caseI_carrier_quotient_scale S hDmin hD hs)
    hinherited hrecursiveUpper

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144RecursiveCoordinateSourceSigma
section

open scoped Classical BigOperators Interval
open Filter Finset Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 2000000 in
private noncomputable def sourceRatio (d x : ℝ) : ℝ :=
  x ^ (1 - 1 / d) / Real.log (Real.log 27 + x)

set_option maxHeartbeats 2000000 in
private noncomputable def sourceRatioStart (d : ℝ) : ℝ :=
  Real.exp (2 / (1 - 1 / d))

set_option maxHeartbeats 2000000 in
private theorem sourceRatio_hasDerivAt {d x : ℝ} (hx : 0 < x)
    (hlog : Real.log (Real.log 27 + x) ≠ 0) :
    HasDerivAt (sourceRatio d)
      ((((1 - 1 / d) * x ^ (1 - 1 / d - 1)) *
          Real.log (Real.log 27 + x) -
        x ^ (1 - 1 / d) * (Real.log 27 + x)⁻¹) /
        Real.log (Real.log 27 + x) ^ 2) x := by
  unfold sourceRatio
  have hinner0 : 0 < Real.log 27 + x := by
    have : 0 < Real.log (27 : ℝ) := Real.log_pos (by norm_num)
    linarith
  have hinner : HasDerivAt (fun y : ℝ => Real.log 27 + y) 1 x := by
    simpa using (hasDerivAt_id x).const_add (Real.log 27)
  have hlogder : HasDerivAt (fun y : ℝ => Real.log (Real.log 27 + y))
      (Real.log 27 + x)⁻¹ x := by
    simpa using hinner.log (ne_of_gt hinner0)
  exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))).div hlogder hlog

set_option maxHeartbeats 2000000 in
private theorem sourceRatio_monotoneOn {d : ℝ} (hd : 1 < d) :
    MonotoneOn (sourceRatio d) (Set.Ici (sourceRatioStart d)) := by
  have hb : 0 < 1 - 1 / d := by
    have h := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 1) hd
    norm_num at h ⊢
    linarith
  have hstart1 : 1 < sourceRatioStart d := by
    unfold sourceRatioStart
    exact Real.one_lt_exp_iff.mpr (div_pos (by norm_num) hb)
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
  · intro x hx
    have hx0 : 0 < x := zero_lt_one.trans (hstart1.trans_le hx)
    have hx1 : 1 < x := hstart1.trans_le hx
    have hlog : Real.log (Real.log 27 + x) ≠ 0 := by
      apply ne_of_gt
      apply Real.log_pos
      have : 0 < Real.log (27 : ℝ) := Real.log_pos (by norm_num)
      linarith
    exact (sourceRatio_hasDerivAt hx0 hlog).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 < x := (Real.exp_pos _).trans hx
    have hlogne : Real.log (Real.log 27 + x) ≠ 0 := by
      apply ne_of_gt
      apply Real.log_pos
      have : 0 < Real.log (27 : ℝ) := Real.log_pos (by norm_num)
      have hx1 : 1 < x := hstart1.trans hx
      linarith
    exact (sourceRatio_hasDerivAt hx0 hlogne).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 < x := (Real.exp_pos _).trans hx
    have hinner0 : 0 < Real.log 27 + x := by
      have : 0 < Real.log (27 : ℝ) := Real.log_pos (by norm_num)
      positivity
    have hlogpos : 0 < Real.log (Real.log 27 + x) := by
      apply Real.log_pos
      have : 0 < Real.log (27 : ℝ) := Real.log_pos (by norm_num)
      have hx1 : 1 < x := hstart1.trans hx
      linarith
    have hderiv := sourceRatio_hasDerivAt (d := d) hx0 (ne_of_gt hlogpos)
    rw [hderiv.deriv]
    have hstart : sourceRatioStart d < x := hx
    have hlogx : 2 / (1 - 1 / d) < Real.log x := by
      rw [← Real.log_exp (2 / (1 - 1 / d))]
      exact Real.strictMonoOn_log (Real.exp_pos _) hx0 hstart
    have hloginner : Real.log x ≤ Real.log (Real.log 27 + x) := by
      have hlog27 : 0 ≤ Real.log (27 : ℝ) := (Real.log_pos (by norm_num)).le
      exact Real.log_le_log hx0 (by linarith)
    have hbig : 1 ≤ (1 - 1 / d) * Real.log (Real.log 27 + x) := by
      have : 2 < (1 - 1 / d) * Real.log (Real.log 27 + x) := by
        have := lt_of_lt_of_le hlogx hloginner
        simpa [mul_comm] using (div_lt_iff₀ hb).mp this
      linarith
    have hfrac : x / (Real.log 27 + x) ≤ 1 := by
      apply (div_le_one hinner0).2
      have : 0 ≤ Real.log (27 : ℝ) := (Real.log_pos (by norm_num)).le
      linarith
    have hpowpos : 0 < x ^ (1 - 1 / d - 1) := Real.rpow_pos_of_pos hx0 _
    have hpow : x ^ (1 - 1 / d) = x ^ (1 - 1 / d - 1) * x := by
      rw [Real.rpow_sub_one (ne_of_gt hx0)]
      field_simp
    rw [hpow]
    have hnum : 0 ≤
        ((1 - 1 / d) * x ^ (1 - 1 / d - 1)) *
              Real.log (Real.log 27 + x) -
          (x ^ (1 - 1 / d - 1) * x) *
              (Real.log 27 + x)⁻¹ := by
      rw [show ((1 - 1 / d) * x ^ (1 - 1 / d - 1)) *
              Real.log (Real.log 27 + x) -
          (x ^ (1 - 1 / d - 1) * x) * (Real.log 27 + x)⁻¹ =
          x ^ (1 - 1 / d - 1) *
            ((1 - 1 / d) * Real.log (Real.log 27 + x) -
              x / (Real.log 27 + x)) by ring]
      exact mul_nonneg hpowpos.le (sub_nonneg.mpr (hfrac.trans hbig))
    exact div_nonneg hnum (sq_nonneg _)

set_option maxHeartbeats 2000000 in
private theorem sourceSigma_log_form {X d : ℝ} (hX : 0 < X) :
    sourceSigma X d =
      (Real.log X) ^ (1 / d) * Real.log (Real.log 27 + Real.log X) := by
  unfold sourceSigma
  rw [Real.log_mul (by norm_num : (27 : ℝ) ≠ 0) (ne_of_gt hX)]

set_option maxHeartbeats 2000000 in
private theorem sourceRatio_mul_sourceSigma {X d : ℝ}
    (hd : 1 < d) (hX : 1 < X)
    (hloglog : 0 < Real.log (Real.log 27 + Real.log X)) :
    sourceRatio d (Real.log X) * sourceSigma X d = Real.log X := by
  have hlogX : 0 < Real.log X := Real.log_pos hX
  have hden : Real.log (Real.log 27 + Real.log X) ≠ 0 := ne_of_gt hloglog
  rw [sourceRatio, sourceSigma_log_form (zero_lt_one.trans hX)]
  field_simp [hden]
  have hd0 : d ≠ 0 := ne_of_gt (zero_lt_one.trans hd)
  have he : (d - 1) / d + 1 / d = 1 := by
    field_simp
    ring
  rw [← Real.rpow_add hlogX, he, Real.rpow_one]

set_option maxHeartbeats 2000000 in
theorem recursiveCoordinate_le_quotient_sourceSigma
    {d : ℝ} (hd : 1 < d) {D p : ℕ}
    (hD : (Real.exp (sourceRatioStart d)) ^ 2 ≤ (D : ℝ))
    (hp : p.Prime) {s : ℝ} (hs : 2 ≤ s)
    (hlower : (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤ (p : ℝ))
    (hupper : (p : ℝ) < (D : ℝ) ^ (1 / s)) :
    recursiveCoordinate D p ≤ sourceSigma ((D ⌈/⌉ p : ℕ) : ℝ) d := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp0 : 0 < p := hp.pos
  have hpR : (0 : ℝ) < (p : ℝ) := by positivity
  have hlogp : 0 < Real.log (p : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < p by omega))
  have hstart0 : 0 < sourceRatioStart d := by
    unfold sourceRatioStart
    positivity
  have hD1R : (1 : ℝ) < (D : ℝ) := by
    have : 1 < (Real.exp (sourceRatioStart d)) ^ 2 := by
      have := Real.one_lt_exp_iff.mpr hstart0
      nlinarith
    exact this.trans_le hD
  have hD0 : 0 < D := by exact_mod_cast (zero_lt_one.trans hD1R)
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := hD1R.le
  have hrootOrder : (D : ℝ) ^ (1 / s) ≤ (D : ℝ) ^ (1 / (2 : ℝ)) :=
    rpow_one_div_mono_of_le hD1 (by norm_num) hs
  have hpRoot : (p : ℝ) < (D : ℝ) ^ (1 / (2 : ℝ)) :=
    hupper.trans_le hrootOrder
  have hsquareR : (p : ℝ) ^ (2 : ℕ) < (D : ℝ) := by
    have hiff := Real.lt_rpow_inv_iff_of_pos
      (x := (p : ℝ)) (y := (D : ℝ)) (z := (2 : ℝ))
      (by positivity) (by positivity) (by norm_num)
    norm_num [one_div] at hiff hpRoot ⊢
    exact hiff.mp hpRoot
  have hsquare : p ^ 2 < D := by exact_mod_cast hsquareR
  let q : ℕ := D ⌈/⌉ p
  have hmul := ceilDiv_mul_bounds (D := D) (p := p) hp0
  have hpq : p < q := by
    dsimp [q]
    nlinarith [hmul.1]
  have hq2 : 2 ≤ q := by omega
  have hq0 : 0 < q := by omega
  have hqR : (0 : ℝ) < (q : ℝ) := by positivity
  have hqD : q ≤ D := by
    dsimp [q]
    apply (ceilDiv_le_iff_le_mul hp0).2
    nlinarith
  have hDqSquare : D < q ^ 2 := by
    calc
      D ≤ q * p := by simpa [q] using hmul.1
      _ < q * q := (Nat.mul_lt_mul_left hq0).2 hpq
      _ = q ^ 2 := by ring
  have hqStartR : Real.exp (sourceRatioStart d) < (q : ℝ) := by
    have hqSquareR : (D : ℝ) < (q : ℝ) ^ 2 := by exact_mod_cast hDqSquare
    nlinarith [sq_nonneg ((q : ℝ) - Real.exp (sourceRatioStart d))]
  have hlogqStart : sourceRatioStart d < Real.log (q : ℝ) := by
    rw [← Real.log_exp (sourceRatioStart d)]
    exact Real.strictMonoOn_log (Real.exp_pos _) hqR hqStartR
  have hlogOrder : Real.log (q : ℝ) ≤ Real.log (D : ℝ) :=
    Real.log_le_log hqR (by exact_mod_cast hqD)
  have hloglogq : 0 < Real.log (Real.log 27 + Real.log (q : ℝ)) := by
    apply Real.log_pos
    have hstart1 : 1 < sourceRatioStart d := by
      unfold sourceRatioStart
      exact Real.one_lt_exp_iff.mpr (by
        have hb : 0 < 1 - 1 / d := by
          have h := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 1) hd
          norm_num at h ⊢
          linarith
        positivity)
    have hlog27 : 0 < Real.log (27 : ℝ) := Real.log_pos (by norm_num)
    linarith
  have hloglogD : 0 < Real.log (Real.log 27 + Real.log (D : ℝ)) := by
    apply hloglogq.trans_le
    apply Real.log_le_log _ (add_le_add_right hlogOrder _)
    have hlog27 : 0 < Real.log (27 : ℝ) := Real.log_pos (by norm_num)
    linarith only [hlog27, hlogqStart, hstart0]
  have hmono : sourceRatio d (Real.log (q : ℝ)) ≤
      sourceRatio d (Real.log (D : ℝ)) :=
    sourceRatio_monotoneOn hd hlogqStart.le
      (hlogqStart.le.trans hlogOrder) hlogOrder
  have hsigDpos : 0 < sourceSigma (D : ℝ) d := by
    rw [sourceSigma_log_form (by positivity)]
    exact mul_pos (Real.rpow_pos_of_pos (Real.log_pos hD1R) _) hloglogD
  have hcarrierLog : Real.log (D : ℝ) / sourceSigma (D : ℝ) d ≤
      Real.log (p : ℝ) := by
    have h := Real.log_le_log
      (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (D : ℝ)) _) hlower
    rw [Real.log_rpow (by positivity)] at h
    simpa [div_eq_mul_inv, mul_comm] using h
  have hratioD : sourceRatio d (Real.log (D : ℝ)) =
      Real.log (D : ℝ) / sourceSigma (D : ℝ) d := by
    apply (eq_div_iff (ne_of_gt hsigDpos)).2
    exact sourceRatio_mul_sourceSigma hd hD1R hloglogD
  have hratioLog : sourceRatio d (Real.log (q : ℝ)) ≤ Real.log (p : ℝ) := by
    rw [hratioD] at hmono
    exact hmono.trans hcarrierLog
  have hsigqpos : 0 < sourceSigma (q : ℝ) d := by
    rw [sourceSigma_log_form hqR]
    exact mul_pos (Real.rpow_pos_of_pos (Real.log_pos (by
      exact_mod_cast (show 1 < q by omega)) ) _) hloglogq
  have hproduct : Real.log (q : ℝ) ≤
      Real.log (p : ℝ) * sourceSigma (q : ℝ) d := by
    rw [← sourceRatio_mul_sourceSigma hd (by
      exact_mod_cast (show 1 < q by omega)) hloglogq]
    exact mul_le_mul_of_nonneg_right hratioLog hsigqpos.le
  unfold recursiveCoordinate
  dsimp [q] at hproduct ⊢
  exact (div_le_iff₀ hlogp).2 (by simpa [mul_comm] using hproduct)

set_option maxHeartbeats 2000000 in
theorem eventually_recursiveCoordinate_le_quotient_sourceSigma_uniform
    {d : ℝ} (hd : 1 < d) :
    ∀ᶠ D : ℕ in atTop, ∀ (S : BoundingSieve) (s : ℝ), 2 ≤ s →
      ∀ p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D
          (sourceSigma (D : ℝ) d) s,
        recursiveCoordinate D p ≤
          sourceSigma ((D ⌈/⌉ p : ℕ) : ℝ) d := by
  obtain ⟨M : ℕ, hM⟩ := exists_nat_gt (Real.exp (sourceRatioStart d))
  filter_upwards [eventually_ge_atTop (M ^ 2)] with D hD
  intro S s hs p hpCarrier
  have hp' := Finset.mem_filter.mp hpCarrier
  apply recursiveCoordinate_le_quotient_sourceSigma hd
  · have hcast : (M : ℝ) ^ 2 ≤ (D : ℝ) := by exact_mod_cast hD
    have hstart0 : 0 < Real.exp (sourceRatioStart d) := Real.exp_pos _
    nlinarith
  · exact Nat.prime_of_mem_primeFactors hp'.1
  · exact hs
  · exact hp'.2.1
  · exact hp'.2.2

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144CaseIFinalProducer
section

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 2000000 in
private theorem caseI_carrier_scale
    (S : BoundingSieve) {D Dmin : ℕ} {σ s : ℝ}
    (hDmin : 2 ≤ Dmin) (hD : Dmin ^ 2 ≤ D) (hs : 2 ≤ s) :
    CarrierQuotientThresholdGeometry S.prodPrimes.primeFactors D Dmin σ s := by
  exact MathlibNt.SieveTheory.caseI_carrier_quotient_scale S hDmin hD hs

set_option maxHeartbeats 2000000 in
theorem caseI_inheritedCoordinate_gt
    {D p : ℕ} {s : ℝ}
    (hp : 2 ≤ p) (hD : 1 < D) (hs : 0 < s)
    (hupper : (p : ℝ) < (D : ℝ) ^ (1 / s)) :
    s - 1 < inheritedCoordinate D p := by
  have hpR : (0 : ℝ) < (p : ℝ) := by positivity
  have hDR : (0 : ℝ) < (D : ℝ) := by positivity
  have hlogp : 0 < Real.log (p : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < p by omega))
  have hloglt := Real.strictMonoOn_log (show (p : ℝ) ∈ Set.Ioi 0 by exact hpR)
    (show (D : ℝ) ^ (1 / s) ∈ Set.Ioi 0 by exact Real.rpow_pos_of_pos hDR _)
    hupper
  rw [Real.log_rpow hDR] at hloglt
  unfold inheritedCoordinate
  have hsne : s ≠ 0 := ne_of_gt hs
  have : s < Real.log (D : ℝ) / Real.log (p : ℝ) := by
    rw [lt_div_iff₀ hlogp]
    field_simp [hsne] at hloglt ⊢
    nlinarith
  linarith

set_option maxHeartbeats 2000000 in
theorem eventually_caseI_strict_pointwise_packet_uniform_in_S
    (H : Section13HatLayers)
    {Dmin : ℕ} {d Δ : ℝ}
    (hH : Section13HatSourceContract H) (hd1 : 1 < d) (hΔ0 : 0 < Δ)
    (hDmin : 2 ≤ Dmin) :
    ∀ᶠ D : ℕ in atTop, ∀ (S : BoundingSieve) (N : ℕ) (s : ℝ),
      2 ≤ N → s - 1 ∈ KappaOneModel.parityDomain 2 (N - 1) → 2 ≤ s →
      let σ := sourceSigma (D : ℝ) d
      CaseIErrorEnvelopeTransport S H N D d σ s →
      (∀ p ∈ S.prodPrimes.primeFactors, p.Prime) ∧
      CarrierQuotientThresholdGeometry S.prodPrimes.primeFactors D Dmin σ s ∧
      (∀ p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D σ s,
        inheritedCoordinate D p ∈ KappaOneModel.parityDomain 2 (N - 1)) ∧
      (∀ p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D σ s,
        finiteSourceLayer 1 2 (N - 1) (recursiveCoordinate D p) ≤
          finiteSourceLayer 1 2 (N - 1) (inheritedCoordinate D p)) ∧
      CaseIErrorEnvelopeTransport S H N D d σ s ∧
      (∀ p ∈ S.prodPrimes.primeFactors,
        (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) → (p : ℝ) < (D : ℝ) ^ (1 / s) →
        2 ≤ p ∧ 2 * p ≤ D) ∧
      (∀ p ∈ S.prodPrimes.primeFactors,
        (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) → (p : ℝ) < (D : ℝ) ^ (1 / s) →
        0 ≤ H.T (ErrorSign.ofDepth (N - 1)) (inheritedCoordinate D p)) ∧
      (∀ p ∈ S.prodPrimes.primeFactors,
        (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) → (p : ℝ) < (D : ℝ) ^ (1 / s) →
        Claim14_13PointwisePremise H N (D : ℝ) d Δ
          (Real.log (D : ℝ) / Real.log (p : ℝ)) ((D : ℝ) / (p : ℝ))) := by
  filter_upwards [eventually_ge_atTop (Dmin ^ 2)] with D hDsq
  intro S N s hN hspred hs
  dsimp only
  intro herror
  have hscale := caseI_carrier_scale S (σ := sourceSigma (D : ℝ) d)
    hDmin hDsq hs
  have hD1 : 1 < D := by
    have : 4 ≤ Dmin ^ 2 := by nlinarith
    omega
  have hprime : ∀ p ∈ S.prodPrimes.primeFactors, p.Prime := by
    intro p hp
    exact Nat.prime_of_mem_primeFactors hp
  have hceil : ∀ p ∈ S.prodPrimes.primeFactors,
      (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤ (p : ℝ) →
      (p : ℝ) < (D : ℝ) ^ (1 / s) → 2 ≤ p ∧ 2 * p ≤ D := by
    intro p hp hpl hpu
    have hpCarrier : p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D
        (sourceSigma (D : ℝ) d) s := by
      simp only [sigmaOneCarrier, Finset.mem_filter]
      exact ⟨hp, hpl, hpu⟩
    exact ⟨(hprime p hp).two_le,
      (Nat.mul_le_mul_right p hDmin).trans (hscale p hpCarrier)⟩
  have hinherited : ∀ p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D
      (sourceSigma (D : ℝ) d) s,
      inheritedCoordinate D p ∈ KappaOneModel.parityDomain 2 (N - 1) := by
    intro p hp
    have hp' := hp
    simp only [sigmaOneCarrier, Finset.mem_filter] at hp'
    apply parityDomain_mono hspred
    exact (caseI_inheritedCoordinate_gt (hprime p hp'.1).two_le hD1
      (lt_of_lt_of_le (by norm_num) hs) hp'.2.2).le
  have hsource : ∀ p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D
      (sourceSigma (D : ℝ) d) s,
      finiteSourceLayer 1 2 (N - 1) (recursiveCoordinate D p) ≤
        finiteSourceLayer 1 2 (N - 1) (inheritedCoordinate D p) := by
    intro p hp
    have hp' := hp
    simp only [sigmaOneCarrier, Finset.mem_filter] at hp'
    obtain ⟨hp2, h2p⟩ := hceil p hp'.1 hp'.2.1 hp'.2.2
    have hrec := parityDomain_mono (hinherited p hp) (coordinate_bounds hp2 h2p).1
    exact finiteSourceLayer_recursive_le_inherited (by norm_num) (N - 1) D p
      hp2 h2p (hinherited p hp) hrec
  have hT : ∀ p ∈ S.prodPrimes.primeFactors,
      (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤ (p : ℝ) →
      (p : ℝ) < (D : ℝ) ^ (1 / s) →
      0 ≤ H.T (ErrorSign.ofDepth (N - 1)) (inheritedCoordinate D p) := by
    intro p hp _hpl hpu
    have hx0 : 0 < inheritedCoordinate D p :=
      lt_trans (by linarith : 0 < s - 1)
        (caseI_inheritedCoordinate_gt (hprime p hp).two_le hD1 (by linarith) hpu)
    exact (hH.positive _ _ hx0).le
  have h1413 : ∀ p ∈ S.prodPrimes.primeFactors,
      (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤ (p : ℝ) →
      (p : ℝ) < (D : ℝ) ^ (1 / s) →
      Claim14_13PointwisePremise H N (D : ℝ) d Δ
        (Real.log (D : ℝ) / Real.log (p : ℝ)) ((D : ℝ) / (p : ℝ)) := by
    intro p hp hpl hpu
    obtain ⟨hp2, h2p⟩ := hceil p hp hpl hpu
    exact claim14_13_pointwise_carrier H (by omega) hp2 h2p hd1 hΔ0
      (by simpa [inheritedCoordinate] using hT p hp hpl hpu)
  exact ⟨hprime, hscale, hinherited, hsource, herror, hceil, hT, h1413⟩

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144CaseIIRawRoundedTransportRefactor
section

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 3000000 in
theorem caseII_endpoint_le_concrete_finiteSourceLayer_add_qD_natCeil_of_errorTransport
    (S : BoundingSieve) (H : Section13HatLayers)
    {N D y : ℕ} {β σ C C1 K ΘK Δ d B0 : ℝ}
    (hH : Section13HatContract H β)
    (hN : Odd N) (hN2 : 2 ≤ N)
    (hycube : ∀ p ∈ suzukiSupportedBelow S y, p ^ 3 < D)
    (hyceil : y = ⌈(D : ℝ) ^ (1 / (β + 1))⌉₊)
    (_hyDhalf : (y : ℝ) ≤ (D : ℝ) / 2)
    (hβ1σ : β + 1 ≤ σ)
    (hD : 1 < (D : ℝ))
    (hDlarge : β * Real.log 2 ≤ (β - 1) * Real.log (D : ℝ))
    (hwy : (D : ℝ) ^ (1 / σ) ≤ (D : ℝ) ^ (1 / (β + 1)))
    (hy2 : 2 ≤ (y : ℝ))
    (hroot2 : 2 ≤ (D : ℝ) ^ (1 / (β + 1)))
    (hw2 : 2 ≤ (D : ℝ) ^ (1 / σ))
    (hEndpoint : Claim14_5Regime β (D : ℝ) σ C1 K ΘK σ →
      (∑ p ∈ suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / σ)⌉₊,
        S.nu p * (∑ m ∈ sourceParityIndices (N - 1),
          suzukiSourceV S m (D ⌈/⌉ p) p)) ≤ B0)
    (hnu : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S y) D σ (β + 1),
      0 ≤ S.nu p)
    (hC : 0 ≤ C)
    (hlog : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S y) D σ (β + 1),
      0 ≤ Real.log ((D ⌈/⌉ p : ℕ) : ℝ))
    (hSourceDomain : ∀ p ∈ sigmaOneCarrier
        (suzukiSupportedBelow S y) D σ (β + 1),
      inheritedCoordinate D p ∈ KappaOneModel.parityDomain β (N - 1) ∧
      recursiveCoordinate D p ∈ KappaOneModel.parityDomain β (N - 1))
    (hErrorTransport : ∀ p ∈ sigmaOneCarrier
        (suzukiSupportedBelow S y) D σ (β + 1),
      errorEnvelope H (N - 1) ((D ⌈/⌉ p : ℕ) : ℝ) d
          (recursiveCoordinate D p) ≤
        errorEnvelope H (N - 1) ((D ⌈/⌉ p : ℕ) : ℝ) d
          (inheritedCoordinate D p))
    (hIH : NaturalCeilPointwiseInductionContract
      (suzukiSupportedBelow S y)
      (fun n D' p => ∑ m ∈ sourceParityIndices n, suzukiSourceV S m D' p)
      (fun p => suzukiVProduct S p)
      (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
      β C K Δ N D σ (β + 1))
    (hErrorThreshold : H.betaHat + (ErrorSign.ofDepth N).epsilon ≤ β + 1)
    (hK : 2 ≤ K)
    (hlocal : HasDimensionOneLocalProductBound S K)
    (hClaim14_6_ii : Claim14_6_MonotoneQPremise H (D : ℝ) d Δ σ)
    (hΔ : 0 ≤ Δ)
    (hCeilFull : ∀ p ∈ S.prodPrimes.primeFactors,
      (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
      (p : ℝ) < (D : ℝ) ^ (1 / (β + 1)) → 2 ≤ p ∧ 2 * p ≤ D)
    (hT : ∀ p ∈ S.prodPrimes.primeFactors,
      (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
      (p : ℝ) < (D : ℝ) ^ (1 / (β + 1)) →
      0 ≤ H.T (ErrorSign.ofDepth (N - 1)) (inheritedCoordinate D p))
    (hClaim14_13 : ∀ p ∈ S.prodPrimes.primeFactors,
      (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
      (p : ℝ) < (D : ℝ) ^ (1 / (β + 1)) →
      Claim14_13PointwisePremise H N (D : ℝ) d Δ
        (Real.log (D : ℝ) / Real.log (p : ℝ)) ((D : ℝ) / (p : ℝ))) :
    (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D y) ≤
      B0 +
        (suzukiVProduct S y *
            (finiteSourceLayer 1 β N (β + 1) +
              (6 * K ^ 2 * finiteSourceLayer 1 β (N - 1) β /
                Real.log ((D : ℝ) ^ (1 / σ))) * ((β + 1) / (β + 1))) +
          C * Real.exp (Real.sqrt K) * suzukiVProduct S y *
            (Real.log (D : ℝ)) ^ (-Δ) *
            ((1 / (β + 1)) * (∫ t in (β + 1)..σ,
                qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ t) +
              (6 * K ^ 2 * qD H (ErrorSign.ofDepth N).opposite
                  (D : ℝ) d Δ (β + 1) /
                Real.log ((D : ℝ) ^ (1 / σ))) *
                  ((β + 1) / (β + 1)))) := by
  classical
  let s : ℝ := β + 1
  let r : ℝ := (D : ℝ) ^ (1 / s)
  let support := suzukiSupportedBelow S y
  let Tsrc : ℕ → ℕ → ℕ → ℝ := fun n D' p =>
    ∑ m ∈ sourceParityIndices n, suzukiSourceV S m D' p
  have hτ : caseITau (D : ℝ) s = s :=
    caseITau_eq_beta_add_one_of_log_threshold hH.beta_gt_one hD hDlarge
  have hry : r ≤ (y : ℝ) :=
    (Nat.le_ceil r).trans_eq (congrArg Nat.cast hyceil).symm
  have hsdom : s ∈ KappaOneModel.parityDomain β N := by
    simp only [KappaOneModel.parityDomain, Nat.odd_iff.mp hN, if_pos, Set.mem_Ioi]
    dsimp [s]
    linarith
  have hNm1mod : (N - 1) % 2 = 0 := by
    have hmod := Nat.odd_iff.mp hN
    omega
  have hsm1dom : s - 1 ∈ KappaOneModel.parityDomain β (N - 1) := by
    simp [KappaOneModel.parityDomain, hNm1mod, s]

  -- The middle carrier already contains both real endpoint inequalities.
  have hSource : ∀ p ∈ sigmaOneCarrier support D σ s,
      finiteSourceLayer 1 β (N - 1) (recursiveCoordinate D p) ≤
        finiteSourceLayer 1 β (N - 1) (inheritedCoordinate D p) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpSupport, hpw, hpr⟩
    have hceil := hCeilFull p (Finset.mem_filter.mp hpSupport).1 hpw hpr
    exact finiteSourceLayer_recursive_le_inherited hH.beta_gt_one (N - 1) D p
      hceil.1 hceil.2 (hSourceDomain p hp).1 (hSourceDomain p hp).2
  have hIHsource := naturalCeilContract_to_sourceCoordinate support Tsrc
    (fun p => suzukiVProduct S p)
    (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
    β C K Δ N D σ s (fun p _ => (suzukiVProduct_pos S (p : ℝ)).le)
    hC hlog hSource hErrorTransport hIH
  have h14 := equation14_10_finset_assembly support S.nu
    (fun p => suzukiVProduct S p) Tsrc
    (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
    (suzukiVProduct S y) β C K Δ N D σ s
    (ne_of_gt (suzukiVProduct_pos S y)) hnu hIHsource
  have hMiddle :=
    sigmaEleven_add_sigmaTwelve_suzukiVProduct_le_finiteSourceLayer_add_qD_natCeil_closed
      (S := S) (H := H) (β := β) (C := C) (K := K) (d := d) (Δ := Δ)
      (s := s) (τ := s) (σ := σ) (N := N) (D := D) (z := y)
      hH hsdom hsm1dom le_rfl hβ1σ hD hy2 hroot2 hroot2 hw2
      hwy le_rfl hyceil hErrorThreshold hK hlocal hClaim14_6_ii hC hΔ
      hCeilFull hT hClaim14_13
  -- Transport the carrier, rather than restating the entire middle bound.
  rw [← sigmaTwelve_supportedBelow_eq_full S
    (fun p => suzukiVProduct S p)
    (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
    (suzukiVProduct S y) C K Δ N D y σ s hry] at hMiddle

  -- Split once at the lower cutoff; natural ceiling preserves strict cutoffs.
  have hLow : support.filter (fun p : ℕ => (p : ℝ) < (D : ℝ) ^ (1 / σ)) =
      suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / σ)⌉₊ := by
    dsimp [support]
    rw [hyceil, suzukiSupportedBelow_ceil_real, suzukiSupportedBelow_ceil_real,
      Finset.filter_filter]
    exact Finset.filter_congr fun p _ =>
      ⟨And.right, fun hp => ⟨hp.trans_le hwy, hp⟩⟩
  have hHigh : support.filter (fun p : ℕ => ¬ (p : ℝ) < (D : ℝ) ^ (1 / σ)) =
      sigmaOneCarrier support D σ s := by
    apply Finset.filter_congr
    intro p hp
    have hpr := (nat_lt_of_eq_ceil_iff hyceil).mp (Finset.mem_filter.mp hp).2
    exact ⟨fun hpw => ⟨le_of_not_gt hpw, hpr⟩, fun hpw => not_lt.mpr hpw.1⟩
  rw [suzukiSourceParitySum_recurrence_of_odd_of_supported_cube S hN hycube,
    ← Finset.sum_filter_add_sum_filter_not support
      (fun p : ℕ => (p : ℝ) < (D : ℝ) ^ (1 / σ)), hLow, hHigh]
  apply add_le_add (hEndpoint (claim14_5_sigma_endpoint_regime (by linarith)))
  change sigmaOne support S.nu Tsrc N D σ s ≤ _
  simpa [s] using h14.trans hMiddle

set_option maxHeartbeats 3000000 in
theorem caseII_total_le_from_caseI_endpoint_explicit_rawBase_natCeil_of_errorTransport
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
    (hΔ0 : 0 ≤ Δ)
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
    (hs : 0 < s) (hs3 : s ≤ 3)
    (hyrzr : (D : ℝ) ^ (1 / (3 : ℝ)) ≤ (D : ℝ) ^ (1 / s))
    (hyz : y ≤ z) (hyLower : (y - 1) ^ 3 < D) (hyUpper : D ≤ y ^ 3)
    (hzceil : z = ⌈(D : ℝ) ^ (1 / s)⌉₊)
    (hzr2 : 2 ≤ (D : ℝ) ^ (1 / s)) :
    (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D z) ≤
      suzukiVProduct S (z : ℝ) * finiteSourceLayer 1 2 N s +
        caseIIRoundedTransportErr S H N (D : ℝ)
          ((D : ℝ) ^ (1 / (3 : ℝ))) ((D : ℝ) ^ (1 / s))
          d Δ σ C K B0 s +
        suzukiVProduct S (z : ℝ) * (9 * K / (s * Real.log (D : ℝ))) := by
  let yr : ℝ := (D : ℝ) ^ (1 / (3 : ℝ))
  let zr : ℝ := (D : ℝ) ^ (1 / s)
  have hDone : 1 < (D : ℝ) :=
    (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hD
  have hF : 0 ≤ finiteSourceLayer 1 2 N 3 :=
    caseII_finiteSourceLayer_three_nonneg hN
  have hSigma11 : 0 ≤ caseIIEndpointSigma11 K N (D : ℝ) σ :=
    caseIIEndpointSigma11_nonneg hN hw2
  have hQD : 0 ≤ caseIIEndpointQD H N (D : ℝ) d Δ σ C K :=
    caseIIEndpointQD_nonneg hH hDone h3σ hw2 hC
  have hcaseIRaw :=
    caseII_endpoint_le_concrete_finiteSourceLayer_add_qD_natCeil_of_errorTransport
      (S := S) (H := H) (N := N) (D := D) (y := y)
      (β := (2 : ℝ)) (σ := σ) (C := C) (C1 := C1) (K := K)
      (ΘK := ΘK) (Δ := Δ) (d := d) (B0 := B0)
      hH hN hN2 hycube (by convert hyceil using 1; norm_num) hyDhalf
      (by norm_num at h3σ ⊢; exact h3σ) hDone
      (by norm_num at hDlarge ⊢; exact hDlarge)
      (by convert hwy using 1; norm_num) hy2
      (by convert hyr2 using 1; norm_num) hw2 hEndpoint
      (by norm_num at hnu ⊢; exact hnu) hC
      (by norm_num at hlog ⊢; exact hlog)
      (by norm_num at hSourceDomain ⊢; exact hSourceDomain)
      (by norm_num at hErrorTransport ⊢; exact hErrorTransport)
      (by norm_num at hIH ⊢; exact hIH)
      (by norm_num at hErrorThreshold ⊢; exact hErrorThreshold) hK hlocal
      hClaim14_6_ii hΔ0
      (by convert hCeilFull using 1; norm_num)
      (by convert hT using 1; norm_num)
      (by convert hClaim14_13 using 1; norm_num)
  have hVy : suzukiVProduct S (y : ℝ) = suzukiVProduct S yr := by
    exact suzukiVProduct_natCeil_eq S (by simpa [yr] using hyceil)
  have hVz : suzukiVProduct S (z : ℝ) = suzukiVProduct S zr := by
    exact suzukiVProduct_natCeil_eq S (by simpa [zr] using hzceil)
  have hcaseI :
      (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D y) ≤
        B0 + suzukiVProduct S yr *
          (finiteSourceLayer 1 2 N 3 + caseIIEndpointSigma11 K N (D : ℝ) σ) +
          suzukiVProduct S yr * caseIIEndpointQD H N (D : ℝ) d Δ σ C K := by
    rw [← hVy]
    convert hcaseIRaw using 1;
      simp only [caseIIEndpointSigma11, caseIIEndpointQD]; ring
  have hVratio : suzukiVProduct S yr ≤
      suzukiVProduct S zr * (Real.log zr / Real.log yr) *
        (1 + K / Real.log yr) := by
    have hratio := hlocal yr zr (by simpa [yr] using hyr2)
      (by simpa [yr, zr] using hyrzr)
    have hprod : suzukiVProduct S yr =
        suzukiVProduct S zr * suzukiLocalRatio S yr zr := by
      classical
      let A := S.prodPrimes.primeFactors.filter
        (fun p : ℕ => (p : ℝ) < yr)
      let B := S.prodPrimes.primeFactors.filter
        (fun p : ℕ => yr ≤ (p : ℝ) ∧ (p : ℝ) < zr)
      let Cset := S.prodPrimes.primeFactors.filter
        (fun p : ℕ => (p : ℝ) < zr)
      have hdisj : Disjoint A B := by
        apply Finset.disjoint_left.mpr
        intro p hpA hpB
        simp only [A, B, mem_filter] at hpA hpB
        linarith [hpA.2, hpB.2.1]
      have hunion : A ∪ B = Cset := by
        ext p
        simp only [A, B, Cset, Finset.mem_union, mem_filter]
        constructor
        · rintro (hpA | hpB)
          · exact ⟨hpA.1, hpA.2.trans_le (by simpa [yr, zr] using hyrzr)⟩
          · exact ⟨hpB.1, hpB.2.2⟩
        · intro hpC
          by_cases hp : (p : ℝ) < yr
          · exact Or.inl ⟨hpC.1, hp⟩
          · exact Or.inr ⟨hpC.1, le_of_not_gt hp, hpC.2⟩
      have hBne : (∏ p ∈ B, (1 - S.nu p)) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro p hp
        have hpP : p ∈ S.prodPrimes.primeFactors :=
          (mem_filter.mp hp).1
        exact ne_of_gt (sub_pos.mpr (S.nu_lt_one_of_prime p
          (Nat.prime_of_mem_primeFactors hpP)
          (Nat.mem_primeFactors.mp hpP).2.1))
      unfold suzukiVProduct suzukiLocalRatio
      change (∏ p ∈ A, (1 - S.nu p)) =
        (∏ p ∈ Cset, (1 - S.nu p)) *
          ∏ p ∈ B, (1 - S.nu p)⁻¹
      rw [← hunion, Finset.prod_union hdisj]
      rw [Finset.prod_inv_distrib]
      field_simp [hBne]
    rw [hprod]
    simpa [suzukiLocalRatio, mul_assoc] using
      (mul_le_mul_of_nonneg_left hratio (suzukiVProduct_pos S zr).le)
  have hlogRatio : Real.log zr / Real.log yr = 3 / s := by
    exact caseII_log_ratio_of_power_identities
      (D := (D : ℝ)) (y := yr) (z := zr) hD hs (by simp [yr]) (by simp [zr])
  rw [hlogRatio] at hVratio
  have hmain := mul_le_mul_of_nonneg_right hVratio hF
  have h11 := mul_le_mul_of_nonneg_right hVratio hSigma11
  have hq := mul_le_mul_of_nonneg_right hVratio hQD
  have hendpoint :
      (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D y) ≤
        suzukiVProduct S zr * ((3 / s) * finiteSourceLayer 1 2 N 3) +
          caseIIRoundedTransportErr S H N (D : ℝ) yr zr
            d Δ σ C K B0 s := by
    unfold caseIIRoundedTransportErr
    calc
      (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D y) ≤
          B0 + suzukiVProduct S yr * finiteSourceLayer 1 2 N 3 +
            suzukiVProduct S yr * caseIIEndpointSigma11 K N (D : ℝ) σ +
            suzukiVProduct S yr *
              caseIIEndpointQD H N (D : ℝ) d Δ σ C K := by
        nlinarith [hcaseI]
      _ ≤ B0 +
          (suzukiVProduct S zr * (3 / s) *
            (1 + K / Real.log yr)) * finiteSourceLayer 1 2 N 3 +
          (suzukiVProduct S zr * (3 / s) *
            (1 + K / Real.log yr)) * caseIIEndpointSigma11 K N (D : ℝ) σ +
          (suzukiVProduct S zr * (3 / s) *
            (1 + K / Real.log yr)) *
              caseIIEndpointQD H N (D : ℝ) d Δ σ C K := by
        gcongr
      _ = suzukiVProduct S zr * ((3 / s) * finiteSourceLayer 1 2 N 3) +
          (B0 + suzukiVProduct S zr *
            ((3 / s) * (K / Real.log yr) * finiteSourceLayer 1 2 N 3 +
              (3 / s) * (1 + K / Real.log yr) *
                caseIIEndpointSigma11 K N (D : ℝ) σ +
              (3 / s) * (1 + K / Real.log yr) *
                caseIIEndpointQD H N (D : ℝ) d Δ σ C K)) := by ring
  have hfinal := caseII_total_le_concrete_finiteSourceLayer_add_rawBase_natCeil
    S hN hD hs hs3 (by linarith) hyz hyLower hyUpper hzceil hzr2 hlocal hendpoint
  simpa [yr, zr] using hfinal

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144CaseIIErrorTransportUniform
section

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 2000000 in
def CaseIIErrorEnvelopeTransport
    (S : BoundingSieve) (H : Section13HatLayers) (N D : ℕ) (d : ℝ) : Prop :=
  ∀ p ∈ sigmaOneCarrier
      (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / (3 : ℝ))⌉₊)
      D (sourceSigma (D : ℝ) d) 3,
    errorEnvelope H (N - 1) ((D ⌈/⌉ p : ℕ) : ℝ) d
        (recursiveCoordinate D p) ≤
      errorEnvelope H (N - 1) ((D ⌈/⌉ p : ℕ) : ℝ) d
        (inheritedCoordinate D p)

set_option maxHeartbeats 2000000 in
theorem caseII_cubic_carrier_quotient_scale
    (S : BoundingSieve) {D Dmin : ℕ} {d : ℝ}
    (hDmin : 2 ≤ Dmin) (hD : Dmin ^ 2 ≤ D) :
    CarrierQuotientThresholdGeometry
      (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / (3 : ℝ))⌉₊)
      D Dmin (sourceSigma (D : ℝ) d) 3 := by
  intro p hp
  have hp' := hp
  simp only [sigmaOneCarrier, Finset.mem_filter] at hp'
  have hpPrime : p.Prime := by
    exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp'.1).1
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by
    exact_mod_cast (show 1 ≤ D by nlinarith)
  have hrootOrder : (D : ℝ) ^ (1 / (3 : ℝ)) ≤
      (D : ℝ) ^ (1 / (2 : ℝ)) :=
    rpow_one_div_mono_of_le hD1 (by norm_num) (by norm_num)
  have hpRoot : (p : ℝ) < (D : ℝ) ^ (1 / (2 : ℝ)) :=
    hp'.2.2.trans_le hrootOrder
  have hsquareR : (p : ℝ) ^ (2 : ℕ) < (D : ℝ) := by
    have hiff := Real.lt_rpow_inv_iff_of_pos
      (x := (p : ℝ)) (y := (D : ℝ)) (z := (2 : ℝ))
      (by positivity) (by positivity) (by norm_num)
    norm_num [one_div] at hiff hpRoot ⊢
    exact hiff.mp hpRoot
  have hsquare : p ^ 2 < D := by exact_mod_cast hsquareR
  by_cases hminp : Dmin ≤ p
  · calc
      Dmin * p ≤ p * p := Nat.mul_le_mul_right p hminp
      _ = p ^ 2 := by ring
      _ ≤ D := Nat.le_of_lt hsquare
  · have hpmin : p < Dmin := Nat.lt_of_not_ge hminp
    calc
      Dmin * p ≤ Dmin * Dmin := Nat.mul_le_mul_left Dmin (Nat.le_of_lt hpmin)
      _ = Dmin ^ 2 := by ring
      _ ≤ D := hD

set_option maxHeartbeats 2000000 in
theorem eventually_caseII_errorEnvelope_transport_uniform_in_S
    (H : Section13HatLayers) {d : ℝ}
    (hH : Section13HatSourceContract H) (hd1 : 1 < d) :
    ∀ᶠ D : ℕ in atTop, ∀ (S : BoundingSieve) (N : ℕ) (s : ℝ),
      Odd N → 1 < s → s ≤ 3 →
      (∀ p ∈ sigmaOneCarrier
          (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / (3 : ℝ))⌉₊)
          D (sourceSigma (D : ℝ) d) 3,
        inheritedCoordinate D p ∈ KappaOneModel.parityDomain 2 (N - 1) ∧
        recursiveCoordinate D p ∈ KappaOneModel.parityDomain 2 (N - 1)) →
      CaseIIErrorEnvelopeTransport S H N D d := by
  obtain ⟨D146, hD146, h146⟩ :=
    eventually_claim14_6_full_internal_at_sourceSigma
      (H := H) (d := d) (Δ := (1 / 2 : ℝ)) hH hd1 (by norm_num) (by norm_num)
  let C : ℝ := (1 + 3 * d) * (4 : ℝ) ^ d
  let A : ℝ := max D146 (Real.exp (3 * C))
  obtain ⟨Dmin, hDminA⟩ := exists_nat_gt A
  have hA1 : 1 < A := hD146.trans_le (le_max_left _ _)
  have hDmin2 : 2 ≤ Dmin := by
    have : (1 : ℝ) < (Dmin : ℝ) := hA1.trans hDminA
    exact_mod_cast this
  filter_upwards
    [eventually_ge_atTop (Dmin ^ 2),
      eventually_recursiveCoordinate_le_quotient_sourceSigma_uniform hd1]
    with D hD hrecursiveUpper
  intro S N s _hN _hs1 _hs3 hdomains p hpCarrier
  have hpFull : p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D
      (sourceSigma (D : ℝ) d) 3 := by
    have hp := hpCarrier
    simp only [sigmaOneCarrier, suzukiSupportedBelow, Finset.mem_filter] at hp ⊢
    exact ⟨hp.1.1, hp.2.1, hp.2.2⟩
  have hpSupport : p ∈ S.prodPrimes.primeFactors :=
    (Finset.mem_filter.mp hpFull).1
  have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hpSupport
  have hp2 : 2 ≤ p := hpPrime.two_le
  have hp0 : 0 < p := hpPrime.pos
  have hscale := caseII_cubic_carrier_quotient_scale (d := d) S hDmin2 hD
  have hqThreshold : Dmin ≤ D ⌈/⌉ p :=
    ceilDiv_ge_threshold_of_scale hp0 (hscale p hpCarrier)
  have h2pD : 2 * p ≤ D :=
    (Nat.mul_le_mul_right p hDmin2).trans (hscale p hpCarrier)
  have hD146A : D146 ≤ A := le_max_left _ _
  have hD146min : D146 ≤ (Dmin : ℝ) :=
    hD146A.trans (le_of_lt hDminA)
  have hD146q : D146 ≤ ((D ⌈/⌉ p : ℕ) : ℝ) := by
    exact hD146min.trans (by exact_mod_cast hqThreshold)
  have hi : Claim14_6_MonotoneLambdaPremise H
      ((D ⌈/⌉ p : ℕ) : ℝ) d
      (sourceSigma ((D ⌈/⌉ p : ℕ) : ℝ) d) :=
    (h146 ((D ⌈/⌉ p : ℕ) : ℝ) hD146q).1
  have hq1 : 1 < ((D ⌈/⌉ p : ℕ) : ℝ) := by
    exact_mod_cast (show 1 < D ⌈/⌉ p by omega)
  have hExpA : Real.exp (3 * C) ≤ A := le_max_right _ _
  have hExpq : Real.exp (3 * C) ≤ ((D ⌈/⌉ p : ℕ) : ℝ) :=
    hExpA.trans ((le_of_lt hDminA).trans (by exact_mod_cast hqThreshold))
  have hlogLarge : 3 * C ≤ Real.log ((D ⌈/⌉ p : ℕ) : ℝ) :=
    (Real.le_log_iff_exp_le (by positivity)).2 hExpq
  have hlarge : (1 + 3 * d) * (4 : ℝ) ^ d ≤
      (1 / 3 : ℝ) * Real.log ((D ⌈/⌉ p : ℕ) : ℝ) := by
    dsimp [C] at hlogLarge ⊢
    nlinarith
  exact errorEnvelope_coordinate_transport_full hH.toSection13HatContract
    (zero_le_one.trans hd1.le) hq1 hlarge hi
    (hdomains p hpCarrier).1 (coordinate_bounds hp2 h2pD).1
    (hrecursiveUpper S 3 (by norm_num) p hpFull)

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144FiniteInductionBoundary
section

open scoped Classical BigOperators Interval
open Finset MeasureTheory Set

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1200000 in
theorem lemma14_4_base_one_natCeil
    {S : BoundingSieve} {D z : ℕ} {s K : ℝ}
    (hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊)
    (hD : 1 < (D : ℝ))
    (hdom : s ∈ suzukiParityDomainOne 2 1)
    (hs3 : s ≤ 3)
    (hroot2 : 2 ≤ (D : ℝ) ^ (1 / s))
    (hK : 0 ≤ K)
    (hlocal : HasDimensionOneLocalProductBound S K) :
    suzukiSourceV S 1 D z ≤ suzukiVProduct S (z : ℝ) *
        (finiteSourceLayer 1 2 1 s + 9 * K / (s * Real.log (D : ℝ))) := by
  have hs : 0 < s := by
    simp [suzukiParityDomainOne, KappaOneModel.parityDomain] at hdom
    linarith
  exact suzukiSourceV_one_le_V_natCeil_mul_fOne_add_localError
    hz hD hs hs3 hroot2 hK hlocal

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144CaseIIFinalBoundary
section

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne

def Lemma144CaseIISameCAt
    (S : BoundingSieve) (H : Section13HatLayers)
    (N D : ℕ) (d Δ C K s : ℝ) : Prop :=
  let z : ℕ := ⌈(D : ℝ) ^ (1 / s)⌉₊
  (∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % 2 = N % 2),
      suzukiSourceV S n D z) ≤
    suzukiVProduct S (z : ℝ) *
      (finiteSourceLayer 1 2 N s +
        C * Real.exp (Real.sqrt K) * errorEnvelope H N (D : ℝ) d s *
          (Real.log (D : ℝ)) ^ (-Δ))

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144CaseIIOddSuccessorSameC
section

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1200000 in
theorem caseII_sameC_of_relative_and_endpoint_gap
    {sourceSum V B₀ finiteLayer scale bracket : ℝ}
    (hB₀ : B₀ ≤ V * (scale * (1 - bracket)))
    (hrelative : sourceSum ≤ B₀ + V * (finiteLayer + scale * bracket)) :
    sourceSum ≤ V * (finiteLayer + scale) := by
  calc
    sourceSum ≤ B₀ + V * (finiteLayer + scale * bracket) := hrelative
    _ ≤ V * (scale * (1 - bracket)) +
          V * (finiteLayer + scale * bracket) := add_le_add_left hB₀ _
    _ = V * (finiteLayer + scale) := by ring

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144CaseIIEndpointGap
section

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1200000 in
noncomputable def caseIIOddClaim145Endpoint
    (S : BoundingSieve) (d : ℝ) (N D : ℕ) : ℝ :=
  suzukiActualT S N D
    ⌈(D : ℝ) ^ (1 / sourceSigma (D : ℝ) d)⌉₊

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144CaseIIBracketGapQuantitative
section

open scoped Classical BigOperators Interval
open Finset MeasureTheory Set

namespace MathlibNt.SieveTheory

open SwitchingPrinciple
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1200000 in
theorem claim145_endpoint_absorbed_by_caseII_gap
    {VD Vz expK Eσ Es L logD σ C C145 Δ gap : ℝ}
    (hVD : 0 ≤ VD) (hV : VD ≤ Vz)
    (hexp : 0 ≤ expK) (hEσ : 0 ≤ Eσ) (hE : Eσ ≤ Es)
    (hL : 0 ≤ L) (hlog : 0 < logD) (hσ : 0 < σ)
    (hΔ1 : Δ ≤ 1) (hC145 : 0 ≤ C145) (hC : 0 ≤ C)
    (hgap : 27 * (1 - Δ) / (32 * σ) ≤ gap)
    (hconstant : C145 ≤ 27 * C * (1 - Δ) * logD / 32) :
    C145 * (VD * (expK / (logD * σ)) * Eσ * L) ≤
      Vz * (C * expK * Es * L) * gap := by
  have hVz : 0 ≤ Vz := hVD.trans hV
  have hEs : 0 ≤ Es := hEσ.trans hE
  have hβ : 0 ≤ 1 - Δ := sub_nonneg.mpr hΔ1
  calc
    C145 * (VD * (expK / (logD * σ)) * Eσ * L) ≤
        C145 * (Vz * (expK / (logD * σ)) * Es * L) := by gcongr
    _ ≤ (27 * C * (1 - Δ) * logD / 32) *
        (Vz * (expK / (logD * σ)) * Es * L) := by gcongr
    _ = Vz * (C * expK * Es * L) *
        (27 * (1 - Δ) / (32 * σ)) := by
          field_simp [ne_of_gt hlog, ne_of_gt hσ]
    _ ≤ Vz * (C * expK * Es * L) * gap := by gcongr

set_option maxHeartbeats 1200000 in
theorem exists_claim145_gap_constant_threshold
    {C C145 Δ : ℝ} (hC : 0 < C) (hΔ1 : Δ < 1) :
    ∃ D0 : ℝ, 1 < D0 ∧ ∀ D : ℝ, D0 ≤ D →
      C145 ≤ 27 * C * (1 - Δ) * Real.log D / 32 := by
  let a : ℝ := 32 * C145 / (27 * C * (1 - Δ))
  let X : ℝ := max 1 a
  refine ⟨Real.exp X, Real.one_lt_exp_iff.mpr (zero_lt_one.trans_le (le_max_left _ _)), ?_⟩
  intro D hD
  have hDpos : 0 < D := (Real.exp_pos X).trans_le hD
  have hlog : X ≤ Real.log D := (Real.le_log_iff_exp_le hDpos).2 hD
  have ha : a ≤ Real.log D := (le_max_right 1 a).trans hlog
  have hcoef : 0 < 27 * C * (1 - Δ) := by positivity
  apply (le_div_iff₀ (show (0 : ℝ) < 32 by norm_num)).2
  have hmul : 32 * C145 ≤ Real.log D * (27 * C * (1 - Δ)) :=
    (div_le_iff₀ hcoef).mp (by simpa [a] using ha)
  nlinarith [hmul]

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144CaseIIRawRoundedFinal
section

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 3000000 in
theorem sourceParityIndices_eq_actualParityCarrier (n : ℕ) :
    sourceParityIndices n = suzukiActualParityCarrier n := by
  ext m
  simp [sourceParityIndices, suzukiActualParityCarrier]
  omega

set_option maxHeartbeats 3000000 in
theorem caseII_raw_inherited_gt_two
    {D p : ℕ} (hp : 2 ≤ p) (hD : 1 < D)
    (hupper : (p : ℝ) < (D : ℝ) ^ (1 / (3 : ℝ))) :
    2 < inheritedCoordinate D p := by
  have hpR : (0 : ℝ) < (p : ℝ) := by positivity
  have hDR : (0 : ℝ) < (D : ℝ) := by positivity
  have hlogp : 0 < Real.log (p : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < p by omega))
  have hloglt := Real.strictMonoOn_log (show (p : ℝ) ∈ Set.Ioi 0 by exact hpR)
    (show (D : ℝ) ^ (1 / (3 : ℝ)) ∈ Set.Ioi 0 by
      exact Real.rpow_pos_of_pos hDR _)
    hupper
  rw [Real.log_rpow hDR] at hloglt
  unfold inheritedCoordinate
  rw [lt_sub_iff_add_lt, lt_div_iff₀ hlogp]
  norm_num [one_div] at hloglt ⊢
  nlinarith

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144CaseIIBaseOneSameC
section

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1200000 in
theorem finiteSourceLayer_one_eq_lowStrip {s : ℝ} (hs3 : s ≤ 3) :
    finiteSourceLayer 1 2 1 s = (3 - s) / s := by
  simp [finiteSourceLayer, suzukiLayer, baseLower, dPowDensity,
    intervalIntegral.integral_const]
  norm_num at hs3 ⊢
  rw [min_eq_left hs3]
  rw [div_eq_mul_inv, mul_comm]

set_option maxHeartbeats 1200000 in
theorem section13Hat_plus_initial_lowStrip
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    {s : ℝ} (hs : 0 < s) (hs3 : s ≤ 3) :
    H.Tplus s = 1 / s ^ 2 := by
  have hi := hH.initial_plus s hs (by norm_num at hs3 ⊢; exact hs3)
  simp only [weightedHat, Section13HatLayers.T] at hi
  norm_num at hi
  apply (mul_left_cancel₀ (sq_pos_of_pos hs).ne')
  calc
    s ^ 2 * H.Tplus s = 1 := hi
    _ = s ^ 2 * (1 / s ^ 2) := by field_simp

set_option maxHeartbeats 1200000 in
theorem one_div_le_errorEnvelope_one_lowStrip
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    {D d s : ℝ} (hD : 1 < D) (hs : 0 < s) (hs3 : s ≤ 3) :
    1 / s ≤ errorEnvelope H 1 D d s := by
  have hlog : 0 < Real.log D := Real.log_pos hD
  have hbase : 1 ≤ 1 + s ^ d / Real.log D := by
    have hp : 0 ≤ s ^ d / Real.log D :=
      div_nonneg (Real.rpow_nonneg hs.le _) hlog.le
    linarith
  have hrpow : 1 ≤ (1 + s ^ d / Real.log D) ^ s := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hbase hs.le
  rw [errorEnvelope_odd (by decide : Odd 1),
    section13Hat_plus_initial_lowStrip hH hs hs3]
  calc
    1 / s = 1 * (1 / s) := by ring
    _ ≤ (1 + s ^ d / Real.log D) ^ s * (1 / s) :=
      mul_le_mul_of_nonneg_right hrpow (by positivity)
    _ = (1 + s ^ d / Real.log D) ^ s * s * (1 / s ^ 2) := by
      field_simp [hs.ne']

set_option maxHeartbeats 1200000 in
theorem suzukiVProduct_nonneg (S : BoundingSieve) (x : ℝ) :
    0 ≤ suzukiVProduct S x := by
  exact (suzukiVProduct_pos S x).le

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144CaseIIFinalProducer
section

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 3000000 in
def Lemma144CaseIIFinalSide (N : ℕ) (s : ℝ) : Prop :=
  Odd N ∧ s ≤ 3

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144MovingDomainFiniteInduction
section

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1200000 in
def Lemma144MovingDomainGlobalDepthAt
    (S : BoundingSieve) (H : Section13HatLayers)
    (C K d Δ : ℝ) (N Dmin : ℕ) : Prop :=
  ∀ D z : ℕ, Dmin ≤ D → 2 ≤ D → 2 ≤ z →
    ∀ x : ℝ, x ∈ KappaOneModel.parityDomain 2 N →
      x ≤ sourceSigma (D : ℝ) d →
      (D : ℝ) ^ (1 / x) = (z : ℝ) →
      suzukiActualT S N D z ≤
        suzukiVProduct S z *
          (finiteSourceLayer 1 2 N x +
            C * Real.exp (Real.sqrt K) *
              errorEnvelope H N (D : ℝ) d x *
                (Real.log (D : ℝ)) ^ (-Δ))

set_option maxHeartbeats 1200000 in
def Lemma144MovingDomainNatCeilAt
    (S : BoundingSieve) (H : Section13HatLayers)
    (C K d Δ : ℝ) (N Dmin : ℕ) : Prop :=
  ∀ D : ℕ, Dmin ≤ D → 2 ≤ D →
    ∀ x : ℝ, x ∈ KappaOneModel.parityDomain 2 N →
      x ≤ sourceSigma (D : ℝ) d →
      2 ≤ ⌈(D : ℝ) ^ (1 / x)⌉₊ →
      suzukiActualT S N D ⌈(D : ℝ) ^ (1 / x)⌉₊ ≤
        suzukiVProduct S (⌈(D : ℝ) ^ (1 / x)⌉₊ : ℝ) *
          (finiteSourceLayer 1 2 N x +
            C * Real.exp (Real.sqrt K) *
              errorEnvelope H N (D : ℝ) d x *
                (Real.log (D : ℝ)) ^ (-Δ))

set_option maxHeartbeats 1200000 in
theorem lemma144MovingDomainGlobalDepthAt_of_natCeil
    (S : BoundingSieve) (H : Section13HatLayers)
    (C K d Δ : ℝ) (N Dmin : ℕ)
    (hceil : Lemma144MovingDomainNatCeilAt S H C K d Δ N Dmin) :
    Lemma144MovingDomainGlobalDepthAt S H C K d Δ N Dmin := by
  intro D z hDmin hD2 hz2 x hx hxSigma hpower
  have hceilz : ⌈(D : ℝ) ^ (1 / x)⌉₊ = z := by
    rw [hpower]
    exact Nat.ceil_natCast z
  have hc := hceil D hDmin hD2 x hx hxSigma
  rw [hceilz] at hc
  exact hc hz2

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144CaseIMovingSuccessor
section

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 3000000 in
theorem pointwiseInductionContract_of_movingDomainIH
    (S : BoundingSieve) (H : Section13HatLayers)
    (C K d Δ : ℝ) (N D Dmin : ℕ) (σ τ : ℝ)
    (hDmin : 2 ≤ Dmin)
    (hprime : ∀ p ∈ suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / τ)⌉₊, p.Prime)
    (hscale : CarrierQuotientThresholdGeometry
      (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / τ)⌉₊) D Dmin σ τ)
    (hinherited : ∀ p ∈ sigmaOneCarrier
      (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / τ)⌉₊) D σ τ,
      inheritedCoordinate D p ∈ KappaOneModel.parityDomain 2 (N - 1))
    (hV : ∀ p ∈ sigmaOneCarrier
      (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / τ)⌉₊) D σ τ,
      0 ≤ suzukiVProduct S p)
    (hC : 0 ≤ C)
    (hSource : ∀ p ∈ sigmaOneCarrier
      (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / τ)⌉₊) D σ τ,
      finiteSourceLayer 1 2 (N - 1) (recursiveCoordinate D p) ≤
        finiteSourceLayer 1 2 (N - 1) (inheritedCoordinate D p))
    (hError : ∀ p ∈ sigmaOneCarrier
      (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / τ)⌉₊) D σ τ,
      errorEnvelope H (N - 1) (D ⌈/⌉ p : ℕ) d (recursiveCoordinate D p) ≤
        errorEnvelope H (N - 1) (D ⌈/⌉ p : ℕ) d (inheritedCoordinate D p))
    (hrecursiveSigma : ∀ p ∈ sigmaOneCarrier
      (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / τ)⌉₊) D σ τ,
      recursiveCoordinate D p ≤ sourceSigma ((D ⌈/⌉ p : ℕ) : ℝ) d)
    (hIH : Lemma144MovingDomainGlobalDepthAt S H C K d Δ (N - 1) Dmin) :
    PointwiseInductionContract
      (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / τ)⌉₊) (suzukiActualT S)
      (fun p => suzukiVProduct S p)
      (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
      2 C K Δ N D σ τ := by
  have hnatural : NaturalCeilPointwiseInductionContract
      (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / τ)⌉₊) (suzukiActualT S)
      (fun p => suzukiVProduct S p)
      (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
      2 C K Δ N D σ τ := by
    intro p hpCarrier
    have hpSupport : p ∈ suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / τ)⌉₊ :=
      (Finset.mem_filter.mp hpCarrier).1
    have hpPrime : p.Prime := hprime p hpSupport
    have hp2 : 2 ≤ p := hpPrime.two_le
    have hp0 : 0 < p := hpPrime.pos
    have hqThreshold : Dmin ≤ D ⌈/⌉ p :=
      ceilDiv_ge_threshold_of_scale hp0 (hscale p hpCarrier)
    have hq2 : 2 ≤ D ⌈/⌉ p := hDmin.trans hqThreshold
    have h2pD : 2 * p ≤ D :=
      (Nat.mul_le_mul_right p hDmin).trans (hscale p hpCarrier)
    have hrecursive : recursiveCoordinate D p ∈
        KappaOneModel.parityDomain 2 (N - 1) :=
      parityDomain_mono (hinherited p hpCarrier)
        (coordinate_bounds hp2 h2pD).1
    exact hIH (D ⌈/⌉ p) p hqThreshold hq2 hp2
      (recursiveCoordinate D p) hrecursive (hrecursiveSigma p hpCarrier)
      (recursiveCoordinate_power_identity hp2 hq2)
  have hlog : ∀ p ∈ sigmaOneCarrier
      (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / τ)⌉₊) D σ τ,
      0 ≤ Real.log ((D ⌈/⌉ p : ℕ) : ℝ) := by
    intro p hpCarrier
    have hpSupport := (Finset.mem_filter.mp hpCarrier).1
    have hp0 : 0 < p := (hprime p hpSupport).pos
    have hqThreshold := ceilDiv_ge_threshold_of_scale hp0 (hscale p hpCarrier)
    have hq2 : 2 ≤ D ⌈/⌉ p := hDmin.trans hqThreshold
    exact (Real.log_pos (by exact_mod_cast (show 1 < D ⌈/⌉ p by omega))).le
  exact naturalCeilContract_to_sourceCoordinate
    (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / τ)⌉₊) (suzukiActualT S)
    (fun p => suzukiVProduct S p)
    (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
    2 C K Δ N D σ τ hV hC hlog hSource hError hnatural

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiCaseIEndpointBudgetCore
section

namespace MathlibNt.SieveTheory

open SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144KappaOne

theorem caseI_claim145Scale_le_transported_remainderUnit
    (S : BoundingSieve) (H : Section13HatLayers)
    {N D : ℕ} {C CB K d Δ s : ℝ}
    (hH : Section13HatSourceContract H) (hD3 : 3 ≤ D)
    (hC : 0 < C) (hCB : 0 ≤ CB) (hs : 1 ≤ s)
    (hsσ : s ≤ sourceSigma (D : ℝ) d)
    (htransport : errorEnvelope H N (D : ℝ) d (sourceSigma (D : ℝ) d) ≤
      errorEnvelope H N (D : ℝ) d s) :
    CB * claim14_5Scale S H N (D : ℝ) d Δ
        (sourceSigma (D : ℝ) d) K (sourceSigma (D : ℝ) d) ≤
      (CB / C) * caseI1423RemainderUnit
        (sigma12InheritedBudget S H N D ⌈(D : ℝ) ^ (1 / s)⌉₊ C K d Δ s)
        (D : ℝ) (sourceSigma (D : ℝ) d) := by
  have hD : 1 < (D : ℝ) := by exact_mod_cast (show 1 < D by omega)
  have hlog := Real.log_pos hD
  have hll : 0 < Real.log (Real.log (D : ℝ)) := by
    apply Real.log_pos
    apply (Real.lt_log_iff_exp_lt (zero_lt_one.trans hD)).2
    exact (show Real.exp 1 < 3 by linarith [Real.exp_one_lt_d9]).trans_le
      (by exact_mod_cast hD3)
  have hσ : 0 < sourceSigma (D : ℝ) d := zero_lt_one.trans_le (hs.trans hsσ)
  have hzD : (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) ≤ (D : ℝ) := by
    have hroot : (D : ℝ) ^ (1 / s) ≤ (D : ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hD.le
          ((div_le_one (zero_lt_one.trans_le hs)).2 hs)
    exact_mod_cast (Nat.ceil_le.mpr hroot)
  have hsource := caseISigmaZeroDirectRemainder_le_sourceOrder S H
    (N := N) (C := C) (C145 := CB) (K := K) (Δ := Δ)
    hD hll (by linarith [Real.log_le_sub_one_of_pos hlog]) hzD hσ hC hCB
    (errorEnvelope_nonneg H N hD hσ.le (hH.positive _ _ hσ).le)
  have hbudget :
      sigma12InheritedBudget S H N D ⌈(D : ℝ) ^ (1 / s)⌉₊ C K d Δ
          (sourceSigma (D : ℝ) d) ≤
        sigma12InheritedBudget S H N D ⌈(D : ℝ) ^ (1 / s)⌉₊ C K d Δ s := by
    unfold sigma12InheritedBudget
    have hV := suzukiVProduct_pos S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ)
    exact mul_le_mul_of_nonneg_left htransport (by positivity)
  have hcoef : 0 ≤ caseISourceOrderCoefficient (CB / C) (D : ℝ) d := by
    unfold caseISourceOrderCoefficient
    exact div_nonneg (div_nonneg hCB hC.le) (mul_nonneg hll.le hσ.le)
  exact hsource.trans (by
    convert mul_le_mul_of_nonneg_left hbudget hcoef using 1
    simp only [caseISourceOrderCoefficient, caseI1423RemainderUnit]
    ring)

theorem caseI_three_remainders_le_gap
    {x₀ x₁ x₂ a₀ a₁ a₂ B D d ρ : ℝ} (hB : 0 ≤ B)
    (h₀ : x₀ ≤ a₀ * caseI1423RemainderUnit B D (sourceSigma D d))
    (h₁ : x₁ ≤ a₁ * caseI1423RemainderUnit B D (sourceSigma D d))
    (h₂ : x₂ ≤ a₂ * caseI1423RemainderUnit B D (sourceSigma D d))
    (hgap : caseISourceOrderCoefficient (a₀ + a₁ + a₂) D d ≤ 1 - ρ) :
    x₀ + x₁ + x₂ ≤ (1 - ρ) * B := by
  calc
    x₀ + x₁ + x₂ ≤ (a₀ + a₁ + a₂) *
        caseI1423RemainderUnit B D (sourceSigma D d) := by linarith
    _ = caseISourceOrderCoefficient (a₀ + a₁ + a₂) D d * B := by
      unfold caseI1423RemainderUnit caseISourceOrderCoefficient
      ring
    _ ≤ (1 - ρ) * B := mul_le_mul_of_nonneg_right hgap hB

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144CaseISourceLargeLogPointwiseProducer
section

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 3000000 in
private theorem endpoint_sigma11_bound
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
  exact MathlibNt.SieveTheory.caseI1423_endpoint_sigma11_bound
    S H C K d Δ L R N D s hC hD hlog hll hσ0 hL hR hE0 htransport hscalarMul hpowe

set_option maxHeartbeats 3000000 in
private lemma endpoint_sigma12_final_algebra_pointwise
    (q V K R σ logσ E0 logLog logD : ℝ)
    (hR : 0 ≤ R) (hσ : 0 < σ) (hE0 : 0 ≤ E0)
    (hV : 0 ≤ V) (hLogLog : 0 ≤ logLog)
    (hfront : V * q ≤ V * 2 * R * σ * logσ * E0)
    (hscalar : K ^ 2 * σ ^ 3 * logσ * logLog ≤ logD) :
    q * σ * V * 6 * K ^ 2 * logLog ≤
      R * E0 * V * logD * 12 / σ := by
  exact MathlibNt.SieveTheory.caseI1423_endpoint_sigma12_final_algebra
    q V K R σ logσ E0 logLog logD hR hσ hE0 hV hLogLog hfront hscalar

set_option maxHeartbeats 3000000 in
theorem caseI1423EndpointSourceBounds_sharp_of_source
    (S : BoundingSieve) (H : Section13HatLayers) (C K d Δ L R : ℝ)
    (hH : Section13HatSourceContract H) (hC : 0 < C)
    (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (_hd : 7 / (1 - Δ) < d)
    (hL : 1 ≤ L)
    (hfinite : ∀ (N : ℕ) (s : ℝ), 2 ≤ N → 2 ≤ s →
      s - 1 ∈ KappaOneModel.parityDomain 2 (N - 1) →
      finiteSourceLayer 1 2 (N - 1) (s - 1) ≤
        L * ((s - 1) * H.T (ErrorSign.ofDepth N).opposite (s - 1)))
    (hR : 1 ≤ R)
    (hratio : ∀ (sign : ErrorSign) (s σ : ℝ), 2 ≤ s → s ≤ σ →
      proposition131iiiReverseRatio H sign s ≤
        R * (σ * Real.log (Real.exp 1 * σ))) :
    ∀ (D N : ℕ) (s : ℝ), 3 ≤ D →
      K ^ 2 * sourceSigma (D : ℝ) d ^ 3 *
          Real.log (Real.exp 1 * sourceSigma (D : ℝ) d) *
          Real.log (Real.log (D : ℝ)) /
          (Real.log (D : ℝ)) ^ (1 - Δ) ≤ 1 →
      2 ≤ N → 2 ≤ s →
      s - 1 ∈ KappaOneModel.parityDomain 2 (N - 1) →
      s ≤ sourceSigma (D : ℝ) d →
      let σ := sourceSigma (D : ℝ) d
      let z := ⌈(D : ℝ) ^ (1 / s)⌉₊
      let B := sigma12InheritedBudget S H N D z C K d Δ s
      caseI1423Sigma11Endpoint S N D z K s σ ≤
          (6 * L * R / (C * Real.exp (Real.sqrt K))) *
            caseI1423RemainderUnit B (D : ℝ) σ ∧
        caseI1423Sigma12Endpoint S H N D z C K d Δ s σ ≤
          (12 * R) * caseI1423RemainderUnit B (D : ℝ) σ := by
  let E : ℝ := Real.exp (Real.sqrt K)
  let A11 : ℝ := 6 * L * R / (C * E)
  let A12 : ℝ := 12 * R
  have hE : 0 < E := Real.exp_pos _
  intro D N s hD3 hscalar hN hs hdom
  have hs0 : 0 < s := by linarith
  have hsm0 : 0 < s - 1 := by linarith
  have hdelta : (s / (s - 1)) ^ Δ ≤ 2 := by
    have hb : s / (s - 1) ≤ 2 := by
      apply (div_le_iff₀ hsm0).2
      linarith
    have hb1 : 1 ≤ s / (s - 1) := by
      apply (le_div_iff₀ hsm0).2
      linarith
    calc
      (s / (s - 1)) ^ Δ ≤ (2 : ℝ) ^ Δ :=
        Real.rpow_le_rpow (zero_le_one.trans hb1) hb hΔ0.le
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hΔ1.le
      _ = 2 := by norm_num
  intro hsσ
  dsimp only
  let σ := sourceSigma (D : ℝ) d
  let z := ⌈(D : ℝ) ^ (1 / s)⌉₊
  let T := H.T (ErrorSign.ofDepth N) s
  let E0 := errorEnvelope H N (D : ℝ) d s
  have hD : 1 < (D : ℝ) := by exact_mod_cast (show 1 < D by omega)
  have hlog : 0 < Real.log (D : ℝ) := Real.log_pos hD
  have hll : 0 < Real.log (Real.log (D : ℝ)) := by
    apply Real.log_pos
    have : Real.exp 1 < (D : ℝ) := by
      calc Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
           _ ≤ (D : ℝ) := by exact_mod_cast (show 3 ≤ D by omega)
    exact (Real.lt_log_iff_exp_lt (by positivity : 0 < (D : ℝ))).2 this
  have hσ2 : 2 ≤ σ := hs.trans hsσ
  have hσ0 : 0 < σ := by linarith
  have hlogσ : 0 < Real.log (Real.exp 1 * σ) := by
    rw [Real.log_mul (Real.exp_ne_zero 1) (ne_of_gt hσ0), Real.log_exp]
    have := Real.log_nonneg (by linarith : 1 ≤ σ)
    linarith
  have hE0 : 0 ≤ E0 := by
    dsimp [E0]
    exact errorEnvelope_nonneg H N hD hs0.le
      (hH.positive (ErrorSign.ofDepth N) s hs0).le
  have hrev := hratio (ErrorSign.ofDepth N) s σ hs hsσ
  have hfin := hfinite N s hN hs hdom
  have htransport : finiteSourceLayer 1 2 (N - 1) (s - 1) ≤
      L * R * (σ * Real.log (Real.exp 1 * σ)) * E0 := by
    have hTpos := hH.positive (ErrorSign.ofDepth N) s hs0
    have hquot := (div_le_iff₀ hTpos).mp hrev
    have hpert : s * T ≤ E0 := by
      dsimp [T, E0, errorEnvelope, Section13HatLayers.kappaHat]
      norm_num [Real.rpow_one]
      have hbase : 1 ≤ 1 + s ^ d / Real.log (D : ℝ) := by
        have : 0 ≤ s ^ d / Real.log (D : ℝ) := div_nonneg (Real.rpow_nonneg hs0.le _) hlog.le
        linarith
      have hp := Real.one_le_rpow hbase hs0.le
      have hsp := mul_le_mul_of_nonneg_right hp (mul_nonneg hs0.le hTpos.le)
      simpa [E0, errorEnvelope, Section13HatLayers.kappaHat,
        Real.rpow_one, mul_assoc] using hsp
    calc
      finiteSourceLayer 1 2 (N - 1) (s - 1) ≤
          L * ((s - 1) * H.T (ErrorSign.ofDepth N).opposite (s - 1)) := hfin
      _ ≤ L * (s * H.T (ErrorSign.ofDepth N).opposite (s - 1)) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith [hL])
        exact mul_le_mul_of_nonneg_right (by linarith)
          (hH.positive _ _ hsm0).le
      _ ≤ L * ((R * (σ * Real.log (Real.exp 1 * σ))) * (s * T)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        dsimp [T, proposition131iiiReverseRatio] at hquot ⊢
        nlinarith [hquot, hTpos.le]
      _ ≤ L * ((R * (σ * Real.log (Real.exp 1 * σ))) * E0) := by gcongr
      _ = L * R * (σ * Real.log (Real.exp 1 * σ)) * E0 := by ring
  have hq : qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ s ≤
      2 * R * (σ * Real.log (Real.exp 1 * σ)) * E0 := by
    have hfixed := caseISigma12_qD_le_fixedFactor_mul_errorEnvelope
      hH.toSection13HatContract N (D := (D : ℝ)) (d := d) (Δ := Δ) (s := s) hD hs
    apply hfixed.trans
    dsimp [caseISigma12QDFixedFactor]
    dsimp [caseISigma12QDFixedFactor, proposition131iiiReverseRatio] at hrev
    have hratio0 : 0 ≤ H.T (ErrorSign.ofDepth N).opposite (s - 1) /
        H.T (ErrorSign.ofDepth N) s := by
      exact div_nonneg (hH.positive _ _ hsm0).le (hH.positive _ _ hs0).le
    have hfac : (s / (s - 1)) ^ Δ *
        (H.T (ErrorSign.ofDepth N).opposite (s - 1) /
          H.T (ErrorSign.ofDepth N) s) ≤
        2 * (R * (σ * Real.log (Real.exp 1 * σ))) := by
      exact mul_le_mul hdelta hrev hratio0 (by positivity)
    exact mul_le_mul_of_nonneg_right (by simpa [mul_assoc] using hfac) hE0
  have hlog1 : 1 ≤ Real.log (D : ℝ) := by
    have he : Real.exp 1 < (D : ℝ) := by
      calc Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
           _ ≤ (D : ℝ) := by exact_mod_cast (show 3 ≤ D by omega)
    exact ((Real.lt_log_iff_exp_lt (by positivity : 0 < (D : ℝ))).2 he).le
  have hpowden : (Real.log (D : ℝ)) ^ (1 - Δ) ≤ Real.log (D : ℝ) := by
    calc
      (Real.log (D : ℝ)) ^ (1 - Δ) ≤ (Real.log (D : ℝ)) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
      _ = Real.log (D : ℝ) := by norm_num
  have hpowe : (Real.log (D : ℝ)) ^ (-Δ) * Real.log (D : ℝ) =
      (Real.log (D : ℝ)) ^ (1 - Δ) := by
    calc
      (Real.log (D : ℝ)) ^ (-Δ) * Real.log (D : ℝ) =
          (Real.log (D : ℝ)) ^ (-Δ) * (Real.log (D : ℝ)) ^ (1 : ℝ) := by norm_num
      _ = (Real.log (D : ℝ)) ^ (-Δ + 1) := (Real.rpow_add hlog _ _).symm
      _ = (Real.log (D : ℝ)) ^ (1 - Δ) := by ring_nf
  have hscalarMul : K ^ 2 * σ ^ 3 * Real.log (Real.exp 1 * σ) *
      Real.log (Real.log (D : ℝ)) ≤ (Real.log (D : ℝ)) ^ (1 - Δ) := by
    exact (div_le_one (by positivity)).mp (by simpa [σ] using hscalar)
  constructor
  · exact endpoint_sigma11_bound S H C K d Δ L R N D s hC
      (by linarith : 0 < (D : ℝ)) hlog hll hσ0
      (by linarith [hL]) (by linarith [hR]) (by simpa [E0] using hE0)
      (by simpa [σ, E0] using htransport)
      (by simpa [σ] using hscalarMul) hpowe
  · unfold caseI1423Sigma12Endpoint caseI1423RemainderUnit sigma12InheritedBudget
    rw [log_rpow_one_div_sourceSigma (D := (D : ℝ)) (d := d) (by positivity)]
    dsimp [σ, z, A12, E, E0] at hq ⊢
    have hfront := mul_le_mul_of_nonneg_left hq
      (mul_nonneg (mul_nonneg (mul_nonneg hC.le hE.le)
        (suzukiVProduct_pos S (z : ℝ)).le)
        (Real.rpow_nonneg hlog.le (-Δ)))
    have hscalar12Mul : K ^ 2 * σ ^ 3 * Real.log (Real.exp 1 * σ) *
        Real.log (Real.log (D : ℝ)) ≤ Real.log (D : ℝ) :=
      hscalarMul.trans hpowden
    field_simp [ne_of_gt hlog, ne_of_gt hll, ne_of_gt hσ0] at hfront ⊢
    exact endpoint_sigma12_final_algebra_pointwise
      (qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ s)
      (suzukiVProduct S (z : ℝ)) K R σ
      (Real.log (Real.exp 1 * σ)) E0 (Real.log (Real.log (D : ℝ)))
      (Real.log (D : ℝ)) (by linarith [hR] : 0 ≤ R) hσ0 hE0
      (suzukiVProduct_pos S (z : ℝ)).le hll.le
      (by simpa [mul_comm] using hfront) hscalar12Mul

set_option maxHeartbeats 3000000 in
private theorem caseI_inheritedCoordinate_gt_pointwise
    {D p : ℕ} {s : ℝ}
    (hp : 2 ≤ p) (hD : 1 < D) (hs : 0 < s)
    (hupper : (p : ℝ) < (D : ℝ) ^ (1 / s)) :
    s - 1 < inheritedCoordinate D p := by
  exact MathlibNt.SieveTheory.caseI_inheritedCoordinate_gt hp hD hs hupper

set_option maxHeartbeats 3000000 in
theorem exists_lemma14_4_caseI_final_producer_sourceLargeLog_pointwise_uniform_in_S
    (H : Section13HatLayers) {d Δ Θ : ℝ}
    (hH : Section13HatSourceContract H)
    (hsrc : SuzukiClaim145SourceParameters d Δ Θ) :
    ∃ C1min CB : ℝ, 1 ≤ C1min ∧ 0 < CB ∧
      ∀ (S : BoundingSieve) (C1 C K : ℝ) (M D : ℕ) (s : ℝ),
        C1min ≤ C1 → max 3 CB ≤ C → 2 ≤ K →
        HasDimensionOneLocalProductBound S K →
        2 ≤ M →
        s ∈ KappaOneModel.parityDomain 2 M →
        s - 1 ∈ KappaOneModel.parityDomain 2 (M - 1) →
        2 ≤ s → 2 + (ErrorSign.ofDepth M).epsilon ≤ s →
        C1 * K ^ Θ < Real.log (D : ℝ) →
        s ≤ sourceSigma (D : ℝ) d →
        H.betaHat + (ErrorSign.ofDepth M).epsilon < s →
        Lemma144MovingDomainGlobalDepthAt S H C K d Δ (M - 1) 2 →
        suzukiActualT S M D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
          suzukiVProduct S ⌈(D : ℝ) ^ (1 / s)⌉₊ *
            finiteSourceLayer 1 2 M s +
          sigma12InheritedBudget S H M D
            ⌈(D : ℝ) ^ (1 / s)⌉₊ C K d Δ s := by
  have hd1 : 1 < d := by
    have hden : 0 < 1 - Δ := sub_pos.mpr hsrc.hDelta_lt
    have hdenlt : 1 - Δ < 1 := by linarith [hsrc.hDelta_pos]
    have hseven : 7 < 7 / (1 - Δ) := by
      apply (lt_div_iff₀ hden).2
      nlinarith
    linarith [hsrc.h14_1]
  obtain ⟨L, hL, hfinite⟩ :=
    finiteSourceLayer_pred_le_uniform_oppositeHat
      (lemma132_finiteLayerHatUniform_slack hH)
  obtain ⟨R, hR, hratio⟩ :=
    proposition131iii_uniform_reverse_adjacent_ratio_of_source hH
  let Amax : ℝ := 1 + 2 * L * R + 12 * R
  have hAmax : 0 ≤ Amax := by dsimp [Amax]; positivity
  obtain ⟨C1coef, hC1coef, hcoef⟩ :=
    exists_caseISourceOrderCoefficient_sourceLargeLog_uniform
      hAmax hsrc.hDelta_pos hsrc.hDelta_lt hsrc.h14_1 hsrc.hTheta_pos
  obtain ⟨C1scalar, hC1scalar, hscalar⟩ :=
    exists_caseI1423_sourceScalar_sourceLargeLog_uniform_of_source hsrc
  obtain ⟨C1B, CB, hC1B, hCB, hcaseB⟩ :=
    claim145_caseB_sigmaZero_uniform_strict_in_S H hsrc.hDelta_pos
      hsrc.hDelta_lt hsrc.h14_1 hsrc.one_le_theta hH
  obtain ⟨D12, hD12pos, h12⟩ :=
    exists_sigmaTwelve_internal_contraction_binderUniform_in_S
      (H := H) hH hd1 hsrc.hDelta_pos hsrc.hDelta_lt
  obtain ⟨D146, hD146pos, h146⟩ :=
    eventually_claim14_6_full_internal_at_sourceSigma
      hH hd1 hsrc.hDelta_pos hsrc.hDelta_lt
  obtain ⟨Dg, hDgpos, hg⟩ := exists_caseI_preThreshold_geometry_packet d hd1
  obtain ⟨Drec, hrec⟩ := eventually_atTop.1
    (eventually_recursiveCoordinate_le_quotient_sourceSigma_uniform hd1)
  obtain ⟨Derr, herr⟩ := eventually_atTop.1
    (eventually_caseI_errorEnvelope_transport_uniform_in_S
      H hH hd1 hsrc.hDelta_pos hsrc.hDelta_lt)
  obtain ⟨Dpkt, hpkt⟩ := eventually_atTop.1
    (eventually_caseI_strict_pointwise_packet_uniform_in_S H hH hd1 hsrc.hDelta_pos
      (show 2 ≤ (2 : ℕ) by norm_num))
  let Dcut : ℝ := max 4 (max D12 (max D146 (max Dg
    (max (Drec : ℝ) (max (Derr : ℝ) (Dpkt : ℝ))))))
  have hDcut : 0 < Dcut := (by norm_num : (0 : ℝ) < 4).trans_le (le_max_left _ _)
  obtain ⟨C1cut, hC1cut, hcut⟩ :=
    exists_sourceLargeLog_fixedThreshold_of_source hsrc Dcut hDcut
  let C1min : ℝ := max 1 (max C1coef (max C1scalar (max C1B C1cut)))
  have hC1min : 1 ≤ C1min := le_max_left _ _
  refine ⟨C1min, CB, hC1min, hCB, ?_⟩
  intro S C1 C K M D s hC1 hCcommon hK hlocal hM hsdom hspred hs hsLower
    hlarge hsσ hthreshold hglobal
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
  obtain ⟨hD4real, hD12, hD146, hDg, hDrecReal, hDerrReal, hDpktReal⟩ :
      (4 : ℝ) ≤ D ∧ D12 ≤ D ∧ D146 ≤ D ∧ Dg ≤ D ∧
        (Drec : ℝ) ≤ D ∧ (Derr : ℝ) ≤ D ∧ (Dpkt : ℝ) ≤ D := by
    simpa only [Dcut, max_le_iff] using hDcutD.le
  have hD4 : 4 ≤ D := by exact_mod_cast hD4real
  have hD3 : 3 ≤ D := by omega
  have hD2 : 2 ≤ D := by omega
  have hDrec : Drec ≤ D := by exact_mod_cast hDrecReal
  have hDerr : Derr ≤ D := by exact_mod_cast hDerrReal
  have hDpkt : Dpkt ≤ D := by exact_mod_cast hDpktReal
  have g := hg D M hDg s hs hsσ
  have hrecursiveD := hrec D hDrec S
  have hinheritedForError : ∀ p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D
      (sourceSigma (D : ℝ) d) s,
      inheritedCoordinate D p ∈ KappaOneModel.parityDomain 2 (M - 1) := by
    intro p hp
    have hp' := hp
    simp only [sigmaOneCarrier, Finset.mem_filter] at hp'
    apply parityDomain_mono hspred
    exact (caseI_inheritedCoordinate_gt_pointwise
      (Nat.prime_of_mem_primeFactors hp'.1).two_le (by omega)
      (by linarith) hp'.2.2).le
  have herrorD := herr D hDerr S
  have herror := herrorD M s hs hinheritedForError (hrecursiveD s hs)
  obtain ⟨hprime, hscale, hinherited, hsource, herror', hceil, hT, h1413⟩ :=
    hpkt D hDpkt S M s hM hspred hs herror
  let σ : ℝ := sourceSigma (D : ℝ) d
  let z : ℕ := ⌈(D : ℝ) ^ (1 / s)⌉₊
  have hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊ := rfl
  have hDreal : 1 < (D : ℝ) := by exact_mod_cast (show 1 < D by omega)
  have hprimeZ : ∀ p ∈ suzukiSupportedBelow S z, p.Prime := by
    intro p hp; exact hprime p (Finset.mem_filter.mp hp).1
  have toFull : ∀ p, p ∈ sigmaOneCarrier (suzukiSupportedBelow S z) D σ s →
      p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D σ s := by
    intro p hp
    simpa only [sigmaOneCarrier, suzukiSupportedBelow, Finset.mem_filter] using
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1,
        (Finset.mem_filter.mp hp).2⟩
  have hscaleZ : CarrierQuotientThresholdGeometry
      (suzukiSupportedBelow S z) D 2 σ s := by
    intro p hp; exact hscale p (toFull p hp)
  have hinheritedZ : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S z) D σ s,
      inheritedCoordinate D p ∈ KappaOneModel.parityDomain 2 (M - 1) := by
    intro p hp; exact hinherited p (toFull p hp)
  have hsourceZ : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S z) D σ s,
      finiteSourceLayer 1 2 (M - 1) (recursiveCoordinate D p) ≤
        finiteSourceLayer 1 2 (M - 1) (inheritedCoordinate D p) := by
    intro p hp; exact hsource p (toFull p hp)
  have herrorZ : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S z) D σ s,
      errorEnvelope H (M - 1) (D ⌈/⌉ p : ℕ) d (recursiveCoordinate D p) ≤
        errorEnvelope H (M - 1) (D ⌈/⌉ p : ℕ) d (inheritedCoordinate D p) := by
    intro p hp; exact herror' p (toFull p hp)
  have hrecursiveZ : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S z) D σ s,
      recursiveCoordinate D p ≤ sourceSigma ((D ⌈/⌉ p : ℕ) : ℝ) d := by
    intro p hp; exact hrecursiveD s hs p (toFull p hp)
  have hpoint : PointwiseInductionContract
      (suzukiSupportedBelow S z) (suzukiActualT S)
      (fun p => suzukiVProduct S p)
      (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
      2 C K Δ M D σ s :=
    pointwiseInductionContract_of_movingDomainIH S H C K d Δ M D 2 σ s
      (by norm_num) hprimeZ hscaleZ hinheritedZ
      (by intro p _; exact (suzukiVProduct_pos S p).le) hCpos.le hsourceZ herrorZ
      hrecursiveZ hglobal
  have h10 := equation14_10_finset_assembly
    (suzukiSupportedBelow S z) S.nu (fun p => suzukiVProduct S p)
    (suzukiActualT S) (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
    (suzukiVProduct S z) 2 C K Δ M D σ s
    (ne_of_gt (suzukiVProduct_pos S z))
    (by intro p hp; have hpS := (Finset.mem_filter.mp hp).1
        exact (S.nu_pos_of_prime p (hprimeZ p hpS)
          ((Nat.mem_primeFactors.mp (Finset.mem_filter.mp hpS).1).2.1)).le) hpoint
  have h149 : suzukiActualT S M D z =
      suzukiSigmaZero S M D z ((D : ℝ) ^ (1 / σ)) +
        suzukiSigmaOne S M D z ((D : ℝ) ^ (1 / σ)) ((D : ℝ) ^ (1 / s)) +
          suzukiSigmaTwo S M D z ((D : ℝ) ^ (1 / s)) := by
    by_cases hOddM : Odd M
    · have hs3 : 3 ≤ s := by
        norm_num [ErrorSign.ofDepth, hOddM, ErrorSign.epsilon] at hsLower
        exact hsLower
      exact suzuki_equation14_9_natCeil S hM (by omega) hs3 hz g.hpowerOrder
    · exact suzuki_equation14_9_strict S hM
        (by intro hodd; exact (hOddM hodd).elim) g.hpowerOrder
  have h11raw := caseI_sigmaEleven_le_finiteSourceLayer_add_endpoint
    (S := S) (β := (2 : ℝ)) (s := s) (τ := s) (σ := σ)
    (K := K) (N := M) (D := D) (z := z)
    (by norm_num) hsdom hspred le_rfl hsσ hDreal g.hpowerS g.hpowerS
      g.hpowerSigma g.hpowerOrder le_rfl hz hK hlocal
  have h11 : sigmaEleven (suzukiSupportedBelow S z) S.nu
      (fun p => suzukiVProduct S p) (suzukiVProduct S z) 2 M D σ s ≤
      suzukiVProduct S z * finiteSourceLayer 1 2 M s +
        caseI1423Sigma11Endpoint S M D z K s σ := by
    simpa [caseI1423Sigma11Endpoint, div_self (ne_of_gt (by linarith : 0 < s))] using h11raw
  obtain ⟨q12, hq12, _h12raw, h12q⟩ :=
    h12 S C K hK hlocal hCpos.le D M s z hD12 (by linarith) hsLower
      g.hsigma hsσ hDreal g.hpowerS g.hpowerSigma g.hpowerOrder hz
      hthreshold.le hceil hT h1413
  have hcarrier : sigmaOneCarrier (suzukiSupportedBelow S z) D σ s =
      sigmaOneCarrier S.prodPrimes.primeFactors D σ s := by
    ext p
    simp only [sigmaOneCarrier, suzukiSupportedBelow, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hpS, _⟩, hpw, hpv⟩; exact ⟨hpS, hpw, hpv⟩
    · rintro ⟨hpS, hpw, hpv⟩
      exact ⟨⟨hpS, (nat_lt_natCeil_iff_lt_real
        (natCast_rpow_one_div_pos (by omega) s) hz).2 hpv⟩, hpw, hpv⟩
  have h12qSupported :
      sigmaTwelve (suzukiSupportedBelow S z) S.nu
          (fun p => suzukiVProduct S (p : ℝ))
          (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
          (suzukiVProduct S (z : ℝ)) C K Δ M D σ s ≤
        q12.ρ * sigma12InheritedBudget S H M D z C K d Δ s +
          caseI1423Sigma12Endpoint S H M D z C K d Δ s σ := by
    rw [show suzukiSupportedBelow S z =
      S.prodPrimes.primeFactors.filter (fun p => p < z) from rfl]
    rw [sigmaTwelve_supportedBelow_eq_full S
      (fun p => suzukiVProduct S (p : ℝ))
      (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
      (suzukiVProduct S (z : ℝ)) C K Δ M D z σ s (Nat.le_ceil _)]
    simpa [σ, caseI1423Sigma12Endpoint, sigma12EndpointRemainder,
      div_self (ne_of_gt (by linarith : 0 < s))] using h12q
  have hscalarD := hscalar C1 K (D : ℝ) hscalarC1 hK
    (by exact_mod_cast hD2) hlarge
  have hend := caseI1423EndpointSourceBounds_sharp_of_source
    S H C K d Δ L R hH hCpos hsrc.hDelta_pos hsrc.hDelta_lt hsrc.h14_1
      hL hfinite hR hratio D M s hD3 hscalarD hM hs hspred hsσ
  have hzσ : (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤ (z : ℝ) :=
    g.hpowerOrder.trans (Nat.le_ceil _)
  have hzeroRaw := hcaseB S C1 C K M D z hcaseBC1 hCBC hK hlocal hD2
    hlarge hM hzσ
  have hi := (h146 (D : ℝ) hD146).1
  have hEtransport : errorEnvelope H M (D : ℝ) d σ ≤
      errorEnvelope H M (D : ℝ) d s := by
    apply errorEnvelope_endpoint_le_of_claim14_6 hH.toSection13HatContract hDreal hi
    rw [hH.betaHat_eq]
    exact ⟨hsLower, by simpa [σ] using hsσ⟩
  have hzeroUnit : suzukiSigmaZero S M D z ((D : ℝ) ^ (1 / σ)) ≤
      (CB / C) * caseI1423RemainderUnit
        (sigma12InheritedBudget S H M D z C K d Δ s) (D : ℝ) σ := by
    apply hzeroRaw.trans
    have hscale := caseI_claim145Scale_le_transported_remainderUnit S H
      (K := K) (Δ := Δ)
      hH hD3 hCpos hCB.le (by linarith : 1 ≤ s) hsσ hEtransport
    simpa only [← mul_assoc, div_mul_cancel₀ _ hCpos.ne'] using hscale
  have hAactual : 0 ≤ CB / C + 6 * L * R /
      (C * Real.exp (Real.sqrt K)) + 12 * R := by positivity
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
  have hbudget : 0 ≤ sigma12InheritedBudget S H M D z C K d Δ s := by
    unfold sigma12InheritedBudget
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg
          (mul_nonneg hCpos.le (Real.exp_pos _).le)
          (suzukiVProduct_pos S (z : ℝ)).le)
        (Real.rpow_nonneg (Real.log_nonneg hDreal.le) _))
      (errorEnvelope_nonneg H M hDreal (by linarith)
        (hH.positive _ _ (by linarith)).le)
  have hside : suzukiSigmaZero S M D z ((D : ℝ) ^ (1 / σ)) +
        caseI1423Sigma11Endpoint S M D z K s σ +
        caseI1423Sigma12Endpoint S H M D z C K d Δ s σ ≤
      (1 - q12.ρ) * sigma12InheritedBudget S H M D z C K d Δ s := by
    rw [hqrho]
    exact caseI_three_remainders_le_gap hbudget hzeroUnit hend.1 hend.2 hcoefGap
  have h2raw := lemma144_sigmaTwo_eq_zero_of_kappaOne_caseI
    (N := M) S hD4 hs hz
  have h2 : suzukiSigmaTwo S M D z ((D : ℝ) ^ (1 / s)) = 0 := by
    simpa [lemma144_realTau_eq_s_of_caseI hD4 hs] using h2raw
  have hmiddle : suzukiSigmaOne S M D z ((D : ℝ) ^ (1 / σ))
      ((D : ℝ) ^ (1 / s)) ≤
      sigmaEleven (suzukiSupportedBelow S z) S.nu (fun p => suzukiVProduct S p)
          (suzukiVProduct S z) 2 M D σ s +
        sigmaTwelve (suzukiSupportedBelow S z) S.nu (fun p => suzukiVProduct S p)
          (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
          (suzukiVProduct S z) C K Δ M D σ s := by
    change sigmaOne (suzukiSupportedBelow S z) S.nu (suzukiActualT S) M D σ s ≤ _
    exact h10
  rw [h149, h2]
  linarith [hmiddle, h11, h12qSupported, hside]

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144CaseIEvenEndpoint
section

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 2000000 in
private theorem inheritedCoordinate_gt_one_of_lt_sqrt
    {D p : ℕ} (hp : 2 ≤ p) (hD : 1 < D)
    (hupper : (p : ℝ) < (D : ℝ) ^ (1 / (2 : ℝ))) :
    1 < inheritedCoordinate D p := by
  have hpR : (0 : ℝ) < (p : ℝ) := by positivity
  have hDR : (0 : ℝ) < (D : ℝ) := by positivity
  have hlogp : 0 < Real.log (p : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < p by omega))
  have hloglt := Real.strictMonoOn_log
    (show (p : ℝ) ∈ Set.Ioi 0 by exact hpR)
    (show (D : ℝ) ^ (1 / (2 : ℝ)) ∈ Set.Ioi 0 by
      exact Real.rpow_pos_of_pos hDR _)
    hupper
  rw [Real.log_rpow hDR] at hloglt
  unfold inheritedCoordinate
  have : (2 : ℝ) < Real.log (D : ℝ) / Real.log (p : ℝ) := by
    rw [lt_div_iff₀ hlogp]
    norm_num [one_div] at hloglt ⊢
    nlinarith
  linarith

set_option maxHeartbeats 2000000 in
theorem lemma144_caseI_even_endpoint_inherited_domain
    (S : BoundingSieve) {M D z : ℕ}
    (hM : Even M) (hM2 : 2 ≤ M) (hD : 4 ≤ D)
    (hz : z = ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊) :
    ∀ p ∈ SwitchingPrinciple.suzukiSupportedBelow S z,
      inheritedCoordinate D p ∈ KappaOneModel.parityDomain 2 (M - 1) := by
  intro p hp
  have hp' := Finset.mem_filter.mp hp
  have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hp'.1
  have hrootPos : 0 < (D : ℝ) ^ (1 / (2 : ℝ)) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hpRoot : (p : ℝ) < (D : ℝ) ^ (1 / (2 : ℝ)) :=
    (nat_lt_natCeil_iff_lt_real hrootPos hz).1 hp'.2
  have hcoord : 1 < inheritedCoordinate D p :=
    inheritedCoordinate_gt_one_of_lt_sqrt hpPrime.two_le (by omega) hpRoot
  have hMmod : M % 2 = 0 := Nat.even_iff.mp hM
  have hpredOdd : (M - 1) % 2 = 1 := by omega
  simp only [KappaOneModel.parityDomain, hpredOdd, if_pos, Set.mem_Ioi]
  norm_num
  exact hcoord

set_option maxHeartbeats 2000000 in
theorem lemma144_caseI_even_endpoint_source_packet
    (S : BoundingSieve) {M D z : ℕ}
    (hM : Even M) (hM2 : 2 ≤ M) (hD : 4 ≤ D)
    (hz : z = ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊) :
    ∀ p ∈ SwitchingPrinciple.suzukiSupportedBelow S z,
      inheritedCoordinate D p ∈ KappaOneModel.parityDomain 2 (M - 1) ∧
      recursiveCoordinate D p ∈ KappaOneModel.parityDomain 2 (M - 1) ∧
      finiteSourceLayer 1 2 (M - 1) (recursiveCoordinate D p) ≤
        finiteSourceLayer 1 2 (M - 1) (inheritedCoordinate D p) := by
  intro p hp
  have hp' := Finset.mem_filter.mp hp
  have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hp'.1
  have hrootPos : 0 < (D : ℝ) ^ (1 / (2 : ℝ)) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hpRoot : (p : ℝ) < (D : ℝ) ^ (1 / (2 : ℝ)) :=
    (nat_lt_natCeil_iff_lt_real hrootPos hz).1 hp'.2
  have hpSquareR : (p : ℝ) ^ (2 : ℕ) < (D : ℝ) := by
    have hiff := Real.lt_rpow_inv_iff_of_pos
      (x := (p : ℝ)) (y := (D : ℝ)) (z := (2 : ℝ))
      (by positivity) (by positivity) (by norm_num)
    norm_num [one_div] at hiff hpRoot ⊢
    exact hiff.mp hpRoot
  have hpSquare : p ^ 2 < D := by exact_mod_cast hpSquareR
  have h2p : 2 * p ≤ D := by
    have : 2 * p ≤ p ^ 2 := by nlinarith [hpPrime.two_le]
    omega
  have hinherited := lemma144_caseI_even_endpoint_inherited_domain S hM hM2 hD hz p hp
  have hrecursive : recursiveCoordinate D p ∈
      KappaOneModel.parityDomain 2 (M - 1) :=
    parityDomain_mono hinherited (coordinate_bounds hpPrime.two_le h2p).1
  refine ⟨hinherited, hrecursive, ?_⟩
  exact finiteSourceLayer_recursive_le_inherited (by norm_num) (M - 1) D p
    hpPrime.two_le h2p hinherited hrecursive

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144CaseIEvenEndpointFinal
section

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 2000000 in
def Lemma144EvenEndpointMovingIH
    (S : BoundingSieve) (H : Section13HatLayers)
    (C K d Δ : ℝ) (n Dmin : ℕ) : Prop :=
  ∀ D z : ℕ, Dmin ≤ D → 2 ≤ D → 2 ≤ z →
    ∀ x : ℝ, x ∈ KappaOneModel.parityDomain 2 n →
      x ≤ sourceSigma (D : ℝ) d →
      (D : ℝ) ^ (1 / x) = (z : ℝ) →
      suzukiActualT S n D z ≤
        suzukiVProduct S z *
          (finiteSourceLayer 1 2 n x +
            C * Real.exp (Real.sqrt K) *
              errorEnvelope H n (D : ℝ) d x *
                (Real.log (D : ℝ)) ^ (-Δ))

set_option maxHeartbeats 2000000 in
def CaseIEvenEndpointSigma11Edge (S : BoundingSieve) (M D : ℕ) (K σ : ℝ) : Prop :=
  sigmaEleven (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊) S.nu
      (fun p => suzukiVProduct S p)
      (suzukiVProduct S ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊) 2 M D σ 2 ≤
    suzukiVProduct S ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊ *
      finiteSourceLayer 1 2 M 2 +
    suzukiVProduct S ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊ *
      (6 * K ^ 2 * finiteSourceLayer 1 2 (M - 1) 1 /
        Real.log ((D : ℝ) ^ (1 / σ)))

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144Sigma11EvenEndpoint
section

open scoped Classical BigOperators Interval
open Finset MeasureTheory Set

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 2000000 in
theorem finiteSourceLayer_continuousOn_closedDomain
    {β : ℝ} (hβ : 1 < β) (N : ℕ) :
    ContinuousOn (finiteSourceLayer 1 β N) (KappaOneModel.closedDomain β N) := by
  classical
  unfold finiteSourceLayer
  apply continuousOn_finsetSum
  intro n hn
  by_cases hpar : n % 2 = N % 2
  · simp only [hpar, if_true]
    have hclosed : KappaOneModel.closedDomain β n =
        KappaOneModel.closedDomain β N := by
      unfold KappaOneModel.closedDomain KappaOneModel.eps
      rw [hpar]
    have hreg := (KappaOneModel.regular hβ n).continuous
    rw [hclosed] at hreg
    exact hreg.congr fun s _ =>
      (KappaOneModel.layer_eq_suzukiLayer β n s).symm
  · simpa only [hpar, if_false] using
      (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) _)

set_option maxHeartbeats 2000000 in
private theorem finiteSourceLayer_nonneg_on_closedDomain
    {β : ℝ} (hβ : 1 < β) (N : ℕ) {s : ℝ}
    (hs : s ∈ KappaOneModel.closedDomain β N) :
    0 ≤ finiteSourceLayer 1 β N s := by
  classical
  unfold finiteSourceLayer
  apply Finset.sum_nonneg
  intro n hn
  by_cases hpar : n % 2 = N % 2
  · simp only [hpar, if_true]
    rw [← KappaOneModel.layer_eq_suzukiLayer]
    apply (KappaOneModel.regular hβ n).nonneg s
    unfold KappaOneModel.closedDomain KappaOneModel.eps at hs ⊢
    simpa [hpar] using hs
  · simp [hpar]

set_option maxHeartbeats 2000000 in
private theorem finiteSourceLayer_weighted_antitoneOn_closedDomain
    {β : ℝ} (hβ : 1 < β) (N : ℕ) :
    AntitoneOn (fun s => s * finiteSourceLayer 1 β N s)
      (KappaOneModel.closedDomain β N) := by
  classical
  intro s hs t ht hst
  unfold finiteSourceLayer
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  by_cases hpar : n % 2 = N % 2
  · simp only [hpar, if_true]
    rw [← KappaOneModel.layer_eq_suzukiLayer,
      ← KappaOneModel.layer_eq_suzukiLayer]
    apply (KappaOneModel.regular hβ n).weighted_antitone
    · unfold KappaOneModel.closedDomain KappaOneModel.eps at hs ⊢
      simpa [hpar] using hs
    · unfold KappaOneModel.closedDomain KappaOneModel.eps at ht ⊢
      simpa [hpar] using ht
    · exact hst
  · simp [hpar]

set_option maxHeartbeats 2000000 in
private theorem finiteSourceLayer_antitoneOn_closedDomain
    {β : ℝ} (hβ : 1 < β) (N : ℕ) :
    AntitoneOn (finiteSourceLayer 1 β N)
      (KappaOneModel.closedDomain β N) := by
  intro s hs t ht hst
  have hweighted := finiteSourceLayer_weighted_antitoneOn_closedDomain hβ N
    hs ht hst
  have hnonneg := finiteSourceLayer_nonneg_on_closedDomain hβ N ht
  have hspos := KappaOneModel.closedDomain_pos hβ hs
  have hscale : s * finiteSourceLayer 1 β N t ≤
      t * finiteSourceLayer 1 β N t :=
    mul_le_mul_of_nonneg_right hst hnonneg
  nlinarith

set_option maxHeartbeats 2000000 in
private noncomputable def sigma11EvenEndpointClamp
    (M : ℕ) (t : ℝ) : ℝ :=
  finiteSourceLayer 1 2 (M - 1) (max 1 (t - 1))

set_option maxHeartbeats 2000000 in
private theorem sigma11EvenEndpointClamp_eq_of_two_le
    (M : ℕ) {t : ℝ} (ht : 2 ≤ t) :
    sigma11EvenEndpointClamp M t =
      finiteSourceLayer 1 2 (M - 1) (t - 1) := by
  simp [sigma11EvenEndpointClamp, max_eq_right (by linarith : 1 ≤ t - 1)]

set_option maxHeartbeats 2000000 in
private theorem sigma11EvenEndpointClamp_conditions
    {M : ℕ} (hM : Even M) (hM2 : 2 ≤ M) {σ : ℝ} (_hσ : 2 ≤ σ) :
    Continuous (sigma11EvenEndpointClamp M) ∧
      (∀ t ∈ Set.Icc (2 : ℝ) σ, 0 ≤ sigma11EvenEndpointClamp M t) ∧
      AntitoneOn (fun t => sigma11EvenEndpointClamp M t * t)
        (Set.Icc (2 : ℝ) σ) := by
  have hpred : (M - 1) % 2 = 1 := by
    have hm : M % 2 = 0 := Nat.even_iff.mp hM
    omega
  have hmap : ∀ t : ℝ, max 1 (t - 1) ∈
      KappaOneModel.closedDomain 2 (M - 1) := by
    intro t
    unfold KappaOneModel.closedDomain KappaOneModel.eps
    simp only [hpred, Nat.cast_one, Set.mem_Ici]
    norm_num
  have hcont : Continuous (sigma11EvenEndpointClamp M) := by
    unfold sigma11EvenEndpointClamp
    apply (finiteSourceLayer_continuousOn_closedDomain (by norm_num) (M - 1)).comp_continuous
      (continuous_const.max (continuous_id.sub continuous_const))
    exact hmap
  refine ⟨hcont, ?_, ?_⟩
  · intro t ht
    rw [sigma11EvenEndpointClamp_eq_of_two_le M ht.1]
    apply finiteSourceLayer_nonneg_on_closedDomain (by norm_num) (M - 1)
    simp [KappaOneModel.closedDomain, KappaOneModel.eps, hpred]
    exact ht.1
  · intro x hx y hy hxy
    change sigma11EvenEndpointClamp M y * y ≤ sigma11EvenEndpointClamp M x * x
    rw [sigma11EvenEndpointClamp_eq_of_two_le M hx.1,
      sigma11EvenEndpointClamp_eq_of_two_le M hy.1]
    have hxdom : x - 1 ∈ KappaOneModel.closedDomain 2 (M - 1) := by
      unfold KappaOneModel.closedDomain KappaOneModel.eps
      simp only [hpred, Nat.cast_one, Set.mem_Ici]
      linarith [hx.1]
    have hydom : y - 1 ∈ KappaOneModel.closedDomain 2 (M - 1) := by
      unfold KappaOneModel.closedDomain KappaOneModel.eps
      simp only [hpred, Nat.cast_one, Set.mem_Ici]
      linarith [hy.1]
    have hw := finiteSourceLayer_weighted_antitoneOn_closedDomain
      (by norm_num) (M - 1) hxdom hydom (by linarith : x - 1 ≤ y - 1)
    have hu := finiteSourceLayer_antitoneOn_closedDomain
      (by norm_num) (M - 1) hxdom hydom (by linarith : x - 1 ≤ y - 1)
    nlinarith

set_option maxHeartbeats 2000000 in
theorem sigma11_finiteSourceLayer_lemma8_7_even_endpoint
    {S : BoundingSieve} {D z v w σ K : ℝ} {M : ℕ}
    (hM : Even M) (hM2 : 2 ≤ M)
    (hσ : 2 ≤ σ)
    (hD : 1 < D) (hz2 : 2 ≤ z) (hv2 : 2 ≤ v) (hw2 : 2 ≤ w)
    (hwv : w ≤ v) (hvz : v ≤ z)
    (hz : z = D ^ (1 / (2 : ℝ)))
    (hv : v = D ^ (1 / (2 : ℝ)))
    (hw : w = D ^ (1 / σ))
    (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K) :
    suzukiLemmaEightSevenPrimeSum S D w v z
        (fun t => finiteSourceLayer 1 2 (M - 1) (t - 1)) ≤
      (1 / (2 : ℝ)) *
          (∫ t in (2 : ℝ)..σ, finiteSourceLayer 1 2 (M - 1) (t - 1)) +
        (6 * K ^ 2 * finiteSourceLayer 1 2 (M - 1) 1 /
          Real.log w) := by
  let H : ℝ → ℝ := sigma11EvenEndpointClamp M
  obtain ⟨hcont, hnonneg, hanti⟩ :=
    sigma11EvenEndpointClamp_conditions hM hM2 hσ
  have h87 := suzukiLemmaEightSevenDimensionOne hD hz2 hv2 hw2 hwv hvz
    hz hv hw hcont hnonneg hanti hK hlocal
  have hcoord : ∀ x ∈ Set.Icc w v,
      Real.log D / Real.log x ∈ Set.Icc (2 : ℝ) σ := by
    intro x hx
    exact SuzukiPowerCoordinates.log_div_log_mem_Icc hD (by norm_num) hσ hv hw hx
  have hprime : suzukiLemmaEightSevenPrimeSum S D w v z H =
      suzukiLemmaEightSevenPrimeSum S D w v z
        (fun t => finiteSourceLayer 1 2 (M - 1) (t - 1)) := by
    unfold suzukiLemmaEightSevenPrimeSum
    apply Finset.sum_congr rfl
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    have ht := hcoord (p : ℝ) ⟨hp'.1, hp'.2.le⟩
    rw [show H (Real.log D / Real.log p) =
        finiteSourceLayer 1 2 (M - 1) (Real.log D / Real.log p - 1) by
      exact sigma11EvenEndpointClamp_eq_of_two_le M ht.1]
  have hint : (∫ t in (2 : ℝ)..σ, H t) =
      ∫ t in (2 : ℝ)..σ, finiteSourceLayer 1 2 (M - 1) (t - 1) := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hσ]
    intro t ht
    exact sigma11EvenEndpointClamp_eq_of_two_le M ht.1
  have hH2 : sigma11EvenEndpointClamp M 2 =
      finiteSourceLayer 1 2 (M - 1) 1 := by
    norm_num [sigma11EvenEndpointClamp]
  rw [hprime, hint, hH2] at h87
  norm_num at h87 ⊢
  simpa only [mul_one] using h87

set_option maxHeartbeats 2000000 in
private theorem one_step_closed_predecessor
    {β s τ σ : ℝ} {n : ℕ} (hβ : 1 < β) (hn : 2 ≤ n)
    (hsdom : s ∈ KappaOneModel.parityDomain β n)
    (hτclosed : τ - 1 ∈ KappaOneModel.closedDomain β (n - 1))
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
  rw [hpred] at hτclosed
  have hthreshold : β + KappaOneModel.eps (k + 2) ≤ τ := by
    unfold KappaOneModel.closedDomain at hτclosed
    simp only [Set.mem_Ici] at hτclosed
    have he := KappaOneModel.eps_succ_succ_add k
    have heR : (KappaOneModel.eps (k + 2) : ℝ) +
        KappaOneModel.eps (k + 1) = 1 := by exact_mod_cast he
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
            SuzukiFiniteContinuousLayers.suzukiLayerNumerator_eq_sourceRecursion_of_two_le
              β s (by omega : 2 ≤ k + 2)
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

set_option maxHeartbeats 2000000 in
theorem Sigma11FiniteLayerMajorization_even_endpoint
    {M : ℕ} (hM : Even M) (hM2 : 2 ≤ M) {σ : ℝ} (hσ : 2 ≤ σ) :
    (1 / (2 : ℝ)) *
        (∫ t in (2 : ℝ)..σ, finiteSourceLayer 1 2 (M - 1) (t - 1)) ≤
      finiteSourceLayer 1 2 M 2 := by
  classical
  rw [integral_finiteSourceLayer_shift_eq_recursionIntegrand]
  unfold finiteSourceRecursionIntegrand
  have hm0 : M % 2 = 0 := Nat.even_iff.mp hM
  have hpred : (M - 1) % 2 = 1 := by omega
  have hclosed : (1 : ℝ) ∈ KappaOneModel.closedDomain 2 (M - 1) := by
    simp [KappaOneModel.closedDomain, KappaOneModel.eps, hpred]
    norm_num
  have hsdom : (2 : ℝ) ∈ KappaOneModel.parityDomain 2 M := by
    unfold KappaOneModel.parityDomain
    rw [if_neg (by omega : M % 2 ≠ 1)]
    change (2 : ℝ) ≤ 2
    exact le_rfl
  have hint : ∀ n ∈ finiteSourceRecursionIndices M,
      IntervalIntegrable (fun t => suzukiLayer 1 2 (n - 1) (t - 1))
        MeasureTheory.volume 2 σ := by
    intro n hn
    have hn' := Finset.mem_filter.mp hn
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn'.1).1
    have hnN : n ≤ M := (Finset.mem_Icc.mp hn'.1).2
    have hpredpar : (n - 1) % 2 = (M - 1) % 2 := by omega
    have hdom : (1 : ℝ) ∈ KappaOneModel.closedDomain 2 (n - 1) := by
      unfold KappaOneModel.closedDomain KappaOneModel.eps at hclosed ⊢
      simpa [hpredpar] using hclosed
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hσ]
    apply ((KappaOneModel.regular (by norm_num) (n - 1)).continuous.congr
      (fun x _ => (KappaOneModel.layer_eq_suzukiLayer 2 (n - 1) x).symm)).comp
      (continuous_id.sub continuous_const).continuousOn
    intro t ht
    unfold KappaOneModel.closedDomain KappaOneModel.eps at hdom ⊢
    simp only [Set.mem_Ici] at hdom ⊢
    change (2 : ℝ) - (((n - 1) % 2 : ℕ) : ℝ) ≤ t - 1
    calc
      (2 : ℝ) - (((n - 1) % 2 : ℕ) : ℝ) ≤ (1 : ℝ) := hdom
      _ ≤ t - 1 := by linarith [ht.1]
  rw [intervalIntegral.integral_finsetSum hint, Finset.mul_sum]
  calc
    (∑ n ∈ finiteSourceRecursionIndices M,
        (1 / (2 : ℝ)) * ∫ t in (2 : ℝ)..σ,
          suzukiLayer 1 2 (n - 1) (t - 1)) ≤
        ∑ n ∈ finiteSourceRecursionIndices M, suzukiLayer 1 2 n 2 := by
      apply Finset.sum_le_sum
      intro n hn
      have hn' := Finset.mem_filter.mp hn
      have hnmem := Finset.mem_Icc.mp hn'.1
      have hnpar : n % 2 = M % 2 := hn'.2
      have hpredpar : (n - 1) % 2 = (M - 1) % 2 := by omega
      apply one_step_closed_predecessor (by norm_num) hnmem.1
      · simpa [KappaOneModel.parityDomain, hnpar] using hsdom
      · unfold KappaOneModel.closedDomain KappaOneModel.eps at hclosed ⊢
        simp only [hpredpar, hpred, Nat.cast_one, Set.mem_Ici]
        norm_num
      · exact le_rfl
      · exact hσ
    _ ≤ finiteSourceLayer 1 2 M 2 := by
      unfold finiteSourceRecursionIndices finiteSourceLayer
      rw [← Finset.sum_filter]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
        exact ⟨⟨by omega, hn.1.2⟩, hn.2⟩
      · intro n hn hnnot
        have hn' := Finset.mem_filter.mp hn
        have hndom : (2 : ℝ) ∈ KappaOneModel.parityDomain 2 n := by
          simpa [KappaOneModel.parityDomain, hn'.2] using hsdom
        rw [← KappaOneModel.layer_eq_suzukiLayer]
        exact KappaOneModel.nonneg_on_parityDomain (by norm_num) n 2 hndom

set_option maxHeartbeats 2000000 in
theorem caseI_evenEndpointSigma11Edge
    (S : BoundingSieve) {M D : ℕ} {K σ : ℝ}
    (hM : Even M) (hM2 : 2 ≤ M) (hσ : 2 ≤ σ)
    (hD : 1 < (D : ℝ))
    (hroot2 : 2 ≤ (D : ℝ) ^ (1 / (2 : ℝ)))
    (hw2 : 2 ≤ (D : ℝ) ^ (1 / σ))
    (hwroot : (D : ℝ) ^ (1 / σ) ≤ (D : ℝ) ^ (1 / (2 : ℝ)))
    (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K) :
    CaseIEvenEndpointSigma11Edge S M D K σ := by
  let w : ℝ := (D : ℝ) ^ (1 / σ)
  let v : ℝ := (D : ℝ) ^ (1 / (2 : ℝ))
  let r : ℝ := (D : ℝ) ^ (1 / (2 : ℝ))
  let z : ℕ := ⌈r⌉₊
  have h87 := sigma11_finiteSourceLayer_lemma8_7_even_endpoint
    (S := S) (D := (D : ℝ)) (z := r) (v := v) (w := w)
    (σ := σ) (K := K) (M := M) hM hM2 hσ hD hroot2 hroot2 hw2
    hwroot le_rfl rfl rfl rfl hK hlocal
  have hmain := Sigma11FiniteLayerMajorization_even_endpoint hM hM2 hσ
  have hprime := h87.trans (add_le_add hmain le_rfl)
  have hscale := mul_le_mul_of_nonneg_left hprime (suzukiVProduct_pos S z).le
  unfold CaseIEvenEndpointSigma11Edge
  rw [sigmaEleven_eq_lemmaEightSevenPrimeSum_natCeil
    S 2 σ 2 w v r M D z rfl rfl le_rfl rfl]
  change suzukiVProduct S z *
      suzukiLemmaEightSevenPrimeSum S (D : ℝ) w v r
        (fun t => finiteSourceLayer 1 2 (M - 1) (t - 1)) ≤ _
  simpa only [w, z, r, mul_add, mul_assoc] using hscale

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144CaseIEvenEndpointSourceLargeLogSameC
section

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 2000000 in
theorem evenEndpoint_carrier_scale
    (S : BoundingSieve) {D Dmin : ℕ} {σ : ℝ}
    (_hDmin : 2 ≤ Dmin) (hD : Dmin ^ 2 ≤ D) :
    CarrierQuotientThresholdGeometry S.prodPrimes.primeFactors D Dmin σ 2 := by
  intro p hp
  have hp' := hp
  simp only [sigmaOneCarrier, Finset.mem_filter] at hp'
  have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hp'.1
  have hpRoot : (p : ℝ) < (D : ℝ) ^ (1 / (2 : ℝ)) := hp'.2.2
  have hsquareR : (p : ℝ) ^ (2 : ℕ) < (D : ℝ) := by
    have hiff := Real.lt_rpow_inv_iff_of_pos
      (x := (p : ℝ)) (y := (D : ℝ)) (z := (2 : ℝ))
      (by positivity) (by positivity) (by norm_num)
    norm_num [one_div] at hiff hpRoot ⊢
    exact hiff.mp hpRoot
  have hsquare : p ^ 2 < D := by exact_mod_cast hsquareR
  by_cases hminp : Dmin ≤ p
  · calc
      Dmin * p ≤ p * p := Nat.mul_le_mul_right p hminp
      _ = p ^ 2 := by ring
      _ ≤ D := Nat.le_of_lt hsquare
  · have hpmin : p < Dmin := Nat.lt_of_not_ge hminp
    calc
      Dmin * p ≤ Dmin * Dmin := Nat.mul_le_mul_left Dmin (Nat.le_of_lt hpmin)
      _ = Dmin ^ 2 := by ring
      _ ≤ D := hD

set_option maxHeartbeats 2000000 in
theorem evenEndpoint_pointwiseContract_of_movingIH_sourceLargeConsumer
    (S : BoundingSieve) (H : Section13HatLayers)
    (C K d Δ : ℝ) (M D Dmin : ℕ)
    (hDmin : 2 ≤ Dmin) (hM : Even M) (hM2 : 2 ≤ M) (hD : 4 ≤ D)
    (hscale : CarrierQuotientThresholdGeometry
      (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊) D Dmin
        (sourceSigma (D : ℝ) d) 2)
    (hrecursiveSigma : ∀ p ∈ sigmaOneCarrier
      (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊) D
        (sourceSigma (D : ℝ) d) 2,
      recursiveCoordinate D p ≤ sourceSigma ((D ⌈/⌉ p : ℕ) : ℝ) d)
    (hError : ∀ p ∈ sigmaOneCarrier
      (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊) D
        (sourceSigma (D : ℝ) d) 2,
      errorEnvelope H (M - 1) (D ⌈/⌉ p : ℕ) d (recursiveCoordinate D p) ≤
        errorEnvelope H (M - 1) (D ⌈/⌉ p : ℕ) d (inheritedCoordinate D p))
    (hC : 0 ≤ C)
    (hIH : Lemma144MovingDomainGlobalDepthAt S H C K d Δ (M - 1) Dmin) :
    PointwiseInductionContract
      (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊)
      (suzukiActualT S) (fun p => suzukiVProduct S p)
      (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
      2 C K Δ M D (sourceSigma (D : ℝ) d) 2 := by
  let z : ℕ := ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊
  have hpkt := lemma144_caseI_even_endpoint_source_packet S hM hM2 hD (z := z) rfl
  have hprime : ∀ p ∈ suzukiSupportedBelow S z, p.Prime := by
    intro p hp; exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hnatural : NaturalCeilPointwiseInductionContract
      (suzukiSupportedBelow S z) (suzukiActualT S)
      (fun p => suzukiVProduct S p)
      (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
      2 C K Δ M D (sourceSigma (D : ℝ) d) 2 := by
    intro p hp
    have hpS := (Finset.mem_filter.mp hp).1
    have hpPrime := hprime p hpS
    have hqThreshold := ceilDiv_ge_threshold_of_scale hpPrime.pos (hscale p hp)
    have hq2 : 2 ≤ D ⌈/⌉ p := hDmin.trans hqThreshold
    exact hIH (D ⌈/⌉ p) p hqThreshold hq2 hpPrime.two_le
      (recursiveCoordinate D p) (hpkt p hpS).2.1
      (hrecursiveSigma p hp) (recursiveCoordinate_power_identity hpPrime.two_le hq2)
  apply naturalCeilContract_to_sourceCoordinate
    (suzukiSupportedBelow S z) (suzukiActualT S)
    (fun p => suzukiVProduct S p)
    (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
    2 C K Δ M D (sourceSigma (D : ℝ) d) 2
  · intro p _; exact (suzukiVProduct_pos S p).le
  · exact hC
  · intro p hp
    have hpPrime := hprime p (Finset.mem_filter.mp hp).1
    have hqThreshold := ceilDiv_ge_threshold_of_scale hpPrime.pos (hscale p hp)
    have hq2 : 2 ≤ D ⌈/⌉ p := hDmin.trans hqThreshold
    exact (Real.log_pos (by exact_mod_cast (show 1 < D ⌈/⌉ p by omega))).le
  · intro p hp; exact (hpkt p (Finset.mem_filter.mp hp).1).2.2
  · exact hError
  · simpa [z] using hnatural

set_option maxHeartbeats 2000000 in
private theorem finiteSourceLayer_continuousOn_closedDomain_even
    {β : ℝ} (hβ : 1 < β) (N : ℕ) :
    ContinuousOn (finiteSourceLayer 1 β N) (KappaOneModel.closedDomain β N) := by
  exact MathlibNt.SieveTheory.finiteSourceLayer_continuousOn_closedDomain hβ N

set_option maxHeartbeats 2000000 in
theorem lemma132_finiteSourceLayer_evenEndpoint_uniform_sourceLargeConsumer
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ M : ℕ, Even M → 2 ≤ M →
      finiteSourceLayer 1 2 (M - 1) 1 ≤
        L * H.T (ErrorSign.ofDepth M).opposite 1 := by
  obtain ⟨L, hL, hmajor⟩ := lemma132_finiteLayerHatUniform_slack hH
  refine ⟨L, hL, ?_⟩
  intro M hM hM2
  have hpred : (M - 1) % 2 = 1 := by
    have hm0 : M % 2 = 0 := Nat.even_iff.mp hM
    omega
  have hMpred : 1 ≤ M - 1 := by omega
  let F : ℝ → ℝ := fun x => x * finiteSourceLayer 1 2 (M - 1) x
  let G : ℝ → ℝ := fun x => L * x ^ 2 * H.T (ErrorSign.ofDepth (M - 1)) x
  have hclosed : (1 : ℝ) ∈ KappaOneModel.closedDomain 2 (M - 1) := by
    simp [KappaOneModel.closedDomain, KappaOneModel.eps, hpred]
    norm_num
  have hFC : ContinuousWithinAt F (KappaOneModel.closedDomain 2 (M - 1)) 1 := by
    apply continuousWithinAt_id.mul
    exact (finiteSourceLayer_continuousOn_closedDomain_even (by norm_num) (M - 1))
      1 hclosed
  have hGC : ContinuousAt G 1 := by
    dsimp [G]
    have hTcont := (hH.continuous (ErrorSign.ofDepth (M - 1))).continuousAt
      (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
    exact (continuousAt_const.mul (continuousAt_id.pow 2)).mul hTcont
  have hsub : Set.Ioi (1 : ℝ) ⊆ KappaOneModel.closedDomain 2 (M - 1) := by
    intro x hx
    change (1 : ℝ) < x at hx
    simp [KappaOneModel.closedDomain, KappaOneModel.eps, hpred]
    linarith
  have hFt : Tendsto F (𝓝[Set.Ioi (1 : ℝ)] 1) (𝓝 (F 1)) :=
    hFC.mono_left (nhdsWithin_mono 1 hsub)
  have hGt : Tendsto G (𝓝[Set.Ioi (1 : ℝ)] 1) (𝓝 (G 1)) :=
    hGC.tendsto.mono_left inf_le_left
  have hEventually : ∀ᶠ x in 𝓝[Set.Ioi (1 : ℝ)] 1, F x ≤ G x := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hxdom : x ∈ KappaOneModel.parityDomain 2 (M - 1) := by
      simp [KappaOneModel.parityDomain, hpred]
      norm_num
      exact hx
    exact hmajor (M - 1) x hMpred hxdom
  have hlim : F 1 ≤ G 1 := le_of_tendsto_of_tendsto hFt hGt hEventually
  dsimp [F, G] at hlim
  rw [ErrorSign.ofDepth_pred_eq_opposite (by omega : 1 ≤ M)] at hlim
  simpa using hlim

set_option maxHeartbeats 2000000 in
private lemma evenEndpoint_sigma11_front
    (V K F logD σ : ℝ) (hlogD : 0 < logD) (hσ : 0 < σ) :
    V * (6 * K ^ 2 * F / (logD / σ)) =
      6 * V * (K ^ 2 * σ / logD) * F := by
  field_simp [ne_of_gt hlogD, ne_of_gt hσ]

set_option maxHeartbeats 2000000 in
private lemma evenEndpoint_sigma11_budget
    (L R C E V E0 logPow logLog σ : ℝ)
    (hC : 0 < C) (hE : 0 < E) (hll : 0 < logLog) (hσ : 0 < σ) :
    6 * L * R * V * E0 * (logPow / (logLog * σ)) =
      (6 * L * R / (C * E)) *
        (C * E * V * logPow * E0 / (logLog * σ)) := by
  field_simp [ne_of_gt hC, ne_of_gt hE, ne_of_gt hll, ne_of_gt hσ]

set_option maxHeartbeats 2000000 in
private lemma evenEndpoint_sigma11_normalization
    (K σ logσ logD logLog Δ : ℝ)
    (hlog : 0 < logD) (hll : 0 < logLog) (hσ : 0 < σ)
    (hscalar : K ^ 2 * σ ^ 3 * logσ * logLog ≤ logD ^ (1 - Δ))
    (hpowe : logD ^ (-Δ) * logD = logD ^ (1 - Δ)) :
    K ^ 2 * σ ^ 2 * logσ / logD ≤ logD ^ (-Δ) / (logLog * σ) := by
  exact MathlibNt.SieveTheory.caseI_endpoint_sigma11_normalization
    K σ logσ logD logLog Δ hlog hll hσ hscalar hpowe

set_option maxHeartbeats 2000000 in
private lemma evenEndpoint_sigma12_algebra
    (q V K R σ logσ E0 logLog logD : ℝ)
    (hR : 0 ≤ R) (hσ : 0 < σ) (hE0 : 0 ≤ E0)
    (hV : 0 ≤ V) (hLogLog : 0 ≤ logLog)
    (hfront : V * q ≤ V * 2 * R * σ * logσ * E0)
    (hscalar : K ^ 2 * σ ^ 3 * logσ * logLog ≤ logD) :
    q * σ ^ 2 * V * 6 * K ^ 2 * logLog ≤ R * E0 * V * logD * 12 := by
  have hfactor : 0 ≤ 6 * K ^ 2 * logLog * σ ^ 2 := by positivity
  have hbudgetFactor : 0 ≤ 12 * R * E0 * V := by positivity
  calc
    q * σ ^ 2 * V * 6 * K ^ 2 * logLog =
        (6 * K ^ 2 * logLog * σ ^ 2) * (V * q) := by ring
    _ ≤ (6 * K ^ 2 * logLog * σ ^ 2) *
        (V * 2 * R * σ * logσ * E0) :=
      mul_le_mul_of_nonneg_left hfront hfactor
    _ = (12 * R * E0 * V) *
        (K ^ 2 * σ ^ 3 * logσ * logLog) := by ring
    _ ≤ (12 * R * E0 * V) * logD :=
      mul_le_mul_of_nonneg_left hscalar hbudgetFactor
    _ = R * E0 * V * logD * 12 := by ring

set_option maxHeartbeats 2000000 in
theorem caseI1423EndpointSourceBounds_evenEndpoint_explicit
    (S : BoundingSieve) (H : Section13HatLayers) (C K d Δ L R : ℝ)
    (hH : Section13HatSourceContract H) (hC : 0 < C)
    (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (_hd : 7 / (1 - Δ) < d)
    (hL : 1 ≤ L)
    (hfinite : ∀ M : ℕ, Even M → 2 ≤ M →
      finiteSourceLayer 1 2 (M - 1) 1 ≤
        L * H.T (ErrorSign.ofDepth M).opposite 1)
    (hR : 1 ≤ R)
    (hratio : ∀ (sign : ErrorSign) (s σ : ℝ), 2 ≤ s → s ≤ σ →
      proposition131iiiReverseRatio H sign s ≤
        R * (σ * Real.log (Real.exp 1 * σ))) :
    ∀ (D M : ℕ), 3 ≤ D →
        K ^ 2 * sourceSigma (D : ℝ) d ^ 3 *
            Real.log (Real.exp 1 * sourceSigma (D : ℝ) d) *
            Real.log (Real.log (D : ℝ)) /
            (Real.log (D : ℝ)) ^ (1 - Δ) ≤ 1 →
        Even M → 2 ≤ M → (2 : ℝ) ≤ sourceSigma (D : ℝ) d →
        let σ := sourceSigma (D : ℝ) d
        let z := ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊
        let B := sigma12InheritedBudget S H M D z C K d Δ 2
        suzukiVProduct S z *
            (6 * K ^ 2 * finiteSourceLayer 1 2 (M - 1) 1 /
              Real.log ((D : ℝ) ^ (1 / σ))) ≤
            (6 * L * R / (C * Real.exp (Real.sqrt K))) *
              caseI1423RemainderUnit B (D : ℝ) σ ∧
          caseI1423Sigma12Endpoint S H M D z C K d Δ 2 σ ≤
            (12 * R) * caseI1423RemainderUnit B (D : ℝ) σ := by
  let E : ℝ := Real.exp (Real.sqrt K)
  let A11 : ℝ := 6 * L * R / (C * E)
  let A12 : ℝ := 12 * R
  have hE : 0 < E := Real.exp_pos _
  intro D M hD3 hscalar hM hM2 h2σ
  dsimp only
  let σ := sourceSigma (D : ℝ) d
  let z := ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊
  let E0 := errorEnvelope H M (D : ℝ) d 2
  have hD : 1 < (D : ℝ) := by exact_mod_cast (show 1 < D by omega)
  have hlog : 0 < Real.log (D : ℝ) := Real.log_pos hD
  have hlog1 : 1 < Real.log (D : ℝ) := by
    have he : Real.exp 1 < (D : ℝ) := by
      calc Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
           _ ≤ (D : ℝ) := by exact_mod_cast (show 3 ≤ D by omega)
    exact (Real.lt_log_iff_exp_lt (by positivity : 0 < (D : ℝ))).2 he
  have hll : 0 < Real.log (Real.log (D : ℝ)) := Real.log_pos hlog1
  have hσ0 : 0 < σ := by dsimp [σ]; linarith
  have hlogσ : 0 < Real.log (Real.exp 1 * σ) := by
    rw [Real.log_mul (Real.exp_ne_zero 1) (ne_of_gt hσ0), Real.log_exp]
    have := Real.log_nonneg (by linarith : 1 ≤ σ)
    linarith
  have hE0 : 0 ≤ E0 := by
    dsimp [E0]
    exact errorEnvelope_nonneg H M hD (by norm_num)
      (hH.positive (ErrorSign.ofDepth M) 2 (by norm_num)).le
  have hrev := hratio (ErrorSign.ofDepth M) 2 σ (by norm_num) h2σ
  have hfin := hfinite M hM hM2
  have htransport : finiteSourceLayer 1 2 (M - 1) 1 ≤
      L * R * (σ * Real.log (Real.exp 1 * σ)) * E0 := by
    have hTpos := hH.positive (ErrorSign.ofDepth M) 2 (by norm_num)
    have hquot := (div_le_iff₀ hTpos).mp hrev
    have hpert : 2 * H.T (ErrorSign.ofDepth M) 2 ≤ E0 := by
      dsimp [E0, errorEnvelope, Section13HatLayers.kappaHat]
      norm_num [Real.rpow_one]
      have hbase : 1 ≤ 1 + (2 : ℝ) ^ d / Real.log (D : ℝ) := by
        have : 0 ≤ (2 : ℝ) ^ d / Real.log (D : ℝ) :=
          div_nonneg (Real.rpow_nonneg (by norm_num) _) hlog.le
        linarith
      have hp := Real.one_le_rpow hbase (by norm_num : (0 : ℝ) ≤ 2)
      have hsp : 1 * (2 * H.T (ErrorSign.ofDepth M) 2) ≤
          (1 + (2 : ℝ) ^ d / Real.log (D : ℝ)) ^ (2 : ℝ) *
            (2 * H.T (ErrorSign.ofDepth M) 2) :=
        mul_le_mul_of_nonneg_right hp (mul_nonneg (by norm_num) hTpos.le)
      simpa [errorEnvelope, Section13HatLayers.kappaHat,
        Real.rpow_one, mul_assoc] using hsp
    calc
      finiteSourceLayer 1 2 (M - 1) 1 ≤
          L * H.T (ErrorSign.ofDepth M).opposite 1 := hfin
      _ ≤ L * ((R * (σ * Real.log (Real.exp 1 * σ))) *
          (2 * H.T (ErrorSign.ofDepth M) 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith [hL])
        norm_num at hquot
        have hA : 0 ≤ R * (σ * Real.log (Real.exp 1 * σ)) := by positivity
        calc
          H.T (ErrorSign.ofDepth M).opposite 1 ≤
              R * (σ * Real.log (Real.exp 1 * σ)) * H.T (ErrorSign.ofDepth M) 2 := hquot
          _ ≤ R * (σ * Real.log (Real.exp 1 * σ)) *
              (2 * H.T (ErrorSign.ofDepth M) 2) :=
            mul_le_mul_of_nonneg_left (by linarith [hTpos.le]) hA
      _ ≤ L * ((R * (σ * Real.log (Real.exp 1 * σ))) * E0) := by gcongr
      _ = L * R * (σ * Real.log (Real.exp 1 * σ)) * E0 := by ring
  have hq : qD H (ErrorSign.ofDepth M).opposite (D : ℝ) d Δ 2 ≤
      2 * R * (σ * Real.log (Real.exp 1 * σ)) * E0 := by
    have hfixed := caseISigma12_qD_le_fixedFactor_mul_errorEnvelope
      hH.toSection13HatContract M (D := (D : ℝ)) (d := d) (Δ := Δ)
        (s := (2 : ℝ)) hD (by norm_num)
    norm_num [caseISigma12QDFixedFactor, proposition131iiiReverseRatio] at hfixed
    norm_num [proposition131iiiReverseRatio] at hrev
    have hratio0 : 0 ≤ H.T (ErrorSign.ofDepth M).opposite 1 /
        H.T (ErrorSign.ofDepth M) 2 :=
      div_nonneg (hH.positive _ _ (by norm_num)).le
        (hH.positive _ _ (by norm_num)).le
    have hpow : (2 : ℝ) ^ Δ ≤ 2 := by
      calc
        (2 : ℝ) ^ Δ ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hΔ1.le
        _ = 2 := by norm_num
    have hfac : (2 : ℝ) ^ Δ *
        (H.T (ErrorSign.ofDepth M).opposite 1 / H.T (ErrorSign.ofDepth M) 2) ≤
        2 * (R * (σ * Real.log (Real.exp 1 * σ))) :=
      mul_le_mul hpow hrev hratio0 (by positivity)
    calc
      qD H (ErrorSign.ofDepth M).opposite (D : ℝ) d Δ 2 ≤
          (2 : ℝ) ^ Δ *
            (H.T (ErrorSign.ofDepth M).opposite 1 / H.T (ErrorSign.ofDepth M) 2) * E0 := hfixed
      _ ≤ (2 * (R * (σ * Real.log (Real.exp 1 * σ)))) * E0 :=
        mul_le_mul_of_nonneg_right hfac hE0
      _ = 2 * R * (σ * Real.log (Real.exp 1 * σ)) * E0 := by ring

  have hpowden : (Real.log (D : ℝ)) ^ (1 - Δ) ≤ Real.log (D : ℝ) := by
    calc
      (Real.log (D : ℝ)) ^ (1 - Δ) ≤ (Real.log (D : ℝ)) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hlog1.le (by linarith)
      _ = Real.log (D : ℝ) := by norm_num
  have hpowe : (Real.log (D : ℝ)) ^ (-Δ) * Real.log (D : ℝ) =
      (Real.log (D : ℝ)) ^ (1 - Δ) := by
    calc
      (Real.log (D : ℝ)) ^ (-Δ) * Real.log (D : ℝ) =
          (Real.log (D : ℝ)) ^ (-Δ) * (Real.log (D : ℝ)) ^ (1 : ℝ) := by norm_num
      _ = (Real.log (D : ℝ)) ^ (-Δ + 1) := (Real.rpow_add hlog _ _).symm
      _ = (Real.log (D : ℝ)) ^ (1 - Δ) := by ring_nf
  have hscalarMul : K ^ 2 * σ ^ 3 * Real.log (Real.exp 1 * σ) *
      Real.log (Real.log (D : ℝ)) ≤ (Real.log (D : ℝ)) ^ (1 - Δ) :=
    (div_le_one (by positivity)).mp (by simpa [σ] using hscalar)
  constructor
  · rw [log_rpow_one_div_sourceSigma (D := (D : ℝ)) (d := d) (by positivity)]
    have hnorm := evenEndpoint_sigma11_normalization K σ
      (Real.log (Real.exp 1 * σ)) (Real.log (D : ℝ))
      (Real.log (Real.log (D : ℝ))) Δ hlog hll hσ0 hscalarMul hpowe
    have hL0 : 0 ≤ L := by linarith [hL]
    have hR0 : 0 ≤ R := by linarith [hR]
    calc
      suzukiVProduct S z *
          (6 * K ^ 2 * finiteSourceLayer 1 2 (M - 1) 1 /
            (Real.log (D : ℝ) / σ)) =
          6 * suzukiVProduct S z * (K ^ 2 * σ / Real.log (D : ℝ)) *
            finiteSourceLayer 1 2 (M - 1) 1 :=
        evenEndpoint_sigma11_front _ _ _ _ _ hlog hσ0
      _ ≤ 6 * suzukiVProduct S z * (K ^ 2 * σ / Real.log (D : ℝ)) *
          (L * R * (σ * Real.log (Real.exp 1 * σ)) * E0) := by
        apply mul_le_mul_of_nonneg_left htransport
        exact mul_nonneg
          (mul_nonneg (by norm_num) (suzukiVProduct_pos S (z : ℝ)).le)
          (div_nonneg (mul_nonneg (sq_nonneg K) hσ0.le) hlog.le)
      _ = 6 * L * R * suzukiVProduct S z * E0 *
          (K ^ 2 * σ ^ 2 * Real.log (Real.exp 1 * σ) / Real.log (D : ℝ)) := by ring
      _ ≤ 6 * L * R * suzukiVProduct S z * E0 *
          ((Real.log (D : ℝ)) ^ (-Δ) /
            (Real.log (Real.log (D : ℝ)) * σ)) := by
        apply mul_le_mul_of_nonneg_left hnorm
        exact mul_nonneg
          (mul_nonneg
            (mul_nonneg (mul_nonneg (by norm_num) hL0) hR0)
              (suzukiVProduct_pos S (z : ℝ)).le) hE0
      _ = A11 * caseI1423RemainderUnit
          (sigma12InheritedBudget S H M D z C K d Δ 2) (D : ℝ) σ := by
        dsimp [A11, E, E0, caseI1423RemainderUnit, sigma12InheritedBudget]
        exact evenEndpoint_sigma11_budget L R C (Real.exp √K)
          (suzukiVProduct S (z : ℝ))
          (errorEnvelope H M (D : ℝ) d 2) ((Real.log (D : ℝ)) ^ (-Δ))
          (Real.log (Real.log (D : ℝ))) σ hC (Real.exp_pos _) hll hσ0
  · unfold caseI1423Sigma12Endpoint caseI1423RemainderUnit sigma12InheritedBudget
    rw [log_rpow_one_div_sourceSigma (D := (D : ℝ)) (d := d) (by positivity)]
    dsimp [σ, z, A12, E, E0] at hq ⊢
    have hfront := mul_le_mul_of_nonneg_left hq
      (mul_nonneg (mul_nonneg (mul_nonneg hC.le hE.le)
        (suzukiVProduct_pos S (z : ℝ)).le)
        (Real.rpow_nonneg hlog.le (-Δ)))
    have hscalar12Mul : K ^ 2 * σ ^ 3 * Real.log (Real.exp 1 * σ) *
        Real.log (Real.log (D : ℝ)) ≤ Real.log (D : ℝ) :=
      hscalarMul.trans hpowden
    field_simp [ne_of_gt hlog, ne_of_gt hll, ne_of_gt hσ0] at hfront ⊢
    exact evenEndpoint_sigma12_algebra
      (qD H (ErrorSign.ofDepth M).opposite (D : ℝ) d Δ 2)
      (suzukiVProduct S (z : ℝ)) K R σ (Real.log (Real.exp 1 * σ)) E0
      (Real.log (Real.log (D : ℝ))) (Real.log (D : ℝ))
      (by linarith [hR]) hσ0 hE0 (suzukiVProduct_pos S (z : ℝ)).le hll.le
      (by simpa [mul_comm] using hfront) hscalar12Mul

end MathlibNt.SieveTheory

end
