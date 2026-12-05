import WorkbenchSuzuki11

/-! Apache-2.0. Selected from the Goldbach workbench at 064e51fa1ca0f23779381a45da25e4ec4f2944fb. See LICENSE-workbench.txt. -/

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiStandardUpperAdjointDDE
section

/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nous Research
-/

namespace MathlibNt.SieveTheory

open Filter Topology MeasureTheory Set

noncomputable section

private theorem integrableOn_mul_exp_neg {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x : ℝ => x * Real.exp (-(s * x))) (Ioi 0) := by
  have hgamma : IntegrableOn (fun u : ℝ => Real.exp (-u) * u) (Ioi 0) := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] using
      (Real.GammaIntegral_convergent (s := (2 : ℝ)) (by norm_num))
  have hscaled : IntegrableOn (fun x : ℝ => Real.exp (-(s * x)) * (s * x)) (Ioi 0) := by
    exact (integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ => Real.exp (-u) * u) 0 hs).mpr (by simpa using hgamma)
  have h := hscaled.const_mul s⁻¹
  refine h.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  field_simp [hs.ne']

theorem integrableOn_standardUpperAdjoint_moment {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x : ℝ => x * Real.exp (-s * x - suzukiEin x)) (Ioi 0) := by
  apply MeasureTheory.Integrable.mono (integrableOn_mul_exp_neg hs)
  · apply AEStronglyMeasurable.restrict
    have hc : Continuous (fun x : ℝ => x * Real.exp (-s * x - suzukiEin x)) :=
      continuous_id.mul (Real.continuous_exp.comp
        ((continuous_const.neg.mul continuous_id).sub continuous_suzukiEin))
    exact hc.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    change |x * Real.exp (-s * x - suzukiEin x)| ≤ |x * Real.exp (-(s * x))|
    rw [abs_mul, abs_mul, abs_of_pos hx, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.exp_pos _)]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hx.le
    exact (by
      have hEin := suzukiEin_nonneg (le_of_lt hx)
      linarith)

theorem hasDerivAt_suzukiStandardUpperAdjoint_integral {s : ℝ} (hs : 0 < s) :
    HasDerivAt suzukiStandardUpperAdjoint
      (∫ x : ℝ in Ioi 0, -x * Real.exp (-s * x - suzukiEin x)) s := by
  let F : ℝ → ℝ → ℝ := fun u x => Real.exp (-u * x - suzukiEin x)
  let F' : ℝ → ℝ → ℝ := fun u x => -x * Real.exp (-u * x - suzukiEin x)
  let bound : ℝ → ℝ := fun x => x * Real.exp (-(s / 2) * x)
  have hs2 : 0 < s / 2 := by positivity
  have hbound : IntegrableOn bound (Ioi 0) := by
    dsimp only [bound]
    convert integrableOn_mul_exp_neg hs2 using 1
    ext x
    congr 2
    ring
  have hnhds : Ici (s / 2) ∈ 𝓝 s := by
    exact mem_of_superset (Ioi_mem_nhds (by linarith : s / 2 < s)) Ioi_subset_Ici_self
  have hmeas : ∀ᶠ u in 𝓝 s,
      AEStronglyMeasurable (F u) (volume.restrict (Ioi 0)) := by
    filter_upwards with u
    dsimp only [F]
    apply AEStronglyMeasurable.restrict
    have hc : Continuous (fun x : ℝ => Real.exp (-u * x - suzukiEin x)) :=
      Real.continuous_exp.comp
        ((continuous_const.neg.mul continuous_id).sub continuous_suzukiEin)
    exact hc.aestronglyMeasurable
  have hint : Integrable (F s) (volume.restrict (Ioi 0)) := by
    exact integrableOn_standardUpperAdjoint_integrand hs
  have hF'meas : AEStronglyMeasurable (F' s) (volume.restrict (Ioi 0)) := by
    dsimp only [F']
    apply AEStronglyMeasurable.restrict
    have hc : Continuous (fun x : ℝ => -x * Real.exp (-s * x - suzukiEin x)) :=
      continuous_neg.mul (Real.continuous_exp.comp
        ((continuous_const.neg.mul continuous_id).sub continuous_suzukiEin))
    exact hc.aestronglyMeasurable
  have hderiv : ∀ᵐ x ∂volume.restrict (Ioi 0), ∀ u ∈ Ici (s / 2),
      HasDerivAt (F · x) (F' u x) u := by
    filter_upwards with x
    intro u hu
    dsimp only [F, F']
    have hd := (((hasDerivAt_id u).mul_const x).neg.sub_const (suzukiEin x)).exp
    have hd' : HasDerivAt (fun v : ℝ => Real.exp (-v * x - suzukiEin x))
        (Real.exp (-u * x - suzukiEin x) * (-x)) u := by
      simpa only [Pi.neg_apply, id_eq, one_mul, neg_mul] using hd
    exact hd'.congr_deriv (by ring)
  have hmajor : ∀ᵐ x ∂volume.restrict (Ioi 0), ∀ u ∈ Ici (s / 2),
      ‖F' u x‖ ≤ bound x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    intro u hu
    change |-x * Real.exp (-u * x - suzukiEin x)| ≤
      x * Real.exp (-(s / 2) * x)
    rw [abs_mul, abs_neg, abs_of_pos hx, abs_of_pos (Real.exp_pos _)]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hx.le
    have hEin := suzukiEin_nonneg (le_of_lt hx)
    calc
      -u * x - suzukiEin x ≤ -u * x := by linarith
      _ ≤ -(s / 2) * x := mul_le_mul_of_nonneg_right (neg_le_neg hu) hx.le
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
    (F := F) (F' := F') (bound := bound) hnhds hmeas hint hF'meas hmajor hbound hderiv).2
  change HasDerivAt (fun u : ℝ =>
    ∫ x : ℝ in Ioi 0, Real.exp (-u * x - suzukiEin x))
      (∫ x : ℝ in Ioi 0, -x * Real.exp (-s * x - suzukiEin x)) s
  simpa only [F, F'] using h

theorem hasDerivAt_suzukiStandardUpperAdjoint_moment {s : ℝ} (hs : 0 < s) :
    HasDerivAt suzukiStandardUpperAdjoint
      (-(∫ x : ℝ in Ioi 0, x * Real.exp (-s * x - suzukiEin x))) s := by
  convert hasDerivAt_suzukiStandardUpperAdjoint_integral hs using 1
  rw [← MeasureTheory.integral_neg]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  ring

theorem hasDerivAt_mul_standardUpperAdjoint_integrand (s x : ℝ) :
    HasDerivAt (fun y : ℝ => y * Real.exp (-s * y - suzukiEin y))
      (Real.exp (-(s + 1) * x - suzukiEin x) -
        s * (x * Real.exp (-s * x - suzukiEin x))) x := by
  have hEin := hasDerivAt_suzukiEin (x := x)
  have hexp : HasDerivAt (fun y : ℝ => Real.exp (-s * y - suzukiEin y))
      (Real.exp (-s * x - suzukiEin x) * (-s - suzukiEinKernel x)) x := by
    simpa using ((((hasDerivAt_const x s).mul (hasDerivAt_id x)).neg.sub hEin).exp)
  have hprod := (hasDerivAt_id x).mul hexp
  apply hprod.congr_deriv
  change 1 * Real.exp (-s * x - suzukiEin x) +
      x * (Real.exp (-s * x - suzukiEin x) * (-s - suzukiEinKernel x)) = _
  rw [show 1 * Real.exp (-s * x - suzukiEin x) +
      x * (Real.exp (-s * x - suzukiEin x) * (-s - suzukiEinKernel x)) =
      -s * (x * Real.exp (-s * x - suzukiEin x)) +
        Real.exp (-s * x - suzukiEin x) * (1 - x * suzukiEinKernel x) by ring,
    mul_suzukiEinKernel_all]
  rw [show Real.exp (-s * x - suzukiEin x) * (1 - (1 - Real.exp (-x))) =
      Real.exp (-s * x - suzukiEin x) * Real.exp (-x) by ring,
    ← Real.exp_add]
  have hexponents : -s * x - suzukiEin x + -x = -(s + 1) * x - suzukiEin x := by ring
  rw [hexponents]
  ring

theorem standardUpperAdjoint_moment_identity {s : ℝ} (hs : 0 < s) :
    s * (∫ x : ℝ in Ioi 0, x * Real.exp (-s * x - suzukiEin x)) =
      suzukiStandardUpperAdjoint (s + 1) := by
  let m : ℝ → ℝ := fun x => x * Real.exp (-s * x - suzukiEin x)
  let q : ℝ → ℝ := fun x => Real.exp (-(s + 1) * x - suzukiEin x)
  have hmint : IntegrableOn m (Ioi 0) := by
    simpa only [m] using integrableOn_standardUpperAdjoint_moment hs
  have hqint : IntegrableOn q (Ioi 0) := by
    have hs1 : 0 < s + 1 := by linarith
    simpa only [q] using integrableOn_standardUpperAdjoint_integrand hs1
  have hfinite (R : ℝ) (hR : 0 ≤ R) :
      s * (∫ x in Ioc (0 : ℝ) R, m x) =
        (∫ x in Ioc (0 : ℝ) R, q x) -
          R * Real.exp (-s * R - suzukiEin R) := by
    have hderiv (x : ℝ) : HasDerivAt (fun y : ℝ =>
        y * Real.exp (-s * y - suzukiEin y)) (q x - s * m x) x := by
      simpa only [q, m] using hasDerivAt_mul_standardUpperAdjoint_integrand s x
    have hcontq : Continuous q := by
      dsimp only [q]
      exact Real.continuous_exp.comp
        ((continuous_const.neg.mul continuous_id).sub continuous_suzukiEin)
    have hcontm : Continuous m := by
      dsimp only [m]
      exact continuous_id.mul (Real.continuous_exp.comp
        ((continuous_const.neg.mul continuous_id).sub continuous_suzukiEin))
    have hftc : (∫ x in (0 : ℝ)..R, (q x - s * m x)) =
        R * Real.exp (-s * R - suzukiEin R) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)]
      · simp [suzukiEin]
      · exact (hcontq.sub (continuous_const.mul hcontm)).intervalIntegrable 0 R
    rw [intervalIntegral.integral_sub (hcontq.intervalIntegrable 0 R)
        ((hcontm.const_mul s).intervalIntegrable 0 R),
      intervalIntegral.integral_const_mul] at hftc
    rw [← intervalIntegral.integral_of_le hR, ← intervalIntegral.integral_of_le hR]
    linarith
  have hunion : (⋃ n : ℕ, Ioc (0 : ℝ) (n : ℝ)) = Ioi 0 := by
    ext x
    constructor
    · simp only [mem_iUnion, mem_Ioc, mem_Ioi]
      rintro ⟨n, hx, _⟩
      exact hx
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_gt x
      exact mem_iUnion.mpr ⟨n, hx, hn.le⟩
  have hmono : Monotone (fun n : ℕ => Ioc (0 : ℝ) (n : ℝ)) := by
    intro a b hab x hx
    exact ⟨hx.1, hx.2.trans (by exact_mod_cast hab)⟩
  have hm_lim : Tendsto (fun n : ℕ => ∫ x in Ioc (0 : ℝ) (n : ℝ), m x)
      atTop (𝓝 (∫ x in Ioi (0 : ℝ), m x)) := by
    have h := MeasureTheory.tendsto_setIntegral_of_monotone
      (μ := volume) (f := m) (s := fun n : ℕ => Ioc (0 : ℝ) (n : ℝ))
      (fun _ => measurableSet_Ioc) hmono (by simpa only [hunion] using hmint)
    simpa only [hunion] using h
  have hq_lim : Tendsto (fun n : ℕ => ∫ x in Ioc (0 : ℝ) (n : ℝ), q x)
      atTop (𝓝 (∫ x in Ioi (0 : ℝ), q x)) := by
    have h := MeasureTheory.tendsto_setIntegral_of_monotone
      (μ := volume) (f := q) (s := fun n : ℕ => Ioc (0 : ℝ) (n : ℝ))
      (fun _ => measurableSet_Ioc) hmono (by simpa only [hunion] using hqint)
    simpa only [hunion] using h
  have hexp_lim : Tendsto (fun n : ℕ => (n : ℝ) * Real.exp (-(s * (n : ℝ))))
      atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hs)
    have h' := h.const_mul s⁻¹
    convert h' using 1
    · funext n
      simp only [Function.comp_apply, pow_one]
      field_simp [hs.ne']
    · simp
  have hboundary : Tendsto
      (fun n : ℕ => (n : ℝ) * Real.exp (-s * (n : ℝ) - suzukiEin (n : ℝ))) atTop (𝓝 0) := by
    apply squeeze_zero
    · intro n
      positivity
    · intro n
      have hEin : 0 ≤ suzukiEin (n : ℝ) := suzukiEin_nonneg (Nat.cast_nonneg n)
      have hle : -s * (n : ℝ) - suzukiEin (n : ℝ) ≤ -(s * (n : ℝ)) := by
        linarith
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (Nat.cast_nonneg n)
    · simpa only [neg_mul] using hexp_lim
  have hl := hm_lim.const_mul s
  have hr := hq_lim.sub hboundary
  change s * (∫ x in Ioi (0 : ℝ), m x) = ∫ x in Ioi (0 : ℝ), q x
  apply tendsto_nhds_unique hl
  have hr' := hr.congr' (by
    filter_upwards with n
    exact (hfinite n (Nat.cast_nonneg n)).symm)
  simpa only [sub_zero] using hr'

theorem suzukiStandardUpperAdjoint_hasDerivAt_dde {s : ℝ} (hs : 0 < s) :
    HasDerivAt suzukiStandardUpperAdjoint
      (-suzukiStandardUpperAdjoint (s + 1) / s) s := by
  have h := hasDerivAt_suzukiStandardUpperAdjoint_moment hs
  apply h.congr_deriv
  have hm := standardUpperAdjoint_moment_identity hs
  rw [neg_div]
  congr 1
  exact (eq_div_iff hs.ne').2 (by simpa [mul_comm] using hm)

end

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiEinEulerTailAsymptotic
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

private noncomputable def einNatKernel (n : ℕ) : ℝ → ℝ :=
  Function.update (fun u : ℝ => (1 - Real.exp (-(n : ℝ) * u)) / u) 0 n

private noncomputable def harmonicKernel (n : ℕ) : ℝ → ℝ :=
  Function.update (fun u : ℝ => (1 - (1 - u) ^ n) / u) 0 n

private noncomputable def gapKernel (n : ℕ) : ℝ → ℝ :=
  fun u => harmonicKernel n u - einNatKernel n u

private theorem continuous_einNatKernel (n : ℕ) : Continuous (einNatKernel n) := by
  rw [continuous_iff_continuousAt]
  intro u
  rcases eq_or_ne u 0 with rfl | hu
  · have hderiv :
        HasDerivAt (fun y : ℝ => 1 - Real.exp (-(n : ℝ) * y)) n 0 := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        ((((hasDerivAt_id (0 : ℝ)).const_mul (-(n : ℝ))).exp).const_sub 1)
    simpa [einNatKernel] using hderiv.continuousAt_div
  · rw [einNatKernel, continuousAt_update_of_ne hu]
    fun_prop

private theorem continuous_harmonicKernel (n : ℕ) : Continuous (harmonicKernel n) := by
  rw [continuous_iff_continuousAt]
  intro u
  rcases eq_or_ne u 0 with rfl | hu
  · have hderiv :
        HasDerivAt (fun y : ℝ => 1 - (1 - y) ^ n) n 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).const_sub 1).pow n).const_sub 1)
    simpa [harmonicKernel] using hderiv.continuousAt_div
  · rw [harmonicKernel, continuousAt_update_of_ne hu]
    fun_prop

private theorem continuous_gapKernel (n : ℕ) : Continuous (gapKernel n) :=
  (continuous_harmonicKernel n).sub (continuous_einNatKernel n)

private theorem suzukiEin_nat_eq_integral_einNatKernel (n : ℕ) :
    suzukiEin n = ∫ u in (0 : ℝ)..1, einNatKernel n u := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [suzukiEin, einNatKernel]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  calc
    suzukiEin (n : ℝ) = (n : ℝ) * ∫ u in (0 : ℝ)..1, suzukiEinKernel (u * (n : ℝ)) := by
      simp [suzukiEin]
    _ = ∫ u in (0 : ℝ)..1, (n : ℝ) * suzukiEinKernel (u * (n : ℝ)) := by
      rw [intervalIntegral.integral_const_mul]
    _ = ∫ u in (0 : ℝ)..1, einNatKernel n u := by
      apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
      intro u hu
      have hu0 : u ≠ 0 := ne_of_gt hu.1
      have hun0 : u * (n : ℝ) ≠ 0 := mul_ne_zero hu0 hn0
      change (n : ℝ) * suzukiEinKernel (u * (n : ℝ)) = einNatKernel n u
      rw [suzukiEinKernel_of_ne hun0]
      simp [einNatKernel, hu0]
      field_simp [hu0, hn0]

private theorem integral_harmonicKernel (n : ℕ) :
    ∫ u in (0 : ℝ)..1, harmonicKernel n u = (harmonic n : ℝ) := by
  calc
    ∫ u in (0 : ℝ)..1, harmonicKernel n u
        = ∫ u in (0 : ℝ)..1, ∑ i ∈ Finset.range n, (1 - u) ^ i := by
            apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
            intro u hu
            have hu0 : u ≠ 0 := ne_of_gt hu.1
            have hneq : 1 - u ≠ (1 : ℝ) := by
              intro h
              apply hu0
              linarith
            simp [harmonicKernel, hu0]
            rw [geom_sum_eq hneq n]
            field_simp [hu0]
            ring
    _ = ∑ i ∈ Finset.range n, ∫ u in (0 : ℝ)..1, (1 - u) ^ i := by
          rw [intervalIntegral.integral_finsetSum]
          intro i hi
          exact ((continuous_const.sub continuous_id).pow i).intervalIntegrable 0 1
    _ = ∑ i ∈ Finset.range n, ((((i + 1 : ℕ) : ℝ)))⁻¹ := by
          apply Finset.sum_congr rfl
          intro i hi
          have hsub :
              ∫ u in (0 : ℝ)..1, (1 - u) ^ i = ∫ u in (0 : ℝ)..1, u ^ i := by
            simpa using
              (intervalIntegral.integral_comp_sub_left (f := fun x : ℝ => x ^ i)
                (a := (0 : ℝ)) (b := 1) (d := 1))
          rw [hsub]
          simp [div_eq_mul_inv]
    _ = (harmonic n : ℝ) := by
          simp [harmonic]

private theorem harmonic_sub_suzukiEin_eq_integral_gapKernel (n : ℕ) :
    (harmonic n : ℝ) - suzukiEin n = ∫ u in (0 : ℝ)..1, gapKernel n u := by
  have hh : IntervalIntegrable (harmonicKernel n) volume 0 1 :=
    (continuous_harmonicKernel n).intervalIntegrable 0 1
  have he : IntervalIntegrable (einNatKernel n) volume 0 1 :=
    (continuous_einNatKernel n).intervalIntegrable 0 1
  calc
    (harmonic n : ℝ) - suzukiEin n
        = (∫ u in (0 : ℝ)..1, harmonicKernel n u) -
            (∫ u in (0 : ℝ)..1, einNatKernel n u) := by
              rw [integral_harmonicKernel n, suzukiEin_nat_eq_integral_einNatKernel n]
    _ = ∫ u in (0 : ℝ)..1, gapKernel n u := by
          rw [← intervalIntegral.integral_sub hh he]
          rfl

private theorem harmonicKernel_eq_quotient {n : ℕ} {u : ℝ} (hu : u ≠ 0) :
    harmonicKernel n u = (1 - (1 - u) ^ n) / u := by
  simp [harmonicKernel, hu]

private theorem einNatKernel_eq_quotient {n : ℕ} {u : ℝ} (hu : u ≠ 0) :
    einNatKernel n u = (1 - Real.exp (-(n : ℝ) * u)) / u := by
  simp [einNatKernel, hu]

private theorem gapKernel_eq_quotient {n : ℕ} {u : ℝ} (hu : u ≠ 0) :
    gapKernel n u = (Real.exp (-(n : ℝ) * u) - (1 - u) ^ n) / u := by
  rw [gapKernel, harmonicKernel_eq_quotient hu, einNatKernel_eq_quotient hu]
  ring

private theorem gapKernel_nonneg {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    0 ≤ gapKernel n u := by
  rcases eq_or_ne u 0 with rfl | hu0
  · simp [gapKernel, harmonicKernel, einNatKernel]
  have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
  have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn_pos)
  have hpow :=
    Real.one_sub_div_pow_le_exp_neg (n := n) (t := (n : ℝ) * u)
      (by nlinarith [hu.2])
  have hmain : (1 - u) ^ n ≤ Real.exp (-(n : ℝ) * u) := by
    convert hpow using 1
    field_simp [hn0]
    ring
  rw [gapKernel_eq_quotient hu0]
  exact div_nonneg (sub_nonneg.mpr hmain) hu.1

private theorem gapKernel_le_aux {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    gapKernel n u ≤ (n : ℝ) * u * Real.exp (-((n - 1 : ℕ) : ℝ) * u) := by
  rcases eq_or_ne u 0 with rfl | hu0
  · simp [gapKernel, harmonicKernel, einNatKernel, hn]
  have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
  have hy_nonneg : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
  have hxy : 1 - u ≤ Real.exp (-u) := by
    simpa using Real.one_sub_le_exp_neg u
  have hxy_nonneg : 0 ≤ Real.exp (-u) - (1 - u) := by linarith
  have hdiff_sq : Real.exp (-u) - (1 - u) ≤ u ^ 2 := by
    have h :=
      Real.abs_exp_sub_one_sub_id_le (x := -u) (by simpa [abs_of_nonneg hu.1] using hu.2)
    have hnonneg : 0 ≤ Real.exp (-u) - 1 - (-u) := by
      linarith [Real.one_sub_le_exp_neg u]
    rw [abs_of_nonneg hnonneg] at h
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm, pow_two] using h
  let x : ℝ := Real.exp (-u)
  let y : ℝ := 1 - u
  let S : ℝ := ∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i)
  have hfactor : x ^ n - y ^ n = (x - y) * S := by
    dsimp [S]
    simpa [x, y, mul_comm] using (geom_sum₂_mul x y n).symm
  have hratio_nonneg : 0 ≤ (x - y) / u := by
    exact div_nonneg (by simpa [x, y] using hxy_nonneg) hu.1
  have hratio_le : (x - y) / u ≤ u := by
    rw [div_le_iff₀ hu_pos]
    simpa [x, y, pow_two] using hdiff_sq
  have hS_nonneg : 0 ≤ S := by
    apply Finset.sum_nonneg
    intro i hi
    apply mul_nonneg
    · exact pow_nonneg (by positivity : 0 ≤ x) _
    · exact pow_nonneg (by simpa [y] using hy_nonneg) _
  have hS_le : S ≤ (n : ℝ) * x ^ (n - 1) := by
    calc
      S ≤ ∑ i ∈ Finset.range n, x ^ i * x ^ (n - 1 - i) := by
            apply Finset.sum_le_sum
            intro i hi
            have hyxpow : y ^ (n - 1 - i) ≤ x ^ (n - 1 - i) := by
              exact pow_le_pow_left₀ (by simpa [y] using hy_nonneg)
                (by simpa [x, y] using hxy) _
            exact mul_le_mul_of_nonneg_left hyxpow (pow_nonneg (by positivity : 0 ≤ x) _)
      _ = (n : ℝ) * x ^ (n - 1) := by
            simpa [S, x, mul_comm, mul_left_comm, mul_assoc] using (geom_sum₂_self x n)
  have hxpow : x ^ n = Real.exp (-(n : ℝ) * u) := by
    simp [x, ← Real.exp_nat_mul, mul_comm]
  rw [gapKernel_eq_quotient hu0, ← hxpow]
  change (x ^ n - y ^ n) / u ≤
    (n : ℝ) * u * Real.exp (-((n - 1 : ℕ) : ℝ) * u)
  have hquot :
      (x ^ n - y ^ n) / u = ((x - y) / u) * S := by
    rw [hfactor]
    field_simp [hu0]
  rw [hquot]
  calc
    ((x - y) / u) * S ≤ u * S := by
      exact mul_le_mul_of_nonneg_right hratio_le hS_nonneg
    _ ≤ u * ((n : ℝ) * x ^ (n - 1)) := by
      exact mul_le_mul_of_nonneg_left hS_le hu.1
    _ = (n : ℝ) * u * Real.exp (-((n - 1 : ℕ) : ℝ) * u) := by
      simp [x, ← Real.exp_nat_mul, mul_comm, mul_assoc]

private theorem harmonic_sub_suzukiEin_nonneg (n : ℕ) :
    0 ≤ (harmonic n : ℝ) - suzukiEin n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [suzukiEin]
  rw [harmonic_sub_suzukiEin_eq_integral_gapKernel n]
  apply intervalIntegral.integral_nonneg zero_le_one
  intro u hu
  exact gapKernel_nonneg hn hu

private theorem harmonic_sub_suzukiEin_le (n : ℕ) (hn : 2 ≤ n) :
    (harmonic n : ℝ) - suzukiEin n ≤ (n : ℝ) / (n - 1 : ℝ) ^ 2 := by
  rw [harmonic_sub_suzukiEin_eq_integral_gapKernel n]
  have hupperInt :
      IntervalIntegrable (fun u : ℝ => (n : ℝ) * u * Real.exp (-((n - 1 : ℕ) : ℝ) * u))
        volume 0 1 := by
    have hcont : Continuous (fun u : ℝ => (n : ℝ) * u * Real.exp (-((n - 1 : ℕ) : ℝ) * u)) := by
      have hlin : Continuous (fun u : ℝ => -((n - 1 : ℕ) : ℝ) * u) :=
        continuous_const.mul continuous_id
      exact (continuous_const.mul continuous_id).mul
        (Real.continuous_exp.comp hlin)
    exact hcont.intervalIntegrable 0 1
  have hmono := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1)
    (f := gapKernel n)
    (g := fun u : ℝ => (n : ℝ) * u * Real.exp (-((n - 1 : ℕ) : ℝ) * u))
    zero_le_one
    ((continuous_gapKernel n).intervalIntegrable 0 1)
    hupperInt
    (fun u hu => gapKernel_le_aux (Nat.one_le_of_lt hn) hu)
  refine hmono.trans ?_
  have hpos_nat : 0 < n - 1 := Nat.sub_pos_of_lt hn
  have hpos : 0 < (((n - 1 : ℕ) : ℝ)) := by exact_mod_cast hpos_nat
  have h_int :
      ∫ u in (0 : ℝ)..1, (n : ℝ) * u * Real.exp (-((n - 1 : ℕ) : ℝ) * u)
        ≤ ∫ u : ℝ in Ioi 0, (n : ℝ) * u * Real.exp (-((n - 1 : ℕ) : ℝ) * u) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact MeasureTheory.integral_mono_measure (volume.restrict_mono_set Ioc_subset_Ioi_self)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hn_nonneg : 0 ≤ (n : ℝ) := by exact_mod_cast (Nat.zero_le n)
        exact mul_nonneg (mul_nonneg hn_nonneg hu.le) (by positivity))
      (by
        have hbase : IntegrableOn
            (fun x : ℝ => x * Real.exp (-((((n - 1 : ℕ) : ℝ)) * x))) (Ioi 0) := by
          simpa [one_mul, Real.rpow_one, sub_eq_add_neg, add_comm, add_left_comm, add_assoc,
            mul_assoc, mul_left_comm, mul_comm] using
            (integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := (1 : ℝ))
              (b := (((n - 1 : ℕ) : ℝ))) (by norm_num) (by norm_num) hpos)
        simpa [mul_assoc, mul_left_comm, mul_comm] using hbase.const_mul (n : ℝ))
  refine h_int.trans ?_
  have h_eq :
      ∫ u : ℝ in Ioi 0, (n : ℝ) * u * Real.exp (-((n - 1 : ℕ) : ℝ) * u)
        = (n : ℝ) * ∫ u : ℝ in Ioi 0, u ^ ((2 : ℝ) - 1) * Real.exp (-((n - 1 : ℕ) : ℝ) * u) := by
    have hfun :
        (fun u : ℝ => (n : ℝ) * u * Real.exp (-((n - 1 : ℕ) : ℝ) * u)) =
          fun u : ℝ => (n : ℝ) * (u * Real.exp (-((n - 1 : ℕ) : ℝ) * u)) := by
      funext u
      ring
    rw [hfun, MeasureTheory.integral_const_mul]
    congr 1
    apply MeasureTheory.integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    norm_num
  rw [h_eq]
  have hgamma :
      ∫ u : ℝ in Ioi 0, u ^ ((2 : ℝ) - 1) * Real.exp (-((n - 1 : ℕ) : ℝ) * u) =
        (1 / (((n - 1 : ℕ) : ℝ))) ^ (2 : ℝ) * Real.Gamma 2 :=
    by
      simpa using
        (Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (2 : ℝ)) (r := (((n - 1 : ℕ) : ℝ)))
          (by positivity) hpos)
  have hgamma' :
      (n : ℝ) * ∫ u : ℝ in Ioi 0, u ^ ((2 : ℝ) - 1) * Real.exp (-((n - 1 : ℕ) : ℝ) * u) =
        (n : ℝ) * ((1 / (((n - 1 : ℕ) : ℝ))) ^ (2 : ℝ) * Real.Gamma 2) := by
    exact congrArg (fun z : ℝ => (n : ℝ) * z) hgamma
  rw [hgamma']
  have hpow : (1 / (((n - 1 : ℕ) : ℝ))) ^ (2 : ℝ) = 1 / (((n - 1 : ℕ) : ℝ)) ^ 2 := by
    have hne : (((n - 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    field_simp [hne]
  have hG : Real.Gamma 2 = 1 := by simp
  rw [hpow, hG]
  have hn1 : 1 ≤ n := le_trans (by decide : 1 ≤ 2) hn
  have hcast : (((n - 1 : ℕ) : ℝ)) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn1]
    ring
  have hfinal : (n : ℝ) * (1 / (((n - 1 : ℕ) : ℝ)) ^ 2 * 1) = (n : ℝ) / ((n : ℝ) - 1) ^ 2 := by
    rw [hcast]
    ring
  simpa [Nat.cast_sub hn1] using hfinal.le

private theorem tendsto_harmonic_sub_suzukiEin : Tendsto
    (fun n : ℕ => (harmonic n : ℝ) - suzukiEin n) atTop (𝓝 0) := by
  apply squeeze_zero'
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact harmonic_sub_suzukiEin_nonneg n
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have hle := harmonic_sub_suzukiEin_le n (by exact_mod_cast hn)
    have hnreal : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hn)
    have hle' : (harmonic n : ℝ) - suzukiEin n ≤ (n : ℝ) / (((n : ℝ) - 1) ^ 2) := by
      simpa [Nat.cast_sub hn.le] using hle
    have hbound : (n : ℝ) / (((n : ℝ) - 1) ^ 2) ≤ (4 : ℝ) / n := by
      have hgt1 : (1 : ℝ) < n := by exact_mod_cast hn
      have hpos1 : 0 < (n : ℝ) - 1 := by linarith
      have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hnreal
      have hsub0 : (n : ℝ) - 1 ≠ 0 := by linarith
      have hineq : (n : ℝ) ^ 2 ≤ 4 * (((n : ℝ) - 1) ^ 2) := by
        have hge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
        have hfac : 0 ≤ ((n : ℝ) - 2) * (3 * (n : ℝ) - 2) := by
          apply mul_nonneg
          · linarith
          · linarith
        nlinarith
      calc
        (n : ℝ) / (((n : ℝ) - 1) ^ 2)
            = (n : ℝ) ^ 2 / ((n : ℝ) * (((n : ℝ) - 1) ^ 2)) := by
                field_simp [hn0]
        _ ≤ (4 * (((n : ℝ) - 1) ^ 2)) / ((n : ℝ) * (((n : ℝ) - 1) ^ 2)) := by
              gcongr
        _ = (4 : ℝ) / n := by
              field_simp [hn0, hsub0]
    calc
      (harmonic n : ℝ) - suzukiEin n ≤ (n : ℝ) / (((n : ℝ) - 1) ^ 2) := hle'
      _ ≤ (4 : ℝ) / n := hbound
  · simpa [div_eq_mul_inv] using
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (4 : ℝ))

private theorem tendsto_suzukiEin_sub_log_nat :
    Tendsto (fun n : ℕ => suzukiEin n - Real.log n) atTop
      (𝓝 Real.eulerMascheroniConstant) := by
  have hharm : Tendsto (fun n : ℕ => (harmonic n : ℝ) - Real.log n) atTop
      (𝓝 Real.eulerMascheroniConstant) :=
    Real.tendsto_harmonic_sub_log
  have hgap : Tendsto (fun n : ℕ => -((harmonic n : ℝ) - suzukiEin n)) atTop (𝓝 0) :=
    by simpa using tendsto_harmonic_sub_suzukiEin.neg
  have hadd : Tendsto
      (fun n : ℕ => ((harmonic n : ℝ) - Real.log n) + -((harmonic n : ℝ) - suzukiEin n))
      atTop (𝓝 Real.eulerMascheroniConstant) := by
    simpa using hharm.add hgap
  refine hadd.congr' ?_
  filter_upwards with n
  ring

private theorem tendsto_suzukiEin_sub_log :
    Tendsto (fun x : ℝ => suzukiEin x - Real.log x) atTop
      (𝓝 Real.eulerMascheroniConstant) := by
  let g : ℝ → ℝ := suzukiEin - Real.log
  have hinterior : interior (Ici (1 : ℝ)) = Ioi 1 := interior_Ici
  have hg_cont : ContinuousOn g (Ici 1) := by
    exact continuous_suzukiEin.continuousOn.sub
      (Real.continuousOn_log.mono fun x hx => (zero_lt_one.trans_le hx).ne')
  have hg_diff : DifferentiableOn ℝ g (interior (Ici (1 : ℝ))) := by
    intro x hx
    rw [hinterior] at hx
    have hx0 : x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hx)
    exact ((hasDerivAt_suzukiEin (x := x)).sub
      (Real.hasDerivAt_log hx0)).differentiableAt.differentiableWithinAt
  have hg_deriv_nonpos : ∀ x ∈ interior (Ici (1 : ℝ)), deriv g x ≤ 0 := by
    intro x hx
    rw [hinterior] at hx
    have hx0 : x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hx)
    have hxpos : 0 < x := zero_lt_one.trans hx
    have hderiv := (hasDerivAt_suzukiEin (x := x)).sub (Real.hasDerivAt_log hx0)
    have hvalue : suzukiEinKernel x - x⁻¹ = -(Real.exp (-x) / x) := by
      rw [suzukiEinKernel_of_ne hx0]
      field_simp [hx0]
      ring
    have hderiv' : HasDerivAt g (suzukiEinKernel x - x⁻¹) x := by
      simpa [g] using hderiv
    have hderiv_eq : deriv g x = suzukiEinKernel x - x⁻¹ := hderiv'.deriv
    rw [hderiv_eq, hvalue]
    exact neg_nonpos.mpr (div_nonneg (by positivity) hxpos.le)
  have hg_anti : AntitoneOn g (Ici 1) :=
    antitoneOn_of_deriv_nonpos (convex_Ici (1 : ℝ)) hg_cont hg_diff hg_deriv_nonpos
  have hupper : Tendsto (fun x : ℝ => g (⌊x⌋₊ : ℝ)) atTop (𝓝 Real.eulerMascheroniConstant) := by
    refine (tendsto_suzukiEin_sub_log_nat.comp tendsto_nat_floor_atTop).congr' ?_
    filter_upwards with x
    simp [g]
  have hlower : Tendsto (fun x : ℝ => g ((⌊x⌋₊ : ℝ) + 1)) atTop (𝓝 Real.eulerMascheroniConstant) := by
    have hshift : Tendsto (fun x : ℝ => ⌊x⌋₊ + 1) atTop atTop :=
      (tendsto_add_atTop_nat 1).comp tendsto_nat_floor_atTop
    refine (tendsto_suzukiEin_sub_log_nat.comp hshift).congr' ?_
    filter_upwards with x
    simp [g, Nat.cast_add]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (f := fun x : ℝ => g x)
    (g := fun x : ℝ => g ((⌊x⌋₊ : ℝ) + 1))
    (h := fun x : ℝ => g (⌊x⌋₊ : ℝ))
    hlower hupper ?_ ?_
  · filter_upwards [Ioi_mem_atTop (1 : ℝ)] with x hx
    have hx1 : (1 : ℝ) < x := hx
    have hx_mem : x ∈ Ici (1 : ℝ) := by exact hx1.le
    have hceil_mem : ((⌊x⌋₊ : ℝ) + 1) ∈ Ici (1 : ℝ) := by
      show (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) + 1
      have hfloor_nonneg : 0 ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast (Nat.zero_le ⌊x⌋₊)
      linarith
    have hx_le : x ≤ (⌊x⌋₊ : ℝ) + 1 := by
      exact (Nat.lt_floor_add_one x).le
    exact hg_anti hx_mem hceil_mem hx_le
  · filter_upwards [Ioi_mem_atTop (1 : ℝ)] with x hx
    have hx1 : (1 : ℝ) < x := hx
    have hfloor_mem : (⌊x⌋₊ : ℝ) ∈ Ici (1 : ℝ) := by
      show (1 : ℝ) ≤ (⌊x⌋₊ : ℝ)
      exact_mod_cast (Nat.one_le_floor_iff x).2 hx1.le
    have hx_mem : x ∈ Ici (1 : ℝ) := by exact hx1.le
    have hfloor_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (show 0 ≤ x by linarith)
    exact hg_anti hfloor_mem hx_mem hfloor_le

theorem suzukiEinEulerTailAsymptotic_proof : SuzukiEinEulerTailAsymptotic := by
  let g : ℝ → ℝ := suzukiEin - Real.log
  have hg : Tendsto g atTop (𝓝 Real.eulerMascheroniConstant) := tendsto_suzukiEin_sub_log
  have hexp : Tendsto (fun x : ℝ => Real.exp (-g x)) atTop
      (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) :=
    Real.continuous_exp.continuousAt.tendsto.comp hg.neg
  refine hexp.congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x hx
  simp [g, sub_eq_add_neg, add_comm]
  calc
    Real.exp (Real.log x + -suzukiEin x)
        = Real.exp (Real.log x) * Real.exp (-suzukiEin x) := by rw [Real.exp_add]
    _ = x * Real.exp (-suzukiEin x) := by simp [Real.exp_log hx]

theorem suzukiStandardUpperAdjoint_one_eq_exp_neg_eulerMascheroni_unconditional :
    suzukiStandardUpperAdjoint 1 =
      Real.exp (-Real.eulerMascheroniConstant) :=
  suzukiStandardUpperAdjoint_one_eq_exp_neg_eulerMascheroni
    suzukiEinEulerTailAsymptotic_proof

end

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.JurkatRichert.JurkatRichert1965ChenDelayAsymptotic
section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

def jr1965DelaySum (u : ℝ) : ℝ := jr1965F u + jr1965f u

theorem continuousOn_jr1965DelaySum :
    ContinuousOn jr1965DelaySum (Ici 1) :=
  (continuousOn_jr1965F.add continuousOn_jr1965f).mono
    (fun u hu => by
      change 0 < u
      have hu' : 1 ≤ u := hu
      linarith)

theorem jr1965DelaySum_initial {u : ℝ} (hu : u ≤ 2) :
    jr1965DelaySum u = jr1965DelayConstant / u := by
  simp only [add_zero, jr1965DelaySum, jr1965F_initial hu, jr1965f_initial hu,
    jr1965DelayConstant]

theorem jr1965DelaySum_integral_recurrence (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) :
    b * jr1965DelaySum b - a * jr1965DelaySum a =
      ∫ t in a..b, jr1965DelaySum (t - 1) := by
  have hshift : MapsTo (fun t : ℝ => t - 1) (uIcc a b) (Ioi 0) := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    change 0 < t - 1
    linarith only [ha, ht.1]
  have hiF : IntervalIntegrable (fun t => jr1965F (t - 1)) volume a b :=
    (continuousOn_jr1965F.comp
      (continuousOn_id.sub continuousOn_const) hshift).intervalIntegrable
  have hif : IntervalIntegrable (fun t => jr1965f (t - 1)) volume a b :=
    (continuousOn_jr1965f.comp
      (continuousOn_id.sub continuousOn_const) hshift).intervalIntegrable
  simp only [jr1965DelaySum, intervalIntegral.integral_add hiF hif]
  linarith [jr1965F_integral_recurrence ha hab, jr1965f_integral_recurrence ha hab]

theorem norm_jr1965DelaySum_le {u : ℝ} (hu : 1 ≤ u) :
    ‖jr1965DelaySum u‖ ≤ 2 * jr1965DelayConstant := by
  unfold jr1965DelaySum
  rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg
    (jr1965F_pos (by linarith : 0 < u)).le (jr1965f_nonneg (by linarith : 0 < u)))]
  linarith [jr1965F_le_delayConstant hu, jr1965f_le_delayConstant hu]

theorem jr1965DelaySum_adjoint_pairing_two :
    upperSourcePairingFor jr1965DelaySum suzukiStandardUpperAdjoint 2 = 2 := by
  have hpos : ∀ t ∈ uIcc (1 : ℝ) 2, 0 < t := by
    intro t ht
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht
    linarith only [ht.1]
  have hpcont : ContinuousOn suzukiStandardUpperAdjoint (Ioi 0) :=
    fun _ hs => (suzukiStandardUpperAdjoint_hasDerivAt_dde hs).continuousAt.continuousWithinAt
  have hint : IntervalIntegrable
      (fun t => suzukiStandardUpperAdjoint (t + 1) / t) volume 1 2 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div
    · apply hpcont.comp (continuousOn_id.add continuousOn_const)
      intro t ht
      exact add_pos (hpos t ht) zero_lt_one
    · exact continuousOn_id
    · intro t ht
      exact (hpos t ht).ne'
  have heval := integral_upperAdjoint_shift_div_eq_sub
    (p := suzukiStandardUpperAdjoint)
    (fun t ht => suzukiStandardUpperAdjoint_hasDerivAt_dde (hpos t ht)) hint
  have hi :
      (∫ t in (1 : ℝ)..2, suzukiStandardUpperAdjoint (t + 1) * jr1965DelaySum t) =
        jr1965DelayConstant * (suzukiStandardUpperAdjoint 1 -
          suzukiStandardUpperAdjoint 2) := by
    rw [← heval, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht
    dsimp only
    rw [jr1965DelaySum_initial ht.2]
    ring
  unfold upperSourcePairingFor
  rw [show (2 : ℝ) - 1 = 1 by norm_num, hi, jr1965DelaySum_initial le_rfl]
  calc
    _ = jr1965DelayConstant * suzukiStandardUpperAdjoint 1 := by ring
    _ = 2 := by
      rw [suzukiStandardUpperAdjoint_one_eq_exp_neg_eulerMascheroni_unconditional,
        jr1965DelayConstant, mul_assoc, ← Real.exp_add]
      simp

theorem jr1965DelaySum_adjoint_pairing_eq_two {u : ℝ} (hu : 2 ≤ u) :
    upperSourcePairingFor jr1965DelaySum suzukiStandardUpperAdjoint u = 2 := by
  rw [upperSourcePairing_eq_of_integralDDE continuousOn_jr1965DelaySum
    jr1965DelaySum_integral_recurrence
    (fun s hs => suzukiStandardUpperAdjoint_hasDerivAt_dde (by linarith))
    (x := 2) le_rfl hu]
  exact jr1965DelaySum_adjoint_pairing_two

theorem tendsto_jr1965DelaySum_adjoint_window :
    Tendsto (fun s : ℝ => ∫ t in (s - 1)..s,
      suzukiStandardUpperAdjoint (t + 1) * jr1965DelaySum t) atTop (𝓝 0) := by
  have hp := suzukiStandardUpperAdjoint_scaledTail
  unfold SuzukiStandardUpperAdjointScaledTail at hp
  rw [Metric.tendsto_atTop] at hp ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hp 1 zero_lt_one
  let A := jr1965DelayConstant
  have hA : 0 < A := by dsimp [A, jr1965DelayConstant]; positivity
  refine ⟨max N (max 2 ((4 * A + 1) / ε)), ?_⟩
  intro s hs
  have hsN : N ≤ s := (le_max_left _ _).trans hs
  have hs2 : 2 ≤ s := (le_max_left _ _).trans ((le_max_right _ _).trans hs)
  have hse : (4 * A + 1) / ε ≤ s :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hs)
  have hspos : 0 < s := by linarith
  rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs]
  apply lt_of_le_of_lt
    (intervalIntegral.norm_integral_le_of_norm_le_const (C := 4 * A / s) ?_)
  · rw [show |s - (s - 1)| = 1 by
      rw [show s - (s - 1) = 1 by ring]
      norm_num, mul_one]
    apply (div_lt_iff₀ hspos).2
    have h := (div_le_iff₀ hε).1 hse
    nlinarith
  · intro t ht
    rw [uIoc_of_le (by linarith : s - 1 ≤ s)] at ht
    have htS : s ≤ t + 1 := by linarith [ht.1]
    have htpos : 0 < t + 1 := hspos.trans_le htS
    have hpb := hN (t + 1) (hsN.trans htS)
    have hqnorm : ‖(t + 1) * suzukiStandardUpperAdjoint (t + 1)‖ ≤ 2 := by
      rw [Real.dist_eq, abs_sub_lt_iff] at hpb
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hpb.1, hpb.2]
    have hPnorm := norm_jr1965DelaySum_le (u := t) (by linarith [ht.1])
    rw [show suzukiStandardUpperAdjoint (t + 1) =
        ((t + 1) * suzukiStandardUpperAdjoint (t + 1)) / (t + 1) by field_simp]
    rw [norm_mul, norm_div, Real.norm_eq_abs (t + 1), abs_of_pos htpos]
    calc
      _ ≤ 2 / (t + 1) * (2 * A) := by gcongr
      _ ≤ 2 / s * (2 * A) := by gcongr
      _ = 4 * A / s := by ring

theorem jr1965CommonLimit_eq_one : jr1965CommonLimit = 1 := by
  have hP : Tendsto jr1965DelaySum atTop (𝓝 (2 * jr1965CommonLimit)) := by
    unfold jr1965DelaySum
    simpa only [two_mul] using
      tendsto_jr1965F_commonLimit.add tendsto_jr1965f_commonLimit
  have hp := suzukiStandardUpperAdjoint_scaledTail
  unfold SuzukiStandardUpperAdjointScaledTail at hp
  have hpair : Tendsto
      (upperSourcePairingFor jr1965DelaySum suzukiStandardUpperAdjoint)
      atTop (𝓝 (2 * jr1965CommonLimit)) := by
    unfold upperSourcePairingFor
    simpa only [one_mul, add_zero] using
      (hp.mul hP).add tendsto_jr1965DelaySum_adjoint_window
  have hconst : Tendsto
      (upperSourcePairingFor jr1965DelaySum suzukiStandardUpperAdjoint)
      atTop (𝓝 2) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with u hu
    exact (jr1965DelaySum_adjoint_pairing_eq_two hu).symm
  have := tendsto_nhds_unique hpair hconst
  linarith

theorem jr1965f_le_one {u : ℝ} (hu : 1 ≤ u) : jr1965f u ≤ 1 := by
  simpa only [jr1965CommonLimit_eq_one] using jr1965f_le_commonLimit hu

theorem one_le_jr1965F {u : ℝ} (hu : 1 ≤ u) : 1 ≤ jr1965F u := by
  simpa only [jr1965CommonLimit_eq_one] using commonLimit_le_jr1965F hu

theorem abs_jr1965F_sub_one_le_exp {u : ℝ} (hu : 1 ≤ u) :
    |jr1965F u - 1| ≤ jr1965DelayConstant * Real.exp 2 * Real.exp (-u) := by
  simpa only [jr1965CommonLimit_eq_one] using abs_jr1965F_sub_commonLimit_le_exp hu

theorem abs_jr1965f_sub_one_le_exp {u : ℝ} (hu : 1 ≤ u) :
    |jr1965f u - 1| ≤ jr1965DelayConstant * Real.exp 2 * Real.exp (-u) := by
  simpa only [jr1965CommonLimit_eq_one] using abs_jr1965f_sub_commonLimit_le_exp hu

end MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

end
end

-- Source: MathlibNt.SieveTheory.LinearSieve.JurkatRichert.JurkatRichert1965Section13HatSource
section

noncomputable section

open Set Filter
open scoped Topology

namespace MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

open SwitchingPrinciple.SuzukiLemma144KappaOne

private theorem delayConstant_pos : 0 < jr1965DelayConstant := by
  unfold jr1965DelayConstant
  positivity

def jr1965HatPlus (s : ℝ) : ℝ :=
  if s ≤ 3 then 1 / s ^ 2
  else (jr1965F s - jr1965f (s - 1)) / (jr1965DelayConstant * s)

def jr1965HatMinus (s : ℝ) : ℝ :=
  if s ≤ 2 then 2 / s ^ 2
  else (jr1965F (s - 1) - jr1965f s) / (jr1965DelayConstant * s)

def jr1965Section13HatLayers : Section13HatLayers where
  betaHat := 2
  Tplus := jr1965HatPlus
  Tminus := jr1965HatMinus

theorem jr1965HatPlus_eq {s : ℝ} (hs : 1 < s) :
    jr1965HatPlus s =
      (jr1965F s - jr1965f (s - 1)) / (jr1965DelayConstant * s) := by
  unfold jr1965HatPlus
  split_ifs with h
  · rw [jr1965F_eq_of_le_three h, jr1965f_initial (by linarith)]
    change 1 / s ^ 2 =
      (jr1965DelayConstant / s - 0) / (jr1965DelayConstant * s)
    field_simp [ne_of_gt delayConstant_pos, ne_of_gt (show 0 < s by linarith)]
    ring
  · rfl

theorem jr1965HatMinus_eq {s : ℝ} (hs : 2 ≤ s) :
    jr1965HatMinus s =
      (jr1965F (s - 1) - jr1965f s) / (jr1965DelayConstant * s) := by
  unfold jr1965HatMinus
  split_ifs with h
  · have he : s = 2 := le_antisymm h hs
    subst s
    rw [jr1965f_initial (by norm_num), jr1965F_eq_of_le_three (by norm_num)]
    change 2 / (2 : ℝ) ^ 2 =
      (jr1965DelayConstant / (2 - 1) - 0) / (jr1965DelayConstant * 2)
    field_simp [ne_of_gt delayConstant_pos]
    ring
  · rfl

theorem jr1965HatPlus_pos {s : ℝ} (hs : 0 < s) : 0 < jr1965HatPlus s := by
  unfold jr1965HatPlus
  split_ifs with h
  · positivity
  · exact div_pos (sub_pos.mpr (jr1965f_sub_one_lt_jr1965F (by linarith)))
      (mul_pos delayConstant_pos hs)

theorem jr1965HatMinus_pos {s : ℝ} (hs : 0 < s) : 0 < jr1965HatMinus s := by
  unfold jr1965HatMinus
  split_ifs with h
  · positivity
  · apply div_pos _ (mul_pos delayConstant_pos hs)
    exact sub_pos.mpr ((jr1965f_lt_jr1965F hs).trans_le
      (antitoneOn_jr1965F (by change 0 < s - 1; linarith) hs (by linarith)))

private theorem continuousOn_hat_piecewise {b c : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici b)) (he : c / b ^ 2 = g b) :
    ContinuousOn (fun s : ℝ => if s ≤ b then c / s ^ 2 else g s) (Ioi 0) := by
  apply ContinuousOn.if
  · intro x hx
    have hxb : x = b := by
      have : x ∈ frontier (Iic b) := hx.2
      simpa only [frontier_Iic, mem_singleton_iff] using this
    simpa [hxb] using he
  · exact (continuousOn_const.div (continuousOn_id.pow 2)
      (fun x hx => pow_ne_zero 2 (ne_of_gt hx))).mono inter_subset_left
  · apply hg.mono
    intro x hx
    have : x ∈ closure (Ioi b) := by
      convert hx.2 using 2
      ext a
      simp
    simpa only [closure_Ioi, mem_Ici] using this

theorem continuousOn_jr1965HatPlus : ContinuousOn jr1965HatPlus (Ioi 0) := by
  apply continuousOn_hat_piecewise
  · apply ContinuousOn.div
    · apply (continuousOn_jr1965F.mono (fun x hx => by
        change 0 < x; change 3 ≤ x at hx; linarith)).sub
      exact continuousOn_jr1965f.comp (continuousOn_id.sub continuousOn_const)
        (fun x hx => by change 0 < x - 1; change 3 ≤ x at hx; linarith)
    · exact continuousOn_const.mul continuousOn_id
    · intro x hx
      exact mul_ne_zero (ne_of_gt delayConstant_pos) (by
        change 3 ≤ x at hx; linarith)
  · simpa [jr1965HatPlus] using (jr1965HatPlus_eq (s := 3) (by norm_num))

theorem continuousOn_jr1965HatMinus : ContinuousOn jr1965HatMinus (Ioi 0) := by
  apply continuousOn_hat_piecewise
  · apply ContinuousOn.div
    · apply ContinuousOn.sub
      · exact continuousOn_jr1965F.comp (continuousOn_id.sub continuousOn_const)
          (fun x hx => by change 0 < x - 1; change 2 ≤ x at hx; linarith)
      · exact continuousOn_jr1965f.mono (fun x hx => by
          change 0 < x; change 2 ≤ x at hx; linarith)
    · exact continuousOn_const.mul continuousOn_id
    · intro x hx
      exact mul_ne_zero (ne_of_gt delayConstant_pos) (by
        change 2 ≤ x at hx; linarith)
  · simpa [jr1965HatMinus] using (jr1965HatMinus_eq (s := 2) (by norm_num))

theorem hasDerivAt_jr1965F_hat {s : ℝ} (hs : 0 < s) :
    HasDerivAt jr1965F (-jr1965DelayConstant * jr1965HatPlus s) s := by
  by_cases h : 2 < s
  · rw [jr1965HatPlus_eq (by linarith)]
    apply (hasDerivAt_jr1965F h).congr_deriv
    field_simp [ne_of_gt delayConstant_pos, ne_of_gt hs]
    ring
  · have hd := (hasDerivAt_const s jr1965DelayConstant).div
      (hasDerivAt_id s) (ne_of_gt hs)
    have he : jr1965F =ᶠ[𝓝 s] (fun x : ℝ => jr1965DelayConstant / x) := by
      filter_upwards [eventually_lt_nhds (show s < 3 by linarith)] with x hx
      exact jr1965F_eq_of_le_three hx.le
    apply (hd.congr_of_eventuallyEq he).congr_deriv
    simp only [jr1965HatPlus, if_pos (show s ≤ 3 by linarith), id_eq]
    ring

theorem hasDerivAt_jr1965f_hat {s : ℝ} (hs : 2 < s) :
    HasDerivAt jr1965f (jr1965DelayConstant * jr1965HatMinus s) s := by
  rw [jr1965HatMinus_eq hs.le]
  apply (hasDerivAt_jr1965f hs).congr_deriv
  field_simp [ne_of_gt delayConstant_pos, ne_of_gt (show 0 < s by linarith)]

theorem hasDerivAt_weighted_jr1965HatPlus {s : ℝ} (hs : 3 < s) :
    HasDerivAt (fun x => x ^ 2 * jr1965HatPlus x)
      (-s * jr1965HatMinus (s - 1)) s := by
  have hdF := hasDerivAt_mul_jr1965F (show 2 < s by linarith)
  have hdf := (hasDerivAt_jr1965f_hat (show 2 < s - 1 by linarith)).comp s
    ((hasDerivAt_id s).sub_const 1)
  have hd := (hdF.sub ((hasDerivAt_id s).mul hdf)).div_const jr1965DelayConstant
  have he : (fun x => x ^ 2 * jr1965HatPlus x) =ᶠ[𝓝 s]
      (fun x => (x * jr1965F x - x * jr1965f (x - 1)) / jr1965DelayConstant) := by
    filter_upwards [eventually_gt_nhds (show 1 < s by linarith)] with x hx
    rw [jr1965HatPlus_eq hx]
    field_simp [ne_of_gt delayConstant_pos, ne_of_gt (show 0 < x by linarith)]
  apply (hd.congr_of_eventuallyEq he).congr_deriv
  dsimp
  field_simp [ne_of_gt delayConstant_pos]
  ring

theorem hasDerivAt_weighted_jr1965HatMinus {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun x => x ^ 2 * jr1965HatMinus x)
      (-s * jr1965HatPlus (s - 1)) s := by
  have hdF := (hasDerivAt_jr1965F_hat (show 0 < s - 1 by linarith)).comp s
    ((hasDerivAt_id s).sub_const 1)
  have hdf := hasDerivAt_mul_jr1965f hs
  have hd := (((hasDerivAt_id s).mul hdF).sub hdf).div_const jr1965DelayConstant
  have he : (fun x => x ^ 2 * jr1965HatMinus x) =ᶠ[𝓝 s]
      (fun x => (x * jr1965F (x - 1) - x * jr1965f x) / jr1965DelayConstant) := by
    filter_upwards [eventually_gt_nhds hs] with x hx
    rw [jr1965HatMinus_eq hx.le]
    field_simp [ne_of_gt delayConstant_pos, ne_of_gt (show 0 < x by linarith)]
  apply (hd.congr_of_eventuallyEq he).congr_deriv
  dsimp
  field_simp [ne_of_gt delayConstant_pos]
  ring

private theorem abs_delay_sub_shift_le {g h : ℝ → ℝ}
    (hg : ∀ u, 1 ≤ u →
      |g u - 1| ≤ jr1965DelayConstant * Real.exp 2 * Real.exp (-u))
    (hh : ∀ u, 1 ≤ u →
      |h u - 1| ≤ jr1965DelayConstant * Real.exp 2 * Real.exp (-u))
    {s : ℝ} (hs : 2 ≤ s) :
    |g s - h (s - 1)| ≤
      jr1965DelayConstant * (Real.exp 2 * (1 + Real.exp 1)) * Real.exp (-s) := by
  calc
    |g s - h (s - 1)| = |(g s - 1) - (h (s - 1) - 1)| := by congr 1; ring
    _ ≤ |g s - 1| + |h (s - 1) - 1| := by
      simpa only [sub_zero, zero_sub, abs_neg] using
        (abs_sub_le (g s - 1) 0 (h (s - 1) - 1))
    _ ≤ jr1965DelayConstant * Real.exp 2 * Real.exp (-s) +
        jr1965DelayConstant * Real.exp 2 * Real.exp (-(s - 1)) := by
      exact add_le_add (hg s (by linarith)) (hh (s - 1) (by linarith))
    _ = _ := by
      rw [show -(s - 1) = -s + 1 by ring, Real.exp_add]
      ring

private theorem div_delay_exp_bound {n s : ℝ} (hs : 2 ≤ s)
    (hn : |n| ≤ jr1965DelayConstant *
      (Real.exp 2 * (1 + Real.exp 1)) * Real.exp (-s)) :
    |n / (jr1965DelayConstant * s)| ≤
      (Real.exp 2 * (1 + Real.exp 1)) * Real.exp (-s) := by
  have hC : 0 ≤ (Real.exp 2 * (1 + Real.exp 1)) * Real.exp (-s) := by positivity
  rw [abs_div, abs_of_pos (mul_pos delayConstant_pos (by linarith))]
  apply (div_le_iff₀ (mul_pos delayConstant_pos (by linarith))).2
  calc
    |n| ≤ jr1965DelayConstant * ((Real.exp 2 * (1 + Real.exp 1)) * Real.exp (-s)) :=
      hn.trans_eq (by ring)
    _ ≤ (jr1965DelayConstant * ((Real.exp 2 * (1 + Real.exp 1)) * Real.exp (-s))) *
        s := le_mul_of_one_le_right (mul_nonneg delayConstant_pos.le hC) (by linarith)
    _ = _ := by ring

theorem abs_jr1965HatPlus_le_exp {s : ℝ} (hs : 2 ≤ s) :
    |jr1965HatPlus s| ≤ (Real.exp 2 * (1 + Real.exp 1)) * Real.exp (-s) := by
  rw [jr1965HatPlus_eq (by linarith)]
  exact div_delay_exp_bound hs (abs_delay_sub_shift_le
    (fun _ hu => abs_jr1965F_sub_one_le_exp hu)
    (fun _ hu => abs_jr1965f_sub_one_le_exp hu) hs)

theorem abs_jr1965HatMinus_le_exp {s : ℝ} (hs : 2 ≤ s) :
    |jr1965HatMinus s| ≤ (Real.exp 2 * (1 + Real.exp 1)) * Real.exp (-s) := by
  rw [jr1965HatMinus_eq hs]
  apply div_delay_exp_bound hs
  rw [abs_sub_comm]
  exact abs_delay_sub_shift_le
    (fun _ hu => abs_jr1965f_sub_one_le_exp hu)
    (fun _ hu => abs_jr1965F_sub_one_le_exp hu) hs

theorem jr1965Section13HatLayers_exponentialDecay :
    Section13HatExponentialDecay jr1965Section13HatLayers := by
  intro sign
  refine ⟨Real.exp 2 * (1 + Real.exp 1), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with s hs
  cases sign
  · exact abs_jr1965HatPlus_le_exp hs
  · exact abs_jr1965HatMinus_le_exp hs

theorem tendsto_weighted_jr1965Section13HatLayers (sign : ErrorSign) :
    Tendsto (weightedHat jr1965Section13HatLayers sign) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := jr1965Section13HatLayers_exponentialDecay sign
  have hlim := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul C
  simp only [mul_zero] at hlim
  apply squeeze_zero_norm' _ hlim
  filter_upwards [hC] with s hs
  rw [Real.norm_eq_abs, weightedHat, abs_mul, abs_of_nonneg (sq_nonneg s)]
  calc
    s ^ 2 * |jr1965Section13HatLayers.T sign s| ≤
        s ^ 2 * (C * Real.exp (-s)) := mul_le_mul_of_nonneg_left hs (sq_nonneg s)
    _ = C * (s ^ 2 * Real.exp (-s)) := by ring

theorem jr1965Section13HatSourceContract :
    Section13HatSourceContract jr1965Section13HatLayers where
  betaHat_eq := rfl
  beta_gt_one := by norm_num
  continuous := by
    intro sign
    cases sign
    · exact continuousOn_jr1965HatPlus
    · exact continuousOn_jr1965HatMinus
  positive := by
    intro sign s hs
    cases sign
    · exact jr1965HatPlus_pos hs
    · exact jr1965HatMinus_pos hs
  initial_plus := by
    intro s hs hs3
    change s ^ 2 * jr1965HatPlus s = 2 - 1
    rw [jr1965HatPlus, if_pos (show s ≤ 3 by linarith)]
    field_simp
    norm_num
  initial_minus := by
    intro s hs hs2
    change s ^ 2 * jr1965HatMinus s = 2
    rw [jr1965HatMinus, if_pos hs2]
    field_simp
  dde := by
    intro sign s hs
    cases sign
    · exact hasDerivAt_weighted_jr1965HatPlus (by norm_num [ErrorSign.epsilon] at hs ⊢; exact hs)
    · exact hasDerivAt_weighted_jr1965HatMinus (by simpa [ErrorSign.epsilon] using hs)
  weighted_tendsto_zero := tendsto_weighted_jr1965Section13HatLayers
  t5 := jr1965Section13HatLayers_exponentialDecay

end MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

end
end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiChenParameterBridge
section

open scoped BigOperators
open Finset

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

noncomputable def chenLevel (N : ℕ) (ε : ℝ) : ℕ :=
  ⌊(N : ℝ) ^ (1 / 2 - ε)⌋₊ + 1

def chenS (ε : ℝ) : ℝ := 5 - 10 * ε

noncomputable def chenZ (N : ℕ) (ε : ℝ) : ℕ :=
  ⌈(chenLevel N ε : ℝ) ^ (1 / chenS ε)⌉₊

theorem lt_cast_floor_add_one (x : ℝ) :
    x < (⌊x⌋₊ + 1 : ℕ) := by
  exact_mod_cast Nat.lt_floor_add_one x

theorem chen_exponent_div_s {ε : ℝ} (hε : ε < 1 / 2) :
    (1 / 2 - ε) * (1 / chenS ε) = 1 / 10 := by
  have ha : 1 / 2 - ε ≠ 0 := ne_of_gt (sub_pos.mpr hε)
  have hs_eq : chenS ε = 10 * (1 / 2 - ε) := by
    unfold chenS
    ring
  rw [hs_eq]
  have hden : 1 - 2 * ε ≠ 0 := by linarith
  field_simp [ha, hden]

noncomputable def chenSigmaThreshold : ℝ :=
  Real.exp (max ((5 : ℝ) ^ (16 : ℕ)) (Real.exp 1))

theorem chenS_le_sourceSigma_sixteen
    {D ε : ℝ} (hε0 : 0 ≤ ε) (hD : chenSigmaThreshold ≤ D) :
    chenS ε ≤ sourceSigma D 16 := by
  let B : ℝ := max ((5 : ℝ) ^ (16 : ℕ)) (Real.exp 1)
  have hBpos : 0 < B := (Real.exp_pos 1).trans_le (le_max_right _ _)
  have hDpos : 0 < D := (Real.exp_pos B).trans_le (by simpa [chenSigmaThreshold, B] using hD)
  have hlogD : B ≤ Real.log D := by
    apply (Real.le_log_iff_exp_le hDpos).2
    simpa [chenSigmaThreshold, B] using hD
  have hlogDpos : 0 < Real.log D := hBpos.trans_le hlogD
  have hfivepow : (5 : ℝ) ^ (16 : ℕ) ≤ Real.log D :=
    (le_max_left _ _).trans hlogD
  have hroot : (5 : ℝ) ≤ (Real.log D) ^ (1 / (16 : ℝ)) := by
    rw [show (1 / (16 : ℝ)) = (16 : ℝ)⁻¹ by ring]
    rw [Real.le_rpow_inv_iff_of_pos (by norm_num) hlogDpos.le (by norm_num)]
    simpa [Real.rpow_natCast] using hfivepow
  have hDle : D ≤ 27 * D := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 27) hDpos.le
  have hlogmono : Real.log D ≤ Real.log (27 * D) :=
    Real.log_le_log hDpos hDle
  have hexp_le_inner : Real.exp 1 ≤ Real.log (27 * D) :=
    (le_max_right _ _).trans (hlogD.trans hlogmono)
  have hloglog : 1 ≤ Real.log (Real.log (27 * D)) := by
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) hexp_le_inner)]
    exact hexp_le_inner
  have hs5 : chenS ε ≤ 5 := by unfold chenS; linarith
  unfold sourceSigma
  have hroot0 : 0 ≤ (Real.log D) ^ (1 / (16 : ℝ)) :=
    Real.rpow_nonneg hlogDpos.le _
  apply hs5.trans (hroot.trans _)
  simpa only [one_mul, mul_comm] using mul_le_mul_of_nonneg_right hloglog hroot0

theorem exists_chen_floor_level_sourceSigma_gate :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ ε : ℝ, 0 ≤ ε → ε < 1 / 10 →
      chenS ε ≤ sourceSigma (chenLevel N ε : ℝ) 16 := by
  let B : ℝ := max ((5 : ℝ) ^ (16 : ℕ)) (Real.exp 1)
  let X : ℝ := Real.exp ((5 / 2 : ℝ) * B)
  refine ⟨⌈X⌉₊, ?_⟩
  intro N hN ε hε0 hε
  have hXN : X ≤ (N : ℝ) := (Nat.ceil_le.mp hN)
  have hXpos : 0 < X := Real.exp_pos _
  have hNpos : 0 < (N : ℝ) := hXpos.trans_le hXN
  have hlogN : (5 / 2 : ℝ) * B ≤ Real.log (N : ℝ) := by
    exact (Real.le_log_iff_exp_le hNpos).2 hXN
  let a : ℝ := 1 / 2 - ε
  have ha : 2 / 5 ≤ a := by dsimp [a]; linarith
  have hN1 : 1 ≤ (N : ℝ) := by
    have hBpos : 0 < B := (Real.exp_pos 1).trans_le (le_max_right _ _)
    have : 0 < (5 / 2 : ℝ) * B := mul_pos (by norm_num) hBpos
    exact (Real.one_lt_exp_iff.mpr this).le.trans hXN
  have hpowmono : (N : ℝ) ^ (2 / 5 : ℝ) ≤ (N : ℝ) ^ a :=
    Real.rpow_le_rpow_of_exponent_le hN1 ha
  have hbase : Real.exp B ≤ (N : ℝ) ^ (2 / 5 : ℝ) := by
    rw [Real.rpow_def_of_pos hNpos]
    rw [Real.exp_le_exp]
    nlinarith [hlogN]
  have hfloor : (N : ℝ) ^ a < (chenLevel N ε : ℝ) := by
    simpa [chenLevel, a] using lt_cast_floor_add_one ((N : ℝ) ^ a)
  apply chenS_le_sourceSigma_sixteen hε0
  have : Real.exp B < (chenLevel N ε : ℝ) := hbase.trans_lt (hpowmono.trans_lt hfloor)
  simpa [chenSigmaThreshold, B] using this.le

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiChenAdaptiveDepthAbsorption
section

open Set Filter Topology

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

theorem eventually_all_depth_suzuki_error_half
    (H : Section13HatLayers) {β C K s : ℝ}
    (hH : Section13HatContract H β) (hC : 0 ≤ C) (hs : 0 < s)
    (ρ : ℝ) (hρ : 0 < ρ) :
    ∀ᶠ D : ℝ in atTop, ∀ depth : ℕ,
      0 ≤ C * Real.exp (Real.sqrt K) * errorEnvelope H depth D 16 s *
          (Real.log D) ^ (-(1 / 2 : ℝ)) ∧
      C * Real.exp (Real.sqrt K) * errorEnvelope H depth D 16 s *
          (Real.log D) ^ (-(1 / 2 : ℝ)) < ρ := by
  have hlog : Tendsto (fun D : ℝ => Real.log D) atTop atTop := Real.tendsto_log_atTop
  have hratio : Tendsto (fun D : ℝ => s ^ (16 : ℝ) / Real.log D) atTop (𝓝 0) :=
    hlog.const_div_atTop (s ^ (16 : ℝ))
  have hbase : Tendsto (fun D : ℝ => 1 + s ^ (16 : ℝ) / Real.log D) atTop (𝓝 1) := by
    simpa using (hratio.const_add 1)
  have hperturb : Tendsto
      (fun D : ℝ => (1 + s ^ (16 : ℝ) / Real.log D) ^ s) atTop (𝓝 1) := by
    simpa using hbase.rpow_const (Or.inl one_ne_zero)
  have hsqrt : Tendsto (fun D : ℝ => Real.sqrt (Real.log D)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hlog
  have hdecay' : Tendsto (fun D : ℝ => 1 / Real.sqrt (Real.log D)) atTop (𝓝 0) :=
    hsqrt.const_div_atTop 1
  have hlog_nonneg : ∀ᶠ D : ℝ in atTop, 0 ≤ Real.log D :=
    (eventually_ge_atTop (1 : ℝ)).mono fun D hD => Real.log_nonneg hD
  have hdecay : Tendsto (fun D : ℝ => (Real.log D) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    apply tendsto_congr' (hlog_nonneg.mono ?_) |>.mpr hdecay'
    intro D hD
    rw [Real.rpow_neg hD, ← Real.sqrt_eq_rpow]
    simp only [one_div]
  have hsign : ∀ sign : ErrorSign, Tendsto
      (fun D : ℝ =>
        C * Real.exp (Real.sqrt K) *
          ((1 + s ^ (16 : ℝ) / Real.log D) ^ s * s * H.T sign s) *
            (Real.log D) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    intro sign
    have hp := hperturb.mul_const s |>.mul_const (H.T sign s)
    have hp' := (hp.const_mul (C * Real.exp (Real.sqrt K))).mul hdecay
    simpa only [mul_zero] using hp'
  have hplus := (tendsto_order.1 (hsign .plus)).2 ρ hρ
  have hminus := (tendsto_order.1 (hsign .minus)).2 ρ hρ
  filter_upwards [hplus, hminus, eventually_gt_atTop (1 : ℝ)] with D hDp hDm hD
  intro depth
  have hE : 0 ≤ errorEnvelope H depth D 16 s :=
    errorEnvelope_nonneg H depth hD hs.le
      (hH.positive (ErrorSign.ofDepth depth) s hs).le
  have hlog0 : 0 ≤ Real.log D := Real.log_nonneg hD.le
  have hnonneg :
      0 ≤ C * Real.exp (Real.sqrt K) * errorEnvelope H depth D 16 s *
        (Real.log D) ^ (-(1 / 2 : ℝ)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hC (Real.exp_pos _).le) hE)
      (Real.rpow_nonneg hlog0 _)
  refine ⟨hnonneg, ?_⟩
  rcases Nat.even_or_odd depth with heven | hodd
  · rw [errorEnvelope_even heven]
    simpa [Real.rpow_natCast, Section13HatLayers.T] using hDm
  · rw [errorEnvelope_odd hodd]
    simpa [Real.rpow_natCast, Section13HatLayers.T] using hDp

theorem tendsto_chenLevel_atTop {ε : ℝ} (hε : ε < 1 / 10) :
    Tendsto (fun N : ℕ => (chenLevel N ε : ℝ)) atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro X
  let Y : ℝ := max 1 X
  let Z : ℝ := Y ^ (5 / 2 : ℝ)
  filter_upwards [eventually_ge_atTop ⌈Z⌉₊] with N hN
  have hYpos : 0 < Y := zero_lt_one.trans_le (le_max_left _ _)
  have hZN : Z ≤ (N : ℝ) := Nat.ceil_le.mp hN
  have hNpos : 0 < (N : ℝ) := (Real.rpow_pos_of_pos hYpos _).trans_le hZN
  have hpow : Z ^ (2 / 5 : ℝ) ≤ (N : ℝ) ^ (2 / 5 : ℝ) :=
    Real.rpow_le_rpow (Real.rpow_nonneg hYpos.le _) hZN (by norm_num)
  have hZY : Z ^ (2 / 5 : ℝ) = Y := by
    dsimp [Z]
    rw [← Real.rpow_mul hYpos.le]
    norm_num
  have ha : (2 / 5 : ℝ) ≤ 1 / 2 - ε := by linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    have hN0 : N ≠ 0 := by
      intro h
      subst N
      norm_num at hNpos
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hN0)
  have hmono : (N : ℝ) ^ (2 / 5 : ℝ) ≤ (N : ℝ) ^ (1 / 2 - ε) :=
    Real.rpow_le_rpow_of_exponent_le hN1 ha
  have hfloor : (N : ℝ) ^ (1 / 2 - ε) < (chenLevel N ε : ℝ) := by
    simpa [chenLevel] using lt_cast_floor_add_one ((N : ℝ) ^ (1 / 2 - ε))
  exact (le_max_right 1 X).trans ((hZY ▸ hpow).trans (hmono.trans hfloor.le))

theorem chen_half_parameters_admissible {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε < 1 / 10) :
    0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧
      7 / (1 - (1 / 2 : ℝ)) < (16 : ℝ) ∧
      0 < chenS ε ∧ chenS ε ≤ 5 := by
  constructor
  · norm_num
  constructor
  · norm_num
  constructor
  · norm_num
  constructor <;> unfold chenS <;> linarith

theorem chen_eventually_all_depth_suzuki_error_absorption
    (H : Section13HatLayers) {β C K ε : ℝ}
    (hH : Section13HatContract H β) (hC : 0 ≤ C)
    (hε0 : 0 ≤ ε) (hε : ε < 1 / 10)
    (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ depth : ℕ,
      C * Real.exp (Real.sqrt K) *
          errorEnvelope H depth (chenLevel N ε : ℝ) 16 (chenS ε) *
            (Real.log (chenLevel N ε : ℝ)) ^ (-(1 / 2 : ℝ)) < ρ := by
  have hadm := chen_half_parameters_admissible hε0 hε
  have hD := eventually_all_depth_suzuki_error_half
    (H := H) (C := C) (K := K) (s := chenS ε) hH hC hadm.2.2.2.1 ρ hρ
  have hN := (tendsto_chenLevel_atTop hε).eventually hD
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hN
  exact ⟨N₀, fun N hN depth => (hN₀ N hN depth).2⟩

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

-- Source: AnalyticNumberTheory.Sieve.LinearSieve
section

namespace AnalyticNumberTheory.Sieve

open Real BoundingSieve

open scoped Classical

noncomputable def sieveProductPrimeFactors (S : BoundingSieve) : ℝ :=
  ∏ p ∈ S.prodPrimes.primeFactors, (1 - S.nu p)

end AnalyticNumberTheory.Sieve

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiDensityBoundingSieveBridge
section

/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nous Research
-/

namespace MathlibNt.SieveTheory

open LinearSieve

namespace SwitchingPrinciple

theorem suzukiSupportedBelow_eq_primeFactors_of_all_lt
    (S : BoundingSieve) {z : ℕ}
    (hz : ∀ p ∈ S.prodPrimes.primeFactors, p < z) :
    suzukiSupportedBelow S z = S.prodPrimes.primeFactors := by
  apply Finset.filter_eq_self.mpr
  intro p hp
  exact hz p hp

theorem suzukiVProduct_eq_sieveProductPrimeFactors_of_all_lt
    (S : BoundingSieve) {z : ℝ}
    (hz : ∀ p ∈ S.prodPrimes.primeFactors, (p : ℝ) < z) :
    suzukiVProduct S z =
      AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S := by
  unfold suzukiVProduct AnalyticNumberTheory.Sieve.sieveProductPrimeFactors
  rw [Finset.filter_eq_self.mpr hz]

theorem mainSum_lowerRosserWeight_eq_suzukiLowerDensity_of_all_lt
    (S : BoundingSieve) (D : ℕ) {z : ℕ}
    (hz : ∀ p ∈ S.prodPrimes.primeFactors, p < z) :
    S.mainSum (lowerRosserWeight S.prodPrimes D) =
      lowerRosserSetDensitySum S.nu D (suzukiSupportedBelow S z) := by
  rw [suzukiSupportedBelow_eq_primeFactors_of_all_lt S hz]
  exact mainSum_lowerRosserWeight_eq_setDensitySum S D

theorem suzukiDensityProduct_lowerRosserWeight_exact_bridge
    (S : BoundingSieve) (D z : ℕ)
    (hz : ∀ p ∈ S.prodPrimes.primeFactors, p < z)
    (hD : ∀ p ∈ S.prodPrimes.primeFactors, p < D) :
    S.mainSum (lowerRosserWeight S.prodPrimes D) =
        lowerRosserSetDensitySum S.nu D (suzukiSupportedBelow S z) ∧
      suzukiVProduct S (z : ℝ) =
        AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S ∧
      IsLowerRosserCertificate S.prodPrimes D := by
  refine ⟨mainSum_lowerRosserWeight_eq_suzukiLowerDensity_of_all_lt S D hz, ?_, ?_⟩
  · apply suzukiVProduct_eq_sieveProductPrimeFactors_of_all_lt
    intro p hp
    exact_mod_cast hz p hp
  · exact lowerRosserWeight_certificate S.prodPrimes_squarefree
      S.prodPrimes_ne_zero hD

end SwitchingPrinciple
end MathlibNt.SieveTheory

end
