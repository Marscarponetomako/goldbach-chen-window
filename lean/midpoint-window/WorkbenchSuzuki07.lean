import WorkbenchSuzuki06

/-! Apache-2.0. Selected from the Goldbach workbench at 064e51fa1ca0f23779381a45da25e4ec4f2944fb. See LICENSE-workbench.txt. -/

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiClaim145CaseALowS
section

open scoped Classical BigOperators
open Filter Topology Asymptotics

namespace MathlibNt.SieveTheory

open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1200000 in
def Claim145CaseALowSBigOScalarTarget (C1 ΘK : ℝ) : Prop :=
  ∃ A K₀ : ℝ, 0 ≤ A ∧ 2 ≤ K₀ ∧
    ∀ (D z : ℕ) (K s : ℝ),
      K₀ ≤ K → 2 ≤ D →
      z = ⌈(D : ℝ) ^ (1 / s)⌉₊ →
      2 ≤ s → s ≤ Real.sqrt K / Real.log K →
      Real.log (D : ℝ) ≤ C1 * K ^ ΘK →
      suzukiSourceL (z : ℝ) K ^ (⌊s - 2⌋₊ + 1) /
            ((⌊s - 2⌋₊ + 1).factorial : ℝ) *
          Real.exp (suzukiSourceL (z : ℝ) K) ≤
        Real.exp
          (-s * Real.log s + s * Real.log (Real.log (3 * K)) +
            A * (Real.log K + s))

set_option maxHeartbeats 1200000 in
private theorem pow_div_factorial_exp_le
    {L : ℝ} {m : ℕ} (hL : 0 < L) (hm : 0 < m) :
    L ^ m / (m.factorial : ℝ) * Real.exp L ≤
      Real.exp (L + (m : ℝ) * (1 + Real.log L - Real.log (m : ℝ))) := by
  exact pow_div_factorial_mul_exp_le_logExponent hL hm le_rfl

set_option maxHeartbeats 1200000 in
private theorem lowS_exponent_comparison
    {L m s q r B : ℝ}
    (hL : 1 ≤ L) (hm : 0 < m) (hs : 2 ≤ s)
    (hms : m ≤ s) (hsm : s - 2 < m)
    (hB : 1 ≤ B) (hq : 1 ≤ q) (hr : 0 ≤ r)
    (hLB : L ≤ B * q) (hqr : q ≤ r + 2) :
    L + m * (1 + Real.log L - Real.log m) ≤
      -s * Real.log s + s * Real.log q +
        (B + Real.log B + 10) * (r + s) := by
  have hs0 : 0 < s := by linarith
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg hL
  have hlogB0 : 0 ≤ Real.log B := Real.log_nonneg hB
  have hlogq0 : 0 ≤ Real.log q := Real.log_nonneg hq
  have hB0 : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hBlogq : 0 < B * q := mul_pos hB0 hq0
  have hlogL : Real.log L ≤ Real.log B + Real.log q := by
    calc
      Real.log L ≤ Real.log (B * q) := Real.log_le_log (by linarith) hLB
      _ = Real.log B + Real.log q := Real.log_mul (ne_of_gt hB0) (ne_of_gt hq0)
  have hcoef : 0 ≤ 1 + Real.log L := by linarith
  have hpositivePart : m * (1 + Real.log L) ≤
      s * (1 + Real.log B + Real.log q) := by
    calc
      m * (1 + Real.log L) ≤ s * (1 + Real.log L) :=
        mul_le_mul_of_nonneg_right hms hcoef
      _ ≤ s * (1 + Real.log B + Real.log q) := by
        apply mul_le_mul_of_nonneg_left _ hs0.le
        linarith [hlogL]
  have hlogs0 : 0 ≤ Real.log s := Real.log_nonneg (by linarith)
  have hgap0 : 0 ≤ s - m := sub_nonneg.mpr hms
  have hgap2 : s - m < 2 := by linarith
  have hlogdiff : Real.log s - Real.log m ≤ s / m - 1 := by
    rw [← Real.log_div (ne_of_gt hs0) (ne_of_gt hm)]
    exact Real.log_le_sub_one_of_pos (div_pos hs0 hm)
  have hloggap : m * (Real.log s - Real.log m) ≤ s - m := by
    have := mul_le_mul_of_nonneg_left hlogdiff hm.le
    calc
      m * (Real.log s - Real.log m) ≤ m * (s / m - 1) := this
      _ = s - m := by
        simp only [mul_sub, div_eq_mul_inv, mul_left_comm m s,
          mul_inv_cancel₀ hm.ne', mul_one]
  have hfirstGap : (s - m) * Real.log s ≤ 2 * s := by
    have hlogs : Real.log s ≤ s :=
      (Real.log_le_sub_one_of_pos hs0).trans (by linarith)
    have hgaple : s - m ≤ 2 := le_of_lt hgap2
    calc
      (s - m) * Real.log s ≤ 2 * Real.log s :=
        mul_le_mul_of_nonneg_right hgaple hlogs0
      _ ≤ 2 * s := by linarith
  have hfactorialGap : s * Real.log s - m * Real.log m ≤ 3 * s := by
    have hdecomp : s * Real.log s - m * Real.log m =
        (s - m) * Real.log s + m * (Real.log s - Real.log m) := by ring
    rw [hdecomp]
    linarith
  have hLcoarse : L ≤ B * (r + s) :=
    hLB.trans (mul_le_mul_of_nonneg_left
      (hqr.trans (add_le_add le_rfl hs)) hB0.le)
  have hA : 0 ≤ B + Real.log B + 10 := by linarith
  have habsorb : L + s * (1 + Real.log B) + 3 * s ≤
      (B + Real.log B + 10) * (r + s) := by
    have hrest : s * (1 + Real.log B) + 3 * s ≤
        (Real.log B + 4) * (r + s) := by
      nlinarith
    have hBpart : B * (r + s) ≤ (B + Real.log B + 10) * (r + s) := by
      gcongr; linarith
    nlinarith
  calc
    L + m * (1 + Real.log L - Real.log m) =
        L + m * (1 + Real.log L) - m * Real.log m := by ring
    _ ≤ L + s * (1 + Real.log B + Real.log q) - m * Real.log m := by
      linarith
    _ ≤ -s * Real.log s + s * Real.log q +
        (L + s * (1 + Real.log B) + 3 * s) := by
      linarith
    _ ≤ _ := by linarith

set_option maxHeartbeats 1200000 in
theorem claim145_caseA_lowS_bigOScalarTarget (C1 ΘK : ℝ) :
    Claim145CaseALowSBigOScalarTarget C1 ΘK := by
  let K₀ : ℝ := Real.exp 2
  refine ⟨?_, K₀, ?_, ?_, ?_⟩
  · let C : ℝ := Real.log C1 - Real.log (Real.log 2) +
        Real.log (1 + 1 / Real.log 2)
    let B : ℝ := |ΘK + 1| + |C| + 1
    exact B + Real.log B + 10
  · dsimp only
    have hB : 1 ≤ |ΘK + 1| +
        |Real.log C1 - Real.log (Real.log 2) + Real.log (1 + 1 / Real.log 2)| + 1 := by
      nlinarith [abs_nonneg (ΘK + 1),
        abs_nonneg (Real.log C1 - Real.log (Real.log 2) + Real.log (1 + 1 / Real.log 2))]
    have hlogB := Real.log_nonneg hB
    linarith
  · dsimp [K₀]
    have : (2 : ℝ) ≤ Real.exp 2 := by
      calc
        (2 : ℝ) ≤ 1 + 2 := by norm_num
        _ ≤ Real.exp 2 := by simpa [add_comm] using Real.add_one_le_exp 2
    exact this
  · intro D z K s hK hD hz hs hsLow hsmall
    let C : ℝ := Real.log C1 - Real.log (Real.log 2) +
      Real.log (1 + 1 / Real.log 2)
    let B : ℝ := |ΘK + 1| + |C| + 1
    let L : ℝ := suzukiSourceL (z : ℝ) K
    let m : ℕ := ⌊s - 2⌋₊ + 1
    let q : ℝ := Real.log (3 * K)
    let r : ℝ := Real.log K
    have hKpos : 0 < K := (Real.exp_pos 2).trans_le hK
    have hKone : 1 ≤ K := by
      have : (1 : ℝ) ≤ Real.exp 2 := by
        calc
          (1 : ℝ) ≤ 2 + 1 := by norm_num
          _ ≤ Real.exp 2 := Real.add_one_le_exp 2
      exact this.trans hK
    have hr : 0 ≤ r := by exact Real.log_nonneg hKone
    have hDpos : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
    have hlogD : 0 < Real.log (D : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < D by omega))
    have hC1 : 0 < C1 := by
      have hpowpos : 0 < K ^ ΘK := Real.rpow_pos_of_pos hKpos ΘK
      by_contra hn
      have : C1 ≤ 0 := le_of_not_gt hn
      have : C1 * K ^ ΘK ≤ 0 := mul_nonpos_of_nonpos_of_nonneg this hpowpos.le
      linarith
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hLleD : L ≤ suzukiSourceL (D : ℝ) K := by
      dsimp only [L]
      subst z
      exact suzukiSourceL_natCeil_rpow_le hD hs
    have hfirst : Real.log (Real.log (D : ℝ) / Real.log 2) ≤
        Real.log C1 + ΘK * Real.log K - Real.log (Real.log 2) := by
      have hquotpos : 0 < Real.log (D : ℝ) / Real.log 2 := div_pos hlogD hlog2
      have hboundpos : 0 < C1 * K ^ ΘK := mul_pos hC1 (Real.rpow_pos_of_pos hKpos ΘK)
      calc
        Real.log (Real.log (D : ℝ) / Real.log 2) =
            Real.log (Real.log (D : ℝ)) - Real.log (Real.log 2) := by
          rw [Real.log_div (ne_of_gt hlogD) (ne_of_gt hlog2)]
        _ ≤ Real.log (C1 * K ^ ΘK) - Real.log (Real.log 2) := by
          gcongr
        _ = Real.log C1 + ΘK * Real.log K - Real.log (Real.log 2) := by
          rw [Real.log_mul (ne_of_gt hC1) (ne_of_gt (Real.rpow_pos_of_pos hKpos ΘK)),
            Real.log_rpow hKpos ΘK]
    have hsecondArg : 1 + K / Real.log 2 ≤ K * (1 + 1 / Real.log 2) := by
      rw [mul_add, mul_one, mul_one_div]
      exact add_le_add hKone le_rfl
    have hconstpos : 0 < 1 + 1 / Real.log 2 := by positivity
    have hsecond : Real.log (1 + K / Real.log 2) ≤
        Real.log K + Real.log (1 + 1 / Real.log 2) := by
      calc
        Real.log (1 + K / Real.log 2) ≤ Real.log (K * (1 + 1 / Real.log 2)) :=
          Real.log_le_log (by positivity) hsecondArg
        _ = _ := Real.log_mul (ne_of_gt hKpos) (ne_of_gt hconstpos)
    have hLD : suzukiSourceL (D : ℝ) K ≤ (ΘK + 1) * r + C := by
      dsimp only [suzukiSourceL, r, C]
      linarith
    have hqform : q = Real.log 3 + r := by
      dsimp only [q, r]
      rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (ne_of_gt hKpos)]
    have hqgeR : r ≤ q := by
      rw [hqform]
      exact le_add_of_nonneg_left (Real.log_nonneg (by norm_num))
    have hq2 : 2 ≤ q := by
      have h3K : Real.exp 2 ≤ 3 * K := hK.trans (by nlinarith [hKpos])
      have := Real.log_le_log (Real.exp_pos 2) h3K
      simpa using this
    have hB : 1 ≤ B := by
      dsimp [B]
      nlinarith [abs_nonneg (ΘK + 1), abs_nonneg C]
    have hLB : L ≤ B * q := by
      have habsTheta : (ΘK + 1) * r ≤ |ΘK + 1| * q := by
        calc
          (ΘK + 1) * r ≤ |ΘK + 1| * r := by
            gcongr
            exact le_abs_self _
          _ ≤ |ΘK + 1| * q := by gcongr
      have habsC : C ≤ |C| * q := by
        calc
          C ≤ |C| := le_abs_self C
          _ ≤ |C| * q := by nlinarith [abs_nonneg C]
      calc
        L ≤ suzukiSourceL (D : ℝ) K := hLleD
        _ ≤ (ΘK + 1) * r + C := hLD
        _ ≤ (|ΘK + 1| + |C|) * q := by
          rw [add_mul]
          linarith
        _ ≤ B * q := by
          dsimp only [B]
          nlinarith
    have hz2 : 2 ≤ z := by
      subst z
      have hp : (1 : ℝ) < (D : ℝ) ^ (1 / s) :=
        Real.one_lt_rpow (by exact_mod_cast (show 1 < D by omega))
          (one_div_pos.mpr (by linarith))
      have : 1 < ⌈(D : ℝ) ^ (1 / s)⌉₊ := (Nat.lt_ceil).mpr (by simpa using hp)
      omega
    have hLone : 1 ≤ L := by
      have hfirstNonneg : 0 ≤ Real.log (Real.log (z : ℝ) / Real.log 2) := by
        apply Real.log_nonneg
        apply (le_div_iff₀ hlog2).2
        have hz2R : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz2
        simpa only [one_mul] using
          (Real.log_le_log (by norm_num : (0 : ℝ) < 2) hz2R)
      have hExpK : Real.exp 1 < K / Real.log 2 := by
        have he12 : Real.exp 1 < Real.exp 2 := Real.exp_lt_exp.mpr (by norm_num)
        have heK : Real.exp 1 < K := he12.trans_le hK
        have hlog2lt1 : Real.log 2 < 1 := by
          have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
          norm_num at this ⊢
          exact this
        exact (lt_div_iff₀ hlog2).2 (by nlinarith [Real.exp_pos 1])
      have hsecondOne : 1 ≤ Real.log (1 + K / Real.log 2) := by
        have harg : Real.exp 1 ≤ 1 + K / Real.log 2 := by linarith
        have := Real.log_le_log (Real.exp_pos 1) harg
        simpa using this
      dsimp only [L, suzukiSourceL]
      linarith
    have hmpos : 0 < m := by dsimp [m]; omega
    have hmle : (m : ℝ) ≤ s := by
      dsimp only [m]
      have hf := Nat.floor_le (show 0 ≤ s - 2 by linarith)
      push_cast
      linarith
    have hsmlt : s - 2 < (m : ℝ) := by
      dsimp only [m]
      have hf := Nat.lt_floor_add_one (s - 2)
      exact_mod_cast hf
    have hqUpper : q ≤ r + 2 := by
      rw [hqform]
      have hlog3 : Real.log 3 ≤ 2 :=
        (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)).trans (by norm_num)
      linarith
    have henv := pow_div_factorial_exp_le (L := L) (m := m) (by linarith) hmpos
    have hexponent := lowS_exponent_comparison hLone
      (by exact_mod_cast hmpos) hs hmle hsmlt hB (by linarith [hq2]) hr hLB hqUpper
    have hexp := Real.exp_le_exp.mpr hexponent
    exact henv.trans (by simpa [L, m, q, r, B, C] using hexp)

set_option maxHeartbeats 1200000 in
theorem claim145_caseA_lowS_lemma14_3_upper
    (S : BoundingSieve) {N D z : ℕ} {K s : ℝ}
    (hlocal : HasDimensionOneLocalProductBound S K)
    (hD : 2 ≤ D) (hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊) (hs : 2 ≤ s) :
    suzukiActualT S N D z ≤
      suzukiSourceL (z : ℝ) K ^ (⌊s - 2⌋₊ + 1) /
            ((⌊s - 2⌋₊ + 1).factorial : ℝ) *
          Real.exp (suzukiSourceL (z : ℝ) K) := by
  exact suzukiLemma14_3_natCeil_uniform_explicit
    S hlocal (by omega) hs hz

set_option maxHeartbeats 1200000 in
theorem claim145_caseA_lowS_exponent_comparison_eventually
    {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ K : ℝ in atTop, 2 ≤ K ∧ ∀ s : ℝ, 2 ≤ s →
      s ≤ Real.sqrt K / Real.log K →
      Real.exp
          (-s * Real.log s + s * Real.log (Real.log (3 * K)) +
            A * (Real.log K + s)) ≤
        Real.exp
          (-s * Real.log s - s * Real.log (Real.log (3 * s)) +
            Real.sqrt K / 2) := by
  have hll := Real.isLittleO_log_id_atTop.bound
    (show (0 : ℝ) < 1 / 32 by norm_num)
  have hsqrt := (isLittleO_log_rpow_rpow_atTop 1
      (show (0 : ℝ) < 1 / 2 by norm_num)).bound
    (show (0 : ℝ) < 1 / (16 * (A + 1)) by positivity)
  filter_upwards [eventually_ge_atTop (3 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (16 * A)),
      (Real.tendsto_log_atTop.comp
        (tendsto_id.const_mul_atTop (show (0 : ℝ) < 3 by norm_num))).eventually hll,
      hsqrt] with K hK hlogKlarge hllK hsqrtK
  have hK0 : 0 < K := by linarith
  have hK1 : 1 ≤ K := by linarith
  have hlogK1 : 1 ≤ Real.log K := (le_max_left _ _).trans hlogKlarge
  have hlogK : 0 < Real.log K := lt_of_lt_of_le zero_lt_one hlogK1
  have hsqrt0 : 0 ≤ Real.sqrt K := Real.sqrt_nonneg K
  have hsqrtleK : Real.sqrt K ≤ K := by
    nlinarith [Real.sq_sqrt hK0.le]
  have hlog3K : Real.log (3 * K) ≤ 2 * Real.log K := by
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (ne_of_gt hK0)]
    have : Real.log 3 ≤ Real.log K :=
      Real.strictMonoOn_log.monotoneOn (by norm_num) hK0 hK
    linarith
  have hlog3Kpos : 0 < Real.log (3 * K) := Real.log_pos (by nlinarith)
  have hloglog3K_nonneg : 0 ≤ Real.log (Real.log (3 * K)) := by
    apply Real.log_nonneg
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (ne_of_gt hK0)]
    nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)]
  have hloglog3K : Real.log (Real.log (3 * K)) ≤ Real.log K / 16 := by
    change |Real.log (Real.log (3 * K))| ≤
      (1 / 32 : ℝ) * |Real.log (3 * K)| at hllK
    rw [abs_of_nonneg hloglog3K_nonneg,
      abs_of_nonneg hlog3Kpos.le] at hllK
    nlinarith
  have hAover : A / Real.log K ≤ 1 / 16 := by
    apply (div_le_iff₀ hlogK).2
    have hAlog : 16 * A ≤ Real.log K :=
      (le_max_right 1 (16 * A)).trans hlogKlarge
    nlinarith
  have hAlogSqrt : A * Real.log K ≤ Real.sqrt K / 16 := by
    change |Real.log K ^ (1 : ℝ)| ≤
      1 / (16 * (A + 1)) * |K ^ (1 / 2 : ℝ)| at hsqrtK
    rw [Real.rpow_one, abs_of_nonneg hlogK.le,
      abs_of_nonneg (Real.rpow_nonneg hK0.le _)] at hsqrtK
    have hfrac : A / (A + 1) ≤ 1 := by
      exact (div_le_one (by linarith : 0 < A + 1)).2 (by linarith)
    rw [← Real.sqrt_eq_rpow] at hsqrtK
    have hmul := mul_le_mul_of_nonneg_left hsqrtK hA
    calc
      A * Real.log K ≤ A * (1 / (16 * (A + 1)) * Real.sqrt K) := hmul
      _ = (A / (A + 1)) * (Real.sqrt K / 16) := by field_simp
      _ ≤ 1 * (Real.sqrt K / 16) := by
        exact mul_le_mul_of_nonneg_right hfrac (by positivity)
      _ = _ := one_mul _
  refine ⟨by linarith, ?_⟩
  intro s hs hsupper
  have hs0 : 0 < s := by linarith
  have hsleK : s ≤ K := by
    calc
      s ≤ Real.sqrt K / Real.log K := hsupper
      _ ≤ Real.sqrt K := (div_le_self hsqrt0 hlogK1)
      _ ≤ K := hsqrtleK
  have hlog3spos : 0 < Real.log (3 * s) := Real.log_pos (by nlinarith)
  have hlls : Real.log (Real.log (3 * s)) ≤
      Real.log (Real.log (3 * K)) := by
    apply Real.log_le_log hlog3spos
    exact Real.log_le_log (mul_pos (by norm_num : (0 : ℝ) < 3) hs0)
      (by nlinarith : 3*s ≤ 3*K)
  have hslog :
      s * (Real.log (Real.log (3 * K)) + Real.log (Real.log (3 * s))) ≤
        Real.sqrt K / 8 := by
    have hsum : Real.log (Real.log (3 * K)) + Real.log (Real.log (3 * s)) ≤
        Real.log K / 8 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsum hs0.le
    have hslogK : s * Real.log K ≤ Real.sqrt K :=
      (le_div_iff₀ hlogK).mp hsupper
    nlinarith
  have hAs : A * s ≤ Real.sqrt K / 16 := by
    have hmul := mul_le_mul_of_nonneg_left hsupper hA
    calc
      A * s ≤ A * (Real.sqrt K / Real.log K) := hmul
      _ = (A / Real.log K) * Real.sqrt K := by field_simp
      _ ≤ (1 / 16 : ℝ) * Real.sqrt K := by
        exact mul_le_mul_of_nonneg_right hAover hsqrt0
      _ = Real.sqrt K / 16 := by ring
  apply Real.exp_le_exp.mpr
  nlinarith

set_option maxHeartbeats 1200000 in
theorem claim145_caseA_lowS_146_prefactor_eventually
    {C1 Θ d Δ C : ℝ} (hC1 : 0 ≤ C1) (hΘ : 0 < Θ) (hd : 0 < d)
    (hsource : 2 / d < 1 / Θ)
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (hC : 0 ≤ C) :
    ∀ᶠ K : ℝ in atTop, 2 ≤ K ∧ ∀ D s : ℝ, 2 ≤ D → 2 ≤ s →
      s ≤ Real.sqrt K / Real.log K →
      Real.log D ≤ C1 * K ^ Θ →
      (Real.log D / Real.log 2) * (1 + K / Real.log 2) *
          (Real.log D) ^ (1 + Δ) * sourceSigma D d * Real.exp (C * s) ≤
        Real.exp (Real.sqrt K / 2) := by
  have hΘ0 : 0 ≤ Θ := hΘ.le
  have hΘd : Θ / d < 1 / 2 := by
    have hcross : 2 * Θ < d := by
      have := (div_lt_div_iff₀ hd hΘ).mp hsource
      nlinarith
    exact (div_lt_iff₀ hd).2 (by nlinarith)
  let R : ℝ := Real.log 27 / Real.log 2 + 1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog27 : 0 < Real.log 27 := Real.log_pos (by norm_num)
  have hR0 : 0 < R := by dsimp [R]; positivity
  let B : ℝ := 4 * Θ + 3
  let Q : ℝ := (4 + 1 / d) * |Real.log C1| + |Real.log R| +
    |Real.log (Real.log 2)|
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hQ0 : 0 ≤ Q := by
    dsimp [Q]
    have : 0 ≤ 4 + 1 / d := by positivity
    positivity
  have hsqrt := (isLittleO_log_rpow_rpow_atTop 1
      (show (0 : ℝ) < 1 / 2 by norm_num)).bound
    (show (0 : ℝ) < 1 / (16 * (B + 1)) by positivity)
  filter_upwards [eventually_ge_atTop (max 3 (2 / Real.log 2)),
      Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (16 * C)),
      Real.tendsto_sqrt_atTop.eventually_ge_atTop (16 * Q), hsqrt]
      with K hK hlogKlarge hsqrtQ hsqrtK
  have hK0 : 0 < K := by
    exact lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hK)
  have hK3 : 3 ≤ K := (le_max_left _ _).trans hK
  have hK2 : 2 ≤ K := by linarith
  have hlogK1 : 1 ≤ Real.log K := (le_max_left _ _).trans hlogKlarge
  have hlogK : 0 < Real.log K := zero_lt_one.trans_le hlogK1
  have hsqrt0 : 0 ≤ Real.sqrt K := Real.sqrt_nonneg K
  have hBlog : B * Real.log K ≤ Real.sqrt K / 16 := by
    change |Real.log K ^ (1 : ℝ)| ≤
      1 / (16 * (B + 1)) * |K ^ (1 / 2 : ℝ)| at hsqrtK
    rw [Real.rpow_one, abs_of_nonneg hlogK.le,
      abs_of_nonneg (Real.rpow_nonneg hK0.le _), ← Real.sqrt_eq_rpow] at hsqrtK
    have hfrac : B / (B + 1) ≤ 1 :=
      (div_le_one (by linarith : 0 < B + 1)).2 (by linarith)
    calc
      B * Real.log K ≤ B * (1 / (16 * (B + 1)) * Real.sqrt K) :=
        mul_le_mul_of_nonneg_left hsqrtK hB0
      _ = (B / (B + 1)) * (Real.sqrt K / 16) := by field_simp
      _ ≤ 1 * (Real.sqrt K / 16) :=
        mul_le_mul_of_nonneg_right hfrac (by positivity)
      _ = _ := one_mul _
  have hQsqrt : Q ≤ Real.sqrt K / 16 := by nlinarith
  have hbaseK : 1 + K / Real.log 2 ≤ K ^ 2 := by
    have hlog2half : (1 / 2 : ℝ) ≤ Real.log 2 := by
      linarith [Real.log_two_gt_d9]
    have hpart : K / Real.log 2 ≤ 2 * K := by
      apply (div_le_iff₀ hlog2).2
      nlinarith
    nlinarith [sq_nonneg (K - 3)]
  refine ⟨hK2, ?_⟩
  intro D s hD hs hsupper hsmall
  have hD1 : 1 < D := by linarith
  have hD0 : 0 < D := by linarith
  have hlogD : 0 < Real.log D := Real.log_pos hD1
  have hC1pos : 0 < C1 := by
    by_contra hn
    have : C1 = 0 := le_antisymm (le_of_not_gt hn) hC1
    rw [this, zero_mul] at hsmall
    linarith
  have hKpow : 0 < K ^ Θ := Real.rpow_pos_of_pos hK0 _
  have hloglogD : Real.log (Real.log D) ≤ Real.log C1 + Θ * Real.log K := by
    have hh := Real.log_le_log hlogD hsmall
    rw [Real.log_mul (ne_of_gt hC1pos) (ne_of_gt hKpow),
      Real.log_rpow hK0 Θ] at hh
    exact hh
  have hlogD2 : Real.log 2 ≤ Real.log D :=
    Real.strictMonoOn_log.monotoneOn (by norm_num) hD0 hD
  have hlog27D_eq : Real.log (27 * D) = Real.log 27 + Real.log D := by
    rw [Real.log_mul (by norm_num : (27 : ℝ) ≠ 0) (ne_of_gt hD0)]
  have hlog27D_bound : Real.log (27 * D) ≤ R * Real.log D := by
    rw [hlog27D_eq]
    have hc : 0 ≤ Real.log 27 / Real.log 2 := by positivity
    have hh := mul_le_mul_of_nonneg_left hlogD2 hc
    dsimp [R]
    calc
      Real.log 27 + Real.log D =
          (Real.log 27 / Real.log 2) * Real.log 2 + Real.log D := by
            field_simp
      _ ≤ (Real.log 27 / Real.log 2) * Real.log D + Real.log D := by
        simpa [add_comm] using add_le_add_right hh (Real.log D)
      _ = (Real.log 27 / Real.log 2 + 1) * Real.log D := by ring
  have hlog27D_one : 1 < Real.log (27 * D) := by
    rw [Real.lt_log_iff_exp_lt (by positivity : 0 < 27 * D)]
    nlinarith [Real.exp_one_lt_three]
  have hlog27D : 0 < Real.log (27 * D) := zero_lt_one.trans hlog27D_one
  have hloglog27D : Real.log (Real.log (27 * D)) ≤
      Real.log R + Real.log (Real.log D) := by
    have hh := Real.log_le_log hlog27D hlog27D_bound
    rw [Real.log_mul (ne_of_gt hR0) (ne_of_gt hlogD)] at hh
    exact hh
  have hloglog27Dpos : 0 < Real.log (Real.log (27 * D)) :=
    Real.log_pos hlog27D_one
  have htriple : Real.log (Real.log (Real.log (27 * D))) ≤
      Real.log R + Real.log (Real.log D) :=
    (Real.log_le_self hloglog27Dpos.le).trans hloglog27D
  have hlogbase : Real.log (1 + K / Real.log 2) ≤ 2 * Real.log K := by
    have hbpos : 0 < 1 + K / Real.log 2 := by positivity
    have hh := Real.log_le_log hbpos hbaseK
    rw [Real.log_pow] at hh
    simpa using hh
  have hCs : C * s ≤ Real.sqrt K / 16 := by
    have hCover : C / Real.log K ≤ 1 / 16 := by
      apply (div_le_iff₀ hlogK).2
      have : 16 * C ≤ Real.log K := (le_max_right 1 (16 * C)).trans hlogKlarge
      nlinarith
    calc
      C * s ≤ C * (Real.sqrt K / Real.log K) :=
        mul_le_mul_of_nonneg_left hsupper hC
      _ = (C / Real.log K) * Real.sqrt K := by field_simp
      _ ≤ (1 / 16 : ℝ) * Real.sqrt K :=
        mul_le_mul_of_nonneg_right hCover hsqrt0
      _ = Real.sqrt K / 16 := by ring
  have hsigmaPos : 0 < sourceSigma D d := by
    rw [sourceSigma]
    positivity
  have hlogP :
      Real.log ((Real.log D / Real.log 2) * (1 + K / Real.log 2) *
          (Real.log D) ^ (1 + Δ) * sourceSigma D d * Real.exp (C * s)) ≤
        Real.sqrt K / 2 := by
    have hbpos : 0 < 1 + K / Real.log 2 := by positivity
    rw [Real.log_mul (by positivity : (Real.log D / Real.log 2) *
          (1 + K / Real.log 2) * (Real.log D) ^ (1 + Δ) * sourceSigma D d ≠ 0)
        (Real.exp_ne_zero _),
      Real.log_mul (by positivity : (Real.log D / Real.log 2) *
          (1 + K / Real.log 2) * (Real.log D) ^ (1 + Δ) ≠ 0)
        (ne_of_gt hsigmaPos),
      Real.log_mul (by positivity : (Real.log D / Real.log 2) *
          (1 + K / Real.log 2) ≠ 0)
        (by positivity : (Real.log D) ^ (1 + Δ) ≠ 0),
      Real.log_mul (by positivity : Real.log D / Real.log 2 ≠ 0)
        (ne_of_gt hbpos), Real.log_div (ne_of_gt hlogD) (ne_of_gt hlog2),
      Real.log_rpow hlogD (1 + Δ), sourceSigma,
      Real.log_mul (by positivity : (Real.log D) ^ (1 / d) ≠ 0)
        (ne_of_gt hloglog27Dpos), Real.log_rpow hlogD (1 / d), Real.log_exp]
    have hcoef : 0 ≤ 2 + Δ + 1 / d := by positivity
    have hcoefMax : 2 + Δ + 1 / d ≤ 3 + 1 / d := by linarith
    have hmain := mul_le_mul_of_nonneg_left hloglogD hcoef
    have hlogC1 : Real.log C1 ≤ |Real.log C1| := le_abs_self _
    have hlogR : Real.log R ≤ |Real.log R| := le_abs_self _
    have hnegloglog2 : -Real.log (Real.log 2) ≤ |Real.log (Real.log 2)| := neg_le_abs _
    have hC1term : (3 + Δ + 1 / d) * Real.log C1 ≤
        (4 + 1 / d) * |Real.log C1| := by
      have hc0 : 0 ≤ 3 + Δ + 1 / d := by positivity
      have hc4 : 3 + Δ + 1 / d ≤ 4 + 1 / d := by linarith
      calc
        _ ≤ (3 + Δ + 1 / d) * |Real.log C1| :=
          mul_le_mul_of_nonneg_left hlogC1 hc0
        _ ≤ _ := mul_le_mul_of_nonneg_right hc4 (abs_nonneg _)
    have hΘterm : (3 + Δ + 1 / d) * (Θ * Real.log K) ≤
        (4 * Θ + 1 / 2) * Real.log K := by
      have hΔΘ : Δ * Θ ≤ Θ := by
        nlinarith [mul_le_mul_of_nonneg_right hΔ1 hΘ0]
      have hrat := mul_le_mul_of_nonneg_right hΘd.le hlogK.le
      calc
        _ = ((3 + Δ) * Θ + Θ / d) * Real.log K := by ring
        _ ≤ (4 * Θ + 1 / 2) * Real.log K := by nlinarith
    dsimp [B, Q] at hBlog hQsqrt ⊢
    nlinarith
  have hPpos : 0 < (Real.log D / Real.log 2) * (1 + K / Real.log 2) *
      (Real.log D) ^ (1 + Δ) * sourceSigma D d * Real.exp (C * s) := by positivity
  calc
    _ = Real.exp (Real.log ((Real.log D / Real.log 2) * (1 + K / Real.log 2) *
          (Real.log D) ^ (1 + Δ) * sourceSigma D d * Real.exp (C * s))) :=
      (Real.exp_log hPpos).symm
    _ ≤ Real.exp (Real.sqrt K / 2) := Real.exp_le_exp.mpr hlogP

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiClaim145CaseALowSFinal
section

open scoped Classical BigOperators
open Filter Topology Asymptotics Set

namespace MathlibNt.SieveTheory

open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1600000 in
def Claim145CaseALowSSourceSigmaPrefactor
    (d Δ C1 Θ C : ℝ) : Prop :=
  ∀ᶠ K : ℝ in atTop, 2 ≤ K ∧ ∀ D s : ℝ, 2 ≤ D → 2 ≤ s →
    s ≤ Real.sqrt K / Real.log K →
    Real.log D ≤ C1 * K ^ Θ →
    (Real.log D / Real.log 2) * (1 + K / Real.log 2) *
        sourceSigma D d * (Real.log D) ^ (1 + Δ) * Real.exp (C * s) ≤
      Real.exp (Real.sqrt K / 2)

set_option maxHeartbeats 1600000 in
theorem proposition131iiUniformQuantitativeLower_from_two
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (sign : ErrorSign) (s : ℝ), 2 ≤ s →
      proposition131iiLowerProfile C s ≤ H.T sign s := by
  rcases proposition131iiUniformQuantitativeLower_of_source hH with
    ⟨C₀, M, hC₀, hM, htail⟩
  have hcompact : IsCompact (Icc (2 : ℝ) M) := isCompact_Icc
  have hnonempty : (Icc (2 : ℝ) M).Nonempty := ⟨2, le_rfl, by linarith⟩
  have hcont : ∀ sign : ErrorSign, ContinuousOn (H.T sign) (Icc (2 : ℝ) M) := by
    intro sign
    exact (hH.toSection13HatContract.continuous sign).mono (by
      intro s hs
      show 0 < s
      linarith [hs.1])
  choose xmin hxmin hmin using fun sign =>
    hcompact.exists_isMinOn hnonempty (hcont sign)
  let δ : ℝ := min (H.T ErrorSign.plus (xmin ErrorSign.plus))
    (H.T ErrorSign.minus (xmin ErrorSign.minus))
  have hδ : 0 < δ := by
    dsimp [δ]
    exact lt_min
      (hH.toSection13HatContract.positive ErrorSign.plus _ (by linarith [(hxmin ErrorSign.plus).1]))
      (hH.toSection13HatContract.positive ErrorSign.minus _ (by linarith [(hxmin ErrorSign.minus).1]))
  have hδle : ∀ sign : ErrorSign, ∀ s ∈ Icc (2 : ℝ) M, δ ≤ H.T sign s := by
    intro sign s hs
    cases sign with
    | plus =>
        exact (min_le_left _ _).trans (hmin ErrorSign.plus hs)
    | minus =>
        exact (min_le_right _ _).trans (hmin ErrorSign.minus hs)
  let C : ℝ := max C₀ (max 0 (-Real.log δ / 2))
  have hC : 0 ≤ C := (le_max_left 0 _).trans (le_max_right C₀ _)
  refine ⟨C, hC, ?_⟩
  intro sign s hs
  by_cases hsM : M ≤ s
  · have hprof := htail sign s hsM
    unfold proposition131iiLowerProfile at hprof ⊢
    apply hprof.trans'
    apply Real.exp_le_exp.mpr
    have hC₀C : C₀ ≤ C := le_max_left _ _
    nlinarith
  · have hsI : s ∈ Icc (2 : ℝ) M := ⟨hs, le_of_not_ge hsM⟩
    unfold proposition131iiLowerProfile
    have hlogs : 0 ≤ Real.log s := Real.log_nonneg (by linarith)
    have hloglog : 0 ≤ Real.log (Real.log (3 * s)) := by
      apply Real.log_nonneg
      have hlog6 : 1 ≤ Real.log 6 := by
        exact (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 6)).2
          (Real.exp_one_lt_d9.trans (by norm_num)) |>.le
      have hm : Real.log 6 ≤ Real.log (3 * s) :=
        Real.strictMonoOn_log.monotoneOn
          (show (0 : ℝ) < 6 by norm_num)
          (show (0 : ℝ) < 3 * s by nlinarith)
          (show (6 : ℝ) ≤ 3 * s by nlinarith)
      exact hlog6.trans hm
    have hClog : -Real.log δ / 2 ≤ C :=
      (le_max_right 0 (-Real.log δ / 2)).trans (le_max_right C₀ _)
    calc
      Real.exp (-s * Real.log s - s * Real.log (Real.log (3 * s)) - C * s) ≤
          Real.exp (Real.log δ) := Real.exp_le_exp.mpr (by nlinarith)
      _ = δ := Real.exp_log hδ
      _ ≤ H.T sign s := hδle sign s hsI

set_option maxHeartbeats 1600000 in
theorem one_le_claim145_local_factor_mul_vProduct
    (S : BoundingSieve) {D : ℕ} {K : ℝ}
    (hlocal : HasDimensionOneLocalProductBound S K) (hD : 2 ≤ D) :
    1 ≤ (Real.log (D : ℝ) / Real.log 2) * (1 + K / Real.log 2) *
      claim14_5VProduct S (D : ℝ) := by
  simpa only [mul_comm (claim14_5VProduct S (D : ℝ))] using
    (claim14_5VProduct_lower_of_localProduct
      (S := S) (D := (D : ℝ)) (K := K) (by exact_mod_cast hD) hlocal)

set_option maxHeartbeats 1600000 in
theorem claim145_caseA_lowS_target_le_equation14_6_lower
    (S : BoundingSieve) {D : ℕ} {d Δ K s C : ℝ}
    (hlocal : HasDimensionOneLocalProductBound S K)
    (hD : 2 ≤ D) (hs : 2 ≤ s)
    (hpref :
      (Real.log (D : ℝ) / Real.log 2) * (1 + K / Real.log 2) *
          sourceSigma (D : ℝ) d * (Real.log (D : ℝ)) ^ (1 + Δ) *
            Real.exp (C * s) ≤ Real.exp (Real.sqrt K / 2)) :
    Real.exp (-s * Real.log s - s * Real.log (Real.log (3 * s)) +
        Real.sqrt K / 2) ≤
      claim14_5VProduct S (D : ℝ) *
          (Real.exp (Real.sqrt K) /
            (Real.log (D : ℝ) * sourceSigma (D : ℝ) d)) *
          ((1 + s ^ d / Real.log (D : ℝ)) ^ s * s *
            proposition131iiLowerProfile C s) *
          (Real.log (D : ℝ)) ^ (-Δ) := by
  let R := (Real.log (D : ℝ) / Real.log 2) * (1 + K / Real.log 2)
  let σ := sourceSigma (D : ℝ) d
  let L := Real.log (D : ℝ)
  let X := Real.exp (-s * Real.log s - s * Real.log (Real.log (3 * s)) +
    Real.sqrt K / 2)
  let P := σ * L ^ (1 + Δ) * Real.exp (C * s)
  let V := claim14_5VProduct S (D : ℝ)
  have hD1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast (show 1 < D by omega)
  have hL : 0 < L := by dsimp [L]; exact Real.log_pos hD1
  have hσ : 0 < σ := by dsimp [σ]; exact sourceSigma_pos_of_nat_two_le hD
  have hP : 0 < P := by dsimp [P]; positivity
  have hX : 0 < X := by dsimp [X]; positivity
  have hRV : 1 ≤ R * V := by
    simpa [R, V, mul_assoc] using one_le_claim145_local_factor_mul_vProduct S hlocal hD
  have hPV : P ≤ V * Real.exp (Real.sqrt K / 2) := by
    have hP_RP : P ≤ (R * V) * P := by nlinarith [mul_le_mul_of_nonneg_right hRV hP.le]
    have hmult := mul_le_mul_of_nonneg_right hpref (show 0 ≤ V by
      dsimp [V, claim14_5VProduct]
      apply Finset.prod_nonneg
      intro p hp
      have hpS := (Finset.mem_filter.mp hp).1
      exact sub_nonneg.mpr (S.nu_lt_one_of_prime p (Nat.prime_of_mem_primeFactors hpS)
        (Nat.mem_primeFactors.mp hpS).2.1).le)
    dsimp [R, P] at hP_RP hmult
    dsimp [V]
    nlinarith
  have hquot : X ≤ X * (V * Real.exp (Real.sqrt K / 2)) / P := by
    apply (le_div_iff₀ hP).2
    nlinarith [mul_le_mul_of_nonneg_left hPV hX.le]
  have hbase : 1 ≤ (1 + s ^ d / L) ^ s * s := by
    have hb : 1 ≤ 1 + s ^ d / L := by
      have : 0 ≤ s ^ d / L := div_nonneg (Real.rpow_nonneg (by linarith) _) hL.le
      linarith
    have hp : 1 ≤ (1 + s ^ d / L) ^ s := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow (by norm_num) hb (by linarith)
    nlinarith
  calc
    X ≤ X * (V * Real.exp (Real.sqrt K / 2)) / P := hquot
    _ = V * (Real.exp (Real.sqrt K) / (L * σ)) *
          proposition131iiLowerProfile C s * L ^ (-Δ) := by
      rw [div_eq_iff hP.ne']
      have hexpLeft : X * Real.exp (Real.sqrt K / 2) =
          Real.exp (-s * Real.log s - s * Real.log (Real.log (3 * s)) +
            Real.sqrt K) := by
        dsimp [X]
        rw [← Real.exp_add]
        congr 1
        ring
      have hexpRight : Real.exp (Real.sqrt K) *
            proposition131iiLowerProfile C s * Real.exp (C * s) =
          Real.exp (-s * Real.log s - s * Real.log (Real.log (3 * s)) +
            Real.sqrt K) := by
        unfold proposition131iiLowerProfile
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      have hpow : L ^ (-Δ) * L ^ (1 + Δ) = L := by
        rw [← Real.rpow_add hL]
        convert Real.rpow_one L using 1; ring
      calc
        X * (V * Real.exp (Real.sqrt K / 2)) =
            V * Real.exp (-s * Real.log s - s * Real.log (Real.log (3 * s)) +
              Real.sqrt K) := by rw [show X * (V * Real.exp (Real.sqrt K / 2)) =
              V * (X * Real.exp (Real.sqrt K / 2)) by ring, hexpLeft]
        _ = (V * (Real.exp (Real.sqrt K) / (L * σ)) *
              proposition131iiLowerProfile C s * L ^ (-Δ)) * P := by
            dsimp [P]
            rw [show (V * (Real.exp (Real.sqrt K) / (L * σ)) *
                proposition131iiLowerProfile C s * L ^ (-Δ)) *
                (σ * L ^ (1 + Δ) * Real.exp (C * s)) =
              V * (Real.exp (Real.sqrt K) * proposition131iiLowerProfile C s *
                Real.exp (C * s)) * (L ^ (-Δ) * L ^ (1 + Δ)) *
                (σ / (L * σ)) by ring]
            rw [hexpRight, hpow]
            field_simp [hL.ne', hσ.ne']
    _ ≤ V * (Real.exp (Real.sqrt K) / (L * σ)) *
          ((1 + s ^ d / L) ^ s * s * proposition131iiLowerProfile C s) *
          L ^ (-Δ) := by
      have hV : 0 ≤ V := by
        dsimp [V, claim14_5VProduct]
        apply Finset.prod_nonneg
        intro p hp
        have hpS := (Finset.mem_filter.mp hp).1
        exact sub_nonneg.mpr (S.nu_lt_one_of_prime p (Nat.prime_of_mem_primeFactors hpS)
          (Nat.mem_primeFactors.mp hpS).2.1).le
      have hprof : 0 ≤ proposition131iiLowerProfile C s := Real.exp_pos _ |>.le
      have hfront : 0 ≤ V * (Real.exp (Real.sqrt K) / (L * σ)) := by positivity
      have htail : 0 ≤ L ^ (-Δ) := Real.rpow_nonneg hL.le _
      nlinarith [mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hbase hprof) hfront,
        mul_nonneg (mul_nonneg hfront hprof) htail]
    _ = _ := by dsimp [V, L, σ]

set_option maxHeartbeats 1600000 in
theorem claim145_caseA_lowS_actual_uniform_in_S
    (H : Section13HatLayers) {d Δ C1 Θ : ℝ}
    (hH : Section13HatSourceContract H)
    (hC1 : 0 ≤ C1) (hΘ : 0 < Θ) (hd : 0 < d)
    (hsource : 2 / d < 1 / Θ) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) :
    ∃ K0 : ℝ, 2 ≤ K0 ∧ ∀ S : BoundingSieve,
      Claim145CaseALargeKLowSClosed S H d Δ C1 Θ K0 1 := by
  rcases claim145_caseA_lowS_bigOScalarTarget C1 Θ with ⟨A, KA, hA, hKA, hbigO⟩
  rcases proposition131iiUniformQuantitativeLower_from_two hH with ⟨C, hC, hprop⟩
  have hcmp := claim145_caseA_lowS_exponent_comparison_eventually hA
  have hpre : Claim145CaseALowSSourceSigmaPrefactor d Δ C1 Θ C := by
    simpa only [Claim145CaseALowSSourceSigmaPrefactor, mul_assoc,
      mul_left_comm, mul_comm] using
      (claim145_caseA_lowS_146_prefactor_eventually hC1 hΘ hd hsource hΔ0 hΔ1 hC)
  have hall : ∀ᶠ K : ℝ in atTop,
      KA ≤ K ∧ (2 ≤ K ∧ ∀ s : ℝ, 2 ≤ s →
        s ≤ Real.sqrt K / Real.log K →
        Real.exp (-s * Real.log s + s * Real.log (Real.log (3 * K)) +
          A * (Real.log K + s)) ≤
        Real.exp (-s * Real.log s - s * Real.log (Real.log (3 * s)) +
          Real.sqrt K / 2)) ∧
      (2 ≤ K ∧ ∀ D s : ℝ, 2 ≤ D → 2 ≤ s →
        s ≤ Real.sqrt K / Real.log K → Real.log D ≤ C1 * K ^ Θ →
        (Real.log D / Real.log 2) * (1 + K / Real.log 2) *
          sourceSigma D d * (Real.log D) ^ (1 + Δ) * Real.exp (C * s) ≤
          Real.exp (Real.sqrt K / 2)) :=
    (eventually_ge_atTop KA).and (hcmp.and hpre)
  rcases eventually_atTop.1 hall with ⟨K0, hK0⟩
  refine ⟨K0, ?_, ?_⟩
  · exact hKA.trans (hK0 K0 le_rfl).1
  · intro S K N D s hK hlocal hD hs hsupper hsmall
    have hkdata := hK0 K hK
    have htail := claim145_caseA_lowS_lemma14_3_upper (N := N) S hlocal hD rfl hs
    have hfirst := hbigO D ⌈(D : ℝ) ^ (1 / s)⌉₊ K s
      hkdata.1 hD rfl hs hsupper hsmall
    have hsecond := hkdata.2.1.2 s hs hsupper
    have htarget := claim145_caseA_lowS_target_le_equation14_6_lower
      S hlocal hD hs (hkdata.2.2.2 (D : ℝ) s (by exact_mod_cast hD)
        hs hsupper hsmall)
    have hlower := claim14_5Scale_lower_of_proposition131ii
      S H (N := N) (D := (D : ℝ)) (d := d) (Δ := Δ)
        (σ := sourceSigma (D : ℝ) d) (K := K) (C := C) (M := 2) (s := s)
        (by exact_mod_cast (show 1 < D by omega))
        (sourceSigma_pos_of_nat_two_le hD) (by linarith) hs
        (fun sign t ht => hprop sign t ht)
    unfold ActualClaim145BoundAt
    simpa only [one_mul] using
      htail.trans (hfirst.trans (hsecond.trans (htarget.trans hlower)))

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiClaim145CaseAHighSScalar
section

open scoped Classical BigOperators
open Filter Topology Asymptotics

namespace MathlibNt.SieveTheory

open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1600000 in
theorem claim145_caseA_highS_sourceL_le_logK
    {D K C1 Θ : ℝ}
    (hD : 2 ≤ D) (hK : 3 ≤ K) (hlogK1 : 1 ≤ Real.log K)
    (hC1 : 0 < C1) (_hΘ : 0 ≤ Θ)
    (hsmall : Real.log D ≤ C1 * K ^ Θ) :
    suzukiSourceL D K ≤
      (Θ + 2 + |Real.log C1| + |Real.log (Real.log 2)|) * Real.log K := by
  have hD1 : 1 < D := by linarith
  have hD0 : 0 < D := by linarith
  have hK0 : 0 < K := by linarith
  have hlogD : 0 < Real.log D := Real.log_pos hD1
  have hKpow : 0 < K ^ Θ := Real.rpow_pos_of_pos hK0 _
  have hloglogD : Real.log (Real.log D) ≤ Real.log C1 + Θ * Real.log K := by
    have hh := Real.log_le_log hlogD hsmall
    rw [Real.log_mul (ne_of_gt hC1) (ne_of_gt hKpow), Real.log_rpow hK0 Θ] at hh
    exact hh
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbaseK : 1 + K / Real.log 2 ≤ K ^ 2 := by
    have hlog2half : (1 / 2 : ℝ) ≤ Real.log 2 := by
      linarith [Real.log_two_gt_d9]
    have hpart : K / Real.log 2 ≤ 2 * K := by
      apply (div_le_iff₀ hlog2).2
      nlinarith
    nlinarith [sq_nonneg (K - 3)]
  have hlogbase : Real.log (1 + K / Real.log 2) ≤ 2 * Real.log K := by
    have hbpos : 0 < 1 + K / Real.log 2 := by positivity
    have hh := Real.log_le_log hbpos hbaseK
    rw [Real.log_pow] at hh
    simpa using hh
  have hlogC1 : Real.log C1 ≤ |Real.log C1| * Real.log K :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hlogK1)
  have hloglog2 : -Real.log (Real.log 2) ≤
      |Real.log (Real.log 2)| * Real.log K :=
    (neg_le_abs _).trans (le_mul_of_one_le_right (abs_nonneg _) hlogK1)
  unfold suzukiSourceL
  rw [Real.log_div (ne_of_gt hlogD) (ne_of_gt hlog2)]
  nlinarith

set_option maxHeartbeats 1600000 in
theorem claim145_caseA_highS_sourceSigma_le_Kbound
    {D K C1 Θ d : ℝ}
    (hD : 2 ≤ D) (hK : 3 ≤ K) (hlogK1 : 1 ≤ Real.log K)
    (hC1 : 0 < C1) (_hΘ : 0 ≤ Θ) (hd : 0 < d)
    (hsmall : Real.log D ≤ C1 * K ^ Θ) :
    sourceSigma D d ≤
      (C1 ^ (1 / d)) *
        (Θ + |Real.log C1| + |Real.log (Real.log 2)| + |Real.log (Real.log 27 / Real.log 2 + 1)|)
        * K ^ (Θ / d) * Real.log K := by
  let R : ℝ := Real.log 27 / Real.log 2 + 1
  have hD1 : 1 < D := by linarith
  have hD0 : 0 < D := by linarith
  have hK0 : 0 < K := by linarith
  have hlogD : 0 < Real.log D := Real.log_pos hD1
  have hKpow : 0 < K ^ Θ := Real.rpow_pos_of_pos hK0 _
  have hC1pow : 0 < C1 ^ (1 / d) := Real.rpow_pos_of_pos hC1 _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hR0 : 0 < R := by
    dsimp [R]
    positivity
  have hpow : (Real.log D) ^ (1 / d) ≤ (C1 * K ^ Θ) ^ (1 / d) := by
    exact Real.rpow_le_rpow hlogD.le hsmall (by positivity : 0 ≤ 1 / d)
  have hpow' : (Real.log D) ^ (1 / d) ≤ C1 ^ (1 / d) * K ^ (Θ / d) := by
    calc
      (Real.log D) ^ (1 / d) ≤ (C1 * K ^ Θ) ^ (1 / d) := hpow
      _ = C1 ^ (1 / d) * K ^ (Θ / d) := by
        rw [Real.mul_rpow hC1.le (Real.rpow_nonneg hK0.le _),
          ← Real.rpow_mul hK0.le]
        congr 2
        exact mul_one_div Θ d
  have hlog27D_eq : Real.log (27 * D) = Real.log 27 + Real.log D := by
    rw [Real.log_mul (by norm_num : (27 : ℝ) ≠ 0) (ne_of_gt hD0)]
  have hlogD2 : Real.log 2 ≤ Real.log D :=
    Real.strictMonoOn_log.monotoneOn (by norm_num) hD0 hD
  have hlog27D_bound : Real.log (27 * D) ≤ R * Real.log D := by
    rw [hlog27D_eq]
    have hc : 0 ≤ Real.log 27 / Real.log 2 := by positivity
    have hh := mul_le_mul_of_nonneg_left hlogD2 hc
    dsimp [R]
    calc
      Real.log 27 + Real.log D =
          (Real.log 27 / Real.log 2) * Real.log 2 + Real.log D := by
            field_simp
      _ ≤ (Real.log 27 / Real.log 2) * Real.log D + Real.log D := by
        simpa [add_comm] using add_le_add_right hh (Real.log D)
      _ = (Real.log 27 / Real.log 2 + 1) * Real.log D := by ring
  have hlog27D_one : 1 < Real.log (27 * D) := by
    rw [Real.lt_log_iff_exp_lt (by positivity : 0 < 27 * D)]
    nlinarith [Real.exp_one_lt_three]
  have hlog27D : 0 < Real.log (27 * D) := zero_lt_one.trans hlog27D_one
  have hll : Real.log (Real.log (27 * D)) ≤
      Real.log R + Real.log (Real.log D) := by
    have hh := Real.log_le_log hlog27D hlog27D_bound
    rw [Real.log_mul (ne_of_gt hR0) (ne_of_gt hlogD)] at hh
    exact hh
  have hloglogD : Real.log (Real.log D) ≤ Real.log C1 + Θ * Real.log K := by
    have hh := Real.log_le_log hlogD hsmall
    rw [Real.log_mul (ne_of_gt hC1) (ne_of_gt hKpow), Real.log_rpow hK0 Θ] at hh
    exact hh
  have hlogterm :
      Real.log (Real.log (27 * D)) ≤
        (Θ + |Real.log C1| + |Real.log (Real.log 2)| + |Real.log R|) * Real.log K := by
    have hlogC1 : Real.log C1 ≤ |Real.log C1| * Real.log K :=
      (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hlogK1)
    have hlogR : Real.log R ≤ |Real.log R| * Real.log K :=
      (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hlogK1)
    have hbonus : 0 ≤ |Real.log (Real.log 2)| * Real.log K := by positivity
    nlinarith [hll, hloglogD]
  unfold sourceSigma
  calc
    (Real.log D) ^ (1 / d) * Real.log (Real.log (27 * D)) ≤
        (C1 ^ (1 / d) * K ^ (Θ / d)) *
          ((Θ + |Real.log C1| + |Real.log (Real.log 2)| + |Real.log R|) * Real.log K) := by
      exact mul_le_mul hpow' hlogterm (Real.log_pos hlog27D_one).le
        (mul_nonneg hC1pow.le (Real.rpow_nonneg hK0.le _))
    _ = _ := by
      dsimp [R]
      ring

set_option maxHeartbeats 1600000 in
theorem claim145_caseA_highS_log_gain_of_growth_with_constant
    {D K s d C1 Θ A : ℝ}
    (hD : 1 < D) (hK : 1 < K) (hs : 1 < s)
    (_hC1 : 0 < C1)
    (hchain : Real.log D ≤ C1 * (16 : ℝ) ^ Θ * s ^ (2 * Θ) *
      (Real.log s) ^ (2 * Θ))
    (hgrowth :
      (Real.exp A * C1 * (16 : ℝ) ^ Θ) * (Real.log s) ^ (2 * Θ) *
          (Real.log (3 * K) * (Real.log (3 * s)) ^ 2) ≤
        s ^ (d - 2 * Θ)) :
    s * (Real.log (Real.log (3 * K)) +
        2 * Real.log (Real.log (3 * s)) + A) ≤
      s * Real.log (1 + s ^ d / Real.log D) := by
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hlogK3 : 0 < Real.log (3 * K) := Real.log_pos (by nlinarith)
  have hlogs3 : 0 < Real.log (3 * s) := Real.log_pos (by nlinarith)
  have hs0 : 0 < s := by linarith
  have hlogs : 0 < Real.log s := Real.log_pos hs
  let B : ℝ := Real.exp A * (Real.log (3 * K) * (Real.log (3 * s)) ^ 2)
  have hB : 0 < B := by
    dsimp [B]
    positivity
  have hdenBound : Real.log D * B ≤ s ^ d := by
    have hchain' := mul_le_mul_of_nonneg_right hchain hB.le
    have hpowid : s ^ d = s ^ (d - 2 * Θ) * s ^ (2 * Θ) := by
      rw [← Real.rpow_add hs0]
      congr 1
      ring
    rw [hpowid]
    dsimp [B] at hchain' ⊢
    have hsPow : 0 ≤ s ^ (2 * Θ) := Real.rpow_nonneg hs0.le _
    calc
      Real.log D *
          (Real.exp A * (Real.log (3 * K) * Real.log (3 * s) ^ 2)) ≤
          (C1 * 16 ^ Θ * s ^ (2 * Θ) * Real.log s ^ (2 * Θ)) *
            (Real.exp A * (Real.log (3 * K) * Real.log (3 * s) ^ 2)) := hchain'
      _ = ((Real.exp A * C1 * 16 ^ Θ) * Real.log s ^ (2 * Θ) *
            (Real.log (3 * K) * Real.log (3 * s) ^ 2)) * s ^ (2 * Θ) := by ring
      _ ≤ s ^ (d - 2 * Θ) * s ^ (2 * Θ) :=
        mul_le_mul_of_nonneg_right hgrowth hsPow
  have hratio : B ≤ s ^ d / Real.log D := by
    exact (le_div_iff₀ hlogD).2 (by simpa [mul_comm] using hdenBound)
  have hBone : B ≤ 1 + s ^ d / Real.log D :=
    hratio.trans (le_add_of_nonneg_left (by norm_num))
  have hbase : 0 < 1 + s ^ d / Real.log D := by positivity
  have hlog := Real.log_le_log hB hBone
  have hlogB : Real.log B = A + Real.log (Real.log (3 * K)) +
      2 * Real.log (Real.log (3 * s)) := by
    dsimp [B]
    rw [Real.log_mul (Real.exp_ne_zero A)
      (ne_of_gt (mul_pos hlogK3 (sq_pos_of_pos hlogs3))),
      Real.log_exp, Real.log_mul (ne_of_gt hlogK3)
        (ne_of_gt (sq_pos_of_pos hlogs3)), Real.log_pow]
    ring
  rw [hlogB] at hlog
  apply mul_le_mul_of_nonneg_left _ hs0.le
  linarith

set_option maxHeartbeats 1600000 in
theorem claim145_caseA_highS_log_gain_with_constant_eventually
    {d C1 Θ A : ℝ}
    (hC1 : 0 < C1) (hΘ : 0 ≤ Θ) (hgap : 0 < d - 2 * Θ) :
    ∀ᶠ K : ℝ in atTop, 2 ≤ K ∧ ∀ D s : ℝ, 2 ≤ D → 4 ≤ s →
      Real.sqrt K / Real.log K ≤ s →
      Real.log K ≤ 4 * Real.log s →
      Real.log D ≤ C1 * K ^ Θ →
      s * (Real.log (Real.log (3 * K)) +
          2 * Real.log (Real.log (3 * s)) + A) ≤
        s * Real.log (1 + s ^ d / Real.log D) := by
  let B : ℝ := 32 * Real.exp A * C1 * (16 : ℝ) ^ Θ
  have hBpos : 0 < B := by
    dsimp [B]
    positivity
  have hS : ∀ᶠ t : ℝ in atTop,
      B * (Real.log t) ^ (2 * Θ + 3) ≤ t ^ (d - 2 * Θ) :=
    MathlibNt.Analysis.eventually_const_mul_log_rpow_le_rpow B (2 * Θ + 3) hgap
  rcases eventually_atTop.1 hS with ⟨S0, hS0⟩
  have hsqrtS : ∀ᶠ K : ℝ in atTop, S0 ≤ Real.sqrt K / Real.log K := by
    filter_upwards [MathlibNt.Analysis.eventually_const_mul_log_rpow_le_rpow S0 1
      (by norm_num : (0 : ℝ) < 1 / 2),
      Real.tendsto_log_atTop.eventually_gt_atTop 0] with K hlarge hlogK
    rw [Real.rpow_one, ← Real.sqrt_eq_rpow] at hlarge
    exact (le_div_iff₀ hlogK).2 hlarge
  filter_upwards [eventually_ge_atTop (3 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop 1,
      claim145_caseA_highS_log_relation_eventually, hsqrtS]
      with K hK3 hlogK1 hrel hsqrtSK
  have hK1 : 1 < K := lt_of_lt_of_le (by norm_num) hK3
  refine ⟨(show (2 : ℝ) ≤ K by linarith), ?_⟩
  intro D s hD hs hsqrt hlogrel hsmall
  have hD1 : 1 < D := by linarith
  have hs1 : 1 < s := by linarith
  have hlog3s : Real.log (3 * s) ≤ 2 * Real.log s := by
    have hs0 : 0 < s := by linarith
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (ne_of_gt hs0)]
    have hlog3le : Real.log 3 ≤ Real.log s :=
      Real.strictMonoOn_log.monotoneOn (by norm_num) hs0 (by linarith : (3 : ℝ) ≤ s)
    linarith
  have hlog3s0 : 0 ≤ Real.log (3 * s) := (Real.log_pos (by nlinarith)).le
  have hlog3K : Real.log (3 * K) ≤ 2 * Real.log K := by
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0)
      (ne_of_gt (by linarith : 0 < K))]
    have hlog3le : Real.log 3 ≤ Real.log K :=
      Real.strictMonoOn_log.monotoneOn (by norm_num) (by linarith : 0 < K)
        (by linarith : (3 : ℝ) ≤ K)
    linarith
  have hBbound :
      Real.log (3 * K) * (Real.log (3 * s)) ^ 2 ≤ 32 * (Real.log s) ^ 3 := by
    have hsq : (Real.log (3 * s)) ^ 2 ≤ 4 * (Real.log s) ^ 2 := by
      have hlogs0 : 0 ≤ Real.log s := Real.log_nonneg (by linarith)
      have hh := (sq_le_sq₀ hlog3s0 (by positivity : 0 ≤ 2 * Real.log s)).2 hlog3s
      nlinarith
    calc
      Real.log (3 * K) * (Real.log (3 * s)) ^ 2 ≤
          (2 * Real.log K) * (4 * (Real.log s) ^ 2) := by
        gcongr
      _ ≤ (8 * Real.log s) * (4 * (Real.log s) ^ 2) := by
        have hsq0 : 0 ≤ 4 * (Real.log s) ^ 2 := by positivity
        nlinarith
      _ = 32 * (Real.log s) ^ 3 := by ring
  have hchain := claim145_caseA_highS_power_chain hK1 hsqrt hlogrel hC1.le hΘ hsmall
  have hgrowth :
      (Real.exp A * C1 * (16 : ℝ) ^ Θ) * (Real.log s) ^ (2 * Θ) *
          (Real.log (3 * K) * (Real.log (3 * s)) ^ 2) ≤
        s ^ (d - 2 * Θ) := by
    have hfront : 0 ≤ Real.exp A * C1 * (16 : ℝ) ^ Θ * (Real.log s) ^ (2 * Θ) := by
      exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos A).le hC1.le)
        (Real.rpow_nonneg (by norm_num) _))
        (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
    have hsGrow :
        B * (Real.log s) ^ (2 * Θ + 3) ≤ s ^ (d - 2 * Θ) :=
      hS0 s (hsqrtSK.trans hsqrt)
    have hpowSplit :
        (Real.log s) ^ (2 * Θ) * (32 * (Real.log s) ^ 3) =
          32 * (Real.log s) ^ (2 * Θ + 3) := by
      calc
        _ = 32 * ((Real.log s) ^ (2 * Θ) * (Real.log s) ^ 3) := by ring
        _ = _ := by
          rw [← Real.rpow_natCast (Real.log s) 3,
            ← Real.rpow_add (Real.log_pos (by linarith : 1 < s))]
          norm_num
    calc
      (Real.exp A * C1 * 16 ^ Θ) * Real.log s ^ (2 * Θ) *
          (Real.log (3 * K) * Real.log (3 * s) ^ 2) ≤
        (Real.exp A * C1 * 16 ^ Θ) * Real.log s ^ (2 * Θ) *
          (32 * (Real.log s) ^ 3) := by
            exact mul_le_mul_of_nonneg_left hBbound hfront
      _ = B * (Real.log s) ^ (2 * Θ + 3) := by
        dsimp [B]
        calc
          _ = (Real.exp A * C1 * 16 ^ Θ) *
              (Real.log s ^ (2 * Θ) * (32 * Real.log s ^ 3)) := by ring
          _ = _ := by rw [hpowSplit]; ring
      _ ≤ s ^ (d - 2 * Θ) := hsGrow
  exact claim145_caseA_highS_log_gain_of_growth_with_constant
    hD1 hK1 hs1 hC1 hchain hgrowth

set_option maxHeartbeats 1600000 in
theorem claim145_caseA_highS_exp_le_profile
    {D K s d C : ℝ}
    (hD : 1 < D) (hK : 1 < K) (hs : 4 ≤ s)
    (hL1 : 1 ≤ suzukiSourceL D K)
    (hsourceLarge : Real.exp 1 * suzukiSourceL D K ≤ s - 2)
    (hLprod : suzukiSourceL D K ≤ Real.log (3 * K) * Real.log (3 * s))
    (hgain :
      s * (Real.log (Real.log (3 * K)) +
          2 * Real.log (Real.log (3 * s)) + (C + 3 + Real.log 2)) ≤
        s * Real.log (1 + s ^ d / Real.log D)) :
    Real.exp
        (suzukiSourceL D K +
          (s - 2) *
            (1 + Real.log (suzukiSourceL D K) - Real.log (s - 2))) ≤
      (1 + s ^ d / Real.log D) ^ s * proposition131iiLowerProfile C s := by
  have hs0 : 0 < s := by linarith
  have hs2 : 0 < s - 2 := by linarith
  have hLs : suzukiSourceL D K ≤ s := by
    have hE : 1 ≤ Real.exp 1 := (Real.one_le_exp zero_le_one)
    have hL0 : 0 ≤ suzukiSourceL D K := by linarith
    have hmul : suzukiSourceL D K ≤ Real.exp 1 * suzukiSourceL D K := by
      nlinarith [mul_le_mul_of_nonneg_right hE hL0]
    linarith
  have hlogHalf : Real.log s - Real.log 2 ≤ Real.log (s - 2) := by
    have hsHalf : s / 2 ≤ s - 2 := by linarith
    rw [← Real.log_div (ne_of_gt hs0) (by norm_num : (2 : ℝ) ≠ 0)]
    exact Real.log_le_log (by positivity) hsHalf
  have hlogL0 : 0 ≤ Real.log (suzukiSourceL D K) := Real.log_nonneg hL1
  have hlog3K : 0 < Real.log (3 * K) := Real.log_pos (by nlinarith)
  have hlog3s : 0 < Real.log (3 * s) := Real.log_pos (by nlinarith)
  have hlogL :
      Real.log (suzukiSourceL D K) ≤
        Real.log (Real.log (3 * K)) + Real.log (Real.log (3 * s)) := by
    have h := Real.log_le_log (lt_of_lt_of_le zero_lt_one hL1) hLprod
    rw [Real.log_mul (ne_of_gt hlog3K) (ne_of_gt hlog3s)] at h
    exact h
  have htwoLogs : 2 * Real.log s ≤ s := by
    have hsdiv : 0 < s / 2 := by positivity
    have hlogdiv := Real.log_le_sub_one_of_pos hsdiv
    have hlog2 : Real.log 2 ≤ 1 := by
      have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at hh ⊢
      exact hh
    have hlogeq : Real.log s = Real.log 2 + Real.log (s / 2) := by
      rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : s / 2 ≠ 0)]
      congr 1
      ring
    rw [hlogeq]
    nlinarith
  have hExp :
      suzukiSourceL D K +
          (s - 2) * (1 + Real.log (suzukiSourceL D K) - Real.log (s - 2)) ≤
        s * (Real.log (Real.log (3 * K)) +
          Real.log (Real.log (3 * s)) + (3 + Real.log 2)) -
          s * Real.log s := by
    have hstep :
        suzukiSourceL D K +
            (s - 2) * (1 + Real.log (suzukiSourceL D K) - Real.log (s - 2)) ≤
          suzukiSourceL D K + s + s * Real.log (suzukiSourceL D K) -
            (s - 2) * (Real.log s - Real.log 2) := by
      have h1 : (s - 2) * Real.log (suzukiSourceL D K) ≤ s * Real.log (suzukiSourceL D K) := by
        exact mul_le_mul_of_nonneg_right (by linarith) hlogL0
      have h2 : -(s - 2) * Real.log (s - 2) ≤ -(s - 2) * (Real.log s - Real.log 2) := by
        nlinarith
      nlinarith
    have hstep' :
        suzukiSourceL D K + s + s * Real.log (suzukiSourceL D K) -
            (s - 2) * (Real.log s - Real.log 2) ≤
          s * Real.log (suzukiSourceL D K) + (3 + Real.log 2) * s -
            s * Real.log s := by
      have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
      nlinarith [hLs, htwoLogs]
    have hstep'' :
        s * Real.log (suzukiSourceL D K) + (3 + Real.log 2) * s - s * Real.log s ≤
          s * (Real.log (Real.log (3 * K)) +
            Real.log (Real.log (3 * s)) + (3 + Real.log 2)) -
            s * Real.log s := by
      have hm := mul_le_mul_of_nonneg_left hlogL hs0.le
      nlinarith
    exact hstep.trans <| hstep'.trans hstep''
  have hfinalExp :
      suzukiSourceL D K +
          (s - 2) * (1 + Real.log (suzukiSourceL D K) - Real.log (s - 2)) ≤
        s * Real.log (1 + s ^ d / Real.log D) -
          s * Real.log s - s * Real.log (Real.log (3 * s)) - C * s := by
    have := hgain
    nlinarith [hExp]
  apply Real.exp_le_exp.mpr at hfinalExp
  unfold proposition131iiLowerProfile
  calc
    _ ≤ Real.exp (s * Real.log (1 + s ^ d / Real.log D) -
        s * Real.log s - s * Real.log (Real.log (3 * s)) - C * s) := hfinalExp
    _ = _ := by
      have hlogD : 0 < Real.log D := Real.log_pos hD
      have hbase : 0 < 1 + s ^ d / Real.log D := by
        have hpow : 0 ≤ s ^ d := Real.rpow_nonneg hs0.le _
        positivity
      rw [Real.rpow_def_of_pos hbase, ← Real.exp_add]
      congr 1
      ring

set_option maxHeartbeats 1600000 in
theorem claim145_caseA_highS_front_factor_eventually_uniform_in_S
    {d Δ C1 Θ : ℝ}
    (hC1 : 0 < C1) (hΘ : 0 ≤ Θ)
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1)
    (hgap : 0 < d - 2 * Θ) :
    ∀ᶠ K : ℝ in atTop, 2 ≤ K ∧ ∀ (S : BoundingSieve) (D s : ℝ),
      HasDimensionOneLocalProductBound S K →
      2 ≤ D → 4 ≤ s →
      Real.sqrt K / Real.log K ≤ s →
      Real.log D ≤ C1 * K ^ Θ →
      1 ≤ claim14_5VProduct S D *
        (Real.exp (Real.sqrt K) / (Real.log D * sourceSigma D d)) *
        s * (Real.log D) ^ (-Δ) := by
  have hd0 : 0 < d := by linarith
  let Aσ : ℝ :=
    (C1 ^ (1 / d)) *
      (Θ + |Real.log C1| + |Real.log (Real.log 2)| +
        |Real.log (Real.log 27 / Real.log 2 + 1)|)
  have hAσ : 0 ≤ Aσ := by dsimp [Aσ]; positivity
  have hpowGap : 0 < (d - 2 * Θ) / (2 * d) := by positivity
  have hdom : ∀ᶠ K : ℝ in atTop,
      Aσ * (Real.log K) ^ 2 ≤ K ^ ((d - 2 * Θ) / (2 * d)) := by
    simpa only [Real.rpow_two] using
      MathlibNt.Analysis.eventually_const_mul_log_rpow_le_rpow Aσ 2 hpowGap
  let Q : ℝ := 3 * |Real.log C1| + |Real.log (Real.log 2)| + 3 * Θ + 2
  have hQ0 : 0 ≤ Q := by dsimp [Q]; positivity
  have hprefLog0 : ∀ᶠ K : ℝ in atTop, 4 * Q * Real.log K ≤ Real.sqrt K := by
    simpa only [Real.rpow_one, ← Real.sqrt_eq_rpow] using
      MathlibNt.Analysis.eventually_const_mul_log_rpow_le_rpow (4 * Q) 1
        (by norm_num : (0 : ℝ) < 1 / 2)
  have hpref0 : ∀ᶠ K : ℝ in atTop, ∀ D : ℝ, 2 ≤ D →
      Real.log D ≤ C1 * K ^ Θ →
      (Real.log D / Real.log 2) * (1 + K / Real.log 2) *
          (Real.log D) ^ (1 + Δ) ≤ Real.exp (Real.sqrt K / 2) := by
    filter_upwards [eventually_ge_atTop (3 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop 1,
      Real.tendsto_sqrt_atTop.eventually_ge_atTop (4 * Q), hprefLog0]
      with K hK3 hlogK1 hsqrtQ hsmallLog
    have hK0 : 0 < K := by linarith
    have hK1 : 1 < K := by linarith
    have hlogK : 0 < Real.log K := zero_lt_one.trans_le hlogK1
    have hsqrt0 : 0 ≤ Real.sqrt K := Real.sqrt_nonneg K
    have hQlog : Q * Real.log K ≤ Real.sqrt K / 4 := by linarith
    have hQ : Q ≤ Real.sqrt K / 4 := by nlinarith
    intro D hD hsmall
    have hD1 : 1 < D := by linarith
    have hlogD : 0 < Real.log D := Real.log_pos hD1
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hKpow : 0 < K ^ Θ := Real.rpow_pos_of_pos hK0 _
    have hloglogD : Real.log (Real.log D) ≤ Real.log C1 + Θ * Real.log K := by
      have hh := Real.log_le_log hlogD hsmall
      rw [Real.log_mul (ne_of_gt hC1) (ne_of_gt hKpow), Real.log_rpow hK0 Θ] at hh
      exact hh
    have hcap : Real.log (Real.log D) ≤ (|Real.log C1| + Θ) * Real.log K := by
      have hc := (le_abs_self (Real.log C1)).trans
        (le_mul_of_one_le_right (abs_nonneg _) hlogK1)
      nlinarith only [hloglogD, hc]
    have hpaid : (1 + Δ) * Real.log (Real.log D) ≤
        2 * ((|Real.log C1| + Θ) * Real.log K) :=
      (mul_le_mul_of_nonneg_left hcap (by linarith)).trans
        (mul_le_mul_of_nonneg_right (by linarith : 1 + Δ ≤ 2) (by positivity))
    have hL := claim145_caseA_highS_sourceL_le_logK hD hK3 hlogK1 hC1 hΘ hsmall
    let P := (Real.log D / Real.log 2) * (1 + K / Real.log 2) *
      (Real.log D) ^ (1 + Δ)
    have hPpos : 0 < P := by dsimp [P]; positivity
    have hlogP : Real.log P ≤ Q * (Real.log K + 1) := by
      have hid : Real.log P = suzukiSourceL D K +
          (1 + Δ) * Real.log (Real.log D) := by
        dsimp [P, suzukiSourceL]
        rw [Real.log_mul (by positivity : Real.log D / Real.log 2 *
            (1 + K / Real.log 2) ≠ 0) (by positivity : Real.log D ^ (1 + Δ) ≠ 0),
          Real.log_mul (by positivity : Real.log D / Real.log 2 ≠ 0)
            (by positivity : 1 + K / Real.log 2 ≠ 0), Real.log_rpow hlogD]
      rw [hid]
      dsimp [Q] at hQ0 ⊢
      nlinarith only [hL, hpaid, hQ0]
    calc
      P = Real.exp (Real.log P) := (Real.exp_log hPpos).symm
      _ ≤ Real.exp (Real.sqrt K / 2) := by
        apply Real.exp_le_exp.mpr
        exact hlogP.trans (by nlinarith [hQlog, hQ])
  filter_upwards [eventually_ge_atTop (3 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop 1, hdom, hpref0]
      with K hK3 hlogK1 hdomK hpref0K
  have hK1 : 1 < K := lt_of_lt_of_le (by norm_num) hK3
  have hlogK : 0 < Real.log K := zero_lt_one.trans_le hlogK1
  refine ⟨(show (2 : ℝ) ≤ K by linarith), ?_⟩
  intro S D s hlocal hD hs hsqrt hsmall
  have hσbound :=
    claim145_caseA_highS_sourceSigma_le_Kbound (D := D) (K := K) (C1 := C1)
      (Θ := Θ) (d := d) hD hK3 hlogK1 hC1 hΘ hd0 hsmall
  have hsigmaMain : sourceSigma D d ≤ Real.sqrt K / Real.log K := by
    calc
      sourceSigma D d ≤ Aσ * K ^ (Θ / d) * Real.log K := by
        simpa [Aσ] using hσbound
      _ ≤ K ^ ((d - 2 * Θ) / (2 * d)) *
          (K ^ (Θ / d) / Real.log K) := by
        have hscale : 0 ≤ K ^ (Θ / d) / Real.log K := by positivity
        have hh := mul_le_mul_of_nonneg_right hdomK hscale
        rw [show Aσ * K ^ (Θ / d) * Real.log K =
          (Aσ * Real.log K ^ 2) * (K ^ (Θ / d) / Real.log K) by
            field_simp [hlogK.ne']]
        exact hh
      _ = Real.sqrt K / Real.log K := by
        have hsum : (d - 2 * Θ) / (2 * d) + Θ / d = (1 / 2 : ℝ) := by
          field_simp [hd0.ne']
          ring
        rw [show K ^ ((d - 2 * Θ) / (2 * d)) *
            (K ^ (Θ / d) / Real.log K) =
            (K ^ ((d - 2 * Θ) / (2 * d)) * K ^ (Θ / d)) / Real.log K by ring,
          ← Real.rpow_add (by linarith : 0 < K), hsum, Real.sqrt_eq_rpow]
  have hsigmaLe : sourceSigma D d ≤ s := hsigmaMain.trans hsqrt
  have hprefBase :
      (Real.log D / Real.log 2) * (1 + K / Real.log 2) *
          (Real.log D) ^ (1 + Δ) ≤ Real.exp (Real.sqrt K / 2) :=
    hpref0K D hD hsmall
  have hlocalFactor :=
    claim14_5VProduct_lower_of_localProduct (S := S) (D := D) (K := K) hD hlocal
  have hlogD : 0 < Real.log D := Real.log_pos (by linarith)
  have hσpos : 0 < sourceSigma D d := by
    unfold sourceSigma
    have hinner : 1 < Real.log (27 * D) := by
      rw [Real.lt_log_iff_exp_lt (by positivity : 0 < 27 * D)]
      nlinarith [Real.exp_one_lt_three]
    exact mul_pos (Real.rpow_pos_of_pos hlogD _) (Real.log_pos hinner)
  have haux :
      (Real.log D / Real.log 2) * (1 + K / Real.log 2) *
          (Real.log D) ^ (1 + Δ) * sourceSigma D d ≤
        s * Real.exp (Real.sqrt K) := by
    calc
      _ ≤ Real.exp (Real.sqrt K / 2) * s := by gcongr
      _ ≤ s * Real.exp (Real.sqrt K) := by
        have he : Real.exp (Real.sqrt K / 2) ≤ Real.exp (Real.sqrt K) := by
          exact Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_nonneg K])
        nlinarith [mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ s)]
  let R := (Real.log D / Real.log 2) * (1 + K / Real.log 2)
  have hRpos : 0 < R := by dsimp [R]; positivity
  have hdenpos : 0 < R * (Real.log D) ^ (1 + Δ) * sourceSigma D d := by
    positivity
  have hdiv : 1 ≤ (s * Real.exp (Real.sqrt K)) /
      (R * (Real.log D) ^ (1 + Δ) * sourceSigma D d) :=
    (le_div_iff₀ hdenpos).2 (by simpa [R] using haux)
  have hscaleR : R ≤
      (Real.exp (Real.sqrt K) / (Real.log D * sourceSigma D d)) * s *
        (Real.log D) ^ (-Δ) := by
    have hh := mul_le_mul_of_nonneg_left hdiv hRpos.le
    calc
      R = R * 1 := (mul_one R).symm
      _ ≤ R * ((s * Real.exp (Real.sqrt K)) /
          (R * (Real.log D) ^ (1 + Δ) * sourceSigma D d)) := hh
      _ = _ := by
        dsimp [R]
        rw [Real.rpow_neg hlogD.le, Real.rpow_add hlogD, Real.rpow_one]
        field_simp [hlogD.ne', hσpos.ne',
          (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  have hscale0 : 0 ≤
      (Real.exp (Real.sqrt K) / (Real.log D * sourceSigma D d)) * s *
        (Real.log D) ^ (-Δ) := by positivity
  have hV : 0 ≤ claim14_5VProduct S D := by
    simpa [claim14_5VProduct, suzukiVProduct] using (suzukiVProduct_pos S D).le
  calc
    1 ≤ claim14_5VProduct S D *
        ((Real.log D / Real.log 2) * (1 + K / Real.log 2)) := hlocalFactor
    _ ≤ claim14_5VProduct S D *
        ((Real.exp (Real.sqrt K) / (Real.log D * sourceSigma D d)) * s *
          (Real.log D) ^ (-Δ)) := by
      dsimp [R] at hscaleR
      exact mul_le_mul_of_nonneg_left hscaleR hV
    _ = _ := by ring

set_option maxHeartbeats 1600000 in
theorem claim145_caseA_highS_habsorb_eventually_uniform_in_S
    {d Δ C1 Θ C : ℝ}
    (hC1 : 0 < C1) (hΘ : 0 ≤ Θ)
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1)
    (hgap : 0 < d - 2 * Θ) :
    ∀ᶠ K : ℝ in atTop, 2 ≤ K ∧ ∀ (S : BoundingSieve) (D s : ℝ),
      HasDimensionOneLocalProductBound S K →
      2 ≤ D → 4 ≤ s →
      Real.sqrt K / Real.log K ≤ s →
      Real.log D ≤ C1 * K ^ Θ →
      1 ≤ suzukiSourceL D K →
      Real.exp 1 * suzukiSourceL D K ≤ s - 2 →
      suzukiSourceL D K ≤ Real.log (3 * K) * Real.log (3 * s) →
      Real.exp
          (suzukiSourceL D K + (s - 2) *
            (1 + Real.log (suzukiSourceL D K) - Real.log (s - 2))) ≤
        claim14_5VProduct S D *
          (Real.exp (Real.sqrt K) / (Real.log D * sourceSigma D d)) *
          ((1 + s ^ d / Real.log D) ^ s * s *
            proposition131iiLowerProfile C s) *
          (Real.log D) ^ (-Δ) := by
  filter_upwards [claim145_caseA_highS_log_gain_with_constant_eventually
      (d := d) (C1 := C1) (Θ := Θ) (A := C + 3 + Real.log 2)
      hC1 hΘ hgap,
    claim145_caseA_highS_front_factor_eventually_uniform_in_S hC1 hΘ hΔ0 hΔ1 hgap,
    claim145_caseA_highS_log_relation_eventually]
      with K hgainK hfrontK hrelK
  refine ⟨hgainK.1, ?_⟩
  intro S D s hlocal hD hs hsqrt hsmall hL1 hsourceLarge hLprod
  have hlogrel : Real.log K ≤ 4 * Real.log s := hrelK.2 s hsqrt
  have hgain' := hgainK.2 D s hD hs hsqrt hlogrel hsmall
  have hexp := claim145_caseA_highS_exp_le_profile
    (D := D) (K := K) (s := s) (d := d) (C := C)
    (by linarith) (by linarith) hs hL1 hsourceLarge hLprod hgain'
  have hfront := hfrontK.2 S D s hlocal hD hs hsqrt hsmall
  have hlogD : 0 < Real.log D := Real.log_pos (by linarith)
  have hbase : 0 < 1 + s ^ d / Real.log D := by positivity
  have htail0 : 0 ≤ (1 + s ^ d / Real.log D) ^ s *
      proposition131iiLowerProfile C s := by
    exact mul_nonneg (Real.rpow_nonneg hbase.le _) (Real.exp_pos _).le
  calc
    _ ≤ (1 + s ^ d / Real.log D) ^ s *
        proposition131iiLowerProfile C s := hexp
    _ ≤ (claim14_5VProduct S D *
          (Real.exp (Real.sqrt K) / (Real.log D * sourceSigma D d)) *
          s * (Real.log D) ^ (-Δ)) *
        ((1 + s ^ d / Real.log D) ^ s *
          proposition131iiLowerProfile C s) := by
      calc
        _ = 1 * ((1 + s ^ d / Real.log D) ^ s *
            proposition131iiLowerProfile C s) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hfront htail0
    _ = _ := by ring

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiClaim145CaseAHighSSourceLarge
section

open scoped Classical BigOperators
open Filter Topology Asymptotics

namespace MathlibNt.SieveTheory

open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1600000 in
theorem claim145_caseA_highS_sourceLarge_eventually
    {C1 Θ : ℝ} (hC1 : 0 < C1) (hΘ : 0 ≤ Θ) :
    ∀ᶠ K : ℝ in atTop, 2 ≤ K ∧ ∀ (D : ℕ) (s : ℝ),
      2 ≤ D → 2 ≤ s → Real.sqrt K / Real.log K ≤ s →
      Real.log (D : ℝ) ≤ C1 * K ^ Θ →
      Real.exp 1 * suzukiSourceL (D : ℝ) K ≤ s - 2 := by
  let A : ℝ := Θ + 2 + |Real.log C1| + |Real.log (Real.log 2)|
  let B : ℝ := Real.exp 1 * A + 2
  have hA : 0 < A := by
    dsimp [A]
    linarith [abs_nonneg (Real.log C1), abs_nonneg (Real.log (Real.log 2))]
  have hB : 0 < B := by dsimp [B]; positivity
  have hlo :=
    (isLittleO_log_rpow_rpow_atTop 2 (show (0 : ℝ) < 1 / 2 by norm_num)).bound
      (show (0 : ℝ) < 1 / (B + 1) by positivity)
  filter_upwards [eventually_ge_atTop (3 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop 1, hlo] with K hK3 hlogK1 hloK
  have hK1 : 1 < K := by linarith
  have hK0 : 0 < K := by linarith
  have hlogK : 0 < Real.log K := Real.log_pos hK1
  have hsqrt0 : 0 ≤ Real.sqrt K := Real.sqrt_nonneg K
  have hpow0 : 0 ≤ K ^ (1 / 2 : ℝ) := Real.rpow_nonneg hK0.le _
  change |Real.log K ^ (2 : ℝ)| ≤
    1 / (B + 1) * |K ^ (1 / 2 : ℝ)| at hloK
  rw [Real.rpow_two, abs_of_nonneg (sq_nonneg _), abs_of_nonneg hpow0,
    ← Real.sqrt_eq_rpow] at hloK
  have hscaled := mul_le_mul_of_nonneg_left hloK hB.le
  have hfrac : B * (1 / (B + 1)) ≤ 1 := by
    rw [← mul_div_assoc, mul_one]
    exact (div_le_one (by positivity : 0 < B + 1)).2 (by linarith : B ≤ B + 1)
  have hroot : B * (Real.log K) ^ 2 ≤ Real.sqrt K := by
    calc
      B * (Real.log K) ^ 2 ≤
          (B * (1 / (B + 1))) * Real.sqrt K := by nlinarith
      _ ≤ 1 * Real.sqrt K := mul_le_mul_of_nonneg_right hfrac hsqrt0
      _ = Real.sqrt K := one_mul _
  refine ⟨(show (2 : ℝ) ≤ K by linarith), ?_⟩
  intro D s hD hs hsqrt hsmall
  have hLD := claim145_caseA_highS_sourceL_le_logK
    (D := (D : ℝ)) (K := K) (C1 := C1) (Θ := Θ)
    (by exact_mod_cast hD) hK3 hlogK1 hC1 hΘ hsmall
  have hmain : Real.exp 1 * suzukiSourceL (D : ℝ) K + 2 ≤
      Real.sqrt K / Real.log K := by
    apply (le_div_iff₀ hlogK).2
    have hA0 : 0 ≤ A := hA.le
    have hlogK0 : 0 ≤ Real.log K := hlogK.le
    have hLD' : Real.exp 1 * suzukiSourceL (D : ℝ) K ≤
        Real.exp 1 * A * Real.log K := by
      calc
        Real.exp 1 * suzukiSourceL (D : ℝ) K ≤
            Real.exp 1 * (A * Real.log K) :=
          mul_le_mul_of_nonneg_left hLD (Real.exp_pos 1).le
        _ = Real.exp 1 * A * Real.log K := by ring
    have hleft :
        (Real.exp 1 * suzukiSourceL (D : ℝ) K + 2) * Real.log K ≤
          B * (Real.log K) ^ 2 := by
      dsimp [B]
      nlinarith
    exact hleft.trans hroot
  linarith

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiClaim145CaseAHighSFinal
section

open scoped Classical BigOperators
open Filter Topology Asymptotics

namespace MathlibNt.SieveTheory

open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 2000000 in
theorem claim145_sqrt_div_log_eventually_ge (M : ℝ) :
    ∀ᶠ K : ℝ in atTop, max M 4 ≤ Real.sqrt K / Real.log K := by
  let A : ℝ := max M 4
  have hA : 0 ≤ A := by dsimp [A]; exact le_trans (by norm_num) (le_max_right M 4)
  have hlo :=
    (isLittleO_log_rpow_rpow_atTop 1 (show (0 : ℝ) < 1 / 2 by norm_num)).bound
      (show (0 : ℝ) < 1 / (A + 1) by positivity)
  filter_upwards [hlo, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_gt_atTop (0 : ℝ)] with K hloK hlogK1 hK0
  have hlogK : 0 < Real.log K := zero_lt_one.trans_le hlogK1
  change |Real.log K ^ (1 : ℝ)| ≤
    1 / (A + 1) * |K ^ (1 / 2 : ℝ)| at hloK
  rw [Real.rpow_one, abs_of_nonneg hlogK.le,
    abs_of_nonneg (Real.rpow_nonneg hK0.le _), ← Real.sqrt_eq_rpow] at hloK
  have hscaled := mul_le_mul_of_nonneg_left hloK hA
  have hfrac : A * (1 / (A + 1)) ≤ 1 := by
    rw [← mul_div_assoc, mul_one]
    exact (div_le_one (by positivity : 0 < A + 1)).2 (by linarith : A ≤ A + 1)
  have hmain : A * Real.log K ≤ Real.sqrt K := by
    calc
      A * Real.log K ≤ (A * (1 / (A + 1))) * Real.sqrt K := by
        nlinarith
      _ ≤ 1 * Real.sqrt K :=
        mul_le_mul_of_nonneg_right hfrac (Real.sqrt_nonneg K)
      _ = Real.sqrt K := one_mul _
  exact (le_div_iff₀ hlogK).2 hmain

set_option maxHeartbeats 2000000 in
theorem claim145_caseA_highS_actual_uniform_in_S
    (H : Section13HatLayers)
    {d Δ C1 Θ : ℝ}
    (hH : Section13HatSourceContract H)
    (hC1 : 0 < C1) (hΘ : 0 ≤ Θ)
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1)
    (hgap : 0 < d - 2 * Θ) :
    ∃ K0 : ℝ, 2 ≤ K0 ∧ ∀ S : BoundingSieve,
      Claim145CaseALargeKHighSClosed S H d Δ C1 Θ K0 1 := by
  obtain ⟨C, M, hC, hM3, hprop⟩ :=
    proposition131iiUniformQuantitativeLower_of_source hH
  have hsource := claim145_caseA_highS_sourceLarge_eventually hC1 hΘ
  have habsorb := claim145_caseA_highS_habsorb_eventually_uniform_in_S
    (d := d) (Δ := Δ) (C1 := C1) (Θ := Θ) (C := C)
      hC1 hΘ hΔ0 hΔ1 hgap
  let A : ℝ := Θ + 2 + |Real.log C1| + |Real.log (Real.log 2)|
  have hA : 0 < A := by
    dsimp [A]
    linarith [abs_nonneg (Real.log C1), abs_nonneg (Real.log (Real.log 2))]
  have hcoordinate := claim145_sqrt_div_log_eventually_ge (max M (Real.exp A / 3))
  have hclosed : ∀ᶠ K : ℝ in atTop, 2 ≤ K ∧
      ∀ (S : BoundingSieve) (N D : ℕ) (s : ℝ),
        HasDimensionOneLocalProductBound S K →
        2 ≤ D → 2 ≤ s → Real.sqrt K / Real.log K ≤ s →
        Real.log (D : ℝ) ≤ C1 * K ^ Θ →
        ActualClaim145BoundAt S H N D d Δ K s 1 := by
    filter_upwards [hsource, habsorb, hcoordinate,
      eventually_ge_atTop (3 : ℝ)] with K hsourceK habsorbK hcoordinateK hK3
    refine ⟨hsourceK.1, ?_⟩
    intro S N D s hlocal hD hs hsqrt hsmall
    have hs4 : 4 ≤ s :=
      (le_max_right (max M (Real.exp A / 3)) 4).trans (hcoordinateK.trans hsqrt)
    have hMs : M ≤ s :=
      (le_max_left M (Real.exp A / 3)).trans
        ((le_max_left (max M (Real.exp A / 3)) 4).trans (hcoordinateK.trans hsqrt))
    have hexpAs : Real.exp A / 3 ≤ s :=
      (le_max_right M (Real.exp A / 3)).trans
        ((le_max_left (max M (Real.exp A / 3)) 4).trans (hcoordinateK.trans hsqrt))
    have hsourceLarge := hsourceK.2 D s hD hs hsqrt hsmall
    have hL1 : 1 ≤ suzukiSourceL (D : ℝ) K := by
      have hDreal : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlogD : Real.log 2 ≤ Real.log (D : ℝ) :=
        Real.log_le_log (by norm_num : (0 : ℝ) < 2) hDreal
      have hfirst : 0 ≤ Real.log (Real.log (D : ℝ) / Real.log 2) := by
        exact Real.log_nonneg ((le_div_iff₀ hlog2).2 (by simpa using hlogD))
      have hlog2le : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hK0 : 0 ≤ K := by linarith
      have hKdiv : K ≤ K / Real.log 2 := by
        exact (le_div_iff₀ hlog2).2 (mul_le_of_le_one_right hK0 hlog2le)
      have hexp : Real.exp 1 ≤ 1 + K / Real.log 2 := by
        linarith [Real.exp_one_lt_three]
      have hsecond : 1 ≤ Real.log (1 + K / Real.log 2) := by
        simpa only [Real.log_exp] using
          Real.log_le_log (Real.exp_pos 1) hexp
      unfold suzukiSourceL
      linarith
    have hLprod : suzukiSourceL (D : ℝ) K ≤
        Real.log (3 * K) * Real.log (3 * s) := by
      have hlogK1 : 1 ≤ Real.log K := by
        have hexpK : Real.exp 1 ≤ K := le_trans Real.exp_one_lt_three.le hK3
        simpa only [Real.log_exp] using
          Real.log_le_log (Real.exp_pos 1) hexpK
      have hLD := claim145_caseA_highS_sourceL_le_logK
        (D := (D : ℝ)) (K := K) (C1 := C1) (Θ := Θ)
        (by exact_mod_cast hD) hK3 hlogK1 hC1 hΘ hsmall
      have hexpAle : Real.exp A ≤ 3 * s := by nlinarith
      have hAlog : A ≤ Real.log (3 * s) := by
        simpa only [Real.log_exp] using
          Real.log_le_log (Real.exp_pos A) hexpAle
      have hlogK0 : 0 ≤ Real.log K := zero_le_one.trans hlogK1
      have hlog3s0 : 0 ≤ Real.log (3 * s) :=
        Real.log_nonneg (by nlinarith)
      have hlogK3 : Real.log K ≤ Real.log (3 * K) := by
        have hKpos : 0 < K := by linarith
        exact Real.strictMonoOn_log.monotoneOn hKpos
          (show 0 < 3 * K by nlinarith) (by nlinarith)
      calc
        suzukiSourceL (D : ℝ) K ≤ A * Real.log K := by simpa [A] using hLD
        _ ≤ Real.log (3 * s) * Real.log K :=
          mul_le_mul_of_nonneg_right hAlog hlogK0
        _ ≤ Real.log (3 * s) * Real.log (3 * K) :=
          mul_le_mul_of_nonneg_left hlogK3 hlog3s0
        _ = Real.log (3 * K) * Real.log (3 * s) := by ring
    have hscalar := habsorbK.2 S (D : ℝ) s hlocal
      (by exact_mod_cast hD) hs4 hsqrt hsmall hL1 hsourceLarge hLprod
    exact suzukiLemma14_3_le_claim145Scale_of_scalar_at
      (σ := sourceSigma (D : ℝ) d) (C := C) (M := M) (C145 := 1)
      S H hlocal hD (sourceSigma_pos_of_nat_two_le hD) hs hMs
      (by linarith) (by norm_num) hprop hsourceLarge
      (by simpa only [one_mul] using hscalar)
  rcases eventually_atTop.1 hclosed with ⟨K0, hK0⟩
  refine ⟨max 2 K0, le_max_left _ _, ?_⟩
  intro S K N D s hK hlocal hD hs hsqrt hsmall
  exact (hK0 K ((le_max_right 2 K0).trans hK)).2 S N D s
    hlocal hD hs hsqrt hsmall

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiClaim145SourceFinal
section

open scoped Classical BigOperators

namespace MathlibNt.SieveTheory

open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1600000 in
theorem exists_claim145_caseA_closed_uniform_in_S
    (H : Section13HatLayers)
    {d Δ C1 Θ : ℝ}
    (hH : Section13HatSourceContract H)
    (hd2 : 2 < d) (hC1 : 0 < C1) (hΘ : 0 < Θ)
    (hsource : 2 / d < 1 / Θ)
    (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hgap : 0 < d - 2 * Θ) :
    ∃ K0 CA : ℝ, 2 ≤ K0 ∧ 0 < CA ∧
      ∀ S : BoundingSieve,
        Claim145CaseABoundedKClosed S H d Δ C1 Θ K0 CA ∧
        Claim145CaseALargeKLowSClosed S H d Δ C1 Θ K0 CA ∧
        Claim145CaseALargeKHighSClosed S H d Δ C1 Θ K0 CA := by
  obtain ⟨Klow, hKlow, hlow⟩ := claim145_caseA_lowS_actual_uniform_in_S H hH
    hC1.le hΘ (by linarith) hsource hΔ0.le hΔ1.le
  obtain ⟨Khigh, hKhigh, hhigh⟩ := claim145_caseA_highS_actual_uniform_in_S H hH
    hC1 hΘ.le hΔ0.le hΔ1.le hgap
  let K0 : ℝ := max Klow Khigh
  have hK0 : 2 ≤ K0 := hKlow.trans (le_max_left _ _)
  obtain ⟨Cbounded, hCbounded, hbounded⟩ :=
    exists_claim14_5Bound_caseA_boundedK_uniform_in_S H hH hd2 hC1.le hΘ.le
      (show 1 ≤ K0 by linarith)
  let CA : ℝ := max Cbounded 1
  have hCA : 0 < CA := hCbounded.trans_le (le_max_left _ _)
  refine ⟨K0, CA, hK0, hCA, ?_⟩
  intro S
  refine ⟨?_, ?_, ?_⟩
  · intro K N D s hK hKK hlocal hD hs hsmall
    have hb := hbounded S N D ⌈(D : ℝ) ^ (1 / s)⌉₊ K s
      (by linarith) hKK hlocal hD rfl hs hsmall
    have hb' : ActualClaim145BoundAt S H N D d Δ K s Cbounded := by
      simpa only [ActualClaim145BoundAt, Claim14_5Bound, Nat.ceil_natCast] using hb
    exact hb'.mono_constant S H hH hD hs (le_max_left _ _)
  · intro K N D s hKK hlocal hD hs hsupper hsmall
    have hKlowK : Klow ≤ K := (le_max_left Klow Khigh).trans hKK
    exact (hlow S K N D s hKlowK hlocal hD hs hsupper hsmall).mono_constant
      S H hH hD hs (le_max_right _ _)
  · intro K N D s hKK hlocal hD hs hslower hsmall
    have hKhighK : Khigh ≤ K := (le_max_right Klow Khigh).trans hKK
    exact (hhigh S K N D s hKhighK hlocal hD hs hslower hsmall).mono_constant
      S H hH hD hs (le_max_right _ _)

set_option maxHeartbeats 1600000 in
theorem claim145_source_actual_of_uniform_caseB_uniform_in_S
    (H : Section13HatLayers)
    {d Δ C1 Θ C1min CB : ℝ}
    (hH : Section13HatSourceContract H)
    (hd2 : 2 < d) (hC1pos : 0 < C1) (hΘ : 0 < Θ)
    (hsource : 2 / d < 1 / Θ)
    (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hgap : 0 < d - 2 * Θ)
    (hC1 : C1min ≤ C1)
    (hB : ∀ S : BoundingSieve, Claim145CaseBClosed S H d Δ Θ C1min CB) :
    ∃ C145 : ℝ, 0 < C145 ∧
      ∀ (S : BoundingSieve) (K : ℝ) (N D : ℕ) (s : ℝ),
        2 ≤ K → HasDimensionOneLocalProductBound S K →
        2 ≤ D → 2 ≤ s →
        (Real.log (D : ℝ) ≤ C1 * K ^ Θ ∨
          sourceSigma (D : ℝ) d ≤ s) →
        ActualClaim145BoundAt S H N D d Δ K s C145 := by
  obtain ⟨K0, CA, _hK0, hCA, hallA⟩ :=
    exists_claim145_caseA_closed_uniform_in_S H hH hd2 hC1pos hΘ hsource
      hΔ0 hΔ1 hgap
  refine ⟨max CA CB, hCA.trans_le (le_max_left _ _), ?_⟩
  intro S K N D s hK hlocal hD hs hregime
  rcases hallA S with ⟨hbounded, hlow, hhigh⟩
  exact claim145_actual_of_closed_source_branches S H hH hC1 hK hlocal hD hs
    hbounded hlow hhigh (hB S) hregime

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiClaim145SourceParameters
section

namespace MathlibNt.SieveTheory

structure Claim145SourceParameterPacket (Δ₀ Δ d Θ : ℝ) : Prop where
  delta0_le_one : Δ₀ ≤ 1
  delta_nonneg : 0 ≤ Δ
  d_pos : 0 < d
  theta_pos : 0 < Θ
  equation14_3 : 2 / d < 1 / Θ
  equation14_4 : 2 / Θ + 3 / d < Δ₀ - Δ

theorem Claim145SourceParameterPacket.two_lt_theta
    {Δ₀ Δ d Θ : ℝ} (h : Claim145SourceParameterPacket Δ₀ Δ d Θ) :
    2 < Θ := by
  have hthree : 0 < 3 / d := div_pos (by norm_num) h.d_pos
  have hgap_le : Δ₀ - Δ ≤ 1 := by linarith [h.delta0_le_one, h.delta_nonneg]
  have htwo_div : 2 / Θ < 1 := by linarith [h.equation14_4]
  rw [div_lt_iff₀ h.theta_pos] at htwo_div
  simpa using htwo_div

 theorem Claim145SourceParameterPacket.one_le_theta
    {Δ₀ Δ d Θ : ℝ} (h : Claim145SourceParameterPacket Δ₀ Δ d Θ) :
    1 ≤ Θ := (show (1 : ℝ) < 2 by norm_num).trans h.two_lt_theta |>.le

theorem Claim145SourceParameterPacket.highS_gap
    {Δ₀ Δ d Θ : ℝ} (h : Claim145SourceParameterPacket Δ₀ Δ d Θ) :
    0 < d - 2 * Θ := by
  have := h.equation14_3
  rw [div_lt_div_iff₀ h.d_pos h.theta_pos] at this
  linarith

structure SuzukiClaim145SourceParameters (d Δ Θ : ℝ) : Prop where
  hDelta_pos : 0 < Δ
  hDelta_lt : Δ < 1
  h14_1 : 7 / (1 - Δ) < d
  hTheta_pos : 0 < Θ
  h14_3 : 2 / d < 1 / Θ
  h14_4 : 2 / Θ + 3 / d < 1 - Δ

namespace SuzukiClaim145SourceParameters

variable {d Δ Θ : ℝ}

theorem d_pos (h : SuzukiClaim145SourceParameters d Δ Θ) : 0 < d := by
  have hden : 0 < 1 - Δ := sub_pos.mpr h.hDelta_lt
  exact (div_pos (by norm_num) hden).trans h.h14_1

theorem two_lt_theta (h : SuzukiClaim145SourceParameters d Δ Θ) : 2 < Θ := by
  have hthree : 0 < 3 / d := div_pos (by norm_num) h.d_pos
  have hfrac : 2 / Θ < 1 := by linarith [h.h14_4, h.hDelta_pos]
  simpa only [one_mul] using (div_lt_iff₀ h.hTheta_pos).mp hfrac

theorem one_le_theta (h : SuzukiClaim145SourceParameters d Δ Θ) : 1 ≤ Θ :=
  h.two_lt_theta.le.trans' (by norm_num)

theorem toGeneric (h : SuzukiClaim145SourceParameters d Δ Θ) :
    Claim145SourceParameterPacket 1 Δ d Θ where
  delta0_le_one := le_rfl
  delta_nonneg := h.hDelta_pos.le
  d_pos := h.d_pos
  theta_pos := h.hTheta_pos
  equation14_3 := h.h14_3
  equation14_4 := by simpa using h.h14_4

end SuzukiClaim145SourceParameters

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiClaim145Complete
section

namespace MathlibNt.SieveTheory

open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne

theorem exists_claim145_source_complete_uniform_in_S
    (H : Section13HatLayers)
    {Δ₀ Δ d Θ : ℝ}
    (hparam : Claim145SourceParameterPacket Δ₀ Δ d Θ)
    (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hd : 7 / (1 - Δ) < d)
    (hH : Section13HatSourceContract H) :
    ∃ C1min CB : ℝ, 0 < C1min ∧ 0 < CB ∧
      ∀ C1 : ℝ, C1min ≤ C1 →
        ∃ C145 : ℝ, 0 < C145 ∧
          ∀ (S : BoundingSieve) (K : ℝ) (N D : ℕ) (s : ℝ),
            2 ≤ K → HasDimensionOneLocalProductBound S K →
            2 ≤ D → 2 ≤ s →
            (Real.log (D : ℝ) ≤ C1 * K ^ Θ ∨
              sourceSigma (D : ℝ) d ≤ s) →
            ActualClaim145BoundAt S H N D d Δ K s C145 := by
  obtain ⟨C1min, CB, hC1min, hCB, hB⟩ :=
    claim145_caseB_uniform_in_S H hΔ0 hΔ1 hd hparam.one_le_theta hH
  refine ⟨C1min, CB, hC1min, hCB, ?_⟩
  intro C1 hC1
  have hC1pos : 0 < C1 := hC1min.trans_le hC1
  have hd2 : 2 < d := by
    have hden : 0 < 1 - Δ := sub_pos.mpr hΔ1
    have hseven : 7 ≤ 7 / (1 - Δ) := by
      rw [le_div_iff₀ hden]
      nlinarith
    linarith
  exact claim145_source_actual_of_uniform_caseB_uniform_in_S H hH hd2 hC1pos
    hparam.theta_pos hparam.equation14_3 hΔ0 hΔ1 hparam.highS_gap hC1 hB

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiClaim145OddLowStripSmallLogScalar
section

open Filter Topology Asymptotics

namespace MathlibNt.SieveTheory

open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1200000 in
def Claim145OddLowStripSmallLogScalarUniform
    (d Δ C1 Θ : ℝ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧
    ∀ (K : ℝ) (D : ℕ), 2 ≤ K → 2 ≤ D →
      Real.log (D : ℝ) ≤ C1 * K ^ Θ →
      let R := (Real.log (D : ℝ) / Real.log 2) * (1 + K / Real.log 2)
      2 * R ^ 2 * Real.log (D : ℝ) * sourceSigma (D : ℝ) d *
          (Real.log (D : ℝ)) ^ Δ ≤
        A * Real.exp (Real.sqrt K)

set_option maxHeartbeats 1200000 in
private theorem oddLowStrip_eventually_two_mul_localRatio_le_exp_half
    {C1 Θ : ℝ} (hC1 : 0 ≤ C1) (hΘ : 0 ≤ Θ) :
    ∀ᶠ K : ℝ in atTop, 2 ≤ K ∧ ∀ D : ℝ, 2 ≤ D →
      Real.log D ≤ C1 * K ^ Θ →
      2 * ((Real.log D / Real.log 2) * (1 + K / Real.log 2)) ≤
        Real.exp (Real.sqrt K / 2) := by
  let p : ℝ := Θ + 1
  have hp : 0 < p := by dsimp [p]; linarith
  let B0 : ℝ := 2 * C1 / Real.log 2 * (1 + 1 / Real.log 2)
  let B : ℝ := max 1 B0
  have hB : 1 ≤ B := le_max_left _ _
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have hsmall := (isLittleO_log_rpow_rpow_atTop 1
    (show (0 : ℝ) < 1 / 2 by norm_num)).bound
      (show (0 : ℝ) < 1 / (4 * p) by positivity)
  filter_upwards [eventually_ge_atTop (2 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop 1,
      Real.tendsto_sqrt_atTop.eventually_ge_atTop (4 * Real.log B),
      hsmall] with K hK2 hlogK hrootB hsmallK
  have hK0 : 0 < K := by linarith
  have hK1 : 1 ≤ K := by linarith
  have hlogK0 : 0 ≤ Real.log K := Real.log_nonneg hK1
  have hsqrt0 : 0 ≤ Real.sqrt K := Real.sqrt_nonneg K
  have hpLog : p * Real.log K ≤ Real.sqrt K / 4 := by
    change |Real.log K ^ (1 : ℝ)| ≤
      1 / (4 * p) * |K ^ (1 / 2 : ℝ)| at hsmallK
    rw [Real.rpow_one, abs_of_nonneg hlogK0,
      abs_of_nonneg (Real.rpow_nonneg hK0.le _), ← Real.sqrt_eq_rpow] at hsmallK
    calc
      p * Real.log K ≤ p * (1 / (4 * p) * Real.sqrt K) :=
        mul_le_mul_of_nonneg_left hsmallK hp.le
      _ = Real.sqrt K / 4 := by field_simp
  have hlogB : Real.log B ≤ Real.sqrt K / 4 := by nlinarith
  refine ⟨hK2, ?_⟩
  intro D hD hsource
  have hD1 : 1 < D := by linarith
  have hlogD : 0 < Real.log D := Real.log_pos hD1
  have hpowK : 0 < K ^ Θ := Real.rpow_pos_of_pos hK0 Θ
  have hlin : 1 + K / Real.log 2 ≤ K * (1 + 1 / Real.log 2) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    field_simp
    nlinarith
  have hraw :
      2 * ((Real.log D / Real.log 2) * (1 + K / Real.log 2)) ≤
        B * K ^ p := by
    have hnonneg : 0 ≤ 1 + K / Real.log 2 := by positivity
    calc
      2 * ((Real.log D / Real.log 2) * (1 + K / Real.log 2)) ≤
          2 * ((C1 * K ^ Θ / Real.log 2) * (1 + K / Real.log 2)) := by
            gcongr
      _ ≤ 2 * ((C1 * K ^ Θ / Real.log 2) *
          (K * (1 + 1 / Real.log 2))) := by gcongr
      _ = B0 * K ^ p := by
        dsimp [B0, p]
        rw [Real.rpow_add hK0, Real.rpow_one]
        ring
      _ ≤ B * K ^ p := by
        gcongr
        exact le_max_right _ _
  have hexp : B * K ^ p ≤ Real.exp (Real.sqrt K / 2) := by
    rw [Real.rpow_def_of_pos hK0]
    calc
      B * Real.exp (Real.log K * p) =
          Real.exp (Real.log B + p * Real.log K) := by
            rw [Real.exp_add, Real.exp_log hBpos]
            ring
      _ ≤ Real.exp (Real.sqrt K / 2) := by
        apply Real.exp_le_exp.mpr
        linarith
  exact hraw.trans hexp

set_option maxHeartbeats 1200000 in
private theorem oddLowStrip_eventually_two_le_sqrt_div_log :
    ∀ᶠ K : ℝ in atTop,
      2 ≤ K ∧ 2 ≤ Real.sqrt K / Real.log K := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop 1
    (show (0 : ℝ) < 1 / 2 by norm_num)).bound
      (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [eventually_ge_atTop (2 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop 1, hsmall]
      with K hK2 hlogK hsmallK
  have hK0 : 0 < K := by linarith
  have hlogK0 : 0 < Real.log K := zero_lt_one.trans_le hlogK
  have hsqrt0 : 0 ≤ Real.sqrt K := Real.sqrt_nonneg K
  have hlogle : Real.log K ≤ Real.sqrt K / 2 := by
    change |Real.log K ^ (1 : ℝ)| ≤
      (1 / 2 : ℝ) * |K ^ (1 / 2 : ℝ)| at hsmallK
    rw [Real.rpow_one, abs_of_nonneg hlogK0.le,
      abs_of_nonneg (Real.rpow_nonneg hK0.le _), ← Real.sqrt_eq_rpow] at hsmallK
    linarith
  refine ⟨hK2, ?_⟩
  apply (le_div_iff₀ hlogK0).2
  linarith

set_option maxHeartbeats 1200000 in
theorem claim145_odd_lowStrip_smallLog_scalarUniform_one
    {d Δ C1 Θ : ℝ}
    (hC1 : 0 ≤ C1) (hΘ : 0 < Θ) (hd : 0 < d)
    (hsource : 2 / d < 1 / Θ) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) :
    ∃ K0 : ℝ, 2 ≤ K0 ∧
      ∀ (K : ℝ) (D : ℕ), K0 ≤ K → 2 ≤ D →
        Real.log (D : ℝ) ≤ C1 * K ^ Θ →
        let R := (Real.log (D : ℝ) / Real.log 2) * (1 + K / Real.log 2)
        2 * R ^ 2 * Real.log (D : ℝ) * sourceSigma (D : ℝ) d *
            (Real.log (D : ℝ)) ^ Δ ≤ Real.exp (Real.sqrt K) := by
  have hpre := claim145_caseA_lowS_146_prefactor_eventually
    hC1 hΘ hd hsource hΔ0 hΔ1 (show (0 : ℝ) ≤ 0 by norm_num)
  have hratio := oddLowStrip_eventually_two_mul_localRatio_le_exp_half hC1 hΘ.le
  have hall : ∀ᶠ K : ℝ in atTop,
      (2 ≤ K ∧ ∀ D s : ℝ, 2 ≤ D → 2 ≤ s →
        s ≤ Real.sqrt K / Real.log K → Real.log D ≤ C1 * K ^ Θ →
        (Real.log D / Real.log 2) * (1 + K / Real.log 2) *
          (Real.log D) ^ (1 + Δ) * sourceSigma D d * Real.exp (0 * s) ≤
            Real.exp (Real.sqrt K / 2)) ∧
      (2 ≤ K ∧ ∀ D : ℝ, 2 ≤ D → Real.log D ≤ C1 * K ^ Θ →
        2 * ((Real.log D / Real.log 2) * (1 + K / Real.log 2)) ≤
          Real.exp (Real.sqrt K / 2)) ∧
      (2 ≤ K ∧ 2 ≤ Real.sqrt K / Real.log K) :=
    hpre.and (hratio.and oddLowStrip_eventually_two_le_sqrt_div_log)
  rcases eventually_atTop.1 hall with ⟨K0, hK0⟩
  refine ⟨K0, ?_, ?_⟩
  · exact (hK0 K0 le_rfl).1.1
  · intro K D hKK hD hsmall
    let L : ℝ := Real.log (D : ℝ)
    let R : ℝ := (L / Real.log 2) * (1 + K / Real.log 2)
    have hk := hK0 K hKK
    have hDreal : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    have hpreK := hk.1.2 (D : ℝ) 2 hDreal (by norm_num)
      hk.2.2.2 hsmall
    have hratioK := hk.2.1.2 (D : ℝ) hDreal hsmall
    have hL : 0 < L := by
      dsimp [L]
      exact Real.log_pos (by exact_mod_cast (show 1 < D by omega))
    have hR0 : 0 ≤ R := by
      dsimp [R]
      have hKnonneg : 0 ≤ K := by linarith [hk.1.1]
      exact mul_nonneg (div_nonneg hL.le (Real.log_pos (by norm_num)).le)
        (by positivity)
    have hP0 : 0 ≤ R * L ^ (1 + Δ) * sourceSigma (D : ℝ) d := by
      exact mul_nonneg (mul_nonneg hR0
        (Real.rpow_nonneg hL.le _)) (sourceSigma_pos_of_nat_two_le hD).le
    have hmul := mul_le_mul hratioK (by simpa [L, R] using hpreK)
      hP0 (Real.exp_pos _).le
    have hpow : L ^ (1 + Δ) = L * L ^ Δ := by
      rw [Real.rpow_add hL]
      simp
    dsimp only
    rw [show Real.exp (Real.sqrt K / 2) * Real.exp (Real.sqrt K / 2) =
      Real.exp (Real.sqrt K) by rw [← Real.exp_add]; congr 1; ring] at hmul
    rw [hpow] at hmul
    dsimp [R, L] at hmul ⊢
    nlinarith

set_option maxHeartbeats 1200000 in
theorem claim145_odd_lowStrip_smallLog_scalarUniform
    {d Δ C1 Θ : ℝ}
    (hC1 : 0 ≤ C1) (hΘ : 0 < Θ) (hd : 0 < d)
    (hsource : 2 / d < 1 / Θ) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) :
    Claim145OddLowStripSmallLogScalarUniform d Δ C1 Θ := by
  rcases claim145_odd_lowStrip_smallLog_scalarUniform_one
      hC1 hΘ hd hsource hΔ0 hΔ1 with ⟨K0, hK0, hscalar⟩
  let A : ℝ := Real.exp (Real.sqrt K0)
  refine ⟨A, (Real.exp_pos _).le, ?_⟩
  intro K D hK hD hsmall
  by_cases hlarge : K0 ≤ K
  · have hs := hscalar K D hlarge hD hsmall
    have hA1 : 1 ≤ A := by
      dsimp [A]
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (Real.sqrt_nonneg K0)
    exact hs.trans (by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hA1 (Real.exp_pos (Real.sqrt K)).le)
  · have hKK0 : K ≤ K0 := le_of_not_ge hlarge
    have hpow : K ^ Θ ≤ K0 ^ Θ :=
      Real.rpow_le_rpow (by linarith) hKK0 hΘ.le
    have hsmall0 : Real.log (D : ℝ) ≤ C1 * K0 ^ Θ :=
      hsmall.trans (mul_le_mul_of_nonneg_left hpow hC1)
    have hs0 := hscalar K0 D le_rfl hD hsmall0
    let L : ℝ := Real.log (D : ℝ)
    let R : ℝ := (L / Real.log 2) * (1 + K / Real.log 2)
    let R0 : ℝ := (L / Real.log 2) * (1 + K0 / Real.log 2)
    have hL : 0 < L := by
      dsimp [L]
      exact Real.log_pos (by exact_mod_cast (show 1 < D by omega))
    have hR : R ≤ R0 := by
      dsimp [R, R0]
      gcongr
    have hRnonneg : 0 ≤ R := by dsimp [R]; positivity
    have hRsq : R ^ 2 ≤ R0 ^ 2 := by
      have hR0nonneg : 0 ≤ R0 := hRnonneg.trans hR
      nlinarith
    have hleft :
        2 * R ^ 2 * L * sourceSigma (D : ℝ) d * L ^ Δ ≤
          2 * R0 ^ 2 * L * sourceSigma (D : ℝ) d * L ^ Δ := by
      gcongr
      exact (sourceSigma_pos_of_nat_two_le hD).le
    have hs0' :
        2 * R0 ^ 2 * L * sourceSigma (D : ℝ) d * L ^ Δ ≤
          Real.exp (Real.sqrt K0) := by
      simpa [R0, L] using hs0
    have hexpK : 1 ≤ Real.exp (Real.sqrt K) := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (Real.sqrt_nonneg K)
    calc
      2 * R ^ 2 * L * sourceSigma (D : ℝ) d * L ^ Δ ≤
          2 * R0 ^ 2 * L * sourceSigma (D : ℝ) d * L ^ Δ := hleft
      _ ≤ Real.exp (Real.sqrt K0) := hs0'
      _ = A * 1 := by simp [A]
      _ ≤ A * Real.exp (Real.sqrt K) :=
        mul_le_mul_of_nonneg_left hexpK (Real.exp_pos _).le

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiClaim145OddLowStripSmallLogActual
section

open scoped Classical BigOperators
open Filter Finset Set Topology

namespace MathlibNt.SieveTheory

open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1200000 in
theorem suzukiActualT_odd_lowStrip_le_exp_sourceL
    (S : BoundingSieve) {N D z : ℕ} {K s : ℝ}
    (hlocal : HasDimensionOneLocalProductBound S K)
    (hD : 1 < D) (hs : 1 < s)
    (hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊) :
    suzukiActualT S N D z ≤ Real.exp (suzukiSourceL (z : ℝ) K) := by
  let L := suzukiSourceL (z : ℝ) K
  have hs0 : 0 < s := by linarith
  have hDreal : (1 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hroot : (1 : ℝ) < (D : ℝ) ^ (1 / s) :=
    Real.one_lt_rpow hDreal (one_div_pos.mpr hs0)
  have hz2 : 2 ≤ z := by
    have hz1 : 1 < ⌈(D : ℝ) ^ (1 / s)⌉₊ := by
      rw [Nat.lt_ceil]
      exact_mod_cast hroot
    rw [hz]
    omega
  have hL : 0 ≤ L := by
    let A : ℝ := ∑ p ∈ suzukiSupportedBelow S z, S.nu p
    have hA : 0 ≤ A := by
      apply Finset.sum_nonneg
      intro p hp
      have hpP := (Finset.mem_filter.mp hp).1
      exact (S.nu_pos_of_prime p (Nat.prime_of_mem_primeFactors hpP)
        (Nat.mem_primeFactors.mp hpP).2.1).le
    have hAL : A ≤ L := by
      dsimp only [A, L]
      rw [suzukiPrimeMassBelow_natCast S z]
      exact lemmaFourteenOne_localProduct_mass hlocal (by exact_mod_cast hz2)
    exact hA.trans hAL
  have htail : suzukiActualT S N D z ≤ suzukiExponentialTail L 0 := by
    apply suzukiActualT_le_exponentialTail_of_support S hL
    · intro n hn
      omega
    · intro n
      dsimp only [L]
      exact suzukiLemma14_1_pointwise_of_localProduct S n D z hlocal hz2
  have hexp := (suzuki_lemma14_2_infinite_tail L 0 hL).2
  simpa [suzukiExponentialTail] using htail.trans hexp

set_option maxHeartbeats 1200000 in
theorem odd_lowStrip_half_le_errorEnvelope
    {H : Section13HatLayers} {N : ℕ} {D d s : ℝ}
    (hH : Section13HatContract H 2) (hN : Odd N)
    (hD : 1 < D) (hs1 : 1 < s) (hs2 : s ≤ 2) :
    (1 / 2 : ℝ) ≤ errorEnvelope H N D d s := by
  have hs0 : 0 < s := by linarith
  have hlog : 0 < Real.log D := Real.log_pos hD
  have hbase : 1 ≤ 1 + s ^ d / Real.log D := by
    have : 0 ≤ s ^ d / Real.log D :=
      div_nonneg (Real.rpow_nonneg hs0.le _) hlog.le
    linarith
  have hpow : 1 ≤ (1 + s ^ d / Real.log D) ^ s :=
    Real.one_le_rpow hbase hs0.le
  have hinit : weightedHat H .plus s = 1 := by
    have hi := hH.initial_plus s hs0 (by linarith)
    norm_num at hi ⊢
    exact hi
  have hweighted : s * H.Tplus s = 1 / s := by
    have hh : s ^ 2 * H.Tplus s = 1 := by
      simpa [weightedHat, Section13HatLayers.T] using hinit
    field_simp [ne_of_gt hs0]
    nlinarith
  have hTs : 0 ≤ s * H.Tplus s :=
    mul_nonneg hs0.le (hH.positive .plus s hs0).le
  rw [errorEnvelope_odd hN]
  calc
    (1 / 2 : ℝ) ≤ 1 / s := by
      apply (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hs0).2
      linarith
    _ = s * H.Tplus s := hweighted.symm
    _ ≤ (1 + s ^ d / Real.log D) ^ s * s * H.Tplus s := by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right hpow hTs

set_option maxHeartbeats 1200000 in
theorem one_le_lowStrip_localFactor_mul_claimV
    (S : BoundingSieve) {D : ℕ} {K : ℝ}
    (hlocal : HasDimensionOneLocalProductBound S K) (hD : 2 ≤ D) :
    1 ≤ ((Real.log (D : ℝ) / Real.log 2) * (1 + K / Real.log 2)) *
      claim14_5VProduct S (D : ℝ) := by
  exact MathlibNt.SieveTheory.one_le_claim145_local_factor_mul_vProduct S hlocal hD

set_option maxHeartbeats 1200000 in
theorem claim145_odd_lowStrip_pointwise_of_scalar
    (S : BoundingSieve) (H : Section13HatLayers)
    {N D : ℕ} {d Δ K s A : ℝ}
    (hH : Section13HatContract H 2) (hN : Odd N)
    (hlocal : HasDimensionOneLocalProductBound S K)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hD : 2 ≤ D) (hs1 : 1 < s) (hs2 : s ≤ 2)
    (hscalar :
      let R := (Real.log (D : ℝ) / Real.log 2) * (1 + K / Real.log 2)
      2 * R ^ 2 * Real.log (D : ℝ) * sourceSigma (D : ℝ) d *
          (Real.log (D : ℝ)) ^ Δ ≤ A * Real.exp (Real.sqrt K)) :
    ActualClaim145BoundAt S H N D d Δ K s A := by
  let z : ℕ := ⌈(D : ℝ) ^ (1 / s)⌉₊
  let L := Real.log (D : ℝ)
  let R := (L / Real.log 2) * (1 + K / Real.log 2)
  have hD1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast (show 1 < D by omega)
  have hL : 0 < L := by dsimp [L]; exact Real.log_pos hD1
  have hs0 : 0 < s := by linarith
  have hrootD : (D : ℝ) ^ (1 / s) ≤ (D : ℝ) := by
    exact Real.rpow_le_self_of_one_le hD1.le ((div_le_one hs0).2 hs1.le)
  have hzD : z ≤ D := by
    dsimp [z]
    exact Nat.ceil_le.mpr hrootD
  have hz2 : 2 ≤ z := by
    have hroot1 : (1 : ℝ) < (D : ℝ) ^ (1 / s) :=
      Real.one_lt_rpow hD1 (one_div_pos.mpr hs0)
    have hz1 : 1 < ⌈(D : ℝ) ^ (1 / s)⌉₊ := by
      rw [Nat.lt_ceil]
      exact_mod_cast hroot1
    dsimp [z]
    omega
  have hlogz : 0 < Real.log (z : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hlogzD : Real.log (z : ℝ) ≤ L := by
    dsimp [L]
    exact Real.log_le_log (by exact_mod_cast (show 0 < z by omega))
      (by exact_mod_cast hzD)
  have hKfactor : 0 < 1 + K / Real.log 2 := by
    positivity
  have hexpL : Real.exp (suzukiSourceL (z : ℝ) K) ≤ R := by
    have hzratio : 0 < Real.log (z : ℝ) / Real.log 2 := by positivity
    have heq : Real.exp (suzukiSourceL (z : ℝ) K) =
        (Real.log (z : ℝ) / Real.log 2) * (1 + K / Real.log 2) := by
      unfold suzukiSourceL
      rw [Real.exp_add, Real.exp_log hzratio, Real.exp_log hKfactor]
    rw [heq]
    dsimp [R, L]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hlogzD (Real.log_pos (by norm_num)).le)
      hKfactor.le
  have hT := suzukiActualT_odd_lowStrip_le_exp_sourceL (N := N) S hlocal
    (show 1 < D by omega) hs1 rfl
  have hE := odd_lowStrip_half_le_errorEnvelope (d := d) hH hN hD1 hs1 hs2
  have hRV := one_le_lowStrip_localFactor_mul_claimV S hlocal hD
  have hV0 : 0 ≤ claim14_5VProduct S (D : ℝ) := by
    unfold claim14_5VProduct
    apply Finset.prod_nonneg
    intro p hp
    have hpS := (Finset.mem_filter.mp hp).1
    exact sub_nonneg.mpr (S.nu_lt_one_of_prime p
      (Nat.prime_of_mem_primeFactors hpS) (Nat.mem_primeFactors.mp hpS).2.1).le
  have hsigma : 0 < sourceSigma (D : ℝ) d := sourceSigma_pos_of_nat_two_le hD
  have hpow : 0 < L ^ Δ := Real.rpow_pos_of_pos hL _
  have hsc : 2 * R ^ 2 * (L * sourceSigma (D : ℝ) d) * L ^ Δ ≤
      A * Real.exp (Real.sqrt K) := by simpa [R, L, mul_assoc] using hscalar
  have htarget : R ≤ A * claim14_5Scale S H N (D : ℝ) d Δ
      (sourceSigma (D : ℝ) d) K s := by
    unfold claim14_5Scale
    rw [Real.rpow_neg (by exact hL.le)]
    have hden : 0 < L * sourceSigma (D : ℝ) d := mul_pos hL hsigma
    have hR0 : 0 ≤ R := by dsimp [R]; positivity
    have hRsqV : R ≤ R ^ 2 * claim14_5VProduct S (D : ℝ) := by
      have hh := mul_le_mul_of_nonneg_left hRV hR0
      nlinarith
    have hcoef0 : 0 ≤ 2 * (L * sourceSigma (D : ℝ) d) * L ^ Δ := by positivity
    have hleft := mul_le_mul_of_nonneg_right hRsqV hcoef0
    have hmul := mul_le_mul_of_nonneg_left hsc hV0
    have hcore :
        2 * R * (L * sourceSigma (D : ℝ) d) * L ^ Δ ≤
          claim14_5VProduct S (D : ℝ) * (A * Real.exp (Real.sqrt K)) := by
      calc
        2 * R * (L * sourceSigma (D : ℝ) d) * L ^ Δ =
            R * (2 * (L * sourceSigma (D : ℝ) d) * L ^ Δ) := by ring
        _ ≤ (R ^ 2 * claim14_5VProduct S (D : ℝ)) *
            (2 * (L * sourceSigma (D : ℝ) d) * L ^ Δ) := hleft
        _ = claim14_5VProduct S (D : ℝ) *
            (2 * R ^ 2 * (L * sourceSigma (D : ℝ) d) * L ^ Δ) := by ring
        _ ≤ claim14_5VProduct S (D : ℝ) * (A * Real.exp (Real.sqrt K)) := hmul
    have hEscale := mul_le_mul_of_nonneg_left hE
      (show 0 ≤ 2 * A * claim14_5VProduct S (D : ℝ) * Real.exp (Real.sqrt K) by positivity)
    rw [show A * (claim14_5VProduct S (D : ℝ) *
        (Real.exp (Real.sqrt K) / (L * sourceSigma (D : ℝ) d)) *
        errorEnvelope H N (D : ℝ) d s * (L ^ Δ)⁻¹) =
      (2 * A * claim14_5VProduct S (D : ℝ) * Real.exp (Real.sqrt K) *
        errorEnvelope H N (D : ℝ) d s) /
          (2 * (L * sourceSigma (D : ℝ) d) * L ^ Δ) by
            field_simp [hden.ne', hpow.ne']]
    apply (le_div_iff₀ (show 0 < 2 * (L * sourceSigma (D : ℝ) d) * L ^ Δ by
      positivity)).2
    calc
      R * (2 * (L * sourceSigma (D : ℝ) d) * L ^ Δ) =
          2 * R * (L * sourceSigma (D : ℝ) d) * L ^ Δ := by ring
      _ ≤ claim14_5VProduct S (D : ℝ) * (A * Real.exp (Real.sqrt K)) := hcore
      _ ≤ 2 * A * claim14_5VProduct S (D : ℝ) * Real.exp (Real.sqrt K) *
          errorEnvelope H N (D : ℝ) d s := by nlinarith
  unfold ActualClaim145BoundAt
  exact hT.trans (hexpL.trans htarget)

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144Remainder1423
section

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144KappaOne

noncomputable def caseI1423RemainderUnit (B D σ : ℝ) : ℝ :=
  B / (Real.log (Real.log D) * σ)

noncomputable def caseI1423Sigma11Endpoint
    (S : BoundingSieve) (N D z : ℕ) (K s σ : ℝ) : ℝ :=
  suzukiVProduct S (z : ℝ) *
    (6 * K ^ 2 * finiteSourceLayer 1 2 (N - 1) (s - 1) /
      Real.log ((D : ℝ) ^ (1 / σ)))

noncomputable def caseI1423Sigma12Endpoint
    (S : BoundingSieve) (H : Section13HatLayers)
    (N D z : ℕ) (C K d Δ s σ : ℝ) : ℝ :=
  C * Real.exp (Real.sqrt K) * suzukiVProduct S (z : ℝ) *
    (Real.log (D : ℝ)) ^ (-Δ) *
      (6 * K ^ 2 * qD H (ErrorSign.ofDepth N).opposite
        (D : ℝ) d Δ s / Real.log ((D : ℝ) ^ (1 / σ)))

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144CaseISourceLargeLogUniform
section

open Filter Topology Asymptotics

namespace MathlibNt.SieveTheory

open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 2000000 in
theorem exists_caseI1423_sourceScalar_sourceLargeLog_uniform_of_source
    {d Δ Θ : ℝ} (hsrc : SuzukiClaim145SourceParameters d Δ Θ) :
    ∃ C1min : ℝ, 1 ≤ C1min ∧
      ∀ (C1 K D : ℝ), C1min ≤ C1 → 2 ≤ K → 2 ≤ D →
        C1 * K ^ Θ < Real.log D →
        K ^ 2 * sourceSigma D d ^ 3 *
            Real.log (Real.exp 1 * sourceSigma D d) *
            Real.log (Real.log D) /
            (Real.log D) ^ (1 - Δ) ≤ 1 := by
  let η : ℝ := 1 - Δ - (2 / Θ + 3 / d)
  have hη : 0 < η := by
    dsimp [η]
    linarith [hsrc.h14_4]
  let δ : ℝ := η / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hd : 0 < d := hsrc.d_pos
  have hΘ : 0 < Θ := hsrc.hTheta_pos
  have hinvd : 1 / d ≤ 1 := by
    have hd7 : 7 < d := by
      have hβ : 0 < 1 - Δ := sub_pos.mpr hsrc.hDelta_lt
      have hβlt : 1 - Δ < 1 := by linarith [hsrc.hDelta_pos]
      have hquot : 7 < 7 / (1 - Δ) := by
        apply (lt_div_iff₀ hβ).2
        nlinarith
      exact hquot.trans hsrc.h14_1
    have hd1 : 1 < d := by linarith
    have h := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 1) hd1
    norm_num at h ⊢
    exact h.le
  have hdom0 := (isLittleO_log_rpow_rpow_atTop (5 : ℝ) hδ).bound
    (show (0 : ℝ) < 1 / 32 by norm_num)
  obtain ⟨Xlog, hXlog⟩ := eventually_atTop.1 hdom0
  let C1min : ℝ := max (max (Real.exp 1) (max (Real.log 27) 2)) Xlog
  have hC1min : 1 ≤ C1min := by
    exact (Real.one_le_exp (by norm_num)).trans
      ((le_max_left (Real.exp 1) (max (Real.log 27) 2)).trans
        (le_max_left _ _))
  refine ⟨C1min, hC1min, ?_⟩
  intro C1 K D hC1 hK hD2 hlarge
  let x : ℝ := Real.log D
  let q : ℝ := Real.log x
  let ell : ℝ := Real.log (Real.log (27 * D))
  have hK0 : 0 < K := by linarith
  have hK1 : 1 ≤ K := by linarith
  have hKΘ1 : 1 ≤ K ^ Θ := Real.one_le_rpow hK1 hΘ.le
  have hxC1 : C1 < x := by
    calc
      C1 ≤ C1 * K ^ Θ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hKΘ1
          (zero_le_one.trans (hC1min.trans hC1))
      _ < x := by simpa [x] using hlarge
  have hxMin : C1min < x := hC1.trans_lt hxC1
  have hxe : Real.exp 1 < x :=
    ((le_max_left (Real.exp 1) (max (Real.log 27) 2)).trans
      (le_max_left _ _)).trans_lt hxMin
  have hx27 : Real.log 27 ≤ x :=
    ((le_max_left (Real.log 27) 2).trans
      ((le_max_right (Real.exp 1) _).trans (le_max_left _ _))).trans hxMin.le
  have hx2 : 2 ≤ x :=
    ((le_max_right (Real.log 27) 2).trans
      ((le_max_right (Real.exp 1) _).trans (le_max_left _ _))).trans hxMin.le
  have hx : 0 < x := (Real.exp_pos 1).trans hxe
  have hx1 : 1 ≤ x := (Real.one_le_exp (by norm_num)).trans hxe.le
  have hq1 : 1 ≤ q := by
    dsimp [q]
    simpa only [Real.log_exp] using
      Real.log_le_log (Real.exp_pos 1) hxe.le
  have hq : 0 < q := zero_lt_one.trans_le hq1
  have hD1 : 1 < D := by linarith
  have hD0 : 0 < D := zero_lt_one.trans hD1
  have hlog27D : Real.log (27 * D) = Real.log 27 + x := by
    dsimp [x]
    rw [Real.log_mul (by norm_num : (27 : ℝ) ≠ 0) (ne_of_gt hD0)]
  have hinnerPos : 0 < Real.log (27 * D) := by
    rw [hlog27D]
    positivity
  have hell : 0 < ell := by
    dsimp [ell]
    apply Real.log_pos
    rw [hlog27D]
    have h27 : 0 < Real.log (27 : ℝ) := Real.log_pos (by norm_num)
    linarith
  have hinnerLower : x ≤ Real.log (27 * D) := by
    rw [hlog27D]
    exact le_add_of_nonneg_left (Real.log_nonneg (by norm_num))
  have hellLower : q ≤ ell := by
    dsimp [q, ell]
    exact Real.strictMonoOn_log.monotoneOn hx hinnerPos hinnerLower
  have hell1 : 1 ≤ ell := hq1.trans hellLower
  have hinnerUpper : Real.log (27 * D) ≤ 2 * x := by
    rw [hlog27D]
    linarith
  have hellUpper : ell ≤ 2 * q := by
    have h := Real.log_le_log hinnerPos hinnerUpper
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hx)] at h
    have hlog2le : Real.log 2 ≤ q := by
      dsimp [q]
      exact Real.strictMonoOn_log.monotoneOn (by norm_num) hx hx2
    dsimp [ell, q] at h ⊢
    linarith
  have hsigma : 0 < sourceSigma D d := by
    dsimp [sourceSigma, x, ell]
    positivity
  have hsigma1 : 1 ≤ sourceSigma D d := by
    dsimp [sourceSigma, x, ell]
    have hxp : 1 ≤ x ^ (1 / d) := Real.one_le_rpow hx1 (by positivity)
    have hxp0 : 0 ≤ x ^ (1 / d) := Real.rpow_nonneg hx.le _
    nlinarith [mul_le_mul hxp hell1 zero_le_one hxp0]
  have hlogScalar0 : 0 ≤ Real.log (Real.exp 1 * sourceSigma D d) := by
    apply Real.log_nonneg
    have hexp1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    nlinarith [mul_le_mul hexp1 hsigma1 zero_le_one (Real.exp_pos 1).le]
  have hlogScalar : Real.log (Real.exp 1 * sourceSigma D d) ≤ 3 * q := by
    have hlogell : Real.log ell ≤ ell - 1 := Real.log_le_sub_one_of_pos hell
    have hexpand : Real.log (Real.exp 1 * sourceSigma D d) =
        1 + (1 / d) * q + Real.log ell := by
      rw [Real.log_mul (Real.exp_ne_zero 1) hsigma.ne', Real.log_exp]
      dsimp [sourceSigma]
      rw [Real.log_mul (Real.rpow_pos_of_pos hx _).ne' hell.ne',
        Real.log_rpow hx]
      rw [show Real.log x = q by rfl]
      ring
    rw [hexpand]
    have hterm : (1 / d) * q ≤ q := mul_le_of_le_one_left hq.le hinvd
    linarith
  have hellcube : ell ^ 3 ≤ 8 * q ^ 3 := by
    calc
      ell ^ 3 ≤ (2 * q) ^ 3 := by gcongr
      _ = 8 * q ^ 3 := by ring
  have hpacket : ell ^ 3 * Real.log (Real.exp 1 * sourceSigma D d) * q ≤
      32 * q ^ 5 := by
    calc
      ell ^ 3 * Real.log (Real.exp 1 * sourceSigma D d) * q ≤
          (8 * q ^ 3) * (3 * q) * q := by gcongr
      _ ≤ 32 * q ^ 5 := by nlinarith [sq_nonneg (q ^ 2)]
  have hKΘ : K ^ Θ < x := by
    calc
      K ^ Θ ≤ C1 * K ^ Θ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (hC1min.trans hC1) (Real.rpow_nonneg hK0.le _)
      _ < x := by simpa [x] using hlarge
  have hKsq : K ^ 2 ≤ x ^ (2 / Θ) := by
    have hp := Real.rpow_le_rpow (Real.rpow_nonneg hK0.le Θ) hKΘ.le
      (show 0 ≤ 2 / Θ by positivity)
    calc
      K ^ 2 = (K ^ Θ) ^ (2 / Θ) := by
        rw [← Real.rpow_mul hK0.le]
        have : Θ * (2 / Θ) = 2 := by field_simp
        rw [this, Real.rpow_two]
      _ ≤ x ^ (2 / Θ) := hp
  have hlogpow : 32 * q ^ 5 ≤ x ^ δ := by
    have hXlogMin : Xlog ≤ C1min := le_max_right _ _
    have h := hXlog x (hXlogMin.trans hxMin.le)
    change |Real.log x ^ (5 : ℝ)| ≤ (1 / 32) * |x ^ δ| at h
    rw [abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx1) _),
      abs_of_nonneg (Real.rpow_nonneg hx.le _)] at h
    norm_num [Real.rpow_natCast] at h
    nlinarith
  have hxpow3 : (x ^ (1 / d)) ^ 3 = x ^ (3 / d) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    norm_num only [Nat.cast_ofNat]
    congr 1
    ring
  have hfront : x ^ (2 / Θ) * x ^ (3 / d) /
      x ^ (1 - Δ) = x ^ (-η) := by
    rw [← Real.rpow_add hx, div_eq_mul_inv, ← Real.rpow_neg hx.le,
      ← Real.rpow_add hx]
    congr 1
    dsimp [η]
    ring
  have halgebra :
      K ^ 2 * sourceSigma D d ^ 3 *
          Real.log (Real.exp 1 * sourceSigma D d) * q /
          x ^ (1 - Δ) =
        (K ^ 2 * x ^ (3 / d) / x ^ (1 - Δ)) *
          (ell ^ 3 * Real.log (Real.exp 1 * sourceSigma D d) * q) := by
    dsimp [sourceSigma, ell]
    rw [mul_pow, hxpow3]
    ring
  rw [show Real.log (Real.log D) = q by rfl,
    show Real.log D = x by rfl, halgebra]
  have hright0 : 0 ≤ ell ^ 3 * Real.log (Real.exp 1 * sourceSigma D d) * q := by
    positivity
  have hden0 : 0 < x ^ (1 - Δ) := Real.rpow_pos_of_pos hx _
  calc
    (K ^ 2 * x ^ (3 / d) / x ^ (1 - Δ)) *
        (ell ^ 3 * Real.log (Real.exp 1 * sourceSigma D d) * q) ≤
      (x ^ (2 / Θ) * x ^ (3 / d) / x ^ (1 - Δ)) *
        (ell ^ 3 * Real.log (Real.exp 1 * sourceSigma D d) * q) := by
          gcongr
    _ = x ^ (-η) *
        (ell ^ 3 * Real.log (Real.exp 1 * sourceSigma D d) * q) := by rw [hfront]
    _ ≤ x ^ (-η) * (32 * q ^ 5) := by gcongr
    _ ≤ x ^ (-η) * x ^ δ := by gcongr
    _ = x ^ (-δ) := by
      rw [← Real.rpow_add hx]
      congr 1
      dsimp [δ]
      linarith
    _ ≤ x ^ (0 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    _ = 1 := by simp

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144Sigma0CaseBUniform
section

open scoped Classical BigOperators
open Finset

namespace MathlibNt.SieveTheory

open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1600000 in
theorem suzukiSigmaZero_eq_actualT_sourceSigma_strict
    (S : BoundingSieve) {N D z : ℕ} {d : ℝ}
    (hN : 2 ≤ N)
    (hz : (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤ (z : ℝ))
    (hOddCarrier : Odd N → ∀ p < ⌈(D : ℝ) ^
      (1 / sourceSigma (D : ℝ) d)⌉₊, p ^ 3 < D) :
    suzukiSigmaZero S N D z
        ((D : ℝ) ^ (1 / sourceSigma (D : ℝ) d)) =
      suzukiActualT S N D
        ⌈(D : ℝ) ^ (1 / sourceSigma (D : ℝ) d)⌉₊ := by
  classical
  let a : ℝ := (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d)
  let za : ℕ := ⌈a⌉₊
  have hcarrier :
      (suzukiSupportedBelow S z).filter (fun p : ℕ => (p : ℝ) < a) =
        suzukiSupportedBelow S za := by
    ext p
    simp only [suzukiSupportedBelow, Finset.mem_filter, za, Nat.lt_ceil]
    constructor
    · rintro ⟨⟨hpP, _⟩, hpa⟩
      exact ⟨hpP, hpa⟩
    · rintro ⟨hpP, hpa⟩
      have hpzR : (p : ℝ) < (z : ℝ) := hpa.trans_le (by simpa [a] using hz)
      have hpz : p < z := by exact_mod_cast hpzR
      exact ⟨⟨hpP, hpz⟩, hpa⟩
  have hrec := suzukiActualT_caseI_recurrence_strict
    (S := S) (N := N) (D := D) (z := za) hN (by
      intro hodd p hp
      exact hOddCarrier hodd p (by simpa [za, a] using hp))
  unfold suzukiSigmaZero
  change (∑ p ∈ (suzukiSupportedBelow S z).filter
      (fun p : ℕ => (p : ℝ) < a),
      S.nu p * suzukiActualT S (N - 1) (D ⌈/⌉ p) p) = _
  rw [hcarrier]
  exact hrec.symm

set_option maxHeartbeats 1600000 in
theorem claim145_caseB_sigmaZero_uniform_strict_in_S
    (H : Section13HatLayers)
    {d Δ Θ : ℝ}
    (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hd : 7 / (1 - Δ) < d) (hTheta : 1 ≤ Θ)
    (hH : Section13HatSourceContract H) :
    ∃ C1min CB : ℝ, 0 < C1min ∧ 0 < CB ∧
      ∀ S : BoundingSieve, ∀ (C1 C K : ℝ) (N D z : ℕ),
        C1min ≤ C1 → CB ≤ C → 2 ≤ K →
        HasDimensionOneLocalProductBound S K → 2 ≤ D →
        C1 * K ^ Θ < Real.log (D : ℝ) → 2 ≤ N →
        (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤ (z : ℝ) →
        suzukiSigmaZero S N D z
            ((D : ℝ) ^ (1 / sourceSigma (D : ℝ) d)) ≤
          (CB / C) * (C * claim14_5Scale S H N (D : ℝ) d Δ
            (sourceSigma (D : ℝ) d) K (sourceSigma (D : ℝ) d)) := by
  obtain ⟨C1B, CB, hC1B, hCB, hcaseB⟩ :=
    claim145_caseB_uniform_in_S H hΔ0 hΔ1 hd hTheta hH
  obtain ⟨D3, hD3, hsigma3⟩ :=
    exists_sourceSigma_three_threshold d (by
      have hden : 0 < 1 - Δ := sub_pos.mpr hΔ1
      have hfrac : 0 < 7 / (1 - Δ) := div_pos (by norm_num) hden
      linarith)
  let C1min : ℝ := max C1B (Real.log D3)
  have hC1min : 0 < C1min := hC1B.trans_le (le_max_left _ _)
  refine ⟨C1min, CB, hC1min, hCB, ?_⟩
  intro S C1 C K N D z hC1 hCBC hK hlocal hD hlarge hN hz
  have hC1B' : C1B ≤ C1 := (le_max_left _ _).trans hC1
  have hlogD3 : Real.log D3 ≤ Real.log (D : ℝ) := by
    calc
      Real.log D3 ≤ C1min := le_max_right _ _
      _ ≤ C1 := hC1
      _ ≤ C1 * K ^ Θ := by
        have hC10 : 0 ≤ C1 := hC1min.le.trans hC1
        have hKpow : 1 ≤ K ^ Θ :=
          Real.one_le_rpow (by linarith) (by linarith)
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hKpow hC10
      _ ≤ Real.log (D : ℝ) := hlarge.le
  have hD3D : D3 ≤ (D : ℝ) := by
    have hexp := Real.exp_le_exp.mpr hlogD3
    rw [Real.exp_log (by linarith : 0 < D3),
      Real.exp_log (by positivity : 0 < (D : ℝ))] at hexp
    exact hexp
  have hσ3 : 3 ≤ sourceSigma (D : ℝ) d := hsigma3 _ hD3D
  have hendpoint : ActualClaim145BoundAt S H N D d Δ K
      (sourceSigma (D : ℝ) d) CB :=
    hcaseB S C1 K N D (sourceSigma (D : ℝ) d)
      hC1B' hK hlocal hD (by linarith [hσ3]) hlarge le_rfl
  have hDpos : 0 < D := by omega
  have hEq := suzukiSigmaZero_eq_actualT_sourceSigma_strict
    (S := S) (N := N) (D := D) (z := z) (d := d) hN hz (by
      intro _ p hp
      exact cube_lt_of_lt_natCeil_rpow hDpos hσ3 rfl hp)
  rw [hEq]
  unfold ActualClaim145BoundAt at hendpoint
  have hCpos : 0 < C := hCB.trans_le hCBC
  calc
    suzukiActualT S N D ⌈(D : ℝ) ^
          (1 / sourceSigma (D : ℝ) d)⌉₊ ≤
        CB * claim14_5Scale S H N (D : ℝ) d Δ
          (sourceSigma (D : ℝ) d) K (sourceSigma (D : ℝ) d) := hendpoint
    _ = (CB / C) * (C * claim14_5Scale S H N (D : ℝ) d Δ
          (sourceSigma (D : ℝ) d) K (sourceSigma (D : ℝ) d)) := by
      field_simp [ne_of_gt hCpos]

set_option maxHeartbeats 1600000 in
theorem claim145_caseB_sigmaZero_uniform_even_in_S
    (H : Section13HatLayers)
    {d Δ Θ : ℝ}
    (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hd : 7 / (1 - Δ) < d) (hTheta : 1 ≤ Θ)
    (hH : Section13HatSourceContract H) :
    ∃ C1min CB : ℝ, 0 < C1min ∧ 0 < CB ∧
      ∀ S : BoundingSieve, ∀ (C1 C K : ℝ) (N D z : ℕ),
        C1min ≤ C1 → CB ≤ C → 2 ≤ K →
        HasDimensionOneLocalProductBound S K → 2 ≤ D →
        C1 * K ^ Θ < Real.log (D : ℝ) → Even N → 2 ≤ N →
        (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤ (z : ℝ) →
        suzukiSigmaZero S N D z
            ((D : ℝ) ^ (1 / sourceSigma (D : ℝ) d)) ≤
          (CB / C) * (C * claim14_5Scale S H N (D : ℝ) d Δ
            (sourceSigma (D : ℝ) d) K (sourceSigma (D : ℝ) d)) := by
  obtain ⟨C1min, CB, hC1min, hCB, hstrict⟩ :=
    claim145_caseB_sigmaZero_uniform_strict_in_S H hΔ0 hΔ1 hd hTheta hH
  refine ⟨C1min, CB, hC1min, hCB, ?_⟩
  intro S C1 C K N D z hC1 hCBC hK hlocal hD hlarge _hEven hN hz
  exact hstrict S C1 C K N D z hC1 hCBC hK hlocal hD hlarge hN hz

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144CaseIICubicClosedEndpoint
section

open scoped Classical BigOperators Interval
open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne

namespace SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 3000000 in
lemma qDClamp_conditions_of_claim14_6_ii_closed
    {H : Section13HatLayers} {β D d Δ τ σ : ℝ}
    (hH : Section13HatContract H β) (sign : ErrorSign)
    (hD : 1 < D) (hτ : H.betaHat + sign.epsilon ≤ τ) (_hτσ : τ ≤ σ)
    (hii : Claim14_6_MonotoneQPremise H D d Δ σ) :
    Continuous (qDClamp H sign.opposite D d Δ τ) ∧
      (∀ t ∈ Icc τ σ, 0 ≤ qDClamp H sign.opposite D d Δ τ t) ∧
      AntitoneOn (fun t => qDClamp H sign.opposite D d Δ τ t * t) (Icc τ σ) := by
  have heps : 0 ≤ sign.epsilon := by cases sign <;> simp [ErrorSign.epsilon]
  have hτ1 : 1 < τ := by
    rw [hH.betaHat_eq] at hτ
    linarith [hH.beta_gt_one]
  have hqcont : ContinuousOn (qD H sign.opposite D d Δ) (Ioi 1) := by
    unfold qD
    have hlog : 0 < Real.log D := Real.log_pos hD
    have htpos : ∀ t ∈ Ioi (1 : ℝ), 0 < t := fun t ht => zero_lt_one.trans ht
    have htmpos : ∀ t ∈ Ioi (1 : ℝ), 0 < t - 1 := fun t ht => sub_pos.mpr ht
    have htpow : ContinuousOn (fun t : ℝ => t ^ d) (Ioi 1) :=
      continuousOn_id.rpow continuousOn_const
        (fun t ht => Or.inl (ne_of_gt (htpos t ht)))
    have hbase : ContinuousOn (fun t : ℝ => 1 + t ^ d / Real.log D) (Ioi 1) :=
      continuousOn_const.add (htpow.div_const _)
    have hbasePos : ∀ t ∈ Ioi (1 : ℝ), 0 < 1 + t ^ d / Real.log D := by
      intro t ht
      have : 0 ≤ t ^ d / Real.log D :=
        div_nonneg (Real.rpow_nonneg (htpos t ht).le _) hlog.le
      linarith
    have houter : ContinuousOn
        (fun t : ℝ => (1 + t ^ d / Real.log D) ^ (t - 1)) (Ioi 1) :=
      hbase.rpow (continuousOn_id.sub continuousOn_const)
        (fun t ht => Or.inl (ne_of_gt (hbasePos t ht)))
    have hshift : ContinuousOn
        (fun t : ℝ => (t - 1) ^ (H.kappaHat - 1 + 1)) (Ioi 1) :=
      (continuousOn_id.sub continuousOn_const).rpow continuousOn_const
        (fun t ht => Or.inl (ne_of_gt (htmpos t ht)))
    have hratio : ContinuousOn (fun t : ℝ => t / (t - 1)) (Ioi 1) :=
      continuousOn_id.div (continuousOn_id.sub continuousOn_const)
        (fun t ht => ne_of_gt (htmpos t ht))
    have hratioPow : ContinuousOn (fun t : ℝ => (t / (t - 1)) ^ Δ) (Ioi 1) :=
      hratio.rpow continuousOn_const (fun t ht =>
        Or.inl (ne_of_gt (div_pos (htpos t ht) (htmpos t ht))))
    have hTshift : ContinuousOn (fun t : ℝ => H.T sign.opposite (t - 1)) (Ioi 1) :=
      (hH.continuous sign.opposite).comp
        (continuousOn_id.sub continuousOn_const) (by
          intro t ht
          exact show 0 < t - 1 from sub_pos.mpr (show 1 < t from ht))
    exact ((houter.mul hshift).mul hTshift).mul hratioPow
  have hcont : Continuous (qDClamp H sign.opposite D d Δ τ) := by
    apply hqcont.comp_continuous (continuous_const.max continuous_id)
    intro t
    exact hτ1.trans_le (le_max_left τ t)
  refine ⟨hcont, ?_, ?_⟩
  · intro t ht
    rw [qDClamp_eq_of_le H sign.opposite D d Δ ht.1]
    exact (qD_pos H sign.opposite hD (hτ1.trans_le ht.1)
      (hH.positive sign.opposite (t - 1)
        (sub_pos.mpr (hτ1.trans_le ht.1)))).le
  · let f : ℝ → ℝ := fun t => qDClamp H sign.opposite D d Δ τ t * t
    have hfcont : Continuous f := hcont.mul continuous_id
    intro x hx y hy hxy
    change f y ≤ f x
    by_cases hxy' : x = y
    · simp [hxy']
    have hxylt : x < y := lt_of_le_of_ne hxy hxy'
    by_cases hxopen : H.betaHat + sign.epsilon < x
    · dsimp [f]
      rw [qDClamp_eq_of_le H sign.opposite D d Δ hx.1,
        qDClamp_eq_of_le H sign.opposite D d Δ hy.1]
      exact hii sign ⟨hxopen, hx.2⟩
        ⟨hxopen.trans hxylt, hy.2⟩ hxy
    · have hxeq : x = H.betaHat + sign.epsilon :=
        le_antisymm (le_of_not_gt hxopen) (hτ.trans hx.1)
      have hsub : Ioc x y ⊆ {u | f y ≤ f u} := by
        intro u hu
        change qDClamp H sign.opposite D d Δ τ y * y ≤
          qDClamp H sign.opposite D d Δ τ u * u
        rw [qDClamp_eq_of_le H sign.opposite D d Δ hy.1,
          qDClamp_eq_of_le H sign.opposite D d Δ (hx.1.trans hu.1.le)]
        exact hii sign
          ⟨by simpa [hxeq] using hu.1, hu.2.trans hy.2⟩
          ⟨by simpa [hxeq] using hxylt, hy.2⟩ hu.2
      have hclosed : IsClosed {u | f y ≤ f u} :=
        isClosed_le continuous_const hfcont
      apply (closure_minimal hsub hclosed)
      rw [closure_Ioc (ne_of_lt hxylt)]
      exact ⟨le_rfl, hxy⟩

set_option maxHeartbeats 3000000 in
theorem lemma8_7_qD_of_claim14_6_ii_closed
    {S : BoundingSieve} {H : Section13HatLayers}
    {β D z v w s τ σ K d Δ : ℝ} (sign : ErrorSign)
    (hH : Section13HatContract H β)
    (hD : 1 < D) (hz2 : 2 ≤ z) (hv2 : 2 ≤ v) (hw2 : 2 ≤ w)
    (hwv : w ≤ v) (hvz : v ≤ z)
    (hz : z = D ^ (1 / s)) (hv : v = D ^ (1 / τ))
    (hw : w = D ^ (1 / σ))
    (hτ : H.betaHat + sign.epsilon ≤ τ) (hτσ : τ ≤ σ)
    (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K)
    (hii : Claim14_6_MonotoneQPremise H D d Δ σ) :
    suzukiLemmaEightSevenPrimeSum S D w v z
        (qD H sign.opposite D d Δ) ≤
      (1 / s) * (∫ t in τ..σ, qD H sign.opposite D d Δ t) +
        (6 * K ^ 2 * qD H sign.opposite D d Δ τ / Real.log w) * (τ / s) := by
  let Q := qDClamp H sign.opposite D d Δ τ
  obtain ⟨hcont, hnonneg, hanti⟩ :=
    qDClamp_conditions_of_claim14_6_ii_closed hH sign hD hτ hτσ hii
  have h87 := suzukiLemmaEightSevenDimensionOne hD hz2 hv2 hw2 hwv hvz
    hz hv hw hcont hnonneg hanti hK hlocal
  have hτpos : 0 < τ := by
    have heps : 0 ≤ sign.epsilon := by cases sign <;> simp [ErrorSign.epsilon]
    rw [hH.betaHat_eq] at hτ
    linarith [hH.beta_gt_one]
  have hcoord : ∀ x ∈ Icc w v, Real.log D / Real.log x ∈ Icc τ σ := by
    intro x hx
    exact SuzukiPowerCoordinates.log_div_log_mem_Icc hD hτpos hτσ hv hw hx
  have hprime : suzukiLemmaEightSevenPrimeSum S D w v z Q =
      suzukiLemmaEightSevenPrimeSum S D w v z (qD H sign.opposite D d Δ) := by
    unfold suzukiLemmaEightSevenPrimeSum
    apply Finset.sum_congr rfl
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    have ht := hcoord (p : ℝ) ⟨hp'.1, hp'.2.le⟩
    rw [show Q (Real.log D / Real.log p) =
        qD H sign.opposite D d Δ (Real.log D / Real.log p) by
      exact qDClamp_eq_of_le H sign.opposite D d Δ ht.1]
  have hint : (∫ t in τ..σ, Q t) =
      ∫ t in τ..σ, qD H sign.opposite D d Δ t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hτσ]
    intro t ht
    exact qDClamp_eq_of_le H sign.opposite D d Δ ht.1
  rw [hprime, hint, qDClamp_eq_of_le H sign.opposite D d Δ le_rfl] at h87
  exact h87

set_option maxHeartbeats 3000000 in
theorem sigma12_middle_le_qD_lemma8_7_closed
    {S : BoundingSieve} {H : Section13HatLayers}
    {β D z v w s τ σ K d Δ : ℝ} (sign : ErrorSign) (R : ℝ → ℝ)
    (hmajorant : ∀ p ∈ S.prodPrimes.primeFactors,
      w ≤ (p : ℝ) → (p : ℝ) < v →
      R (Real.log D / Real.log p) ≤
        qD H sign.opposite D d Δ (Real.log D / Real.log p))
    (hH : Section13HatContract H β)
    (hD : 1 < D) (hz2 : 2 ≤ z) (hv2 : 2 ≤ v) (hw2 : 2 ≤ w)
    (hwv : w ≤ v) (hvz : v ≤ z)
    (hz : z = D ^ (1 / s)) (hv : v = D ^ (1 / τ))
    (hw : w = D ^ (1 / σ))
    (hτ : H.betaHat + sign.epsilon ≤ τ) (hτσ : τ ≤ σ)
    (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K)
    (hii : Claim14_6_MonotoneQPremise H D d Δ σ) :
    suzukiLemmaEightSevenPrimeSum S D w v z R ≤
      (1 / s) * (∫ t in τ..σ, qD H sign.opposite D d Δ t) +
        (6 * K ^ 2 * qD H sign.opposite D d Δ τ / Real.log w) *
          (τ / s) := by
  exact (suzukiLemmaEightSevenPrimeSum_mono_on_middle
    S D w v z R (qD H sign.opposite D d Δ) hmajorant).trans
      (lemma8_7_qD_of_claim14_6_ii_closed (S := S) (H := H) (sign := sign)
        hH hD hz2 hv2 hw2 hwv hvz hz hv hw hτ hτσ hK hlocal hii)

end SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 3000000 in
theorem sigmaTwelve_suzukiVProduct_le_qD_lemma8_7_natCeil_closed
    {S : BoundingSieve} {H : Section13HatLayers}
    {β C K d Δ w v s τ σ : ℝ} {N D znat : ℕ}
    (hH : Section13HatContract H β)
    (hD : 1 < (D : ℝ))
    (hv2 : 2 ≤ v) (hw2 : 2 ≤ w)
    (hwv : w ≤ v) (hvz : v ≤ (D : ℝ) ^ (1 / s))
    (hz : znat = ⌈(D : ℝ) ^ (1 / s)⌉₊)
    (hv : v = (D : ℝ) ^ (1 / τ))
    (hw : w = (D : ℝ) ^ (1 / σ))
    (hτ : H.betaHat + (ErrorSign.ofDepth N).epsilon ≤ τ)
    (hτσ : τ ≤ σ) (hK : 2 ≤ K)
    (hlocal : HasDimensionOneLocalProductBound S K)
    (hii : Claim14_6_MonotoneQPremise H (D : ℝ) d Δ σ)
    (hC : 0 ≤ C) (hΔ : 0 ≤ Δ)
    (hCeil : ∀ p ∈ S.prodPrimes.primeFactors,
      w ≤ (p : ℝ) → (p : ℝ) < v → 2 ≤ p ∧ 2 * p ≤ D)
    (hT : ∀ p ∈ S.prodPrimes.primeFactors,
      w ≤ (p : ℝ) → (p : ℝ) < v →
      0 ≤ H.T (ErrorSign.ofDepth (N - 1)) (inheritedCoordinate D p))
    (h1413 : ∀ p ∈ S.prodPrimes.primeFactors,
      w ≤ (p : ℝ) → (p : ℝ) < v →
      Claim14_13PointwisePremise H N (D : ℝ) d Δ
        (Real.log (D : ℝ) / Real.log (p : ℝ)) ((D : ℝ) / (p : ℝ))) :
    sigmaTwelve S.prodPrimes.primeFactors S.nu
        (fun p => suzukiVProduct S (p : ℝ))
        (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
        (suzukiVProduct S (znat : ℝ)) C K Δ N D σ τ ≤
      C * Real.exp (Real.sqrt K) * suzukiVProduct S (znat : ℝ) *
        ((Real.log (D : ℝ)) ^ (-Δ) *
          ((1 / s) * (∫ t in τ..σ,
              qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ t) +
            (6 * K ^ 2 *
                qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ τ /
              Real.log w) * (τ / s))) := by
  classical
  let x : ℝ := (D : ℝ) ^ (1 / s)
  let Q : ℝ → ℝ := qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ
  have hDnat : 0 < D := by exact_mod_cast (show (0 : ℝ) < D by linarith)
  have hx : 0 < x := natCast_rpow_one_div_pos hDnat s
  have hV : suzukiVProduct S (znat : ℝ) = suzukiVProduct S x :=
    suzukiVProduct_natCeil_eq_power S hx (by simpa [x] using hz)
  have hcarrier : sigmaOneCarrier S.prodPrimes.primeFactors D σ τ =
      S.prodPrimes.primeFactors.filter
        (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < v) := by
    ext p
    simp only [sigmaOneCarrier, Finset.mem_filter]
    rw [hw, hv]
  have hsum :
      (∑ p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D σ τ,
        S.nu p * suzukiVProduct S (p : ℝ) / suzukiVProduct S (znat : ℝ) *
          errorEnvelope H (N - 1) ((D ⌈/⌉ p : ℕ) : ℝ) d
            (inheritedCoordinate D p) *
          Real.log ((D ⌈/⌉ p : ℕ) : ℝ) ^ (-Δ)) ≤
        (Real.log (D : ℝ)) ^ (-Δ) *
          suzukiLemmaEightSevenPrimeSum S (D : ℝ) w v x Q := by
    rw [hcarrier]
    unfold suzukiLemmaEightSevenPrimeSum
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp'.1
    have hpdiv : p ∣ S.prodPrimes := (Nat.mem_primeFactors.mp hp'.1).2.1
    have hnu : 0 ≤ S.nu p := (S.nu_pos_of_prime p hpprime hpdiv).le
    have hpv : (p : ℝ) < v := hp'.2.2
    have hpx : (p : ℝ) < x := hpv.trans_le (by simpa [x] using hvz)
    have hsuffix : 0 ≤ ∏ q ∈ S.prodPrimes.primeFactors.filter
        (fun q : ℕ => p ≤ q ∧ (q : ℝ) < x), (1 - S.nu q)⁻¹ := by
      apply Finset.prod_nonneg
      intro q hq
      have hq' := Finset.mem_filter.mp hq
      have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hq'.1
      have hqdiv : q ∣ S.prodPrimes := (Nat.mem_primeFactors.mp hq'.1).2.1
      exact inv_nonneg.mpr
        (sub_nonneg.mpr (S.nu_lt_one_of_prime q hqprime hqdiv).le)
    have herr := naturalCeil_inherited_error_le_claim14_13 H
      (hCeil p hp'.1 hp'.2.1 hp'.2.2).1
      (hCeil p hp'.1 hp'.2.1 hp'.2.2).2 hΔ
      (hT p hp'.1 hp'.2.1 hp'.2.2)
      (h1413 p hp'.1 hp'.2.1 hp'.2.2)
    rw [show S.nu p * suzukiVProduct S (p : ℝ) /
        suzukiVProduct S (znat : ℝ) =
        S.nu p * (suzukiVProduct S (p : ℝ) /
          suzukiVProduct S (znat : ℝ)) by ring]
    rw [hV, suzukiVProduct_div_eq_suffix S hpx]
    dsimp [Q]
    have hmul := mul_le_mul_of_nonneg_left herr (mul_nonneg hnu hsuffix)
    nlinarith
  have houter : 0 ≤ C * Real.exp (Real.sqrt K) * suzukiVProduct S (znat : ℝ) :=
    mul_nonneg (mul_nonneg hC (Real.exp_nonneg _)) (suzukiVProduct_pos S _).le
  unfold sigmaTwelve
  apply (mul_le_mul_of_nonneg_left hsum houter).trans
  apply mul_le_mul_of_nonneg_left _ houter
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Real.log_nonneg hD.le) _)
  exact sigma12_middle_le_qD_lemma8_7_closed (S := S) (H := H)
    (ErrorSign.ofDepth N) Q (fun p hp hpw hpv => le_rfl)
    hH hD (by simpa [x] using hv2.trans hvz) hv2 hw2 hwv
    (by simpa [x] using hvz)
    (by simp [x]) hv hw hτ hτσ hK hlocal hii

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144Sigma12NatCeilClosed
section

open scoped Classical BigOperators Interval
open Finset MeasureTheory Set

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1200000 in
theorem sigmaEleven_add_sigmaTwelve_suzukiVProduct_le_finiteSourceLayer_add_qD_natCeil_closed
    {S : BoundingSieve} {H : Section13HatLayers}
    {β C K d Δ s τ σ : ℝ} {N D z : ℕ}
    (hH : Section13HatContract H β)
    (hsdom : s ∈ KappaOneModel.parityDomain β N)
    (hτdom : τ - 1 ∈ KappaOneModel.parityDomain β (N - 1))
    (hsτ : s ≤ τ) (hτσ : τ ≤ σ)
    (hD : 1 < (D : ℝ)) (_hz2 : 2 ≤ (z : ℝ))
    (hroot2 : 2 ≤ (D : ℝ) ^ (1 / s))
    (hv2 : 2 ≤ (D : ℝ) ^ (1 / τ))
    (hw2 : 2 ≤ (D : ℝ) ^ (1 / σ))
    (hwv : (D : ℝ) ^ (1 / σ) ≤ (D : ℝ) ^ (1 / τ))
    (hvroot : (D : ℝ) ^ (1 / τ) ≤ (D : ℝ) ^ (1 / s))
    (hzceil : z = ⌈(D : ℝ) ^ (1 / s)⌉₊)
    (hτerr : H.betaHat + (ErrorSign.ofDepth N).epsilon ≤ τ)
    (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K)
    (hii : Claim14_6_MonotoneQPremise H (D : ℝ) d Δ σ)
    (hC : 0 ≤ C) (hΔ : 0 ≤ Δ)
    (hCeil : ∀ p ∈ S.prodPrimes.primeFactors,
      (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
      (p : ℝ) < (D : ℝ) ^ (1 / τ) → 2 ≤ p ∧ 2 * p ≤ D)
    (hT : ∀ p ∈ S.prodPrimes.primeFactors,
      (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
      (p : ℝ) < (D : ℝ) ^ (1 / τ) →
      0 ≤ H.T (ErrorSign.ofDepth (N - 1)) (inheritedCoordinate D p))
    (h1413 : ∀ p ∈ S.prodPrimes.primeFactors,
      (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
      (p : ℝ) < (D : ℝ) ^ (1 / τ) →
      Claim14_13PointwisePremise H N (D : ℝ) d Δ
        (Real.log (D : ℝ) / Real.log (p : ℝ)) ((D : ℝ) / (p : ℝ))) :
    sigmaEleven (suzukiSupportedBelow S z) S.nu
        (fun p => suzukiVProduct S p) (suzukiVProduct S z)
        β N D σ τ +
      sigmaTwelve S.prodPrimes.primeFactors S.nu
        (fun p => suzukiVProduct S p)
        (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
        (suzukiVProduct S z) C K Δ N D σ τ ≤
      suzukiVProduct S z *
        (finiteSourceLayer 1 β N s +
          (6 * K ^ 2 * finiteSourceLayer 1 β (N - 1) (τ - 1) /
            Real.log ((D : ℝ) ^ (1 / σ))) * (τ / s)) +
      C * Real.exp (Real.sqrt K) * suzukiVProduct S z *
        (Real.log (D : ℝ)) ^ (-Δ) *
        ((1 / s) * (∫ t in τ..σ,
            qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ t) +
          (6 * K ^ 2 *
              qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ τ /
            Real.log ((D : ℝ) ^ (1 / σ))) * (τ / s)) := by
  classical
  let w : ℝ := (D : ℝ) ^ (1 / σ)
  let v : ℝ := (D : ℝ) ^ (1 / τ)
  let r : ℝ := (D : ℝ) ^ (1 / s)
  have hDnat : 0 < D := by
    exact_mod_cast (show (0 : ℝ) < D by linarith)
  have hr : 0 < r := by
    exact natCast_rpow_one_div_pos hDnat s
  have hVz : suzukiVProduct S (z : ℝ) = suzukiVProduct S r :=
    suzukiVProduct_natCeil_eq_power S hr (by simpa [r] using hzceil)
  have hPrime : ∀ F : ℝ → ℝ,
      suzukiLemmaEightSevenPrimeSum S (D : ℝ) w v (z : ℝ) F =
        suzukiLemmaEightSevenPrimeSum S (D : ℝ) w v r F := by
    intro F
    unfold suzukiLemmaEightSevenPrimeSum
    apply Finset.sum_congr rfl
    intro p hp
    rw [suzukiSuffixCarrier_natCeil_eq_power S p hr
      (by simpa [r] using hzceil)]
  have h11 := sigma11_middle_le_finiteSourceLayer_add_endpoint
    (S := S) (D := (D : ℝ)) (z := r) (v := v) (w := w)
    (s := s) (τ := τ) (σ := σ) (K := K) (β := β) (N := N)
    hH.beta_gt_one hsdom hτdom hsτ hτσ hD hroot2 hv2 hw2 hwv hvroot
    rfl rfl rfl hK hlocal
  have h11scaled := mul_le_mul_of_nonneg_left h11
    (suzukiVProduct_pos S r).le
  have h11final :
      sigmaEleven (suzukiSupportedBelow S z) S.nu
          (fun p => suzukiVProduct S p) (suzukiVProduct S z)
          β N D σ τ ≤
        suzukiVProduct S z *
          (finiteSourceLayer 1 β N s +
            (6 * K ^ 2 * finiteSourceLayer 1 β (N - 1) (τ - 1) /
              Real.log w) * (τ / s)) := by
    have hrz : r ≤ (z : ℝ) :=
      (Nat.le_ceil r).trans_eq (congrArg Nat.cast hzceil).symm
    rw [sigmaEleven_eq_suzukiLemmaEightSevenPrimeSum S β σ τ w v N D z rfl rfl
      (hvroot.trans hrz)]
    rw [hPrime, hVz]
    exact h11scaled
  have h12final :=
    sigmaTwelve_suzukiVProduct_le_qD_lemma8_7_natCeil_closed
      (S := S) (H := H) (β := β) (C := C) (K := K) (d := d) (Δ := Δ)
      (w := w) (v := v) (s := s) (τ := τ) (σ := σ)
      (N := N) (D := D) (znat := z)
      hH hD hv2 hw2 hwv hvroot hzceil rfl rfl hτerr hτσ hK hlocal hii
      hC hΔ (by simpa [w, v] using hCeil) (by simpa [w, v] using hT)
      (by simpa [w, v] using h1413)
  simpa only [w, mul_assoc] using add_le_add h11final h12final

end MathlibNt.SieveTheory

end
