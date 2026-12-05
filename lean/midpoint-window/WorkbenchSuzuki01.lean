import Mathlib.Tactic
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-! Apache-2.0. Selected from the Goldbach workbench at 064e51fa1ca0f23779381a45da25e4ec4f2944fb. See LICENSE-workbench.txt. -/

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiFiniteAbel
section

namespace MathlibNt.SieveTheory.LinearSieve

open scoped BigOperators

def finiteNodeAtomSum {α A : Type*} [CommRing A]
    (R g : α → A) : List α → A
  | x :: y :: xs => (R x - R y) * g x + finiteNodeAtomSum R g (y :: xs)
  | _ => 0

def finiteNodeVariationSum {α A : Type*} [CommRing A]
    (R g : α → A) : List α → A
  | x :: y :: xs => R y * (g y - g x) + finiteNodeVariationSum R g (y :: xs)
  | _ => 0

theorem finiteNodeAbel {α A : Type*} [CommRing A]
    (R g : α → A) (w z : α) (interior : List α) :
    finiteNodeAtomSum R g (w :: interior ++ [z]) =
      R w * g w - R z * g z +
        finiteNodeVariationSum R g (w :: interior ++ [z]) := by
  induction interior generalizing w with
  | nil =>
      simp [finiteNodeAtomSum, finiteNodeVariationSum]
      ring
  | cons x xs ih =>
      simp only [List.cons_append]
      rw [finiteNodeAtomSum, finiteNodeVariationSum]
      have htail := ih x
      simp only [List.cons_append] at htail
      rw [htail]
      ring

def finiteNodeStieltjesSum {α A : Type*} [CommRing A]
    (F g : α → A) : List α → A
  | x :: y :: xs => g x * (F x - F y) + finiteNodeStieltjesSum F g (y :: xs)
  | _ => 0

theorem finiteNodeStieltjesSum_eq_atomSum {α A : Type*} [CommRing A]
    (F g : α → A) (nodes : List α) :
    finiteNodeStieltjesSum F g nodes = finiteNodeAtomSum F g nodes := by
  induction nodes with
  | nil => rfl
  | cons x xs ih =>
      cases xs with
      | nil => rfl
      | cons y ys =>
          rw [finiteNodeStieltjesSum, finiteNodeAtomSum, ih]
          ring

theorem finiteNodeVariationSum_add {α A : Type*} [CommRing A]
    (F E g : α → A) (nodes : List α) :
    finiteNodeVariationSum (fun x => F x + E x) g nodes =
      finiteNodeVariationSum F g nodes + finiteNodeVariationSum E g nodes := by
  induction nodes with
  | nil => simp [finiteNodeVariationSum]
  | cons x xs ih =>
      cases xs with
      | nil => simp [finiteNodeVariationSum]
      | cons y ys =>
          rw [finiteNodeVariationSum, finiteNodeVariationSum,
            finiteNodeVariationSum, ih]
          ring

noncomputable def finiteNodeLogRatio (z x : ℝ) : ℝ :=
  Real.log z / Real.log x

noncomputable def finiteNodeMainRatioSum
    (z : ℝ) (g : ℝ → ℝ) (nodes : List ℝ) : ℝ :=
  finiteNodeStieltjesSum (finiteNodeLogRatio z) g nodes

theorem finiteNodeMainRatio_boundary_variation
    (w u z : ℝ) (interior : List ℝ) (g : ℝ → ℝ) :
    finiteNodeLogRatio z w * g w - finiteNodeLogRatio z u * g u +
        finiteNodeVariationSum (finiteNodeLogRatio z) g
          (w :: interior ++ [u]) =
      finiteNodeMainRatioSum z g (w :: interior ++ [u]) := by
  rw [finiteNodeMainRatioSum, finiteNodeStieltjesSum_eq_atomSum,
    finiteNodeAbel]

theorem finiteNodeAbel_mainRatio_errorVariation
    (R E g : ℝ → ℝ) (w u z : ℝ) (interior : List ℝ)
    (hR : ∀ x, R x = finiteNodeLogRatio z x + E x) :
    finiteNodeAtomSum R g (w :: interior ++ [u]) =
      finiteNodeMainRatioSum z g (w :: interior ++ [u]) +
        (E w * g w - E u * g u +
          finiteNodeVariationSum E g (w :: interior ++ [u])) := by
  let M : ℝ → ℝ := finiteNodeLogRatio z
  have hfun : R = fun x => M x + E x := by
    funext x
    exact hR x
  calc
    finiteNodeAtomSum R g (w :: interior ++ [u]) =
        R w * g w - R u * g u +
          finiteNodeVariationSum R g (w :: interior ++ [u]) :=
      finiteNodeAbel R g w u interior
    _ = (M w * g w - M u * g u +
          finiteNodeVariationSum M g (w :: interior ++ [u])) +
        (E w * g w - E u * g u +
          finiteNodeVariationSum E g (w :: interior ++ [u])) := by
      rw [hfun, finiteNodeVariationSum_add]
      ring
    _ = finiteNodeMainRatioSum z g (w :: interior ++ [u]) +
        (E w * g w - E u * g u +
          finiteNodeVariationSum E g (w :: interior ++ [u])) := by
      rw [finiteNodeMainRatio_boundary_variation]

theorem finiteNodeVariationSum_mono_of_pairwise
    {α : Type*} (E B g : α → ℝ) (nodes : List α)
    (h : nodes.Pairwise (fun x y => E y * (g y - g x) ≤ B y * (g y - g x))) :
    finiteNodeVariationSum E g nodes ≤ finiteNodeVariationSum B g nodes := by
  induction nodes with
  | nil => rfl
  | cons x xs ih =>
      cases xs with
      | nil => rfl
      | cons y ys =>
          rw [finiteNodeVariationSum, finiteNodeVariationSum]
          exact add_le_add ((List.pairwise_cons.mp h).1 y (by simp))
            (ih (List.pairwise_cons.mp h).2)

theorem finiteNodeVariationSum_smul_left
    {α : Type*} (C : ℝ) (B g : α → ℝ) (nodes : List α) :
    finiteNodeVariationSum (fun x => C * B x) g nodes =
      C * finiteNodeVariationSum B g nodes := by
  induction nodes with
  | nil => simp [finiteNodeVariationSum]
  | cons x xs ih =>
      cases xs with
      | nil => simp [finiteNodeVariationSum]
      | cons y ys =>
          rw [finiteNodeVariationSum, finiteNodeVariationSum, ih]
          ring

theorem finiteNodeAtomSum_le_telescope
    {α : Type*} (R g t : α → ℝ) (C : ℝ) (w z : α) (interior : List α)
    (h : (w :: interior ++ [z]).Pairwise
      (fun x y => (R x - R y) * g x ≤ C * (t x - t y))) :
    finiteNodeAtomSum R g (w :: interior ++ [z]) ≤ C * (t w - t z) := by
  induction interior generalizing w with
  | nil => simpa [finiteNodeAtomSum] using h
  | cons x xs ih =>
      simp only [List.cons_append] at h ⊢
      have hfirst := (List.pairwise_cons.mp h).1 x (by simp)
      have htail := ih x (List.pairwise_cons.mp h).2
      change (R w - R x) * g w + finiteNodeAtomSum R g (x :: xs ++ [z]) ≤
        C * (t w - t z)
      calc
        (R w - R x) * g w + finiteNodeAtomSum R g (x :: xs ++ [z]) ≤
            C * (t w - t x) + C * (t x - t z) := add_le_add hfirst htail
        _ = C * (t w - t z) := by ring

end MathlibNt.SieveTheory.LinearSieve

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiMainRatioBound
section

open MeasureTheory Set
open scoped Interval

namespace MathlibNt.SieveTheory.LinearSieve

noncomputable def M (z x : ℝ) := Real.log z / Real.log x
noncomputable def dens (z x : ℝ) := Real.log z / (x * (Real.log x)^2)

lemma deriv_M {z x : ℝ} (hx : 1 < x) :
    HasDerivAt (M z) (- dens z x) x := by
  have hx0 : x ≠ 0 := ne_of_gt (zero_lt_one.trans hx)
  have hl : Real.log x ≠ 0 := ne_of_gt (Real.log_pos hx)
  have h := (Real.hasDerivAt_log hx0).inv hl |>.const_mul (Real.log z)
  have hd : Real.log z * (-x⁻¹ / Real.log x ^ 2) =
      -(Real.log z / (x * Real.log x ^ 2)) := by
    field_simp
  exact_mod_cast h.congr_deriv hd

lemma dens_continuousOn {z x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    ContinuousOn (dens z) (uIcc x y) := by
  rw [uIcc_of_le hxy]
  intro t ht
  have ht1 : 1 < t := hx.trans_le ht.1
  have ht0 : t ≠ 0 := ne_of_gt (zero_lt_one.trans ht1)
  have hlt : Real.log t ≠ 0 := ne_of_gt (Real.log_pos ht1)
  apply ContinuousAt.continuousWithinAt
  exact continuousAt_const.div
    (continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2))
    (mul_ne_zero ht0 (pow_ne_zero 2 hlt))

lemma M_sub_M_eq_integral {z x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    M z x - M z y = ∫ t in x..y, dens z t := by
  have hderiv : ∀ t ∈ uIcc x y, HasDerivAt (M z) (- dens z t) t := by
    intro t ht
    rw [uIcc_of_le hxy] at ht
    exact deriv_M (hx.trans_le ht.1)
  have hint : IntervalIntegrable (fun t => - dens z t) volume x y :=
    (dens_continuousOn hx hxy).neg.intervalIntegrable
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_neg] at h
  linarith

lemma integrand_intervalIntegrable {z x y : ℝ} {g : ℝ → ℝ}
    (hx : 1 < x) (hxy : x ≤ y) (hg : MonotoneOn g (Icc x y)) :
    IntervalIntegrable (fun t => g t * dens z t) volume x y := by
  apply (show IntervalIntegrable g volume x y by
    apply MonotoneOn.intervalIntegrable
    simpa [uIcc_of_le hxy] using hg).mul_continuousOn
  exact dens_continuousOn hx hxy

lemma local_mainRatio_le_integral {z x y : ℝ} {g : ℝ → ℝ}
    (hx : 1 < x) (hxy : x ≤ y) (hz : 1 < z)
    (hg : MonotoneOn g (Icc x y)) :
    g x * (M z x - M z y) ≤ ∫ t in x..y, g t * dens z t := by
  rw [M_sub_M_eq_integral hx hxy, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hxy
  · exact (dens_continuousOn hx hxy).const_mul (g x) |>.intervalIntegrable
  · exact integrand_intervalIntegrable hx hxy hg
  · intro t ht
    apply mul_le_mul_of_nonneg_right (hg (left_mem_Icc.mpr hxy) ht ht.1)
    exact div_nonneg (Real.log_pos hz).le
      (mul_nonneg (by linarith [hx, ht.1]) (sq_nonneg (Real.log t)))

theorem finiteNodeMainRatioSum_le_integral
    {w z : ℝ} (g : ℝ → ℝ) (interior : List ℝ)
    (hw : 1 < w) (hwz : w ≤ z)
    (hnodes : (w :: interior ++ [z]).Pairwise (· ≤ ·))
    (hg : MonotoneOn g (Icc w z)) :
    finiteNodeMainRatioSum z g (w :: interior ++ [z]) ≤
      ∫ x in w..z, g x * (Real.log z / (x * (Real.log x) ^ 2)) := by
  change finiteNodeStieltjesSum (M z) g (w :: interior ++ [z]) ≤
    ∫ x in w..z, g x * dens z x
  have hz : 1 < z := hw.trans_le hwz
  induction interior generalizing w with
  | nil =>
      simpa [finiteNodeStieltjesSum] using
        local_mainRatio_le_integral hw hwz hz hg
  | cons x xs ih =>
      have hnodes' := hnodes
      change (w :: (x :: (xs ++ [z]))).Pairwise (· ≤ ·) at hnodes'
      rw [List.pairwise_cons] at hnodes'
      have hwx : w ≤ x := hnodes'.1 x (by simp)
      have htail : (x :: xs ++ [z]).Pairwise (· ≤ ·) := hnodes'.2
      have htail' := htail
      change (x :: (xs ++ [z])).Pairwise (· ≤ ·) at htail'
      rw [List.pairwise_cons] at htail'
      have hxz : x ≤ z := htail'.1 z (by simp)
      have hx : 1 < x := hw.trans_le hwx
      have hgwx : MonotoneOn g (Icc w x) := by
        intro a ha b hb hab
        exact hg ⟨ha.1, ha.2.trans hxz⟩ ⟨hb.1, hb.2.trans hxz⟩ hab
      have hgxz : MonotoneOn g (Icc x z) := by
        intro a ha b hb hab
        exact hg ⟨hwx.trans ha.1, ha.2⟩ ⟨hwx.trans hb.1, hb.2⟩ hab
      calc
        finiteNodeStieltjesSum (M z) g (w :: x :: xs ++ [z]) =
            g w * (M z w - M z x) +
              finiteNodeStieltjesSum (M z) g (x :: xs ++ [z]) := rfl
        _ ≤ (∫ t in w..x, g t * dens z t) +
              (∫ t in x..z, g t * dens z t) := by
          exact add_le_add (local_mainRatio_le_integral hw hwx hz hgwx)
            (ih hx hxz htail hgxz)
        _ = ∫ t in w..z, g t * dens z t :=
          intervalIntegral.integral_add_adjacent_intervals
            (integrand_intervalIntegrable hw hwx hgwx)
            (integrand_intervalIntegrable hx hxz hgxz)

end MathlibNt.SieveTheory.LinearSieve

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiMainTermNormalization
section

open MeasureTheory Set
open scoped Interval

namespace MathlibNt.SieveTheory.SuzukiMainTermNormalization

theorem hasDerivAt_log_div_log {D x : ℝ} (hx : x ≠ 0) (hlogx : Real.log x ≠ 0) :
    HasDerivAt (fun y : ℝ => Real.log D / Real.log y)
      (- Real.log D / (x * (Real.log x) ^ 2)) x := by
  convert ((hasDerivAt_const x (Real.log D)).div
    (Real.hasDerivAt_log hx) hlogx) using 1 <;> try rfl
  ring

theorem stieltjesMainTerm_changeOfVariables
    {D w z s σ : ℝ} {H : ℝ → ℝ}
    (hD : 1 < D) (hs : 0 < s) (hsσ : s ≤ σ)
    (hz : z = D ^ (1 / s)) (hw : w = D ^ (1 / σ))
    (hH : Continuous H) :
    (∫ x in w..z,
      H (Real.log D / Real.log x) *
        (Real.log z / (x * (Real.log x) ^ 2))) =
      (1 / s) * ∫ t in s..σ, H t := by
  have hσ : 0 < σ := hs.trans_le hsσ
  have hD0 : 0 < D := lt_trans (by norm_num) hD
  have hlogD : Real.log D ≠ 0 := ne_of_gt (Real.log_pos hD)
  have hzpos : 0 < z := by rw [hz]; positivity
  have hwpos : 0 < w := by rw [hw]; positivity
  have hlogz : Real.log z = Real.log D / s := by
    rw [hz, Real.log_rpow hD0]
    ring
  have hlogw : Real.log w = Real.log D / σ := by
    rw [hw, Real.log_rpow hD0]
    ring
  have hz1 : 1 < z := by
    rw [hz]
    exact Real.one_lt_rpow hD (by positivity)
  have hw1 : 1 < w := by
    rw [hw]
    exact Real.one_lt_rpow hD (by positivity)
  have hwz : w ≤ z := by
    rw [hw, hz]
    exact Real.rpow_le_rpow_of_exponent_le hD.le
      (one_div_le_one_div_of_le hs hsσ)
  let f : ℝ → ℝ := fun x => Real.log D / Real.log x
  let f' : ℝ → ℝ := fun x => - Real.log D / (x * (Real.log x) ^ 2)
  have hf : ∀ x ∈ [[w, z]], HasDerivAt f (f' x) x := by
    intro x hx
    have hxIcc : x ∈ Icc w z := by simpa [uIcc_of_le hwz] using hx
    have hx1 : 1 < x := hw1.trans_le hxIcc.1
    exact hasDerivAt_log_div_log (ne_of_gt (lt_trans (by norm_num) hx1))
      (ne_of_gt (Real.log_pos hx1))
  have hf' : ContinuousOn f' [[w, z]] := by
    intro x hx
    have hxIcc : x ∈ Icc w z := by simpa [uIcc_of_le hwz] using hx
    have hx1 : 1 < x := hw1.trans_le hxIcc.1
    have hx0 : x ≠ 0 := ne_of_gt (lt_trans (by norm_num) hx1)
    have hlogx : Real.log x ≠ 0 := ne_of_gt (Real.log_pos hx1)
    apply ContinuousAt.continuousWithinAt
    dsimp [f']
    exact continuousAt_const.div
      (continuousAt_id.mul ((Real.continuousAt_log hx0).pow 2))
      (mul_ne_zero hx0 (pow_ne_zero 2 hlogx))
  have hsubst := intervalIntegral.integral_comp_mul_deriv hf hf' hH
  have hfw : f w = σ := by
    dsimp [f]
    rw [hlogw]
    field_simp
  have hfz : f z = s := by
    dsimp [f]
    rw [hlogz]
    field_simp
  rw [hfw, hfz] at hsubst
  calc
    (∫ x in w..z,
        H (Real.log D / Real.log x) *
          (Real.log z / (x * (Real.log x) ^ 2))) =
        (-1 / s) * ∫ x in w..z, (H ∘ f) x * f' x := by
          rw [← intervalIntegral.integral_const_mul]
          apply intervalIntegral.integral_congr
          intro x hx
          dsimp [f, f']
          rw [hlogz]
          field_simp
    _ = (-1 / s) * ∫ t in σ..s, H t := by rw [hsubst]
    _ = (1 / s) * ∫ t in s..σ, H t := by
      rw [intervalIntegral.integral_symm]
      ring

end MathlibNt.SieveTheory.SuzukiMainTermNormalization

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiPowerCoordinates
section

open Set

namespace MathlibNt.SieveTheory.SuzukiPowerCoordinates

theorem log_upper_endpoint
    {D s z : ℝ} (hD : 1 < D) (_hs : 0 < s)
    (hz : z = D ^ (1 / s)) :
    Real.log z = Real.log D / s := by
  have hD0 : 0 < D := zero_lt_one.trans hD
  rw [hz, Real.log_rpow hD0]
  ring

theorem log_lower_endpoint
    {D σ w : ℝ} (hD : 1 < D) (_hσ : 0 < σ)
    (hw : w = D ^ (1 / σ)) :
    Real.log w = Real.log D / σ := by
  exact log_upper_endpoint hD _hσ hw

theorem endpoints_order
    {D s σ w z : ℝ} (hD : 1 < D) (hs : 0 < s) (hsσ : s ≤ σ)
    (hz : z = D ^ (1 / s)) (hw : w = D ^ (1 / σ)) :
    1 < w ∧ w ≤ z := by
  have hσ : 0 < σ := hs.trans_le hsσ
  constructor
  · rw [hw]
    exact Real.one_lt_rpow hD (by positivity)
  · rw [hw, hz]
    exact Real.rpow_le_rpow_of_exponent_le hD.le
      (one_div_le_one_div_of_le hs hsσ)

theorem log_div_log_mem_Icc
    {D s σ w z x : ℝ} (hD : 1 < D) (hs : 0 < s) (hsσ : s ≤ σ)
    (hz : z = D ^ (1 / s)) (hw : w = D ^ (1 / σ))
    (hx : x ∈ Set.Icc w z) :
    Real.log D / Real.log x ∈ Set.Icc s σ := by
  have hσ : 0 < σ := hs.trans_le hsσ
  have hord := endpoints_order hD hs hsσ hz hw
  have hx1 : 1 < x := hord.1.trans_le hx.1
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hlogw : Real.log w = Real.log D / σ :=
    log_lower_endpoint hD hσ hw
  have hlogz : Real.log z = Real.log D / s :=
    log_upper_endpoint hD hs hz
  have hlogwx : Real.log w ≤ Real.log x :=
    Real.strictMonoOn_log.monotoneOn
      (zero_lt_one.trans hord.1) (zero_lt_one.trans hx1) hx.1
  have hlogxz : Real.log x ≤ Real.log z :=
    Real.strictMonoOn_log.monotoneOn
      (zero_lt_one.trans hx1)
      (zero_lt_one.trans (lt_of_lt_of_le hord.1 hord.2)) hx.2
  constructor
  · rw [le_div_iff₀ hlogx]
    rw [hlogz] at hlogxz
    simpa [mul_comm] using (le_div_iff₀ hs).mp hlogxz
  · rw [div_le_iff₀ hlogx]
    rw [hlogw] at hlogwx
    simpa [mul_comm] using (div_le_iff₀ hσ).mp hlogwx

theorem coordinate_at_upper
    {D s z : ℝ} (hD : 1 < D) (hs : 0 < s)
    (hz : z = D ^ (1 / s)) :
    Real.log D / Real.log z = s := by
  rw [log_upper_endpoint hD hs hz]
  have hs0 : s ≠ 0 := ne_of_gt hs
  have hlogD0 : Real.log D ≠ 0 := ne_of_gt (Real.log_pos hD)
  field_simp

theorem coordinate_at_lower
    {D σ w : ℝ} (hD : 1 < D) (hσ : 0 < σ)
    (hw : w = D ^ (1 / σ)) :
    Real.log D / Real.log w = σ := by
  exact coordinate_at_upper hD hσ hw

end MathlibNt.SieveTheory.SuzukiPowerCoordinates

end

-- Source: MathlibNt.SieveTheory.Switching.SuzukiPrimeSums
section

open scoped ArithmeticFunction.Moebius
open scoped ArithmeticFunction.zeta

namespace MathlibNt.SieveTheory.SwitchingPrinciple

open Real Finset
open MeasureTheory intervalIntegral

open scoped Classical
open scoped Asymptotics

namespace Internal
end Internal

open Internal

set_option maxHeartbeats 6000000 in
def HasDimensionOneLocalProductBound (S : BoundingSieve) (K : ℝ) : Prop :=
  ∀ z₁ z₂ : ℝ, 2 ≤ z₁ → z₁ ≤ z₂ →
    ∏ p ∈ S.prodPrimes.primeFactors.filter
        (fun p : ℕ => z₁ ≤ (p : ℝ) ∧ (p : ℝ) < z₂),
        (1 - S.nu p)⁻¹ ≤
      Real.log z₂ / Real.log z₁ * (1 + K / Real.log z₁)

set_option maxHeartbeats 6000000 in
noncomputable def suzukiLocalRatio
    (S : BoundingSieve) (w z : ℝ) : ℝ :=
  ∏ p ∈ S.prodPrimes.primeFactors.filter
      (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z),
    (1 - S.nu p)⁻¹

set_option maxHeartbeats 6000000 in
theorem suzuki_supportedPrimes_real_eq_inter_Ico
    (S : BoundingSieve) {w z : ℝ} (_hw : 0 ≤ w) (_hz : 0 ≤ z) :
    S.prodPrimes.primeFactors.filter
        (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z) =
      S.prodPrimes.primeFactors ∩ Finset.Ico ⌈w⌉₊ ⌈z⌉₊ := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_Ico]
  rw [Nat.ceil_le, Nat.lt_ceil]

set_option maxHeartbeats 6000000 in
theorem suzuki_supportedPrimes_real_eq_ceil
    (S : BoundingSieve) {w z : ℝ} (hw : 0 ≤ w) (hz : 0 ≤ z) :
    S.prodPrimes.primeFactors.filter
        (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z) =
      S.prodPrimes.primeFactors.filter
        (fun p : ℕ => ⌈w⌉₊ ≤ p ∧ p < ⌈z⌉₊) := by
  rw [suzuki_supportedPrimes_real_eq_inter_Ico S hw hz]
  ext p
  simp

set_option maxHeartbeats 6000000 in
noncomputable def suzukiDimensionOneError
    (S : BoundingSieve) (w z : ℝ) : ℝ :=
  suzukiLocalRatio S w z - Real.log z / Real.log w

set_option maxHeartbeats 6000000 in
theorem suzukiDimensionOneError_le
    {S : BoundingSieve} {K w z : ℝ}
    (hlocal : HasDimensionOneLocalProductBound S K)
    (hw : 2 ≤ w) (hwz : w ≤ z) :
    suzukiDimensionOneError S w z ≤
      K / Real.log w * (Real.log z / Real.log w) := by
  have h := hlocal w z hw hwz
  unfold suzukiDimensionOneError suzukiLocalRatio
  calc
    (∏ p ∈ S.prodPrimes.primeFactors.filter
          (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z),
        (1 - S.nu p)⁻¹) - Real.log z / Real.log w ≤
      (Real.log z / Real.log w * (1 + K / Real.log w)) -
        Real.log z / Real.log w := sub_le_sub_right h _
    _ = K / Real.log w * (Real.log z / Real.log w) := by ring

set_option maxHeartbeats 6000000 in
noncomputable def suzukiLemmaEightSixPrimeSum
    (S : BoundingSieve) (D w z : ℝ) (H : ℝ → ℝ) : ℝ :=
  ∑ p ∈ S.prodPrimes.primeFactors.filter
      (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z),
    S.nu p *
      (∏ q ∈ S.prodPrimes.primeFactors.filter
        (fun q : ℕ => p ≤ q ∧ (q : ℝ) < z), (1 - S.nu q)⁻¹) *
      H (Real.log D / Real.log p)

set_option maxHeartbeats 6000000 in
noncomputable def suzukiSupportedBelow (S : BoundingSieve) (z : ℕ) : Finset ℕ :=
  S.prodPrimes.primeFactors.filter (fun q => q < z)

set_option maxHeartbeats 6000000 in
noncomputable def suzukiSuffixRatio (S : BoundingSieve) (z n : ℕ) : ℝ :=
  ∏ q ∈ (suzukiSupportedBelow S z).filter (fun q => n ≤ q), (1 - S.nu q)⁻¹

set_option maxHeartbeats 6000000 in
theorem suzukiLocalRatio_eq_suzukiSuffixRatio_ceil
    (S : BoundingSieve) {w z : ℝ} (hw : 0 ≤ w) (hz : 0 ≤ z) :
    suzukiLocalRatio S w z = suzukiSuffixRatio S ⌈z⌉₊ ⌈w⌉₊ := by
  unfold suzukiLocalRatio suzukiSuffixRatio suzukiSupportedBelow
  rw [suzuki_supportedPrimes_real_eq_ceil S hw hz]
  congr 1
  ext p
  simp [and_assoc, and_left_comm, and_comm]

set_option maxHeartbeats 6000000 in
theorem suzukiLocalRatio_nat_right
    (S : BoundingSieve) {w : ℝ} (z : ℕ) (hw : 0 ≤ w) :
    suzukiLocalRatio S w (z : ℝ) = suzukiSuffixRatio S z ⌈w⌉₊ := by
  simpa using suzukiLocalRatio_eq_suzukiSuffixRatio_ceil S hw
    (Nat.cast_nonneg z : (0 : ℝ) ≤ z)

set_option maxHeartbeats 6000000 in
noncomputable def suzukiPrimeSumNat
    (S : BoundingSieve) (w z : ℕ) (F : ℕ → ℝ) : ℝ :=
  ∑ p ∈ (suzukiSupportedBelow S z).filter (fun p => w ≤ p),
    S.nu p * suzukiSuffixRatio S z p * F p

set_option maxHeartbeats 6000000 in
noncomputable def suzukiSupportedPrimeNodes
    (S : BoundingSieve) (w z : ℝ) : List ℝ :=
  ((S.prodPrimes.primeFactors.filter
      (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z)).sort (· ≤ ·)).map
    (fun p : ℕ => (p : ℝ))

set_option maxHeartbeats 6000000 in
noncomputable def suzukiFiniteNodes
    (S : BoundingSieve) (w z : ℝ) : List ℝ :=
  w :: suzukiSupportedPrimeNodes S w z ++ [z]

set_option maxHeartbeats 6000000 in
noncomputable def suzukiFiniteNodeAtom
    (S : BoundingSieve) (z x y : ℝ) : ℝ :=
  suzukiLocalRatio S x z - suzukiLocalRatio S y z

set_option maxHeartbeats 6000000 in
noncomputable def suzukiFinitePrimeAtom
    (S : BoundingSieve) (z : ℝ) (p : ℕ) : ℝ :=
  S.nu p * suzukiLocalRatio S p z

set_option maxHeartbeats 6000000 in
theorem suzukiFiniteNodeAtom_eq_primeAtom
    (S : BoundingSieve) (z y : ℝ) (p : ℕ)
    (hp : p ∈ S.prodPrimes.primeFactors) (hpz : (p : ℝ) < z)
    (hpy : (p : ℝ) < y)
    (hgap : ∀ q ∈ S.prodPrimes.primeFactors,
      p < q → (q : ℝ) < y → False) :
    suzukiFiniteNodeAtom S z p y = suzukiFinitePrimeAtom S z p := by
  classical
  let tail := S.prodPrimes.primeFactors.filter
    (fun q : ℕ => y ≤ (q : ℝ) ∧ (q : ℝ) < z)
  have hfilter :
      S.prodPrimes.primeFactors.filter
          (fun q : ℕ => (p : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) < z) =
        insert p tail := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_insert, tail]
    constructor
    · rintro ⟨hq, hpq, hqz⟩
      by_cases hqp : q = p
      · exact Or.inl hqp
      · right
        refine ⟨hq, ?_, hqz⟩
        have hpqNat : p ≤ q := by exact_mod_cast hpq
        have hpq' : p < q := lt_of_le_of_ne hpqNat (Ne.symm hqp)
        by_contra hqy
        exact hgap q hq hpq' (lt_of_not_ge hqy)
    · rintro (rfl | ⟨hq, hyq, hqz⟩)
      · exact ⟨hp, le_rfl, hpz⟩
      · exact ⟨hq, hpy.le.trans hyq, hqz⟩
  have hpnot : p ∉ tail := by
    simp [tail, not_le.mpr hpy]
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpdiv : p ∣ S.prodPrimes := (Nat.mem_primeFactors.mp hp).2.1
  have hden : 1 - S.nu p ≠ 0 :=
    ne_of_gt (sub_pos.mpr (S.nu_lt_one_of_prime p hprime hpdiv))
  rw [suzukiFiniteNodeAtom, suzukiFinitePrimeAtom,
    suzukiLocalRatio, suzukiLocalRatio, hfilter,
    Finset.prod_insert hpnot]
  field_simp
  ring

set_option maxHeartbeats 6000000 in
@[simp] theorem suzukiLocalRatio_self
    (S : BoundingSieve) (z : ℝ) :
    suzukiLocalRatio S z z = 1 := by
  have hempty :
      S.prodPrimes.primeFactors.filter
        (fun p : ℕ => z ≤ (p : ℝ) ∧ (p : ℝ) < z) = ∅ := by
    ext p
    simp
  rw [suzukiLocalRatio, hempty]
  simp

set_option maxHeartbeats 6000000 in
theorem suzukiFiniteNodeAbel
    (S : BoundingSieve) (w z : ℝ) (g : ℝ → ℝ) :
    LinearSieve.finiteNodeAtomSum (fun x => suzukiLocalRatio S x z) g
        (suzukiFiniteNodes S w z) =
      suzukiLocalRatio S w z * g w - g z +
        LinearSieve.finiteNodeVariationSum (fun x => suzukiLocalRatio S x z) g
          (suzukiFiniteNodes S w z) := by
  rw [suzukiFiniteNodes, LinearSieve.finiteNodeAbel]
  simp only [suzukiLocalRatio_self, one_mul]

set_option maxHeartbeats 6000000 in
noncomputable def suzukiFiniteNodeAtomSum
    (S : BoundingSieve) (z : ℝ) (g : ℝ → ℝ) : List ℝ → ℝ
  | x :: y :: xs =>
      suzukiFiniteNodeAtom S z x y * g x +
        suzukiFiniteNodeAtomSum S z g (y :: xs)
  | _ => 0

set_option maxHeartbeats 6000000 in
lemma suzukiFiniteNodeAtomSum_eq
    (S : BoundingSieve) (z : ℝ) (g : ℝ → ℝ) (nodes : List ℝ) :
    suzukiFiniteNodeAtomSum S z g nodes =
      LinearSieve.finiteNodeAtomSum (fun x => suzukiLocalRatio S x z) g nodes := by
  induction nodes with
  | nil => rfl
  | cons x xs ih =>
      cases xs with
      | nil => rfl
      | cons y ys =>
          rw [suzukiFiniteNodeAtomSum, LinearSieve.finiteNodeAtomSum, suzukiFiniteNodeAtom,
            ih]

set_option maxHeartbeats 6000000 in
theorem suzukiFiniteNodeAbel_atoms
    (S : BoundingSieve) (w z : ℝ) (g : ℝ → ℝ) :
    suzukiFiniteNodeAtomSum S z g (suzukiFiniteNodes S w z) =
      suzukiLocalRatio S w z * g w - g z +
        LinearSieve.finiteNodeVariationSum (fun x => suzukiLocalRatio S x z) g
          (suzukiFiniteNodes S w z) := by
  rw [suzukiFiniteNodeAtomSum_eq]
  exact suzukiFiniteNodeAbel S w z g

set_option maxHeartbeats 6000000 in
private theorem suzukiFiniteNodeAtomSum_tail_eq_primeSum
    (S : BoundingSieve) (z : ℝ) (g : ℝ → ℝ) (x : ℕ)
    (hx : x ∈ S.prodPrimes.primeFactors) (hxz : (x : ℝ) < z) :
    ∀ s : Finset ℕ,
      s = S.prodPrimes.primeFactors.filter
        (fun q : ℕ => (x : ℝ) < (q : ℝ) ∧ (q : ℝ) < z) →
      suzukiFiniteNodeAtomSum S z g
          ((x : ℝ) :: (s.sort (· ≤ ·)).map (fun q : ℕ => (q : ℝ)) ++ [z]) =
        suzukiFinitePrimeAtom S z x * g x +
          ∑ q ∈ s, suzukiFinitePrimeAtom S z q * g q := by
  classical
  intro s
  revert x
  refine Finset.strongInductionOn s ?_
  intro s ih x hx hxz hs
  by_cases hne : s.Nonempty
  · let y : ℕ := s.min' hne
    have hy_mem : y ∈ s := Finset.min'_mem s hne
    have hy_data : y ∈ S.prodPrimes.primeFactors ∧
        (x : ℝ) < (y : ℝ) ∧ (y : ℝ) < z := by
      rw [hs] at hy_mem
      exact Finset.mem_filter.mp hy_mem
    have hxy_nat : x < y := by exact_mod_cast hy_data.2.1
    have hy_min : ∀ q ∈ s, y ≤ q := by
      intro q hq
      exact Finset.min'_le s q hq
    have hy_not : y ∉ s.erase y := by simp
    have hcons : Finset.cons y (s.erase y) hy_not = s := by
      ext q
      simp [hy_mem]
    have hsort : s.sort (· ≤ ·) = y :: (s.erase y).sort (· ≤ ·) := by
      calc
        s.sort (· ≤ ·) = (Finset.cons y (s.erase y) hy_not).sort (· ≤ ·) :=
          congrArg (fun t : Finset ℕ => t.sort (· ≤ ·)) hcons.symm
        _ = y :: (s.erase y).sort (· ≤ ·) :=
          Finset.sort_cons (· ≤ ·)
            (fun q hq => hy_min q (Finset.mem_of_mem_erase hq)) hy_not
    have hedge : suzukiFiniteNodeAtom S z x y = suzukiFinitePrimeAtom S z x := by
      apply suzukiFiniteNodeAtom_eq_primeAtom S z y x hx hxz hy_data.2.1
      intro q hq hxq hqy
      have hqs : q ∈ s := by
        rw [hs]
        exact Finset.mem_filter.mpr ⟨hq, by exact_mod_cast hxq, lt_trans (by exact_mod_cast hqy) hy_data.2.2⟩
      have hyq : y ≤ q := hy_min q hqs
      exact (not_lt_of_ge (by exact_mod_cast hyq : (y : ℝ) ≤ (q : ℝ))) hqy
    have herase : s.erase y = S.prodPrimes.primeFactors.filter
        (fun q : ℕ => (y : ℝ) < (q : ℝ) ∧ (q : ℝ) < z) := by
      ext q
      constructor
      · intro hq
        have hqs : q ∈ s := Finset.mem_of_mem_erase hq
        have hqne : q ≠ y := (Finset.mem_erase.mp hq).1
        have hyq : y < q := lt_of_le_of_ne (hy_min q hqs) (Ne.symm hqne)
        rw [hs] at hqs
        have hqd := Finset.mem_filter.mp hqs
        exact Finset.mem_filter.mpr ⟨hqd.1, by exact_mod_cast hyq, hqd.2.2⟩
      · intro hq
        have hqd := Finset.mem_filter.mp hq
        have hxy : (x : ℝ) < (y : ℝ) := hy_data.2.1
        have hqs : q ∈ s := by
          rw [hs]
          exact Finset.mem_filter.mpr ⟨hqd.1, lt_trans hxy hqd.2.1, hqd.2.2⟩
        exact Finset.mem_erase.mpr ⟨by
          intro hqy
          subst q
          exact (lt_irrefl (y : ℝ)) hqd.2.1, hqs⟩
    have herase_ssubset : s.erase y ⊂ s := Finset.erase_ssubset hy_mem
    have htail := ih (s.erase y) herase_ssubset y
      hy_data.1 hy_data.2.2 herase
    have htail' : suzukiFiniteNodeAtomSum S z g
          (↑y :: (((s.erase y).sort (· ≤ ·)).map
            (fun q : ℕ => (q : ℝ)) ++ [z])) =
        suzukiFinitePrimeAtom S z y * g y +
          ∑ q ∈ s.erase y, suzukiFinitePrimeAtom S z q * g q := by
      simpa only [List.cons_append] using htail
    rw [hsort]
    simp only [List.map_cons, List.cons_append]
    rw [suzukiFiniteNodeAtomSum, hedge, htail']
    congr 1
    rw [add_comm, Finset.sum_erase_add s
      (fun q => suzukiFinitePrimeAtom S z q * g q) hy_mem]
  · have hs_empty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hgap : ∀ q ∈ S.prodPrimes.primeFactors,
        x < q → (q : ℝ) < z → False := by
      intro q hq hxq hqz
      have hqs : q ∈ s := by
        rw [hs]
        exact Finset.mem_filter.mpr ⟨hq, by exact_mod_cast hxq, hqz⟩
      simp [hs_empty] at hqs
    have hedge := suzukiFiniteNodeAtom_eq_primeAtom S z z x hx hxz hxz hgap
    simp [hs_empty, suzukiFiniteNodeAtomSum, hedge]

set_option maxHeartbeats 6000000 in
theorem suzukiFiniteNodeAtomSum_eq_lemmaEightSixPrimeSum
    (S : BoundingSieve) (D w z : ℝ) (H : ℝ → ℝ) (_hwz : w ≤ z) :
    suzukiFiniteNodeAtomSum S z (fun x => H (Real.log D / Real.log x))
        (suzukiFiniteNodes S w z) =
      suzukiLemmaEightSixPrimeSum S D w z H := by
  classical
  let carrier : Finset ℕ := S.prodPrimes.primeFactors.filter
    (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z)
  let g : ℝ → ℝ := fun x => H (Real.log D / Real.log x)
  change suzukiFiniteNodeAtomSum S z g
      (w :: (carrier.sort (· ≤ ·)).map (fun p : ℕ => (p : ℝ)) ++ [z]) = _
  by_cases hne : carrier.Nonempty
  · let p : ℕ := carrier.min' hne
    have hp_mem : p ∈ carrier := Finset.min'_mem carrier hne
    have hp_data : p ∈ S.prodPrimes.primeFactors ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < z := by
      dsimp [carrier] at hp_mem
      exact Finset.mem_filter.mp hp_mem
    have hp_min : ∀ q ∈ carrier, p ≤ q := by
      intro q hq
      exact Finset.min'_le carrier q hq
    have hp_not : p ∉ carrier.erase p := by simp
    have hcons : Finset.cons p (carrier.erase p) hp_not = carrier := by
      ext q
      simp [hp_mem]
    have hsort : carrier.sort (· ≤ ·) = p :: (carrier.erase p).sort (· ≤ ·) := by
      calc
        carrier.sort (· ≤ ·) =
            (Finset.cons p (carrier.erase p) hp_not).sort (· ≤ ·) :=
          congrArg (fun t : Finset ℕ => t.sort (· ≤ ·)) hcons.symm
        _ = p :: (carrier.erase p).sort (· ≤ ·) :=
          Finset.sort_cons (· ≤ ·)
            (fun q hq => hp_min q (Finset.mem_of_mem_erase hq)) hp_not
    have hfilter :
        S.prodPrimes.primeFactors.filter
            (fun q : ℕ => w ≤ (q : ℝ) ∧ (q : ℝ) < z) =
          S.prodPrimes.primeFactors.filter
            (fun q : ℕ => (p : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) < z) := by
      ext q
      constructor
      · intro hq
        have hqc : q ∈ carrier := by simpa [carrier] using hq
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1,
          by exact_mod_cast hp_min q hqc, (Finset.mem_filter.mp hq).2.2⟩
      · intro hq
        have hqd := Finset.mem_filter.mp hq
        exact Finset.mem_filter.mpr ⟨hqd.1, hp_data.2.1.trans hqd.2.1, hqd.2.2⟩
    have hfirst : suzukiFiniteNodeAtom S z w p = 0 := by
      unfold suzukiFiniteNodeAtom suzukiLocalRatio
      rw [hfilter]
      ring
    have herase : carrier.erase p = S.prodPrimes.primeFactors.filter
        (fun q : ℕ => (p : ℝ) < (q : ℝ) ∧ (q : ℝ) < z) := by
      ext q
      constructor
      · intro hq
        have hqc : q ∈ carrier := Finset.mem_of_mem_erase hq
        have hqne : q ≠ p := (Finset.mem_erase.mp hq).1
        have hpq : p < q := lt_of_le_of_ne (hp_min q hqc) (Ne.symm hqne)
        have hqd : q ∈ S.prodPrimes.primeFactors ∧ w ≤ (q : ℝ) ∧ (q : ℝ) < z := by
          simpa [carrier] using hqc
        exact Finset.mem_filter.mpr ⟨hqd.1, by exact_mod_cast hpq, hqd.2.2⟩
      · intro hq
        have hqd := Finset.mem_filter.mp hq
        have hqc : q ∈ carrier := by
          dsimp [carrier]
          exact Finset.mem_filter.mpr ⟨hqd.1,
            hp_data.2.1.trans (le_of_lt hqd.2.1), hqd.2.2⟩
        exact Finset.mem_erase.mpr ⟨by
          intro hqp
          subst q
          exact (lt_irrefl (p : ℝ)) hqd.2.1, hqc⟩
    have htail := suzukiFiniteNodeAtomSum_tail_eq_primeSum S z g p
      hp_data.1 hp_data.2.2 (carrier.erase p) herase
    rw [hsort]
    simp only [List.map_cons, List.cons_append]
    rw [suzukiFiniteNodeAtomSum, hfirst, zero_mul, zero_add]
    have htail' : suzukiFiniteNodeAtomSum S z g
          (↑p :: (((carrier.erase p).sort (· ≤ ·)).map
            (fun q : ℕ => (q : ℝ)) ++ [z])) =
        suzukiFinitePrimeAtom S z p * g p +
          ∑ q ∈ carrier.erase p, suzukiFinitePrimeAtom S z q * g q := by
      simpa only [List.cons_append] using htail
    rw [htail']
    rw [add_comm, Finset.sum_erase_add carrier
      (fun q => suzukiFinitePrimeAtom S z q * g q) hp_mem]
    unfold suzukiFinitePrimeAtom suzukiLocalRatio
    unfold suzukiLemmaEightSixPrimeSum
    simp [carrier, g, Nat.cast_le, mul_assoc]
  · have hc_empty : carrier = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hw_filter : S.prodPrimes.primeFactors.filter
        (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z) = ∅ := by
      simpa [carrier] using hc_empty
    have hz_filter : S.prodPrimes.primeFactors.filter
        (fun p : ℕ => z ≤ (p : ℝ) ∧ (p : ℝ) < z) = ∅ := by
      ext p
      simp
    have hedge : suzukiFiniteNodeAtom S z w z = 0 := by
      unfold suzukiFiniteNodeAtom suzukiLocalRatio
      rw [hw_filter, hz_filter]
      simp
    simp [hc_empty, carrier, suzukiFiniteNodeAtomSum, hedge, suzukiLemmaEightSixPrimeSum]

set_option maxHeartbeats 6000000 in
theorem transformedH_monotoneOn
    {D w z s σ : ℝ} {H : ℝ → ℝ}
    (hD : 1 < D) (hw : 1 < w) (_hwz : w ≤ z)
    (hcoord : ∀ x ∈ Set.Icc w z, Real.log D / Real.log x ∈ Set.Icc s σ)
    (hH : ∀ t ∈ Set.Icc s σ, 0 ≤ H t)
    (hHt : AntitoneOn (fun t => H t * t) (Set.Icc s σ)) :
    MonotoneOn (fun x => H (Real.log D / Real.log x)) (Set.Icc w z) := by
  intro x hx y hy hxy
  have hx1 : 1 < x := lt_of_lt_of_le hw hx.1
  have hy1 : 1 < y := lt_of_lt_of_le hx1 hxy
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hlogy : 0 < Real.log y := Real.log_pos hy1
  have hlogxy : Real.log x ≤ Real.log y :=
    Real.strictMonoOn_log.monotoneOn (by exact hx1.trans' zero_lt_one)
      (by exact hy1.trans' zero_lt_one) hxy
  let tx := Real.log D / Real.log x
  let ty := Real.log D / Real.log y
  have htx : tx ∈ Set.Icc s σ := hcoord x hx
  have hty : ty ∈ Set.Icc s σ := hcoord y hy
  have htypos : 0 < ty := div_pos hlogD hlogy
  have htyle : ty ≤ tx := by
    dsimp [tx, ty]
    apply (div_le_div_iff₀ hlogy hlogx).2
    nlinarith
  have hprod : H tx * tx ≤ H ty * ty := hHt hty htx htyle
  have hHx : 0 ≤ H tx := hH tx htx
  have haux : H tx * ty ≤ H tx * tx := mul_le_mul_of_nonneg_left htyle hHx
  have := le_trans haux hprod
  nlinarith

set_option maxHeartbeats 6000000 in
theorem suzukiSupportedPrimeNodes_pairwise
    (S : BoundingSieve) (w z : ℝ) :
    (suzukiSupportedPrimeNodes S w z).Pairwise (· ≤ ·) := by
  classical
  rw [suzukiSupportedPrimeNodes, List.pairwise_map]
  apply (Multiset.pairwise_sort _ (· ≤ ·)).imp
  intro a b hab
  exact_mod_cast hab

set_option maxHeartbeats 6000000 in
theorem mem_suzukiSupportedPrimeNodes
    {S : BoundingSieve} {w z x : ℝ}
    (hx : x ∈ suzukiSupportedPrimeNodes S w z) : w ≤ x ∧ x < z := by
  classical
  rw [suzukiSupportedPrimeNodes, List.mem_map] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  rw [Finset.mem_sort, Finset.mem_filter] at hp
  exact hp.2

set_option maxHeartbeats 6000000 in
theorem suzukiFiniteNodes_pairwise
    (S : BoundingSieve) {w z : ℝ} (hwz : w ≤ z) :
    (suzukiFiniteNodes S w z).Pairwise (· ≤ ·) := by
  classical
  unfold suzukiFiniteNodes
  apply List.pairwise_cons.mpr
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases (List.mem_append.mp hx) with hx | hx
    · exact (mem_suzukiSupportedPrimeNodes hx).1
    · have : x = z := by simpa using hx
      subst x
      exact hwz
  apply List.pairwise_append.mpr
  refine ⟨suzukiSupportedPrimeNodes_pairwise S w z, ?_, ?_⟩
  · simp
  · intro x hx y hy
    simp only [List.mem_singleton] at hy
    subst y
    exact (mem_suzukiSupportedPrimeNodes hx).2.le

set_option maxHeartbeats 6000000 in
theorem mem_suzukiFiniteNodes_Icc
    {S : BoundingSieve} {w z x : ℝ} (hwz : w ≤ z)
    (hx : x ∈ suzukiFiniteNodes S w z) : x ∈ Set.Icc w z := by
  unfold suzukiFiniteNodes at hx
  simp only [List.mem_cons, List.mem_append] at hx
  rcases hx with hxpre | hxz
  · rcases hxpre with rfl | hx
    · exact ⟨le_rfl, hwz⟩
    · exact ⟨(mem_suzukiSupportedPrimeNodes hx).1,
        (mem_suzukiSupportedPrimeNodes hx).2.le⟩
  · have : x = z := by simpa using hxz
    subst x
    exact ⟨hwz, le_rfl⟩

set_option maxHeartbeats 6000000 in
theorem pairwise_imp_of_mem {α : Type*} {R T : α → α → Prop} {l : List α}
    (hR : l.Pairwise R)
    (hT : ∀ x ∈ l, ∀ y ∈ l, R x y → T x y) : l.Pairwise T := by
  induction l with
  | nil => simp
  | cons a l ih =>
      rw [List.pairwise_cons] at hR ⊢
      refine ⟨?_, ih hR.2 ?_⟩
      · intro b hb
        exact hT a (by simp) b (by simp [hb]) (hR.1 b hb)
      · intro x hx y hy hxy
        exact hT x (by simp [hx]) y (by simp [hy]) hxy

set_option maxHeartbeats 6000000 in
@[simp] theorem suzukiDimensionOneError_self
    (S : BoundingSieve) {z : ℝ} (hz : Real.log z ≠ 0) :
    suzukiDimensionOneError S z z = 0 := by
  simp [suzukiDimensionOneError, suzukiLocalRatio_self, hz]

set_option maxHeartbeats 6000000 in
theorem suzukiFiniteNodeAbel_mainRatio_errorVariation
    (S : BoundingSieve) (w z : ℝ) (g : ℝ → ℝ) :
    LinearSieve.finiteNodeAtomSum (fun x => suzukiLocalRatio S x z) g
        (suzukiFiniteNodes S w z) =
      LinearSieve.finiteNodeMainRatioSum z g (suzukiFiniteNodes S w z) +
        (suzukiDimensionOneError S w z * g w -
          suzukiDimensionOneError S z z * g z +
          LinearSieve.finiteNodeVariationSum
            (fun x => suzukiDimensionOneError S x z) g
            (suzukiFiniteNodes S w z)) := by
  unfold suzukiFiniteNodes
  apply LinearSieve.finiteNodeAbel_mainRatio_errorVariation
  intro x
  simp only [suzukiDimensionOneError, LinearSieve.finiteNodeLogRatio]
  ring

set_option maxHeartbeats 6000000 in
theorem suzukiLemmaEightSixPrimeSum_mainErrorSplit
    (S : BoundingSieve) (D w z : ℝ) (H : ℝ → ℝ)
    (hwz : w ≤ z) (hz : Real.log z ≠ 0) :
    suzukiLemmaEightSixPrimeSum S D w z H =
      LinearSieve.finiteNodeMainRatioSum z
        (fun x => H (Real.log D / Real.log x)) (suzukiFiniteNodes S w z) +
      (suzukiDimensionOneError S w z * H (Real.log D / Real.log w) +
        LinearSieve.finiteNodeVariationSum
          (fun x => suzukiDimensionOneError S x z)
          (fun x => H (Real.log D / Real.log x))
          (suzukiFiniteNodes S w z)) := by
  rw [← suzukiFiniteNodeAtomSum_eq_lemmaEightSixPrimeSum S D w z H hwz,
    suzukiFiniteNodeAtomSum_eq,
    suzukiFiniteNodeAbel_mainRatio_errorVariation,
    suzukiDimensionOneError_self S hz, zero_mul, sub_zero]

set_option maxHeartbeats 6000000 in
noncomputable def suzukiFiniteErrorVariation
    (S : BoundingSieve) (D w z : ℝ) (H : ℝ → ℝ) : ℝ :=
  let E := fun x => suzukiDimensionOneError S x z
  let g := fun x => H (Real.log D / Real.log x)
  E w * g w + LinearSieve.finiteNodeVariationSum E g (suzukiFiniteNodes S w z)

set_option maxHeartbeats 6000000 in
theorem suzukiFiniteErrorVariation_le
    {S : BoundingSieve} {D w z s σ K : ℝ} {H : ℝ → ℝ}
    (hD : 1 < D) (hw2 : 2 ≤ w) (hwz : w ≤ z)
    (hs : 0 < s) (hsσ : s ≤ σ)
    (hz : z = D ^ (1 / s)) (hw : w = D ^ (1 / σ))
    (hH0 : ∀ t ∈ Set.Icc s σ, 0 ≤ H t)
    (hHt : AntitoneOn (fun t => H t * t) (Set.Icc s σ))
    (hK : 0 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K) :
    suzukiFiniteErrorVariation S D w z H ≤ 2 * K * H s / Real.log w := by
  let t : ℝ → ℝ := fun x => Real.log D / Real.log x
  let g : ℝ → ℝ := fun x => H (t x)
  let E : ℝ → ℝ := fun x => suzukiDimensionOneError S x z
  have hσ : 0 < σ := hs.trans_le hsσ
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hw1 : 1 < w := lt_of_lt_of_le (by norm_num) hw2
  have hz1 : 1 < z := hw1.trans_le hwz
  have hlogw : 0 < Real.log w := Real.log_pos hw1
  have hlogz : 0 < Real.log z := Real.log_pos hz1
  have hend : t w = σ ∧ t z = s := ⟨
    SuzukiPowerCoordinates.coordinate_at_lower hD (hs.trans_le hsσ) hw,
    SuzukiPowerCoordinates.coordinate_at_upper hD hs hz⟩
  have htw : t w = σ := hend.1
  have htz : t z = s := hend.2
  have hcoord : ∀ x ∈ Set.Icc w z, t x ∈ Set.Icc s σ := by
    intro x hx
    exact SuzukiPowerCoordinates.log_div_log_mem_Icc hD hs hsσ hz hw hx
  have hnodes : ∀ x ∈ suzukiFiniteNodes S w z, x ∈ Set.Icc w z := by
    intro x hx
    exact mem_suzukiFiniteNodes_Icc hwz hx
  have hpair : (suzukiFiniteNodes S w z).Pairwise (· ≤ ·) :=
    suzukiFiniteNodes_pairwise S hwz
  let C : ℝ := K / (s * Real.log D)
  let B : ℝ → ℝ := fun x => C * (t x)^2
  have hC0 : 0 ≤ C := div_nonneg hK (mul_nonneg hs.le hlogD.le)
  have hlogz_formula : Real.log z = Real.log D / s := by
    have hD0 : 0 < D := lt_trans (by norm_num) hD
    rw [hz, Real.log_rpow hD0]
    ring
  have hEmono : (suzukiFiniteNodes S w z).Pairwise
      (fun x y => E y * (g y - g x) ≤ B y * (g y - g x)) := by
    apply pairwise_imp_of_mem hpair
    intro x hx y hy hxy
    have hxi := hnodes x hx
    have hyi := hnodes y hy
    have hy1 : 1 < y := hw1.trans_le hyi.1
    have hinc : 0 ≤ g y - g x :=
      sub_nonneg.mpr
        (transformedH_monotoneOn hD hw1 hwz hcoord hH0 hHt hxi hyi hxy)
    have hy2 : 2 ≤ y := hw2.trans hyi.1
    have hEraw := suzukiDimensionOneError_le hlocal hy2 hyi.2
    have hE : E y ≤ B y := by
      dsimp [E, B, C, t]
      calc
        suzukiDimensionOneError S y z ≤ K / Real.log y * (Real.log z / Real.log y) := hEraw
        _ = K / (s * Real.log D) * (Real.log D / Real.log y)^2 := by
          rw [hlogz_formula]
          field_simp
    exact mul_le_mul_of_nonneg_right hE hinc
  have hvarmono := LinearSieve.finiteNodeVariationSum_mono_of_pairwise E B g
    (suzukiFiniteNodes S w z) hEmono
  have hquadEdge : (suzukiFiniteNodes S w z).Pairwise
      (fun x y => ((t x)^2 - (t y)^2) * g x ≤
        (2 * (s * H s)) * (t x - t y)) := by
    apply pairwise_imp_of_mem hpair
    intro x hx y hy hxy
    have hxi := hnodes x hx
    have hyi := hnodes y hy
    have htxi := hcoord x hxi
    have htyi := hcoord y hyi
    have hx1 : 1 < x := hw1.trans_le hxi.1
    have hy1 : 1 < y := hw1.trans_le hyi.1
    have hx0 : 0 < x := lt_trans zero_lt_one hx1
    have hy0 : 0 < y := lt_trans zero_lt_one hy1
    have hlogxy : Real.log x ≤ Real.log y :=
      Real.strictMonoOn_log.monotoneOn hx0 hy0 hxy
    have htytx : t y ≤ t x := by
      dsimp [t]
      apply (div_le_div_iff₀ (Real.log_pos hy1) (Real.log_pos hx1)).2
      nlinarith
    have htx0 : 0 ≤ t x := hs.le.trans htxi.1
    have hdiff0 : 0 ≤ t x - t y := sub_nonneg.mpr htytx
    have hHx0 : 0 ≤ H (t x) := hH0 _ htxi
    have hprod_xs : t x * H (t x) ≤ s * H s := by
      have hp := hHt (show s ∈ Set.Icc s σ from ⟨le_rfl, hsσ⟩) htxi htxi.1
      nlinarith
    have hsum : (t x + t y) * H (t x) ≤ 2 * (s * H s) := by
      have hsum0 : t x + t y ≤ 2 * t x := by linarith
      have hh := mul_le_mul_of_nonneg_right hsum0 hHx0
      nlinarith
    calc
      ((t x)^2 - (t y)^2) * g x =
          (t x - t y) * ((t x + t y) * H (t x)) := by
        dsimp [g]
        ring
      _ ≤ (t x - t y) * (2 * (s * H s)) :=
        mul_le_mul_of_nonneg_left hsum hdiff0
      _ = (2 * (s * H s)) * (t x - t y) := by ring
  have hatom := LinearSieve.finiteNodeAtomSum_le_telescope (fun x => (t x)^2) g t
    (2 * (s * H s)) w z (suzukiSupportedPrimeNodes S w z) hquadEdge
  rw [htw, htz] at hatom
  have hquad : σ^2 * H σ + LinearSieve.finiteNodeVariationSum (fun x => (t x)^2) g
      (suzukiFiniteNodes S w z) ≤ 2 * s * σ * H s := by
    have habel := LinearSieve.finiteNodeAbel (fun x => (t x)^2) g w z
      (suzukiSupportedPrimeNodes S w z)
    change LinearSieve.finiteNodeAtomSum (fun x => (t x)^2) g (suzukiFiniteNodes S w z) =
      (t w)^2 * g w - (t z)^2 * g z +
        LinearSieve.finiteNodeVariationSum (fun x => (t x)^2) g
          (suzukiFiniteNodes S w z) at habel
    simp only [htw, htz] at habel
    have hgw : g w = H σ := by dsimp [g]; rw [htw]
    have hgz : g z = H s := by dsimp [g]; rw [htz]
    rw [hgw, hgz] at habel
    calc
      σ^2 * H σ + LinearSieve.finiteNodeVariationSum (fun x => (t x)^2) g
          (suzukiFiniteNodes S w z) =
          LinearSieve.finiteNodeAtomSum (fun x => (t x)^2) g (suzukiFiniteNodes S w z) +
            s^2 * H s := by
          rw [habel]
          ring
      _ ≤ (2 * (s * H s)) * (σ - s) + s^2 * H s := by
        simpa [suzukiFiniteNodes] using add_le_add_right hatom (s^2 * H s)
      _ ≤ 2 * s * σ * H s := by
        have hHs0 : 0 ≤ H s := hH0 s ⟨le_rfl, hsσ⟩
        nlinarith [mul_nonneg hs.le hHs0]
  have hHs0 : 0 ≤ H s := hH0 s ⟨le_rfl, hsσ⟩
  have hHw0 : 0 ≤ g w := by
    dsimp [g]
    rw [htw]
    exact hH0 σ ⟨hsσ, le_rfl⟩
  have hEw_raw := suzukiDimensionOneError_le hlocal hw2 hwz
  have hEw : E w ≤ B w := by
    dsimp [E, B, C, t]
    calc
      suzukiDimensionOneError S w z ≤ K / Real.log w * (Real.log z / Real.log w) := hEw_raw
      _ = K / (s * Real.log D) * (Real.log D / Real.log w)^2 := by
        rw [hlogz_formula]
        field_simp
  have hboundary : E w * g w ≤ B w * g w :=
    mul_le_mul_of_nonneg_right hEw hHw0
  unfold suzukiFiniteErrorVariation
  dsimp only
  change E w * g w + LinearSieve.finiteNodeVariationSum E g (suzukiFiniteNodes S w z) ≤ _
  calc
    E w * g w + LinearSieve.finiteNodeVariationSum E g (suzukiFiniteNodes S w z) ≤
        B w * g w + LinearSieve.finiteNodeVariationSum B g (suzukiFiniteNodes S w z) := by
      exact add_le_add hboundary hvarmono
    _ = C * (σ^2 * H σ + LinearSieve.finiteNodeVariationSum (fun x => (t x)^2) g
          (suzukiFiniteNodes S w z)) := by
      dsimp [B, g]
      rw [htw]
      have hscale := LinearSieve.finiteNodeVariationSum_smul_left C (fun x => (t x)^2) g
        (suzukiFiniteNodes S w z)
      rw [hscale]
      ring
    _ ≤ C * (2 * s * σ * H s) := mul_le_mul_of_nonneg_left hquad hC0
    _ = 2 * K * H s / Real.log w := by
      have hlogw_formula : Real.log w = Real.log D / σ := by
        have hD0 : 0 < D := lt_trans (by norm_num) hD
        rw [hw, Real.log_rpow hD0]
        ring
      dsimp [C]
      rw [hlogw_formula]
      field_simp

set_option maxHeartbeats 6000000 in
theorem suzukiLemmaEightSixDimensionOne
    {S : BoundingSieve} {D w z s σ K : ℝ} {H : ℝ → ℝ}
    (hD : 1 < D) (hw2 : 2 ≤ w)
    (hs : 0 < s) (hsσ : s ≤ σ)
    (hz : z = D ^ (1 / s)) (hw : w = D ^ (1 / σ))
    (hHcont : Continuous H)
    (hH0 : ∀ t ∈ Set.Icc s σ, 0 ≤ H t)
    (hHt : AntitoneOn (fun t => H t * t) (Set.Icc s σ))
    (hK : 0 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K) :
    suzukiLemmaEightSixPrimeSum S D w z H ≤
      (1 / s) * (∫ t in s..σ, H t) + 2 * K * H s / Real.log w := by
  have hord := SuzukiPowerCoordinates.endpoints_order hD hs hsσ hz hw
  have hw1 : 1 < w := hord.1
  have hwz : w ≤ z := hord.2
  have hz1 : 1 < z := hw1.trans_le hwz
  have hlogz : Real.log z ≠ 0 := ne_of_gt (Real.log_pos hz1)
  have hcoord : ∀ x ∈ Set.Icc w z,
      Real.log D / Real.log x ∈ Set.Icc s σ := by
    intro x hx
    exact SuzukiPowerCoordinates.log_div_log_mem_Icc hD hs hsσ hz hw hx
  let g : ℝ → ℝ := fun x => H (Real.log D / Real.log x)
  have hg : MonotoneOn g (Set.Icc w z) := by
    exact transformedH_monotoneOn hD hw1 hwz hcoord hH0 hHt
  have hmain0 := LinearSieve.finiteNodeMainRatioSum_le_integral g
    (suzukiSupportedPrimeNodes S w z) hw1 hwz
    (suzukiFiniteNodes_pairwise S hwz) hg
  have hmain : LinearSieve.finiteNodeMainRatioSum z g
      (suzukiFiniteNodes S w z) ≤
      ∫ x in w..z, g x * (Real.log z / (x * (Real.log x) ^ 2)) := by
    simpa only [suzukiFiniteNodes] using hmain0
  have hmainNorm :=
    SuzukiMainTermNormalization.stieltjesMainTerm_changeOfVariables
      (D := D) (w := w) (z := z) (s := s) (σ := σ) (H := H)
      hD hs hsσ hz hw hHcont
  have herr := suzukiFiniteErrorVariation_le
    (S := S) (D := D) (w := w) (z := z) (s := s) (σ := σ) (K := K) (H := H)
    hD hw2 hwz hs hsσ hz hw hH0 hHt hK hlocal
  have hsplit := suzukiLemmaEightSixPrimeSum_mainErrorSplit S D w z H hwz hlogz
  change suzukiLemmaEightSixPrimeSum S D w z H =
      LinearSieve.finiteNodeMainRatioSum z g (suzukiFiniteNodes S w z) +
        suzukiFiniteErrorVariation S D w z H at hsplit
  calc
    suzukiLemmaEightSixPrimeSum S D w z H =
        LinearSieve.finiteNodeMainRatioSum z g (suzukiFiniteNodes S w z) +
          suzukiFiniteErrorVariation S D w z H := hsplit
    _ ≤ (∫ x in w..z, g x *
          (Real.log z / (x * (Real.log x) ^ 2))) +
          2 * K * H s / Real.log w := add_le_add hmain herr
    _ = (1 / s) * (∫ t in s..σ, H t) + 2 * K * H s / Real.log w := by
      have hn : (∫ x in w..z, g x *
          (Real.log z / (x * (Real.log x) ^ 2))) =
          (1 / s) * ∫ t in s..σ, H t := by
        simpa only [g] using hmainNorm
      exact congrArg (fun r : ℝ => r + 2 * K * H s / Real.log w) hn

end MathlibNt.SieveTheory.SwitchingPrinciple

end

-- Source: MathlibNt.SieveTheory.LinearSieve.FiniteWeights
section

namespace MathlibNt.SieveTheory.LinearSieve

open Real BoundingSieve

open scoped Classical

def HasUpperLevelSupport (P D : ℕ) (muPlus : ℕ → ℝ) : Prop :=
  ∀ d : ℕ, d ∣ P → ¬d < D → muPlus d = 0

def IsUpperMoebiusOn (P : ℕ) (muPlus : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, n ∣ P →
    (if n = 1 then 1 else 0) ≤ ∑ d ∈ n.divisors, muPlus d

theorem siftedSum_le_sum_of_upperMoebiusOn {S : BoundingSieve}
    (muPlus : ℕ → ℝ) (hmu : IsUpperMoebiusOn S.prodPrimes muPlus) :
    S.siftedSum ≤
      ∑ d ∈ S.prodPrimes.divisors, muPlus d * S.multSum d := by
  calc
    S.siftedSum ≤ ∑ n ∈ S.support, S.weights n *
        ∑ d ∈ (Nat.gcd S.prodPrimes n).divisors, muPlus d := by
      rw [S.siftedSum_eq_sum_support_mul_ite]
      gcongr with n
      exact hmu (Nat.gcd S.prodPrimes n) (Nat.gcd_dvd_left _ _)
    _ = ∑ n ∈ S.support, ∑ d ∈ S.prodPrimes.divisors,
        if d ∣ n then S.weights n * muPlus d else 0 := by
      simp_rw [Finset.mul_sum, ← Finset.sum_filter]
      congr with n
      congr
      · rw [← Nat.divisors_filter_dvd_of_dvd S.prodPrimes_ne_zero
          (Nat.gcd_dvd_left _ _)]
        ext x
        simp +contextual [Nat.dvd_gcd_iff]
    _ = ∑ d ∈ S.prodPrimes.divisors, muPlus d * S.multSum d := by
      rw [Finset.sum_comm]
      simp_rw [BoundingSieve.multSum, ← Finset.sum_filter, Finset.mul_sum, mul_comm]

def upperErrSum (S : BoundingSieve) (D : ℕ) (muPlus : ℕ → ℝ) : ℝ :=
  ∑ d ∈ S.prodPrimes.divisors with d < D, |muPlus d| * |S.rem d|

theorem errSum_eq_upperErrSum {S : BoundingSieve} {D : ℕ} {muPlus : ℕ → ℝ}
    (hsupp : HasUpperLevelSupport S.prodPrimes D muPlus) :
    S.errSum muPlus = upperErrSum S D muPlus := by
  rw [BoundingSieve.errSum, upperErrSum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases hD : d < D
  · simp [hD]
  · have hzero : muPlus d = 0 :=
      hsupp d (Nat.mem_divisors.mp hd).1 hD
    simp [hD, hzero]

theorem siftedSum_le_mainSum_add_upperErrSum_of_upperMoebiusOn
  {S : BoundingSieve} (D : ℕ) (muPlus : ℕ → ℝ)
  (hmu : IsUpperMoebiusOn S.prodPrimes muPlus)
  (hsupp : HasUpperLevelSupport S.prodPrimes D muPlus) :
  S.siftedSum ≤
    S.totalMass * S.mainSum muPlus + upperErrSum S D muPlus := by
  calc
  S.siftedSum ≤
      ∑ d ∈ S.prodPrimes.divisors, muPlus d * S.multSum d :=
    siftedSum_le_sum_of_upperMoebiusOn muPlus hmu
  _ = S.totalMass * S.mainSum muPlus +
      ∑ d ∈ S.prodPrimes.divisors, muPlus d * S.rem d := by
    rw [BoundingSieve.mainSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr with d
    rw [BoundingSieve.rem]
    ring
  _ ≤ S.totalMass * S.mainSum muPlus + S.errSum muPlus := by
    rw [BoundingSieve.errSum]
    gcongr _ + ∑ d ∈ _, ?_ with d
    rw [← abs_mul]
    exact le_abs_self (muPlus d * S.rem d)
  _ = S.totalMass * S.mainSum muPlus + upperErrSum S D muPlus := by
    rw [errSum_eq_upperErrSum hsupp]

def IsLowerMoebiusOn (P : ℕ) (muMinus : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, n ∣ P →
    ∑ d ∈ n.divisors, muMinus d ≤ if n = 1 then 1 else 0

theorem sum_of_lowerMoebiusOn_le_siftedSum {S : BoundingSieve}
    (muMinus : ℕ → ℝ) (hmu : IsLowerMoebiusOn S.prodPrimes muMinus) :
    ∑ d ∈ S.prodPrimes.divisors, muMinus d * S.multSum d ≤ S.siftedSum := by
  calc
    ∑ d ∈ S.prodPrimes.divisors, muMinus d * S.multSum d =
        ∑ n ∈ S.support, ∑ d ∈ S.prodPrimes.divisors,
          if d ∣ n then S.weights n * muMinus d else 0 := by
      symm
      rw [Finset.sum_comm]
      simp_rw [BoundingSieve.multSum, ← Finset.sum_filter, Finset.mul_sum, mul_comm]
    _ = ∑ n ∈ S.support, S.weights n *
        ∑ d ∈ (Nat.gcd S.prodPrimes n).divisors, muMinus d := by
      symm
      simp_rw [Finset.mul_sum, ← Finset.sum_filter]
      congr with n
      congr
      · rw [← Nat.divisors_filter_dvd_of_dvd S.prodPrimes_ne_zero
          (Nat.gcd_dvd_left _ _)]
        ext x
        simp +contextual [Nat.dvd_gcd_iff]
    _ ≤ S.siftedSum := by
      rw [S.siftedSum_eq_sum_support_mul_ite]
      gcongr with n
      exact hmu (Nat.gcd S.prodPrimes n) (Nat.gcd_dvd_left _ _)

def lowerErrSum (S : BoundingSieve) (D : ℕ) (muMinus : ℕ → ℝ) : ℝ :=
  ∑ d ∈ S.prodPrimes.divisors with d < D, |muMinus d| * |S.rem d|

def HasLowerLevelSupport (P D : ℕ) (muMinus : ℕ → ℝ) : Prop :=
  ∀ d : ℕ, d ∣ P → ¬ d < D → muMinus d = 0

theorem errSum_eq_lowerErrSum {S : BoundingSieve} {D : ℕ} {muMinus : ℕ → ℝ}
    (hsupp : HasLowerLevelSupport S.prodPrimes D muMinus) :
    S.errSum muMinus = lowerErrSum S D muMinus := by
  rw [BoundingSieve.errSum, lowerErrSum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases hD : d < D
  · simp [hD]
  · have hzero : muMinus d = 0 :=
      hsupp d (Nat.mem_divisors.mp hd).1 hD
    simp [hD, hzero]

theorem mainSum_sub_lowerErrSum_le_siftedSum {S : BoundingSieve}
    (D : ℕ) (muMinus : ℕ → ℝ)
    (hmu : IsLowerMoebiusOn S.prodPrimes muMinus)
    (hsupp : HasLowerLevelSupport S.prodPrimes D muMinus) :
    S.totalMass * S.mainSum muMinus - lowerErrSum S D muMinus ≤ S.siftedSum := by
  rw [← errSum_eq_lowerErrSum hsupp]
  have hrem : -S.errSum muMinus ≤
      ∑ d ∈ S.prodPrimes.divisors, muMinus d * S.rem d := by
    rw [BoundingSieve.errSum, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro d hd
    rw [← abs_mul]
    exact neg_abs_le _
  calc
    S.totalMass * S.mainSum muMinus - S.errSum muMinus ≤
        S.totalMass * S.mainSum muMinus +
          ∑ d ∈ S.prodPrimes.divisors, muMinus d * S.rem d := by
      linarith
    _ = ∑ d ∈ S.prodPrimes.divisors, muMinus d * S.multSum d := by
      rw [BoundingSieve.mainSum, Finset.mul_sum, ← Finset.sum_add_distrib]
      congr with d
      rw [BoundingSieve.rem]
      ring
    _ ≤ S.siftedSum := sum_of_lowerMoebiusOn_le_siftedSum muMinus hmu

def LowerRosserAdmissibleSet (D : ℕ) (s : Finset ℕ) : Prop :=
  ∀ p ∈ s, Even ((s.filter (fun q => p ≤ q)).card) →
    (s.filter (fun q => p ≤ q)).prod id * p ^ 2 < D

def LowerRosserAdmissible (D d : ℕ) : Prop :=
  LowerRosserAdmissibleSet D d.primeFactors

noncomputable def lowerRosserSetWeight (D : ℕ) (s : Finset ℕ) : ℝ :=
  if s.prod id < D ∧ LowerRosserAdmissibleSet D s then
    if Even s.card then 1 else -1
  else 0

theorem Internal.sum_divisors_eq_sum_primeFactors_powerset {n : ℕ}
    (hn : Squarefree n) (f : ℕ → ℝ) :
    ∑ d ∈ n.divisors, f d =
      ∑ s ∈ n.primeFactors.powerset, f (s.prod id) := by
  simpa only [Nat.divisors_filter_squarefree_of_squarefree hn, Nat.factors_eq,
    List.toFinset_coe, Nat.toFinset_factors, Finset.prod_val] using
    (Nat.sum_divisors_filter_squarefree (f := f) hn.ne_zero)

private theorem lowerRosserAdmissibleSet_insert_min_of_even
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s)
    (hqmin : ∀ p ∈ s, q ≤ p) (hs : LowerRosserAdmissibleSet D s)
    (heven : Even s.card) :
    LowerRosserAdmissibleSet D (insert q s) := by
  intro p hp hcard
  obtain hp_eq | hp_s := Finset.mem_insert.mp hp
  · subst p
    have hfilter : (insert q s).filter (fun r ↦ q ≤ r) = insert q s :=
      Finset.filter_eq_self.mpr fun r hr ↦ by
        obtain rfl | hr_s := Finset.mem_insert.mp hr
        · exact le_rfl
        · exact hqmin r hr_s
    rw [hfilter, Finset.card_insert_of_notMem hqs, Nat.even_add_one] at hcard
    exact (hcard heven).elim
  · have hpq : ¬p ≤ q := by
      rw [not_le]
      exact lt_of_le_of_ne (hqmin p hp_s) (Ne.symm fun h ↦ hqs (h ▸ hp_s))
    have hfilter : (insert q s).filter (fun r ↦ p ≤ r) =
        s.filter (fun r ↦ p ≤ r) := by
      simp [Finset.filter_insert, hpq]
    rw [hfilter] at hcard ⊢
    exact hs p hp_s hcard

private theorem lowerRosserAdmissibleSet_of_insert_min
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s)
    (hqmin : ∀ p ∈ s, q ≤ p)
    (hs : LowerRosserAdmissibleSet D (insert q s)) :
    LowerRosserAdmissibleSet D s := by
  intro p hp hcard
  have hpq : ¬p ≤ q := by
    rw [not_le]
    exact lt_of_le_of_ne (hqmin p hp) (Ne.symm fun h ↦ hqs (h ▸ hp))
  have hfilter : (insert q s).filter (fun r ↦ p ≤ r) =
      s.filter (fun r ↦ p ≤ r) := by
    simp [Finset.filter_insert, hpq]
  rw [← hfilter] at hcard ⊢
  exact hs p (Finset.mem_insert_of_mem hp) hcard

private theorem prod_insert_min_lt_of_lowerRosserAdmissibleSet_even
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqD : q < D) (hqmin : ∀ p ∈ s, q ≤ p)
    (hs : LowerRosserAdmissibleSet D s) (heven : Even s.card) :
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
    have htest := hs p hp (by simpa [hfilter] using heven)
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

private theorem lowerRosserSetWeight_pair_nonpos
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqD : q < D) (hqmin : ∀ p ∈ s, q ≤ p) :
    lowerRosserSetWeight D s + lowerRosserSetWeight D (insert q s) ≤ 0 := by
  have hcard : (insert q s).card = s.card + 1 :=
    Finset.card_insert_of_notMem hqs
  by_cases heven : Even s.card
  · have hodd : ¬Even (insert q s).card := by
      rw [hcard, Nat.even_add_one]
      exact not_not_intro heven
    by_cases hbase :
        s.prod id < D ∧ LowerRosserAdmissibleSet D s
    · have hins :
          (insert q s).prod id < D ∧
            LowerRosserAdmissibleSet D (insert q s) :=
        ⟨prod_insert_min_lt_of_lowerRosserAdmissibleSet_even
            hqs hqprime hqD hqmin hbase.2 heven,
          lowerRosserAdmissibleSet_insert_min_of_even
            hqs hqmin hbase.2 heven⟩
      unfold lowerRosserSetWeight
      rw [if_pos hbase, if_pos hins, if_pos heven, if_neg hodd]
      norm_num
    · unfold lowerRosserSetWeight
      rw [if_neg hbase]
      split <;> norm_num
  · have hinsEven : Even (insert q s).card := by
      rw [hcard, Nat.even_add_one]
      exact heven
    have hback :
        (insert q s).prod id < D ∧
            LowerRosserAdmissibleSet D (insert q s) →
          s.prod id < D ∧ LowerRosserAdmissibleSet D s := by
      intro hins
      refine ⟨?_, lowerRosserAdmissibleSet_of_insert_min hqs hqmin hins.2⟩
      exact lt_of_le_of_lt (by
        rw [Finset.prod_insert hqs]
        exact Nat.le_mul_of_pos_left (s.prod id) hqprime.pos) hins.1
    by_cases hbase :
        s.prod id < D ∧ LowerRosserAdmissibleSet D s
    · unfold lowerRosserSetWeight
      rw [if_pos hbase, if_neg heven]
      split <;> norm_num
    · have hins :
          ¬((insert q s).prod id < D ∧
            LowerRosserAdmissibleSet D (insert q s)) :=
        fun h ↦ hbase (hback h)
      unfold lowerRosserSetWeight
      rw [if_neg hbase, if_neg hins]
      norm_num

private theorem sum_lowerRosserSetWeight_nonpos
    {D : ℕ} {S : Finset ℕ} (hS : S.Nonempty)
    (hprime : ∀ p ∈ S, p.Prime) (hD : ∀ p ∈ S, p < D) :
    ∑ s ∈ S.powerset, lowerRosserSetWeight D s ≤ 0 := by
  let q := S.min' hS
  let T := S.erase q
  have hqS : q ∈ S := Finset.min'_mem S hS
  have hqT : q ∉ T := by simp [T]
  have hST : insert q T = S := Finset.insert_erase hqS
  rw [← hST, Finset.sum_powerset_insert hqT, ← Finset.sum_add_distrib]
  apply Finset.sum_nonpos
  intro s hs
  have hsubT : s ⊆ T := Finset.mem_powerset.mp hs
  have hqs : q ∉ s := fun h ↦ hqT (hsubT h)
  apply lowerRosserSetWeight_pair_nonpos hqs (hprime q hqS) (hD q hqS)
  intro p hp
  exact Finset.min'_le S p (Finset.erase_subset q S (hsubT hp))

noncomputable def lowerRosserWeight (P D d : ℕ) : ℝ :=
  if d ∈ P.divisors ∧ d < D ∧ LowerRosserAdmissible D d then
    if Even d.primeFactors.card then 1 else -1
  else 0

private theorem lowerRosserWeight_prod_eq_setWeight {P D : ℕ}
    (hP : Squarefree P) {s : Finset ℕ} (hsub : s ⊆ P.primeFactors) :
    lowerRosserWeight P D (s.prod id) = lowerRosserSetWeight D s := by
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
  unfold lowerRosserWeight lowerRosserSetWeight LowerRosserAdmissible
  rw [hpf]
  simp only [hdiv, true_and]

theorem lowerRosser_insert_min_active_iff_cube_lt
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqmin : ∀ p ∈ s, q ≤ p) (hodd : ¬Even s.card)
    (hs : s.prod id < D ∧ LowerRosserAdmissibleSet D s) :
    (insert q s).prod id < D ∧
        LowerRosserAdmissibleSet D (insert q s) ↔
      s.prod id * q ^ 3 < D := by
  have hfilterq :
      (insert q s).filter (fun r ↦ q ≤ r) = insert q s :=
    Finset.filter_eq_self.mpr fun r hr ↦ by
      obtain rfl | hr_s := Finset.mem_insert.mp hr
      · exact le_rfl
      · exact hqmin r hr_s
  have hinsEven : Even (insert q s).card := by
    rw [Finset.card_insert_of_notMem hqs, Nat.even_add_one]
    exact hodd
  constructor
  · intro hins
    have htest := hins.2 q (Finset.mem_insert_self q s) (by
      simpa [hfilterq] using hinsEven)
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

def LowerRosserBoundarySet (D q : ℕ) (s : Finset ℕ) : Prop :=
  ¬Even s.card ∧
    s.prod id < D ∧ LowerRosserAdmissibleSet D s ∧
    ¬((insert q s).prod id < D ∧
      LowerRosserAdmissibleSet D (insert q s))

theorem lowerRosserBoundarySet_iff_cube_le
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqmin : ∀ p ∈ s, q ≤ p) :
    LowerRosserBoundarySet D q s ↔
      ¬Even s.card ∧
        s.prod id < D ∧ LowerRosserAdmissibleSet D s ∧
        D ≤ s.prod id * q ^ 3 := by
  constructor
  · rintro ⟨hodd, hsD, hsAdmissible, hins⟩
    refine ⟨hodd, hsD, hsAdmissible, ?_⟩
    rw [← not_lt]
    exact fun hcube ↦ hins
      ((lowerRosser_insert_min_active_iff_cube_lt hqs hqprime hqmin hodd
        ⟨hsD, hsAdmissible⟩).mpr hcube)
  · rintro ⟨hodd, hsD, hsAdmissible, hcube⟩
    refine ⟨hodd, hsD, hsAdmissible, ?_⟩
    intro hins
    have hlt :=
      (lowerRosser_insert_min_active_iff_cube_lt hqs hqprime hqmin hodd
        ⟨hsD, hsAdmissible⟩).mp hins
    omega

theorem lowerRosserSetWeight_insert_min_pair
    (nu : ℕ → ℝ) {D q : ℕ} {s : Finset ℕ}
    (hqs : q ∉ s) (hqprime : q.Prime) (hqmin : ∀ p ∈ s, q ≤ p)
    (hodd : ¬Even s.card)
    (hs : s.prod id < D ∧ LowerRosserAdmissibleSet D s) :
    lowerRosserSetWeight D s +
        nu q * lowerRosserSetWeight D (insert q s) =
      (1 - nu q) * lowerRosserSetWeight D s -
        if LowerRosserBoundarySet D q s then nu q else 0 := by
  have hactive := lowerRosser_insert_min_active_iff_cube_lt
    hqs hqprime hqmin hodd hs
  have hinseven : Even (insert q s).card := by
    rw [Finset.card_insert_of_notMem hqs, Nat.even_add_one]
    exact hodd
  by_cases hcube : s.prod id * q ^ 3 < D
  · have hins := hactive.mpr hcube
    have hboundary : ¬LowerRosserBoundarySet D q s := by
      intro hb
      exact hb.2.2.2 hins
    have hsprod : ∏ x ∈ s, x < D := by simpa using hs.1
    have hinsprod : ∏ x ∈ insert q s, x < D := by simpa using hins.1
    simp [lowerRosserSetWeight, hsprod, hs.2, hinsprod, hodd, hinseven,
      hins.2, hboundary]
    ring
  · have hins : ¬((insert q s).prod id < D ∧
        LowerRosserAdmissibleSet D (insert q s)) := by
      exact fun ha ↦ hcube (hactive.mp ha)
    have hboundary : LowerRosserBoundarySet D q s :=
      ⟨hodd, hs.1, hs.2, hins⟩
    have hsprod : ∏ x ∈ s, x < D := by simpa using hs.1
    have hins' : ¬((∏ x ∈ insert q s, x) < D ∧
        LowerRosserAdmissibleSet D (insert q s)) := by simpa using hins
    simp [lowerRosserSetWeight, hsprod, hs.2, hodd, hins', hboundary]

noncomputable def lowerRosserSetDensitySum
    (nu : ℕ → ℝ) (D : ℕ) (P : Finset ℕ) : ℝ :=
  ∑ s ∈ P.powerset, lowerRosserSetWeight D s * ∏ p ∈ s, nu p

theorem lowerRosserSetWeight_insert_min_pair_all
    (nu : ℕ → ℝ) {D q : ℕ} {s : Finset ℕ}
    (hqs : q ∉ s) (hqprime : q.Prime) (hqD : q < D)
    (hqmin : ∀ p ∈ s, q ≤ p) :
    lowerRosserSetWeight D s +
        nu q * lowerRosserSetWeight D (insert q s) =
      (1 - nu q) * lowerRosserSetWeight D s -
        if LowerRosserBoundarySet D q s then nu q else 0 := by
  by_cases hactive : s.prod id < D ∧ LowerRosserAdmissibleSet D s
  · by_cases heven : Even s.card
    · have hins : (insert q s).prod id < D ∧
          LowerRosserAdmissibleSet D (insert q s) :=
        ⟨prod_insert_min_lt_of_lowerRosserAdmissibleSet_even
            hqs hqprime hqD hqmin hactive.2 heven,
          lowerRosserAdmissibleSet_insert_min_of_even
            hqs hqmin hactive.2 heven⟩
      have hodd : ¬Even (insert q s).card := by
        rw [Finset.card_insert_of_notMem hqs, Nat.even_add_one]
        exact not_not_intro heven
      have hboundary : ¬LowerRosserBoundarySet D q s :=
        fun hb ↦ hb.1 heven
      have hsprod : ∏ x ∈ s, x < D := by simpa using hactive.1
      have hinsprod : ∏ x ∈ insert q s, x < D := by simpa using hins.1
      simp [lowerRosserSetWeight, hsprod, hinsprod, hactive.2, hins.2,
        heven, hodd, hboundary]
      ring
    · exact lowerRosserSetWeight_insert_min_pair
        nu hqs hqprime hqmin heven hactive
  · have hins : ¬((insert q s).prod id < D ∧
          LowerRosserAdmissibleSet D (insert q s)) := by
      intro ha
      apply hactive
      refine ⟨?_, lowerRosserAdmissibleSet_of_insert_min hqs hqmin ha.2⟩
      exact lt_of_le_of_lt (by
        rw [Finset.prod_insert hqs]
        exact Nat.le_mul_of_pos_left (s.prod id) hqprime.pos) ha.1
    have hboundary : ¬LowerRosserBoundarySet D q s :=
      fun hb ↦ hactive ⟨hb.2.1, hb.2.2.1⟩
    have hactive' : ¬((∏ x ∈ s, x) < D ∧
        LowerRosserAdmissibleSet D s) := by simpa using hactive
    have hins' : ¬((∏ x ∈ insert q s, x) < D ∧
        LowerRosserAdmissibleSet D (insert q s)) := by simpa using hins
    simp [lowerRosserSetWeight, hactive', hins', hboundary]

theorem lowerRosserSetDensitySum_insert_min
    (nu : ℕ → ℝ) {D q : ℕ} {P : Finset ℕ}
    (hqP : q ∉ P) (hqprime : q.Prime) (hqD : q < D)
    (hqmin : ∀ p ∈ P, q ≤ p) :
    lowerRosserSetDensitySum nu D (insert q P) =
      (1 - nu q) * lowerRosserSetDensitySum nu D P -
        nu q * ∑ s ∈ P.powerset.filter (LowerRosserBoundarySet D q),
          ∏ p ∈ s, nu p := by
  unfold lowerRosserSetDensitySum
  rw [Finset.sum_powerset_insert hqP, ← Finset.sum_add_distrib]
  calc
    _ = ∑ s ∈ P.powerset,
        (((1 - nu q) * lowerRosserSetWeight D s -
          if LowerRosserBoundarySet D q s then nu q else 0) *
          ∏ p ∈ s, nu p) := by
      apply Finset.sum_congr rfl
      intro s hs
      have hsub : s ⊆ P := Finset.mem_powerset.mp hs
      have hqs : q ∉ s := fun h ↦ hqP (hsub h)
      rw [Finset.prod_insert hqs]
      calc
        _ = (lowerRosserSetWeight D s +
              nu q * lowerRosserSetWeight D (insert q s)) *
              ∏ p ∈ s, nu p := by ring
        _ = _ := by
          rw [lowerRosserSetWeight_insert_min_pair_all nu hqs hqprime hqD
            (fun p hp ↦ hqmin p (hsub hp))]
    _ = (1 - nu q) *
          ∑ s ∈ P.powerset,
            lowerRosserSetWeight D s * ∏ p ∈ s, nu p -
        nu q * ∑ s ∈ P.powerset.filter (LowerRosserBoundarySet D q),
          ∏ p ∈ s, nu p := by
      rw [Finset.mul_sum]
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib]
      congr 1
      · apply Finset.sum_congr rfl
        intro s hs
        ring
      · rw [Finset.sum_filter, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s hs
        split <;> simp_all

noncomputable def lowerRosserSetRelativeDensity
    (nu : ℕ → ℝ) (D : ℕ) (P : Finset ℕ) : ℝ :=
  lowerRosserSetDensitySum nu D P / ∏ p ∈ P, (1 - nu p)

theorem lowerRosserSetRelativeDensity_empty
    (nu : ℕ → ℝ) {D : ℕ} (hD : 1 < D) :
    lowerRosserSetRelativeDensity nu D ∅ = 1 := by
  simp [lowerRosserSetRelativeDensity, lowerRosserSetDensitySum,
    lowerRosserSetWeight, LowerRosserAdmissibleSet, hD]

theorem lowerRosserSetDensitySum_insert_min_cube
    (nu : ℕ → ℝ) {D q : ℕ} {P : Finset ℕ}
    (hqP : q ∉ P) (hqprime : q.Prime) (hqD : q < D)
    (hqmin : ∀ p ∈ P, q ≤ p) :
    lowerRosserSetDensitySum nu D (insert q P) =
      (1 - nu q) * lowerRosserSetDensitySum nu D P -
        nu q * ∑ s ∈ P.powerset.filter (fun s ↦
          ¬Even s.card ∧ s.prod id < D ∧
            LowerRosserAdmissibleSet D s ∧ D ≤ s.prod id * q ^ 3),
          ∏ p ∈ s, nu p := by
  rw [lowerRosserSetDensitySum_insert_min nu hqP hqprime hqD hqmin]
  have hfilter :
      P.powerset.filter (LowerRosserBoundarySet D q) =
        P.powerset.filter (fun s ↦
          ¬Even s.card ∧ s.prod id < D ∧
            LowerRosserAdmissibleSet D s ∧ D ≤ s.prod id * q ^ 3) := by
    apply Finset.filter_congr
    intro s hs
    have hsub : s ⊆ P := Finset.mem_powerset.mp hs
    exact lowerRosserBoundarySet_iff_cube_le
      (fun h ↦ hqP (hsub h)) hqprime (fun p hp ↦ hqmin p (hsub hp))
  rw [hfilter]

noncomputable def lowerRosserBoundaryMass
    (nu : ℕ → ℝ) (D q : ℕ) (P : Finset ℕ) : ℝ :=
  ∑ s ∈ P.powerset.filter (fun s ↦
      ¬Even s.card ∧ s.prod id < D ∧
        LowerRosserAdmissibleSet D s ∧ D ≤ s.prod id * q ^ 3),
    ∏ p ∈ s, nu p

noncomputable def lowerRosserBoundaryAccum
    (nu : ℕ → ℝ) (D : ℕ) (P : Finset ℕ) : List ℕ → ℝ
  | [] => 0
  | q :: qs =>
      (1 - nu q) * lowerRosserBoundaryAccum nu D P qs +
        nu q * lowerRosserBoundaryMass nu D q (qs.foldr insert P)

private theorem mem_foldr_insert_iff {x : ℕ} {P : Finset ℕ} :
    ∀ qs : List ℕ, x ∈ qs.foldr insert P ↔ x ∈ P ∨ x ∈ qs
  | [] => by simp
  | q :: qs => by
      rw [List.foldr_cons]
      simp only [Finset.mem_insert, mem_foldr_insert_iff qs, List.mem_cons]
      aesop

theorem lowerRosserSetDensitySum_foldr_insert
    (nu : ℕ → ℝ) (D : ℕ) (P : Finset ℕ) (qs : List ℕ)
    (hprime : ∀ q ∈ qs, q.Prime)
    (hD : ∀ q ∈ qs, q < D)
    (hordered : qs.Pairwise (· < ·))
    (hdisjoint : ∀ q ∈ qs, q ∉ P)
    (hbase : ∀ q ∈ qs, ∀ p ∈ P, q ≤ p) :
    lowerRosserSetDensitySum nu D (qs.foldr insert P) =
      (qs.map (fun q ↦ 1 - nu q)).prod * lowerRosserSetDensitySum nu D P -
        lowerRosserBoundaryAccum nu D P qs := by
  induction qs with
  | nil => simp [lowerRosserBoundaryAccum]
  | cons q qs ih =>
      have hord := List.pairwise_cons.mp hordered
      have hqnot : q ∉ qs.foldr insert P := by
        rw [mem_foldr_insert_iff]
        rintro (hqP | hq)
        · exact hdisjoint q (by simp) hqP
        · exact (Nat.lt_irrefl q) (hord.1 q hq)
      have hqmin : ∀ p ∈ qs.foldr insert P, q ≤ p := by
        intro p hp
        rw [mem_foldr_insert_iff] at hp
        rcases hp with hp | hp
        · exact hbase q (by simp) p hp
        · exact (hord.1 p hp).le
      have ih' := ih
        (fun r hr ↦ hprime r (by simp [hr]))
        (fun r hr ↦ hD r (by simp [hr]))
        hord.2
        (fun r hr ↦ hdisjoint r (by simp [hr]))
        (fun r hr p hp ↦ hbase r (by simp [hr]) p hp)
      rw [List.foldr_cons,
        lowerRosserSetDensitySum_insert_min_cube nu hqnot
          (hprime q (by simp)) (hD q (by simp)) hqmin,
        ih']
      simp only [List.map_cons, List.prod_cons, lowerRosserBoundaryAccum,
        lowerRosserBoundaryMass]
      ring

theorem mainSum_lowerRosserWeight_eq_setDensitySum
    (S : BoundingSieve) (D : ℕ) :
    S.mainSum (lowerRosserWeight S.prodPrimes D) =
      lowerRosserSetDensitySum S.nu D S.prodPrimes.primeFactors := by
  unfold BoundingSieve.mainSum lowerRosserSetDensitySum
  rw [Internal.sum_divisors_eq_sum_primeFactors_powerset S.prodPrimes_squarefree]
  apply Finset.sum_congr rfl
  intro s hs
  have hsub : s ⊆ S.prodPrimes.primeFactors :=
    Finset.mem_powerset.mp hs
  have hdiv : s.prod id ∣ S.prodPrimes := by
    rw [← Nat.prod_primeFactors_of_squarefree S.prodPrimes_squarefree]
    simpa only [id_eq] using
      Finset.prod_dvd_prod_of_subset s S.prodPrimes.primeFactors id hsub
  have hprime : ∀ p ∈ s, p.Prime :=
    fun p hp ↦ Nat.prime_of_mem_primeFactors (hsub hp)
  have hpf : (s.prod id).primeFactors = s := by
    simpa only [id_eq] using Nat.primeFactors_prod hprime
  rw [lowerRosserWeight_prod_eq_setWeight S.prodPrimes_squarefree hsub,
    ← S.prod_primeFactors_nu hdiv, hpf]

theorem abs_lowerRosserWeight_le_one (P D d : ℕ) :
    |lowerRosserWeight P D d| ≤ 1 := by
  unfold lowerRosserWeight
  split
  · split <;> norm_num
  · norm_num

theorem lowerRosserWeight_hasLowerLevelSupport (P D : ℕ) :
    HasLowerLevelSupport P D (lowerRosserWeight P D) := by
  intro d hd hD
  unfold lowerRosserWeight
  simp [hD]

def IsLowerRosserCertificate (P D : ℕ) : Prop :=
  IsLowerMoebiusOn P (lowerRosserWeight P D)

theorem lowerRosserWeight_certificate {P D : ℕ} (hP : Squarefree P)
    (hP0 : P ≠ 0) (hD : ∀ p ∈ P.primeFactors, p < D) :
    IsLowerRosserCertificate P D := by
  intro n hn
  have hnSquarefree : Squarefree n := Squarefree.squarefree_of_dvd hn hP
  rw [Internal.sum_divisors_eq_sum_primeFactors_powerset hnSquarefree]
  by_cases hn1 : n = 1
  · subst n
    simp only [Nat.primeFactors_one, Finset.powerset_empty,
      Finset.sum_singleton, Finset.prod_empty]
    unfold lowerRosserWeight
    split <;> norm_num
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
      ∑ s ∈ n.primeFactors.powerset, lowerRosserWeight P D (s.prod id) =
          ∑ s ∈ n.primeFactors.powerset, lowerRosserSetWeight D s := by
        apply Finset.sum_congr rfl
        intro s hs
        exact lowerRosserWeight_prod_eq_setWeight hP
          ((Finset.mem_powerset.mp hs).trans hsub)
      _ ≤ 0 := sum_lowerRosserSetWeight_nonpos hnFactors
        (fun p hp ↦ Nat.prime_of_mem_primeFactors hp)
        (fun p hp ↦ hD p (hsub hp))

theorem lowerRosserWeight_divisor_sum {P D n : ℕ}
    (hcert : IsLowerRosserCertificate P D) (hn : n ∣ P) :
    ∑ d ∈ n.divisors, lowerRosserWeight P D d ≤ if n = 1 then 1 else 0 :=
  hcert n hn

end MathlibNt.SieveTheory.LinearSieve

end

-- Source: MathlibNt.SieveTheory.LinearSieve.RosserChains
section

namespace MathlibNt.SieveTheory.LinearSieve

open Real BoundingSieve

open scoped Classical

def UpperRosserAdmissibleSet (D : ℕ) (s : Finset ℕ) : Prop :=
  ∀ p ∈ s, ¬Even ((s.filter (fun q => p ≤ q)).card) →
    (s.filter (fun q => p ≤ q)).prod id * p ^ 2 < D

def UpperRosserAdmissible (D d : ℕ) : Prop :=
  UpperRosserAdmissibleSet D d.primeFactors

noncomputable def upperRosserSetWeight (D : ℕ) (s : Finset ℕ) : ℝ :=
  if s.prod id < D ∧ UpperRosserAdmissibleSet D s then
    if Even s.card then 1 else -1
  else 0

def UpperRosserBoundarySet (D q : ℕ) (s : Finset ℕ) : Prop :=
  Even s.card ∧
    s.prod id < D ∧ UpperRosserAdmissibleSet D s ∧
    ¬((insert q s).prod id < D ∧
      UpperRosserAdmissibleSet D (insert q s))

theorem sorted_prefix_toFinset_eq_filter_ge (s : Finset ℕ) (i : ℕ)
    (hi : i < (s.sort (· ≥ ·)).length) :
    ((s.sort (· ≥ ·)).take (i + 1)).toFinset =
      s.filter (fun q => (s.sort (· ≥ ·))[i] ≤ q) := by
  symm
  ext q
  simp only [Finset.mem_filter, List.mem_toFinset]
  constructor
  · rintro ⟨hq, hle⟩
    obtain ⟨j, hj, rfl⟩ :=
      List.mem_iff_getElem.mp ((Finset.mem_sort (· ≥ ·)).mpr hq)
    have hji := (s.sortedGT_sort.getElem_le_getElem_iff).mp hle
    exact List.mem_take_iff_getElem.mpr ⟨j, by omega, rfl⟩
  · intro hq
    obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hq
    refine ⟨(Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem (by omega)), ?_⟩
    exact s.sortedGT_sort.getElem_le_getElem_iff.mpr (by omega)

theorem sorted_prefix_card_eq_filter_ge (s : Finset ℕ) (i : ℕ)
    (hi : i < (s.sort (· ≥ ·)).length) :
    (s.filter (fun q => (s.sort (· ≥ ·))[i] ≤ q)).card = i + 1 := by
  rw [← sorted_prefix_toFinset_eq_filter_ge s i hi,
    List.toFinset_card_of_nodup (Finset.sort_nodup s (· ≥ ·)).take,
    List.length_take]
  exact Nat.min_eq_left (by omega)

theorem sorted_prefix_prod_eq_filter_ge (s : Finset ℕ) (i : ℕ)
    (hi : i < (s.sort (· ≥ ·)).length) :
    (s.filter (fun q => (s.sort (· ≥ ·))[i] ≤ q)).prod id =
      ((s.sort (· ≥ ·)).take i).prod * (s.sort (· ≥ ·))[i] := by
  rw [← sorted_prefix_toFinset_eq_filter_ge s i hi]
  rw [List.prod_toFinset id (Finset.sort_nodup s (· ≥ ·)).take]
  simp only [List.map_id_fun, id_eq]
  rw [← List.take_concat_get hi, List.prod_concat]

theorem upperRosserAdmissibleSet_iff_sorted_prefix_cube_lt
    {D : ℕ} {s : Finset ℕ} :
    UpperRosserAdmissibleSet D s ↔
      ∀ i (hi : i < (s.sort (· ≥ ·)).length), Even i →
        ((s.sort (· ≥ ·)).take i).prod *
          (s.sort (· ≥ ·))[i] ^ 3 < D := by
  constructor
  · intro hs i hi heven
    let p := (s.sort (· ≥ ·))[i]
    have hp : p ∈ s :=
      (Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem hi)
    have hcard : (s.filter (fun q => p ≤ q)).card = i + 1 :=
      sorted_prefix_card_eq_filter_ge s i hi
    have hodd : ¬Even (s.filter (fun q => p ≤ q)).card := by
      rw [hcard]
      intro h
      exact (Nat.even_add_one.mp h) heven
    have htest := hs p hp hodd
    rw [sorted_prefix_prod_eq_filter_ge s i hi] at htest
    simpa [p, pow_succ, mul_assoc, mul_comm, mul_left_comm] using htest
  · intro hs p hp hodd
    have hpl : p ∈ s.sort (· ≥ ·) := (Finset.mem_sort (· ≥ ·)).mpr hp
    obtain ⟨i, hi, hip⟩ := List.mem_iff_getElem.mp hpl
    have hcard : (s.filter (fun q => p ≤ q)).card = i + 1 := by
      rw [← hip]
      exact sorted_prefix_card_eq_filter_ge s i hi
    have heven : Even i := by
      by_contra hiOdd
      apply hodd
      rw [hcard, Nat.even_add_one]
      exact hiOdd
    have htest := hs i hi heven
    subst p
    rw [sorted_prefix_prod_eq_filter_ge s i hi]
    simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using htest

theorem lowerRosserAdmissibleSet_iff_sorted_prefix_cube_lt
    {D : ℕ} {s : Finset ℕ} :
    LowerRosserAdmissibleSet D s ↔
      ∀ i (hi : i < (s.sort (· ≥ ·)).length), ¬Even i →
        ((s.sort (· ≥ ·)).take i).prod *
          (s.sort (· ≥ ·))[i] ^ 3 < D := by
  constructor
  · intro hs i hi hodd
    let p := (s.sort (· ≥ ·))[i]
    have hp : p ∈ s :=
      (Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem hi)
    have hcard : (s.filter (fun q => p ≤ q)).card = i + 1 :=
      sorted_prefix_card_eq_filter_ge s i hi
    have heven : Even (s.filter (fun q => p ≤ q)).card := by
      rw [hcard, Nat.even_add_one]
      exact hodd
    have htest := hs p hp heven
    rw [sorted_prefix_prod_eq_filter_ge s i hi] at htest
    simpa [p, pow_succ, mul_assoc, mul_comm, mul_left_comm] using htest
  · intro hs p hp heven
    have hpl : p ∈ s.sort (· ≥ ·) := (Finset.mem_sort (· ≥ ·)).mpr hp
    obtain ⟨i, hi, hip⟩ := List.mem_iff_getElem.mp hpl
    have hcard : (s.filter (fun q => p ≤ q)).card = i + 1 := by
      rw [← hip]
      exact sorted_prefix_card_eq_filter_ge s i hi
    have hodd : ¬Even i := by
      rw [hcard, Nat.even_add_one] at heven
      exact heven
    have htest := hs i hi hodd
    subst p
    rw [sorted_prefix_prod_eq_filter_ge s i hi]
    simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using htest

def LowerRosserBoundaryChain (D q : ℕ) (l : List ℕ) : Prop :=
  l.SortedGT ∧ ¬Even l.length ∧ l.prod < D ∧
    (∀ i : Fin l.length, ¬Even i.val →
      (l.take i.val).prod * (l.get i) ^ 3 < D) ∧
    D ≤ l.prod * q ^ 3

theorem lowerRosserBoundarySet_iff_sorted_chain
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqmin : ∀ p ∈ s, q ≤ p) :
    LowerRosserBoundarySet D q s ↔
      LowerRosserBoundaryChain D q (s.sort (· ≥ ·)) := by
  rw [lowerRosserBoundarySet_iff_cube_le hqs hqprime hqmin]
  have hprod : (s.sort (· ≥ ·)).prod = s.prod id := by
    simpa using
      (List.prod_toFinset id (Finset.sort_nodup s (· ≥ ·))).symm
  constructor
  · rintro ⟨hodd, hprodD, hadm, hcube⟩
    refine ⟨Finset.sortedGT_sort s, ?_, ?_, ?_, ?_⟩
    · simpa using hodd
    · simpa [hprod] using hprodD
    · intro i hi
      exact lowerRosserAdmissibleSet_iff_sorted_prefix_cube_lt.mp hadm
        i.val i.isLt hi
    · simpa [hprod] using hcube
  · rintro ⟨hsorted, hodd, hprodD, hadm, hcube⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using hodd
    · simpa [hprod] using hprodD
    · apply lowerRosserAdmissibleSet_iff_sorted_prefix_cube_lt.mpr
      intro i hi hiOdd
      exact hadm ⟨i, hi⟩ hiOdd
    · simpa [hprod] using hcube

def UpperRosserBoundaryChain (D q : ℕ) (l : List ℕ) : Prop :=
  l.SortedGT ∧ Even l.length ∧ l.prod < D ∧
    (∀ i : Fin l.length, Even i.val →
      (l.take i.val).prod * (l.get i) ^ 3 < D) ∧
    D ≤ l.prod * q ^ 3

private theorem lt_ceilDiv_iff_mul_lt_nat
    {D c n : ℕ} (hc : 0 < c) :
    n < D ⌈/⌉ c ↔ c * n < D := by
  rw [← not_le, ceilDiv_le_iff_le_mul hc]
  omega

theorem lowerRosserBoundaryChain_singleton_iff {D q p : ℕ} :
    LowerRosserBoundaryChain D q [p] ↔
      p < D ∧ D ≤ p * q ^ 3 := by
  constructor
  · rintro ⟨_, _, hprod, _, hterminal⟩
    simpa using And.intro hprod hterminal
  · rintro ⟨hpD, hterminal⟩
    refine ⟨?_, by simp, by simpa using hpD, ?_, by simpa using hterminal⟩
    · intro i j hij
      fin_cases i; fin_cases j
      simp at hij
    · intro i hiOdd
      fin_cases i
      simp at hiOdd

theorem lowerRosserBoundaryChain_cons_cons_iff
    {D q p₀ p₁ : ℕ} {xs : List ℕ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) :
    LowerRosserBoundaryChain D q (p₀ :: p₁ :: xs) ↔
      p₁ < p₀ ∧ (∀ p ∈ xs, p < p₁) ∧ p₀ * p₁ ^ 3 < D ∧
        LowerRosserBoundaryChain (D ⌈/⌉ (p₀ * p₁)) q xs := by
  have hc : 0 < p₀ * p₁ := Nat.mul_pos hp₀ hp₁
  constructor
  · rintro ⟨hsorted, hodd, hprod, hprefix, hterminal⟩
    have hpw := List.sortedGT_iff_pairwise.mp hsorted
    simp only [List.pairwise_cons] at hpw
    refine ⟨hpw.1 p₁ (by simp), hpw.2.1, ?_, ?_⟩
    · have h := hprefix ⟨1, by simp⟩ (by norm_num)
      simpa using h
    · refine ⟨List.sortedGT_iff_pairwise.mpr hpw.2.2, ?_, ?_, ?_, ?_⟩
      · simpa [Nat.even_add] using hodd
      · apply (lt_ceilDiv_iff_mul_lt_nat hc).2
        simpa [mul_assoc] using hprod
      · intro i hiOdd
        let j : Fin (p₀ :: p₁ :: xs).length :=
          ⟨i.val + 2, by simp⟩
        have hjOdd : ¬Even j.val := by
          simpa [j, Nat.even_add] using hiOdd
        have h := hprefix j hjOdd
        apply (lt_ceilDiv_iff_mul_lt_nat hc).2
        simpa [j, mul_assoc] using h
      · apply (ceilDiv_le_iff_le_mul hc).2
        simpa [mul_assoc] using hterminal
  · rintro ⟨h10, hxs1, hhead, hsorted, hodd, hprod, hprefix, hterminal⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [List.sortedGT_iff_pairwise, List.pairwise_cons, List.pairwise_cons,
        ← List.sortedGT_iff_pairwise]
      constructor
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact h10
        · exact (hxs1 p hp).trans h10
      · exact ⟨hxs1, hsorted⟩
    · simpa [Nat.even_add] using hodd
    · have h := (lt_ceilDiv_iff_mul_lt_nat hc).1 hprod
      simpa [mul_assoc] using h
    · intro i hiOdd
      rcases i with ⟨i, hi⟩
      cases i with
      | zero => simp at hiOdd
      | succ i =>
          cases i with
          | zero => simpa using hhead
          | succ i =>
              let j : Fin xs.length := ⟨i, by simp at hi; omega⟩
              have hjOdd : ¬Even j.val := by
                simpa [j, Nat.even_add] using hiOdd
              have h := (lt_ceilDiv_iff_mul_lt_nat hc).1 (hprefix j hjOdd)
              simpa [j, mul_assoc] using h
    · have h := (ceilDiv_le_iff_le_mul hc).1 hterminal
      simpa [mul_assoc] using h

noncomputable def lowerRosserBoundaryChains
    (D q : ℕ) (P : Finset ℕ) : Finset (List ℕ) :=
  (P.powerset.filter (LowerRosserBoundarySet D q)).image
    (fun s => s.sort (· ≥ ·))

theorem mem_lowerRosserBoundaryChains_iff
    {D q : ℕ} {P : Finset ℕ} (hqs : q ∉ P) (hqprime : q.Prime)
    (hqmin : ∀ p ∈ P, q ≤ p) {l : List ℕ} :
    l ∈ lowerRosserBoundaryChains D q P ↔
      l.Nodup ∧ l.SortedGT ∧ l.toFinset ⊆ P ∧
        LowerRosserBoundaryChain D q l := by
  constructor
  · intro hl
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hl
    have hup := Finset.mem_filter.mp hu
    refine ⟨Finset.sort_nodup u (· ≥ ·), Finset.sortedGT_sort u, ?_, ?_⟩
    · simpa using Finset.mem_powerset.mp hup.1
    · exact (lowerRosserBoundarySet_iff_sorted_chain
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
    apply (lowerRosserBoundarySet_iff_sorted_chain
      (fun hqu => hqs (hsub hqu)) hqprime
      (fun p hp => hqmin p (hsub hp))).mpr
    rw [hsort]
    exact hchain

theorem sum_lowerRosserBoundary_eq_sum_chains
    (D q : ℕ) (P : Finset ℕ) (w : ℕ → ℝ) :
    ∑ u ∈ P.powerset.filter (LowerRosserBoundarySet D q),
        ∏ p ∈ u, w p =
      ∑ l ∈ lowerRosserBoundaryChains D q P, (l.map w).prod := by
  rw [lowerRosserBoundaryChains, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro u hu
    simpa using List.prod_toFinset w (Finset.sort_nodup u (· ≥ ·))
  · intro u hu v hv huv
    have := congrArg List.toFinset huv
    simpa using this

theorem lowerRosserBoundaryChains_exists_unique_depth
    {D q : ℕ} {P : Finset ℕ} {l : List ℕ}
    (hl : l ∈ lowerRosserBoundaryChains D q P) :
    ∃! k : ℕ, l.length = 2 * k + 1 := by
  have hodd : ¬Even l.length := by
    unfold lowerRosserBoundaryChains at hl
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hl
    simpa using (Finset.mem_filter.mp hs).2.1
  obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hodd
  refine ⟨k, hk, ?_⟩
  intro j hj
  omega

noncomputable def lowerRosserBoundaryChainsFixedPairDepth0Density
    (nu : ℕ → ℝ) (D q : ℕ) (P : Finset ℕ) (k : ℕ) : ℝ :=
  ∑ l ∈ (lowerRosserBoundaryChains D q P).filter
      (fun l => l.length = 2 * k + 1),
    (l.map nu).prod

theorem lowerRosserBoundaryChainsFixedPairDepth0Density_zero
    (nu : ℕ → ℝ) {D q : ℕ} {P : Finset ℕ}
    (hqs : q ∉ P) (hqprime : q.Prime) (hqmin : ∀ p ∈ P, q ≤ p) :
    lowerRosserBoundaryChainsFixedPairDepth0Density nu D q P 0 =
      ∑ p ∈ P.filter (fun p => p < D ∧ D ≤ p * q ^ 3), nu p := by
  classical
  have hcarrier :
      (lowerRosserBoundaryChains D q P).filter
          (fun l => l.length = 2 * 0 + 1) =
        (P.filter (fun p => p < D ∧ D ≤ p * q ^ 3)).image
          (fun p => [p]) := by
    ext l
    constructor
    · intro hl
      have hparts := Finset.mem_filter.mp hl
      have hlen : l.length = 1 := by simpa using hparts.2
      have hshape : ∃ p, l = [p] := by
        cases l with
        | nil => simp at hlen
        | cons p tail =>
            cases tail with
            | nil => exact ⟨p, rfl⟩
            | cons p' tail' => simp at hlen
      obtain ⟨p, rfl⟩ := hshape
      have hmem := (mem_lowerRosserBoundaryChains_iff hqs hqprime hqmin).1 hparts.1
      apply Finset.mem_image.mpr
      refine ⟨p, ?_, rfl⟩
      apply Finset.mem_filter.mpr
      refine ⟨hmem.2.2.1 (by simp), ?_⟩
      exact lowerRosserBoundaryChain_singleton_iff.mp hmem.2.2.2
    · intro hl
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hl
      have hp' := Finset.mem_filter.mp hp
      apply Finset.mem_filter.mpr
      refine ⟨(mem_lowerRosserBoundaryChains_iff hqs hqprime hqmin).2 ?_, by simp⟩
      have hchain := lowerRosserBoundaryChain_singleton_iff.mpr hp'.2
      refine ⟨by simp, hchain.1, ?_, hchain⟩
      simpa using hp'.1
  rw [lowerRosserBoundaryChainsFixedPairDepth0Density, hcarrier,
    Finset.sum_image]
  · simp
  · intro p hp r hr hpr
    simpa using hpr

theorem mem_lowerRosserBoundaryChains_fixedPairDepth0_succ_iff
    {D q : ℕ} {P : Finset ℕ} (hqs : q ∉ P)
    (hqprime : q.Prime) (hprime : ∀ p ∈ P, p.Prime)
    (hqmin : ∀ p ∈ P, q ≤ p) {l : List ℕ} (k : ℕ) :
    l ∈ (lowerRosserBoundaryChains D q P).filter
          (fun l => l.length = 2 * (k + 1) + 1) ↔
      ∃ p₀ ∈ P, ∃ p₁ ∈ P, p₁ < p₀ ∧ p₀ * p₁ ^ 3 < D ∧
        ∃ xs, l = p₀ :: p₁ :: xs ∧
          xs ∈ (lowerRosserBoundaryChains (D ⌈/⌉ (p₀ * p₁)) q
            (P.filter (fun p => p < p₁))).filter
              (fun xs => xs.length = 2 * k + 1) := by
  constructor
  · intro hl
    have hmem := (mem_lowerRosserBoundaryChains_iff hqs hqprime hqmin).1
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
            have hrec := (lowerRosserBoundaryChain_cons_cons_iff
              (hprime p₀ hp₀P).pos (hprime p₁ hp₁P).pos).1 hmem.2.2.2
            refine ⟨p₀, hp₀P, p₁, hp₁P, hrec.1, hrec.2.2.1, xs, rfl, ?_⟩
            apply Finset.mem_filter.mpr
            refine ⟨(mem_lowerRosserBoundaryChains_iff ?_ hqprime ?_).2 ?_, ?_⟩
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
    have hxsMem := (mem_lowerRosserBoundaryChains_iff
      (by
        intro hq
        exact hqs (Finset.mem_filter.mp hq).1)
      hqprime
      (fun p hp => hqmin p (Finset.mem_filter.mp hp).1)).1
        (Finset.mem_filter.mp hxs).1
    have hxslt : ∀ p ∈ xs, p < p₁ := by
      intro p hp
      exact (Finset.mem_filter.mp (hxsMem.2.2.1 (by simpa using hp))).2
    have hchain : LowerRosserBoundaryChain D q (p₀ :: p₁ :: xs) :=
      (lowerRosserBoundaryChain_cons_cons_iff
        (hprime p₀ hp₀P).pos (hprime p₁ hp₁P).pos).2
          ⟨h10, hxslt, hhead, hxsMem.2.2.2⟩
    apply Finset.mem_filter.mpr
    refine ⟨(mem_lowerRosserBoundaryChains_iff hqs hqprime hqmin).2 ?_, ?_⟩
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

theorem lowerRosserBoundaryChainsFixedPairDepth0Density_succ
    (nu : ℕ → ℝ) {D q : ℕ} {P : Finset ℕ} (hqs : q ∉ P)
    (hqprime : q.Prime) (hprime : ∀ p ∈ P, p.Prime)
    (hqmin : ∀ p ∈ P, q ≤ p) (k : ℕ) :
    lowerRosserBoundaryChainsFixedPairDepth0Density nu D q P (k + 1) =
      ∑ p₀ ∈ P,
        ∑ p₁ ∈ P.filter (fun p₁ => p₁ < p₀ ∧ p₀ * p₁ ^ 3 < D),
          nu p₀ * nu p₁ *
            lowerRosserBoundaryChainsFixedPairDepth0Density nu
              (D ⌈/⌉ (p₀ * p₁)) q (P.filter (fun p => p < p₁)) k := by
  classical
  let A := (lowerRosserBoundaryChains D q P).filter
    (fun l => l.length = 2 * (k + 1) + 1)
  let B : Finset (Σ _p₀ : ℕ, Σ _p₁ : ℕ, List ℕ) :=
    P.sigma fun p₀ =>
      (P.filter (fun p₁ => p₁ < p₀ ∧ p₀ * p₁ ^ 3 < D)).sigma fun p₁ =>
        (lowerRosserBoundaryChains (D ⌈/⌉ (p₀ * p₁)) q
          (P.filter (fun p => p < p₁))).filter
            (fun xs => xs.length = 2 * k + 1)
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
      have hdecomp := (mem_lowerRosserBoundaryChains_fixedPairDepth0_succ_iff
        hqs hqprime hprime hqmin k).1 (by simpa [A] using hl)
      rcases hdecomp with ⟨p₀, hp₀, p₁, hp₁, h10, hhead, xs, rfl, hxs⟩
      simpa [encode, B, h10, hhead, hp₀, hp₁] using hxs
    · rintro ⟨p₀, p₁, xs⟩ hb
      simp only [B, Finset.mem_sigma, Finset.mem_filter] at hb
      exact (mem_lowerRosserBoundaryChains_fixedPairDepth0_succ_iff
        hqs hqprime hprime hqmin k).2
          ⟨p₀, hb.1, p₁, hb.2.1.1, hb.2.1.2.1, hb.2.1.2.2,
            xs, rfl, Finset.mem_filter.mpr hb.2.2⟩
    · intro l hl
      have hdecomp := (mem_lowerRosserBoundaryChains_fixedPairDepth0_succ_iff
        hqs hqprime hprime hqmin k).1 (by simpa [A] using hl)
      rcases hdecomp with ⟨p₀, hp₀, p₁, hp₁, h10, hhead, xs, rfl, hxs⟩
      rfl
    · rintro ⟨p₀, p₁, xs⟩ hb
      rfl
    · intro l hl
      have hdecomp := (mem_lowerRosserBoundaryChains_fixedPairDepth0_succ_iff
        hqs hqprime hprime hqmin k).1 (by simpa [A] using hl)
      rcases hdecomp with ⟨p₀, hp₀, p₁, hp₁, h10, hhead, xs, rfl, hxs⟩
      simp [encode, mul_assoc]
  rw [lowerRosserBoundaryChainsFixedPairDepth0Density]
  change ∑ l ∈ A, (l.map nu).prod = _
  rw [hsum]
  simp only [B, Finset.sum_sigma]
  simp_rw [lowerRosserBoundaryChainsFixedPairDepth0Density, Finset.mul_sum]

theorem upperRosserBoundaryChain_cons_cons_iff
    {D q p₀ p₁ : ℕ} {xs : List ℕ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) :
    UpperRosserBoundaryChain D q (p₀ :: p₁ :: xs) ↔
      p₁ < p₀ ∧ (∀ p ∈ xs, p < p₁) ∧ p₀ ^ 3 < D ∧
        UpperRosserBoundaryChain (D ⌈/⌉ (p₀ * p₁)) q xs := by
  have hc : 0 < p₀ * p₁ := Nat.mul_pos hp₀ hp₁
  constructor
  · rintro ⟨hsorted, heven, hprod, hprefix, hterminal⟩
    have hpw := List.sortedGT_iff_pairwise.mp hsorted
    simp only [List.pairwise_cons] at hpw
    refine ⟨hpw.1 p₁ (by simp), hpw.2.1, ?_, ?_⟩
    · have h := hprefix ⟨0, by simp⟩ (by simp)
      simpa using h
    · refine ⟨List.sortedGT_iff_pairwise.mpr hpw.2.2, ?_, ?_, ?_, ?_⟩
      · simpa [Nat.even_add] using heven
      · apply (lt_ceilDiv_iff_mul_lt_nat hc).2
        simpa [mul_assoc] using hprod
      · intro i hiEven
        let j : Fin (p₀ :: p₁ :: xs).length :=
          ⟨i.val + 2, by simp⟩
        have hjEven : Even j.val := hiEven.add (by norm_num)
        have h := hprefix j hjEven
        apply (lt_ceilDiv_iff_mul_lt_nat hc).2
        simpa [j, mul_assoc] using h
      · apply (ceilDiv_le_iff_le_mul hc).2
        simpa [mul_assoc] using hterminal
  · rintro ⟨h10, hxs1, hhead, hsorted, heven, hprod, hprefix, hterminal⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [List.sortedGT_iff_pairwise, List.pairwise_cons, List.pairwise_cons,
        ← List.sortedGT_iff_pairwise]
      constructor
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact h10
        · exact (hxs1 p hp).trans h10
      · exact ⟨hxs1, hsorted⟩
    · simpa [Nat.even_add] using heven
    · have h := (lt_ceilDiv_iff_mul_lt_nat hc).1 hprod
      simpa [mul_assoc] using h
    · intro i hiEven
      rcases i with ⟨i, hi⟩
      cases i with
      | zero => simpa using hhead
      | succ i =>
          cases i with
          | zero => simp at hiEven
          | succ i =>
              let j : Fin xs.length := ⟨i, by simp at hi; omega⟩
              have hjEven : Even j.val := by
                simpa [j, Nat.even_add] using hiEven
              have h := (lt_ceilDiv_iff_mul_lt_nat hc).1 (hprefix j hjEven)
              simpa [j, mul_assoc] using h
    · have h := (ceilDiv_le_iff_le_mul hc).1 hterminal
      simpa [mul_assoc] using h

end MathlibNt.SieveTheory.LinearSieve

end

-- Source: MathlibNt.SieveTheory.LowerSuzukiDiscreteBridge
section

open scoped Classical BigOperators
open Finset

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple

noncomputable def lowerSuzukiDiscreteKernel
    (S : BoundingSieve) (D z k q : ℕ) : ℝ :=
  lowerRosserBoundaryChainsFixedPairDepth0Density S.nu D q
    ((suzukiSupportedBelow S z).filter (fun p => q < p)) k

noncomputable def lowerSuzukiNormalizedLayer
    (S : BoundingSieve) (D w z k : ℕ) : ℝ :=
  suzukiPrimeSumNat S w z (lowerSuzukiDiscreteKernel S D z k)

theorem lowerSuzukiNormalizedLayer_eq_primeSum
    (S : BoundingSieve) (D w z k : ℕ) :
    lowerSuzukiNormalizedLayer S D w z k =
      ∑ q ∈ (suzukiSupportedBelow S z).filter (fun q => w ≤ q),
        S.nu q * suzukiSuffixRatio S z q *
          lowerSuzukiDiscreteKernel S D z k q := by
  rfl

private theorem lowerSuzuki_residualCarrier
    (S : BoundingSieve) {z q p₁ : ℕ} (hp₁z : p₁ < z) :
    ((suzukiSupportedBelow S z).filter (fun p => q < p)).filter
        (fun p => p < p₁) =
      (suzukiSupportedBelow S p₁).filter (fun p => q < p) := by
  ext p
  simp only [suzukiSupportedBelow, mem_filter]
  constructor
  · rintro ⟨⟨⟨hpS, hpz⟩, hqp⟩, hpp₁⟩
    exact ⟨⟨hpS, hpp₁⟩, hqp⟩
  · rintro ⟨⟨hpS, hpp₁⟩, hqp⟩
    exact ⟨⟨⟨hpS, hpp₁.trans hp₁z⟩, hqp⟩, hpp₁⟩

theorem lowerSuzukiDiscreteKernel_succ
    (S : BoundingSieve) {D z q : ℕ}
    (hq : q ∈ suzukiSupportedBelow S z) (k : ℕ) :
    lowerSuzukiDiscreteKernel S D z (k + 1) q =
      ∑ p₀ ∈ (suzukiSupportedBelow S z).filter (fun p => q < p),
        ∑ p₁ ∈ ((suzukiSupportedBelow S z).filter (fun p => q < p)).filter
            (fun p₁ => p₁ < p₀ ∧ p₀ * p₁ ^ 3 < D),
          S.nu p₀ * S.nu p₁ *
            lowerSuzukiDiscreteKernel S (D ⌈/⌉ (p₀ * p₁)) p₁ k q := by
  classical
  let P := (suzukiSupportedBelow S z).filter (fun p => q < p)
  have hqS : q ∈ S.prodPrimes.primeFactors := (mem_filter.mp hq).1
  have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hqS
  have hqnot : q ∉ P := by simp [P]
  have hprime : ∀ p ∈ P, p.Prime := by
    intro p hp
    exact Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_filter.mp hp).1).1
  have hqmin : ∀ p ∈ P, q ≤ p := by
    intro p hp
    exact (mem_filter.mp hp).2.le
  rw [lowerSuzukiDiscreteKernel]
  rw [lowerRosserBoundaryChainsFixedPairDepth0Density_succ
    S.nu hqnot hqprime hprime hqmin k]
  apply sum_congr rfl
  intro p₀ hp₀
  apply sum_congr rfl
  intro p₁ hp₁
  have hp₁P : p₁ ∈ P := (mem_filter.mp hp₁).1
  have hp₁z : p₁ < z := (mem_filter.mp (mem_filter.mp hp₁P).1).2
  rw [lowerSuzukiDiscreteKernel, lowerSuzuki_residualCarrier S hp₁z]

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiDiscreteParityRecurrence
section

open scoped Classical BigOperators
open Finset

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple

noncomputable def sourceDiscreteEuler (S : BoundingSieve) (z : ℕ) : ℝ :=
  ∏ p ∈ suzukiSupportedBelow S z, (1 - S.nu p)

def sourceParityIndices (N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (fun n => n % 2 = N % 2)

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiVnSemanticResolution
section

open scoped Classical BigOperators
open Finset

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple

def suzukiSourceOuterCarrier (n D z : ℕ) (P : Finset ℕ) : Finset ℕ :=
  (P.filter (fun p => p < z)).filter fun p =>
    D ≤ p ^ (n + 2) ∧ (Odd n → p ^ 3 < D)

noncomputable def suzukiSourceV (S : BoundingSieve) : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 0
  | 1, D, z =>
      ∑ p ∈ (suzukiSupportedBelow S z).filter (fun p => D ≤ p ^ 3),
        S.nu p * sourceDiscreteEuler S p
  | n + 2, D, z =>
      ∑ p ∈ suzukiSourceOuterCarrier (n + 2) D z S.prodPrimes.primeFactors,
        S.nu p * suzukiSourceV S (n + 1) (D ⌈/⌉ p) p

@[simp] theorem suzukiSourceV_one (S : BoundingSieve) (D z : ℕ) :
    suzukiSourceV S 1 D z =
      ∑ p ∈ (suzukiSupportedBelow S z).filter (fun p => D ≤ p ^ 3),
        S.nu p * sourceDiscreteEuler S p := rfl

theorem suzukiSourceV_succ_of_pos
    (S : BoundingSieve) {n : ℕ} (hn : 0 < n) (D z : ℕ) :
    suzukiSourceV S (n + 1) D z =
      ∑ p ∈ suzukiSourceOuterCarrier (n + 1) D z S.prodPrimes.primeFactors,
        S.nu p * suzukiSourceV S n (D ⌈/⌉ p) p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rfl

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144ActualRecurrence
section

open scoped Classical BigOperators
open Finset

namespace MathlibNt.SieveTheory

open SwitchingPrinciple

noncomputable def suzukiActualT (S : BoundingSieve) : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 0
  | 1, D, z => suzukiSourceV S 1 D z
  | n + 2, D, z => suzukiSourceV S (n + 2) D z + suzukiActualT S n D z

@[simp] theorem suzukiActualT_one (S : BoundingSieve) (D z : ℕ) :
    suzukiActualT S 1 D z = suzukiSourceV S 1 D z := rfl

@[simp] theorem suzukiActualT_add_two (S : BoundingSieve) (n D z : ℕ) :
    suzukiActualT S (n + 2) D z =
      suzukiSourceV S (n + 2) D z + suzukiActualT S n D z := rfl

def suzukiActualParityCarrier (N : ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter fun n => 1 ≤ n ∧ n % 2 = N % 2

theorem suzukiActualT_eq_parity_sum (S : BoundingSieve) (N D z : ℕ) :
    suzukiActualT S N D z =
      ∑ n ∈ suzukiActualParityCarrier N, suzukiSourceV S n D z := by
  induction N using Nat.twoStepInduction with
  | zero =>
      symm
      apply Finset.sum_eq_zero
      intro n hn
      simp [suzukiActualParityCarrier] at hn
      omega
  | one =>
      have hc : suzukiActualParityCarrier 1 = {1} := by
        ext n
        simp [suzukiActualParityCarrier]
        omega
      rw [hc]
      simp
  | more n ih ih1 =>
      rw [suzukiActualT_add_two, ih]
      simp only [suzukiActualParityCarrier, Finset.sum_filter,
        Finset.sum_range_succ]
      have hsame : (n + 2) % 2 = n % 2 := by omega
      have hflip : (n + 1) % 2 ≠ n % 2 := by omega
      simp [hsame, hflip]
      ring

theorem suzukiSourceV_eq_zero_of_pow_le_allDepth
    (S : BoundingSieve) (n D z : ℕ) (hzD : z ^ (n + 2) ≤ D) :
    suzukiSourceV S n D z = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
      cases n with
      | zero =>
          rw [suzukiSourceV_one]
          apply Finset.sum_eq_zero
          intro p hp
          simp only [Finset.mem_filter] at hp
          rcases hp with ⟨hpSupport, hDp⟩
          have hpSupport' :
              (p ∈ S.prodPrimes.primeFactors) ∧ p < z := by
            simpa [suzukiSupportedBelow] using hpSupport
          have hpz : p < z := hpSupport'.2
          have hpow : p ^ 3 < z ^ 3 := Nat.pow_lt_pow_left hpz (by omega)
          have hzD' : z ^ 3 ≤ D := by simpa using hzD
          exfalso
          exact (not_lt_of_ge hDp) (hpow.trans_le hzD')
      | succ n =>
          rw [suzukiSourceV_succ_of_pos S (by omega : 0 < n + 1)]
          apply Finset.sum_eq_zero
          intro p hp
          simp only [suzukiSourceOuterCarrier, Finset.mem_filter] at hp
          rcases hp with ⟨⟨hpP, hpz⟩, hDp, _⟩
          have hpow : p ^ ((n + 2) + 2) < z ^ ((n + 2) + 2) :=
            Nat.pow_lt_pow_left hpz (by omega)
          have hzD' : z ^ ((n + 2) + 2) ≤ D := by
            convert hzD using 1
          exfalso
          exact (not_lt_of_ge hDp) (hpow.trans_le hzD')

theorem suzukiSourceV_succ_eq_unrestricted
    (S : BoundingSieve) {n D z : ℕ} (hn : 0 < n)
    (hOddBoundary : Odd (n + 1) → z ^ 3 ≤ D) :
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
    have hp2 : 2 ≤ p := hpPrime.two_le
    have hp0 : 0 < p := by omega
    have hUpper : Odd (n + 1) → p ^ 3 < D := by
      intro hodd
      have hpz3 : p ^ 3 < z ^ 3 := Nat.pow_lt_pow_left hpz (by omega)
      exact hpz3.trans_le (hOddBoundary hodd)
    have hLowerFails : ¬ D ≤ p ^ ((n + 1) + 2) := by
      intro hLower
      apply hpNotCarrier
      simp only [suzukiSourceOuterCarrier, Finset.mem_filter]
      exact ⟨⟨hpSupport'.1, hpz⟩,
        hLower, hUpper⟩
    have hpowD : p ^ (n + 3) < D := by
      have := Nat.lt_of_not_ge hLowerFails
      convert this using 1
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

noncomputable def suzukiSigmaZero
    (S : BoundingSieve) (N D z : ℕ) (a : ℝ) : ℝ :=
  ∑ p ∈ (suzukiSupportedBelow S z).filter (fun p : ℕ => (p : ℝ) < a),
    S.nu p * suzukiActualT S (N - 1) (D ⌈/⌉ p) p

noncomputable def suzukiSigmaOne
    (S : BoundingSieve) (N D z : ℕ) (a b : ℝ) : ℝ :=
  ∑ p ∈ (suzukiSupportedBelow S z).filter
      (fun p : ℕ => a ≤ (p : ℝ) ∧ (p : ℝ) < b),
    S.nu p * suzukiActualT S (N - 1) (D ⌈/⌉ p) p

noncomputable def suzukiSigmaTwo
    (S : BoundingSieve) (N D z : ℕ) (b : ℝ) : ℝ :=
  ∑ p ∈ (suzukiSupportedBelow S z).filter (fun p : ℕ => b ≤ (p : ℝ)),
    S.nu p * suzukiActualT S (N - 1) (D ⌈/⌉ p) p

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiSection14LegalDomainBridge
section

open scoped Classical BigOperators
open Finset

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple

theorem suzukiSourceV_eq_zero_of_pow_le
    (S : BoundingSieve) {n D z : ℕ} (hn : 1 ≤ n) (hzD : z ^ (n + 2) ≤ D) :
    suzukiSourceV S n D z = 0 := by
  classical
  cases n with
  | zero => omega
  | succ n =>
      cases n with
      | zero =>
          rw [suzukiSourceV_one]
          norm_num at hzD
          apply sum_eq_zero
          intro p hp
          have hmem := mem_filter.mp hp
          have hpz : p < z := (mem_filter.mp hmem.1).2
          have hp3z3 : p ^ 3 < z ^ 3 := Nat.pow_lt_pow_left hpz (by norm_num)
          omega
      | succ n =>
          rw [suzukiSourceV_succ_of_pos S (by omega)]
          apply sum_eq_zero
          intro p hp
          have hcarrier := mem_filter.mp hp
          have hpz : p < z := (mem_filter.mp hcarrier.1).2
          have hDpow : D ≤ p ^ (n + 4) := by
            simpa [Nat.add_assoc] using hcarrier.2.1
          have hzD' : z ^ (n + 4) ≤ D := by
            simpa [Nat.add_assoc] using hzD
          have hpPow : p ^ (n + 4) < z ^ (n + 4) :=
            Nat.pow_lt_pow_left hpz (by omega)
          omega

theorem suzukiSourceV_inner_eq_zero_of_outer_lower_fails
    (S : BoundingSieve) {n D p : ℕ} (hn : 1 ≤ n) (hp : 0 < p)
    (hfail : ¬ D ≤ p ^ (n + 3)) :
    suzukiSourceV S n (D ⌈/⌉ p) p = 0 := by
  apply suzukiSourceV_eq_zero_of_pow_le S hn
  by_contra h
  have hceil : D ⌈/⌉ p ≤ p ^ (n + 2) := Nat.le_of_not_ge h
  have hDmul : D ≤ p * p ^ (n + 2) :=
    (ceilDiv_le_iff_le_mul hp).1 hceil
  have hpow : p * p ^ (n + 2) = p ^ (n + 3) := by ring
  apply hfail
  simpa [hpow] using hDmul

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLowerDepthFourMass
section

open scoped Classical BigOperators
open Finset

namespace MathlibNt.SieveTheory

open SwitchingPrinciple

private theorem supportedBelow_pos {S : BoundingSieve} {z p : ℕ}
    (hp : p ∈ suzukiSupportedBelow S z) : 0 < p := by
  have hpP : p ∈ S.prodPrimes.primeFactors :=
    (Finset.mem_filter.mp hp).1
  exact (Nat.prime_of_mem_primeFactors hpP).pos

theorem suzukiSourceV_odd_succ_eq_upper_only
    (S : BoundingSieve) {n D z : ℕ} (hn : 0 < n) (hodd : Odd (n + 1)) :
    suzukiSourceV S (n + 1) D z =
      ∑ p ∈ (suzukiSupportedBelow S z).filter (fun p => p ^ 3 < D),
        S.nu p * suzukiSourceV S n (D ⌈/⌉ p) p := by
  rw [suzukiSourceV_succ_of_pos S hn]
  apply Finset.sum_subset
  · intro p hp
    simp only [suzukiSourceOuterCarrier, Finset.mem_filter] at hp ⊢
    refine ⟨?_, hp.2.2 hodd⟩
    simpa [suzukiSupportedBelow] using hp.1
  · intro p hpUpper hpNotCarrier
    have hpSupport : p ∈ suzukiSupportedBelow S z :=
      (Finset.mem_filter.mp hpUpper).1
    have hpPos := supportedBelow_pos hpSupport
    have hUpper : p ^ 3 < D := (Finset.mem_filter.mp hpUpper).2
    have hLowerFails : ¬ D ≤ p ^ ((n + 1) + 2) := by
      intro hLower
      apply hpNotCarrier
      simp only [suzukiSourceOuterCarrier, Finset.mem_filter]
      exact ⟨Finset.mem_filter.mp hpSupport, hLower, fun _ => hUpper⟩
    have hvanish : p ^ (n + 2) ≤ D ⌈/⌉ p := by
      by_contra h
      have hceil : D ⌈/⌉ p < p ^ (n + 2) := Nat.lt_of_not_ge h
      have hmul : p * (D ⌈/⌉ p) < p * p ^ (n + 2) :=
        (Nat.mul_lt_mul_left hpPos).2 hceil
      have hDceil : D ≤ p * (D ⌈/⌉ p) :=
        (ceilDiv_le_iff_le_mul hpPos).1 le_rfl
      have hpowsucc : p * p ^ (n + 2) = p ^ ((n + 1) + 2) := by
        calc
          p * p ^ (n + 2) = p ^ (n + 2) * p := Nat.mul_comm _ _
          _ = p ^ ((n + 2) + 1) := (pow_succ _ _).symm
          _ = p ^ ((n + 1) + 2) := rfl
      rw [hpowsucc] at hmul
      exact hLowerFails (hDceil.trans hmul.le)
    rw [suzukiSourceV_eq_zero_of_pow_le S hn hvanish, mul_zero]

noncomputable def lowerRosserBoundaryLayerMass (S : BoundingSieve) :
    ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 0
  | 1, D, z =>
      ∑ q ∈ (suzukiSupportedBelow S z).filter (fun q => D ≤ q ^ 3),
        S.nu q * sourceDiscreteEuler S q
  | n + 2, D, z =>
      ∑ p ∈ if Odd (n + 2) then
          (suzukiSupportedBelow S z).filter (fun p => p ^ 3 < D)
        else suzukiSupportedBelow S z,
        S.nu p * lowerRosserBoundaryLayerMass S (n + 1) (D ⌈/⌉ p) p

theorem suzukiSourceV_eq_lowerRosserBoundaryLayerMass
    (S : BoundingSieve) (n D z : ℕ) (hn : 0 < n) :
    suzukiSourceV S n D z = lowerRosserBoundaryLayerMass S n D z := by
  induction n using Nat.strong_induction_on generalizing D z with
  | ind n ih =>
      cases n with
      | zero => omega
      | succ n =>
          cases n with
          | zero => simp [lowerRosserBoundaryLayerMass, suzukiSourceV_one]
          | succ n =>
              have hstep (prime : ℕ) :
                  suzukiSourceV S (n + 1) (D ⌈/⌉ prime) prime =
                    lowerRosserBoundaryLayerMass S (n + 1) (D ⌈/⌉ prime) prime :=
                ih (n + 1) (by omega) (D ⌈/⌉ prime) prime (by omega)
              by_cases hodd : Odd (n + 2)
              · rw [suzukiSourceV_odd_succ_eq_upper_only S (by omega) hodd]
                simp only [lowerRosserBoundaryLayerMass, if_pos hodd, hstep]
              · rw [suzukiSourceV_succ_eq_unrestricted S (by omega)
                    (fun h => (hodd h).elim)]
                simp only [lowerRosserBoundaryLayerMass, if_neg hodd, hstep]

noncomputable def lowerRosserEvenBoundaryLayerMass
    (S : BoundingSieve) (m D z : ℕ) : ℝ :=
  lowerRosserBoundaryLayerMass S (2 * (m + 1)) D z

theorem suzukiSourceV_even_eq_lowerRosserEvenBoundaryLayerMass
    (S : BoundingSieve) (m D z : ℕ) :
    suzukiSourceV S (2 * (m + 1)) D z =
      lowerRosserEvenBoundaryLayerMass S m D z := by
  unfold lowerRosserEvenBoundaryLayerMass
  exact suzukiSourceV_eq_lowerRosserBoundaryLayerMass S _ D z (by omega)

theorem suzukiActualT_even_eq_sum_lowerRosserEvenBoundaryLayerMass
    (S : BoundingSieve) (m D z : ℕ) :
    suzukiActualT S (2 * m) D z =
      ∑ k ∈ Finset.range m, lowerRosserEvenBoundaryLayerMass S k D z := by
  induction m with
  | zero => simp [suzukiActualT]
  | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 2 by omega,
        suzukiActualT_add_two,
        show 2 * m + 2 = 2 * (m + 1) by omega,
        suzukiSourceV_even_eq_lowerRosserEvenBoundaryLayerMass,
        ih]
      simp [Finset.sum_range_succ, add_comm]

end MathlibNt.SieveTheory

end
