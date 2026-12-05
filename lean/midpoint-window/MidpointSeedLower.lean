import MidpointEuler
import MidpointSharpRosser

/-! # Sharp seed main term and its fixed-window distribution input -/
namespace MidpointSeed
open Finset Filter MidpointWindow MidpointRows
open scoped Topology Classical
noncomputable section

private def scaleLimit := Real.exp (-Real.eulerMascheroniConstant)/x₀

private theorem inner_parameters {r : ℝ} (hr : 0<r) (hr' : r<direct x₀) :
    ∃ s ε : ℝ, 2≤s ∧ s≤4 ∧ x₀*s<c ∧ 0<ε ∧ 0<firstFactor s-ε ∧
      r<(firstFactor s-ε)*scaleLimit := by
  let v := c/x₀
  have hx : 0<x₀ := by norm_num [x₀]
  have h₂ : 2<v := by norm_num [v,c,x₀]
  have h₄ : v<4 := by norm_num [v,c,x₀]
  have hscale : 0<scaleLimit := div_pos (Real.exp_pos _) hx
  have hid : firstFactor v * scaleLimit = direct x₀ := by
    unfold firstFactor scaleLimit direct
    rw [show v-1=(c-x₀)/x₀ by dsimp [v]; field_simp, Real.exp_neg]
    dsimp [v]
    field_simp [hx.ne',show c≠0 by norm_num [c],(Real.exp_pos _).ne']
  have hcont : ContinuousAt (fun s => firstFactor s*scaleLimit) v := by
    unfold firstFactor
    fun_prop (disch := first | linarith | positivity)
  have hne : ∀ᶠ s : ℝ in 𝓝[<] v, r<firstFactor s*scaleLimit :=
    (hcont.continuousWithinAt.tendsto).eventually_const_lt (hid.symm ▸ hr')
  have hb : ∀ᶠ s : ℝ in 𝓝[<] v, 2<s :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_const_lt h₂
  obtain ⟨s,hh,h₂s,hsv⟩ := (hne.and (hb.and self_mem_nhdsWithin)).exists
  change s<v at hsv
  let ε := (firstFactor s-r/scaleLimit)/2
  have h₁ : r/scaleLimit<firstFactor s := (div_lt_iff₀ hscale).mpr hh
  have hzero := div_pos hr hscale
  refine ⟨s,ε,h₂s.le,(hsv.trans h₄).le,?_,by dsimp [ε]; linarith,
    by dsimp [ε]; linarith,?_⟩
  · have := (lt_div_iff₀ hx).mp hsv
    linarith
  · apply (div_lt_iff₀ hscale).mp
    dsimp [ε]; linarith

private theorem lower_mass {N : ℕ} (hN : 4≤N) :
    windowLength N/Real.log N ≤ primeMass N := by
  have hb := window_bounds (show 1≤N by omega)
  have hn : (4:ℝ)≤N := by exact_mod_cast hN
  have hy : 1<windowLeft N+windowLength N := by linarith only [hb.1,hb.2.2.1,hn]
  apply le_trans _ (mass_bounds hN).1
  exact div_le_div_of_nonneg_left hb.2.2.1 (Real.log_pos hy)
    (Real.log_le_log (by linarith) hb.2.1)

private theorem bq_upper {N q : ℕ} [Fact q.Prime] (h : 7≤q) : bq N q ≤ 2 := by
  have hh : (7:ℝ)≤q := by exact_mod_cast h
  have hc : (allowed N q).card ≤ q := (Finset.card_le_univ _).trans_eq (ZMod.card q)
  unfold bq
  apply (div_le_iff₀ (by linarith)).mpr
  have : ((allowed N q).card:ℝ) ≤ q := by exact_mod_cast hc
  linarith

theorem sharp_seed_main (B : ℝ) {δ : ℝ} (hδ : 0<δ) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ (q : ℕ) [Fact q.Prime], eligible B N q →
      (bq N q*direct x₀-δ)*U N ≤ seedMain N q (seedLevel B N) := by
  have hd : 0<direct x₀ := by
    unfold direct
    exact mul_pos (by norm_num [c]) (Real.log_pos (by norm_num [c,x₀]))
  let r := max (direct x₀/2) (direct x₀-δ/2)
  have hr : 0<r := lt_of_lt_of_le (half_pos hd) (le_max_left ..)
  have hr' : r<direct x₀ := max_lt (by linarith) (by linarith)
  obtain ⟨s,ε,hs,h₄,hsc,hε,hF,hle⟩ := inner_parameters hr hr'
  have heul := (eulerScale_limit.const_mul (firstFactor s-ε)).eventually_const_lt hle
  filter_upwards [normalized_euler B,density_lower B hs h₄ hsc hε,heul,
    eventually_ge_atTop (4:ℕ)] with N he hv ht hN
  intro even q inst hq
  have hV : 0 ≤ ∏ p ∈ activePrimes N q, localFactor p := by
    apply prod_nonneg
    intro p hp
    have hh : (2:ℝ)<p := by exact_mod_cast (mem_filter.mp (mem_filter.mp hp).1).2
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
  have hL : 0<Real.log N := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hh := (window_bounds (show 1≤N by omega)).2.2.1
  have hb := bq_lower N q hq.1
  have hb' : 0≤bq N q := by linarith
  have hb₂ := bq_upper (N:=N) hq.1
  have hU := (U_pos (show 2≤N by omega)).le
  have hu : bq N q*direct x₀-δ ≤ bq N q*r := by
    have h := mul_le_mul_of_nonneg_left (le_max_right (direct x₀/2) (direct x₀-δ/2)) hb'
    dsimp only [r]
    nlinarith only [h,mul_nonneg (sub_nonneg.mpr hb₂) hδ.le]
  have hA : 0 ≤ ((allowed N q).card:ℝ)/((q-1:ℕ):ℝ) := by positivity
  have hmass := lower_mass hN
  have hm := mul_le_mul_of_nonneg_left hmass hA
  have hpos : 0≤((allowed N q).card:ℝ)/((q-1:ℕ):ℝ)*primeMass N :=
    (mul_nonneg hA (div_nonneg hh hL.le)).trans hm
  have he' := mul_le_mul_of_nonneg_right (he q hq)
    (mul_nonneg hF.le (div_nonneg hh (sq_nonneg (Real.log N))))
  change r < (firstFactor s-ε)*eulerScale N at ht
  calc
    _ ≤ (bq N q*r)*U N := mul_le_mul_of_nonneg_right hu hU
    _ ≤ (bq N q*((firstFactor s-ε)*eulerScale N))*U N :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.le hb') hU
    _ = (bq N q*singularSeries N*eulerScale N)*((firstFactor s-ε)*(windowLength N/(Real.log N)^2)) := by
      unfold U windowLength; ring
    _ ≤ _ := he'
    _ = ((((allowed N q).card:ℝ)/((q-1:ℕ):ℝ))*(windowLength N/Real.log N))*
          ((firstFactor s-ε)*(∏ p ∈ activePrimes N q, localFactor p)) := by
      field_simp [hL.ne']
    _ ≤ _ := mul_le_mul hm (hv even q) (mul_nonneg hF.le hV) hpos
    _ = seedMain N q (seedLevel B N) := by rw [seedMain_factor]; ring

/-- The complete seed deduction with the published analytic theorem exposed
as its sole external mathematical input. -/
theorem seedLower_of_timofeev (tim : TimofeevEstimate) {B : ℝ} (hB : 0≤B) : SeedLower B := by
  apply seedLower_of_main_and_theta (level := seedLevel B)
  · exact seedLevel_covers B x₀ (by norm_num [c,x₀]) (by norm_num [x₀])
  · filter_upwards [modulus_budget B hB] with N h
    intro q inst hq; exact (h q hq).2.2
  · exact fun _ he => sharp_seed_main B he
  · exact thetaMean_at_seedLevel tim hB

/-- Published fixed-window distribution and the explicit debit suffice for
the paper's signed lower bound, uniformly over its cutoff range. -/
theorem signed_window_of_timofeev_and_debit (tim : TimofeevEstimate) {B : ℝ}
    (hB : 0<B) (hd : DebitUpper B) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → ∀ (q : ℕ) [Fact q.Prime], eligible B N q →
      ∀ y : ℝ, k ≤ y → y ≤ yStar → (515/10^7 : ℝ)*bq N q*U N ≤ (F N q y : ℝ) :=
  signed_window_of_sieve_bounds hB (seedLower_of_timofeev tim hB.le) hd

#print axioms signed_window_of_timofeev_and_debit
#print axioms sharp_seed_main
#print axioms seedLower_of_timofeev
end
end MidpointSeed
