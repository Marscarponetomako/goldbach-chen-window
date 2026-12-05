import MidpointTheta

/-!
# Timofeev's fixed-position estimate at the midpoint
SPDX-License-Identifier: MIT

The published distribution estimate (Math. USSR-Izv. 30 (1988), 315–335,
doi:10.1070/IM1988v030n02ABEH001013) is an explicit proposition below.
The specialization, logarithmic losses and endpoint identifications are proved here.
-/
namespace MidpointSeed
open Finset Filter MidpointRows MidpointWindow
open scoped Classical
noncomputable section

def intervalPsi (u h : ℝ) (m : ℕ) (a : ZMod m) : ℝ :=
  ∑ t ∈ (Ioc ⌊u⌋₊ ⌊u+h⌋₊).filter (fun t : ℕ => (t : ZMod m) = a),
    ArithmeticFunction.vonMangoldt t

/-- Envelope formulation of the published estimate, restricted to integer
outer scales x. The same modulus envelope handles every position and class. -/
def TimofeevEstimate : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ y : ℝ,
    (x:ℝ)^(3/5:ℝ)*(Real.log x)^(2*(A+64)+1) ≤ y → y ≤ x →
    ∀ Q : ℕ, (Q:ℝ) ≤ y/(Real.sqrt x*(Real.log x)^(A+64)) →
    ∃ E : ℕ → ℝ, (∀ m, 0 ≤ E m) ∧
      (∀ m, 0 < m → m ≤ Q → ∀ a : ZMod m, IsUnit a → ∀ u v : ℝ,
        (x:ℝ)/2 ≤ u → u ≤ x → 0 ≤ v → v ≤ y →
        |intervalPsi u v m a - v/(m.totient:ℝ)| ≤ E m) ∧
      (∑ m ∈ Icc 1 Q, E m) ≤ C*y/(Real.log x)^A

def seedLevel (B : ℝ) (N : ℕ) : ℕ :=
  ⌊(N:ℝ)^c / (64*(Real.log N)^(2*B+67))⌋₊

theorem window_bounds {N : ℕ} (hN : 1 ≤ N) :
    (N:ℝ)/2 ≤ windowLeft N ∧ windowLeft N+windowLength N ≤ N ∧
    0 ≤ windowLength N ∧ (N:ℝ)^theta/8 ≤ windowLength N := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hH : H N ≤ N := Nat.ceil_le.mpr ((Real.rpow_le_rpow_of_exponent_le hn
    (by norm_num [theta] : theta ≤ 1)).trans_eq (Real.rpow_one _))
  have hh : (H N:ℝ) ≤ N := by exact_mod_cast hH
  have hl : (N:ℝ)^theta ≤ H N := Nat.le_ceil _
  have hz : (0:ℝ) ≤ H N := by positivity
  unfold windowLeft windowLength
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem intervalPsi_midpoint {N : ℕ} (hN : 1 ≤ N) (m : ℕ) (a : ZMod m) :
    intervalPsi (windowLeft N) (windowLength N) m a = psiClass N m a := by
  have hb := window_bounds hN
  have hx : 0 ≤ windowLeft N := le_trans (by positivity) hb.1
  have hy : 0 ≤ windowLeft N + windowLength N := add_nonneg hx hb.2.2.1
  unfold intervalPsi psiClass
  congr 1
  ext t
  simp only [mem_filter,mem_Ioc,mem_range,Nat.floor_lt hx,Nat.le_floor_iff hy]
  have ends : inWindow N t ↔ windowLeft N < t ∧ (t:ℝ) ≤ windowLeft N+windowLength N := by
    unfold inWindow windowLeft windowLength
    constructor <;> rintro ⟨a,b⟩ <;> exact ⟨a,by linarith⟩
  rw [ends]
  constructor
  · rintro ⟨⟨hl,hu⟩,ha⟩
    have ht : t ≤ N := by exact_mod_cast hu.trans hb.2.1
    exact ⟨by omega,⟨hl,hu⟩,ha⟩
  · rintro ⟨_,⟨hl,hu⟩,ha⟩
    exact ⟨⟨hl,hu⟩,ha⟩

/-- Every fixed exponent strictly below c is eventually covered, including
the extra unit needed when converting the floor to a real bound. -/
theorem seedLevel_covers (B t : ℝ) (ht : t < c) (h₀ : 0 ≤ t) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)^t ≤ seedLevel B N := by
  have hs := (isLittleO_log_rpow_rpow_atTop (2*B+67) (sub_pos.mpr ht)).comp_tendsto
    tendsto_natCast_atTop_atTop
  filter_upwards [hs.def (show (0:ℝ)<1/128 by norm_num),eventually_ge_atTop (2:ℕ)] with N hs hN
  have hn : (1:ℝ) < N := by exact_mod_cast hN
  have hpos : (0:ℝ) < N := by linarith
  have hL := Real.log_pos hn
  have hP := Real.rpow_pos_of_pos hL (2*B+67)
  change ‖(Real.log N)^(2*B+67)‖ ≤ 1/128*‖(N:ℝ)^(c-t)‖ at hs
  rw [Real.norm_of_nonneg hP.le,Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)] at hs
  have ht' := Real.one_le_rpow hn.le h₀
  have hprod := mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg hpos.le t)
  rw [mul_assoc,← Real.rpow_add hpos,sub_add_cancel] at hprod
  have hratio : 2*(N:ℝ)^t ≤ (N:ℝ)^c/(64*(Real.log N)^(2*B+67)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [hprod]
  have hf := Nat.lt_floor_add_one ((N:ℝ)^c/(64*(Real.log N)^(2*B+67)))
  change (N:ℝ)^t ≤ (⌊(N:ℝ)^c/(64*(Real.log N)^(2*B+67))⌋₊:ℝ)
  linarith

theorem modulus_budget (B : ℝ) (hB : 0 ≤ B) :
    ∀ᶠ N : ℕ in atTop, ∀ (q : ℕ) [Fact q.Prime], eligible B N q →
      let Q := q*seedLevel B N
      (Q:ℝ) ≤ windowLength N/(Real.sqrt N*(Real.log N)^(B+67)) ∧
      ((Q+1:ℕ):ℝ) ≤ windowLength N/(2*Real.sqrt N*(Real.log N)^(B+4)) ∧ Q ≤ N := by
  have hl := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  filter_upwards [hl,seedLevel_covers B 0 (by norm_num [c]) le_rfl,
    eventually_ge_atTop (2:ℕ)] with N hl hD hN
  intro q inst he
  let L := Real.log N
  have hn : (1:ℝ) < N := by exact_mod_cast hN
  have hp : (0:ℝ) < N := by linarith
  have hL : 0 < L := Real.log_pos hn
  have hL₁ : 1 ≤ L := by change 2 ≤ L at hl; linarith
  have hq := he.2.1
  have hcut : (seedLevel B N:ℝ) ≤ (N:ℝ)^c/(64*L^(2*B+67)) := Nat.floor_le (by positivity)
  have hP := Real.rpow_pos_of_pos hL B
  have hQ := Real.rpow_pos_of_pos hL (B+67)
  have hT := Real.rpow_pos_of_pos hL (B+4)
  have hS := Real.sqrt_pos.mpr hp
  have hid : L^(2*B+67) = L^B*L^(B+67) := by rw [← Real.rpow_add hL]; congr 1; ring
  have hm := mul_le_mul hq hcut (Nat.cast_nonneg _) hP.le
  change (q:ℝ)*(seedLevel B N:ℝ) ≤ L^B*((N:ℝ)^c/(64*L^(2*B+67))) at hm
  rw [hid,show L^B*((N:ℝ)^c/(64*(L^B*L^(B+67)))) = (N:ℝ)^c/(64*L^(B+67)) by field_simp] at hm
  have hpow : (N:ℝ)^c * Real.sqrt N = (N:ℝ)^theta := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hp]; congr 1; norm_num [theta,c]
  have hw := window_bounds (show 1 ≤ N by omega)
  have hx : (q:ℝ)*(seedLevel B N:ℝ)*(Real.sqrt N*L^(B+67)) ≤ windowLength N/8 := by
    calc
      _ ≤ ((N:ℝ)^c/(64*L^(B+67)))*(Real.sqrt N*L^(B+67)) :=
        mul_le_mul_of_nonneg_right hm (by positivity)
      _ = (N:ℝ)^theta/64 := by rw [← hpow]; field_simp
      _ ≤ _ := by linarith only [hw.2.2.2]
  have hnon : 0 ≤ windowLength N := hw.2.2.1
  have hlq : 1 ≤ (q:ℝ)*(seedLevel B N:ℝ) := by
    rw [Real.rpow_zero] at hD
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ q by have := he.1; omega)) hD
  have hmore := Real.rpow_le_rpow_of_exponent_le hL₁ (show B+4 ≤ B+67 by linarith)
  have hsmall := mul_le_mul_of_nonneg_left hmore (mul_nonneg (by positivity : 0 ≤ (q:ℝ)*(seedLevel B N:ℝ)) hS.le)
  dsimp only
  push_cast
  refine ⟨(le_div_iff₀ (mul_pos hS hQ)).mpr (by linarith only [hx,hnon]),?_,?_⟩
  · apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ (2*((q:ℝ)*(seedLevel B N:ℝ)))*(2*Real.sqrt N*L^(B+4)) :=
        mul_le_mul_of_nonneg_right (by linarith only [hlq]) (by positivity)
      _ ≤ 4*((q:ℝ)*(seedLevel B N:ℝ)*(Real.sqrt N*L^(B+67))) := by
        linarith only [hsmall]
      _ ≤ _ := by linarith only [hx,hnon]
  · have h1 : 1 ≤ Real.sqrt N*L^(B+67) := one_le_mul_of_one_le_of_one_le
          (Real.one_le_sqrt.mpr hn.le) (Real.one_le_rpow hL₁ (by linarith))
    have hh := le_mul_of_one_le_right (by positivity : 0 ≤ (q:ℝ)*(seedLevel B N:ℝ)) h1
    have hbound : (q:ℝ)*(seedLevel B N:ℝ) ≤ (N:ℝ) := by
      have := hw.2.1
      have := hw.1
      linarith only [hh,hx,hw.2.1,hw.1,hp,hnon]
    exact_mod_cast hbound

theorem thetaMean_at_seedLevel (tim : TimofeevEstimate) {B : ℝ} (hB : 0 ≤ B) :
    ThetaMean B (seedLevel B) := by
  obtain ⟨C,hC,hTim⟩ := tim (B+3) (by linarith)
  have hs := (isLittleO_log_rpow_rpow_atTop (2*((B+3)+64)+1)
    (show (0:ℝ)<theta-3/5 by norm_num [theta])).comp_tendsto tendsto_natCast_atTop_atTop
  have hAdm : ∀ᶠ N : ℕ in atTop,
      (N:ℝ)^(3/5:ℝ)*(Real.log N)^(2*((B+3)+64)+1) ≤ windowLength N := by
    filter_upwards [hs.def (show (0:ℝ)<1/8 by norm_num),eventually_ge_atTop (2:ℕ)] with N ht hn
    have hx : (1:ℝ)<N := by exact_mod_cast hn
    have hp : (0:ℝ)<N := by linarith
    change ‖(Real.log N)^(2*((B+3)+64)+1)‖ ≤ 1/8*‖(N:ℝ)^(theta-3/5)‖ at ht
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_pos hx).le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)] at ht
    have hv := mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg hp.le (3/5:ℝ))
    rw [mul_assoc,←Real.rpow_add hp,sub_add_cancel] at hv
    linarith only [hv,(window_bounds (show 1 ≤ N by omega)).2.2.2]
  apply thetaMean_of_psiMean
  · refine ⟨C,hC,?_⟩
    filter_upwards [hTim,hAdm,modulus_budget B hB,eventually_ge_atTop (1:ℕ)] with N h hlen hb hn
    intro _ q inst hq
    have hw := window_bounds hn
    have hy : windowLength N ≤ N := by linarith [hw.1,hw.2.1,show (0:ℝ) ≤ N by positivity]
    obtain ⟨E,hE,hpoint,hsum⟩ := h _ hlen hy (q*seedLevel B N) (by
      rw [show B+3+64=B+67 by ring]; exact (hb q hq).1)
    refine ⟨fun m => if m=0 then 0 else E m,fun m => by by_cases h : m=0 <;> simp [h,hE],?_,?_⟩
    · intro m hm hmq a ha
      simp only [hm.ne',ite_false]
      rw [← intervalPsi_midpoint hn]
      exact hpoint m hm hmq a ha _ _ hw.1 (by linarith [hw.2.1,hw.2.2.1]) hw.2.2.1 le_rfl
    · have hh : (range (q*seedLevel B N+1)).filter (fun m => m ≠ 0) = Icc 1 (q*seedLevel B N) := by
        ext m; simp only [mem_filter,mem_range,mem_Icc]; omega
      rw [← hh,Finset.sum_filter] at hsum
      simpa only [ite_not] using hsum
  · filter_upwards [modulus_budget B hB] with N h
    exact fun q _ hq => (h q hq).2.1

#print axioms intervalPsi_midpoint
#print axioms seedLevel_covers
#print axioms thetaMean_at_seedLevel
end
end MidpointSeed
