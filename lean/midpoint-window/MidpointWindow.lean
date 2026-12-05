import MidpointGrid
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# Signed midpoint window — Zenodo 24854295, Theorem 1
Copyright 2026 Yanhao Huang and Contributors from the Goldbach Open Conjecture.
SPDX-License-Identifier: MIT

The parameter N is an integer and both endpoints of the window are real.
The analytic row estimate in §§2–4 and the comparison of the real integral
with the directed grid in §5 are explicit hypotheses of the final theorem.
-/

namespace MidpointWindow
open Finset
open scoped Classical
noncomputable section

def theta : ℝ := 697/800
def c : ℝ := 297/800
def k : ℝ := 9/50
def yStar : ℝ := 185769/10^6
def H (N : ℕ) : ℕ := ⌈(N : ℝ)^theta⌉₊

def inWindow (N p : ℕ) : Prop :=
  (N : ℝ)/2 + (H N : ℝ)/8 < (p : ℝ) ∧ (p : ℝ) ≤ (N : ℝ)/2 + (H N : ℝ)/4

def twinProduct : ℝ :=
  ∏' p : {p : ℕ // p.Prime ∧ 2 < p}, (1 - 1/((p.val : ℝ)-1)^2)

def singularSeries (N : ℕ) : ℝ :=
  2*twinProduct * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ)-1)/((p : ℝ)-2)

def U (N : ℕ) : ℝ := singularSeries N * ((H N : ℝ)/8) / Real.log N ^ 2

private theorem twin_product_pos : 0 < twinProduct := by
  let P := {p : ℕ // p.Prime ∧ 2 < p}
  let f (p : P) : ℝ := 1 / ((p.val : ℝ) - 1)^2
  have hinj : Function.Injective (fun p : P => p.val - 1) := by
    intro p q h
    change p.val - 1 = q.val - 1 at h
    have hp := p.property.2
    have hq := q.property.2
    apply Subtype.ext
    omega
  have hs : Summable f := by
    have hn := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).comp_injective hinj
    apply hn.congr
    intro p
    have hp : 1 ≤ p.val := by have := p.property.2; omega
    simp [f, Nat.cast_sub hp]
  have hf (p : P) : 0 < 1 - f p := by
    have hp : (3 : ℝ) ≤ p.val := by exact_mod_cast (p.property.2 : 3 ≤ p.val)
    have hsq : 1 < ((p.val : ℝ) - 1)^2 := by nlinarith [sq_nonneg ((p.val : ℝ)-3)]
    dsimp [f]
    have hdiv := (div_lt_one (by linarith : 0 < ((p.val : ℝ)-1)^2)).mpr hsq
    linarith
  have hlog : Summable (fun p : P => Real.log (1 - f p)) := by
    simpa [sub_eq_add_neg] using Real.summable_log_one_add_of_summable hs.neg
  change 0 < ∏' p : P, (1 - f p)
  rw [← Real.rexp_tsum_eq_tprod hf hlog]
  exact Real.exp_pos _

theorem singular_series_lower (N : ℕ) : 2*twinProduct ≤ singularSeries N := by
  unfold singularSeries
  apply le_mul_of_one_le_right (by linarith [twin_product_pos])
  apply Finset.one_le_prod₀
  intro p hp
  have hp' : (2 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
  exact (one_le_div (by linarith)).mpr (by linarith)


theorem U_pos {N : ℕ} (hN : 2 ≤ N) : 0 < U N := by
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hs : 0 < singularSeries N := lt_of_lt_of_le (by linarith [twin_product_pos]) (singular_series_lower N)
  have hH : 0 < H N := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by linarith) _)
  have hlog := Real.log_pos hn
  unfold U
  positivity

def residues (q : ℕ) [Fact q.Prime] : Finset (ZMod q) :=
  univ.filter (fun a => quadraticChar (ZMod q) a = 1)

def allowed (N q : ℕ) [Fact q.Prime] := (residues q).erase (N : ZMod q)
def bq (N q : ℕ) [Fact q.Prime] : ℝ := ((allowed N q).card : ℝ)/((q : ℝ)-2)

/-- At most one nonzero square is removed by the forbidden residue N. -/
theorem bq_lower (N q : ℕ) [Fact q.Prime] (hq : 7 ≤ q) :
    (2/5 : ℝ) ≤ bq N q := by
  let χ := quadraticChar (ZMod q)
  have hzero := quadraticChar_sum_zero (F := ZMod q)
    (show ringChar (ZMod q) ≠ 2 by rw [ZMod.ringChar_zmod_n]; omega)
  have hp (a : ZMod q) :
      χ a = (if χ a = 1 then (2 : ℤ) else 0) - 1 + (if a = 0 then 1 else 0) := by
    by_cases ha : a = 0
    · subst a; simp [χ]
    · rcases quadraticChar_dichotomy ha with h | h <;> simp [χ, h, ha]
  have hs : ∑ a : ZMod q, χ a =
      2 * ((residues q).card : ℤ) - (q : ℤ) + 1 := by
    calc
      _ = ∑ a : ZMod q, ((if χ a = 1 then (2 : ℤ) else 0) - 1 +
            (if a = 0 then 1 else 0)) := Finset.sum_congr rfl fun a _ => hp a
      _ = _ := by
        simp [sum_add_distrib, sum_sub_distrib, ← Finset.sum_filter, residues, χ, mul_comm]
  change ∑ a : ZMod q, χ a = 0 at hzero
  have he : (residues q).card ≤ (allowed N q).card + 1 := by
    have h : (residues q).card - 1 ≤ (allowed N q).card := Finset.pred_card_le_card_erase
    omega
  have hn : q - 3 ≤ 2 * (allowed N q).card := by omega
  have hz : (q : ℝ)-3 ≤ 2 * ((allowed N q).card : ℝ) := by
    have t : q ≤ 2 * (allowed N q).card + 3 := by omega
    exact sub_le_iff_le_add.mpr (by exact_mod_cast t)
  have h7 : (7 : ℝ) ≤ q := by exact_mod_cast hq
  exact (le_div_iff₀ (by linarith : 0 < (q : ℝ)-2)).2 (by linarith)

def admissible (N q : ℕ) [Fact q.Prime] : Finset ℕ :=
  (range (N+1)).filter fun n =>
    (N-n).Prime ∧ inWindow N (N-n) ∧ Squarefree n ∧
    (∀ r ∈ n.primeFactors, (N : ℝ)^k ≤ (r : ℝ)) ∧ (n : ZMod q) ∈ allowed N q

/-- Existence below the cutoff is equivalent to the least inert prime lying below it;
the existential is false when there is no inert divisor. -/
def smallInert (N q n : ℕ) [Fact q.Prime] (y : ℝ) : Prop :=
  ∃ r ∈ n.primeFactors, quadraticChar (ZMod q) (r : ZMod q) = -1 ∧ (r : ℝ) < (N : ℝ)^y

def F (N q : ℕ) [Fact q.Prime] (y : ℝ) : ℤ :=
  ∑ n ∈ admissible N q, (1 - 2 * (if smallInert N q n y then 1 else 0) : ℤ)

theorem signed_antitone {N q : ℕ} [Fact q.Prime] (hN : 1 ≤ N) :
    Antitone (F N q) := by
  intro x y hxy
  apply sum_le_sum
  intro n _
  have hsub : smallInert N q n x → smallInert N q n y := by
    rintro ⟨r, hr, hin, hlt⟩
    exact ⟨r, hr, hin, hlt.trans_le (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) hxy)⟩
  by_cases hx : smallInert N q n x
  · simp [hx, hsub hx]
  · by_cases hy : smallInert N q n y <;> simp [hx, hy]

/-- The marked-row inequality, for every number of marks. -/
theorem triple_mark (j : ℕ) :
    2 * (if j = 0 then 1 else 0) ≤ 2 - (j : ℤ) + (j.choose 3 : ℤ) := by
  have h (n : ℕ) : n+1 ≤ (n+3).choose 3 := by
    induction n with
    | zero => decide
    | succ n ih =>
      have hp := Nat.choose_pos (show 2 ≤ n+3 by omega)
      rw [show n+1+3 = (n+3)+1 by omega, Nat.choose_succ_succ']
      change n+1+1 ≤ (n+3).choose 2 + (n+3).choose 3
      omega
  match j with
  | 0 | 1 | 2 => decide
  | n+3 => have := h n; simp; omega

def u : ℝ := 37/120
def z : ℝ := 43/120
def G : ℝ :=
  (∫ v in u..z, Real.log ((1-v-u)/u)/(v*(1-v))) -
  2*(∫ v in u..(1/3 : ℝ), Real.log ((1-2*v)/v)/(v*(1-v)))

def correction : ℝ :=
  ∫ x in (49/500 : ℝ)..(c/2),
    let b := c-x
    let ρ := 1/4 + b*(1-3*z)/2
    (G/b - Real.log (z/u)^3/(12*b*u*(ρ-b*u)))/x

def direct (y : ℝ) := (2/c)*Real.log ((c-y)/y)

theorem direct_at_threshold : direct (185625/10^6) = 0 := by
  norm_num [direct, c]

theorem cutoff_gain : (185625/10^6 : ℝ) < yStar := by norm_num [yStar]

theorem direct_at_yStar :
    direct yStar = -(1600/297)*Real.log (185769/185481 : ℝ) := by
  have h : (c-yStar)/yStar = (185769/185481 : ℝ)⁻¹ := by norm_num [c, yStar]
  rw [direct, h, Real.log_inv]; unfold c; ring

def eligible (B : ℝ) (N q : ℕ) : Prop :=
  7 ≤ q ∧ (q : ℝ) ≤ (Real.log N)^B ∧ q % 4 = 3 ∧ ¬q ∣ N

/-- Paper §§2–4, expressed with a uniform epsilon loss. -/
def RowEstimate (B : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
    ∀ (q : ℕ) [Fact q.Prime], eligible B N q →
      (bq N q * (direct yStar + correction) - ε)*U N ≤ (F N q yStar : ℝ)

/-- The comparison of the real integral with the rational directed grid in §5. -/
def GridEnclosure : Prop := (MidpointGrid.gain : ℝ) ≤ correction

/-- Conditional form of Theorem 1, including uniformity in q and all lower cutoffs.
The strict numerical margin absorbs the uniform error. -/
theorem signed_window_of_estimates {B : ℝ} (_hB : 0 < B)
    (rows : RowEstimate B) (grid : GridEnclosure) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → ∀ (q : ℕ) [Fact q.Prime], eligible B N q →
      ∀ y : ℝ, k ≤ y → y ≤ yStar → (515/10^7 : ℝ)*bq N q*U N ≤ (F N q y : ℝ) := by
  obtain ⟨N₁, hr⟩ := rows (1/10^8) (by norm_num)
  refine ⟨max N₁ 2, ?_⟩
  intro N hN he q inst hq y _ hy
  have h2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hh := hr N ((le_max_left _ _).trans hN) he q hq
  have hb := bq_lower N q hq.1
  have hnet : 515753713 / 10^13 ≤ direct yStar + correction := by
    rw [direct_at_yStar]
    change (MidpointGrid.gain : ℝ) ≤ correction at grid
    linarith only [MidpointGrid.net_ge, grid]
  have hmul := mul_le_mul_of_nonneg_left hnet (by linarith : 0 ≤ bq N q)
  have hcoef : 515/10^7 * bq N q ≤ bq N q*(direct yStar + correction) - 1/10^8 := by
    linarith only [hmul, hb]
  have hmono : (F N q yStar : ℝ) ≤ (F N q y : ℝ) := by
    exact_mod_cast signed_antitone (q := q) (show 1 ≤ N by omega) hy
  exact ((mul_le_mul_of_nonneg_right hcoef (U_pos h2).le).trans hh).trans hmono

#print axioms triple_mark
#print axioms bq_lower
#print axioms signed_window_of_estimates

end
end MidpointWindow
