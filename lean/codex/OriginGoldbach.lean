import Mathlib

/-! Finite ingredients for the origin-window Goldbach estimates.
    The analytic mean square bound and distribution of primes are treated in
    the companion proof. No analytic distribution estimate is assumed globally. -/

namespace OriginGoldbach
open Finset
open scoped BigOperators
noncomputable section

/-- Re-index the odd-prime factor 1/(p-1)^2 by k = (p-3)/2. -/
def w (k : ℕ) : ℝ := 1 / (4 * ((k : ℝ) + 1)^2)

private theorem w_nonneg (k : ℕ) : 0 ≤ w k := by unfold w; positivity

/-- Telescoping majorant, valid even when all odd integers are used. -/
theorem product_bound (m : ℕ) :
    ∏ k ∈ range m, (1 + w k) ≤ (3 * (m : ℝ) + 2) / (2 * ((m : ℝ) + 1)) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [prod_range_succ]
    apply (mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 + w m by linarith [w_nonneg m])).trans
    unfold w
    push_cast
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    field_simp
    nlinarith [sq_nonneg (m : ℝ)]

def mass (s : Finset ℕ) : ℝ := ∏ k ∈ s, w k
private theorem mass_nonneg (s : Finset ℕ) : 0 ≤ mass s :=
  prod_nonneg fun k _ => w_nonneg k

/-- A truncated squarefree sum over any collection containing the empty product. -/
theorem truncated_lower (m : ℕ) (F : Finset (Finset ℕ))
    (sub : F ⊆ (range m).powerset) (unit_mem : ∅ ∈ F) :
    (1:ℝ)/2 < ∑ s ∈ F, (-1:ℝ)^s.card * mass s := by
  classical
  have hsign (s : Finset ℕ) : -(mass s) ≤ (-1:ℝ)^s.card * mass s := by
    have h : -(1:ℝ) ≤ (-1:ℝ)^s.card := by
      rcases neg_one_pow_eq_or ℝ s.card with h | h <;> simp [h]
    simpa using mul_le_mul_of_nonneg_right h (mass_nonneg s)
  have hsum := sum_le_sum (s := F.erase ∅) (fun s _ => hsign s)
  rw [sum_neg_distrib] at hsum
  have htotal : ∑ s ∈ F, mass s ≤ ∏ k ∈ range m, (1 + w k) := by
    rw [prod_one_add]
    exact sum_le_sum_of_subset_of_nonneg sub (fun s _ _ => mass_nonneg s)
  have h1 := F.sum_erase_add (fun s => (-1:ℝ)^s.card * mass s) unit_mem
  have h2 := F.sum_erase_add mass unit_mem
  have hempty : mass ∅ = 1 := by simp [mass]
  simp only [card_empty, pow_zero, one_mul, hempty] at h1 h2
  have hprod := product_bound m
  have hlt : (3 * (m:ℝ) + 2) / (2 * ((m:ℝ) + 1)) < 3/2 := by
    apply (div_lt_iff₀ (by positivity)).2
    linarith
  linarith

/-- The geometric mesh always has a member at the required scale. -/
theorem mesh_exists {b u : ℝ} (hb : 0 < b) (hu : b ≤ u) :
    ∃ j : ℕ, u ≤ b*(9/8:ℝ)^j ∧ b*(9/8:ℝ)^j ≤ (9/8)*u := by
  classical
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (u/b) (show (1:ℝ) < 9/8 by norm_num)
  have hex : ∃ k : ℕ, u ≤ b*(9/8:ℝ)^k := ⟨n, by
    simpa [mul_comm] using ((div_lt_iff₀ hb).mp hn).le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  cases hj : Nat.find hex with
  | zero => simp; linarith
  | succ j =>
    have hp := Nat.find_min hex (show j < Nat.find hex by omega)
    have hprev : b*(9/8:ℝ)^j < u := lt_of_not_ge hp
    rw [pow_succ, ← mul_assoc]
    linarith

/-- A single member of the geometric mesh fits inside the requested window. -/
theorem subwindow {A H N T : ℝ} (hA : 0 ≤ A) (hAH : A ≤ H)
    (hN : A + H ≤ N) (lo : (A+H)/2 ≤ T) (hi : T ≤ 9/8*((A+H)/2)) :
    A ≤ T ∧ 5*T/4 ≤ A+H ∧ H/2 ≤ T ∧ T ≤ 9*N/16 := by
  constructor <;> [linarith; constructor <;> [linarith; constructor <;> linarith]]

def pairs (N : ℕ) (a b : ℝ) : Finset ℕ :=
  (range (N+1)).filter fun p => a ≤ (p:ℝ) ∧ (p:ℝ) ≤ b ∧ p.Prime ∧ (N-p).Prime

def primeMass (N : ℕ) (a b : ℝ) : ℝ :=
  ∑ p ∈ pairs N a b, Real.log (p:ℝ) * Real.log ((N-p:ℕ):ℝ)

theorem primeMass_le (N : ℕ) (a b : ℝ) :
    primeMass N a b ≤ ((pairs N a b).card:ℝ) * Real.log (N:ℝ)^2 := by
  unfold primeMass
  calc
    _ ≤ ∑ _p ∈ pairs N a b, Real.log (N:ℝ)^2 := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hr, _, _, pp, pq⟩ := mem_filter.mp hp
      have hpn : p ≤ N := by simpa using mem_range.mp hr
      have hp0 : (0:ℝ) < p := by exact_mod_cast pp.pos
      have hq0 : (0:ℝ) < (N-p:ℕ) := by exact_mod_cast pq.pos
      have hqn : ((N-p:ℕ):ℝ) ≤ N := by exact_mod_cast Nat.sub_le N p
      have h1 := Real.log_le_log hp0 (show (p:ℝ) ≤ N by exact_mod_cast hpn)
      have h2 := Real.log_le_log hq0 hqn
      have h3 : 0 ≤ Real.log ((N-p:ℕ):ℝ) := Real.log_nonneg (by exact_mod_cast pq.one_le)
      rw [pow_two]
      exact mul_le_mul h1 h2 h3 (h3.trans h2)
    _ = _ := by simp

/-- Exceptional size for a real major contribution M and a real representation mass R. -/
theorem exceptional_energy (S : Finset ℕ) (M R : ℕ → ℝ) (t : ℝ)
    (ht : 0 ≤ t) (hM : ∀ n ∈ S, 2*t ≤ M n) :
    ((S.filter (fun n => R n < t)).card:ℝ) * t^2 ≤ ∑ n ∈ S, (M n - R n)^2 := by
  classical
  let E := S.filter fun n => R n < t
  calc
    _ = ∑ _n ∈ E, t^2 := by simp [E]
    _ ≤ ∑ n ∈ E, (M n - R n)^2 := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hs, hr⟩ := mem_filter.mp hn
      have h : t ≤ M n - R n := by linarith [hM n hs]
      exact pow_le_pow_left₀ ht h 2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => sq_nonneg _)

/-- Convert a lower bound on the small weighted window into an ordinary count. -/
theorem window_count {N : ℕ} {A H T : ℝ} (hA : 0 ≤ A) (hAH : A ≤ H)
    (hN : A+H ≤ (N:ℝ)) (lo : (A+H)/2 ≤ T) (hi : T ≤ 9/8*((A+H)/2))
    (hm : T/32 ≤ primeMass N T (5*T/4)) :
    H/64 ≤ ((pairs N A (A+H)).card:ℝ) * Real.log (N:ℝ)^2 := by
  obtain ⟨hl, hu, ht, _⟩ := subwindow hA hAH hN lo hi
  have sub : pairs N T (5*T/4) ⊆ pairs N A (A+H) := by
    intro p hp
    obtain ⟨hr, h1, h2, h3, h4⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hr, hl.trans h1, h2.trans hu, h3, h4⟩
  have hc : ((pairs N T (5*T/4)).card:ℝ) ≤ (pairs N A (A+H)).card := by
    exact_mod_cast card_le_card sub
  have h := (primeMass_le N T (5*T/4)).trans
    (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
  linarith

/-- The lease count uses an actual prime, or a product of two primes with repeats allowed. -/
def primeOrSemiprime (m : ℕ) : Prop :=
  m.Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ m = q*r

def leasePairs (N : ℕ) (a b : ℝ) : Finset ℕ := by
  classical
  exact (range (N+1)).filter fun p =>
    a ≤ (p:ℝ) ∧ (p:ℝ) ≤ b ∧ p.Prime ∧ primeOrSemiprime (N-p)

theorem lease_count_of_primeMass {N : ℕ} {A H T : ℝ}
    (hA : 0 ≤ A) (hAH : A ≤ H) (hN : A+H ≤ (N:ℝ))
    (lo : (A+H)/2 ≤ T) (hi : T ≤ 9/8*((A+H)/2))
    (hm : T/32 ≤ primeMass N T (5*T/4)) :
    H/64 ≤ ((leasePairs N A (A+H)).card:ℝ) * Real.log (N:ℝ)^2 := by
  classical
  have sub : pairs N A (A+H) ⊆ leasePairs N A (A+H) := by
    intro p hp
    obtain ⟨hr, h1, h2, pp, pq⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hr, h1, h2, pp, Or.inl pq⟩
  have hc : ((pairs N A (A+H)).card:ℝ) ≤ (leasePairs N A (A+H)).card := by
    exact_mod_cast card_le_card sub
  exact (window_count hA hAH hN lo hi hm).trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))

/-- Upgrade an unweighted modulus error to a signed sieve remainder using a crude second weight. -/
theorem signed_remainder_sq (s : Finset ℕ) (c r W : ℕ → ℝ)
    (hc : ∀ d ∈ s, |c d| ≤ W d) :
    (∑ d ∈ s, c d * r d)^2 ≤
      (∑ d ∈ s, |r d|) * ∑ d ∈ s, (W d)^2 * |r d| := by
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun d _ => abs_nonneg (r d))
    (fun d _ => mul_nonneg (sq_nonneg (W d)) (abs_nonneg (r d)))
  intro d hd
  have h : (c d)^2 ≤ (W d)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (c d)) (hc d hd) 2
  calc
    (c d*r d)^2 = (c d)^2*(r d)^2 := mul_pow ..
    _ ≤ (W d)^2*(r d)^2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = (W d)^2*|r d|^2 := by rw [sq_abs]
    _ = _ := by ring

/-- Strict numerical room for the conditional Greaves application. -/
theorem greaves_parameters :
    (1:ℝ) < (697/800)*(59/100)*(39/20) ∧ (39:ℝ)/20 < 2 - 44560/1000000 ∧
    (59:ℝ)/100 < 3/5 := by norm_num

/-- The exact residue discrepancy from the proposed frontier statement. -/
def bvError (X q a : ℕ) : ℝ :=
  |(∑ k ∈ (Icc 1 X).filter (fun k => k % q = a % q),
      ArithmeticFunction.vonMangoldt k) - (X:ℝ)/(Nat.totient q:ℝ)|

private def reduced (q : ℕ) : Finset ℕ :=
  insert 1 ((range q).filter fun a => a.Coprime q)

def worstError (X q : ℕ) : ℝ :=
  (reduced q).sup' (by exact ⟨1, mem_insert_self ..⟩) (bvError X q)

/-- Eliminate the existential envelope B, at each X and each finite modulus cutoff. -/
theorem bv_envelope_iff (X Q : ℕ) (bound : ℝ) :
    (∃ B : ℕ → ℝ, (∀ q ∈ Icc 1 Q, ∀ a : ℕ, a.Coprime q → bvError X q a ≤ B q) ∧
       (∑ q ∈ Icc 1 Q, B q) ≤ bound) ↔ (∑ q ∈ Icc 1 Q, worstError X q) ≤ bound := by
  constructor
  · rintro ⟨B, hB, hsum⟩
    apply le_trans (sum_le_sum (g := B) ?_) hsum
    intro q hq
    apply sup'_le
    intro a ha
    rcases mem_insert.mp ha with rfl | h
    · exact hB q hq 1 (Nat.coprime_one_left _)
    · exact hB q hq a (mem_filter.mp h).2
  · intro hs
    refine ⟨worstError X, ?_, hs⟩
    intro q hq a ha
    have hq0 : 0 < q := (mem_Icc.mp hq).1
    have hc : (a % q).Coprime q := by
      change (a % q).gcd q = 1
      rw [← Nat.gcd_rec q a, Nat.gcd_comm]
      exact ha
    have hmem : a % q ∈ reduced q := mem_insert_of_mem
      (mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt a hq0), hc⟩)
    simpa [bvError, worstError] using (le_sup' (bvError X q) hmem)

#print axioms truncated_lower
#print axioms exceptional_energy
#print axioms window_count
#print axioms greaves_parameters
#print axioms mesh_exists
#print axioms bv_envelope_iff
#print axioms lease_count_of_primeMass
#print axioms signed_remainder_sq
end
end OriginGoldbach
