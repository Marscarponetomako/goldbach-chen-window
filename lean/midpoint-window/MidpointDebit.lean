import MidpointRosser
import WorkbenchMertens

/-!
# The actual marked triple and its reciprocal cost

Copyright 2026 Yanhao Huang and Contributors from the Goldbach Open Conjecture.
SPDX-License-Identifier: MIT
-/

namespace MidpointDebit
open Finset MidpointWindow MidpointRows MidpointWorkbench
open MidpointWorkbench.ErdosStraus.PrimeEstimates.Mertens
open scoped Classical
noncomputable section

/-- An interval estimate valid also when a prime is equal to the left
endpoint. The two endpoint errors are taken separately. -/
private theorem reciprocal_interval (P : Finset ℕ) {A W C : ℝ}
    (hA : 2 ≤ A) (hAW : A ≤ W) (hC : 0 < C)
    (hM : ∀ x : ℝ, 2 ≤ x →
      |primeReciprocalSum ⌊x⌋₊ - (Real.log (Real.log x) + mertensSecondConstant)| ≤ C/Real.log x)
    (hp : ∀ p ∈ P, p.Prime ∧ A ≤ p ∧ (p:ℝ) ≤ W) :
    ∑ p ∈ P, 1/(p:ℝ) ≤ Real.log (Real.log W)-Real.log (Real.log A)+(2*C+2)/Real.log A := by
  let lo := primesUpTo ⌊A⌋₊
  let hi := primesUpTo ⌊W⌋₊
  have hlo : lo ⊆ hi := fun p h => mem_primesUpTo.mpr
    ⟨(mem_primesUpTo.mp h).1, (mem_primesUpTo.mp h).2.trans (Nat.floor_mono hAW)⟩
  have hsub : P ⊆ insert ⌊A⌋₊ (hi \ lo) := by
    intro p h
    obtain ⟨hpr,hl,hu⟩ := hp p h
    by_cases e : (p:ℝ) = A
    · rw [← e,Nat.floor_natCast]; exact mem_insert_self _ _
    · apply mem_insert_of_mem
      apply mem_sdiff.mpr
      refine ⟨mem_primesUpTo.mpr ⟨hpr,Nat.le_floor hu⟩, ?_⟩
      intro hlow
      have he := (Nat.le_floor_iff (by linarith : 0 ≤ A)).mp (mem_primesUpTo.mp hlow).2
      exact e (le_antisymm he hl)
  have hdisj : ⌊A⌋₊ ∉ hi \ lo := by
    intro h
    have hh := mem_sdiff.mp h
    exact hh.2 (mem_primesUpTo.mpr ⟨(mem_primesUpTo.mp hh.1).1,le_rfl⟩)
  have hw := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => 1/(p:ℝ)) hsub
    (fun _ _ _ => by positivity)
  rw [sum_insert hdisj] at hw
  have hd := sum_sdiff (f := fun p : ℕ => 1/(p:ℝ)) hlo
  change (∑ p ∈ hi \ lo, 1/(p:ℝ)) + primeReciprocalSum ⌊A⌋₊ = primeReciprocalSum ⌊W⌋₊ at hd
  have hla : 0 < Real.log A := Real.log_pos (by linarith)
  have hlogs := Real.log_le_log (by linarith : 0 < A) hAW
  have hc := div_le_div_of_nonneg_left hC.le hla hlogs
  have hx := Nat.lt_floor_add_one A
  have hfloor : 0 < (⌊A⌋₊:ℝ) := by linarith
  have hlogA := Real.log_le_sub_one_of_pos (by linarith : 0 < A)
  have hf : 1/(⌊A⌋₊:ℝ) ≤ 2/Real.log A := by
    apply (div_le_div_iff₀ hfloor hla).mpr
    linarith
  have hU := (abs_le.mp (hM W (hA.trans hAW))).2
  have hL := (abs_le.mp (hM A hA)).1
  rw [add_div, mul_div_assoc]
  linarith only [hw,hd,hc,hf,hU,hL]

/-- The prime range containing the actual auxiliary marks. -/
def markRange (N r : ℕ) : Finset ℕ := (range (N+1)).filter fun t =>
  t.Prime ∧ aCut N r ≤ (t:ℝ) ∧ (t:ℝ) < wCut N r

/-- The constant in the O(1/log N) error is independent of the outer prime
and the even integer. The exact Mertens constant cancels. -/
theorem mark_reciprocal_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ r : ℕ, modified N r →
      (∑ t ∈ markRange N r, 1/(t:ℝ)) ≤ Real.log (z/u) + K/Real.log N := by
  obtain ⟨C,hC,hM⟩ := mertensSecond
  let b₀ := c/2*u
  have h₀ : 0 < b₀ := by norm_num [b₀,c,u]
  refine ⟨(2*C+2)/b₀, by positivity, ?_⟩
  have hT := ((tendsto_rpow_atTop h₀).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  filter_upwards [hT,Filter.eventually_ge_atTop (2:ℕ)] with N hT hN
  intro r hm
  let b := c-exponent N r
  have hN' : (1:ℝ) < N := by exact_mod_cast hN
  have hN₀ : (0:ℝ) < N := by linarith
  have hL := Real.log_pos hN'
  have hb₀ : c/2 ≤ b := by dsimp [b]; linarith only [hm.2]
  have hb : 0 < b := lt_of_lt_of_le (by norm_num [c]) hb₀
  have hu : 0 < u := by norm_num [u]
  have hz : 0 < z := by norm_num [z]
  have hbu := mul_le_mul_of_nonneg_right hb₀ hu.le
  change 2 ≤ (N:ℝ)^b₀ at hT
  have ha : 2 ≤ aCut N r := hT.trans (Real.rpow_le_rpow_of_exponent_le hN'.le hbu)
  have haw : aCut N r ≤ wCut N r := Real.rpow_le_rpow_of_exponent_le hN'.le
    (mul_le_mul_of_nonneg_left (by norm_num [u,z] : u ≤ z) hb.le)
  have hrow := reciprocal_interval (markRange N r) ha haw hC hM
    (fun p hp => ⟨(mem_filter.mp hp).2.1,(mem_filter.mp hp).2.2.1,(mem_filter.mp hp).2.2.2.le⟩)
  have hlogA : Real.log (aCut N r) = b*u*Real.log N := Real.log_rpow hN₀ _
  have hlogW : Real.log (wCut N r) = b*z*Real.log N := Real.log_rpow hN₀ _
  rw [hlogA,hlogW, ← Real.log_div (by positivity) (by positivity),
      show b*z*Real.log N/(b*u*Real.log N) = z/u by field_simp] at hrow
  apply hrow.trans
  apply add_le_add le_rfl
  rw [div_div]
  exact div_le_div_of_nonneg_left (by linarith) (mul_pos h₀ hL)
    (mul_le_mul_of_nonneg_right hbu hL.le)

/-- Reciprocal mass of all unordered triples of distinct auxiliary primes.
Each finite cutoff, including at the endpoints of the modified range,
has the same error constant. -/
theorem triple_reciprocal_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ r : ℕ, modified N r →
      (∑ S ∈ (markRange N r).powersetCard 3, ∏ t ∈ S, 1/(t:ℝ)) ≤
        (Real.log (z/u) + K/Real.log N)^3 / 6 := by
  obtain ⟨K,hK,hbound⟩ := mark_reciprocal_bound
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound] with N h
  intro r hr
  have hw := factorial_mul_sum_powersetCard_prod_le_pow_sum (markRange N r)
    (fun t => 1/(t:ℝ)) (fun _ _ => by positivity) 3
  rw [show (Nat.factorial 3 : ℝ) = 6 by norm_num [Nat.factorial]] at hw
  have hp := pow_le_pow_left₀ (sum_nonneg (fun (t:ℕ) (_ : t ∈ markRange N r) =>
    (show (0:ℝ) ≤ 1/t by positivity))) (h r hr) 3
  linarith only [hw,hp]

/-- The same complements that contribute the cubic cost in a modified row. -/
def rowBase (N q r : ℕ) [Fact q.Prime] := (pool N q).filter fun n =>
  r ∈ outerMarks N q n ∧ rough (cofactorPrimes n r) (aCut N r)

def tripleFiber (N q r : ℕ) [Fact q.Prime] (T : Finset ℕ) :=
  (rowBase N q r).filter fun n => T ⊆ auxiliary N n r

private theorem aux_subset {N q n r : ℕ} [Fact q.Prime] (hn : n ∈ rowBase N q r) :
    auxiliary N n r ⊆ markRange N r := by
  intro t ht
  obtain ⟨hc,ha,hw⟩ := mem_filter.mp ht
  have hpf : t ∈ n.primeFactors := mem_of_mem_erase hc
  have hn' := mem_range.mp (mem_filter.mp (mem_filter.mp hn).1).1
  exact mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_lt (Nat.le_of_mem_primeFactors hpf) hn'),
    Nat.prime_of_mem_primeFactors hpf,ha,hw⟩

/-- The actual cubic mark cost, counted either by complements or by the
unordered triples of primes. No independence assumption enters. -/
theorem triple_fibers_eq (N q r : ℕ) [Fact q.Prime] :
    (∑ n ∈ rowBase N q r, ((auxiliary N n r).card.choose 3 : ℝ)) =
      ∑ T ∈ (markRange N r).powersetCard 3, ((tripleFiber N q r T).card:ℝ) := by
  have h (n : ℕ) (hn : n ∈ rowBase N q r) :
      ((markRange N r).powersetCard 3).filter (fun T => T ⊆ auxiliary N n r) =
        (auxiliary N n r).powersetCard 3 := by
    ext T
    simp only [mem_filter,mem_powersetCard]
    exact ⟨fun hh => ⟨hh.2,hh.1.2⟩,fun hh => ⟨⟨hh.1.trans (aux_subset hn),hh.2⟩,hh.1⟩⟩
  calc
    _ = ∑ n ∈ rowBase N q r, ∑ T ∈ (markRange N r).powersetCard 3,
          if T ⊆ auxiliary N n r then (1:ℝ) else 0 := by
            apply sum_congr rfl
            intro n hn
            rw [← sum_filter,h n hn]
            simp
    _ = _ := by
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro T _
      rw [← sum_filter]
      simp [tripleFiber]

/-- To bound the actual triple term it now suffices to bound each fixed
marked progression. The factor 1/6 and the harmonic mass are certified. -/
theorem triple_cost_of_marked_count :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ (q : ℕ) [Fact q.Prime],
      ∀ r : ℕ, modified N r → ∀ J : ℝ, 0 ≤ J →
        (∀ T ∈ (markRange N r).powersetCard 3, ((tripleFiber N q r T).card:ℝ) ≤
          J*(∏ t ∈ T, 1/(t:ℝ))) →
        (∑ n ∈ rowBase N q r, ((auxiliary N n r).card.choose 3:ℝ)) ≤
          J*((Real.log (z/u) + K/Real.log N)^3/6) := by
  obtain ⟨K,hK,h⟩ := triple_reciprocal_bound
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with N hN
  intro q _ r hr J hJ hcount
  rw [triple_fibers_eq]
  have ht := sum_le_sum hcount
  rw [← mul_sum] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (hN r hr) hJ)

def plainBase (N q r : ℕ) [Fact q.Prime] := (pool N q).filter fun n =>
  r ∈ outerMarks N q n ∧ rough (cofactorPrimes n r) (rowCut N r)

/-- Actual contribution for each outer mark. The single-mark credit and
the unordered triple cost range over the very same modified base. -/
def rowCost (N q r : ℕ) [Fact q.Prime] : ℝ :=
  if modified N r then 2*((rowBase N q r).card:ℝ) -
    (∑ n ∈ rowBase N q r, ((auxiliary N n r).card:ℝ)) +
    ∑ T ∈ (markRange N r).powersetCard 3, ((tripleFiber N q r T).card:ℝ)
  else 2*((plainBase N q r).card:ℝ)

/-- Exact disintegration of the paper's debit, including unmodified rows
above c/2 and the inert-factor multiplicity in the outer weight. -/
theorem debit_eq_row_costs (N q : ℕ) [Fact q.Prime] :
    (debit N q : ℝ) = ∑ r ∈ range (N+1), (weight N r:ℝ)*rowCost N q r := by
  have hrow (r : ℕ) : (∑ n ∈ pool N q,
      if r ∈ outerMarks N q n then (twiceRow N n r:ℝ) else 0) = rowCost N q r := by
    by_cases hm : modified N r
    · unfold rowCost
      rw [ite_eq_left hm,← triple_fibers_eq]
      have ident (n : ℕ) :
          (if r ∈ outerMarks N q n then (twiceRow N n r:ℝ) else 0) =
          if r ∈ outerMarks N q n ∧ rough (cofactorPrimes n r) (aCut N r) then
            2-((auxiliary N n r).card:ℝ)+((auxiliary N n r).card.choose 3:ℝ) else 0 := by
        by_cases ho : r ∈ outerMarks N q n <;>
          by_cases ha : rough (cofactorPrimes n r) (aCut N r) <;> simp [twiceRow,hm,ho,ha]
      simp_rw [ident]
      rw [← sum_filter]
      change (∑ n ∈ rowBase N q r, _) = _
      rw [sum_add_distrib,sum_sub_distrib]
      simp [mul_comm]
    · unfold rowCost
      rw [ite_eq_right hm]
      have ident (n : ℕ) :
          (if r ∈ outerMarks N q n then (twiceRow N n r:ℝ) else 0) =
          if r ∈ outerMarks N q n ∧ rough (cofactorPrimes n r) (rowCut N r) then 2 else 0 := by
        by_cases ho : r ∈ outerMarks N q n <;>
          by_cases hr : rough (cofactorPrimes n r) (rowCut N r) <;> simp [twiceRow,hm,ho,hr]
      simp_rw [ident]
      rw [← sum_filter]
      simp [plainBase,mul_comm]
  unfold debit localDebit
  push_cast
  calc
    _ = ∑ n ∈ pool N q, ∑ r ∈ range (N+1), (weight N r:ℝ) *
          (if r ∈ outerMarks N q n then (twiceRow N n r:ℝ) else 0) := by
      apply sum_congr rfl
      intro n hn
      simp only [mul_ite,mul_zero,← sum_filter]
      congr 1
      ext r
      simp only [mem_filter,mem_range]
      constructor
      · intro hr
        have ht := Nat.le_of_mem_primeFactors (mem_filter.mp hr).1
        have hh := mem_range.mp (mem_filter.mp hn).1
        exact ⟨by omega,hr⟩
      · exact And.right
    _ = _ := by rw [sum_comm]; simp_rw [← Finset.mul_sum,hrow]

#print axioms debit_eq_row_costs
#print axioms triple_fibers_eq
#print axioms triple_cost_of_marked_count
#print axioms mark_reciprocal_bound
#print axioms triple_reciprocal_bound

end
end MidpointDebit
