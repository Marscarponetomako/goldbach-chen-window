import MidpointSeed
import WorkbenchRosser

/-!
# The initial lower Rosser weight on the prime sample
Copyright 2026 Yanhao Huang and Contributors from the Goldbach Open Conjecture.
SPDX-License-Identifier: MIT
-/

namespace MidpointSeed
open Finset MidpointWindow MidpointRows MidpointWorkbench
open scoped Classical
noncomputable section

def sample (N q : ℕ) [Fact q.Prime] : Finset ℕ :=
  (range (N+1)).filter fun n => (N-n).Prime ∧ inWindow N (N-n) ∧ (n : ZMod q) ∈ allowed N q

def smallPrimes (N : ℕ) : Finset ℕ :=
  (range (N+1)).filter fun r => r.Prime ∧ (r:ℝ) < (N:ℝ)^x₀

def sliceCount (N q : ℕ) [Fact q.Prime] (d : ℕ) : ℝ :=
  ((sample N q).filter (fun n => d ∣ n)).card

/-- The interval logarithmic integral is kept exact inside each progression
error. Replacing it there by h/log N would accumulate a deterministic bias
over the moduli. -/
def primeMass (N : ℕ) : ℝ :=
  ∫ t in windowLeft N..(windowLeft N + windowLength N), (Real.log t)⁻¹

def modelCount (N q d : ℕ) [Fact q.Prime] : ℝ :=
  if d.Coprime (N*q) then
    ((allowed N q).card:ℝ) * primeMass N /
      (((q-1:ℕ):ℝ) * (d.totient:ℝ))
  else 0

def weightSupport (N D : ℕ) : Finset (Finset ℕ) :=
  (smallPrimes N).powerset.filter fun t => t.prod id < D

def seedMain (N q D : ℕ) [Fact q.Prime] : ℝ :=
  ∑ t ∈ weightSupport N D, lowerRosserSetWeight D t * modelCount N q (t.prod id)

def seedError (N q D : ℕ) [Fact q.Prime] : ℝ :=
  ∑ t ∈ weightSupport N D, |sliceCount N q (t.prod id) - modelCount N q (t.prod id)|

private theorem sample_ne_zero {N q n : ℕ} [Fact q.Prime] (hN : 2 ≤ N) (hn : n ∈ sample N q) :
    n ≠ 0 := by
  intro he
  have hu := (mem_filter.mp hn).2.2.1.2
  have hH : H N ≤ N := Nat.ceil_le.mpr (by
    calc (N:ℝ)^theta ≤ (N:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le
            (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num [theta])
         _ = _ := Real.rpow_one _)
  simp only [he,Nat.sub_zero] at hu
  have hv : (H N:ℝ) ≤ N := by exact_mod_cast hH
  have hpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  linarith

private theorem product_dvd_iff {N n : ℕ} (hn : n ≠ 0) {t : Finset ℕ}
    (ht : t ⊆ smallPrimes N) : t.prod id ∣ n ↔ t ⊆ n.primeFactors := by
  constructor
  · intro hd r hr
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp (ht hr)).2.1,
      dvd_trans (Finset.dvd_prod_of_mem id hr) hd, hn⟩
  · intro h
    exact (Finset.prod_dvd_prod_of_subset t n.primeFactors id h).trans
      (Nat.prod_primeFactors_dvd n)

private theorem row_weight_le {N n D : ℕ} (hn : n ≠ 0) (hnN : n ≤ N)
    (hD : (N:ℝ)^x₀ ≤ D) :
    (∑ t ∈ (smallPrimes N).powerset,
      if t.prod id ∣ n then lowerRosserSetWeight D t else 0) ≤
        if rough n.primeFactors ((N:ℝ)^x₀) then 1 else 0 := by
  let S := smallPrimes N ∩ n.primeFactors
  have hsets : ((smallPrimes N).powerset.filter fun t => t.prod id ∣ n) = S.powerset := by
    ext t
    simp only [mem_filter,mem_powerset]
    constructor
    · rintro ⟨ht,hd⟩
      exact subset_inter ht ((product_dvd_iff hn ht).mp hd)
    · intro ht
      have ht₁ : t ⊆ smallPrimes N := ht.trans inter_subset_left
      exact ⟨ht₁,(product_dvd_iff hn ht₁).mpr (ht.trans inter_subset_right)⟩
  rw [← Finset.sum_filter,hsets]
  by_cases hs : S.Nonempty
  · obtain ⟨r,hr⟩ := hs
    have hrough : ¬rough n.primeFactors ((N:ℝ)^x₀) :=
      fun h => (not_lt_of_ge (h r (mem_inter.mp hr).2)) (mem_filter.mp (mem_inter.mp hr).1).2.2
    rw [ite_eq_right hrough]
    exact sum_lowerRosserSetWeight_nonpos (S := S) ⟨r,hr⟩
      (fun p hp => (mem_filter.mp (mem_inter.mp hp).1).2.1)
      (fun p hp => by exact_mod_cast ((mem_filter.mp (mem_inter.mp hp).1).2.2.trans_le hD))
  · have hrough : rough n.primeFactors ((N:ℝ)^x₀) := by
      intro r hr
      by_contra! hl
      have hrn := (Nat.le_of_mem_primeFactors hr).trans hnN
      exact hs ⟨r,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),
        Nat.prime_of_mem_primeFactors hr, hl⟩,hr⟩⟩
    rw [not_nonempty_iff_eq_empty.mp hs, ite_eq_left hrough, powerset_empty, sum_singleton]
    unfold lowerRosserSetWeight
    split <;> simp

/-- The certified Rosser weights give a lower bound with an unweighted
sum of absolute progression errors at moduli strictly below D. -/
theorem finite_seed_rosser (N q D : ℕ) [Fact q.Prime] (hN : 2 ≤ N) (hD : (N:ℝ)^x₀ ≤ D) :
    seedMain N q D - seedError N q D ≤ ((roughSample N q).card:ℝ) := by
  have hs := sum_le_sum (s := sample N q) (fun n hn =>
    row_weight_le (sample_ne_zero hN hn)
      (by have := mem_range.mp (mem_filter.mp hn).1; omega) hD)
  rw [Finset.sum_comm] at hs
  have hr : (sample N q).filter (fun n => rough n.primeFactors ((N:ℝ)^x₀)) = roughSample N q := by
    ext n; simp [sample,roughSample,and_assoc]
  simp_rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hs
  rw [hr,mul_one] at hs
  have hl : (∑ t ∈ weightSupport N D, lowerRosserSetWeight D t * sliceCount N q (t.prod id)) ≤
      ((roughSample N q).card:ℝ) := by
    unfold weightSupport
    rw [Finset.sum_filter]
    convert hs using 1
    apply sum_congr rfl
    intro t ht
    by_cases h : t.prod id < D
    · rw [ite_eq_left h]
      exact mul_comm _ _
    · rw [ite_eq_right h]
      have hzero : lowerRosserSetWeight D t = 0 := by
        unfold lowerRosserSetWeight
        rw [ite_eq_right (fun hh => h hh.1)]
      rw [hzero,mul_zero]
  apply le_trans _ hl
  unfold seedMain seedError
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro t ht
  let w := lowerRosserSetWeight D t
  have hw : |w| ≤ 1 := by unfold w lowerRosserSetWeight; split_ifs <;> norm_num
  have h := neg_abs_le (w*(sliceCount N q (t.prod id) - modelCount N q (t.prod id)))
  rw [abs_mul] at h
  have h' := mul_le_mul_of_nonneg_right hw (abs_nonneg (sliceCount N q (t.prod id) -
    modelCount N q (t.prod id)))
  change w*_ - _ ≤ w*_
  linarith only [h,h']

/-- Distinct supported prime sets give distinct squarefree moduli. -/
theorem modulus_errors (N q D : ℕ) [Fact q.Prime] :
    seedError N q D ≤ ∑ d ∈ range D, |sliceCount N q d-modelCount N q d| := by
  let s := weightSupport N D
  let f := fun (T : Finset ℕ) => T.prod id
  have hpf (T : Finset ℕ) (h : T ∈ s) : (f T).primeFactors = T := by
    have hp (p : ℕ) (hp : p ∈ T) : p.Prime :=
      (mem_filter.mp ((mem_powerset.mp (mem_filter.mp h).1) hp)).2.1
    simpa only [f,id_eq] using Nat.primeFactors_prod hp
  have hinj : (s : Set (Finset ℕ)).InjOn f := by
    intro S hS T hT eq
    rw [← hpf S hS,← hpf T hT, eq]
  have hsub : s.image f ⊆ range D := by
    intro d hd
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hd
    exact mem_range.mpr (mem_filter.mp hT).2
  have hc := sum_le_sum_of_subset_of_nonneg
    (f := fun d => |sliceCount N q d-modelCount N q d|) hsub (fun _ _ _ => abs_nonneg _)
  rwa [sum_image hinj] at hc

/-- Both analytic bounds use the same level and the actual modulus errors. -/
theorem seedLower_of_rosser {B : ℝ} (level : ℕ → ℕ)
    (levels : ∀ᶠ N : ℕ in Filter.atTop, (N:ℝ)^x₀ ≤ level N)
    (estimates : ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
      ∀ (q : ℕ) [Fact q.Prime], eligible B N q →
        (bq N q*direct x₀-δ)*U N ≤ seedMain N q (level N) ∧
        seedError N q (level N) ≤ δ*U N) : SeedLower B := by
  apply seedLower_of_roughSample
  intro ε he
  obtain ⟨N₁,h₁⟩ := estimates (ε/2) (by linarith)
  obtain ⟨N₂,h₂⟩ := Filter.eventually_atTop.mp levels
  refine ⟨max 2 (max N₁ N₂), ?_⟩
  intro N hN ev q inst hq
  have hn := (le_max_right _ _).trans hN
  obtain ⟨hm,herr⟩ := h₁ N ((le_max_left ..).trans hn) ev q hq
  have hf := finite_seed_rosser N q (level N) ((le_max_left ..).trans hN)
    (h₂ N ((le_max_right ..).trans hn))
  linarith only [hm,herr,hf]

#print axioms modulus_errors
#print axioms finite_seed_rosser
#print axioms seedLower_of_rosser

end
end MidpointSeed
