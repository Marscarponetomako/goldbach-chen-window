import MidpointDebitKernelSum
import MidpointDebitKernelMass

/-!
# The labelled arithmetic rectangle with the Selberg labels

Copyright 2026 Yanhao Huang and Contributors from the Goldbach Open Conjecture.
SPDX-License-Identifier: MIT

`MidpointDebitKernelSum` proves the divisor-sum identity for the labels
`h1 P0 Z` and `h2 P0` of `MidpointDebitKernel`.  Those labels carry a sieve
cutoff `Z` and a small prime cutoff `P0`, and `MidpointDebitKernelMass` shows
that the cutoff at `Z` makes the kernel non absolutely summable and the cutoff
at `P0` destroys the local mass.

This file re-instantiates the same identity with the Selberg labels `hSel1`
and `hSel2` of `MidpointDebitKernelMass`:

* `hSel1 p = if p = 2 then 0 else 1 / (p - 2)`,
* `hSel2 p = if p = 2 then 1 else 1 / (p - 2)`.

The local kernel coefficients `localK` are unchanged, so the `p^2` terms
`kappa(2,0)` and `kappa(0,2)` are still present and the kernel is still not
supported on squarefree pairs.

The proofs below reuse the padding lemmas, the coprime splitting, the
powerset reindexing, the reindexing by multiples and the harmonic identities
of `MidpointDebitKernelSum`.
-/

namespace MidpointDebit
open Finset
open scoped Classical
noncomputable section

/-! ## The Selberg kernel and the Selberg rectangle weight -/

/-- The global kernel built from the Selberg labels. -/
def kernelSelK (a b : ℕ) : ℝ :=
  ∏ p ∈ (a * b).primeFactors,
    localK p (hSel1 p) (hSel2 p) (padicValNat p a) (padicValNat p b)

/-- The rectangle weight built from the Selberg labels. -/
def labelSelA (s t : ℕ) : ℝ :=
  (∏ p ∈ s.primeFactors, hSel1 p) * (∏ p ∈ t.primeFactors, hSel2 p)

/-! ## Relation with the labels of `MidpointDebitKernel` -/

/-- Below both cutoffs and at odd primes the first label of
`MidpointDebitKernel` is the first Selberg label. -/
theorem h1_eq_hSel1 (P₀ Z p : ℕ) (hp2 : 2 < p) (hpZ : p ≤ Z) (hpP : p ≤ P₀) :
    h1 P₀ Z p = hSel1 p := by
  have hne : p ≠ 2 := by omega
  have hnZ : ¬ Z < p := not_lt.mpr hpZ
  simp [h1, firstLabel, labelWeight, hSel1, hne, hnZ, hpP]

#print axioms h1_eq_hSel1

/-- Below the small prime cutoff and at odd primes the second label of
`MidpointDebitKernel` is the second Selberg label. -/
theorem h2_eq_hSel2 (P₀ p : ℕ) (hp2 : 2 < p) (hpP : p ≤ P₀) :
    h2 P₀ p = hSel2 p := by
  have hne : p ≠ 2 := by omega
  simp [h2, secondLabel, labelWeight, hSel2, hne, hpP]

#print axioms h2_eq_hSel2

/-- On numbers whose prime factors are odd and lie below both cutoffs, the
Selberg kernel agrees with the kernel of `MidpointDebitKernel`. -/
theorem kernelSelK_eq_kernelK (P₀ Z a b : ℕ)
    (hsmall : ∀ p ∈ (a * b).primeFactors, 2 < p ∧ p ≤ Z ∧ p ≤ P₀) :
    kernelSelK a b = kernelK P₀ Z a b := by
  rw [kernelSelK, kernelK]
  apply Finset.prod_congr rfl
  intro p hp
  obtain ⟨hp2, hpZ, hpP⟩ := hsmall p hp
  rw [h1_eq_hSel1 P₀ Z p hp2 hpZ hpP, h2_eq_hSel2 P₀ p hp2 hpP]

#print axioms kernelSelK_eq_kernelK

/-- The same agreement for the rectangle weight. -/
theorem labelSelA_eq_labelA (P₀ Z s t : ℕ)
    (hs : ∀ p ∈ s.primeFactors, 2 < p ∧ p ≤ Z ∧ p ≤ P₀)
    (ht : ∀ p ∈ t.primeFactors, 2 < p ∧ p ≤ P₀) :
    labelSelA s t = labelA P₀ Z s t := by
  have h1prod : (∏ p ∈ s.primeFactors, hSel1 p) =
      ∏ p ∈ s.primeFactors, h1 P₀ Z p := by
    apply Finset.prod_congr rfl
    intro p hp
    obtain ⟨hp2, hpZ, hpP⟩ := hs p hp
    exact (h1_eq_hSel1 P₀ Z p hp2 hpZ hpP).symm
  have h2prod : (∏ p ∈ t.primeFactors, hSel2 p) =
      ∏ p ∈ t.primeFactors, h2 P₀ p := by
    apply Finset.prod_congr rfl
    intro p hp
    obtain ⟨hp2, hpP⟩ := ht p hp
    exact (h2_eq_hSel2 P₀ p hp2 hpP).symm
  rw [labelSelA, labelA, h1prod, h2prod]

#print axioms labelSelA_eq_labelA

/-! ## The kernel on coprime squarefree pairs -/

/-- The first-label kernel: only the first local factor is taken. -/
theorem kernelSelK_first (a : ℕ) (ha : Squarefree a) :
    kernelSelK a 1 = ∏ p ∈ a.primeFactors, (hSel1 p - 1 / (p : ℝ)) := by
  have ha0 : a ≠ 0 := ha.ne_zero
  have hmul : (a * 1).primeFactors = a.primeFactors := by
    rw [Nat.primeFactors_mul ha0 one_ne_zero]
    simp
  rw [kernelSelK, hmul]
  apply Finset.prod_congr rfl
  intro p hp
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hv1 := padicValNat_mem_primeFactors ha hp
  have hv2 := padicValNat_one p hprime
  rw [hv1, hv2]
  exact (localK_second_zero p (hSel1 p) (hSel2 p)).2.1

#print axioms kernelSelK_first

/-- The second-label kernel: only the second local factor is taken. -/
theorem kernelSelK_second (b : ℕ) (hb : Squarefree b) :
    kernelSelK 1 b = ∏ p ∈ b.primeFactors, (hSel2 p - 1 / (p : ℝ)) := by
  have hb0 : b ≠ 0 := hb.ne_zero
  have hmul : (1 * b).primeFactors = b.primeFactors := by
    rw [Nat.primeFactors_mul one_ne_zero hb0]
    simp
  rw [kernelSelK, hmul]
  apply Finset.prod_congr rfl
  intro p hp
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hv1 := padicValNat_one p hprime
  have hv2 := padicValNat_mem_primeFactors hb hp
  rw [hv1, hv2]
  exact (localK_first_zero p (hSel1 p) (hSel2 p)).2.1

#print axioms kernelSelK_second

/-- On a coprime squarefree pair the two local factors split. -/
theorem kernelSelK_coprime (a b : ℕ) (ha : Squarefree a) (hb : Squarefree b)
    (hab : a.Coprime b) :
    kernelSelK a b =
      (∏ p ∈ a.primeFactors, (hSel1 p - 1 / (p : ℝ))) *
      (∏ p ∈ b.primeFactors, (hSel2 p - 1 / (p : ℝ))) := by
  have hmul : (a * b).primeFactors = a.primeFactors ∪ b.primeFactors :=
    Nat.Coprime.primeFactors_mul hab
  have hdisj : Disjoint a.primeFactors b.primeFactors := Nat.Coprime.disjoint_primeFactors hab
  rw [kernelSelK, hmul, Finset.prod_union hdisj]
  congr 1
  · apply Finset.prod_congr rfl
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hb0 : b ≠ 0 := hb.ne_zero
    have hpb : ¬ p ∈ b.primeFactors := fun hpb =>
      (Finset.disjoint_left.mp hdisj hp hpb).elim
    have hndvd : ¬ p ∣ b := by
      intro hd
      exact hpb ((Nat.mem_primeFactors_of_ne_zero hb0).mpr ⟨hprime, hd⟩)
    have hv1 := padicValNat_mem_primeFactors ha hp
    have hv2 := padicValNat_eq_zero_of_not_dvd hprime hndvd
    rw [hv1, hv2]
    exact (localK_second_zero p (hSel1 p) (hSel2 p)).2.1
  · apply Finset.prod_congr rfl
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have ha0 : a ≠ 0 := ha.ne_zero
    have hpa : ¬ p ∈ a.primeFactors := fun hpa =>
      (Finset.disjoint_left.mp hdisj hpa hp).elim
    have hndvd : ¬ p ∣ a := by
      intro hd
      exact hpa ((Nat.mem_primeFactors_of_ne_zero ha0).mpr ⟨hprime, hd⟩)
    have hv1 := padicValNat_eq_zero_of_not_dvd hprime hndvd
    have hv2 := padicValNat_mem_primeFactors hb hp
    rw [hv1, hv2]
    exact (localK_first_zero p (hSel1 p) (hSel2 p)).2.1

#print axioms kernelSelK_coprime

/-! ## One-variable divisor sums -/

/-- The summand is the kernel divided by the cofactor. -/
theorem kernelSelK_first_divisor (s a : ℕ) (hs : Squarefree s) (ha : a ∈ s.divisors) :
    kernelSelK a 1 / ((s / a : ℕ) : ℝ) =
      (∏ p ∈ a.primeFactors, (hSel1 p - 1 / (p : ℝ))) *
      (∏ p ∈ s.primeFactors \ a.primeFactors, (1 / (p : ℝ))) := by
  have hasq : Squarefree a := hs.squarefree_of_dvd (Nat.dvd_of_mem_divisors ha)
  have hcof : (∏ p ∈ s.primeFactors \ a.primeFactors, p) = s / a :=
    cofactor_eq_prod_sdiff s a hs ha
  have hcast : ((s / a : ℕ) : ℝ) = ∏ p ∈ s.primeFactors \ a.primeFactors, (p : ℝ) := by
    calc
      ((s / a : ℕ) : ℝ) = ((∏ p ∈ s.primeFactors \ a.primeFactors, p : ℕ) : ℝ) := by
        rw [← hcof]
      _ = ∏ p ∈ s.primeFactors \ a.primeFactors, (p : ℝ) := by rw [Nat.cast_prod]
  calc
    kernelSelK a 1 / ((s / a : ℕ) : ℝ)
        = (∏ p ∈ a.primeFactors, (hSel1 p - 1 / (p : ℝ))) /
            (∏ p ∈ s.primeFactors \ a.primeFactors, (p : ℝ)) := by
      rw [kernelSelK_first a hasq, hcast]
    _ = (∏ p ∈ a.primeFactors, (hSel1 p - 1 / (p : ℝ))) *
            ((∏ p ∈ s.primeFactors \ a.primeFactors, (p : ℝ))⁻¹) := by
      rw [div_eq_mul_inv]
    _ = (∏ p ∈ a.primeFactors, (hSel1 p - 1 / (p : ℝ))) *
            (∏ p ∈ s.primeFactors \ a.primeFactors, ((p : ℝ)⁻¹)) := by
      rw [(Finset.prod_inv_distrib (f := fun p : ℕ => (p : ℝ))).symm]
    _ = (∏ p ∈ a.primeFactors, (hSel1 p - 1 / (p : ℝ))) *
            (∏ p ∈ s.primeFactors \ a.primeFactors, (1 / (p : ℝ))) := by
      congr 1
      apply Finset.prod_congr rfl
      intro p hp
      exact (inv_eq_one_div (p : ℝ))

#print axioms kernelSelK_first_divisor

/-- The second label has the same summand shape. -/
theorem kernelSelK_second_divisor (t b : ℕ) (ht : Squarefree t) (hb : b ∈ t.divisors) :
    kernelSelK 1 b / ((t / b : ℕ) : ℝ) =
      (∏ p ∈ b.primeFactors, (hSel2 p - 1 / (p : ℝ))) *
      (∏ p ∈ t.primeFactors \ b.primeFactors, (1 / (p : ℝ))) := by
  have hbsq : Squarefree b := ht.squarefree_of_dvd (Nat.dvd_of_mem_divisors hb)
  have hcof : (∏ p ∈ t.primeFactors \ b.primeFactors, p) = t / b :=
    cofactor_eq_prod_sdiff t b ht hb
  have hcast : ((t / b : ℕ) : ℝ) = ∏ p ∈ t.primeFactors \ b.primeFactors, (p : ℝ) := by
    calc
      ((t / b : ℕ) : ℝ) = ((∏ p ∈ t.primeFactors \ b.primeFactors, p : ℕ) : ℝ) := by
        rw [← hcof]
      _ = ∏ p ∈ t.primeFactors \ b.primeFactors, (p : ℝ) := by rw [Nat.cast_prod]
  calc
    kernelSelK 1 b / ((t / b : ℕ) : ℝ)
        = (∏ p ∈ b.primeFactors, (hSel2 p - 1 / (p : ℝ))) /
            (∏ p ∈ t.primeFactors \ b.primeFactors, (p : ℝ)) := by
      rw [kernelSelK_second b hbsq, hcast]
    _ = (∏ p ∈ b.primeFactors, (hSel2 p - 1 / (p : ℝ))) *
            ((∏ p ∈ t.primeFactors \ b.primeFactors, (p : ℝ))⁻¹) := by
      rw [div_eq_mul_inv]
    _ = (∏ p ∈ b.primeFactors, (hSel2 p - 1 / (p : ℝ))) *
            (∏ p ∈ t.primeFactors \ b.primeFactors, ((p : ℝ)⁻¹)) := by
      rw [(Finset.prod_inv_distrib (f := fun p : ℕ => (p : ℝ))).symm]
    _ = (∏ p ∈ b.primeFactors, (hSel2 p - 1 / (p : ℝ))) *
            (∏ p ∈ t.primeFactors \ b.primeFactors, (1 / (p : ℝ))) := by
      congr 1
      apply Finset.prod_congr rfl
      intro p hp
      exact (inv_eq_one_div (p : ℝ))

#print axioms kernelSelK_second_divisor

/-- The one-variable divisor sum of the first label equals the product of the
first Selberg weights. -/
theorem sum_kernelSelK_first (s : ℕ) (hs : Squarefree s) :
    (∑ a ∈ s.divisors, kernelSelK a 1 / ((s / a : ℕ) : ℝ)) =
      ∏ p ∈ s.primeFactors, hSel1 p := by
  have hmain := sum_divisor_weight_aux hSel1 s hs
  rw [← hmain]
  apply Finset.sum_congr rfl
  intro a ha
  exact kernelSelK_first_divisor s a hs ha

#print axioms sum_kernelSelK_first

/-- The one-variable divisor sum of the second label equals the product of the
second Selberg weights. -/
theorem sum_kernelSelK_second (t : ℕ) (ht : Squarefree t) :
    (∑ b ∈ t.divisors, kernelSelK 1 b / ((t / b : ℕ) : ℝ)) =
      ∏ p ∈ t.primeFactors, hSel2 p := by
  have hmain := sum_divisor_weight_aux hSel2 t ht
  rw [← hmain]
  apply Finset.sum_congr rfl
  intro b hb
  exact kernelSelK_second_divisor t b ht hb

#print axioms sum_kernelSelK_second

/-! ## Main identity: the Selberg rectangle is the divisor sum of the kernel -/

/-- For coprime squarefree `s, t` the Selberg rectangle weight equals the
divisor sum of the Selberg kernel. -/
theorem labelSelA_eq_kernelSelK_sum (s t : ℕ)
    (hs : Squarefree s) (ht : Squarefree t) (hst : s.Coprime t) :
    labelSelA s t =
      ∑ a ∈ s.divisors, ∑ b ∈ t.divisors,
        kernelSelK a b / (((s / a : ℕ) : ℝ) * ((t / b : ℕ) : ℝ)) := by
  have hsplit : ∀ a ∈ s.divisors, ∀ b ∈ t.divisors,
      kernelSelK a b = kernelSelK a 1 * kernelSelK 1 b := by
    intro a ha b hb
    have hasq : Squarefree a := hs.squarefree_of_dvd (Nat.dvd_of_mem_divisors ha)
    have hbsq : Squarefree b := ht.squarefree_of_dvd (Nat.dvd_of_mem_divisors hb)
    have hab : a.Coprime b :=
      hst.of_dvd (Nat.dvd_of_mem_divisors ha) (Nat.dvd_of_mem_divisors hb)
    rw [kernelSelK_coprime a b hasq hbsq hab, kernelSelK_first a hasq,
      kernelSelK_second b hbsq]
  calc
    labelSelA s t = (∏ p ∈ s.primeFactors, hSel1 p) *
        (∏ p ∈ t.primeFactors, hSel2 p) := rfl
    _ = (∑ a ∈ s.divisors, kernelSelK a 1 / ((s / a : ℕ) : ℝ)) *
        (∑ b ∈ t.divisors, kernelSelK 1 b / ((t / b : ℕ) : ℝ)) := by
      rw [sum_kernelSelK_first s hs, sum_kernelSelK_second t ht]
    _ = ∑ a ∈ s.divisors, ∑ b ∈ t.divisors,
        (kernelSelK a 1 / ((s / a : ℕ) : ℝ)) *
        (kernelSelK 1 b / ((t / b : ℕ) : ℝ)) :=
      Finset.sum_mul_sum s.divisors t.divisors
        (fun a => kernelSelK a 1 / ((s / a : ℕ) : ℝ))
        (fun b => kernelSelK 1 b / ((t / b : ℕ) : ℝ))
    _ = ∑ a ∈ s.divisors, ∑ b ∈ t.divisors,
        kernelSelK a b / (((s / a : ℕ) : ℝ) * ((t / b : ℕ) : ℝ)) := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      rw [hsplit a ha b hb]
      rw [div_mul_eq_div_mul_one_div, div_eq_mul_inv]
      ring

#print axioms labelSelA_eq_kernelSelK_sum

/-! ## Summing over `s ≤ X`, `t ≤ Y` -/

/-- The main identity summed over squarefree coprime `s ≤ X`, `t ≤ Y`. -/
theorem labelSelA_sum_eq_kernelSelK_sum (X Y : ℕ) :
    (∑ s ∈ (Finset.range (X + 1)).filter (fun s => Squarefree s),
       ∑ t ∈ (Finset.range (Y + 1)).filter (fun t => Squarefree t),
         (if s.Coprime t then labelSelA s t else 0))
    =
    (∑ s ∈ (Finset.range (X + 1)).filter (fun s => Squarefree s),
       ∑ t ∈ (Finset.range (Y + 1)).filter (fun t => Squarefree t),
         (if s.Coprime t then
            ∑ a ∈ s.divisors, ∑ b ∈ t.divisors,
              kernelSelK a b / (((s / a : ℕ) : ℝ) * ((t / b : ℕ) : ℝ))
          else 0)) := by
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro t ht
  have hsq : Squarefree s := (Finset.mem_filter.mp hs).2
  have htq : Squarefree t := (Finset.mem_filter.mp ht).2
  by_cases hst : s.Coprime t
  · rw [ite_eq_left hst, ite_eq_left hst]
    exact labelSelA_eq_kernelSelK_sum s t hsq htq hst
  · rw [ite_eq_right hst, ite_eq_right hst]

#print axioms labelSelA_sum_eq_kernelSelK_sum

/-! ## The harmonic convolution of the Selberg kernel -/

/-- Summing the divisor sum of the Selberg kernel over `s ≤ X`, `t ≤ Y` and
reindexing by multiples gives the kernel times the two harmonic numbers. -/
theorem kernelSelK_harmonic_rectangle (X Y : ℕ) :
    (∑ s ∈ Finset.range (X + 1), ∑ t ∈ Finset.range (Y + 1),
        ∑ a ∈ s.divisors, ∑ b ∈ t.divisors,
          kernelSelK a b / (((s / a : ℕ) : ℝ) * ((t / b : ℕ) : ℝ)))
    = (∑ a ∈ Finset.range (X + 1), ∑ b ∈ Finset.range (Y + 1),
        kernelSelK a b * (harmonic (X / a) : ℝ) * (harmonic (Y / b) : ℝ)) := by
  have hswap : (∑ s ∈ Finset.range (X + 1), ∑ t ∈ Finset.range (Y + 1),
        ∑ a ∈ s.divisors, ∑ b ∈ t.divisors,
          kernelSelK a b / (((s / a : ℕ) : ℝ) * ((t / b : ℕ) : ℝ)))
      = ∑ s ∈ Finset.range (X + 1), ∑ a ∈ s.divisors,
          ∑ t ∈ Finset.range (Y + 1), ∑ b ∈ t.divisors,
            kernelSelK a b / (((s / a : ℕ) : ℝ) * ((t / b : ℕ) : ℝ)) := by
    apply Finset.sum_congr rfl
    intro s hs
    have h := Finset.sum_comm (s := Finset.range (Y + 1)) (t := s.divisors)
      (f := fun t a => ∑ b ∈ t.divisors,
        kernelSelK a b / (((s / a : ℕ) : ℝ) * ((t / b : ℕ) : ℝ)))
    rw [h]
  calc
    (∑ s ∈ Finset.range (X + 1), ∑ t ∈ Finset.range (Y + 1),
        ∑ a ∈ s.divisors, ∑ b ∈ t.divisors,
          kernelSelK a b / (((s / a : ℕ) : ℝ) * ((t / b : ℕ) : ℝ)))
        = ∑ s ∈ Finset.range (X + 1), ∑ a ∈ s.divisors,
            ∑ t ∈ Finset.range (Y + 1), ∑ b ∈ t.divisors,
              (1 / ((s / a : ℕ) : ℝ)) *
                (kernelSelK a b / ((t / b : ℕ) : ℝ)) := by
          rw [hswap]
          apply Finset.sum_congr rfl
          intro s hs
          apply Finset.sum_congr rfl
          intro a ha
          apply Finset.sum_congr rfl
          intro t ht
          apply Finset.sum_congr rfl
          intro b hb
          exact div_mul_eq_one_div_mul_div _ _ _
    _ = ∑ s ∈ Finset.range (X + 1), ∑ a ∈ s.divisors,
          (∑ t ∈ Finset.range (Y + 1), ∑ b ∈ t.divisors,
            kernelSelK a b / ((t / b : ℕ) : ℝ)) / ((s / a : ℕ) : ℝ) := by
        apply Finset.sum_congr rfl
        intro s hs
        apply Finset.sum_congr rfl
        intro a ha
        calc
          (∑ t ∈ Finset.range (Y + 1), ∑ b ∈ t.divisors,
              (1 / ((s / a : ℕ) : ℝ)) * (kernelSelK a b / ((t / b : ℕ) : ℝ)))
              = (1 / ((s / a : ℕ) : ℝ)) *
                  (∑ t ∈ Finset.range (Y + 1), ∑ b ∈ t.divisors,
                    kernelSelK a b / ((t / b : ℕ) : ℝ)) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro t ht
                rw [Finset.mul_sum]
          _ = (∑ t ∈ Finset.range (Y + 1), ∑ b ∈ t.divisors,
              kernelSelK a b / ((t / b : ℕ) : ℝ)) / ((s / a : ℕ) : ℝ) := by
                rw [div_eq_mul_inv]
                ring
    _ = ∑ a ∈ Finset.range (X + 1),
          (∑ t ∈ Finset.range (Y + 1), ∑ b ∈ t.divisors,
            kernelSelK a b / ((t / b : ℕ) : ℝ)) * (harmonic (X / a) : ℝ) := by
        rw [sum_divisor_recip (fun a => ∑ t ∈ Finset.range (Y + 1),
          ∑ b ∈ t.divisors, kernelSelK a b / ((t / b : ℕ) : ℝ)) X]
    _ = ∑ a ∈ Finset.range (X + 1),
          (∑ b ∈ Finset.range (Y + 1),
            kernelSelK a b * (harmonic (Y / b) : ℝ)) * (harmonic (X / a) : ℝ) := by
        apply Finset.sum_congr rfl
        intro a ha
        have h := sum_divisor_recip (fun b => kernelSelK a b) Y
        rw [h]
    _ = ∑ a ∈ Finset.range (X + 1), ∑ b ∈ Finset.range (Y + 1),
          kernelSelK a b * (harmonic (Y / b) : ℝ) * (harmonic (X / a) : ℝ) := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.sum_mul]
    _ = ∑ a ∈ Finset.range (X + 1), ∑ b ∈ Finset.range (Y + 1),
          kernelSelK a b * (harmonic (X / a) : ℝ) * (harmonic (Y / b) : ℝ) := by
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro b hb
        ring

#print axioms kernelSelK_harmonic_rectangle

end
end MidpointDebit
