import MidpointDebitKernel
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# The labelled arithmetic rectangle is the harmonic convolution of the local kernels

Copyright 2026 Yanhao Huang and Contributors from the Goldbach Open Conjecture.
SPDX-License-Identifier: MIT

本文件补上 README 第 55 行指出的缺口：把带标签的算术矩形与局部核乘积的
调和卷积等同起来。

局部核 `localK` 是 `(1 - x/p)(1 - y/p)(1 + h1 x + h2 y)` 中 `x^i y^j` 的系数。
对互素平方自由的 `s, t`，每个素数至多出现在 `s` 或 `t` 之一中，于是

```
A(s,t) = sum_{a|s} sum_{b|t} K(a,b) / ((s/a)(t/b))
```

其中 `A(s,t)` 是 `s` 的素因子上第一标签权与 `t` 的素因子上第二标签权的乘积，
`K(a,b)` 是局部核按素因子相乘。本文件先证明单变量情形（平方自由的 `s` 上，
`sum_{a|s} K(a,1)/(s/a)` 等于 `s` 的素因子上第一标签权之积），
再用双变量分解与求和换序得到主定理。
-/

namespace MidpointDebit
open Finset
open scoped Classical
noncomputable section

/-! ## 平方自由数上的 `p`-进赋值 -/

/-- 平方自由的数中，素因子只出现一次。 -/
theorem padicValNat_mem_primeFactors {p a : ℕ} (ha : Squarefree a)
    (hp : p ∈ a.primeFactors) : padicValNat p a = 1 := by
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ a := Nat.dvd_of_mem_primeFactors hp
  have hsq : ¬ p * p ∣ a := (Nat.squarefree_iff_prime_squarefree.mp ha) p hprime
  rw [Nat.padicValNat_def]
  refine multiplicity_eq_of_dvd_of_not_dvd (k := 1) (by simpa using hdvd) ?_
  rwa [pow_two]

/-- 素数不整除 `1`。 -/
theorem padicValNat_one (p : ℕ) (hp : p.Prime) : padicValNat p 1 = 0 := by
  have h2 : 2 ≤ p := hp.two_le
  rw [Nat.padicValNat_def]
  refine multiplicity_eq_of_dvd_of_not_dvd (k := 0) (by simp) ?_
  intro h
  have h3 : p ≤ 1 := Nat.le_of_dvd (by omega) (by simpa using h)
  omega

/-- 不整除的素数不出现在赋值里。 -/
theorem padicValNat_eq_zero_of_not_dvd {p a : ℕ} (hp : p.Prime) (h : ¬ p ∣ a) :
    padicValNat p a = 0 := by
  rw [Nat.padicValNat_def]
  refine multiplicity_eq_of_dvd_of_not_dvd (k := 0) (by simp) ?_
  rwa [pow_one]

/-! ## 核在互素平方自由对上的分解 -/

/-- 第一标签的核：只取第一局部因子的乘积。 -/
theorem kernelK_first (P₀ Z a : ℕ) (ha : Squarefree a) :
    kernelK P₀ Z a 1 = ∏ p ∈ a.primeFactors, (h1 P₀ Z p - 1 / (p : ℝ)) := by
  have ha0 : a ≠ 0 := ha.ne_zero
  have hmul : (a * 1).primeFactors = a.primeFactors := by
    rw [Nat.primeFactors_mul ha0 one_ne_zero]
    simp
  rw [kernelK, hmul]
  apply Finset.prod_congr rfl
  intro p hp
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hv1 := padicValNat_mem_primeFactors ha hp
  have hv2 := padicValNat_one p hprime
  rw [hv1, hv2]
  exact (localK_second_zero p (h1 P₀ Z p) (h2 P₀ p)).2.1

/-- 第二标签的核：只取第二局部因子的乘积。 -/
theorem kernelK_second (P₀ Z b : ℕ) (hb : Squarefree b) :
    kernelK P₀ Z 1 b = ∏ p ∈ b.primeFactors, (h2 P₀ p - 1 / (p : ℝ)) := by
  have hb0 : b ≠ 0 := hb.ne_zero
  have hmul : (1 * b).primeFactors = b.primeFactors := by
    rw [Nat.primeFactors_mul one_ne_zero hb0]
    simp
  rw [kernelK, hmul]
  apply Finset.prod_congr rfl
  intro p hp
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hv1 := padicValNat_one p hprime
  have hv2 := padicValNat_mem_primeFactors hb hp
  rw [hv1, hv2]
  exact (localK_first_zero p (h1 P₀ Z p) (h2 P₀ p)).2.1

/-- 互素平方自由对上的核分解：两个标签的局部因子分开。 -/
theorem kernelK_coprime (P₀ Z a b : ℕ) (ha : Squarefree a) (hb : Squarefree b)
    (hab : a.Coprime b) :
    kernelK P₀ Z a b =
      (∏ p ∈ a.primeFactors, (h1 P₀ Z p - 1 / (p : ℝ))) *
      (∏ p ∈ b.primeFactors, (h2 P₀ p - 1 / (p : ℝ))) := by
  have hmul : (a * b).primeFactors = a.primeFactors ∪ b.primeFactors :=
    Nat.Coprime.primeFactors_mul hab
  have hdisj : Disjoint a.primeFactors b.primeFactors := Nat.Coprime.disjoint_primeFactors hab
  rw [kernelK, hmul, Finset.prod_union hdisj]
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
    exact (localK_second_zero p (h1 P₀ Z p) (h2 P₀ p)).2.1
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
    exact (localK_first_zero p (h1 P₀ Z p) (h2 P₀ p)).2.1

/-! ## 单变量除数和 -/

/-- 平方自由 `s` 上，平方自由除数与素因子子集的双射给出除数和。 -/
theorem sum_divisor_weight_aux (w : ℕ → ℝ) (s : ℕ) (hs : Squarefree s) :
    (∑ a ∈ s.divisors,
        (∏ p ∈ a.primeFactors, (w p - 1 / (p : ℝ))) *
        (∏ p ∈ s.primeFactors \ a.primeFactors, (1 / (p : ℝ)))) =
      ∏ p ∈ s.primeFactors, w p := by
  calc
    _ = ∑ T ∈ s.primeFactors.powerset,
        (∏ p ∈ T, (w p - 1 / (p : ℝ))) *
        (∏ p ∈ s.primeFactors \ T, (1 / (p : ℝ))) := by
      refine Finset.sum_bij' (fun a _ => a.primeFactors) (fun T _ => ∏ p ∈ T, p) ?_ ?_ ?_ ?_ ?_
      · intro a ha
        exact mem_powerset.mpr (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors ha)
          (Nat.ne_zero_of_mem_divisors ha))
      · intro T hT
        refine Nat.mem_divisors.mpr ⟨?_, hs.ne_zero⟩
        have hprod : (∏ p ∈ s.primeFactors \ T, p) * (∏ p ∈ T, p) =
            ∏ p ∈ s.primeFactors, p :=
          Finset.prod_sdiff (f := id) (mem_powerset.mp hT)
        rw [Nat.prod_primeFactors_of_squarefree hs] at hprod
        refine ⟨∏ p ∈ s.primeFactors \ T, p, ?_⟩
        calc
          s = (∏ p ∈ s.primeFactors \ T, p) * (∏ p ∈ T, p) := hprod.symm
          _ = (∏ p ∈ T, p) * (∏ p ∈ s.primeFactors \ T, p) := mul_comm _ _
      · intro a ha
        exact Nat.prod_primeFactors_of_squarefree
          (hs.squarefree_of_dvd (Nat.dvd_of_mem_divisors ha))
      · intro T hT
        refine Nat.primeFactors_prod ?_
        intro p hp
        exact Nat.prime_of_mem_primeFactors (mem_powerset.mp hT hp)
      · intro a ha
        rfl
    _ = ∏ p ∈ s.primeFactors, ((w p - 1 / (p : ℝ)) + 1 / (p : ℝ)) :=
      (Finset.prod_add (fun p => w p - 1 / (p : ℝ)) (fun p => 1 / (p : ℝ))
        s.primeFactors).symm
    _ = ∏ p ∈ s.primeFactors, w p := by
      apply Finset.prod_congr rfl
      intro p hp
      ring

/-- 第一标签权版本。 -/
theorem sum_divisor_weight (P₀ Z s : ℕ) (hs : Squarefree s) :
    (∑ a ∈ s.divisors,
        (∏ p ∈ a.primeFactors, (h1 P₀ Z p - 1 / (p : ℝ))) *
        (∏ p ∈ s.primeFactors \ a.primeFactors, (1 / (p : ℝ)))) =
      ∏ p ∈ s.primeFactors, h1 P₀ Z p :=
  sum_divisor_weight_aux (fun p => h1 P₀ Z p) s hs

/-- 第二标签权版本。 -/
theorem sum_divisor_weight_second (P₀ Z t : ℕ) (ht : Squarefree t) :
    (∑ b ∈ t.divisors,
        (∏ p ∈ b.primeFactors, (h2 P₀ p - 1 / (p : ℝ))) *
        (∏ p ∈ t.primeFactors \ b.primeFactors, (1 / (p : ℝ)))) =
      ∏ p ∈ t.primeFactors, h2 P₀ p :=
  sum_divisor_weight_aux (fun p => h2 P₀ p) t ht

/-- 余因子是素因子补集上的乘积。 -/
theorem cofactor_eq_prod_sdiff (s a : ℕ) (hs : Squarefree s) (ha : a ∈ s.divisors) :
    (∏ p ∈ s.primeFactors \ a.primeFactors, p) = s / a := by
  have hasq : Squarefree a := hs.squarefree_of_dvd (Nat.dvd_of_mem_divisors ha)
  have hprod : ∏ p ∈ a.primeFactors, p = a := Nat.prod_primeFactors_of_squarefree hasq
  have hsub : a.primeFactors ⊆ s.primeFactors :=
    Nat.primeFactors_mono (Nat.dvd_of_mem_divisors ha) (Nat.ne_zero_of_mem_divisors ha)
  rw [Nat.prod_primeFactors_sdiff_of_squarefree hs hsub, hprod]

/-- 除数和的被加项就是核除以余因子。 -/
theorem kernelK_first_divisor (P₀ Z s a : ℕ) (hs : Squarefree s) (ha : a ∈ s.divisors) :
    kernelK P₀ Z a 1 / ((s / a : ℕ) : ℝ) =
      (∏ p ∈ a.primeFactors, (h1 P₀ Z p - 1 / (p : ℝ))) *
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
    kernelK P₀ Z a 1 / ((s / a : ℕ) : ℝ)
        = (∏ p ∈ a.primeFactors, (h1 P₀ Z p - 1 / (p : ℝ))) /
            (∏ p ∈ s.primeFactors \ a.primeFactors, (p : ℝ)) := by
      rw [kernelK_first P₀ Z a hasq, hcast]
    _ = (∏ p ∈ a.primeFactors, (h1 P₀ Z p - 1 / (p : ℝ))) *
            ((∏ p ∈ s.primeFactors \ a.primeFactors, (p : ℝ))⁻¹) := by
      rw [div_eq_mul_inv]
    _ = (∏ p ∈ a.primeFactors, (h1 P₀ Z p - 1 / (p : ℝ))) *
            (∏ p ∈ s.primeFactors \ a.primeFactors, ((p : ℝ)⁻¹)) := by
      rw [(Finset.prod_inv_distrib (f := fun p : ℕ => (p : ℝ))).symm]
    _ = (∏ p ∈ a.primeFactors, (h1 P₀ Z p - 1 / (p : ℝ))) *
            (∏ p ∈ s.primeFactors \ a.primeFactors, (1 / (p : ℝ))) := by
      congr 1
      apply Finset.prod_congr rfl
      intro p hp
      exact (inv_eq_one_div (p : ℝ))

/-- 第二标签的被加项同样是核除以余因子。 -/
theorem kernelK_second_divisor (P₀ Z t b : ℕ) (ht : Squarefree t) (hb : b ∈ t.divisors) :
    kernelK P₀ Z 1 b / ((t / b : ℕ) : ℝ) =
      (∏ p ∈ b.primeFactors, (h2 P₀ p - 1 / (p : ℝ))) *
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
    kernelK P₀ Z 1 b / ((t / b : ℕ) : ℝ)
        = (∏ p ∈ b.primeFactors, (h2 P₀ p - 1 / (p : ℝ))) /
            (∏ p ∈ t.primeFactors \ b.primeFactors, (p : ℝ)) := by
      rw [kernelK_second P₀ Z b hbsq, hcast]
    _ = (∏ p ∈ b.primeFactors, (h2 P₀ p - 1 / (p : ℝ))) *
            ((∏ p ∈ t.primeFactors \ b.primeFactors, (p : ℝ))⁻¹) := by
      rw [div_eq_mul_inv]
    _ = (∏ p ∈ b.primeFactors, (h2 P₀ p - 1 / (p : ℝ))) *
            (∏ p ∈ t.primeFactors \ b.primeFactors, ((p : ℝ)⁻¹)) := by
      rw [(Finset.prod_inv_distrib (f := fun p : ℕ => (p : ℝ))).symm]
    _ = (∏ p ∈ b.primeFactors, (h2 P₀ p - 1 / (p : ℝ))) *
            (∏ p ∈ t.primeFactors \ b.primeFactors, (1 / (p : ℝ))) := by
      congr 1
      apply Finset.prod_congr rfl
      intro p hp
      exact (inv_eq_one_div (p : ℝ))

/-- 第一标签的单变量除数和等于素因子上的标签权乘积。 -/
theorem sum_kernelK_first (P₀ Z s : ℕ) (hs : Squarefree s) :
    (∑ a ∈ s.divisors, kernelK P₀ Z a 1 / ((s / a : ℕ) : ℝ)) =
      ∏ p ∈ s.primeFactors, h1 P₀ Z p := by
  have hmain := sum_divisor_weight P₀ Z s hs
  rw [← hmain]
  apply Finset.sum_congr rfl
  intro a ha
  exact kernelK_first_divisor P₀ Z s a hs ha

/-- 第二标签的单变量除数和等于素因子上的标签权乘积。 -/
theorem sum_kernelK_second (P₀ Z t : ℕ) (ht : Squarefree t) :
    (∑ b ∈ t.divisors, kernelK P₀ Z 1 b / ((t / b : ℕ) : ℝ)) =
      ∏ p ∈ t.primeFactors, h2 P₀ p := by
  have hmain := sum_divisor_weight_second P₀ Z t ht
  rw [← hmain]
  apply Finset.sum_congr rfl
  intro b hb
  exact kernelK_second_divisor P₀ Z t b ht hb

/-! ## 主定理：带标签的算术矩形等于核的除数和 -/

/-- 对互素平方自由的 `s, t`，带标签的矩形权等于局部核乘积的除数和。 -/
theorem labelA_eq_kernel_sum (P₀ Z s t : ℕ)
    (hs : Squarefree s) (ht : Squarefree t) (hst : s.Coprime t) :
    labelA P₀ Z s t =
      ∑ a ∈ s.divisors, ∑ b ∈ t.divisors,
        kernelK P₀ Z a b / (((s / a : ℕ) : ℝ) * ((t / b : ℕ) : ℝ)) := by
  have hsplit : ∀ a ∈ s.divisors, ∀ b ∈ t.divisors,
      kernelK P₀ Z a b = kernelK P₀ Z a 1 * kernelK P₀ Z 1 b := by
    intro a ha b hb
    have hasq : Squarefree a := hs.squarefree_of_dvd (Nat.dvd_of_mem_divisors ha)
    have hbsq : Squarefree b := ht.squarefree_of_dvd (Nat.dvd_of_mem_divisors hb)
    have hab : a.Coprime b :=
      hst.of_dvd (Nat.dvd_of_mem_divisors ha) (Nat.dvd_of_mem_divisors hb)
    rw [kernelK_coprime P₀ Z a b hasq hbsq hab, kernelK_first P₀ Z a hasq,
      kernelK_second P₀ Z b hbsq]
  calc
    labelA P₀ Z s t = (∏ p ∈ s.primeFactors, h1 P₀ Z p) *
        (∏ p ∈ t.primeFactors, h2 P₀ p) := rfl
    _ = (∑ a ∈ s.divisors, kernelK P₀ Z a 1 / ((s / a : ℕ) : ℝ)) *
        (∑ b ∈ t.divisors, kernelK P₀ Z 1 b / ((t / b : ℕ) : ℝ)) := by
      rw [sum_kernelK_first P₀ Z s hs, sum_kernelK_second P₀ Z t ht]
    _ = ∑ a ∈ s.divisors, ∑ b ∈ t.divisors,
        (kernelK P₀ Z a 1 / ((s / a : ℕ) : ℝ)) *
        (kernelK P₀ Z 1 b / ((t / b : ℕ) : ℝ)) :=
      Finset.sum_mul_sum s.divisors t.divisors
        (fun a => kernelK P₀ Z a 1 / ((s / a : ℕ) : ℝ))
        (fun b => kernelK P₀ Z 1 b / ((t / b : ℕ) : ℝ))
    _ = ∑ a ∈ s.divisors, ∑ b ∈ t.divisors,
        kernelK P₀ Z a b / (((s / a : ℕ) : ℝ) * ((t / b : ℕ) : ℝ)) := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      rw [hsplit a ha b hb]
      rw [div_mul_eq_div_mul_one_div, div_eq_mul_inv]
      ring

/-! ## 对 `s ≤ X`、`t ≤ Y` 求和 -/

/-- 把主定理对平方自由且互素的 `s ≤ X`、`t ≤ Y` 求和，得到矩形权与核除数和
的等式。这是 README 第 55 行所说的算术矩形与核乘积的等同。 -/
theorem labelA_sum_eq_kernel_sum (P₀ Z X Y : ℕ) :
    (∑ s ∈ (Finset.range (X + 1)).filter (fun s => Squarefree s),
       ∑ t ∈ (Finset.range (Y + 1)).filter (fun t => Squarefree t),
         (if s.Coprime t then labelA P₀ Z s t else 0))
    =
    (∑ s ∈ (Finset.range (X + 1)).filter (fun s => Squarefree s),
       ∑ t ∈ (Finset.range (Y + 1)).filter (fun t => Squarefree t),
         (if s.Coprime t then
            ∑ a ∈ s.divisors, ∑ b ∈ t.divisors,
              kernelK P₀ Z a b / (((s / a : ℕ) : ℝ) * ((t / b : ℕ) : ℝ))
          else 0)) := by
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro t ht
  have hsq : Squarefree s := (Finset.mem_filter.mp hs).2
  have htq : Squarefree t := (Finset.mem_filter.mp ht).2
  by_cases hst : s.Coprime t
  · rw [ite_eq_left hst, ite_eq_left hst]
    exact labelA_eq_kernel_sum P₀ Z s t hsq htq hst
  · rw [ite_eq_right hst, ite_eq_right hst]

/-! ## 对倍数求和：核的调和卷积 -/

/-- 调和数的实数版本：`1` 到 `n` 的倒数和。 -/
theorem harmonic_eq_sum_Icc_real (n : ℕ) :
    (harmonic n : ℝ) = ∑ i ∈ Finset.Icc 1 n, (1 / (i : ℝ)) := by
  have hcast : (harmonic n : ℝ) = ∑ i ∈ Finset.Icc 1 n, ↑((↑i : ℚ)⁻¹) := by
    rw [harmonic_eq_sum_Icc]
    exact Rat.cast_sum (α := ℝ) (Finset.Icc 1 n) (fun i => (↑i : ℚ)⁻¹)
  rw [hcast]
  apply Finset.sum_congr rfl
  intro i hi
  have h1 : ↑((↑i : ℚ)⁻¹) = ((↑i : ℚ) : ℝ)⁻¹ := Rat.cast_inv _
  have h2 : ((↑i : ℚ) : ℝ) = (i : ℝ) := Rat.cast_natCast i
  have h3 : (i : ℝ)⁻¹ = 1 / (i : ℝ) := inv_eq_one_div _
  rw [h1, h2, h3]

/-- 从 `1` 到 `n` 的倒数和等于调和数。 -/
theorem sum_recip_range_eq_harmonic (n : ℕ) :
    (∑ c ∈ (Finset.range (n + 1)).filter (fun c => 0 < c), 1 / ((c : ℕ) : ℝ))
      = (harmonic n : ℝ) := by
  have hset : (Finset.range (n + 1)).filter (fun c => 0 < c) = Finset.Icc 1 n := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [hset]
  exact (harmonic_eq_sum_Icc_real n).symm

/-- 把 `s ≤ X` 上的除数和换到余因子 `c = s/a` 上。
条件 `F 0 s = 0` 使 `a = 0` 的那一片两边同时为零；事实上 `0` 只整除 `0`，
所以 `0` 不是任何非零 `s` 的除数，这一条件可以进一步去掉。 -/
theorem sum_divisor_reindex (F : ℕ → ℕ → ℝ) (X : ℕ) (h0 : ∀ s, F 0 s = 0) :
    (∑ s ∈ Finset.range (X + 1), ∑ a ∈ s.divisors, F a s)
      = ∑ a ∈ Finset.range (X + 1),
          ∑ c ∈ (Finset.range (X / a + 1)).filter (fun c => 0 < c), F a (a * c) := by
  have hsub : ∀ s ∈ Finset.range (X + 1), s.divisors ⊆ Finset.range (X + 1) := by
    intro s hs a ha
    have hne := Nat.ne_zero_of_mem_divisors ha
    have hd := Nat.dvd_of_mem_divisors ha
    have hle : a ≤ s := Nat.le_of_dvd (by omega) hd
    have hle2 : s ≤ X := by
      have := Finset.mem_range.mp hs
      omega
    exact Finset.mem_range.mpr (by omega)
  have hflat : ∀ s ∈ Finset.range (X + 1),
      (∑ a ∈ s.divisors, F a s)
        = ∑ a ∈ Finset.range (X + 1), (if a ∈ s.divisors then F a s else 0) := by
    intro s hs
    calc
      (∑ a ∈ s.divisors, F a s)
          = ∑ a ∈ s.divisors, (if a ∈ s.divisors then F a s else 0) := by
            apply Finset.sum_congr rfl
            intro a ha
            simp [ha]
      _ = ∑ a ∈ Finset.range (X + 1), (if a ∈ s.divisors then F a s else 0) := by
            exact Finset.sum_subset (hsub s hs) (fun a ha hn => by simp [hn])
  calc
    (∑ s ∈ Finset.range (X + 1), ∑ a ∈ s.divisors, F a s)
        = ∑ s ∈ Finset.range (X + 1), ∑ a ∈ Finset.range (X + 1),
            (if a ∈ s.divisors then F a s else 0) := by
          apply Finset.sum_congr rfl
          intro s hs
          rw [hflat s hs]
    _ = ∑ a ∈ Finset.range (X + 1),
            ∑ s ∈ Finset.range (X + 1), (if a ∈ s.divisors then F a s else 0) := by
          have hswap := Finset.sum_comm (s := Finset.range (X + 1))
            (t := Finset.range (X + 1))
            (f := fun s a => (if a ∈ s.divisors then F a s else 0))
          rw [hswap]
    _ = ∑ a ∈ Finset.range (X + 1),
        ∑ s ∈ (Finset.range (X + 1)).filter (fun s => a ∈ s.divisors), F a s := by
          apply Finset.sum_congr rfl
          intro a ha
          calc
            (∑ s ∈ Finset.range (X + 1), (if a ∈ s.divisors then F a s else 0))
                = ∑ s ∈ (Finset.range (X + 1)).filter (fun s => a ∈ s.divisors),
                    (if a ∈ s.divisors then F a s else 0) := by
                  have hsub := Finset.filter_subset (fun s => a ∈ s.divisors)
                    (Finset.range (X + 1))
                  have hzero : (∑ s ∈ Finset.range (X + 1) \
                      (Finset.range (X + 1)).filter (fun s => a ∈ s.divisors),
                      (if a ∈ s.divisors then F a s else 0)) = 0 := by
                    calc
                      (∑ s ∈ Finset.range (X + 1) \
                          (Finset.range (X + 1)).filter (fun s => a ∈ s.divisors),
                          (if a ∈ s.divisors then F a s else 0))
                          = ∑ s ∈ Finset.range (X + 1) \
                            (Finset.range (X + 1)).filter (fun s => a ∈ s.divisors), 0 := by
                              apply Finset.sum_congr rfl
                              intro s hs
                              have hmem := Finset.mem_sdiff.mp hs
                              have hn : a ∉ s.divisors := by
                                intro hd
                                exact hmem.2 (Finset.mem_filter.mpr ⟨hmem.1, hd⟩)
                              simp [hn]
                      _ = 0 := by simp
                  rw [← Finset.sum_sdiff hsub]
                  rw [hzero]
                  simp
            _ = ∑ s ∈ (Finset.range (X + 1)).filter (fun s => a ∈ s.divisors), F a s := by
                  apply Finset.sum_congr rfl
                  intro s hs
                  have hmem := Finset.mem_filter.mp hs
                  simp [hmem.2]
    _ = ∑ a ∈ Finset.range (X + 1),
        ∑ c ∈ (Finset.range (X / a + 1)).filter (fun c => 0 < c), F a (a * c) := by
          apply Finset.sum_congr rfl
          intro a ha
          by_cases ha0 : a = 0
          · have hL : (∑ s ∈ (Finset.range (X + 1)).filter (fun s => a ∈ s.divisors),
                F a s) = 0 := by
              calc
                (∑ s ∈ (Finset.range (X + 1)).filter (fun s => a ∈ s.divisors), F a s)
                    = ∑ s ∈ (Finset.range (X + 1)).filter (fun s => a ∈ s.divisors), 0 := by
                      apply Finset.sum_congr rfl
                      intro s hs
                      rw [ha0]
                      exact h0 s
                _ = 0 := by simp
            have hR : (∑ c ∈ (Finset.range (X / a + 1)).filter (fun c => 0 < c),
                F a (a * c)) = 0 := by
              calc
                (∑ c ∈ (Finset.range (X / a + 1)).filter (fun c => 0 < c), F a (a * c))
                    = ∑ c ∈ (Finset.range (X / a + 1)).filter (fun c => 0 < c), 0 := by
                      apply Finset.sum_congr rfl
                      intro c hc
                      rw [ha0]
                      exact h0 _
                _ = 0 := by simp
            exact hL.trans hR.symm
          · have hpos : 0 < a := Nat.pos_of_ne_zero ha0
            refine Finset.sum_bij' (fun s _ => s / a) (fun c _ => a * c) ?_ ?_ ?_ ?_ ?_
            · intro s hs
              have hmem := Finset.mem_filter.mp hs
              have hd : a ∣ s := Nat.dvd_of_mem_divisors hmem.2
              have hne : s ≠ 0 := Nat.ne_zero_of_mem_divisors hmem.2
              have hmul : a * (s / a) = s := Nat.mul_div_cancel' hd
              refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
              · rw [Nat.lt_succ_iff]
                apply (Nat.le_div_iff_mul_le hpos).mpr
                rw [Nat.mul_comm, hmul]
                have hle : s ≤ X := by
                  have := Finset.mem_range.mp hmem.1
                  omega
                exact hle
              · have hdivne : s / a ≠ 0 := by
                  intro hz
                  have hz2 : a * (s / a) = s := Nat.mul_div_cancel' hd
                  rw [hz, Nat.mul_zero] at hz2
                  exact hne hz2.symm
                exact Nat.pos_of_ne_zero hdivne
            · intro c hc
              have hmem := Finset.mem_filter.mp hc
              refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
              · rw [Nat.lt_succ_iff]
                have hle : c ≤ X / a := by
                  have := Finset.mem_range.mp hmem.1
                  omega
                rw [Nat.mul_comm]
                exact (Nat.le_div_iff_mul_le hpos).mp hle
              · have hcp : 0 < c := hmem.2
                refine Nat.mem_divisors.mpr ⟨Nat.dvd_mul_right a c,
                    Nat.mul_ne_zero (Nat.ne_of_gt hpos) (Nat.ne_of_gt hcp)⟩
            · intro s hs
              have hmem := Finset.mem_filter.mp hs
              have hd : a ∣ s := Nat.dvd_of_mem_divisors hmem.2
              exact Nat.mul_div_cancel' hd
            · intro c hc
              exact Nat.mul_div_cancel_left c hpos
            · intro s hs
              have hmem := Finset.mem_filter.mp hs
              have hd : a ∣ s := Nat.dvd_of_mem_divisors hmem.2
              rw [Nat.mul_div_cancel' hd]

/-- 调和数 `H_0` 等于零。 -/
theorem harmonic_zero : (harmonic 0 : ℝ) = 0 := by
  rw [harmonic_eq_sum_Icc_real]
  have hIcc : Finset.Icc 1 0 = ∅ := by
    ext c
    simp
  rw [hIcc]
  simp

/-- 单变量版本：核除以余因子的和等于核与调和数的卷积。 -/
theorem sum_divisor_recip (g : ℕ → ℝ) (X : ℕ) :
    (∑ s ∈ Finset.range (X + 1), ∑ a ∈ s.divisors, g a / ((s / a : ℕ) : ℝ))
    = ∑ a ∈ Finset.range (X + 1), g a * (harmonic (X / a) : ℝ) := by
  have h0 : ∀ s, (g 0 / ((s / 0 : ℕ) : ℝ)) = 0 := by
    intro s
    simp [Nat.div_zero]
  rw [sum_divisor_reindex (fun a s => g a / ((s / a : ℕ) : ℝ)) X h0]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases ha0 : a = 0
  · have hL : (∑ c ∈ (Finset.range (X / a + 1)).filter (fun c => 0 < c),
        g a / (((a * c) / a : ℕ) : ℝ)) = 0 := by
      calc
        (∑ c ∈ (Finset.range (X / a + 1)).filter (fun c => 0 < c),
            g a / (((a * c) / a : ℕ) : ℝ))
            = ∑ c ∈ (Finset.range (X / a + 1)).filter (fun c => 0 < c), 0 := by
              apply Finset.sum_congr rfl
              intro c hc
              rw [ha0]
              simp [Nat.div_zero]
        _ = 0 := by simp
    have hR : g a * (harmonic (X / a) : ℝ) = 0 := by
      calc
        g a * (harmonic (X / a) : ℝ) = g a * (harmonic 0 : ℝ) := by rw [ha0, Nat.div_zero]
        _ = 0 := by rw [harmonic_zero]; simp
    exact hL.trans hR.symm
  · have hpos : 0 < a := Nat.pos_of_ne_zero ha0
    calc
      (∑ c ∈ (Finset.range (X / a + 1)).filter (fun c => 0 < c),
          g a / (((a * c) / a : ℕ) : ℝ))
          = g a * (∑ c ∈ (Finset.range (X / a + 1)).filter (fun c => 0 < c),
              1 / ((c : ℕ) : ℝ)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro c hc
            have hcc : (a * c) / a = c := Nat.mul_div_cancel_left c hpos
            rw [hcc]
            ring
      _ = g a * (harmonic (X / a) : ℝ) := by
            rw [sum_recip_range_eq_harmonic]

/-- 实数域中的分式拆分：`x / (u * v)` 等于 `(1 / u) * (x / v)`。 -/
theorem div_mul_eq_one_div_mul_div (x u v : ℝ) :
    x / (u * v) = (1 / u) * (x / v) := by
  rw [div_mul_eq_div_mul_one_div, div_eq_mul_inv]
  ring

/-- 局部核乘积的调和卷积：对 `s ≤ X`、`t ≤ Y` 求和后的核除数和等于
`K(a,b) * H(floor(X/a)) * H(floor(Y/b))` 的和。 -/
theorem kernel_harmonic_rectangle (P₀ Z X Y : ℕ) :
    (∑ s ∈ Finset.range (X + 1), ∑ t ∈ Finset.range (Y + 1),
        ∑ a ∈ s.divisors, ∑ b ∈ t.divisors,
          kernelK P₀ Z a b / (((s / a : ℕ) : ℝ) * ((t / b : ℕ) : ℝ)))
    = (∑ a ∈ Finset.range (X + 1), ∑ b ∈ Finset.range (Y + 1),
        kernelK P₀ Z a b * (harmonic (X / a) : ℝ) * (harmonic (Y / b) : ℝ)) := by
  have hswap : (∑ s ∈ Finset.range (X + 1), ∑ t ∈ Finset.range (Y + 1),
        ∑ a ∈ s.divisors, ∑ b ∈ t.divisors,
          kernelK P₀ Z a b / (((s / a : ℕ) : ℝ) * ((t / b : ℕ) : ℝ)))
      = ∑ s ∈ Finset.range (X + 1), ∑ a ∈ s.divisors,
          ∑ t ∈ Finset.range (Y + 1), ∑ b ∈ t.divisors,
            kernelK P₀ Z a b / (((s / a : ℕ) : ℝ) * ((t / b : ℕ) : ℝ)) := by
    apply Finset.sum_congr rfl
    intro s hs
    have h := Finset.sum_comm (s := Finset.range (Y + 1)) (t := s.divisors)
      (f := fun t a => ∑ b ∈ t.divisors,
        kernelK P₀ Z a b / (((s / a : ℕ) : ℝ) * ((t / b : ℕ) : ℝ)))
    rw [h]
  calc
    (∑ s ∈ Finset.range (X + 1), ∑ t ∈ Finset.range (Y + 1),
        ∑ a ∈ s.divisors, ∑ b ∈ t.divisors,
          kernelK P₀ Z a b / (((s / a : ℕ) : ℝ) * ((t / b : ℕ) : ℝ)))
        = ∑ s ∈ Finset.range (X + 1), ∑ a ∈ s.divisors,
            ∑ t ∈ Finset.range (Y + 1), ∑ b ∈ t.divisors,
              (1 / ((s / a : ℕ) : ℝ)) *
                (kernelK P₀ Z a b / ((t / b : ℕ) : ℝ)) := by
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
            kernelK P₀ Z a b / ((t / b : ℕ) : ℝ)) / ((s / a : ℕ) : ℝ) := by
        apply Finset.sum_congr rfl
        intro s hs
        apply Finset.sum_congr rfl
        intro a ha
        calc
          (∑ t ∈ Finset.range (Y + 1), ∑ b ∈ t.divisors,
              (1 / ((s / a : ℕ) : ℝ)) * (kernelK P₀ Z a b / ((t / b : ℕ) : ℝ)))
              = (1 / ((s / a : ℕ) : ℝ)) *
                  (∑ t ∈ Finset.range (Y + 1), ∑ b ∈ t.divisors,
                    kernelK P₀ Z a b / ((t / b : ℕ) : ℝ)) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro t ht
                rw [Finset.mul_sum]
          _ = (∑ t ∈ Finset.range (Y + 1), ∑ b ∈ t.divisors,
              kernelK P₀ Z a b / ((t / b : ℕ) : ℝ)) / ((s / a : ℕ) : ℝ) := by
                rw [div_eq_mul_inv]
                ring
    _ = ∑ a ∈ Finset.range (X + 1),
          (∑ t ∈ Finset.range (Y + 1), ∑ b ∈ t.divisors,
            kernelK P₀ Z a b / ((t / b : ℕ) : ℝ)) * (harmonic (X / a) : ℝ) := by
        rw [sum_divisor_recip (fun a => ∑ t ∈ Finset.range (Y + 1),
          ∑ b ∈ t.divisors, kernelK P₀ Z a b / ((t / b : ℕ) : ℝ)) X]
    _ = ∑ a ∈ Finset.range (X + 1),
          (∑ b ∈ Finset.range (Y + 1),
            kernelK P₀ Z a b * (harmonic (Y / b) : ℝ)) * (harmonic (X / a) : ℝ) := by
        apply Finset.sum_congr rfl
        intro a ha
        have h := sum_divisor_recip (fun b => kernelK P₀ Z a b) Y
        rw [h]
    _ = ∑ a ∈ Finset.range (X + 1), ∑ b ∈ Finset.range (Y + 1),
          kernelK P₀ Z a b * (harmonic (Y / b) : ℝ) * (harmonic (X / a) : ℝ) := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.sum_mul]
    _ = ∑ a ∈ Finset.range (X + 1), ∑ b ∈ Finset.range (Y + 1),
          kernelK P₀ Z a b * (harmonic (X / a) : ℝ) * (harmonic (Y / b) : ℝ) := by
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro b hb
        ring


#print axioms padicValNat_mem_primeFactors
#print axioms padicValNat_one
#print axioms padicValNat_eq_zero_of_not_dvd
#print axioms kernelK_first
#print axioms kernelK_second
#print axioms kernelK_coprime
#print axioms sum_divisor_weight_aux
#print axioms sum_divisor_weight
#print axioms sum_divisor_weight_second
#print axioms cofactor_eq_prod_sdiff
#print axioms kernelK_first_divisor
#print axioms kernelK_second_divisor
#print axioms sum_kernelK_first
#print axioms sum_kernelK_second
#print axioms labelA_eq_kernel_sum
#print axioms labelA_sum_eq_kernel_sum
#print axioms harmonic_eq_sum_Icc_real
#print axioms harmonic_zero
#print axioms sum_recip_range_eq_harmonic
#print axioms sum_divisor_reindex
#print axioms sum_divisor_recip
#print axioms div_mul_eq_one_div_mul_div
#print axioms kernel_harmonic_rectangle

end
end MidpointDebit
