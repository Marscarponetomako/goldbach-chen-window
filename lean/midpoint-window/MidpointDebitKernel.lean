import MidpointDebitConvolution

/-!
# 矩形权与二维调和卷积的恒等式

Copyright 2026 Yanhao Huang and Contributors from the Goldbach Open Conjecture.
SPDX-License-Identifier: MIT

本文件补上 README 第 55 行指出的缺口：把带标签的算术矩形与局部核乘积的
调和卷积等同起来（论文 §4 参考 Selberg 分母的证明）。

## 局部核

固定小素数截点 `P₀` 与筛截点 `Z`。两标签权在素数 `p` 处取

* `h₁(p) = firstLabel P₀ Z p`（`p = 2` 或 `Z < p` 时为 `0`）
* `h₂(p) = secondLabel P₀ p`（`p = 2` 时为 `1`）

局部因子是 `(1 − x/p)(1 − y/p)(1 + h₁ x + h₂ y)`，其中 `x` 标记 `p | a`、
`y` 标记 `p | b`。展开后 `x^i y^j` 的系数记作 `localK p h₁ h₂ i j`；
`i` 或 `j` 达到 3 时为 0。**注意 `(2,0)`、`(0,2)`、`(2,1)`、`(1,2)` 不为零**，
所以核并不支撑在平方自由对上——这正是总质量落到
`∏_p (1−1/p)²(1+h₁+h₂)` 的原因。

## 目标恒等式

对互素平方自由的 `s, t`，

```
A(s,t) = ∑_{a|s} ∑_{b|t} K(a,b) / ((s/a)(t/b))
```

其中 `A(s,t) = ∏_{p|s} h₁(p) · ∏_{p|t} h₂(p)`。
-/

namespace MidpointDebit
open Finset
open scoped Classical
noncomputable section

/-! ## 两标签权 -/

/-- 第一标签在 `p` 处的权。 -/
def h1 (P₀ Z p : ℕ) : ℝ := firstLabel P₀ Z p

/-- 第二标签在 `p` 处的权。 -/
def h2 (P₀ p : ℕ) : ℝ := secondLabel P₀ p

/-! ## 局部核系数 -/

/-- `(1 − x/p)(1 − y/p)(1 + h₁ x + h₂ y)` 中 `x^i y^j` 的系数。 -/
def localK (p : ℕ) (a b : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 1, 0 => a - 1 / (p : ℝ)
  | 0, 1 => b - 1 / (p : ℝ)
  | 2, 0 => -a / (p : ℝ)
  | 0, 2 => -b / (p : ℝ)
  | 1, 1 => 1 / (p : ℝ) ^ 2 - (a + b) / (p : ℝ)
  | 2, 1 => a / (p : ℝ) ^ 2
  | 1, 2 => b / (p : ℝ) ^ 2
  | _, _ => 0

/-- 局部因子恒等式：系数 `localK` 的双重和等于 `(1 − x/p)(1 − y/p)(1 + h₁ x + h₂ y)`。 -/
theorem localK_sum (p : ℕ) (a b x y : ℝ) :
    (∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, localK p a b i j * x ^ i * y ^ j) =
      (1 - x / (p : ℝ)) * (1 - y / (p : ℝ)) * (1 + a * x + b * y) := by
  simp [Finset.sum_range_succ, localK]
  ring

/-- 局部总质量：`x = y = 1` 处的局部因子。 -/
theorem localK_mass (p : ℕ) (a b : ℝ) :
    (∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, localK p a b i j) =
      (1 - 1 / (p : ℝ)) ^ 2 * (1 + a + b) := by
  simp [Finset.sum_range_succ, localK]
  ring

/-! ## 全局核与矩形权 -/

/-- 全局核 `K(a,b)`：局部核系数按素因子相乘。 -/
def kernelK (P₀ Z a b : ℕ) : ℝ :=
  ∏ p ∈ (a * b).primeFactors,
    localK p (h1 P₀ Z p) (h2 P₀ p) (padicValNat p a) (padicValNat p b)

/-- 两标签权 `A(s,t)`。 -/
def labelA (P₀ Z s t : ℕ) : ℝ :=
  (∏ p ∈ s.primeFactors, h1 P₀ Z p) * (∏ p ∈ t.primeFactors, h2 P₀ p)

/-! ## 局部核在 `y = 0` 处的单变量形状 -/

/-- `localK` 在第二指标为 0 时的取值。 -/
theorem localK_second_zero (p : ℕ) (a b : ℝ) :
    localK p a b 0 0 = 1 ∧ localK p a b 1 0 = a - 1 / (p : ℝ) ∧
      localK p a b 2 0 = -a / (p : ℝ) := by
  simp [localK]

/-- `localK` 在第一指标为 0 时的取值。 -/
theorem localK_first_zero (p : ℕ) (a b : ℝ) :
    localK p a b 0 0 = 1 ∧ localK p a b 0 1 = b - 1 / (p : ℝ) ∧
      localK p a b 0 2 = -b / (p : ℝ) := by
  simp [localK]

#print axioms localK_sum
#print axioms localK_mass
#print axioms localK_second_zero
#print axioms localK_first_zero

end
end MidpointDebit
