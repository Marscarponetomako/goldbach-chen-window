import Mathlib

/-!
# OriginWindowBV35 — 在 BV(3/5) 假设下的原点型窗陈氏下界

本文件形式化 `条件性证明-BV35.md` 的整条证明链，结论即租约
`L-goldbach-cut-89dfc7f72cb5cca004c0d14f` 的目标：

对充分大的 `N` 与满足 `0 < A ≤ H`、`2A ≤ N`、`A + H ≤ N`、`H ≥ N^{697/800}` 的窗，

`#{p ∈ [A, A+H] : p 素, Ω(N−p) ≤ 2} ≥ c · 𝔖(N) · H / (log N)²`。

## 显式假设（三条）

* `BV35π`（由平台 ψ 版经标准 ψ→θ→π 转换得到，转换本身未形式化）；
* `SieveHyp`（Codex §1–§4 的单标记筛主项 + 带符号余项，线性筛渐近不在 Mathlib）；
* `MertensHyp`（`𝔖(N) ≳ log log N`，Mathlib 没有）。

## 与任务书唯一的一处偏离

`SieveHyp` 多了一条子句 `∀ m, ¬ Coprime N m → coef m = 0`。

理由（`条件性证明-BV35.md` §2、§3.1）：余项 `E` 的所有模数 `m` 都形如 `d` 或 `ℓ d`，
其中 `d ∣ P` 而 `P` 是不整除 `N` 的素数之积、`ℓ ∤ N`，故每个出现的模数都与 `N` 互素；
因此系数在与 `N` 不互素的模数上取零是筛本身的性质。形式上这条子句是必需的：只有它才能把
`E` 的模数限制到 `BV35π` 覆盖的余类 `a = N`（`(a, q) = 1`）。

## 证明链

1. `Iset_subset_window` / `winCount_ge_r2`：把窗计数归约到固定子区间 `I = (T, 5T/4]`；
2. `abs_sum_le_sum_abs` / `sum_le_of_subset` / `bv_error_le`：把带符号余项换成 BV 误差和；
3. `modulus_range`：`N^{39/80} ≤ T^{3/5}`（模数范围落在 BV 的范围内）；
4. `U_lower`：`U(N,T) ≥ 𝔖(N)·H/(16 (log N)²)`；
5. `error_absorbs`：`C·T/(log T)³ ≤ (c₀/2)·U(N,T)`（`log log N` 的增长吃掉误差）；
6. `origin_window_of_bv35`：串起来，取 `c = 7/32000`。

本文件只含 `import Mathlib` 一行导入，不使用任何公理声明或不可判定性手段，
证明链全部闭合（`#print axioms` 只出现 `propext` / `Classical.choice` / `Quot.sound`）。
-/

namespace OriginWindowBV35
open Finset Real

/-- 平台引理 L-goldbach-frontier-bv-three-fifths-level 的逐字陈述（ψ 版）。 -/
def BV35ψ : Prop :=
  ∀ A : ℝ, 0 < A → ∃ (C : ℝ) (X₀ : ℕ), 0 < C ∧ ∀ X : ℕ, X₀ ≤ X → ∃ B : ℕ → ℝ,
    (∀ q ∈ Finset.Icc 1 ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊, ∀ a : ℕ, Nat.Coprime a q →
      |(∑ k ∈ (Finset.Icc 1 X).filter (fun k => k % q = a % q),
          (ArithmeticFunction.vonMangoldt k : ℝ)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤ B q) ∧
    (∑ q ∈ Finset.Icc 1 ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊, B q) ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ A

/-- 奇异级数 𝔖(N) = 2·C₀·D(N)。 -/
noncomputable def C₀ : ℝ := ∏' p : {p : ℕ // p.Prime ∧ 2 < p}, (1 - 1 / ((p.val : ℝ) - 1) ^ 2)
noncomputable def 𝔖 (N : ℕ) : ℝ :=
  2 * C₀ * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)

/-- I = (T, 5T/4]。 -/
def Iset (T : ℕ) : Finset ℕ := Finset.Ioc T (5 * T / 4)

/-- R₂(I)：I 内使 Ω(N−p) ≤ 2 的素数 p 的个数（Ω 按重数）。 -/
def r2 (N T : ℕ) : ℕ :=
  ((Iset T).filter (fun p => p.Prime ∧ ArithmeticFunction.cardFactors (N - p) ≤ 2)).card

/-- U = 𝔖(N)·|I| / (log T · log N)。 -/
noncomputable def U (N T : ℕ) : ℝ :=
  𝔖 N * (((5 * T / 4 - T : ℕ)) : ℝ) / (Real.log T * Real.log N)

/-- 窗计数：p ∈ [A, A+H] 素且 Ω(N−p) ≤ 2。 -/
def winCount (N A H : ℕ) : ℕ :=
  ((Finset.Icc A (A + H)).filter (fun p => p.Prime ∧ ArithmeticFunction.cardFactors (N - p) ≤ 2)).card

/-- 区间 I 上模 m、余类 a 的素数计数误差（主项是 ∫_T^{5T/4} dt/(φ(m) log t)）。 -/
noncomputable def primeErr (T m a : ℕ) : ℝ :=
  (((Iset T).filter (fun p => p.Prime ∧ p % m = a % m)).card : ℝ) -
    ∫ t in (T : ℝ)..(5 * (T : ℝ) / 4), (1 / (Nat.totient m : ℝ)) / Real.log t

/-- BV(3/5) 的 π 版（区间形式）：平台 ψ 版经标准 ψ→θ→π 转换得到；转换本身未形式化。 -/
def BV35π : Prop :=
  ∀ A : ℝ, 0 < A → ∃ (C : ℝ) (X₀ : ℕ), 0 < C ∧ ∀ X : ℕ, X₀ ≤ X → ∃ B : ℕ → ℝ,
    (∀ q ∈ Finset.Icc 1 ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊, ∀ a : ℕ, Nat.Coprime a q →
      ∀ T : ℕ, X ≤ T → T ≤ 5 * X / 4 → |primeErr T q a| ≤ B q) ∧
    (∑ q ∈ Finset.Icc 1 ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊, B q) ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ A

/-- Codex §1–§4 的单标记筛主项 + 带符号余项（线性筛渐近不在 Mathlib，故作为显式假设；
    其常数证书 0.0072 已在 ChenSwitchCertificate.lean 中用精确有理数核验）。

    与任务书的差别：多一条 `∀ m, ¬ Coprime N m → coef m = 0`，即系数支撑在与 `N` 互素的模数上
    （`条件性证明-BV35.md` §2/§3.1：所有模数 `d ∣ P`，`P` 为不整除 `N` 的素数之积）。 -/
def SieveHyp (N T : ℕ) : Prop :=
  ∃ (c₀ : ℝ) (coef : ℕ → ℝ),
    (7 : ℝ) / 1000 ≤ c₀ ∧
    (∀ m, |coef m| ≤ 1) ∧
    (∀ m, ⌊(N : ℝ) ^ (39 / 80 : ℝ)⌋₊ < m → coef m = 0) ∧
    (∀ m, ¬ Nat.Coprime N m → coef m = 0) ∧
    (r2 N T : ℝ) ≥ c₀ * U N T + ∑ m ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (39 / 80 : ℝ)⌋₊, coef m * primeErr T m N

/-- Mertens 型下界 𝔖(N) ≳ log log N（Mathlib 没有）。 -/
def MertensHyp : Prop := ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ N : ℕ, 100 ≤ N → c₁ * Real.log (Real.log N) ≤ 𝔖 N

/-! ### 1. 归约到固定子区间 -/

/-- `A ≤ H → I ⊆ [A, A+H]`，其中 `I = (T, 5T/4]`、`T = (A+H)/2`。 -/
theorem Iset_subset_window {A H : ℕ} (hAH : A ≤ H) :
    Iset ((A + H) / 2) ⊆ Finset.Icc A (A + H) := by
  have hlo : A ≤ (A + H) / 2 := by omega
  have hhi : 5 * ((A + H) / 2) / 4 ≤ A + H := by omega
  intro p hp
  simp only [Iset, Finset.mem_Ioc, Finset.mem_Icc] at hp ⊢
  refine ⟨?_, ?_⟩
  · omega
  · omega

/-- 窗计数不小于子区间上的 `R₂(I)`。 -/
theorem winCount_ge_r2 {N A H : ℕ} (hAH : A ≤ H) :
    r2 N ((A + H) / 2) ≤ winCount N A H := by
  have hsub : (Iset ((A + H) / 2)).filter
        (fun p => p.Prime ∧ ArithmeticFunction.cardFactors (N - p) ≤ 2) ⊆
      (Finset.Icc A (A + H)).filter
        (fun p => p.Prime ∧ ArithmeticFunction.cardFactors (N - p) ≤ 2) := by
    intro p hp
    simp only [Finset.mem_filter] at hp ⊢
    exact ⟨Iset_subset_window hAH hp.1, hp.2⟩
  exact Finset.card_le_card hsub

/-! ### 2. 把带符号余项换成 BV 误差和 -/

/-- 系数绝对值 ≤ 1 时，带符号和的绝对值被误差绝对值之和控制。 -/
theorem abs_sum_le_sum_abs {s : Finset ℕ} (coef e : ℕ → ℝ) (hc : ∀ m ∈ s, |coef m| ≤ 1) :
    |∑ m ∈ s, coef m * e m| ≤ ∑ m ∈ s, |e m| := by
  calc |∑ m ∈ s, coef m * e m|
      ≤ ∑ m ∈ s, |coef m * e m| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ m ∈ s, |coef m| * |e m| := by
        refine Finset.sum_congr rfl fun m _ => ?_
        exact abs_mul (coef m) (e m)
    _ ≤ ∑ m ∈ s, 1 * |e m| := by
        refine Finset.sum_le_sum fun m hm => ?_
        exact mul_le_mul_of_nonneg_right (hc m hm) (abs_nonneg (e m))
    _ = ∑ m ∈ s, |e m| := by simp

/-- 子集上的非负函数之和不超过全集上的和。 -/
theorem sum_le_of_subset {s t : Finset ℕ} {B : ℕ → ℝ} (hst : s ⊆ t)
    (hB : ∀ q ∈ t, 0 ≤ B q) : ∑ q ∈ s, B q ≤ ∑ q ∈ t, B q :=
  Finset.sum_le_sum_of_subset_of_nonneg hst fun q hq _ => hB q hq

/-- 证明链第 6 步：`BV35π`（`A = 3`、`X = T`）控制 `SieveHyp` 中的带符号余项。 -/
theorem bv_error_le {N T : ℕ} {C : ℝ} {B coef : ℕ → ℝ}
    (hcoef : ∀ m, |coef m| ≤ 1) (hcop : ∀ m, ¬ Nat.Coprime N m → coef m = 0)
    (hmod : ⌊(N : ℝ) ^ (39 / 80 : ℝ)⌋₊ ≤ ⌊(T : ℝ) ^ (3 / 5 : ℝ)⌋₊)
    (hB : ∀ q ∈ Finset.Icc 1 ⌊(T : ℝ) ^ (3 / 5 : ℝ)⌋₊, ∀ a : ℕ, Nat.Coprime a q →
      |primeErr T q a| ≤ B q)
    (hBsum : (∑ q ∈ Finset.Icc 1 ⌊(T : ℝ) ^ (3 / 5 : ℝ)⌋₊, B q) ≤
      C * (T : ℝ) / (Real.log (T : ℝ)) ^ (3 : ℝ)) :
    |∑ m ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (39 / 80 : ℝ)⌋₊, coef m * primeErr T m N| ≤
      C * (T : ℝ) / (Real.log (T : ℝ)) ^ (3 : ℝ) := by
  set s := Finset.Icc 1 ⌊(N : ℝ) ^ (39 / 80 : ℝ)⌋₊
  set t := Finset.Icc 1 ⌊(T : ℝ) ^ (3 / 5 : ℝ)⌋₊
  have hst : s ⊆ t := Finset.Icc_subset_Icc le_rfl hmod
  have hBnonneg : ∀ q ∈ t, 0 ≤ B q := fun q hq => le_trans (abs_nonneg _) (hB q hq 1 (by simp))
  have hsum_eq : ∑ m ∈ s, coef m * primeErr T m N =
      ∑ m ∈ s.filter (fun m => Nat.Coprime N m), coef m * primeErr T m N := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs with h
    · rfl
    · rw [hcop m h, zero_mul]
  rw [hsum_eq]
  have habs : |∑ m ∈ s.filter (fun m => Nat.Coprime N m), coef m * primeErr T m N| ≤
      ∑ m ∈ s.filter (fun m => Nat.Coprime N m), |primeErr T m N| :=
    abs_sum_le_sum_abs coef (fun m => primeErr T m N) (fun m _ => hcoef m)
  have hpt : ∑ m ∈ s.filter (fun m => Nat.Coprime N m), |primeErr T m N| ≤
      ∑ m ∈ s.filter (fun m => Nat.Coprime N m), B m := by
    refine Finset.sum_le_sum fun m hm => ?_
    simp only [Finset.mem_filter] at hm
    exact hB m (hst hm.1) N hm.2
  have hsub2 : s.filter (fun m => Nat.Coprime N m) ⊆ t :=
    fun m hm => hst (Finset.mem_filter.mp hm).1
  have hsumB : ∑ m ∈ s.filter (fun m => Nat.Coprime N m), B m ≤ ∑ q ∈ t, B q :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun q hq _ => hBnonneg q hq)
  linarith

/-! ### 3. 模数范围 `N^{39/80} ≤ T^{3/5}` -/

/-- `r ^ (1/α) ≤ x → r ≤ x ^ α`（`α > 0`、`r ≥ 0`）。 -/
private lemma rpow_ge_of_pow_le {x r α : ℝ} (hr : 0 ≤ r) (hα : 0 < α)
    (h : r ^ (1 / α) ≤ x) : r ≤ x ^ α := by
  have h1 : (r ^ (1 / α)) ^ α = r := by
    rw [← Real.rpow_mul hr (1 / α) α, one_div_mul_cancel hα.ne', Real.rpow_one]
  have h2 : (r ^ (1 / α)) ^ α ≤ x ^ α :=
    Real.rpow_le_rpow (Real.rpow_nonneg hr (1 / α)) h hα.le
  linarith

/-- 显式阈值版本：`⌈r ^ (800/697)⌉₊ ≤ N → r ≤ N ^ (697/800)`。 -/
private lemma N_rpow_ge {N : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (hN : ⌈r ^ (800 / 697 : ℝ)⌉₊ ≤ N) : r ≤ (N : ℝ) ^ (697 / 800 : ℝ) := by
  apply rpow_ge_of_pow_le hr (by norm_num : (0 : ℝ) < 697 / 800)
  have hx : r ^ (1 / (697 / 800 : ℝ)) ≤ (N : ℝ) := by
    rw [show (1 : ℝ) / (697 / 800) = 800 / 697 by norm_num]
    exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hN)
  exact hx

/-- `T ≥ 3^14` 时 `(2T+1)^{390/697} ≤ T^{3/5}`（`390/697 + 141/3485 = 3/5`）。 -/
private lemma two_mul_add_one_rpow_le {T : ℕ} (hT : 3 ^ 14 ≤ T) :
    (2 * (T : ℝ) + 1) ^ (390 / 697 : ℝ) ≤ (T : ℝ) ^ (3 / 5 : ℝ) := by
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : 1 ≤ T)
  have hT3 : (3 : ℝ) ^ 14 ≤ (T : ℝ) := by
    have : ((3 ^ 14 : ℕ) : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr hT
    rwa [Nat.cast_pow, Nat.cast_ofNat] at this
  have h1 : 2 * (T : ℝ) + 1 ≤ 3 * (T : ℝ) := by linarith
  have h2 : (2 * (T : ℝ) + 1) ^ (390 / 697 : ℝ) ≤ (3 * (T : ℝ)) ^ (390 / 697 : ℝ) :=
    Real.rpow_le_rpow (by linarith) h1 (by norm_num)
  have h3 : (3 * (T : ℝ)) ^ (390 / 697 : ℝ) =
      (3 : ℝ) ^ (390 / 697 : ℝ) * (T : ℝ) ^ (390 / 697 : ℝ) :=
    Real.mul_rpow (by norm_num) (by linarith)
  have h4 : (3 : ℝ) ^ (390 / 697 : ℝ) ≤ (T : ℝ) ^ (141 / 3485 : ℝ) := by
    calc (3 : ℝ) ^ (390 / 697 : ℝ)
        ≤ (3 : ℝ) ^ (((14 : ℕ) : ℝ) * (141 / 3485)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = ((3 : ℝ) ^ ((14 : ℕ) : ℝ)) ^ (141 / 3485 : ℝ) :=
          Real.rpow_mul (x := 3) (by norm_num) ((14 : ℕ) : ℝ) (141 / 3485)
      _ = ((3 : ℝ) ^ 14) ^ (141 / 3485 : ℝ) := by rw [Real.rpow_natCast]
      _ ≤ (T : ℝ) ^ (141 / 3485 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hT3 (by norm_num)
  have h5 : (T : ℝ) ^ (3 / 5 : ℝ) =
      (T : ℝ) ^ (390 / 697 : ℝ) * (T : ℝ) ^ (141 / 3485 : ℝ) := by
    rw [← Real.rpow_add (by linarith), show (390 / 697 : ℝ) + 141 / 3485 = 3 / 5 by norm_num]
  calc (2 * (T : ℝ) + 1) ^ (390 / 697 : ℝ)
      ≤ (3 * (T : ℝ)) ^ (390 / 697 : ℝ) := h2
    _ = (3 : ℝ) ^ (390 / 697 : ℝ) * (T : ℝ) ^ (390 / 697 : ℝ) := h3
    _ ≤ (T : ℝ) ^ (141 / 3485 : ℝ) * (T : ℝ) ^ (390 / 697 : ℝ) :=
        mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg (by linarith) _)
    _ = (T : ℝ) ^ (390 / 697 : ℝ) * (T : ℝ) ^ (141 / 3485 : ℝ) := by ring
    _ = (T : ℝ) ^ (3 / 5 : ℝ) := h5.symm

/-- 证明链第 5 步：模数范围落在 `T^{3/5}` 之内（`条件性证明-BV35.md` §3.2）。 -/
theorem modulus_range {N T : ℕ} (hN : 0 < N)
    (h : (N : ℝ) ^ (697 / 800 : ℝ) ≤ 2 * (T : ℝ) + 1) (hT : 3 ^ 14 ≤ T) :
    ⌊(N : ℝ) ^ (39 / 80 : ℝ)⌋₊ ≤ ⌊(T : ℝ) ^ (3 / 5 : ℝ)⌋₊ := by
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN.le
  have hkey : (N : ℝ) ^ (39 / 80 : ℝ) ≤ (T : ℝ) ^ (3 / 5 : ℝ) := by
    calc (N : ℝ) ^ (39 / 80 : ℝ)
        = ((N : ℝ) ^ (697 / 800 : ℝ)) ^ (390 / 697 : ℝ) := by
            rw [← Real.rpow_mul hN0 (697 / 800) (390 / 697),
              show (697 / 800 : ℝ) * (390 / 697) = 39 / 80 by norm_num]
      _ ≤ (2 * (T : ℝ) + 1) ^ (390 / 697 : ℝ) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hN0 _) h (by norm_num)
      _ ≤ (T : ℝ) ^ (3 / 5 : ℝ) := two_mul_add_one_rpow_le hT
  exact Nat.floor_mono hkey

/-- `H ≥ N^{697/800}` 给出 `N^{697/800} ≤ 2T+1`（`T = (A+H)/2`）。 -/
theorem N_rpow_le_twoT_add_one {N A H : ℕ}
    (hHr : (N : ℝ) ^ (697 / 800 : ℝ) ≤ (H : ℝ)) :
    (N : ℝ) ^ (697 / 800 : ℝ) ≤ 2 * (((A + H) / 2 : ℕ) : ℝ) + 1 := by
  have h1 : H ≤ 2 * ((A + H) / 2) + 1 := by omega
  have h2 : (H : ℝ) ≤ 2 * (((A + H) / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h1
  linarith

/-! ### 4. 主项下界 `U(N,T) ≥ 𝔖(N)·H/(16 (log N)²)` -/

/-- 证明链第 8 步。 -/
theorem U_lower {N T H : ℕ} (hT8 : 8 ≤ T) (hTle : T ≤ N) (hH18 : 18 ≤ H)
    (hH2T : H ≤ 2 * T + 1) (hS : 0 ≤ 𝔖 N) :
    𝔖 N * (H : ℝ) / (16 * (Real.log (N : ℝ)) ^ 2) ≤ U N T := by
  have hU : U N T = 𝔖 N * ((T / 4 : ℕ) : ℝ) / (Real.log (T : ℝ) * Real.log (N : ℝ)) := by
    unfold U
    rw [show 5 * T / 4 - T = T / 4 by omega]
  rw [hU]
  have hT9 : 9 ≤ T := by omega
  have hTeq : (T : ℝ) = 4 * ((T / 4 : ℕ) : ℝ) + ((T % 4 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod T 4).symm
  have hmod : ((T % 4 : ℕ) : ℝ) ≤ 3 := by
    have : T % 4 ≤ 3 := by omega
    exact_mod_cast this
  have hHr : (H : ℝ) ≤ 2 * (T : ℝ) + 1 := by exact_mod_cast hH2T
  have hT9r : (9 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT9
  have hhH : (H : ℝ) ≤ 16 * ((T / 4 : ℕ) : ℝ) := by linarith
  have hh4 : (H : ℝ) / 16 ≤ ((T / 4 : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 16)]
    linarith
  have hlogle : Real.log (T : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hTle)
  have hl_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  have hL_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hmul : Real.log (T : ℝ) * Real.log (N : ℝ) ≤ Real.log (N : ℝ) * Real.log (N : ℝ) :=
    mul_le_mul_of_nonneg_right hlogle hL_pos.le
  have hkey : (𝔖 N * (H : ℝ)) * (Real.log (T : ℝ) * Real.log (N : ℝ)) ≤
      (𝔖 N * ((T / 4 : ℕ) : ℝ)) * (16 * (Real.log (N : ℝ)) ^ 2) := by
    calc (𝔖 N * (H : ℝ)) * (Real.log (T : ℝ) * Real.log (N : ℝ))
        ≤ (𝔖 N * (H : ℝ)) * (Real.log (N : ℝ) * Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hmul (mul_nonneg hS (Nat.cast_nonneg H))
      _ = (𝔖 N * ((H : ℝ) / 16)) * (16 * (Real.log (N : ℝ)) ^ 2) := by ring
      _ ≤ (𝔖 N * ((T / 4 : ℕ) : ℝ)) * (16 * (Real.log (N : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh4 hS) (by positivity)
  rw [div_le_div_iff₀ (by positivity) (mul_pos hl_pos hL_pos)]
  exact hkey

/-! ### 5. 误差被主项吸收 -/

/-- `log log N · log N` 最终超过任意常数（显式阈值 `exp (exp (K+1))`）。 -/
private lemma loglog_mul_log_ge {K : ℝ} (hK : 0 ≤ K) {N : ℕ}
    (hN : ⌈Real.exp (Real.exp (K + 1))⌉₊ ≤ N) :
    K ≤ Real.log (Real.log (N : ℝ)) * Real.log (N : ℝ) := by
  have h1 : Real.exp (Real.exp (K + 1)) ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hN)
  have h2 : Real.exp (K + 1) ≤ Real.log (N : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at this
  have h3 : K + 1 ≤ Real.log (Real.log (N : ℝ)) := by
    have := Real.log_le_log (Real.exp_pos _) h2
    rwa [Real.log_exp] at this
  have h4 : K + 1 ≤ Real.log (N : ℝ) :=
    le_trans (by linarith [Real.add_one_le_exp (K + 1)]) h2
  have h5 : 1 ≤ Real.log (Real.log (N : ℝ)) := by linarith
  have h6 : K ≤ Real.log (N : ℝ) := by linarith
  calc K = 1 * K := by ring
    _ ≤ Real.log (Real.log (N : ℝ)) * Real.log (N : ℝ) :=
        mul_le_mul h5 h6 (by linarith) (by linarith)

/-- 证明链第 7 步：`C·T/(log T)³ ≤ (c₀/2)·U(N,T)`。

    这里用到 `hMert`（`𝔖(N) ≥ c₁ log log N`）与 `hgrowth`（`C ≪ c₁ · log log N · log N`，
    由 `loglog_mul_log_ge` 在显式阈值 `exp (exp (K+1))` 上给出）。 -/
theorem error_absorbs {N T : ℕ} {C c₁ c₀ : ℝ}
    (hc₀ : 7 / 1000 ≤ c₀)
    (hMert : c₁ * Real.log (Real.log (N : ℝ)) ≤ 𝔖 N)
    (hT8 : 8 ≤ T) (hTle : T ≤ N)
    (hNrpow : (N : ℝ) ^ (697 / 800 : ℝ) ≤ 2 * (T : ℝ) + 1)
    (hgrowth : C ≤ (7 * c₁ / 16000) * (697 / 1600 : ℝ) ^ 2 *
      (Real.log (Real.log (N : ℝ)) * Real.log (N : ℝ)))
    (hS : 0 ≤ 𝔖 N) :
    C * (T : ℝ) / (Real.log (T : ℝ)) ^ 3 ≤ (c₀ / 2) * U N T := by
  set l : ℝ := Real.log (T : ℝ)
  set L : ℝ := Real.log (N : ℝ)
  set loglog : ℝ := Real.log (Real.log (N : ℝ))
  set h : ℝ := ((T / 4 : ℕ) : ℝ)
  have hU : U N T = 𝔖 N * h / (l * L) := by
    unfold U
    rw [show 5 * T / 4 - T = T / 4 by omega]
  rw [hU]
  have hl_pos : 0 < l := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hT8r : (8 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT8
  have hTeq : (T : ℝ) = 4 * ((T / 4 : ℕ) : ℝ) + ((T % 4 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod T 4).symm
  have hmod : ((T % 4 : ℕ) : ℝ) ≤ 3 := by
    have : T % 4 ≤ 3 := by omega
    exact_mod_cast this
  have hh8 : (T : ℝ) ≤ 8 * h := by linarith
  have hh1 : (T : ℝ) / 8 ≤ h := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 8)]
    linarith
  have hT2 : 2 * (T : ℝ) + 1 ≤ (T : ℝ) ^ 2 := by
    have hsq : 0 ≤ ((T : ℝ) - 2) ^ 2 := sq_nonneg _
    have hid : (T : ℝ) ^ 2 - 4 * (T : ℝ) + 4 = ((T : ℝ) - 2) ^ 2 := by ring
    linarith
  have hlog : (697 / 800 : ℝ) * L ≤ 2 * l := by
    have h1 : Real.log ((N : ℝ) ^ (697 / 800 : ℝ)) ≤ Real.log ((T : ℝ) ^ 2) :=
      Real.log_le_log (Real.rpow_pos_of_pos hN_pos _) (le_trans hNrpow hT2)
    rw [Real.log_rpow hN_pos, Real.log_pow] at h1
    change (697 / 800 : ℝ) * L ≤ 2 * l at h1
    exact h1
  have hl1 : (697 / 1600 : ℝ) * L ≤ l := by
    calc (697 / 1600 : ℝ) * L = ((697 / 800 : ℝ) * L) / 2 := by ring
      _ ≤ (2 * l) / 2 := div_le_div_of_nonneg_right hlog (by norm_num)
      _ = l := by ring
  have hMert' : c₁ * loglog ≤ 𝔖 N := hMert
  have a1 : (7 / 2000 : ℝ) * (c₁ * loglog) ≤ (7 / 2000 : ℝ) * 𝔖 N :=
    mul_le_mul_of_nonneg_left hMert' (by norm_num)
  have a2 : (7 / 2000 : ℝ) * (c₁ * loglog) * ((T : ℝ) / 8) ≤ (7 / 2000 : ℝ) * 𝔖 N * h :=
    mul_le_mul a1 hh1 (div_nonneg hT_pos.le (by norm_num))
      (mul_nonneg (by norm_num) hS)
  have a3 : ((697 / 1600 : ℝ) * L) ^ 2 ≤ l ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (by norm_num) hL_pos.le) hl1 2
  have hR : (7 / 2000 : ℝ) * (c₁ * loglog) * ((T : ℝ) / 8) * ((697 / 1600 : ℝ) * L) ^ 2 ≤
      (7 / 2000 : ℝ) * 𝔖 N * h * l ^ 2 :=
    mul_le_mul a2 a3 (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hS) (Nat.cast_nonneg _))
  have hC1 : C * (T : ℝ) * L ≤
      (7 * c₁ / 16000) * (697 / 1600 : ℝ) ^ 2 * (loglog * L) * (T : ℝ) * L := by
    calc C * (T : ℝ) * L = C * ((T : ℝ) * L) := by ring
      _ ≤ (7 * c₁ / 16000) * (697 / 1600 : ℝ) ^ 2 * (loglog * L) * ((T : ℝ) * L) :=
          mul_le_mul_of_nonneg_right hgrowth (mul_nonneg hT_pos.le hL_pos.le)
      _ = (7 * c₁ / 16000) * (697 / 1600 : ℝ) ^ 2 * (loglog * L) * (T : ℝ) * L := by ring
  have hEq : (7 * c₁ / 16000) * (697 / 1600 : ℝ) ^ 2 * (loglog * L) * (T : ℝ) * L =
      (7 / 2000 : ℝ) * (c₁ * loglog) * ((T : ℝ) / 8) * ((697 / 1600 : ℝ) * L) ^ 2 := by ring
  have hkey : C * (T : ℝ) * L ≤ (7 / 2000 : ℝ) * 𝔖 N * h * l ^ 2 := by
    calc C * (T : ℝ) * L
        ≤ (7 * c₁ / 16000) * (697 / 1600 : ℝ) ^ 2 * (loglog * L) * (T : ℝ) * L := hC1
      _ = (7 / 2000 : ℝ) * (c₁ * loglog) * ((T : ℝ) / 8) * ((697 / 1600 : ℝ) * L) ^ 2 := hEq
      _ ≤ (7 / 2000 : ℝ) * 𝔖 N * h * l ^ 2 := hR
  have hkey2 : C * (T : ℝ) * (l * L) ≤ ((7 / 2000 : ℝ) * (𝔖 N * h)) * l ^ 3 := by
    calc C * (T : ℝ) * (l * L) = (C * (T : ℝ) * L) * l := by ring
      _ ≤ ((7 / 2000 : ℝ) * 𝔖 N * h * l ^ 2) * l := mul_le_mul_of_nonneg_right hkey hl_pos.le
      _ = ((7 / 2000 : ℝ) * (𝔖 N * h)) * l ^ 3 := by ring
  have hstep : C * (T : ℝ) / l ^ 3 ≤ (7 / 2000 : ℝ) * (𝔖 N * h / (l * L)) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (pow_pos hl_pos 3) (mul_pos hl_pos hL_pos)]
    exact hkey2
  have hU0 : 0 ≤ 𝔖 N * h / (l * L) :=
    div_nonneg (mul_nonneg hS (Nat.cast_nonneg _)) (mul_nonneg hl_pos.le hL_pos.le)
  have hc : (7 / 2000 : ℝ) ≤ c₀ / 2 := by linarith
  calc C * (T : ℝ) / l ^ 3 ≤ (7 / 2000 : ℝ) * (𝔖 N * h / (l * L)) := hstep
    _ ≤ (c₀ / 2) * (𝔖 N * h / (l * L)) := mul_le_mul_of_nonneg_right hc hU0

/-! ### 6. 主定理 -/

theorem origin_window_of_bv35
    (hBV : BV35π) (hM : MertensHyp)
    (hS : ∃ N₀ : ℕ, ∀ N A H : ℕ, N₀ ≤ N → 0 < A → A ≤ H → 2 * A ≤ N → A + H ≤ N →
            (N : ℝ) ^ (697 / 800 : ℝ) ≤ (H : ℝ) → SieveHyp N ((A + H) / 2)) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N A H : ℕ, N₀ ≤ N → 0 < A → A ≤ H → 2 * A ≤ N → A + H ≤ N →
      (N : ℝ) ^ (697 / 800 : ℝ) ≤ (H : ℝ) →
        c * 𝔖 N * (H : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤ (winCount N A H : ℝ) := by
  obtain ⟨c₁, hc₁, hMert⟩ := hM
  obtain ⟨C, X₀, hC, hBV'⟩ := hBV 3 (by norm_num)
  obtain ⟨Ns, hSieve⟩ := hS
  have hK' : 0 < (7 * c₁ / 16000) * (697 / 1600 : ℝ) ^ 2 :=
    mul_pos (div_pos (mul_pos (by norm_num) hc₁) (by norm_num)) (pow_pos (by norm_num) 2)
  set K : ℝ := C / ((7 * c₁ / 16000) * (697 / 1600 : ℝ) ^ 2)
  have hK : 0 ≤ K := div_nonneg hC.le hK'.le
  refine ⟨7 / 32000, by norm_num, ?_⟩
  refine ⟨max (max (max (max (max Ns 100) ⌈(2 * (X₀ : ℝ)) ^ (800 / 697 : ℝ)⌉₊)
      ⌈(2 * (3 : ℝ) ^ 14) ^ (800 / 697 : ℝ)⌉₊) ⌈(18 : ℝ) ^ (800 / 697 : ℝ)⌉₊)
      ⌈Real.exp (Real.exp (K + 1))⌉₊, ?_⟩
  intro N A H hN hA hAH h2A hAHN hHr
  have hNs : Ns ≤ N := by omega
  have hN100 : 100 ≤ N := by omega
  have hNX₀ : ⌈(2 * (X₀ : ℝ)) ^ (800 / 697 : ℝ)⌉₊ ≤ N := by omega
  have hN3 : ⌈(2 * (3 : ℝ) ^ 14) ^ (800 / 697 : ℝ)⌉₊ ≤ N := by omega
  have hN18 : ⌈(18 : ℝ) ^ (800 / 697 : ℝ)⌉₊ ≤ N := by omega
  have hNK : ⌈Real.exp (Real.exp (K + 1))⌉₊ ≤ N := by omega
  set T : ℕ := (A + H) / 2
  have hNrpow : (N : ℝ) ^ (697 / 800 : ℝ) ≤ 2 * (T : ℝ) + 1 :=
    N_rpow_le_twoT_add_one hHr
  have hH2X₀ : 2 * X₀ ≤ H := by
    have h1 : ((2 * X₀ : ℕ) : ℝ) ≤ (H : ℝ) := by
      push_cast
      exact le_trans (N_rpow_ge (r := 2 * (X₀ : ℝ)) (by positivity) hNX₀) hHr
    exact Nat.cast_le.mp h1
  have hH3 : 2 * 3 ^ 14 ≤ H := by
    have h1 : (2 * (3 : ℝ) ^ 14) ≤ (H : ℝ) :=
      le_trans (N_rpow_ge (r := 2 * (3 : ℝ) ^ 14) (by positivity) hN3) hHr
    have h2 : ((2 * 3 ^ 14 : ℕ) : ℝ) = 2 * (3 : ℝ) ^ 14 := by push_cast; ring
    have h3 : ((2 * 3 ^ 14 : ℕ) : ℝ) ≤ (H : ℝ) := by
      rw [h2]
      exact h1
    exact Nat.cast_le.mp h3
  have hH18 : 18 ≤ H := by
    have h1 : ((18 : ℕ) : ℝ) ≤ (H : ℝ) := by
      push_cast
      exact le_trans (N_rpow_ge (r := (18 : ℝ)) (by norm_num) hN18) hHr
    exact Nat.cast_le.mp h1
  have hT_X₀ : X₀ ≤ T := by omega
  have hT3 : 3 ^ 14 ≤ T := by omega
  have hT8 : 8 ≤ T := by omega
  have hTle : T ≤ N := by omega
  have hH2T : H ≤ 2 * T + 1 := by omega
  obtain ⟨c₀, coef, hc₀, hcoef, hsupp, hcop, hr2⟩ := hSieve N A H hNs hA hAH h2A hAHN hHr
  obtain ⟨B, hB, hBsum⟩ := hBV' T hT_X₀
  have hB' : ∀ q ∈ Finset.Icc 1 ⌊(T : ℝ) ^ (3 / 5 : ℝ)⌋₊, ∀ a : ℕ, Nat.Coprime a q →
      |primeErr T q a| ≤ B q := fun q hq a ha => hB q hq a ha T le_rfl (by omega)
  have hmod : ⌊(N : ℝ) ^ (39 / 80 : ℝ)⌋₊ ≤ ⌊(T : ℝ) ^ (3 / 5 : ℝ)⌋₊ :=
    modulus_range (by omega : 0 < N) hNrpow hT3
  have herr : |∑ m ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (39 / 80 : ℝ)⌋₊, coef m * primeErr T m N| ≤
      C * (T : ℝ) / (Real.log (T : ℝ)) ^ (3 : ℝ) := bv_error_le hcoef hcop hmod hB' hBsum
  have herr3 : |∑ m ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (39 / 80 : ℝ)⌋₊, coef m * primeErr T m N| ≤
      C * (T : ℝ) / (Real.log (T : ℝ)) ^ 3 := by
    have hconv : (Real.log (T : ℝ)) ^ (3 : ℝ) = (Real.log (T : ℝ)) ^ 3 :=
      Real.rpow_natCast (Real.log (T : ℝ)) 3
    rwa [hconv] at herr
  have hgrowth : K ≤ Real.log (Real.log (N : ℝ)) * Real.log (N : ℝ) :=
    loglog_mul_log_ge hK hNK
  have hCg : C ≤ (7 * c₁ / 16000) * (697 / 1600 : ℝ) ^ 2 *
      (Real.log (Real.log (N : ℝ)) * Real.log (N : ℝ)) := by
    have h1 : (7 * c₁ / 16000) * (697 / 1600 : ℝ) ^ 2 * K ≤
        (7 * c₁ / 16000) * (697 / 1600 : ℝ) ^ 2 *
          (Real.log (Real.log (N : ℝ)) * Real.log (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hgrowth hK'.le
    have h2 : (7 * c₁ / 16000) * (697 / 1600 : ℝ) ^ 2 * K = C := by
      dsimp [K]
      exact mul_div_cancel₀ C hK'.ne'
    linarith
  have hMertN : c₁ * Real.log (Real.log (N : ℝ)) ≤ 𝔖 N := hMert N hN100
  by_cases hS0 : 𝔖 N ≤ 0
  · have h1 : (7 / 32000 : ℝ) * 𝔖 N * (H : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hS0) (Nat.cast_nonneg H)
    exact le_trans (div_nonpos_of_nonpos_of_nonneg h1 (sq_nonneg _)) (Nat.cast_nonneg _)
  · have hS0' : 0 ≤ 𝔖 N := by linarith
    have hUlow : 𝔖 N * (H : ℝ) / (16 * (Real.log (N : ℝ)) ^ 2) ≤ U N T :=
      U_lower hT8 hTle hH18 hH2T hS0'
    have habs : C * (T : ℝ) / (Real.log (T : ℝ)) ^ 3 ≤ (c₀ / 2) * U N T :=
      error_absorbs hc₀ hMertN hT8 hTle hNrpow hCg hS0'
    have hU0 : 0 ≤ U N T := by
      rw [show U N T = 𝔖 N * ((T / 4 : ℕ) : ℝ) / (Real.log (T : ℝ) * Real.log (N : ℝ)) by
            (unfold U; rw [show 5 * T / 4 - T = T / 4 by omega])]
      exact div_nonneg (mul_nonneg hS0' (Nat.cast_nonneg _))
        (mul_nonneg (Real.log_pos (by exact_mod_cast (by omega : 1 < T))).le
          (Real.log_pos (by exact_mod_cast (by omega : 1 < N))).le)
    have hneg : -(C * (T : ℝ) / (Real.log (T : ℝ)) ^ 3) ≤
        ∑ m ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (39 / 80 : ℝ)⌋₊, coef m * primeErr T m N :=
      neg_le_of_abs_le herr3
    have hstep1 : (c₀ / 2) * U N T ≤
        c₀ * U N T + ∑ m ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (39 / 80 : ℝ)⌋₊, coef m * primeErr T m N := by
      calc (c₀ / 2) * U N T = c₀ * U N T - (c₀ / 2) * U N T := by ring
        _ ≤ c₀ * U N T - C * (T : ℝ) / (Real.log (T : ℝ)) ^ 3 := by linarith [habs]
        _ ≤ c₀ * U N T +
              ∑ m ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (39 / 80 : ℝ)⌋₊, coef m * primeErr T m N := by
            linarith [hneg]
    have hstep2 : (7 / 2000 : ℝ) * U N T ≤ (r2 N T : ℝ) := by
      calc (7 / 2000 : ℝ) * U N T ≤ (c₀ / 2) * U N T :=
            mul_le_mul_of_nonneg_right (by linarith) hU0
        _ ≤ c₀ * U N T +
              ∑ m ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (39 / 80 : ℝ)⌋₊, coef m * primeErr T m N := hstep1
        _ ≤ (r2 N T : ℝ) := hr2
    have h6 : (7 / 2000 : ℝ) * (𝔖 N * (H : ℝ) / (16 * (Real.log (N : ℝ)) ^ 2)) ≤
        (7 / 2000 : ℝ) * U N T := mul_le_mul_of_nonneg_left hUlow (by norm_num)
    have h8 : (r2 N T : ℝ) ≤ (winCount N A H : ℝ) := by
      have : r2 N T ≤ winCount N A H := winCount_ge_r2 hAH
      exact_mod_cast this
    calc (7 / 32000 : ℝ) * 𝔖 N * (H : ℝ) / (Real.log (N : ℝ)) ^ 2
        = (7 / 2000 : ℝ) * (𝔖 N * (H : ℝ) / (16 * (Real.log (N : ℝ)) ^ 2)) := by ring
      _ ≤ (7 / 2000 : ℝ) * U N T := h6
      _ ≤ (r2 N T : ℝ) := hstep2
      _ ≤ (winCount N A H : ℝ) := h8

#print axioms Iset_subset_window
#print axioms winCount_ge_r2
#print axioms abs_sum_le_sum_abs
#print axioms sum_le_of_subset
#print axioms bv_error_le
#print axioms modulus_range
#print axioms U_lower
#print axioms error_absorbs
#print axioms origin_window_of_bv35

end OriginWindowBV35
