import MidpointDebitKernelSum
import MidpointDebitKernelMass

/-!
# 算术矩形与全对求和之间的桥：精确的差项

本文件回答：论文第四节的带标签算术矩形（互素、平方自由的 `(s,t)`）与
能接 `harmonic_rectangle_limit` 的全对 `(s,t)` 求和之间到底是什么关系。

结论有三条。

* 朴素等式不成立。全对和等于互素平方自由和加上一个显式的差项，
  差项就是非平方自由或不互素的那部分对的贡献。
* 在无截断的有限 Euler 乘积层面，两者恰好差一个显式因子
  `∏ p, (1 + h₁ p * h₂ p / (1 + h₁ p + h₂ p))`。
* 调和卷积（`kernel_harmonic_rectangle` 的右边）精确地等于
  互素平方自由矩形加上同一个差项。
-/

namespace MidpointDebit
open Finset
noncomputable section

/-! ## 标签无关的两标签权 -/

/-- 标签权在 `n` 的素因子上的乘积。 -/
def labelProd (h : ℕ → ℝ) (n : ℕ) : ℝ := ∏ p ∈ n.primeFactors, h p

/-- 标签对在 `(s,t)` 上的权 `A(s,t)`。 -/
def pairWeight (h₁ h₂ : ℕ → ℝ) (s t : ℕ) : ℝ := labelProd h₁ s * labelProd h₂ t

theorem labelA_eq_pairWeight (P₀ Z s t : ℕ) :
    labelA P₀ Z s t = pairWeight (h1 P₀ Z) (h2 P₀) s t := rfl

#print axioms labelA_eq_pairWeight

/-! ## 两个求和区域 -/

/-- `1 ≤ n ≤ N` 的有限集。 -/
def posRange (N : ℕ) : Finset ℕ := (Finset.range (N + 1)).filter (fun n => 0 < n)

/-- 所有正对 `(s,t)`，`s ≤ X`，`t ≤ Y`。 -/
def posPairs (X Y : ℕ) : Finset (ℕ × ℕ) := posRange X ×ˢ posRange Y

/-- 互素且平方自由的对。注意 `Squarefree 0` 为假，所以零自动被排除。 -/
def coprimeSqfreePairs (X Y : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (X + 1)).filter (fun s => Squarefree s) ×ˢ
   (Finset.range (Y + 1)).filter (fun t => Squarefree t)).filter
    (fun st => st.1.Coprime st.2)

theorem mem_posRange {n N : ℕ} : n ∈ posRange N ↔ 0 < n ∧ n ≤ N := by
  simp only [posRange, Finset.mem_filter, Finset.mem_range]
  omega

#print axioms mem_posRange

theorem mem_posPairs {s t X Y : ℕ} :
    (s, t) ∈ posPairs X Y ↔ 0 < s ∧ s ≤ X ∧ 0 < t ∧ t ≤ Y := by
  simp only [posPairs, Finset.mem_product, mem_posRange]
  exact and_assoc

#print axioms mem_posPairs

theorem mem_coprimeSqfreePairs {s t X Y : ℕ} :
    (s, t) ∈ coprimeSqfreePairs X Y ↔
      s ≤ X ∧ t ≤ Y ∧ Squarefree s ∧ Squarefree t ∧ s.Coprime t := by
  simp only [coprimeSqfreePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨⟨hs, hss⟩, ⟨ht, hts⟩⟩, hc⟩
    exact ⟨by omega, by omega, hss, hts, hc⟩
  · rintro ⟨hs, ht, hss, hts, hc⟩
    exact ⟨⟨⟨by omega, hss⟩, ⟨by omega, hts⟩⟩, hc⟩

#print axioms mem_coprimeSqfreePairs

theorem coprimeSqfreePairs_subset_posPairs (X Y : ℕ) :
    coprimeSqfreePairs X Y ⊆ posPairs X Y := by
  intro st h
  rw [mem_coprimeSqfreePairs] at h
  rw [mem_posPairs]
  exact ⟨Nat.pos_of_ne_zero h.2.2.1.ne_zero, h.1,
    Nat.pos_of_ne_zero h.2.2.2.1.ne_zero, h.2.1⟩

#print axioms coprimeSqfreePairs_subset_posPairs

/-! ## 三个和 -/

/-- 全对和。 -/
def fullPairSum (h₁ h₂ : ℕ → ℝ) (X Y : ℕ) : ℝ :=
  ∑ st ∈ posPairs X Y, pairWeight h₁ h₂ st.1 st.2

/-- 互素平方自由和。 -/
def coprimeSqfreeSum (h₁ h₂ : ℕ → ℝ) (X Y : ℕ) : ℝ :=
  ∑ st ∈ coprimeSqfreePairs X Y, pairWeight h₁ h₂ st.1 st.2

/-- 差项：非平方自由或不互素的正对上的贡献。 -/
def defectSum (h₁ h₂ : ℕ → ℝ) (X Y : ℕ) : ℝ :=
  ∑ st ∈ posPairs X Y \ coprimeSqfreePairs X Y, pairWeight h₁ h₂ st.1 st.2

/-! ## 核心一：精确的差项公式 -/

/-- 全对和精确地等于互素平方自由和加上差项。 -/
theorem fullPairSum_eq_coprimeSqfreeSum_add_defect (h₁ h₂ : ℕ → ℝ) (X Y : ℕ) :
    fullPairSum h₁ h₂ X Y = coprimeSqfreeSum h₁ h₂ X Y + defectSum h₁ h₂ X Y := by
  have h := Finset.sum_sdiff (coprimeSqfreePairs_subset_posPairs X Y)
    (f := fun st : ℕ × ℕ => pairWeight h₁ h₂ st.1 st.2)
  unfold fullPairSum coprimeSqfreeSum defectSum
  linarith

#print axioms fullPairSum_eq_coprimeSqfreeSum_add_defect

/-- 全对和分解成两个单变量和的乘积：互素条件是唯一破坏这种分解的东西。 -/
theorem fullPairSum_eq_mul (h₁ h₂ : ℕ → ℝ) (X Y : ℕ) :
    fullPairSum h₁ h₂ X Y =
      (∑ s ∈ posRange X, labelProd h₁ s) * (∑ t ∈ posRange Y, labelProd h₂ t) := by
  unfold fullPairSum posPairs
  rw [Finset.sum_product]
  exact (Finset.sum_mul_sum (posRange X) (posRange Y) (fun s => labelProd h₁ s)
    (fun t => labelProd h₂ t)).symm

#print axioms fullPairSum_eq_mul

theorem pairWeight_nonneg {h₁ h₂ : ℕ → ℝ} (h₁n : ∀ p, 0 ≤ h₁ p) (h₂n : ∀ p, 0 ≤ h₂ p)
    (s t : ℕ) : 0 ≤ pairWeight h₁ h₂ s t :=
  mul_nonneg (Finset.prod_nonneg (fun p _ => h₁n p)) (Finset.prod_nonneg (fun p _ => h₂n p))

#print axioms pairWeight_nonneg

/-- 标签非负时可以保留的较弱陈述：互素平方自由和不超过全对和。 -/
theorem coprimeSqfreeSum_le_fullPairSum {h₁ h₂ : ℕ → ℝ} (h₁n : ∀ p, 0 ≤ h₁ p)
    (h₂n : ∀ p, 0 ≤ h₂ p) (X Y : ℕ) :
    coprimeSqfreeSum h₁ h₂ X Y ≤ fullPairSum h₁ h₂ X Y := by
  rw [fullPairSum_eq_coprimeSqfreeSum_add_defect]
  have h : 0 ≤ defectSum h₁ h₂ X Y :=
    Finset.sum_nonneg (fun st _ => pairWeight_nonneg h₁n h₂n st.1 st.2)
  linarith

#print axioms coprimeSqfreeSum_le_fullPairSum

/-! ## 核心二：朴素等式不成立，最小反例 `X = Y = 2` -/

theorem squarefree_zero_false : ¬ Squarefree 0 := by
  intro h
  have h2 := (Nat.squarefree_iff_prime_squarefree.mp h) 2 Nat.prime_two
  exact h2 (dvd_zero (2 * 2))

#print axioms squarefree_zero_false

theorem sqfree_one : Squarefree 1 := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro x hx h
  have hle : x * x ≤ 1 := Nat.le_of_dvd (by decide) h
  have hx1 : x ≤ 1 := by
    by_contra hgt
    have h2 : 2 ≤ x := by omega
    have h3 : 2 * 2 ≤ x * x := Nat.mul_le_mul h2 h2
    omega
  have hx2 : x = 0 ∨ x = 1 := by omega
  rcases hx2 with rfl | rfl
  · exact (Nat.not_prime_zero hx).elim
  · exact (Nat.not_prime_one hx).elim

#print axioms sqfree_one

theorem sqfree_two : Squarefree 2 := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro x hx h
  have hle : x * x ≤ 2 := Nat.le_of_dvd (by decide) h
  have hx1 : x ≤ 1 := by
    by_contra hgt
    have h2 : 2 ≤ x := by omega
    have h3 : 2 * 2 ≤ x * x := Nat.mul_le_mul h2 h2
    omega
  have hx2 : x = 0 ∨ x = 1 := by omega
  rcases hx2 with rfl | rfl
  · exact (Nat.not_prime_zero hx).elim
  · exact (Nat.not_prime_one hx).elim

#print axioms sqfree_two

theorem posRange_one : posRange 1 = ({1} : Finset ℕ) := by
  ext n
  rw [mem_posRange]
  simp only [Finset.mem_singleton]
  omega

#print axioms posRange_one

theorem posRange_two : posRange 2 = ({1, 2} : Finset ℕ) := by
  ext n
  rw [mem_posRange]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

#print axioms posRange_two

theorem coprimeSqfreePairs_one_one : coprimeSqfreePairs 1 1 = {(1, 1)} := by
  ext ⟨s, t⟩
  rw [mem_coprimeSqfreePairs]
  simp only [Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨hs, ht, hss, hts, hc⟩
    have hs1 : s = 0 ∨ s = 1 := by omega
    have ht1 : t = 0 ∨ t = 1 := by omega
    rcases hs1 with rfl | rfl
    · exact (squarefree_zero_false hss).elim
    · rcases ht1 with rfl | rfl
      · exact (squarefree_zero_false hts).elim
      · exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨by omega, by omega, sqfree_one, sqfree_one, by decide⟩

#print axioms coprimeSqfreePairs_one_one

theorem coprimeSqfreePairs_one_two : coprimeSqfreePairs 1 2 = {(1, 1), (1, 2)} := by
  ext ⟨s, t⟩
  rw [mem_coprimeSqfreePairs]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨hs, ht, hss, hts, hc⟩
    have hs1 : s = 0 ∨ s = 1 := by omega
    have ht2 : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases hs1 with rfl | rfl
    · exact (squarefree_zero_false hss).elim
    · rcases ht2 with rfl | rfl | rfl
      · exact (squarefree_zero_false hts).elim
      · left; exact ⟨rfl, rfl⟩
      · right; exact ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨by omega, by omega, sqfree_one, sqfree_one, by decide⟩
    · exact ⟨by omega, by omega, sqfree_one, sqfree_two, by decide⟩

#print axioms coprimeSqfreePairs_one_two

theorem coprimeSqfreePairs_two_one : coprimeSqfreePairs 2 1 = {(1, 1), (2, 1)} := by
  ext ⟨s, t⟩
  rw [mem_coprimeSqfreePairs]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨hs, ht, hss, hts, hc⟩
    have hs2 : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    have ht1 : t = 0 ∨ t = 1 := by omega
    rcases ht1 with rfl | rfl
    · exact (squarefree_zero_false hts).elim
    · rcases hs2 with rfl | rfl | rfl
      · exact (squarefree_zero_false hss).elim
      · left; exact ⟨rfl, rfl⟩
      · right; exact ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨by omega, by omega, sqfree_one, sqfree_one, by decide⟩
    · exact ⟨by omega, by omega, sqfree_two, sqfree_one, by decide⟩

#print axioms coprimeSqfreePairs_two_one

theorem coprimeSqfreePairs_two_two : coprimeSqfreePairs 2 2 = {(1, 1), (1, 2), (2, 1)} := by
  ext ⟨s, t⟩
  rw [mem_coprimeSqfreePairs]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨hs, ht, hss, hts, hc⟩
    have hs2 : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    have ht2 : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases hs2 with rfl | rfl | rfl
    · exact (squarefree_zero_false hss).elim
    · rcases ht2 with rfl | rfl | rfl
      · exact (squarefree_zero_false hts).elim
      · left; exact ⟨rfl, rfl⟩
      · right; left; exact ⟨rfl, rfl⟩
    · rcases ht2 with rfl | rfl | rfl
      · exact (squarefree_zero_false hts).elim
      · right; right; exact ⟨rfl, rfl⟩
      · exfalso; exact (by decide : ¬ (2 : ℕ).Coprime 2) hc
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨by omega, by omega, sqfree_one, sqfree_one, by decide⟩
    · exact ⟨by omega, by omega, sqfree_one, sqfree_two, by decide⟩
    · exact ⟨by omega, by omega, sqfree_two, sqfree_one, by decide⟩

#print axioms coprimeSqfreePairs_two_two

theorem labelProd_one_eq_one (s : ℕ) : labelProd (fun _ => (1 : ℝ)) s = 1 := by
  simp [labelProd]

#print axioms labelProd_one_eq_one

theorem sum_labelProd_one_posRange_one :
    (∑ s ∈ posRange 1, labelProd (fun _ => (1 : ℝ)) s) = 1 := by
  rw [posRange_one, Finset.sum_singleton, labelProd_one_eq_one]

#print axioms sum_labelProd_one_posRange_one

theorem sum_labelProd_one_posRange_two :
    (∑ s ∈ posRange 2, labelProd (fun _ => (1 : ℝ)) s) = 2 := by
  rw [posRange_two, Finset.sum_insert (by decide), Finset.sum_singleton,
    labelProd_one_eq_one, labelProd_one_eq_one]
  norm_num

#print axioms sum_labelProd_one_posRange_two

theorem fullPairSum_one_one :
    fullPairSum (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) 1 1 = 1 := by
  rw [fullPairSum_eq_mul, sum_labelProd_one_posRange_one]
  norm_num

#print axioms fullPairSum_one_one

theorem fullPairSum_one_two :
    fullPairSum (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) 1 2 = 2 := by
  rw [fullPairSum_eq_mul, sum_labelProd_one_posRange_one, sum_labelProd_one_posRange_two]
  norm_num

#print axioms fullPairSum_one_two

theorem fullPairSum_two_one :
    fullPairSum (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) 2 1 = 2 := by
  rw [fullPairSum_eq_mul, sum_labelProd_one_posRange_two, sum_labelProd_one_posRange_one]
  norm_num

#print axioms fullPairSum_two_one

theorem fullPairSum_one_two_two :
    fullPairSum (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) 2 2 = 4 := by
  rw [fullPairSum_eq_mul, sum_labelProd_one_posRange_two]
  norm_num

#print axioms fullPairSum_one_two_two

theorem coprimeSqfreeSum_one_one :
    coprimeSqfreeSum (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) 1 1 = 1 := by
  unfold coprimeSqfreeSum
  rw [coprimeSqfreePairs_one_one, Finset.sum_singleton]
  simp only [pairWeight, labelProd_one_eq_one]
  norm_num

#print axioms coprimeSqfreeSum_one_one

theorem coprimeSqfreeSum_one_two :
    coprimeSqfreeSum (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) 1 2 = 2 := by
  unfold coprimeSqfreeSum
  rw [coprimeSqfreePairs_one_two, Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [pairWeight, labelProd_one_eq_one]
  norm_num

#print axioms coprimeSqfreeSum_one_two

theorem coprimeSqfreeSum_two_one :
    coprimeSqfreeSum (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) 2 1 = 2 := by
  unfold coprimeSqfreeSum
  rw [coprimeSqfreePairs_two_one, Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [pairWeight, labelProd_one_eq_one]
  norm_num

#print axioms coprimeSqfreeSum_two_one

theorem coprimeSqfreeSum_one_two_two :
    coprimeSqfreeSum (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) 2 2 = 3 := by
  unfold coprimeSqfreeSum
  rw [coprimeSqfreePairs_two_two, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [pairWeight, labelProd_one_eq_one]
  norm_num

#print axioms coprimeSqfreeSum_one_two_two

/-- 朴素等式在 `(1,1)` 处成立。 -/
theorem naive_equality_at_one_one :
    fullPairSum (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) 1 1 =
      coprimeSqfreeSum (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) 1 1 := by
  rw [fullPairSum_one_one, coprimeSqfreeSum_one_one]

#print axioms naive_equality_at_one_one

/-- 朴素等式在 `(1,2)` 处成立。 -/
theorem naive_equality_at_one_two :
    fullPairSum (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) 1 2 =
      coprimeSqfreeSum (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) 1 2 := by
  rw [fullPairSum_one_two, coprimeSqfreeSum_one_two]

#print axioms naive_equality_at_one_two

/-- 朴素等式在 `(2,1)` 处成立。 -/
theorem naive_equality_at_two_one :
    fullPairSum (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) 2 1 =
      coprimeSqfreeSum (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) 2 1 := by
  rw [fullPairSum_two_one, coprimeSqfreeSum_two_one]

#print axioms naive_equality_at_two_one

/-- 朴素等式在 `X = Y = 2` 处不成立，这是 `max X Y ≤ 2` 内的最小反例：
全对和是 4，互素平方自由和是 3，差 1 来自不互素的平方自由对 `(2,2)`。 -/
theorem naive_equality_fails :
    fullPairSum (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) 2 2 ≠
      coprimeSqfreeSum (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) 2 2 := by
  rw [fullPairSum_one_two_two, coprimeSqfreeSum_one_two_two]
  norm_num

#print axioms naive_equality_fails

/-! ## 核心三：有限 Euler 因子层面的精确关系 -/

/-- 全对（不要求互素、不要求平方自由）的无截断 Euler 因子。 -/
def eulerAll (P : Finset ℕ) (h₁ h₂ : ℕ → ℝ) : ℝ := ∏ p ∈ P, (1 + h₁ p) * (1 + h₂ p)

/-- 互素对的无截断 Euler 因子。 -/
def eulerCoprime (P : Finset ℕ) (h₁ h₂ : ℕ → ℝ) : ℝ := ∏ p ∈ P, (1 + h₁ p + h₂ p)

theorem sum_powerset_prod (P : Finset ℕ) (h : ℕ → ℝ) :
    (∑ S ∈ P.powerset, ∏ p ∈ S, h p) = ∏ p ∈ P, (1 + h p) := by
  have key := Finset.prod_add (fun p : ℕ => h p) (fun _ : ℕ => (1 : ℝ)) P
  simp only [Finset.prod_const_one, mul_one] at key
  have key2 : (∏ p ∈ P, (1 + h p)) = ∏ p ∈ P, (h p + 1) :=
    Finset.prod_congr rfl (fun p _ => add_comm _ _)
  rw [key2, ← key]

#print axioms sum_powerset_prod

/-- 全对的子集和等于 `eulerAll`。 -/
theorem eulerAll_eq_sum_powerset (P : Finset ℕ) (h₁ h₂ : ℕ → ℝ) :
    (∑ st ∈ P.powerset ×ˢ P.powerset, (∏ p ∈ st.1, h₁ p) * (∏ p ∈ st.2, h₂ p)) =
      eulerAll P h₁ h₂ := by
  unfold eulerAll
  rw [Finset.sum_product, Finset.prod_mul_distrib]
  rw [← sum_powerset_prod P h₁, ← sum_powerset_prod P h₂]
  exact (Finset.sum_mul_sum P.powerset P.powerset (fun S => ∏ p ∈ S, h₁ p)
    (fun T => ∏ p ∈ T, h₂ p)).symm

#print axioms eulerAll_eq_sum_powerset

theorem powerset_filter_disjoint (P S : Finset ℕ) :
    P.powerset.filter (fun T => Disjoint S T) = (P \ S).powerset := by
  ext T
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff]
  exact and_congr_right (fun _ => disjoint_comm)

#print axioms powerset_filter_disjoint

/-- 互素对的子集和等于 `eulerCoprime`。 -/
theorem eulerCoprime_eq_sum_disjoint (P : Finset ℕ) (h₁ h₂ : ℕ → ℝ) :
    (∑ st ∈ (P.powerset ×ˢ P.powerset).filter (fun st => Disjoint st.1 st.2),
        (∏ p ∈ st.1, h₁ p) * (∏ p ∈ st.2, h₂ p)) =
      eulerCoprime P h₁ h₂ := by
  have hinner : ∀ S : Finset ℕ,
      (∑ T ∈ P.powerset.filter (fun T => Disjoint S T),
          (∏ p ∈ S, h₁ p) * (∏ p ∈ T, h₂ p)) =
        (∏ p ∈ S, h₁ p) * (∏ p ∈ P \ S, (1 + h₂ p)) := by
    intro S
    rw [powerset_filter_disjoint, ← Finset.mul_sum, sum_powerset_prod]
  have houter : (∑ S ∈ P.powerset, (∏ p ∈ S, h₁ p) * (∏ p ∈ P \ S, (1 + h₂ p))) =
      ∏ p ∈ P, (h₁ p + (1 + h₂ p)) :=
    (Finset.prod_add (fun p : ℕ => h₁ p) (fun p : ℕ => (1 : ℝ) + h₂ p) P).symm
  have hsplit : (∑ S ∈ P.powerset, ∑ T ∈ P.powerset,
      (if Disjoint S T then (∏ p ∈ S, h₁ p) * (∏ p ∈ T, h₂ p) else 0)) =
      ∑ S ∈ P.powerset, ∑ T ∈ P.powerset.filter (fun T => Disjoint S T),
        (∏ p ∈ S, h₁ p) * (∏ p ∈ T, h₂ p) := by
    apply Finset.sum_congr rfl
    intro S _
    rw [Finset.sum_filter]
  rw [Finset.sum_filter, Finset.sum_product, hsplit]
  have h2 : (∑ S ∈ P.powerset, ∑ T ∈ P.powerset.filter (fun T => Disjoint S T),
      (∏ p ∈ S, h₁ p) * (∏ p ∈ T, h₂ p)) =
      ∑ S ∈ P.powerset, (∏ p ∈ S, h₁ p) * (∏ p ∈ P \ S, (1 + h₂ p)) :=
    Finset.sum_congr rfl (fun S _ => hinner S)
  rw [h2, houter]
  unfold eulerCoprime
  exact Finset.prod_congr rfl (fun p _ => by ring)

#print axioms eulerCoprime_eq_sum_disjoint

/-- 单素数处的精确修正因子。 -/
theorem euler_factor_correction (a b : ℝ) (h : 1 + a + b ≠ 0) :
    (1 + a) * (1 + b) = (1 + a + b) * (1 + a * b / (1 + a + b)) := by
  field_simp [h]
  ring

#print axioms euler_factor_correction

/-- 精确关系：全对 Euler 因子等于互素 Euler 因子乘以修正因子。 -/
theorem eulerAll_eq_eulerCoprime_mul_correction (P : Finset ℕ) (h₁ h₂ : ℕ → ℝ)
    (hpos : ∀ p ∈ P, 1 + h₁ p + h₂ p ≠ 0) :
    eulerAll P h₁ h₂ = eulerCoprime P h₁ h₂ *
      ∏ p ∈ P, (1 + h₁ p * h₂ p / (1 + h₁ p + h₂ p)) := by
  unfold eulerAll eulerCoprime
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  exact euler_factor_correction (h₁ p) (h₂ p) (hpos p hp)

#print axioms eulerAll_eq_eulerCoprime_mul_correction

/-! ## 与论文矩形的对接 -/

theorem labelledPairs_subset_disjoint (P : Finset ℕ) (X Y : ℕ) :
    labelledPairs P X Y ⊆
      (P.powerset ×ˢ P.powerset).filter (fun st => Disjoint st.1 st.2) := by
  intro st h
  simp only [labelledPairs, Finset.mem_filter] at h ⊢
  exact ⟨h.1, h.2.1⟩

#print axioms labelledPairs_subset_disjoint

/-- 论文的矩形被互素 Euler 因子控制住；全对 Euler 因子比它多一个修正因子。 -/
theorem labelledPairs_sum_le_eulerCoprime (P : Finset ℕ) (X Y : ℕ) (h₁ h₂ : ℕ → ℝ)
    (h₁n : ∀ p ∈ P, 0 ≤ h₁ p) (h₂n : ∀ p ∈ P, 0 ≤ h₂ p) :
    (∑ st ∈ labelledPairs P X Y, (∏ p ∈ st.1, h₁ p) * (∏ p ∈ st.2, h₂ p)) ≤
      eulerCoprime P h₁ h₂ := by
  rw [← eulerCoprime_eq_sum_disjoint]
  apply Finset.sum_le_sum_of_subset_of_nonneg (labelledPairs_subset_disjoint P X Y)
  intro st hst hn
  have hmem := Finset.mem_filter.mp hst
  have hprod := Finset.mem_product.mp hmem.1
  apply mul_nonneg
  · exact Finset.prod_nonneg (fun p hp =>
      h₁n p (Finset.mem_powerset.mp hprod.1 hp))
  · exact Finset.prod_nonneg (fun p hp =>
      h₂n p (Finset.mem_powerset.mp hprod.2 hp))

#print axioms labelledPairs_sum_le_eulerCoprime

/-! ## 核心四：调和卷积等于互素平方自由矩形加上差项 -/

/-- 核的除数和。 -/
def kernelDivisorSum (P₀ Z s t : ℕ) : ℝ :=
  ∑ a ∈ s.divisors, ∑ b ∈ t.divisors,
    kernelK P₀ Z a b / (((s / a : ℕ) : ℝ) * ((t / b : ℕ) : ℝ))

/-- 标签无关的调和卷积恒等式。 -/
theorem harmonic_convolution (K : ℕ → ℕ → ℝ) (X Y : ℕ) :
    (∑ s ∈ Finset.range (X + 1), ∑ t ∈ Finset.range (Y + 1),
        ∑ a ∈ s.divisors, ∑ b ∈ t.divisors,
          K a b / (((s / a : ℕ) : ℝ) * ((t / b : ℕ) : ℝ)))
    = (∑ a ∈ Finset.range (X + 1), ∑ b ∈ Finset.range (Y + 1),
        K a b * (harmonic (X / a) : ℝ) * (harmonic (Y / b) : ℝ)) := by
  have hswap : (∑ s ∈ Finset.range (X + 1), ∑ t ∈ Finset.range (Y + 1),
        ∑ a ∈ s.divisors, ∑ b ∈ t.divisors,
          K a b / (((s / a : ℕ) : ℝ) * ((t / b : ℕ) : ℝ)))
      = ∑ s ∈ Finset.range (X + 1), ∑ a ∈ s.divisors,
          ∑ t ∈ Finset.range (Y + 1), ∑ b ∈ t.divisors,
            K a b / (((s / a : ℕ) : ℝ) * ((t / b : ℕ) : ℝ)) := by
    apply Finset.sum_congr rfl
    intro s _
    have h := Finset.sum_comm (s := Finset.range (Y + 1)) (t := s.divisors)
      (f := fun t a => ∑ b ∈ t.divisors,
        K a b / (((s / a : ℕ) : ℝ) * ((t / b : ℕ) : ℝ)))
    rw [h]
  calc
    (∑ s ∈ Finset.range (X + 1), ∑ t ∈ Finset.range (Y + 1),
        ∑ a ∈ s.divisors, ∑ b ∈ t.divisors,
          K a b / (((s / a : ℕ) : ℝ) * ((t / b : ℕ) : ℝ)))
        = ∑ s ∈ Finset.range (X + 1), ∑ a ∈ s.divisors,
            ∑ t ∈ Finset.range (Y + 1), ∑ b ∈ t.divisors,
              (1 / ((s / a : ℕ) : ℝ)) * (K a b / ((t / b : ℕ) : ℝ)) := by
          rw [hswap]
          apply Finset.sum_congr rfl
          intro s _
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro t _
          apply Finset.sum_congr rfl
          intro b _
          exact div_mul_eq_one_div_mul_div _ _ _
    _ = ∑ s ∈ Finset.range (X + 1), ∑ a ∈ s.divisors,
          (∑ t ∈ Finset.range (Y + 1), ∑ b ∈ t.divisors,
            K a b / ((t / b : ℕ) : ℝ)) / ((s / a : ℕ) : ℝ) := by
        apply Finset.sum_congr rfl
        intro s _
        apply Finset.sum_congr rfl
        intro a _
        calc
          (∑ t ∈ Finset.range (Y + 1), ∑ b ∈ t.divisors,
              (1 / ((s / a : ℕ) : ℝ)) * (K a b / ((t / b : ℕ) : ℝ)))
              = (1 / ((s / a : ℕ) : ℝ)) *
                  (∑ t ∈ Finset.range (Y + 1), ∑ b ∈ t.divisors,
                    K a b / ((t / b : ℕ) : ℝ)) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro t _
                rw [Finset.mul_sum]
          _ = (∑ t ∈ Finset.range (Y + 1), ∑ b ∈ t.divisors,
              K a b / ((t / b : ℕ) : ℝ)) / ((s / a : ℕ) : ℝ) := by
                rw [div_eq_mul_inv]
                ring
    _ = ∑ a ∈ Finset.range (X + 1),
          (∑ t ∈ Finset.range (Y + 1), ∑ b ∈ t.divisors,
            K a b / ((t / b : ℕ) : ℝ)) * (harmonic (X / a) : ℝ) := by
        rw [sum_divisor_recip (fun a => ∑ t ∈ Finset.range (Y + 1),
          ∑ b ∈ t.divisors, K a b / ((t / b : ℕ) : ℝ)) X]
    _ = ∑ a ∈ Finset.range (X + 1),
          (∑ b ∈ Finset.range (Y + 1),
            K a b * (harmonic (Y / b) : ℝ)) * (harmonic (X / a) : ℝ) := by
        apply Finset.sum_congr rfl
        intro a _
        have h := sum_divisor_recip (fun b => K a b) Y
        rw [h]
    _ = ∑ a ∈ Finset.range (X + 1), ∑ b ∈ Finset.range (Y + 1),
          K a b * (harmonic (Y / b) : ℝ) * (harmonic (X / a) : ℝ) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_mul]
    _ = ∑ a ∈ Finset.range (X + 1), ∑ b ∈ Finset.range (Y + 1),
          K a b * (harmonic (X / a) : ℝ) * (harmonic (Y / b) : ℝ) := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        ring

#print axioms harmonic_convolution

/-- 精确桥：调和卷积等于互素平方自由矩形加上非平方自由或不互素对的差项。 -/
theorem harmonic_convolution_eq_coprimeSqfree_add_defect (P₀ Z X Y : ℕ) :
    (∑ a ∈ Finset.range (X + 1), ∑ b ∈ Finset.range (Y + 1),
        kernelK P₀ Z a b * (harmonic (X / a) : ℝ) * (harmonic (Y / b) : ℝ))
    = (∑ st ∈ coprimeSqfreePairs X Y, labelA P₀ Z st.1 st.2)
      + (∑ st ∈ (Finset.range (X + 1) ×ˢ Finset.range (Y + 1)) \ coprimeSqfreePairs X Y,
           kernelDivisorSum P₀ Z st.1 st.2) := by
  have hsub : coprimeSqfreePairs X Y ⊆ Finset.range (X + 1) ×ˢ Finset.range (Y + 1) := by
    intro st h
    rw [mem_coprimeSqfreePairs] at h
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  have hconv : (∑ a ∈ Finset.range (X + 1), ∑ b ∈ Finset.range (Y + 1),
      kernelK P₀ Z a b * (harmonic (X / a) : ℝ) * (harmonic (Y / b) : ℝ)) =
      ∑ st ∈ Finset.range (X + 1) ×ˢ Finset.range (Y + 1),
        kernelDivisorSum P₀ Z st.1 st.2 := by
    rw [← kernel_harmonic_rectangle]
    exact (Finset.sum_product (Finset.range (X + 1)) (Finset.range (Y + 1))
      (fun st : ℕ × ℕ => kernelDivisorSum P₀ Z st.1 st.2)).symm
  rw [hconv, ← Finset.sum_sdiff hsub]
  have hcs : (∑ st ∈ coprimeSqfreePairs X Y, kernelDivisorSum P₀ Z st.1 st.2) =
      ∑ st ∈ coprimeSqfreePairs X Y, labelA P₀ Z st.1 st.2 := by
    apply Finset.sum_congr rfl
    intro st hst
    rw [mem_coprimeSqfreePairs] at hst
    exact (labelA_eq_kernel_sum P₀ Z st.1 st.2 hst.2.2.1 hst.2.2.2.1 hst.2.2.2.2).symm
  linarith

#print axioms harmonic_convolution_eq_coprimeSqfree_add_defect

/-! ## 对 Selberg 标签实例化 -/

theorem labelProd_nonneg_of_primes {h : ℕ → ℝ} (hn : ∀ p, p.Prime → 0 ≤ h p) (n : ℕ) :
    0 ≤ labelProd h n :=
  Finset.prod_nonneg (fun p hp => hn p (Nat.prime_of_mem_primeFactors hp))

#print axioms labelProd_nonneg_of_primes

theorem pairWeight_nonneg_of_primes {h₁ h₂ : ℕ → ℝ}
    (h₁n : ∀ p, p.Prime → 0 ≤ h₁ p) (h₂n : ∀ p, p.Prime → 0 ≤ h₂ p) (s t : ℕ) :
    0 ≤ pairWeight h₁ h₂ s t :=
  mul_nonneg (labelProd_nonneg_of_primes h₁n s) (labelProd_nonneg_of_primes h₂n t)

#print axioms pairWeight_nonneg_of_primes

/-- 标签在素数上非负时同样成立的较弱陈述。 -/
theorem coprimeSqfreeSum_le_fullPairSum_of_primes {h₁ h₂ : ℕ → ℝ}
    (h₁n : ∀ p, p.Prime → 0 ≤ h₁ p) (h₂n : ∀ p, p.Prime → 0 ≤ h₂ p) (X Y : ℕ) :
    coprimeSqfreeSum h₁ h₂ X Y ≤ fullPairSum h₁ h₂ X Y := by
  rw [fullPairSum_eq_coprimeSqfreeSum_add_defect]
  have h : 0 ≤ defectSum h₁ h₂ X Y :=
    Finset.sum_nonneg (fun st _ => pairWeight_nonneg_of_primes h₁n h₂n st.1 st.2)
  linarith

#print axioms coprimeSqfreeSum_le_fullPairSum_of_primes

theorem hSel1_nonneg_prime (p : ℕ) (hp : p.Prime) : 0 ≤ hSel1 p := by
  unfold hSel1
  split_ifs with h
  · norm_num
  · have hp2 : 2 ≤ p := hp.two_le
    have hpr : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    exact div_nonneg (by norm_num) (by linarith)

#print axioms hSel1_nonneg_prime

theorem hSel2_nonneg_prime (p : ℕ) (hp : p.Prime) : 0 ≤ hSel2 p := by
  unfold hSel2
  split_ifs with h
  · norm_num
  · have hp2 : 2 ≤ p := hp.two_le
    have hpr : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    exact div_nonneg (by norm_num) (by linarith)

#print axioms hSel2_nonneg_prime

/-- 修正因子加一形式的恒等式。 -/
theorem one_add_mul_div_eq (a b : ℝ) (h : 1 + a + b ≠ 0) :
    1 + a * b / (1 + a + b) = (1 + a) * (1 + b) / (1 + a + b) := by
  field_simp [h]
  ring

#print axioms one_add_mul_div_eq

/-- Selberg 标签在奇素数处的修正因子。 -/
theorem selberg_local_correction (p : ℕ) (hp2 : 2 < p) :
    (1 + hSel1 p) * (1 + hSel2 p) / (1 + hSel1 p + hSel2 p) =
      ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2)) := by
  have hpr : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
  have hne : (p : ℝ) - 2 ≠ 0 := by linarith
  have hne0 : (p : ℝ) ≠ 0 := by linarith
  rw [hSel1_odd p hp2, hSel2_odd p hp2]
  field_simp
  ring

#print axioms selberg_local_correction

/-- 修正因子恰好等于 Selberg 核的局部质量。 -/
theorem selberg_local_correction_eq_localMass (p : ℕ) (hp2 : 2 < p) :
    (1 + hSel1 p) * (1 + hSel2 p) / (1 + hSel1 p + hSel2 p) =
      localMass p (hSel1 p) (hSel2 p) := by
  rw [selberg_local_correction p hp2, localMass_sel p hp2]

#print axioms selberg_local_correction_eq_localMass

/-- Selberg 标签下的精确 Euler 关系。 -/
theorem eulerSelberg_correction (P : Finset ℕ) (hP : ∀ p ∈ P, 2 < p) :
    eulerAll P hSel1 hSel2 = eulerCoprime P hSel1 hSel2 *
      ∏ p ∈ P, ((p : ℝ) - 1) ^ 2 / ((p : ℝ) * ((p : ℝ) - 2)) := by
  have hpos : ∀ p ∈ P, 1 + hSel1 p + hSel2 p ≠ 0 := by
    intro p hp
    have hp2 : 2 < p := hP p hp
    have hpr : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    have hne : (p : ℝ) - 2 ≠ 0 := by linarith
    have hne0 : (p : ℝ) ≠ 0 := by linarith
    rw [hSel1_odd p hp2, hSel2_odd p hp2]
    have hkey : (1 : ℝ) + 1 / ((p : ℝ) - 2) + 1 / ((p : ℝ) - 2) = (p : ℝ) / ((p : ℝ) - 2) := by
      field_simp
      ring
    rw [hkey]
    exact div_ne_zero hne0 hne
  rw [eulerAll_eq_eulerCoprime_mul_correction P hSel1 hSel2 hpos]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  rw [one_add_mul_div_eq (hSel1 p) (hSel2 p) (hpos p hp)]
  exact selberg_local_correction p (hP p hp)

#print axioms eulerSelberg_correction

/-- Selberg 标签下可以保留的较弱陈述。 -/
theorem coprimeSqfreeSum_sel_le_fullPairSum_sel (X Y : ℕ) :
    coprimeSqfreeSum hSel1 hSel2 X Y ≤ fullPairSum hSel1 hSel2 X Y :=
  coprimeSqfreeSum_le_fullPairSum_of_primes hSel1_nonneg_prime hSel2_nonneg_prime X Y

#print axioms coprimeSqfreeSum_sel_le_fullPairSum_sel

/-- Selberg 标签下的精确差项公式。 -/
theorem fullPairSum_sel_eq_coprimeSqfreeSum_sel_add_defect (X Y : ℕ) :
    fullPairSum hSel1 hSel2 X Y =
      coprimeSqfreeSum hSel1 hSel2 X Y + defectSum hSel1 hSel2 X Y :=
  fullPairSum_eq_coprimeSqfreeSum_add_defect hSel1 hSel2 X Y

#print axioms fullPairSum_sel_eq_coprimeSqfreeSum_sel_add_defect

end
end MidpointDebit
