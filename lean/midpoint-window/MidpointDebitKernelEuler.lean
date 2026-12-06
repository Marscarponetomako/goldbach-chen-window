import MidpointDebitKernelMass
import MidpointDebitKernelSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Complex.Exponential

/-!
# 全局核：局部核系数拼成的 Euler 乘积

Copyright 2026 Yanhao Huang and Contributors from the Goldbach Open Conjecture.
SPDX-License-Identifier: MIT

本文件把局部核系数 localK 按素因子拼成全局核 kern，并证明论文 §4 参考 Selberg 分母
所需的三件事：

* 有限素数集上的核求和等于局部质量的乘积；
* 局部绝对质量可和时全局核绝对可和；
* Selberg 标签的核绝对可和。

## 机制

指数向量 i 给出一个数 expVec T i。对素数 q，

* q 属于 T 时，padicValNat q (expVec T i) 等于 i 在 q 处的值；
* q 不属于 T 时，该赋值为 0。

于是 kern 在 expVec T i 与 expVec T j 处就是 T 上的局部系数乘积，而
Finset.prod_univ_sum 把对指数向量的双重求和换成局部双重求和的乘积。
局部系数在指数达到 3 时为 0，所以核只支撑在立方自由对上。
-/

namespace MidpointDebit
open Finset Filter
open scoped Classical Topology
noncomputable section

/-! ## 全局核 -/

/-- 全局核：局部核系数按 a*b 的素因子相乘。 -/
def kern (h₁ h₂ : ℕ → ℝ) (a b : ℕ) : ℝ :=
  ∏ p ∈ (a * b).primeFactors, localK p (h₁ p) (h₂ p) (padicValNat p a) (padicValNat p b)

/-! ## 指数向量与赋值 -/

/-- 指数向量在 T 之外取 0 的全函数延拓。 -/
def expFun (T : Finset ℕ) (i : {p // p ∈ T} → ℕ) (p : ℕ) : ℕ :=
  if hp : p ∈ T then i ⟨p, hp⟩ else 0

/-- 指数向量对应的数。 -/
def expVec (T : Finset ℕ) (i : {p // p ∈ T} → ℕ) : ℕ :=
  ∏ p ∈ T, p ^ (expFun T i p)

theorem expFun_of_mem (T : Finset ℕ) (i : {p // p ∈ T} → ℕ) {p : ℕ} (hp : p ∈ T) :
    expFun T i p = i ⟨p, hp⟩ := by
  simp [expFun, hp]

#print axioms expFun_of_mem

theorem expFun_of_notMem (T : Finset ℕ) (i : {p // p ∈ T} → ℕ) {p : ℕ} (hp : p ∉ T) :
    expFun T i p = 0 := by
  simp [expFun, hp]

#print axioms expFun_of_notMem

theorem expVec_ne_zero {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) (i : {p // p ∈ T} → ℕ) :
    expVec T i ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hT p hp).ne_zero

#print axioms expVec_ne_zero

/-- 素数幂的乘积的赋值：q 属于 T 时为指数，否则为 0。 -/
theorem padicValNat_prod_pow (f : ℕ → ℕ) (q : ℕ) (hq : q.Prime) (T : Finset ℕ) :
    (∀ p ∈ T, p.Prime) → padicValNat q (∏ p ∈ T, p ^ (f p)) = if q ∈ T then f q else 0 := by
  induction T using Finset.induction with
  | empty =>
    intro _
    simp [Nat.padicValNat_def]
  | insert a s ha ih =>
    intro hT
    have haP : a.Prime := hT a (Finset.mem_insert_self a s)
    have hsP : ∀ p ∈ s, p.Prime := fun p hp => hT p (Finset.mem_insert_of_mem hp)
    have hne1 : a ^ (f a) ≠ 0 := pow_ne_zero _ haP.ne_zero
    have hne2 : (∏ p ∈ s, p ^ (f p)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hsP p hp).ne_zero
    haveI : Fact q.Prime := ⟨hq⟩
    haveI : Fact a.Prime := ⟨haP⟩
    rw [Finset.prod_insert ha]
    simp only [Nat.padicValNat_def] at ih ⊢
    rw [Nat.multiplicity_mul hne1 hne2, Nat.multiplicity_pow, ih hsP]
    rcases eq_or_ne q a with rfl | hqa
    · rw [Nat.Prime.multiplicity_self, mul_one]
      simp [ha, Finset.mem_insert]
    · rw [multiplicity_primes hqa]
      simp [Finset.mem_insert, hqa]

#print axioms padicValNat_prod_pow

theorem padicValNat_expVec {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) (i : {p // p ∈ T} → ℕ)
    (q : ℕ) (hq : q.Prime) :
    padicValNat q (expVec T i) = expFun T i q := by
  rw [expVec, padicValNat_prod_pow (expFun T i) q hq T hT]
  by_cases hqT : q ∈ T
  · rw [if_pos hqT, expFun_of_mem T i hqT]
  · rw [if_neg hqT, expFun_of_notMem T i hqT]

#print axioms padicValNat_expVec

/-- 素因子集合包含于 T 的数的赋值在 T 之外为 0。 -/
theorem padicValNat_expVec_of_notMem {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime)
    (i : {p // p ∈ T} → ℕ) {q : ℕ} (hq : q.Prime) (hqT : q ∉ T) :
    padicValNat q (expVec T i) = 0 := by
  rw [padicValNat_expVec hT i q hq, expFun_of_notMem T i hqT]

#print axioms padicValNat_expVec_of_notMem

/-! ## 局部系数在指数达到 3 时消失 -/

theorem localK_eq_zero_of_ge (p : ℕ) (a b : ℝ) {i j : ℕ} (h : 3 ≤ i ∨ 3 ≤ j) :
    localK p a b i j = 0 := by
  rcases i with _ | _ | _ | i <;> rcases j with _ | _ | _ | j <;> first | rfl | omega

#print axioms localK_eq_zero_of_ge

/-! ## 指数向量处的核 -/

theorem kern_expVec (h₁ h₂ : ℕ → ℝ) {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime)
    (i j : {p // p ∈ T} → ℕ) :
    kern h₁ h₂ (expVec T i) (expVec T j) =
      ∏ p ∈ T, localK p (h₁ p) (h₂ p) (expFun T i p) (expFun T j p) := by
  set a := expVec T i
  set b := expVec T j
  have ha0 : a ≠ 0 := expVec_ne_zero hT i
  have hb0 : b ≠ 0 := expVec_ne_zero hT j
  have hab0 : a * b ≠ 0 := mul_ne_zero ha0 hb0
  have hsub : (a * b).primeFactors ⊆ T := by
    intro p hp
    obtain ⟨hpP, hpdvd⟩ := (Nat.mem_primeFactors_of_ne_zero hab0).mp hp
    have hprod : a * b = ∏ q ∈ T, q ^ (expFun T i q + expFun T j q) := by
      rw [show a = ∏ q ∈ T, q ^ (expFun T i q) from rfl,
        show b = ∏ q ∈ T, q ^ (expFun T j q) from rfl, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro q _
      rw [pow_add]
    rw [hprod] at hpdvd
    obtain ⟨q, hqT, hpq⟩ := (hpP.prime.dvd_finsetProd_iff _).mp hpdvd
    have hqdvd : p ∣ q := hpP.dvd_of_dvd_pow hpq
    have hpq' : p = q := (Nat.prime_dvd_prime_iff_eq hpP (hT q hqT)).mp hqdvd
    rw [hpq']
    exact hqT
  have hval : ∀ p ∈ T, padicValNat p a = expFun T i p ∧ padicValNat p b = expFun T j p := by
    intro p hp
    exact ⟨padicValNat_expVec hT i p (hT p hp), padicValNat_expVec hT j p (hT p hp)⟩
  have hkey : (∏ p ∈ (a * b).primeFactors,
      localK p (h₁ p) (h₂ p) (padicValNat p a) (padicValNat p b)) =
      ∏ p ∈ T, localK p (h₁ p) (h₂ p) (padicValNat p a) (padicValNat p b) := by
    apply Finset.prod_subset hsub
    intro p hpT hpnot
    have hndvd : ¬ p ∣ a * b := fun h =>
      hpnot ((Nat.mem_primeFactors_of_ne_zero hab0).mpr ⟨hT p hpT, h⟩)
    have hna : ¬ p ∣ a := fun h => hndvd (dvd_mul_of_dvd_left h b)
    have hnb : ¬ p ∣ b := fun h => hndvd (dvd_mul_of_dvd_right h a)
    rw [padicValNat_eq_zero_of_not_dvd (hT p hpT) hna,
      padicValNat_eq_zero_of_not_dvd (hT p hpT) hnb]
    rfl
  unfold kern
  change (∏ p ∈ (a * b).primeFactors,
      localK p (h₁ p) (h₂ p) (padicValNat p a) (padicValNat p b)) = _
  rw [hkey]
  apply Finset.prod_congr rfl
  intro p hp
  rw [(hval p hp).1, (hval p hp).2]

#print axioms kern_expVec

theorem abs_kern_expVec (h₁ h₂ : ℕ → ℝ) {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime)
    (i j : {p // p ∈ T} → ℕ) :
    |kern h₁ h₂ (expVec T i) (expVec T j)| =
      ∏ p ∈ T, |localK p (h₁ p) (h₂ p) (expFun T i p) (expFun T j p)| := by
  rw [kern_expVec h₁ h₂ hT i j, Finset.abs_prod]

#print axioms abs_kern_expVec

/-! ## 指数向量上的双重和等于局部质量的乘积 -/

/-- 有限素数集上的 Euler 积机制：指数向量上的双重和等于局部双重和的乘积。 -/
theorem sum_pi_prod (T : Finset ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    (∑ i ∈ Fintype.piFinset (fun _ : {p // p ∈ T} => Finset.range 3),
      ∑ j ∈ Fintype.piFinset (fun _ : {p // p ∈ T} => Finset.range 3),
        ∏ p ∈ T, f p (expFun T i p) (expFun T j p)) =
      ∏ p ∈ T, ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, f p i j := by
  have hconv : ∀ (i j : {p // p ∈ T} → ℕ),
      (∏ p ∈ T, f p (expFun T i p) (expFun T j p)) =
        ∏ x : {p // p ∈ T}, f x.1 (i x) (j x) := by
    intro i j
    rw [← Finset.prod_coe_sort]
    apply Finset.prod_congr rfl
    intro x _
    rw [expFun_of_mem T i x.2, expFun_of_mem T j x.2]
  calc
    (∑ i ∈ Fintype.piFinset (fun _ : {p // p ∈ T} => Finset.range 3),
        ∑ j ∈ Fintype.piFinset (fun _ : {p // p ∈ T} => Finset.range 3),
          ∏ p ∈ T, f p (expFun T i p) (expFun T j p))
      = ∑ i ∈ Fintype.piFinset (fun _ : {p // p ∈ T} => Finset.range 3),
          ∑ j ∈ Fintype.piFinset (fun _ : {p // p ∈ T} => Finset.range 3),
            ∏ x : {p // p ∈ T}, f x.1 (i x) (j x) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        exact hconv i j
    _ = ∑ i ∈ Fintype.piFinset (fun _ : {p // p ∈ T} => Finset.range 3),
          ∏ x : {p // p ∈ T}, ∑ j ∈ Finset.range 3, f x.1 (i x) j := by
        apply Finset.sum_congr rfl
        intro i _
        exact (Finset.prod_univ_sum (fun _ : {p // p ∈ T} => Finset.range 3)
          (fun x j => f x.1 (i x) j)).symm
    _ = ∏ x : {p // p ∈ T}, ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, f x.1 i j :=
        (Finset.prod_univ_sum (fun _ : {p // p ∈ T} => Finset.range 3)
          (fun x i => ∑ j ∈ Finset.range 3, f x.1 i j)).symm
    _ = ∏ p ∈ T, ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, f p i j :=
        Finset.prod_coe_sort T (fun p => ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, f p i j)

#print axioms sum_pi_prod

/-- 核在指数向量上的双重和等于局部质量的乘积。 -/
theorem kern_sum_pi (h₁ h₂ : ℕ → ℝ) {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    (∑ i ∈ Fintype.piFinset (fun _ : {p // p ∈ T} => Finset.range 3),
      ∑ j ∈ Fintype.piFinset (fun _ : {p // p ∈ T} => Finset.range 3),
        kern h₁ h₂ (expVec T i) (expVec T j)) =
      ∏ p ∈ T, ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, localK p (h₁ p) (h₂ p) i j := by
  calc
    (∑ i ∈ Fintype.piFinset (fun _ : {p // p ∈ T} => Finset.range 3),
        ∑ j ∈ Fintype.piFinset (fun _ : {p // p ∈ T} => Finset.range 3),
          kern h₁ h₂ (expVec T i) (expVec T j))
      = ∑ i ∈ Fintype.piFinset (fun _ : {p // p ∈ T} => Finset.range 3),
          ∑ j ∈ Fintype.piFinset (fun _ : {p // p ∈ T} => Finset.range 3),
            ∏ p ∈ T, localK p (h₁ p) (h₂ p) (expFun T i p) (expFun T j p) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        exact kern_expVec h₁ h₂ hT i j
    _ = ∏ p ∈ T, ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, localK p (h₁ p) (h₂ p) i j :=
        sum_pi_prod T (fun p i j => localK p (h₁ p) (h₂ p) i j)

#print axioms kern_sum_pi

/-- 核的绝对值在指数向量上的双重和等于局部绝对质量的乘积。 -/
theorem kern_abs_sum_pi (h₁ h₂ : ℕ → ℝ) {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    (∑ i ∈ Fintype.piFinset (fun _ : {p // p ∈ T} => Finset.range 3),
      ∑ j ∈ Fintype.piFinset (fun _ : {p // p ∈ T} => Finset.range 3),
        |kern h₁ h₂ (expVec T i) (expVec T j)|) =
      ∏ p ∈ T, ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, |localK p (h₁ p) (h₂ p) i j| := by
  calc
    (∑ i ∈ Fintype.piFinset (fun _ : {p // p ∈ T} => Finset.range 3),
        ∑ j ∈ Fintype.piFinset (fun _ : {p // p ∈ T} => Finset.range 3),
          |kern h₁ h₂ (expVec T i) (expVec T j)|)
      = ∑ i ∈ Fintype.piFinset (fun _ : {p // p ∈ T} => Finset.range 3),
          ∑ j ∈ Fintype.piFinset (fun _ : {p // p ∈ T} => Finset.range 3),
            ∏ p ∈ T, |localK p (h₁ p) (h₂ p) (expFun T i p) (expFun T j p)| := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        exact abs_kern_expVec h₁ h₂ hT i j
    _ = ∏ p ∈ T, ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, |localK p (h₁ p) (h₂ p) i j| :=
        sum_pi_prod T (fun p i j => |localK p (h₁ p) (h₂ p) i j|)

#print axioms kern_abs_sum_pi

/-! ## 立方自由数的有限集 -/

/-- 支撑在 T 上的立方自由数的有限集。 -/
def cubeFreeOn (T : Finset ℕ) : Finset ℕ :=
  (Fintype.piFinset (fun _ : {p // p ∈ T} => Finset.range 3)).image (expVec T)

theorem expVec_injOn {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    Set.InjOn (expVec T) (Fintype.piFinset (fun _ : {p // p ∈ T} => Finset.range 3)) := by
  intro i _ j _ hij
  funext x
  have h1 : padicValNat x.1 (expVec T i) = i x := by
    rw [padicValNat_expVec hT i x.1 (hT x.1 x.2), expFun_of_mem T i x.2]
  have h2 : padicValNat x.1 (expVec T j) = j x := by
    rw [padicValNat_expVec hT j x.1 (hT x.1 x.2), expFun_of_mem T j x.2]
  rw [hij] at h1
  exact h1.symm.trans h2

#print axioms expVec_injOn

theorem cubeFreeOn_ne_zero {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) {a : ℕ}
    (ha : a ∈ cubeFreeOn T) : a ≠ 0 := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
  exact expVec_ne_zero hT i

#print axioms cubeFreeOn_ne_zero

/-- 算术基本定理：素因子上的赋值幂之积等于原数。 -/
theorem prod_pow_padicValNat_eq {a : ℕ} (ha : a ≠ 0) :
    (∏ p ∈ a.primeFactors, p ^ (padicValNat p a)) = a := by
  have h : (∏ p ∈ a.factorization.support, p ^ (a.factorization p)) = a :=
    Nat.prod_factorization_pow_eq_self ha
  rw [Nat.support_factorization] at h
  calc
    (∏ p ∈ a.primeFactors, p ^ (padicValNat p a))
        = ∏ p ∈ a.primeFactors, p ^ (a.factorization p) := by
          apply Finset.prod_congr rfl
          intro p hp
          rw [Nat.factorization_def a (Nat.prime_of_mem_primeFactors hp), ← Nat.padicValNat_def]
    _ = a := h

#print axioms prod_pow_padicValNat_eq

/-- 支撑在 T 上且赋值不超过 2 的数落在立方自由数的有限集里。 -/
theorem mem_cubeFreeOn {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) {a : ℕ} (ha0 : a ≠ 0)
    (hsupp : a.primeFactors ⊆ T) (hcube : ∀ p ∈ T, padicValNat p a ≤ 2) :
    a ∈ cubeFreeOn T := by
  unfold cubeFreeOn
  rw [Finset.mem_image]
  refine ⟨fun p => padicValNat p.1 a, ?_, ?_⟩
  · rw [Fintype.mem_piFinset]
    intro p
    rw [Finset.mem_range]
    have := hcube p.1 p.2
    omega
  · rw [expVec]
    calc
      (∏ p ∈ T, p ^ (expFun T (fun p => padicValNat p.1 a) p))
          = ∏ p ∈ T, p ^ (padicValNat p a) := by
            apply Finset.prod_congr rfl
            intro p hp
            rw [expFun_of_mem T _ hp]
      _ = ∏ p ∈ a.primeFactors, p ^ (padicValNat p a) := by
            refine (Finset.prod_subset hsupp ?_).symm
            intro p hpT hpnot
            have hndvd : ¬ p ∣ a := fun h =>
              hpnot ((Nat.mem_primeFactors_of_ne_zero ha0).mpr ⟨hT p hpT, h⟩)
            rw [padicValNat_eq_zero_of_not_dvd (hT p hpT) hndvd, pow_zero]
      _ = a := prod_pow_padicValNat_eq ha0

#print axioms mem_cubeFreeOn

/-- 立方自由数有限集上的双重和换成指数向量上的双重和。 -/
theorem sum_cubeFreeOn {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) (g : ℕ → ℕ → ℝ) :
    (∑ a ∈ cubeFreeOn T, ∑ b ∈ cubeFreeOn T, g a b) =
      ∑ i ∈ Fintype.piFinset (fun _ : {p // p ∈ T} => Finset.range 3),
        ∑ j ∈ Fintype.piFinset (fun _ : {p // p ∈ T} => Finset.range 3), g (expVec T i) (expVec T j) := by
  unfold cubeFreeOn
  rw [Finset.sum_image (expVec_injOn hT)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_image (expVec_injOn hT)]

#print axioms sum_cubeFreeOn

/-- 有限素数集上的核求和等于局部质量的乘积。 -/
theorem kern_sum_cubeFreeOn (h₁ h₂ : ℕ → ℝ) {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    (∑ a ∈ cubeFreeOn T, ∑ b ∈ cubeFreeOn T, kern h₁ h₂ a b) =
      ∏ p ∈ T, ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, localK p (h₁ p) (h₂ p) i j := by
  rw [sum_cubeFreeOn hT, kern_sum_pi h₁ h₂ hT]

#print axioms kern_sum_cubeFreeOn

/-- 有限素数集上核的绝对值求和等于局部绝对质量的乘积。 -/
theorem kern_abs_sum_cubeFreeOn (h₁ h₂ : ℕ → ℝ) {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    (∑ a ∈ cubeFreeOn T, ∑ b ∈ cubeFreeOn T, |kern h₁ h₂ a b|) =
      ∏ p ∈ T, ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, |localK p (h₁ p) (h₂ p) i j| := by
  rw [sum_cubeFreeOn hT, kern_abs_sum_pi h₁ h₂ hT]

#print axioms kern_abs_sum_cubeFreeOn

/-! ## 正整数对上的有限集 -/

/-- 非零自然数对应的正整数。 -/
def toPos (a : ℕ) : ℕ+ := if h : a ≠ 0 then ⟨a, Nat.pos_of_ne_zero h⟩ else ⟨1, Nat.one_pos⟩

theorem toPos_val {a : ℕ} (ha : a ≠ 0) : (toPos a).val = a := by
  simp [toPos, ha]

#print axioms toPos_val

theorem toPos_of_ne_zero {a : ℕ} (ha : a ≠ 0) : toPos a = ⟨a, Nat.pos_of_ne_zero ha⟩ := by
  apply Subtype.ext
  exact toPos_val ha

#print axioms toPos_of_ne_zero

/-- 支撑在 T 上的立方自由正整数的有限集。 -/
def posOn (T : Finset ℕ) : Finset ℕ+ := (cubeFreeOn T).image toPos

theorem toPos_injOn {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    Set.InjOn toPos (cubeFreeOn T) := by
  intro a ha b hb hab
  have h : (toPos a).val = (toPos b).val := congrArg (fun x => x.val) hab
  rwa [toPos_val (cubeFreeOn_ne_zero hT ha), toPos_val (cubeFreeOn_ne_zero hT hb)] at h

#print axioms toPos_injOn

/-- 支撑在 T 上的立方自由正整数对的有限集。 -/
def pairSet (T : Finset ℕ) : Finset (ℕ+ × ℕ+) := posOn T ×ˢ posOn T

theorem sum_pairSet {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) (f : ℕ+ × ℕ+ → ℝ) :
    (∑ d ∈ pairSet T, f d) = ∑ a ∈ cubeFreeOn T, ∑ b ∈ cubeFreeOn T, f (toPos a, toPos b) := by
  unfold pairSet posOn
  rw [Finset.sum_product, Finset.sum_image (toPos_injOn hT)]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_image (toPos_injOn hT)]

#print axioms sum_pairSet

/-- 有限素数集上正整数对的核绝对值求和等于局部绝对质量的乘积。 -/
theorem kern_abs_sum_pairSet (h₁ h₂ : ℕ → ℝ) {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    (∑ d ∈ pairSet T, |kern h₁ h₂ d.1 d.2|) =
      ∏ p ∈ T, ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, |localK p (h₁ p) (h₂ p) i j| := by
  rw [sum_pairSet hT]
  calc
    (∑ a ∈ cubeFreeOn T, ∑ b ∈ cubeFreeOn T, |kern h₁ h₂ (toPos a).val (toPos b).val|)
        = ∑ a ∈ cubeFreeOn T, ∑ b ∈ cubeFreeOn T, |kern h₁ h₂ a b| := by
          apply Finset.sum_congr rfl
          intro a ha
          apply Finset.sum_congr rfl
          intro b hb
          rw [toPos_val (cubeFreeOn_ne_zero hT ha), toPos_val (cubeFreeOn_ne_zero hT hb)]
    _ = ∏ p ∈ T, ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, |localK p (h₁ p) (h₂ p) i j| :=
          kern_abs_sum_cubeFreeOn h₁ h₂ hT

#print axioms kern_abs_sum_pairSet

/-- 有限素数集上正整数对的核求和等于局部质量的乘积。 -/
theorem kern_sum_pairSet (h₁ h₂ : ℕ → ℝ) {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    (∑ d ∈ pairSet T, kern h₁ h₂ d.1 d.2) =
      ∏ p ∈ T, ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, localK p (h₁ p) (h₂ p) i j := by
  rw [sum_pairSet hT]
  calc
    (∑ a ∈ cubeFreeOn T, ∑ b ∈ cubeFreeOn T, kern h₁ h₂ (toPos a).val (toPos b).val)
        = ∑ a ∈ cubeFreeOn T, ∑ b ∈ cubeFreeOn T, kern h₁ h₂ a b := by
          apply Finset.sum_congr rfl
          intro a ha
          apply Finset.sum_congr rfl
          intro b hb
          rw [toPos_val (cubeFreeOn_ne_zero hT ha), toPos_val (cubeFreeOn_ne_zero hT hb)]
    _ = ∏ p ∈ T, ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, localK p (h₁ p) (h₂ p) i j :=
          kern_sum_cubeFreeOn h₁ h₂ hT

#print axioms kern_sum_pairSet

/-! ## 核非零时两个坐标都是立方自由数 -/

theorem kern_ne_zero_imp_cube {h₁ h₂ : ℕ → ℝ} {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime)
    {a b : ℕ} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hsuppa : a.primeFactors ⊆ T) (hsuppb : b.primeFactors ⊆ T)
    (hne : kern h₁ h₂ a b ≠ 0) :
    a ∈ cubeFreeOn T ∧ b ∈ cubeFreeOn T := by
  have hab0 : a * b ≠ 0 := mul_ne_zero ha0 hb0
  have hval : ∀ p ∈ T, padicValNat p a ≤ 2 ∧ padicValNat p b ≤ 2 := by
    intro p hp
    by_cases hmem : p ∈ (a * b).primeFactors
    · have hfac : localK p (h₁ p) (h₂ p) (padicValNat p a) (padicValNat p b) ≠ 0 := by
        intro hz
        apply hne
        unfold kern
        exact Finset.prod_eq_zero hmem hz
      have hnot : ¬ (3 ≤ padicValNat p a ∨ 3 ≤ padicValNat p b) := by
        intro h
        exact hfac (localK_eq_zero_of_ge p (h₁ p) (h₂ p) h)
      omega
    · have hndvd : ¬ p ∣ a * b := fun h =>
        hmem ((Nat.mem_primeFactors_of_ne_zero hab0).mpr ⟨hT p hp, h⟩)
      have hna : ¬ p ∣ a := fun h => hndvd (dvd_mul_of_dvd_left h b)
      have hnb : ¬ p ∣ b := fun h => hndvd (dvd_mul_of_dvd_right h a)
      rw [padicValNat_eq_zero_of_not_dvd (hT p hp) hna, padicValNat_eq_zero_of_not_dvd (hT p hp) hnb]
      omega
  exact ⟨mem_cubeFreeOn hT ha0 hsuppa (fun p hp => (hval p hp).1),
    mem_cubeFreeOn hT hb0 hsuppb (fun p hp => (hval p hp).2)⟩

#print axioms kern_ne_zero_imp_cube

/-! ## 绝对可和性 -/

/-- 一加非负数之积不超过指数和。 -/
theorem prod_le_exp_sum {T : Finset ℕ} (g : ℕ → ℝ) (hg : ∀ p ∈ T, 0 ≤ g p) :
    (∏ p ∈ T, (1 + g p)) ≤ Real.exp (∑ p ∈ T, g p) := by
  induction T using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hga : 0 ≤ g a := hg a (Finset.mem_insert_self a s)
    have hgs : ∀ p ∈ s, 0 ≤ g p := fun p hp => hg p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Real.exp_add]
    have h1 : 1 + g a ≤ Real.exp (g a) := by linarith [Real.add_one_le_exp (g a)]
    have h2 : (∏ p ∈ s, (1 + g p)) ≤ Real.exp (∑ p ∈ s, g p) := ih hgs
    have h3 : 0 ≤ ∏ p ∈ s, (1 + g p) := Finset.prod_nonneg fun p hp => by linarith [hgs p hp]
    exact mul_le_mul h1 h2 h3 (Real.exp_nonneg _)

#print axioms prod_le_exp_sum

/-- 局部绝对质量可和时，全局核绝对可和。 -/
theorem kern_summable (h₁ h₂ : ℕ → ℝ)
    (hS : Summable (fun p : {p : ℕ // p.Prime} => localAbs p.val (h₁ p.val) (h₂ p.val) - 1)) :
    Summable (fun d : ℕ+ × ℕ+ => |kern h₁ h₂ d.1 d.2|) := by
  apply summable_of_sum_le (fun d => abs_nonneg _)
  intro u
  set T := u.biUnion (fun d => ((d.1 : ℕ) * (d.2 : ℕ)).primeFactors)
  have hT : ∀ p ∈ T, p.Prime := by
    intro p hp
    obtain ⟨d, _, hpd⟩ := Finset.mem_biUnion.mp hp
    have hd0 : (d.1 : ℕ) * (d.2 : ℕ) ≠ 0 :=
      mul_ne_zero (Nat.ne_of_gt d.1.property) (Nat.ne_of_gt d.2.property)
    exact ((Nat.mem_primeFactors_of_ne_zero hd0).mp hpd).1
  have hsupp : ∀ d ∈ u, ((d.1 : ℕ)).primeFactors ⊆ T ∧ ((d.2 : ℕ)).primeFactors ⊆ T := by
    intro d hd
    have hsub : ((d.1 : ℕ) * (d.2 : ℕ)).primeFactors ⊆ T :=
      Finset.subset_biUnion_of_mem (fun d : ℕ+ × ℕ+ => ((d.1 : ℕ) * (d.2 : ℕ)).primeFactors) hd
    constructor
    · intro p hp
      apply hsub
      have hp' := (Nat.mem_primeFactors_of_ne_zero (Nat.ne_of_gt d.1.property)).mp hp
      exact (Nat.mem_primeFactors_of_ne_zero
        (mul_ne_zero (Nat.ne_of_gt d.1.property) (Nat.ne_of_gt d.2.property))).mpr
        ⟨hp'.1, dvd_mul_of_dvd_left hp'.2 _⟩
    · intro p hp
      apply hsub
      have hp' := (Nat.mem_primeFactors_of_ne_zero (Nat.ne_of_gt d.2.property)).mp hp
      exact (Nat.mem_primeFactors_of_ne_zero
        (mul_ne_zero (Nat.ne_of_gt d.1.property) (Nat.ne_of_gt d.2.property))).mpr
        ⟨hp'.1, dvd_mul_of_dvd_right hp'.2 _⟩
  have hmain : (∑ d ∈ u, |kern h₁ h₂ d.1 d.2|) ≤ ∑ d ∈ pairSet T, |kern h₁ h₂ d.1 d.2| := by
    have hcongr : (∑ d ∈ u, |kern h₁ h₂ d.1 d.2|) =
        ∑ d ∈ u, (if d ∈ pairSet T then |kern h₁ h₂ d.1 d.2| else 0) := by
      apply Finset.sum_congr rfl
      intro d hd
      by_cases hk : kern h₁ h₂ (d.1 : ℕ) (d.2 : ℕ) = 0
      · simp [hk]
      · obtain ⟨ha, hb⟩ := kern_ne_zero_imp_cube hT (Nat.ne_of_gt d.1.property)
          (Nat.ne_of_gt d.2.property) (hsupp d hd).1 (hsupp d hd).2 hk
        have hmem : d ∈ pairSet T := by
          unfold pairSet posOn
          rw [Finset.mem_product, Finset.mem_image, Finset.mem_image]
          refine ⟨⟨(d.1 : ℕ), ha, ?_⟩, ⟨(d.2 : ℕ), hb, ?_⟩⟩
          · apply Subtype.ext
            exact toPos_val (Nat.ne_of_gt d.1.property)
          · apply Subtype.ext
            exact toPos_val (Nat.ne_of_gt d.2.property)
        simp [hmem]
    rw [hcongr, ← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro d hd
      exact (Finset.mem_filter.mp hd).2
    · intro d _ _
      exact abs_nonneg _
  have hfin : (∑ d ∈ pairSet T, |kern h₁ h₂ d.1 d.2|) = ∏ p ∈ T, localAbs p (h₁ p) (h₂ p) := by
    rw [kern_abs_sum_pairSet h₁ h₂ hT]
    apply Finset.prod_congr rfl
    intro p _
    exact (localAbs_eq_finset p (h₁ p) (h₂ p)).symm
  have hexp : (∏ p ∈ T, localAbs p (h₁ p) (h₂ p)) ≤
      Real.exp (∑' p : {p : ℕ // p.Prime}, (localAbs p.val (h₁ p.val) (h₂ p.val) - 1)) := by
    calc
      (∏ p ∈ T, localAbs p (h₁ p) (h₂ p))
          = ∏ p ∈ T, (1 + (localAbs p (h₁ p) (h₂ p) - 1)) := by
            apply Finset.prod_congr rfl
            intro p _
            ring
      _ ≤ Real.exp (∑ p ∈ T, (localAbs p (h₁ p) (h₂ p) - 1)) :=
            prod_le_exp_sum (fun p => localAbs p (h₁ p) (h₂ p) - 1)
              (fun p _ => sub_nonneg.mpr (localAbs_one_le p (h₁ p) (h₂ p)))
      _ ≤ Real.exp (∑' p : {p : ℕ // p.Prime}, (localAbs p.val (h₁ p.val) (h₂ p.val) - 1)) := by
            apply Real.exp_le_exp.mpr
            have hinj : Set.InjOn (fun x : {p // p ∈ T} =>
                (⟨x.1, hT x.1 x.2⟩ : {p : ℕ // p.Prime})) T.attach := by
              intro x _ y _ hxy
              exact Subtype.ext (congrArg (fun z : {p : ℕ // p.Prime} => z.val) hxy)
            have hsum : (∑ q ∈ T.attach.image (fun x => (⟨x.1, hT x.1 x.2⟩ : {p : ℕ // p.Prime})),
                (localAbs q.val (h₁ q.val) (h₂ q.val) - 1)) =
                ∑ p ∈ T, (localAbs p (h₁ p) (h₂ p) - 1) := by
              calc
                (∑ q ∈ T.attach.image (fun x => (⟨x.1, hT x.1 x.2⟩ : {p : ℕ // p.Prime})),
                    (localAbs q.val (h₁ q.val) (h₂ q.val) - 1))
                    = ∑ x ∈ T.attach, (localAbs x.1 (h₁ x.1) (h₂ x.1) - 1) := Finset.sum_image hinj
                _ = ∑ p ∈ T, (localAbs p (h₁ p) (h₂ p) - 1) :=
                    Finset.sum_attach T (fun p => localAbs p (h₁ p) (h₂ p) - 1)
            rw [← hsum]
            exact hS.sum_le_tsum _ (fun q _ =>
              sub_nonneg.mpr (localAbs_one_le q.val (h₁ q.val) (h₂ q.val)))
  calc
    (∑ d ∈ u, |kern h₁ h₂ d.1 d.2|) ≤ ∑ d ∈ pairSet T, |kern h₁ h₂ d.1 d.2| := hmain
    _ = ∏ p ∈ T, localAbs p (h₁ p) (h₂ p) := hfin
    _ ≤ Real.exp (∑' p : {p : ℕ // p.Prime}, (localAbs p.val (h₁ p.val) (h₂ p.val) - 1)) := hexp

#print axioms kern_summable

/-! ## Selberg 标签的实例化 -/

/-- Selberg 标签的局部绝对质量在每个素数处都不超过 1 + 25/p^2。 -/
theorem localAbs_sel_le_all (p : {p : ℕ // p.Prime}) :
    localAbs p.val (hSel1 p.val) (hSel2 p.val) ≤ 1 + 25 / (p.val : ℝ) ^ 2 := by
  by_cases hp : p.val = 2
  · rw [hp]
    have ha : hSel1 2 = 0 := by simp [hSel1]
    have hb : hSel2 2 = 1 := by simp [hSel2]
    rw [ha, hb]
    norm_num [localAbs, localK]
  · have hp2 : 2 < p.val := by
      have := p.property.two_le
      omega
    exact localAbs_sel_le p.val hp2

#print axioms localAbs_sel_le_all

/-- Selberg 标签的局部绝对质量减一可和。 -/
theorem summable_sel_defect :
    Summable (fun p : {p : ℕ // p.Prime} => localAbs p.val (hSel1 p.val) (hSel2 p.val) - 1) := by
  have hs : Summable (fun p : {p : ℕ // p.Prime} => 25 * (1 / (p.val : ℝ) ^ 2)) := by
    have h1 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
    have hinj : Function.Injective (fun p : {p : ℕ // p.Prime} => p.val) := Subtype.val_injective
    exact (h1.comp_injective hinj).mul_left 25
  exact Summable.of_nonneg_of_le
    (fun p => sub_nonneg.mpr (localAbs_one_le p.val (hSel1 p.val) (hSel2 p.val)))
    (fun p => by
      have h := localAbs_sel_le_all p
      have h' : (1 + 25 / (p.val : ℝ) ^ 2) - 1 = 25 * (1 / (p.val : ℝ) ^ 2) := by ring
      linarith) hs

#print axioms summable_sel_defect

/-- Selberg 标签的全局核绝对可和。 -/
theorem selberg_kern_summable :
    Summable (fun d : ℕ+ × ℕ+ => |kern hSel1 hSel2 d.1 d.2|) :=
  kern_summable hSel1 hSel2 summable_sel_defect

#print axioms selberg_kern_summable

/-! ## 总质量 -/

/-- 素数子类型上的对集：支撑在 T 的素数上的立方自由正整数对。 -/
def pairSetP (T : Finset {p : ℕ // p.Prime}) : Finset (ℕ+ × ℕ+) :=
  pairSet (T.image Subtype.val)

/-- 素数子类型上的有限和等于局部质量的乘积。 -/
theorem kern_sum_pairSetP (h₁ h₂ : ℕ → ℝ) (T : Finset {p : ℕ // p.Prime}) :
    (∑ d ∈ pairSetP T, kern h₁ h₂ d.1 d.2) =
      ∏ q ∈ T, ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3,
        localK q.val (h₁ q.val) (h₂ q.val) i j := by
  unfold pairSetP
  have hT : ∀ p ∈ T.image Subtype.val, p.Prime := by
    intro p hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
    exact q.property
  rw [kern_sum_pairSet h₁ h₂ hT]
  exact Finset.prod_image (fun x _ y _ hxy => Subtype.ext hxy)

#print axioms kern_sum_pairSetP

/-- 局部质量可乘时，全局核的总质量等于局部质量的无穷积。 -/
theorem kern_tsum_eq_tprod (h₁ h₂ : ℕ → ℝ)
    (hS : Summable (fun p : {p : ℕ // p.Prime} => localAbs p.val (h₁ p.val) (h₂ p.val) - 1))
    (hM : Multipliable (fun p : {p : ℕ // p.Prime} =>
      localMass p.val (h₁ p.val) (h₂ p.val))) :
    (∑' d : ℕ+ × ℕ+, kern h₁ h₂ d.1 d.2) =
      ∏' p : {p : ℕ // p.Prime}, localMass p.val (h₁ p.val) (h₂ p.val) := by
  let M : {p : ℕ // p.Prime} → ℝ := fun q => localMass q.val (h₁ q.val) (h₂ q.val)
  have hM' : Multipliable M := hM
  have hsum : Summable (fun d : ℕ+ × ℕ+ => |kern h₁ h₂ d.1 d.2|) := kern_summable h₁ h₂ hS
  have habs : Tendsto (fun u : Finset (ℕ+ × ℕ+) => ∑ d ∈ u, |kern h₁ h₂ d.1 d.2|)
      atTop (𝓝 (∑' d : ℕ+ × ℕ+, |kern h₁ h₂ d.1 d.2|)) := hsum.hasSum
  have hprod : Tendsto (fun T : Finset {p : ℕ // p.Prime} => ∏ q ∈ T, M q)
      atTop (𝓝 (∏' q, M q)) := hM'.hasProd
  have hmain : HasSum (fun d : ℕ+ × ℕ+ => kern h₁ h₂ d.1 d.2) (∏' q, M q) := by
    show Tendsto (fun u : Finset (ℕ+ × ℕ+) => ∑ d ∈ u, kern h₁ h₂ d.1 d.2) atTop (𝓝 (∏' q, M q))
    rw [Metric.tendsto_atTop] at habs hprod ⊢
    intro ε hε
    obtain ⟨u1, hu1⟩ := habs (ε / 2) (half_pos hε)
    obtain ⟨T1, hT1⟩ := hprod (ε / 2) (half_pos hε)
    refine ⟨u1, fun u hu => ?_⟩
    set S : Finset ℕ := u.biUnion (fun d => ((d.1 : ℕ) * (d.2 : ℕ)).primeFactors)
    have hS : ∀ p ∈ S, p.Prime := by
      intro p hp
      obtain ⟨d, _, hpd⟩ := Finset.mem_biUnion.mp hp
      have hd0 : (d.1 : ℕ) * (d.2 : ℕ) ≠ 0 :=
        mul_ne_zero (Nat.ne_of_gt d.1.property) (Nat.ne_of_gt d.2.property)
      exact ((Nat.mem_primeFactors_of_ne_zero hd0).mp hpd).1
    set T : Finset {p : ℕ // p.Prime} :=
      T1 ∪ S.attach.image (fun x => (⟨x.1, hS x.1 x.2⟩ : {p : ℕ // p.Prime}))
    have hT1' : T1 ⊆ T := Finset.subset_union_left
    have hSsub : S ⊆ T.image Subtype.val := by
      intro p hp
      rw [Finset.mem_image]
      refine ⟨⟨p, hS p hp⟩, ?_, rfl⟩
      rw [Finset.mem_union]
      right
      rw [Finset.mem_image]
      exact ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩
    have hT' : ∀ p ∈ T.image Subtype.val, p.Prime := by
      intro p hp
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
      exact q.property
    have hsupp : ∀ d ∈ u, ((d.1 : ℕ) * (d.2 : ℕ)).primeFactors ⊆ T.image Subtype.val := by
      intro d hd
      have hsub : ((d.1 : ℕ) * (d.2 : ℕ)).primeFactors ⊆ S :=
        Finset.subset_biUnion_of_mem
          (fun d : ℕ+ × ℕ+ => ((d.1 : ℕ) * (d.2 : ℕ)).primeFactors) hd
      exact hsub.trans hSsub
    have hmem : ∀ d ∈ u, kern h₁ h₂ (d.1 : ℕ) (d.2 : ℕ) ≠ 0 →
        d ∈ pairSet (T.image Subtype.val) := by
      intro d hd hk
      have h0a : (d.1 : ℕ) ≠ 0 := Nat.ne_of_gt d.1.property
      have h0b : (d.2 : ℕ) ≠ 0 := Nat.ne_of_gt d.2.property
      have hsa : ((d.1 : ℕ)).primeFactors ⊆ T.image Subtype.val := by
        intro p hp
        apply hsupp d hd
        have hp' := (Nat.mem_primeFactors_of_ne_zero h0a).mp hp
        exact (Nat.mem_primeFactors_of_ne_zero (mul_ne_zero h0a h0b)).mpr
          ⟨hp'.1, dvd_mul_of_dvd_left hp'.2 _⟩
      have hsb : ((d.2 : ℕ)).primeFactors ⊆ T.image Subtype.val := by
        intro p hp
        apply hsupp d hd
        have hp' := (Nat.mem_primeFactors_of_ne_zero h0b).mp hp
        exact (Nat.mem_primeFactors_of_ne_zero (mul_ne_zero h0a h0b)).mpr
          ⟨hp'.1, dvd_mul_of_dvd_right hp'.2 _⟩
      obtain ⟨ha, hb⟩ := kern_ne_zero_imp_cube hT' h0a h0b hsa hsb hk
      unfold pairSet posOn
      rw [Finset.mem_product, Finset.mem_image, Finset.mem_image]
      refine ⟨⟨(d.1 : ℕ), ha, ?_⟩, ⟨(d.2 : ℕ), hb, ?_⟩⟩
      · apply Subtype.ext
        exact toPos_val h0a
      · apply Subtype.ext
        exact toPos_val h0b
    set A : Finset (ℕ+ × ℕ+) := pairSet (T.image Subtype.val)
    have hF : (∑ d ∈ A, kern h₁ h₂ d.1 d.2) = ∏ q ∈ T, M q := by
      rw [kern_sum_pairSet h₁ h₂ hT']
      exact Finset.prod_image (fun x _ y _ hxy => Subtype.ext hxy)
    have hu_eq : (∑ d ∈ u, kern h₁ h₂ d.1 d.2) = ∑ d ∈ u ∩ A, kern h₁ h₂ d.1 d.2 := by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro d hd hnot
      have hk : kern h₁ h₂ (d.1 : ℕ) (d.2 : ℕ) = 0 := by
        by_contra hne
        exact hnot (Finset.mem_inter.mpr ⟨hd, hmem d hd hne⟩)
      exact hk
    have hA_eq : (∑ d ∈ A, kern h₁ h₂ d.1 d.2) =
        (∑ d ∈ u ∩ A, kern h₁ h₂ d.1 d.2) + ∑ d ∈ A \ u, kern h₁ h₂ d.1 d.2 := by
      have h := Finset.sum_sdiff (Finset.inter_subset_right : u ∩ A ⊆ A)
        (f := fun d : ℕ+ × ℕ+ => kern h₁ h₂ d.1 d.2)
      have hset : A \ (u ∩ A) = A \ u := by
        ext d
        simp
      rw [hset] at h
      linarith
    have hdiff : (∑ d ∈ u, kern h₁ h₂ d.1 d.2) - (∑ d ∈ A, kern h₁ h₂ d.1 d.2) =
        - ∑ d ∈ A \ u, kern h₁ h₂ d.1 d.2 := by
      linarith [hu_eq, hA_eq]
    have htail : |∑ d ∈ A \ u, kern h₁ h₂ d.1 d.2| < ε / 2 := by
      have hdisj : Disjoint u1 (A \ u) := by
        rw [Finset.disjoint_left]
        intro d hd1 hd2
        exact (Finset.mem_sdiff.mp hd2).2 (hu hd1)
      have hle := hsum.sum_le_tsum (u1 ∪ (A \ u)) (fun d _ => abs_nonneg _)
      rw [Finset.sum_union hdisj] at hle
      have hdist := hu1 u1 (Finset.Subset.refl u1)
      rw [Real.dist_eq] at hdist
      have hlt : (∑' d : ℕ+ × ℕ+, |kern h₁ h₂ d.1 d.2|) -
          ∑ d ∈ u1, |kern h₁ h₂ d.1 d.2| < ε / 2 := by
        have := (abs_lt.mp hdist).1
        linarith
      calc
        |∑ d ∈ A \ u, kern h₁ h₂ d.1 d.2|
            ≤ ∑ d ∈ A \ u, |kern h₁ h₂ d.1 d.2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ (∑' d : ℕ+ × ℕ+, |kern h₁ h₂ d.1 d.2|) - ∑ d ∈ u1, |kern h₁ h₂ d.1 d.2| := by
            linarith
        _ < ε / 2 := hlt
    have hdist1 : dist (∑ d ∈ u, kern h₁ h₂ d.1 d.2) (∏ q ∈ T, M q) < ε / 2 := by
      rw [Real.dist_eq, ← hF, hdiff, abs_neg]
      exact htail
    have hdist2 : dist (∏ q ∈ T, M q) (∏' q, M q) < ε / 2 := hT1 T hT1'
    calc
      dist (∑ d ∈ u, kern h₁ h₂ d.1 d.2) (∏' q, M q)
          ≤ dist (∑ d ∈ u, kern h₁ h₂ d.1 d.2) (∏ q ∈ T, M q) +
              dist (∏ q ∈ T, M q) (∏' q, M q) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hdist1 hdist2
      _ = ε := add_halves ε
  exact hmain.tsum_eq

#print axioms kern_tsum_eq_tprod

/-! ## Selberg 标签的总质量 -/

/-- 有限和减去其中一项的绝对值不超过绝对值和减去该项的绝对值。 -/
theorem abs_sum_sub_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ) (i₀ : ι)
    (hi : i₀ ∈ s) :
    |(∑ i ∈ s, f i) - f i₀| ≤ (∑ i ∈ s, |f i|) - |f i₀| := by
  have h1 : (∑ i ∈ s, f i) = f i₀ + ∑ i ∈ s.erase i₀, f i :=
    (Finset.add_sum_erase s f hi).symm
  have h2 : (∑ i ∈ s, |f i|) = |f i₀| + ∑ i ∈ s.erase i₀, |f i| :=
    (Finset.add_sum_erase s (fun i => |f i|) hi).symm
  rw [h1, h2]
  have hl : |f i₀ + ∑ i ∈ s.erase i₀, f i - f i₀| = |∑ i ∈ s.erase i₀, f i| := by ring_nf
  have hr : |f i₀| + ∑ i ∈ s.erase i₀, |f i| - |f i₀| = ∑ i ∈ s.erase i₀, |f i| := by ring
  rw [hl, hr]
  exact Finset.abs_sum_le_sum_abs _ _

#print axioms abs_sum_sub_le

/-- 局部质量减一的绝对值不超过局部绝对质量减一。 -/
theorem abs_localMass_sub_one_le (p : ℕ) (a b : ℝ) :
    |localMass p a b - 1| ≤ localAbs p a b - 1 := by
  have hconv : (∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, localK p a b i j) =
      ∑ x ∈ Finset.range 3 ×ˢ Finset.range 3, localK p a b x.1 x.2 :=
    (Finset.sum_product (Finset.range 3) (Finset.range 3)
      (fun x : ℕ × ℕ => localK p a b x.1 x.2)).symm
  have hconv2 : (∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, |localK p a b i j|) =
      ∑ x ∈ Finset.range 3 ×ˢ Finset.range 3, |localK p a b x.1 x.2| :=
    (Finset.sum_product (Finset.range 3) (Finset.range 3)
      (fun x : ℕ × ℕ => |localK p a b x.1 x.2|)).symm
  rw [localMass, localAbs_eq_finset, hconv, hconv2]
  have h := abs_sum_sub_le (Finset.range 3 ×ˢ Finset.range 3)
    (fun x : ℕ × ℕ => localK p a b x.1 x.2) (0, 0)
    (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide), Finset.mem_range.mpr (by decide)⟩)
  have h00 : localK p a b (0, 0).1 (0, 0).2 = 1 := rfl
  simpa [h00] using h

#print axioms abs_localMass_sub_one_le

/-- Selberg 标签的局部质量减一可和。 -/
theorem summable_sel_mass_sub_one :
    Summable (fun p : {p : ℕ // p.Prime} => localMass p.val (hSel1 p.val) (hSel2 p.val) - 1) := by
  refine Summable.of_norm_bounded summable_sel_defect (fun p => ?_)
  rw [Real.norm_eq_abs]
  exact abs_localMass_sub_one_le p.val (hSel1 p.val) (hSel2 p.val)

#print axioms summable_sel_mass_sub_one

/-- Selberg 标签的局部质量可乘。 -/
theorem selberg_mass_multipliable :
    Multipliable (fun p : {p : ℕ // p.Prime} => localMass p.val (hSel1 p.val) (hSel2 p.val)) := by
  have h := Real.multipliable_one_add_of_summable summable_sel_mass_sub_one
  simpa only [add_sub_cancel] using h

#print axioms selberg_mass_multipliable

/-- Selberg 标签的核总质量等于局部质量的无穷积。 -/
theorem selberg_kern_mass :
    (∑' d : ℕ+ × ℕ+, kern hSel1 hSel2 d.1 d.2) =
      ∏' p : {p : ℕ // p.Prime}, localMass p.val (hSel1 p.val) (hSel2 p.val) :=
  kern_tsum_eq_tprod hSel1 hSel2 summable_sel_defect selberg_mass_multipliable

#print axioms selberg_kern_mass

/-- Selberg 标签的局部质量就是局部因子在 x = y = 1 处的值。 -/
theorem selberg_localMass_eq (p : ℕ) :
    localMass p (hSel1 p) (hSel2 p) =
      (1 - 1 / (p : ℝ)) ^ 2 * (1 + hSel1 p + hSel2 p) :=
  localK_mass p (hSel1 p) (hSel2 p)

#print axioms selberg_localMass_eq

/-- 有限个奇素数上，Selberg 核的总质量就是 twin 乘积因子的乘积。 -/
theorem selberg_kern_mass_finite {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime)
    (hT2 : ∀ p ∈ T, 2 < p) :
    (∑ d ∈ pairSet T, kern hSel1 hSel2 d.1 d.2) =
      ∏ p ∈ T, 1 / (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
  rw [kern_sum_pairSet hSel1 hSel2 hT]
  apply Finset.prod_congr rfl
  intro p hp
  rw [← localMass, localMass_sel_twin p (hT2 p hp)]

#print axioms selberg_kern_mass_finite

end
end MidpointDebit
