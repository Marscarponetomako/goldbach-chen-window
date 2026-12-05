import MidpointDebit
import MidpointTheta
import WorkbenchSelberg

/-!
# Error budget for a Selberg upper bound on the fixed marked progression
Copyright 2026 Yanhao Huang and Contributors from the Goldbach Open Conjecture.
SPDX-License-Identifier: MIT
-/

namespace MidpointDebit
open Finset MidpointRows MidpointWindow
open MidpointWorkbench.OAI.Problem337.SelbergOptimal
open scoped Classical
noncomputable section

def rho (N r : ℕ) : ℝ := (theta - exponent N r - 3*((c-exponent N r)*z))/2

def radius (B : ℝ) (N r : ℕ) : ℕ := ⌊(N:ℝ)^(rho N r)/(Real.log N)^(B+5)⌋₊

/-- The product bound uses three distinct actual marks and the outer prime.
The exponent identity keeps the full length h/(dq) for their progression. -/
theorem product_scale {N r : ℕ} {T : Finset ℕ} (hN : 2 ≤ N) (hr : 0 < r)
    (hT : T ∈ (markRange N r).powersetCard 3) :
    ((r*T.prod id:ℕ):ℝ) * ((N:ℝ)^(rho N r))^2 ≤ (N:ℝ)^theta := by
  have hN' : (1:ℝ) < N := by exact_mod_cast hN
  have hn : (0:ℝ) < N := by linarith
  have hre : (N:ℝ)^(exponent N r) = r := by
    rw [Real.rpow_def_of_pos hn,exponent,
      show Real.log N * (Real.log r / Real.log N) = Real.log r by field_simp [(Real.log_pos hN').ne'],
      Real.exp_log (by exact_mod_cast hr)]
  obtain ⟨ht,hcard⟩ := mem_powersetCard.mp hT
  have hp : (∏ t ∈ T, (t:ℝ)) ≤ (wCut N r)^3 := by
    calc
      _ ≤ ∏ _t ∈ T, wCut N r := Finset.prod_le_prod₀ (fun _ _ => by positivity)
        (fun t h => (mem_filter.mp (ht h)).2.2.2.le)
      _ = _ := by simp [hcard]
  rw [Nat.cast_mul,Nat.cast_prod]
  calc
    _ ≤ ((r:ℝ)*(wCut N r)^3)*((N:ℝ)^rho N r)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) (sq_nonneg _)
    _ = (N:ℝ)^theta := by
      unfold wCut
      rw [← hre, ← Real.rpow_mul_natCast hn.le, ← Real.rpow_mul_natCast hn.le,
        ← Real.rpow_add hn, ← Real.rpow_add hn]
      congr 1
      unfold rho
      push_cast
      ring

/-- At the paper's radius the optimal Selberg remainder loses at most
h/(dq log³ N), uniformly in the marked primes and auxiliary q. -/
theorem selberg_error_scale {B : ℝ} (hB : 0 ≤ B) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ q r : ℕ, (q:ℝ) ≤ (Real.log N)^B →
      0 < q → 0 < r → modified N r → ∀ T ∈ (markRange N r).powersetCard 3,
      let R := radius B N r
      1 ≤ R ∧ (R:ℝ)^2*(1+Real.log R)^4 ≤
        windowLength N / ((q:ℝ)*(r*T.prod id:ℕ)*(Real.log N)^3) := by
  have hs := (isLittleO_log_rpow_rpow_atTop (B+5) (by norm_num : (0:ℝ)<1/5)).comp_tendsto
    tendsto_natCast_atTop_atTop
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 8
  filter_upwards [hs.def zero_lt_one,hlog,Filter.eventually_ge_atTop (2:ℕ)] with N hs h8 hN
  intro q r hq hqp hr hm T hT
  let L := Real.log N
  let G := (N:ℝ)^rho N r
  let R := radius B N r
  let d := r*T.prod id
  change 8 ≤ L at h8
  have hL : 0 < L := by linarith
  have hN' : (1:ℝ) < N := by exact_mod_cast hN
  have hn : (0:ℝ) < N := by linarith
  have hlow : 1/5 ≤ rho N r := by
    have lo := hm.1
    have hi := hm.2
    unfold rho theta c z
    unfold x₀ at lo
    unfold c at hi
    linarith
  have hhi : rho N r ≤ 1 := by
    have lo := hm.1
    have hi := hm.2
    unfold rho theta c z
    unfold x₀ at lo
    unfold c at hi
    linarith
  have hG₀ : 0 < G := Real.rpow_pos_of_pos hn _
  have hG₁ : G ≤ N := (Real.rpow_le_rpow_of_exponent_le hN'.le hhi).trans_eq (Real.rpow_one _)
  have hC : 0 < L^(B+5) := Real.rpow_pos_of_pos hL _
  change ‖L^(B+5)‖ ≤ 1*‖(N:ℝ)^(1/5:ℝ)‖ at hs
  rw [Real.norm_of_nonneg hC.le, Real.norm_of_nonneg (Real.rpow_nonneg hn.le _),one_mul] at hs
  have hbig : L^(B+5) ≤ G := hs.trans (Real.rpow_le_rpow_of_exponent_le hN'.le hlow)
  have hR : 1 ≤ R := Nat.le_floor (by
    change (1:ℝ) ≤ G / L^(B+5)
    exact (one_le_div hC).mpr hbig)
  have hRf : (R:ℝ) ≤ G/L^(B+5) := Nat.floor_le (div_nonneg hG₀.le hC.le)
  have hNbound : (R:ℝ) ≤ N := hRf.trans ((div_le_self hG₀.le
    (Real.one_le_rpow (by linarith) (by linarith))).trans hG₁)
  have hrp : (0:ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hsmall : 1+Real.log R ≤ 2*L := by
    have h := Real.log_le_log hrp hNbound
    change Real.log R ≤ L at h
    linarith
  have hd : 0 < d := Nat.mul_pos hr (Finset.prod_pos fun t ht =>
    (mem_filter.mp ((mem_powersetCard.mp hT).1 ht)).2.1.pos)
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hqR : (0:ℝ) < q := by exact_mod_cast hqp
  have hnorm := product_scale hN hr hT
  change (d:ℝ)*G^2 ≤ (N:ℝ)^theta at hnorm
  have hh : (N:ℝ)^theta ≤ 8*windowLength N := by
    have hpow : (N:ℝ)^theta ≤ H N := Nat.le_ceil _
    unfold windowLength; linarith only [hpow]
  have hB₁ : 1 ≤ L^B := Real.one_le_rpow (by linarith) hB
  have hB₀ : 0 < L^B := by linarith
  have hfac : L^(B+5) = L^B*L^5 := by rw [Real.rpow_add hL]; norm_num
  have hroom : 128 ≤ L^B*L^3 := by
    have h3 : (8:ℝ)^3 ≤ L^3 := pow_le_pow_left₀ (by norm_num) h8 3
    nlinarith only [h3,le_mul_of_one_le_left (pow_nonneg hL.le 3) hB₁]
  refine ⟨hR,(le_div_iff₀ (mul_pos (mul_pos hqR hdR) (pow_pos hL 3))).mpr ?_⟩
  calc
    _ ≤ ((G/L^(B+5))^2*(2*L)^4) * ((L^B)*(d:ℝ)*L^3) := by
      gcongr
    _ = ((d:ℝ)*G^2)*(16/(L^B*L^3)) := by rw [hfac]; field_simp; ring
    _ ≤ (8*windowLength N)*(1/8) := by
      apply mul_le_mul (hnorm.trans hh) _ (by positivity) (by unfold windowLength; positivity)
      apply (div_le_iff₀ (mul_pos hB₀ (pow_pos hL 3))).mpr
      linarith
    _ = windowLength N := by ring

/-- Fixed-row optimal Selberg bound at the admissible radius. The local
remainder for the supplied sieve is still an explicit premise. -/
theorem sifted_upper_at_radius {B : ℝ} (hB : 0 ≤ B) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ q r : ℕ, (q:ℝ) ≤ (Real.log N)^B →
      0 < q → 0 < r → modified N r → ∀ T ∈ (markRange N r).powersetCard 3,
      ∀ s : BoundingSieve,
      (∀ a ∈ s.prodPrimes.divisors, ∀ b ∈ s.prodPrimes.divisors,
        |s.rem (Nat.lcm a b)| ≤ (2:ℝ)^a.primeFactors.card*(2:ℝ)^b.primeFactors.card) →
      s.siftedSum ≤ s.totalMass / normalizer s (radius B N r) +
        windowLength N / ((q:ℝ)*(r*T.prod id:ℕ)*(Real.log N)^3) := by
  filter_upwards [selberg_error_scale hB] with N h
  intro q r hq hqp hr hm T hT s hs
  obtain ⟨hR,hscale⟩ := h q r hq hqp hr hm T hT
  exact (siftedSum_le_log_error s hR hs).trans (add_le_add le_rfl hscale)

/-- The squarefree Selberg denominator written as a sum over prime subsets. -/
def subsetDen (P : Finset ℕ) (R : ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ T ∈ P.powerset, if T.prod id ≤ R then ∏ p ∈ T, g p else 0

theorem normalizer_eq_subsetDen (s : BoundingSieve) (R : ℕ) :
    normalizer s R = subsetDen s.prodPrimes.primeFactors R (fun p => s.nu p/(1-s.nu p)) := by
  unfold normalizer subsetDen
  have hdiv (f : ℕ → ℝ) :
      ∑ d ∈ s.prodPrimes.divisors, f d =
        ∑ T ∈ s.prodPrimes.primeFactors.powerset, f (T.prod id) := by
    simpa only [Nat.divisors_filter_squarefree_of_squarefree s.prodPrimes_squarefree,
      Nat.factors_eq, List.toFinset_coe, Nat.toFinset_factors, Finset.prod_val] using
      (Nat.sum_divisors_filter_squarefree (f := f) s.prodPrimes_squarefree.ne_zero)
  rw [hdiv]
  apply sum_congr rfl
  intro T hT
  have hp (p : ℕ) (h : p ∈ T) := Nat.prime_of_mem_primeFactors ((mem_powerset.mp hT) h)
  have hpf : (T.prod id).primeFactors = T := by simpa only [id_eq] using Nat.primeFactors_prod hp
  have hd : T.prod id ∣ s.prodPrimes := by
    rw [← Nat.prod_primeFactors_of_squarefree s.prodPrimes_squarefree]
    exact Finset.prod_dvd_prod_of_subset T _ id (mem_powerset.mp hT)
  rw [BoundingSieve.selbergTerms_apply, ← s.prod_primeFactors_nu hd,hpf]
  simp only [div_eq_mul_inv,Finset.prod_mul_distrib]

private theorem subsetDen_insert (P : Finset ℕ) {p : ℕ} (hp : p ∉ P)
    (R : ℕ) (g : ℕ → ℝ) :
    subsetDen (insert p P) R g = subsetDen P R g + g p*
      (∑ T ∈ P.powerset, if p*T.prod id ≤ R then ∏ t ∈ T, g t else 0) := by
  unfold subsetDen
  rw [Finset.sum_powerset_insert hp,Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro T hT
  have h : p ∉ T := fun hx => hp ((mem_powerset.mp hT) hx)
  simp only [prod_insert h,id_eq,mul_ite,mul_zero]

/-- Truncation preserves at least (1+v)/(1+w) of the denominator when
one local weight decreases from w to v. This holds at each finite radius. -/
theorem local_retention (P : Finset ℕ) {p R : ℕ} (hp : p ∉ P) (hpp : 1 ≤ p)
    (g g' : ℕ → ℝ) (he : ∀ t ∈ P, g' t = g t) (hg : ∀ t ∈ P, 0 ≤ g t)
    (hle : g' p ≤ g p) :
    (1+g' p)*subsetDen (insert p P) R g ≤ (1+g p)*subsetDen (insert p P) R g' := by
  let f := fun t : Finset ℕ => ∏ r ∈ t, g r
  let A := subsetDen P R g
  let V := ∑ t ∈ P.powerset, if p*t.prod id ≤ R then f t else 0
  have hsame {T : Finset ℕ} (hT : T ∈ P.powerset) :
      (∏ t ∈ T, g' t) = f T := prod_congr rfl (fun t ht => he t ((mem_powerset.mp hT) ht))
  have hA : subsetDen P R g' = A := by
    unfold A subsetDen
    apply sum_congr rfl
    intro T hT
    rw [hsame hT]
  have hV : (∑ T ∈ P.powerset, if p*T.prod id ≤ R then ∏ t ∈ T, g' t else 0) = V := by
    apply sum_congr rfl
    intro T hT
    rw [hsame hT]
  have hVA : V ≤ A := by
    apply sum_le_sum
    intro T hT
    have hn : 0 ≤ f T := prod_nonneg fun t ht => hg t ((mem_powerset.mp hT) ht)
    have hmin : T.prod id ≤ p*T.prod id := Nat.le_mul_of_pos_left _ hpp
    by_cases hx : p*T.prod id ≤ R
    · rw [ite_eq_left hx,ite_eq_left (hmin.trans hx)]
    · rw [ite_eq_right hx]
      split <;> first | exact hn | exact le_rfl
  rw [subsetDen_insert P hp R g,subsetDen_insert P hp R g',hA,hV]
  change (1+g' p)*(A+g p*V) ≤ (1+g p)*(A+g' p*V)
  nlinarith only [mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hVA)]

/-- For the progression m = s+qj, sieve the prime form N-dm at all
primes and additionally sieve m at primes in the lower range. -/
def badIndex {v : ℕ} (small : Bool) (N d s q j : ZMod v) : Prop :=
  d*(s+q*j) = N ∨ (small = true ∧ s+q*j = 0)

def localRoots {v : ℕ} [NeZero v] (small : Bool) (N d s q : ZMod v) : Finset (ZMod v) :=
  univ.filter (badIndex small N d s q)


private theorem affine_root {p : ℕ} [Fact p.Prime] {q : ZMod p} (hq : q ≠ 0)
    (s j t : ZMod p) : s+q*j = t ↔ j=(t-s)/q := by
  rw [eq_div_iff hq]
  constructor <;> intro h <;> linear_combination h

/-- Exact local multiplicities at primes away from qd. Below the split the
two roots coincide precisely at primes dividing N. -/
theorem local_count_regular {p : ℕ} [Fact p.Prime] (small : Bool)
    (N d s q : ZMod p) (hd : d ≠ 0) (hq : q ≠ 0) :
    (localRoots small N d s q).card = if small = true ∧ N ≠ 0 then 2 else 1 := by
  classical
  let a := (N/d-s)/q
  let b := (0-s)/q
  have hprime (j : ZMod p) : d*(s+q*j)=N ↔ j=a := by
    change d*(s+q*j)=N ↔ j=(N/d-s)/q
    rw [← affine_root hq s j (N/d),eq_div_iff hd,mul_comm d]
  have hco (j : ZMod p) : s+q*j=0 ↔ j=b := affine_root hq _ _ _
  have hsame : a=b ↔ N=0 := by
    change (N/d-s)/q = (0-s)/q ↔ N=0
    rw [div_left_inj₀ hq]
    simp [hd]
  cases small with
  | false =>
    have hset : localRoots false N d s q = {a} := by
      ext j
      simp [localRoots,badIndex,hprime]
    simp [hset]
  | true =>
    have hset : localRoots true N d s q = {a,b} := by
      ext j
      simp [localRoots,badIndex,hprime,hco]
    by_cases h : N=0
    · rw [hset,hsame.mpr h]; simp [h]
    · have hab : a ≠ b := fun e => h (hsame.mp e)
      simp [hset,h,hab]

/-- At a prime dividing the marked product and coprime to Nq, only the
roughness test can forbid a residue. -/
theorem local_count_marked {p : ℕ} [Fact p.Prime] (small : Bool)
    (N s q : ZMod p) (hN : N ≠ 0) (hq : q ≠ 0) :
    (localRoots small N 0 s q).card = if small then 1 else 0 := by
  classical
  have hco (j : ZMod p) := affine_root hq s j 0
  cases small with
  | false =>
    have he : localRoots false N 0 s q = ∅ := by ext j; simp [localRoots,badIndex,hN.symm]
    simp [he]
  | true =>
    have he : localRoots true N 0 s q = {(0-s)/q} := by
      ext j; simp [localRoots,badIndex,hN.symm,hco]
    simp [he]

/-- An admissible auxiliary residue avoids both forbidden forms modulo q. -/
theorem local_count_auxiliary {p : ℕ} [Fact p.Prime] (small : Bool)
    (N d s : ZMod p) (hs : s ≠ 0) (hds : d*s ≠ N) :
    localRoots small N d s 0 = ∅ := by
  ext j
  simp [localRoots,badIndex,hs,hds]

/-- A squarefree divisor tests every local condition, allowing different
forms to vanish at different primes. The discrepancy on each shifted
interval is at most one per joint residue. -/
theorem marked_joint_remainder {ι : Type*} [Fintype ι] (p : ι → ℕ)
    [∀ i, NeZero (p i)] [NeZero (∏ i, p i)] (hp : Pairwise fun i j => (p i).Coprime (p j))
    (small : ι → Bool) (N d s q lo len : ℕ) :
    let C := fun i => localRoots (small i) (N : ZMod (p i)) d s q
    |(((Ico lo (lo+len)).filter fun j : ℕ => ∀ i, (j : ZMod (p i)) ∈ C i).card : ℝ) -
      (len : ℝ)*(∏ i, ((C i).card : ℝ)/(p i : ℝ))| ≤ ∏ i, ((C i).card : ℝ) := by
  classical
  dsimp only
  let C := fun i => localRoots (small i) (N : ZMod (p i)) d s q
  let S := MidpointWorkbench.SquarefreeCRT.crtClasses p hp C
  have h := MidpointWorkbench.OAI.Problem337.zmod_predicate_Ico_discrepancy (∏ i, p i)
    (fun x => x ∈ S) lo len
  have hset : univ.filter (fun x => x ∈ S) = S := by ext x; simp
  rw [hset] at h
  simp only [S,MidpointWorkbench.SquarefreeCRT.natCast_mem_crtClasses,
    MidpointWorkbench.SquarefreeCRT.crtClasses_card,Nat.cast_prod] at h
  rw [Finset.prod_div_distrib, ← mul_div_assoc]
  exact h

/-- The error is at most two to the number of distinct primes, including
primes dividing the marked coefficient and the auxiliary prime. -/
theorem marked_joint_remainder_le_two_pow {ι : Type*} [Fintype ι] (p : ι → ℕ)
    [∀ i, Fact (p i).Prime] [NeZero (∏ i, p i)]
    (hp : Pairwise fun i j => (p i).Coprime (p j)) (small : ι → Bool)
    (N d s q lo len : ℕ)
    (haux : ∀ i, (q : ZMod (p i)) = 0 →
      (s : ZMod (p i)) ≠ 0 ∧ (d : ZMod (p i))*s ≠ N)
    (hmarked : ∀ i, (d : ZMod (p i)) = 0 → (N : ZMod (p i)) ≠ 0) :
    let C := fun i => localRoots (small i) (N : ZMod (p i)) d s q
    |(((Ico lo (lo+len)).filter fun j : ℕ => ∀ i, (j : ZMod (p i)) ∈ C i).card : ℝ) -
      (len : ℝ)*(∏ i, ((C i).card : ℝ)/(p i : ℝ))| ≤ (2 : ℝ)^Fintype.card ι := by
  classical
  dsimp only
  apply (marked_joint_remainder p hp small N d s q lo len).trans
  calc
    _ ≤ ∏ _i : ι, (2 : ℝ) := by
      apply Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
      intro i _
      change ((localRoots (small i) (N : ZMod (p i)) d s q).card : ℝ) ≤ 2
      by_cases hq : (q : ZMod (p i))=0
      · obtain ⟨hu,hh⟩ := haux i hq
        rw [hq,local_count_auxiliary _ _ _ _ hu hh]; simp
      by_cases hd : (d : ZMod (p i))=0
      · rw [hd,local_count_marked _ _ _ _ (hmarked i hd) hq]
        cases small i <;> norm_num
      rw [local_count_regular _ _ _ _ _ hd hq]
      split <;> norm_num
    _ = _ := by simp

#print axioms marked_joint_remainder
#print axioms marked_joint_remainder_le_two_pow

#print axioms local_count_regular
#print axioms local_count_marked
#print axioms local_count_auxiliary

#print axioms normalizer_eq_subsetDen
#print axioms local_retention
#print axioms product_scale
#print axioms selberg_error_scale
#print axioms sifted_upper_at_radius
end
end MidpointDebit
