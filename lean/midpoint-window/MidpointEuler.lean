import MidpointLocalDensity
import WorkbenchThirdMertens

/-!
# Sharp Euler-product constant for the actual midpoint seed
SPDX-License-Identifier: MIT
-/
namespace MidpointSeed
open Finset Filter MidpointWindow MidpointRows
open scoped Classical Topology
noncomputable section

private abbrev OddPrime := {p : ℕ // p.Prime ∧ 2 < p}

/-- Every finite odd-prime product still contains at least the full
twin-prime constant. The infinite product converges. -/
theorem pair_product_lower (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 2<p) :
    twinProduct ≤ ∏ p ∈ P, pairFactor p := by
  let f := fun p : OddPrime => 1/((p.val:ℝ)-1)^2
  have hinj : Function.Injective (fun p : OddPrime => p.val-1) := by
    intro p q h
    apply Subtype.ext
    change p.val - 1 = q.val - 1 at h
    have := p.property.2
    have := q.property.2
    omega
  have hs : Summable f := by
    apply ((Real.summable_one_div_nat_pow.mpr (by decide : 1<2)).comp_injective hinj).congr
    intro p
    have hp : 1 ≤ p.val := by have := p.property.2; omega
    simp [f,Nat.cast_sub hp]
  have hm : Multipliable (fun p : OddPrime => pairFactor p.val) := by
    simpa only [pairFactor,f,sub_eq_add_neg,Pi.neg_apply] using Real.multipliable_one_add_of_summable hs.neg
  let e : P → OddPrime := fun p => ⟨p.val,hP p p.property⟩
  have he : Function.Injective e := fun p q h => Subtype.ext (congrArg (fun z : OddPrime => z.val) h)
  let S := P.attach.image e
  have ht : ∏ p ∈ S, pairFactor p.val = ∏ p ∈ P, pairFactor p := by
    rw [show S = P.attach.image e by rfl,prod_image (fun _ _ _ _ hh => he hh)]
    exact Finset.prod_attach P pairFactor
  rw [←ht]
  apply le_of_tendsto hm.hasProd
  filter_upwards [eventually_ge_atTop S] with J hJ
  apply Finset.prod_le_prod_of_subset_of_le_one₀ hJ
  · intro p _
    have hh : (3:ℝ) ≤ p.val := by exact_mod_cast p.property.2
    have hx : 1 ≤ ((p.val:ℝ)-1)^2 := by nlinarith [sq_nonneg ((p.val:ℝ)-3)]
    exact sub_nonneg.mpr ((div_le_one (by positivity : 0 < ((p.val:ℝ)-1)^2)).mpr hx)
  · intro p _ _
    exact sub_le_self _ (by positivity)

def closedPrimeProduct (N : ℕ) : ℝ :=
  ∏ p ∈ (Ioc 0 ⌊(N:ℝ)^x₀⌋₊).filter Nat.Prime, (1-1/(p:ℝ))

theorem closed_product_limit :
    Tendsto (fun N : ℕ => closedPrimeProduct N * Real.log N) atTop
      (𝓝 (Real.exp (-Real.eulerMascheroniConstant)/x₀)) := by
  have hx : 0 < x₀ := by norm_num [x₀]
  let g := fun N : ℕ => (N:ℝ)^x₀
  have hg : Tendsto g atTop atTop := (tendsto_rpow_atTop hx).comp tendsto_natCast_atTop_atTop
  have ht := (MidpointWorkbench.ThirdMertens.exp_E₃_tendsto_one.comp hg).const_mul
    (Real.exp (-Real.eulerMascheroniConstant)/x₀)
  rw [mul_one] at ht
  apply ht.congr'
  filter_upwards [hg.eventually_gt_atTop 1,eventually_ge_atTop (2:ℕ)] with N h hN
  have hp : (1:ℝ)<N := by exact_mod_cast hN
  have hL := Real.log_pos hp
  unfold closedPrimeProduct
  rw [MidpointWorkbench.ThirdMertens.prod_primes_eq h,Real.log_rpow (by linarith : (0:ℝ)<N)]
  dsimp only [Function.comp_def,g]
  field_simp [hx.ne',hL.ne']

private theorem odd_product_bound {N : ℕ} (hN : 2 ≤ N) (hz : 2 ≤ (N:ℝ)^x₀) :
    2*closedPrimeProduct N ≤ ∏ p ∈ oddCarrier N, (1-1/(p:ℝ)) := by
  let P := (Ioc 0 ⌊(N:ℝ)^x₀⌋₊).filter Nat.Prime
  have h2 : 2 ∈ P := mem_filter.mpr ⟨mem_Ioc.mpr ⟨by decide,Nat.le_floor hz⟩,Nat.prime_two⟩
  have hsub : oddCarrier N ⊆ P.erase 2 := by
    intro p hp
    obtain ⟨hp',ho⟩ := mem_filter.mp hp
    obtain ⟨_,hpr,hz'⟩ := mem_filter.mp hp'
    exact mem_erase.mpr ⟨by omega,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpr.pos,Nat.le_floor hz'.le⟩,hpr⟩⟩
  have he := Finset.mul_prod_erase P (fun p : ℕ => 1-1/(p:ℝ)) h2
  have hhalf : (1:ℝ)-1/(2:ℕ)=1/2 := by norm_num
  rw [hhalf] at he
  have hle : (∏ p ∈ P.erase 2, (1-1/(p:ℝ))) ≤ ∏ p ∈ oddCarrier N, (1-1/(p:ℝ)) := by
    apply prod_le_prod_of_subset_of_le_one₀ hsub
    · intro p hp
      have hh : (1:ℝ) ≤ p := by exact_mod_cast (mem_filter.mp (mem_of_mem_erase hp)).2.one_lt.le
      exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hh)
    · intro p _ _; exact sub_le_self _ (by positivity)
  change 2*(∏ p ∈ P, (1-1/(p:ℝ))) ≤ _
  linarith only [he,hle]

def retained (N : ℕ) : ℝ := ∏ p ∈ largeFactors N, localFactor p

private theorem retained_limit : Tendsto retained atTop (𝓝 1) := by
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨n,hn⟩ := eventually_atTop.mp (large_factor_retention (show 0<ε/2 by linarith))
  refine ⟨n,fun N hN => ?_⟩
  have hlo := hn N hN
  have hhi : retained N ≤ 1 := Finset.prod_le_one₀ (fun p hp => by
    have hh : (2:ℝ)<p := by exact_mod_cast (mem_filter.mp (mem_filter.mp hp).1).2
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith)))
    (fun p hp => by
      have hh : (2:ℝ)<p := by exact_mod_cast (mem_filter.mp (mem_filter.mp hp).1).2
      exact sub_le_self _ (div_nonneg zero_le_one (by linarith)))
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hhi)]
  change 1-ε/2 ≤ retained N at hlo
  linarith

def eulerScale (N : ℕ) : ℝ := closedPrimeProduct N * Real.log N * retained N

theorem eulerScale_limit : Tendsto eulerScale atTop
    (𝓝 (Real.exp (-Real.eulerMascheroniConstant)/x₀)) := by
  change Tendsto (fun N : ℕ => closedPrimeProduct N * Real.log N * retained N) _ _
  simpa only [mul_one] using closed_product_limit.mul retained_limit

/-- Sharp lower Euler normalization, uniform in the eligible auxiliary
prime. The explicit scale depends only on N. -/
theorem normalized_euler (B : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ (q : ℕ) [Fact q.Prime], eligible B N q →
      bq N q*singularSeries N*eulerScale N ≤
      ((allowed N q).card:ℝ)/((q-1:ℕ):ℝ) *
        (∏ p ∈ activePrimes N q, localFactor p)*Real.log N := by
  have hx : 0<x₀ := by norm_num [x₀]
  have hz := (tendsto_rpow_atTop hx).comp tendsto_natCast_atTop_atTop
  have hs := (isLittleO_log_rpow_rpow_atTop B hx).comp_tendsto tendsto_natCast_atTop_atTop
  filter_upwards [hs.def (show (0:ℝ)<1/2 by norm_num), hz.eventually_ge_atTop 2,
    eventually_ge_atTop (2:ℕ)] with N hs hz hN
  intro q inst he
  have hn : (1:ℝ)<N := by exact_mod_cast hN
  have hl := Real.log_pos hn
  have hpos : (0:ℝ)<N := by linarith
  have hp : q.Prime := Fact.out
  have hqR : (2:ℝ)<q := by exact_mod_cast (show 2<q by have := he.1; omega)
  change ‖(Real.log N)^B‖ ≤ 1/2*‖(N:ℝ)^x₀‖ at hs
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl.le _),Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)] at hs
  have hcut : (q:ℝ)<(N:ℝ)^x₀ := by linarith only [he.2.1,hs,Real.rpow_pos_of_pos hpos x₀]
  have hqN : q ≤ N := by
    have := Real.rpow_le_rpow_of_exponent_le hn.le (show x₀ ≤ 1 by norm_num [x₀])
    rw [Real.rpow_one] at this
    exact_mod_cast hcut.le.trans this
  have ho : q ∈ oddCarrier N := mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_range.mpr (by omega),hp,hcut⟩,by have := he.1; omega⟩
  have hid := local_normalization (by omega : 0<N) ho he.2.2.2
  have hodd := odd_product_bound hN hz
  have hpair := pair_product_lower (oddCarrier N) (fun p h =>
    ⟨(mem_filter.mp (mem_filter.mp h).1).2.1,(mem_filter.mp h).2⟩)
  have hprime : 0 ≤ closedPrimeProduct N := prod_nonneg (fun p h => by
    have hh : (1:ℝ) ≤ p := by exact_mod_cast (mem_filter.mp h).2.one_lt.le
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hh))
  have htwin : 0 ≤ twinProduct := by linarith only [singular_constant_pos]
  have htwin' := htwin.trans hpair
  have hcomp := mul_le_mul hodd hpair htwin (by linarith only [hodd,hprime])
  have hrest : 0 ≤ ∏ p ∈ N.primeFactors.filter (2 < ·), correction p := prod_nonneg (fun p h => by
    have hh : (2:ℝ)<p := by exact_mod_cast (mem_filter.mp h).2
    exact div_nonneg (by linarith) (by linarith))
  have hret : 0 ≤ retained N := prod_nonneg (fun p h => by
    have hh : (2:ℝ)<p := by exact_mod_cast (mem_filter.mp (mem_filter.mp h).1).2
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith)))
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcomp hrest) hret
  change _ = _ * retained N at hid
  rw [←hid] at hmul
  have hq : ((allowed N q).card:ℝ)/((q-1:ℕ):ℝ) = bq N q*localFactor q := by
    rw [Nat.cast_sub hp.one_lt.le]
    unfold bq localFactor
    push_cast
    field_simp [show (q:ℝ)-1≠0 by linarith,show (q:ℝ)-2≠0 by linarith]
    ring
  have hb : 0 ≤ bq N q := div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul hb) hl.le
  rw [hq]
  unfold eulerScale singularSeries
  change _ ≤ _ at hh
  unfold correction at hh
  linarith only [hh]

#print axioms pair_product_lower
#print axioms closed_product_limit
#print axioms eulerScale_limit
#print axioms normalized_euler
end
end MidpointSeed
