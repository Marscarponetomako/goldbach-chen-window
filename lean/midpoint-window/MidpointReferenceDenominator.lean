import MidpointRectangleLift
import MidpointDebitKernelEuler
import MidpointDebitKernelBridge
import Mathlib.NumberTheory.SumPrimeReciprocals

/-! # The sharp reference denominator and the cutoff-free Euler product -/
namespace MidpointDebit
open Finset Filter MidpointWindow
open scoped Classical Topology
noncomputable section

/-- The reference denominator of the paper, with its cutoffs as integers. -/
def referenceDen (R Z : ℕ) : ℝ :=
  subsetDen (cutoffPrimes R) R (referenceWeight Z)

theorem reference_denominator_sharp {ε : ℝ} (hε : 0<ε) :
    ∃ T : ℕ, ∀ R Z : ℕ, T≤Z → T≤R/Z →
      (1/singularSeries 2-ε)*(Real.log Z*Real.log ((R:ℝ)/Z)) ≤ referenceDen R Z := by
  let C := 1/singularSeries 2
  have hC : 0<C := by
    rw [show C = 1/(2*twinProduct) from one_div_singularSeries_two.symm]
    exact one_div_pos.mpr MidpointSeed.singular_constant_pos
  let δ := min (ε/2) (C/2)
  have hδ : 0<δ := lt_min (by linarith) (by linarith)
  have hδε : δ≤ε/2 := min_le_left ..
  have hδC : δ≤C/2 := min_le_right ..
  obtain ⟨K,hK,T,hKT,hrect⟩ := reference_rectangle_sharp hδ
  obtain ⟨V,hV⟩ := eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (C*Real.log 2/δ))
  refine ⟨max T (max V 2),?_⟩
  intro R Z hZ hY
  let Y := R/Z
  have hTZ : T≤Z := (le_max_left ..).trans hZ
  have hTY : T≤Y := (le_max_left ..).trans hY
  have hY₂ : 2≤Y := ((le_max_right V 2).trans (le_max_right T _)).trans hY
  have hZ₂ : 2≤Z := ((le_max_right V 2).trans (le_max_right T _)).trans hZ
  have hR : Z*Y≤R := by rw [mul_comm]; exact Nat.div_mul_le_self _ _
  have hZR : Z≤R := (Nat.le_mul_of_pos_right Z (by omega)).trans hR
  have hYR : Y≤R := (Nat.le_mul_of_pos_left Y (by omega)).trans hR
  have hrect' := hrect Z Y R hTZ hTY hZR hYR
  rw [one_div_singularSeries_two] at hrect'
  have hbound := reference_rectangle (cutoffPrimes R) K Z Y R
    (fun p hp => (mem_filter.mp hp).2) (hKT.trans hTZ) hR
  change referenceMass K Z Y R ≤ referenceDen R Z at hbound
  have hYpos : (0:ℝ)<Y := by exact_mod_cast (show 0<Y by omega)
  have hZpos : (0:ℝ)<Z := by exact_mod_cast (show 0<Z by omega)
  have hRpos : (0:ℝ)<R := by exact_mod_cast (show 0<R by omega)
  have hZlog : 0≤Real.log Z := Real.log_nonneg (by exact_mod_cast (show 1≤Z by omega))
  have hYlog := hV Y (((le_max_left V 2).trans (le_max_right T _)).trans hY)
  change C*Real.log 2/δ≤Real.log Y at hYlog
  have hlog : Real.log ((R:ℝ)/Z) ≤ Real.log Y+Real.log 2 := by
    have hceil : (R:ℝ)/Z < (Y:ℝ)+1 := by
      have hh : ⌊(R:ℝ)/(Z:ℝ)⌋₊=Y := by simp [Y,Nat.floor_div_natCast]
      rw [←hh]
      exact Nat.lt_floor_add_one _
    have hy : (1:ℝ)≤Y := by exact_mod_cast (show 1≤Y by omega)
    have hh := Real.log_le_log (div_pos hRpos hZpos) (show (R:ℝ)/Z ≤ (Y:ℝ)*2 by linarith)
    rwa [Real.log_mul hYpos.ne' (by norm_num)] at hh
  have hL₂ := (div_le_iff₀ hδ).mp hYlog
  have hlogPos : 0≤Real.log ((R:ℝ)/Z) :=
    Real.log_nonneg ((one_le_div hZpos).mpr (by exact_mod_cast hZR))
  have hcoef : (C-ε)*Real.log ((R:ℝ)/Z) ≤ (C-δ)*Real.log Y := by
    have hm := mul_le_mul_of_nonneg_left hlog (show 0≤C-δ by linarith)
    have hnon := mul_nonneg (show 0≤ε-2*δ by linarith) hlogPos
    have hs := mul_le_mul_of_nonneg_left (show Real.log Y≤Real.log ((R:ℝ)/Z) from
      Real.log_le_log hYpos ((le_div_iff₀ hZpos).mpr (by exact_mod_cast Nat.div_mul_le_self R Z))) hδ.le
    have ht := mul_nonneg hδ.le (Real.log_nonneg (by norm_num : (1:ℝ)≤2))
    nlinarith only [hm,hnon,hs,ht,hL₂]
  calc
    _ ≤ (C-δ)*(Real.log Z*Real.log Y) := by
      convert mul_le_mul_of_nonneg_left hcoef hZlog using 1 <;> ring
    _ ≤ _ := hrect'.trans hbound

private abbrev PrimeIndex := {p : ℕ // p.Prime}

private def primeCut (K : ℕ) : Finset PrimeIndex :=
  (cutoffPrimes K).preimage Subtype.val (Set.injOn_of_injective Subtype.val_injective)

private theorem primeCut_mem {p : PrimeIndex} {K : ℕ} : p∈primeCut K ↔ p.val≤K := by
  simp [primeCut,cutoffPrimes,p.property]

private theorem smallCoefficient_local (K : ℕ) :
    smallCoefficient K = ∏ p∈primeCut K, localMass p.val (hSel1 p.val) (hSel2 p.val) := by
  let f := fun p => localMass p (hSel1 p) (hSel2 p)
  have h : (primeCut K).image Subtype.val = cutoffPrimes K := by
    ext n; constructor
    · intro h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (primeCut_mem.mp hp)),p.property⟩
    · intro h
      obtain ⟨hn,hp⟩ := mem_filter.mp h
      exact mem_image.mpr ⟨⟨n,hp⟩,primeCut_mem.mpr (Nat.le_of_lt_succ (mem_range.mp hn)),rfl⟩
  unfold smallCoefficient
  rw [smallLabelSum_eq,←prod_pow,←prod_mul_distrib]
  change _ = ∏ p∈primeCut K, f p.val
  rw [←prod_image (s:=primeCut K) (f:=f) (fun _ _ _ _ e=>Subtype.val_injective e),h]
  apply prod_congr rfl
  intro p hp
  have hk := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1)
  dsimp only [f]
  rw [selberg_localMass_eq]
  unfold firstLabel secondLabel labelWeight hSel1 hSel2
  by_cases ht : p=2
  · simp [ht]
  · simp only [ht,not_lt.mpr hk,or_self,ite_false,hk,ite_true]
    ring

/-- The absolutely summable kernel with cutoff-free Selberg labels has
the reciprocal singular series as its total mass. -/
theorem selberg_kern_mass_singular :
    (∑' d : ℕ+×ℕ+, kern hSel1 hSel2 d.1 d.2) = 1/singularSeries 2 := by
  let f (p : PrimeIndex) := localMass p.val (hSel1 p.val) (hSel2 p.val)
  have hsets : Tendsto primeCut atTop atTop := tendsto_atTop_finset_of_monotone
    (fun _ _ h _ hp => primeCut_mem.mpr ((primeCut_mem.mp hp).trans h))
    (fun p => ⟨p.val,primeCut_mem.mpr le_rfl⟩)
  have hp : Tendsto (fun K => ∏ p∈primeCut K, f p) atTop (𝓝 (∏' p, f p)) :=
    selberg_mass_multipliable.hasProd.comp hsets
  have ht := (tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_natCast_atTop_atTop.const_div_atTop (3:ℝ))
  rw [sub_zero] at ht
  have hprod := ht.mul hp
  rw [one_mul] at hprod
  rw [selberg_kern_mass,←one_div_singularSeries_two]
  exact tendsto_nhds_unique (hprod.congr (fun K => by rw [smallCoefficient_local])) smallCoefficient_limit

/-- The convolution limit for this particular kernel. The finite-prime
proof of the denominator bound is independent of this limit. -/
theorem selberg_normalized_convolution_limit (X Y : ℕ→ℝ)
    (hX : Tendsto X atTop atTop) (hY : Tendsto Y atTop atTop) :
    Tendsto (fun n => ∑' d : ℕ+×ℕ+, kern hSel1 hSel2 d.1 d.2 *
      harmonicRatio (X n) d.1 * harmonicRatio (Y n) d.2) atTop (𝓝 (1/singularSeries 2)) := by
  rw [←selberg_kern_mass_singular]
  exact harmonic_rectangle_limit _ selberg_kern_summable X Y hX hY

/-- Divisor-sum bridge on the actual support, for arbitrary label functions. -/
theorem pairWeight_eq_kern_divisors (l₁ l₂ : ℕ→ℝ) {s t : ℕ}
    (hs : Squarefree s) (ht : Squarefree t) (hst : s.Coprime t) :
    pairWeight l₁ l₂ s t = ∑ a∈s.divisors, ∑ b∈t.divisors,
      kern l₁ l₂ a b / (((s/a:ℕ):ℝ)*((t/b:ℕ):ℝ)) := by
  have splitK {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) (hab : a.Coprime b) :
      kern l₁ l₂ a b = (∏ p∈a.primeFactors, (l₁ p-1/(p:ℝ)))*
        (∏ p∈b.primeFactors, (l₂ p-1/(p:ℝ))) := by
    have hd := hab.disjoint_primeFactors
    rw [kern,hab.primeFactors_mul,prod_union hd]
    congr 1
    · apply prod_congr rfl
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hnd : ¬p∣b := fun h => disjoint_left.mp hd hp
        ((Nat.mem_primeFactors_of_ne_zero hb.ne_zero).mpr ⟨hpr,h⟩)
      rw [padicValNat_mem_primeFactors ha hp,padicValNat_eq_zero_of_not_dvd hpr hnd]
      rfl
    · apply prod_congr rfl
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hnd : ¬p∣a := fun h => disjoint_left.mp hd
        ((Nat.mem_primeFactors_of_ne_zero ha.ne_zero).mpr ⟨hpr,h⟩) hp
      rw [padicValNat_eq_zero_of_not_dvd hpr hnd,padicValNat_mem_primeFactors hb hp]
      rfl
  have cof (n d : ℕ) (hn : Squarefree n) (hd : d∈n.divisors) :
      (∏ p∈n.primeFactors \ d.primeFactors, 1/(p:ℝ))=1/((n/d:ℕ):ℝ) := by
    simp_rw [one_div]
    rw [prod_inv_distrib,←Nat.cast_prod,cofactor_eq_prod_sdiff n d hn hd]
  change (∏ p∈s.primeFactors, l₁ p)*(∏ p∈t.primeFactors, l₂ p) = _
  rw [←sum_divisor_weight_aux l₁ s hs,←sum_divisor_weight_aux l₂ t ht,sum_mul_sum]
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  obtain ha' := Nat.dvd_of_mem_divisors ha
  obtain hb' := Nat.dvd_of_mem_divisors hb
  rw [splitK (hs.squarefree_of_dvd ha') (ht.squarefree_of_dvd hb') (hst.of_dvd ha' hb'),
    cof s a hs ha,cof t b ht hb]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

/-- The exact published labels fail absolute summability already on (p,1). -/
theorem paper_kernel_not_absolutely_summable (P₀ Z : ℕ) :
    ¬ Summable (fun d : ℕ+×ℕ+ => |kern (firstLabel P₀ Z) (secondLabel P₀) d.1 d.2|) := by
  intro h
  classical
  let e (p : Nat.Primes) : ℕ+×ℕ+ := (⟨p.val,p.property.pos⟩,1)
  have he : Function.Injective e := by
    intro p q h
    exact Subtype.ext (congrArg (fun x : ℕ+×ℕ+=>x.1.val) h)
  have hs := h.comp_injective he
  have hf : Summable (fun p : Nat.Primes =>
      if p.val≤Z then 1/(p.val:ℝ) else 0) := by
    have hh : Summable (fun n : ℕ => if n≤Z then 1/(n:ℝ) else 0) := by
      apply summable_of_ne_finset_zero (s := range (Z+1))
      intro n hn
      have hn' : ¬n≤Z := by simpa using hn
      simp [hn']
    exact hh.comp_injective Subtype.val_injective
  apply Nat.Primes.not_summable_one_div
  apply (hs.add hf).of_nonneg_of_le (fun _=>by positivity)
  intro p
  change 1/(p.val:ℝ) ≤ |kern (firstLabel P₀ Z) (secondLabel P₀) p.val 1|+(if p.val≤Z then _ else _)
  by_cases hp : p.val≤Z
  · rw [ite_eq_left hp]
    exact le_add_of_nonneg_left (abs_nonneg _)
  · have hl : firstLabel P₀ Z p.val = 0 := by simp [firstLabel,Nat.lt_of_not_ge hp]
    have hk : kern (firstLabel P₀ Z) (secondLabel P₀) p.val 1 = -1/(p.val:ℝ) := by
      unfold kern
      rw [mul_one,p.property.primeFactors,prod_singleton,
        padicValNat_mem_primeFactors p.property.squarefree (by simp [p.property.primeFactors]),
        padicValNat_one _ p.property,hl]
      simp [localK,neg_div]
    rw [hk,ite_eq_right hp,add_zero,neg_div,abs_neg,abs_of_nonneg (by positivity)]

#print axioms reference_denominator_sharp
#print axioms selberg_kern_mass_singular
#print axioms selberg_normalized_convolution_limit
#print axioms pairWeight_eq_kern_divisors
#print axioms paper_kernel_not_absolutely_summable
end
end MidpointDebit
