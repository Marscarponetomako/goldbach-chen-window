import MidpointLocalDensity
import WorkbenchSuzuki13

/-!
# Exact first-interval lower sieve on the active midpoint primes

The fixed-parameter specialization adapts the workbench proof at four
(CentralPrimeAlmostPrimeSeven, revision 064e51fa). The sieve data and
comparison with the midpoint weights are specialized to this paper.
-/
namespace MidpointSeed
open MathlibNt.SieveTheory MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open Finset Filter MidpointRows MidpointWindow
open scoped Classical Topology
noncomputable section

def firstFactor (s : ℝ) := 2*Real.exp Real.eulerMascheroniConstant*Real.log (s-1)/s

theorem firstFactor_exact {s : ℝ} (hs : 2 ≤ s) (h4 : s ≤ 4) :
    suzukiContinuousLowerFactor s = firstFactor s := by
  unfold suzukiContinuousLowerFactor suzukiContinuousLowerTail firstFactor
  rw [one_sub_suzukiProposition118SourceTMinus_eq_lowerSieveFactorFirstInterval
    jr1965Section13HatSourceContract hs h4, suzukiLowerSieveFactorFirstInterval_eq_log hs h4,
    suzukiLowerSieveAmplitude_eq_two_mul_exp_eulerMascheroni_of_sourceContract
      jr1965Section13HatSourceContract]

theorem rosser_first_interval {s K ε : ℝ} (hs : 2 ≤ s) (h4 : s ≤ 4) (hK : 2 ≤ K)
    (hε : 0 < ε) : ∃ D₀ : ℕ, ∀ D ≥ D₀, ∀ S : BoundingSieve,
      HasDimensionOneLocalProductBound S K → 2 ≤ ⌈(D:ℝ)^(1/s)⌉₊ →
      let z := ⌈(D:ℝ)^(1/s)⌉₊
      (firstFactor s-ε)*suzukiVProduct S (z:ℝ) ≤
        LinearSieve.lowerRosserSetDensitySum S.nu D (suzukiSupportedBelow S z) := by
  have hsrc : SuzukiClaim145SourceParameters (16:ℝ) (1/2:ℝ) (7:ℝ) := by
    constructor <;> norm_num
  obtain ⟨C₁, _, h⟩ :=
    exists_lowerRosserDensity_continuousLowerFactor_of_suzuki_literal_allDepth_uniform_in_S_of_source
      jr1965Section13HatLayers jr1965Section13HatSourceContract hsrc
  obtain ⟨_, _, C, _, _, hC, h⟩ := h C₁ le_rfl
  obtain ⟨Dσ, _, hσ⟩ := exists_sourceSigma_fixed_lower_threshold (16:ℝ) s (by norm_num)
  obtain ⟨DE,hE⟩ := eventually_atTop.1 (eventually_all_depth_suzuki_error_half
    (H := jr1965Section13HatLayers) (C := C) (K := K) (s := s)
    jr1965Section13HatSourceContract.toSection13HatContract (by linarith) (by linarith) ε hε)
  refine ⟨max 2 (max ⌈Dσ⌉₊ ⌈DE⌉₊), ?_⟩
  intro D hD S hlocal hz
  have h₂ : 2 ≤ D := (le_max_left _ _).trans hD
  have hDσ : Dσ ≤ (D:ℝ) := Nat.ceil_le.mp ((le_max_left _ _).trans ((le_max_right _ _).trans hD))
  have hDE : DE ≤ (D:ℝ) := Nat.ceil_le.mp ((le_max_right _ _).trans ((le_max_right _ _).trans hD))
  let z := ⌈(D:ℝ)^(1/s)⌉₊
  have he := (hE (D:ℝ) hDE (2*((suzukiSupportedBelow S z).card+1))).2
  have hm := h S K hK hlocal D h₂ s hs (hσ _ hDσ) hz
  change suzukiVProduct S (z:ℝ)*(suzukiContinuousLowerFactor s - _) ≤ _ at hm
  rw [firstFactor_exact hs h4] at hm
  change (_-ε)*suzukiVProduct S (z:ℝ) ≤ _
  rw [mul_comm (_-ε)]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left he.le _) (suzukiVProduct_pos S _).le).trans hm

private def localNu : ArithmeticFunction ℝ := ⟨fun d => ((d.totient:ℝ))⁻¹,by simp⟩
private theorem localNu_prime {p : ℕ} (hp : p.Prime) : localNu p = 1/((p:ℝ)-1) := by
  change ((p.totient:ℝ))⁻¹ = _
  rw [Nat.totient_prime hp,Nat.cast_sub hp.one_le,Nat.cast_one,one_div]

private theorem active_mem {N q p : ℕ} (hp : p ∈ activePrimes N q) :
    p.Prime ∧ 2<p ∧ (p:ℝ)<(N:ℝ)^x₀ := by
  have ho := mem_filter.mp (mem_filter.mp hp).1
  exact ⟨(mem_filter.mp ho.1).2.1,ho.2,(mem_filter.mp ho.1).2.2⟩

private theorem active_factors (N q : ℕ) :
    ((activePrimes N q).prod id).primeFactors = activePrimes N q :=
  Nat.primeFactors_prod (fun _ h => (active_mem h).1)

private def midpointSieve (N q : ℕ) [Fact q.Prime] : BoundingSieve where
  support := sample N q
  prodPrimes := (activePrimes N q).prod id
  prodPrimes_squarefree := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp r hr h
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (active_mem hp).1 (active_mem hr).1).mpr h)
    · intro p hp; exact (active_mem hp).1.squarefree
  weights _ := 1
  weights_nonneg _ := zero_le_one
  totalMass := primeMass N
  nu := localNu
  nu_mult := by
    constructor
    · simp [localNu]
    · intro m n h
      change ((Nat.totient (m*n):ℝ))⁻¹ = ((m.totient:ℝ))⁻¹*((n.totient:ℝ))⁻¹
      rw [Nat.totient_mul h,Nat.cast_mul,mul_inv_rev,mul_comm]
  nu_pos_of_prime p hp _ := by
    rw [localNu_prime hp]
    have : (1:ℝ)<p := by exact_mod_cast hp.one_lt
    positivity
  nu_lt_one_of_prime p hp hd := by
    have hn : 0 < (activePrimes N q).prod id := prod_pos fun r hr => (active_mem hr).1.pos
    have hm := Nat.mem_primeFactors.mpr ⟨hp,hd,hn.ne'⟩
    rw [active_factors] at hm
    have ht : (2:ℝ)<p := by exact_mod_cast (active_mem hm).2.1
    rw [localNu_prime hp]
    exact (div_lt_one (by linarith)).mpr (by linarith)

private theorem sieve_local {K : ℝ}
    (h : ∀ N q : ℕ, ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      ∏ p ∈ (activePrimes N q).filter (fun p : ℕ => a ≤ (p:ℝ) ∧ (p:ℝ)<b), (localFactor p)⁻¹ ≤
      Real.log b / Real.log a * (1+K/Real.log a)) (N q : ℕ) [Fact q.Prime] :
    HasDimensionOneLocalProductBound (midpointSieve N q) K := by
  intro a b ha hab
  change (∏ p ∈ ((activePrimes N q).prod id).primeFactors.filter _, (1-localNu p)⁻¹) ≤ _
  rw [active_factors]
  refine le_trans (le_of_eq (prod_congr rfl fun p hp => ?_)) (h N q a b ha hab)
  rw [localNu_prime (active_mem (mem_filter.mp hp).1).1]; rfl

theorem active_density {N q D : ℕ} (hev : Even N) :
    rosserDensity N q D = LinearSieve.lowerRosserSetDensitySum localNu D (activePrimes N q) := by
  have hsets : (weightSupport N D).filter (fun t => (t.prod id).Coprime (N*q)) =
      (activePrimes N q).powerset.filter (fun t => t.prod id < D) := by
    ext t
    simp only [weightSupport,mem_filter,mem_powerset,Nat.coprime_prod_left_iff,id_eq]
    constructor
    · rintro ⟨⟨ht,hd⟩,hc⟩
      refine ⟨fun p hp => ?_,hd⟩
      have hpr := (mem_filter.mp (ht hp)).2.1
      have hn := hpr.coprime_iff_not_dvd.mp (hc p hp)
      have hn₂ : p≠2 := fun e => hn (e ▸ dvd_mul_of_dvd_left (even_iff_two_dvd.mp hev) q)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨ht hp,by have := hpr.two_le; omega⟩,hn⟩
    · rintro ⟨ht,hd⟩
      exact ⟨⟨fun p hp => (mem_filter.mp (mem_filter.mp (ht hp)).1).1,hd⟩,
        fun p hp => (active_mem (ht hp)).1.coprime_iff_not_dvd.mpr (mem_filter.mp (ht hp)).2⟩
  unfold rosserDensity LinearSieve.lowerRosserSetDensitySum
  rw [hsets,Finset.sum_filter]
  apply sum_congr rfl
  intro t ht
  by_cases hd : t.prod id < D
  · rw [ite_eq_left hd]
    congr 1
    apply prod_congr rfl
    intro p hp
    have hpr := (active_mem (mem_powerset.mp ht hp)).1
    rw [localNu_prime hpr,Nat.cast_sub hpr.one_le,Nat.cast_one]
  · rw [ite_eq_right hd]
    unfold LinearSieve.lowerRosserSetWeight
    rw [ite_eq_right (fun h => hd h.1),zero_mul]

/-- Uniform in every auxiliary prime; the integer cutoff covers the actual
strict prime support at every fixed exponent below the Timofeev boundary. -/
theorem density_lower {s ε : ℝ} (B : ℝ) (hs : 2 ≤ s) (h4 : s ≤ 4)
    (hsc : x₀*s<c) (he : 0<ε) : ∀ᶠ N : ℕ in atTop, Even N →
      ∀ (q : ℕ) [Fact q.Prime], (firstFactor s-ε)*(∏ p ∈ activePrimes N q, localFactor p) ≤
        rosserDensity N q (seedLevel B N) := by
  obtain ⟨K,hK,hlocal⟩ := local_dimension_one
  obtain ⟨D₀,hD⟩ := rosser_first_interval hs h4 hK he
  have hx : 0<x₀ := by norm_num [x₀]
  have hpos : 0<x₀*s := mul_pos hx (by linarith)
  have hlim := (tendsto_rpow_atTop hpos).comp tendsto_natCast_atTop_atTop
  have hlim' := (tendsto_rpow_atTop hx).comp tendsto_natCast_atTop_atTop
  filter_upwards [seedLevel_covers B _ hsc hpos.le,hlim.eventually_ge_atTop (D₀:ℝ),
    hlim'.eventually_ge_atTop 2] with N hl h₁ h₂
  intro ev q inst
  let D := seedLevel B N
  let z := ⌈(D:ℝ)^(1/s)⌉₊
  change (D₀:ℝ) ≤ (N:ℝ)^(x₀*s) at h₁
  change (2:ℝ) ≤ (N:ℝ)^x₀ at h₂
  have hd : D₀ ≤ D := by exact_mod_cast h₁.trans hl
  have hpower := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg N) _) hl
    (by positivity : 0 ≤ 1/s)
  rw [←Real.rpow_mul (Nat.cast_nonneg N),show x₀*s*(1/s)=x₀ by field_simp [show s≠0 by linarith]] at hpower
  have hcut : (N:ℝ)^x₀ ≤ (z:ℝ) := hpower.trans (Nat.le_ceil _)
  have hz : 2 ≤ z := by exact_mod_cast h₂.trans hcut
  have hall (p : ℕ) (hp : p ∈ activePrimes N q) : (p:ℝ)<z := (active_mem hp).2.2.trans_le hcut
  have hsup : suzukiSupportedBelow (midpointSieve N q) z = activePrimes N q := by
    unfold suzukiSupportedBelow
    change (((activePrimes N q).prod id).primeFactors.filter _) = _
    rw [active_factors]
    exact filter_eq_self.mpr fun p hp => by exact_mod_cast hall p hp
  have hv : suzukiVProduct (midpointSieve N q) (z:ℝ) = ∏ p ∈ activePrimes N q, localFactor p := by
    unfold suzukiVProduct
    change (∏ p ∈ ((activePrimes N q).prod id).primeFactors.filter _, (1-localNu p)) = _
    rw [active_factors,filter_eq_self.mpr hall]
    exact prod_congr rfl fun p hp => by rw [localNu_prime (active_mem hp).1]; rfl
  have h := hD D hd (midpointSieve N q) (sieve_local hlocal N q) hz
  change (_-ε)*suzukiVProduct _ (z:ℝ) ≤ LinearSieve.lowerRosserSetDensitySum localNu D
    (suzukiSupportedBelow _ z) at h
  rwa [hv,hsup,←active_density ev] at h

#print axioms rosser_first_interval
#print axioms active_density
#print axioms density_lower
end
end MidpointSeed
