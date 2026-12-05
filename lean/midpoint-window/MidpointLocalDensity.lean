import MidpointTimofeev
import WorkbenchLocalProduct

/-!
# Local normalization for the midpoint Rosser lower sieve
SPDX-License-Identifier: MIT
-/
namespace MidpointSeed
open Finset Filter MidpointRows MidpointWindow
open scoped Classical Topology
noncomputable section

def oddCarrier (N : ℕ) := (smallPrimes N).filter (2 < ·)
def activePrimes (N q : ℕ) := (oddCarrier N).filter fun p => ¬p ∣ N*q
def localFactor (p : ℕ) : ℝ := 1-1/((p:ℝ)-1)
def correction (p : ℕ) : ℝ := ((p:ℝ)-1)/((p:ℝ)-2)
def pairFactor (p : ℕ) : ℝ := 1-1/((p:ℝ)-1)^2
def largeFactors (N : ℕ) := (N.primeFactors.filter (2 < ·)).filter (fun p : ℕ => (N:ℝ)^x₀ ≤ p)

theorem local_dimension_one :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ N q : ℕ, ∀ a b : ℝ, 2 ≤ a → a ≤ b →
    ∏ p ∈ (activePrimes N q).filter (fun p : ℕ => a ≤ (p:ℝ) ∧ (p:ℝ) < b),
      (localFactor p)⁻¹ ≤ Real.log b/Real.log a*(1+K/Real.log a) := by
  obtain ⟨K,hK,h⟩ := MidpointWorkbench.RoughFifthLocalProduct.exists_goldbach_inverse_interval_bound
  refine ⟨max 2 K,le_max_left ..,?_⟩
  intro N q a b ha hab
  let P := (activePrimes N q).filter (fun p : ℕ => a ≤ (p:ℝ) ∧ (p:ℝ) < b)
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ 2 < p := by
    have ho := (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1)
    exact ⟨(mem_filter.mp ho.1).2.1,ho.2⟩
  have h' := h P hP a b ha hab (fun p hp => (mem_filter.mp hp).2)
  have hl : 0 < Real.log a := Real.log_pos (by linarith)
  have hb : 0 < Real.log b := Real.log_pos (by linarith)
  exact h'.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (div_le_div_of_nonneg_right (le_max_right 2 K) hl.le)) (div_nonneg hb.le hl.le))

private theorem odd_factor {p : ℕ} (hp : 2 < p) :
    0 < localFactor p ∧ localFactor p*correction p=1 ∧
    (1-1/(p:ℝ))*pairFactor p=localFactor p := by
  have h : (2:ℝ)<p := by exact_mod_cast hp
  have hp₀ : (p:ℝ) ≠ 0 := by linarith
  have h₁ : (p:ℝ)-1 ≠ 0 := by linarith
  have h₂ : (p:ℝ)-2 ≠ 0 := by linarith
  unfold localFactor correction pairFactor
  refine ⟨sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith)),?_,?_⟩ <;>
    field_simp <;> ring

private theorem corr_cancel (P : Finset ℕ) (f g : ℕ → ℝ)
    (h : ∀ p ∈ P, f p*g p=1) : (∏ p ∈ P, f p)*(∏ p ∈ P, g p)=1 := by
  rw [←prod_mul_distrib]
  exact prod_eq_one h

/-- Exact finite factorization. The last product is over precisely those
odd primes dividing N which are above or at the strict sieve cutoff. -/
theorem local_normalization {N q : ℕ} [Fact q.Prime] (hN : 0 < N)
    (hq : q ∈ oddCarrier N) (hqn : ¬q ∣ N) :
    (∏ p ∈ activePrimes N q, localFactor p) * localFactor q =
      (∏ p ∈ oddCarrier N, (1-1/(p:ℝ))) * (∏ p ∈ oddCarrier N, pairFactor p) *
      (∏ p ∈ N.primeFactors.filter (2 < ·), correction p) *
      ∏ p ∈ largeFactors N, localFactor p := by
  let P := oddCarrier N
  let A := P.filter (fun p => ¬p ∣ N)
  let F := N.primeFactors.filter (2 < ·)
  let S := P.filter (fun p => p ∣ N)
  let T := largeFactors N
  have hp {p : ℕ} (h : p ∈ P) : p.Prime ∧ 2 < p :=
    ⟨(mem_filter.mp (mem_filter.mp h).1).2.1,(mem_filter.mp h).2⟩
  have hA : q ∈ A := mem_filter.mpr ⟨hq,hqn⟩
  have hactive : activePrimes N q = A.erase q := by
    ext p
    simp only [activePrimes,mem_filter,mem_erase,A]
    constructor
    · rintro ⟨h,hn⟩
      exact ⟨fun e => hn (e ▸ dvd_mul_left q N),h,fun hd => hn (dvd_mul_of_dvd_left hd q)⟩
    · rintro ⟨hne,h,hnd⟩
      refine ⟨h,fun hd => ?_⟩
      rcases (hp h).1.dvd_mul.mp hd with h'|h'
      · exact hnd h'
      · exact hne ((Nat.prime_dvd_prime_iff_eq (hp h).1 Fact.out).mp h')
  have hST : S = F.filter (fun p : ℕ => (p:ℝ) < (N:ℝ)^x₀) := by
    ext p
    change p ∈ (oddCarrier N).filter _ ↔ _
    simp only [oddCarrier,smallPrimes,F,mem_filter,mem_range,Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨⟨hr,hp,hz⟩,h2⟩,hd⟩
      exact ⟨⟨⟨hp,hd,hN.ne'⟩,h2⟩,hz⟩
    · rintro ⟨⟨⟨hp,hd,_⟩,h2⟩,hz⟩
      exact ⟨⟨⟨by have := Nat.le_of_dvd hN hd; omega,hp,hz⟩,h2⟩,hd⟩
  have hsplit : (∏ p ∈ S, correction p)*(∏ p ∈ T, correction p) = ∏ p ∈ F, correction p := by
    simpa only [hST,T,largeFactors,not_lt,F] using
      prod_filter_mul_prod_filter_not F (fun p : ℕ => (p:ℝ)<(N:ℝ)^x₀) correction
  have hsplit' : (∏ p ∈ S, localFactor p)*(∏ p ∈ A, localFactor p) = ∏ p ∈ P, localFactor p :=
    prod_filter_mul_prod_filter_not P (fun p => p ∣ N) _
  have hs := corr_cancel S localFactor correction (fun p ht => (odd_factor (hp (mem_filter.mp ht).1).2).2.1)
  have ht := corr_cancel T localFactor correction (fun p h => (odd_factor (mem_filter.mp (mem_filter.mp h).1).2).2.1)
  have hbase : (∏ p ∈ P, (1-1/(p:ℝ)))*(∏ p ∈ P, pairFactor p) = ∏ p ∈ P, localFactor p := by
    rw [←prod_mul_distrib]
    exact prod_congr rfl fun p h => (odd_factor (hp h).2).2.2
  change _ = (∏ p ∈ P, (1-1/(p:ℝ)))*(∏ p ∈ P, pairFactor p)*(∏ p ∈ F, correction p)*∏ p ∈ T, localFactor p
  rw [hactive,mul_comm _ (localFactor q),mul_prod_erase _ _ hA,hbase,←hsplit,←hsplit']
  linear_combination -(∏ p ∈ A, localFactor p) * (∏ p ∈ T, correction p) * (∏ p ∈ T, localFactor p) * hs -
    (∏ p ∈ A, localFactor p) * ht

/-- Eleven prime divisors above the cutoff would have product greater than N. -/
theorem card_largeFactors {N : ℕ} (hN : 2 ≤ N) : (largeFactors N).card ≤ 10 := by
  have hn : (1:ℝ) < N := by exact_mod_cast hN
  have hp : (0:ℝ) < N := by linarith
  have hsub : largeFactors N ⊆ N.primeFactors :=
    fun p h => (mem_filter.mp (mem_filter.mp h).1).1
  have hdvd : (largeFactors N).prod id ∣ N := dvd_trans
    (Finset.prod_dvd_prod_of_subset _ _ id hsub) (Nat.prod_primeFactors_dvd N)
  have hprod : ∏ p ∈ largeFactors N, (p:ℝ) ≤ N := by
    rw [←Nat.cast_prod]
    exact_mod_cast (Nat.le_of_dvd (show 0<N by omega) hdvd)
  have hl : ((N:ℝ)^x₀)^(largeFactors N).card ≤ (N:ℝ) := by
    have hh := Finset.prod_le_prod₀ (s := largeFactors N) (f := fun _ => (N:ℝ)^x₀)
      (g := fun p : ℕ => (p:ℝ)) (fun _ _ => Real.rpow_nonneg hp.le _)
      (fun p h => (mem_filter.mp h).2)
    simpa using hh.trans hprod
  by_contra! h
  have h11 := pow_le_pow_right₀ (Real.one_le_rpow hn.le (by norm_num [x₀] : 0 ≤ x₀))
    (show 11 ≤ (largeFactors N).card by omega)
  have hh : 1 < x₀*(11:ℕ) := by norm_num [x₀]
  have hh' := Real.rpow_lt_rpow_of_exponent_lt hn hh
  rw [Real.rpow_one,Real.rpow_mul hp.le,Real.rpow_natCast] at hh'
  linarith

/-- Relative loss from the omitted singular factors tends to zero. -/
theorem large_factor_retention {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, 1-ε ≤ ∏ p ∈ largeFactors N, localFactor p := by
  have hz := (tendsto_rpow_atTop (by norm_num [x₀] : 0 < x₀)).comp tendsto_natCast_atTop_atTop
  have hzsub : Tendsto (fun N : ℕ => (N:ℝ)^x₀-1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro v
    filter_upwards [hz.eventually_ge_atTop (v+1)] with N h
    change v+1 ≤ (N:ℝ)^x₀ at h
    linarith
  have hi := hzsub.inv_tendsto_atTop
  have hlim := (tendsto_const_nhds (x := (1:ℝ)) |>.sub hi).pow 10
  have hev : ∀ᶠ N : ℕ in atTop, 1-ε < (1-((N:ℝ)^x₀-1)⁻¹)^10 :=
    hlim.eventually_const_lt (by simpa using he)
  filter_upwards [hev,hz.eventually_ge_atTop 3,eventually_ge_atTop (2:ℕ)] with N ha hz hN
  let z := (N:ℝ)^x₀
  have hz' : 3 ≤ z := hz
  have hb : 0 ≤ 1-(z-1)⁻¹ := by
    have := inv_anti₀ (by norm_num : (0:ℝ)<1) (show 1 ≤ z-1 by linarith)
    simp only [inv_one] at this; linarith
  have h1 : 1-(z-1)⁻¹ ≤ 1 := sub_le_self _ (inv_nonneg.mpr (by linarith))
  calc
    _ ≤ (1-(z-1)⁻¹)^10 := ha.le
    _ ≤ (1-(z-1)⁻¹)^(largeFactors N).card := pow_le_pow_of_le_one hb h1 (card_largeFactors hN)
    _ = ∏ _ ∈ largeFactors N, (1-(z-1)⁻¹) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hb) (fun p ht => by
      have hzp : z ≤ p := (mem_filter.mp ht).2
      simpa only [localFactor,one_div] using sub_le_sub_left
        (inv_anti₀ (by linarith : 0 < z-1) (by linarith : z-1 ≤ (p:ℝ)-1)) 1)

#print axioms local_dimension_one
#print axioms local_normalization
#print axioms card_largeFactors
#print axioms large_factor_retention
end
end MidpointSeed
