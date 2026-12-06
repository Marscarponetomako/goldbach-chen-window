import MidpointRectangleDensity
import MidpointEuler

/-! # Euler coefficient of the finite small-prime labels
SPDX-License-Identifier: MIT
-/
namespace MidpointDebit
open Finset Filter MidpointWindow
open scoped Topology Classical
noncomputable section

def smallLabelSum (P : Finset ℕ) (a b : ℕ→ℝ) : ℝ :=
  ∑ A∈P.powerset, (∏ p∈A, a p)*(∑ B∈(P\A).powerset, ∏ p∈B, b p)

theorem smallLabelSum_eq (P : Finset ℕ) (a b : ℕ→ℝ) :
    smallLabelSum P a b = ∏ p∈P, (a p+(1+b p)) := by
  unfold smallLabelSum
  rw [prod_add]
  simp_rw [prod_one_add]

def cutoffPrimes (K : ℕ) := (range (K+1)).filter Nat.Prime

def smallCoefficient (K : ℕ) : ℝ :=
  (∏ p∈cutoffPrimes K, (1-1/(p:ℝ)))^2 *
    smallLabelSum (cutoffPrimes K) (firstLabel K K) (secondLabel K)

private abbrev Odd := {p : ℕ // p.Prime ∧ 2<p}
private def oddBelow (K : ℕ) : Finset Odd :=
  (cutoffPrimes K).preimage Subtype.val (Set.injOn_of_injective Subtype.val_injective)

private theorem oddBelow_mem {p : Odd} {K : ℕ} : p∈oddBelow K ↔ p.val≤K := by
  simp [oddBelow,cutoffPrimes,p.property.1,Nat.lt_succ_iff]

/-- Exact finite Euler factor. The factor at 2 has only its second label. -/
theorem smallCoefficient_eq (K : ℕ) (hK : 2≤K) :
    smallCoefficient K = 1/(2*(∏ p∈oddBelow K, MidpointSeed.pairFactor p.val)) := by
  let P := cutoffPrimes K
  let g := fun p : ℕ => (1-1/(p:ℝ))^2*(firstLabel K K p+(1+secondLabel K p))
  have h₂ : 2∈P := mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.prime_two⟩
  have htwo : g 2=1/2 := by norm_num [g,firstLabel,secondLabel]
  have he (p : ℕ) (hp : p∈P.erase 2) : g p=(MidpointSeed.pairFactor p)⁻¹ := by
    obtain ⟨hn,hP⟩ := mem_erase.mp hp
    obtain ⟨hr,hpr⟩ := mem_filter.mp hP
    have hk := Nat.le_of_lt_succ (mem_range.mp hr)
    have h : (2:ℝ)<p := by exact_mod_cast (show 2<p by have := hpr.two_le; omega)
    have h₀ : 0<(p:ℝ) := by linarith
    have h₁ : 0<(p:ℝ)-1 := by linarith
    have h₃ : 0<(p:ℝ)-2 := by linarith
    have hne : 1-1/((p:ℝ)-1)^2≠0 := by
      have hsq : 1<((p:ℝ)-1)^2 := by nlinarith [sq_nonneg ((p:ℝ)-2)]
      exact (sub_pos.mpr ((div_lt_one (by positivity)).mpr hsq)).ne'
    rw [← one_div]
    apply (eq_div_iff (show MidpointSeed.pairFactor p≠0 from hne)).mpr
    simp only [g,firstLabel,secondLabel,labelWeight,hk,hn,not_lt.mpr hk,or_self,ite_true,ite_false,
      MidpointSeed.pairFactor]
    field_simp <;> ring
  have himg : (oddBelow K).image Subtype.val=P.erase 2 := by
    ext p; constructor
    · intro hm
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
      exact mem_erase.mpr ⟨v.property.2.ne',mem_filter.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le (oddBelow_mem.mp hv)),v.property.1⟩⟩
    · intro h
      obtain ⟨hn,hh⟩ := mem_erase.mp h
      obtain ⟨hr,hpr⟩ := mem_filter.mp hh
      let v : Odd := ⟨p,hpr,by have := hpr.two_le; omega⟩
      exact mem_image.mpr ⟨v,oddBelow_mem.mpr (Nat.le_of_lt_succ (mem_range.mp hr)),rfl⟩
  unfold smallCoefficient
  rw [smallLabelSum_eq,←prod_pow,←prod_mul_distrib]
  change (∏ p∈P, g p)=_
  rw [←mul_prod_erase P g h₂,htwo,prod_congr rfl he,prod_inv_distrib,←himg,
    prod_image (fun _ _ _ _ h => Subtype.val_injective h)]
  ring

/-- Coefficient after the relative 3/K loss tends to the sharp reference
constant. K tends to infinity only after both rectangle sides do. -/
theorem smallCoefficient_limit :
    Tendsto (fun K : ℕ => (1-3/(K:ℝ))*smallCoefficient K) atTop (𝓝 (1/(2*twinProduct))) := by
  have hnon : twinProduct<1 := by
    have h := MidpointSeed.pair_product_lower {3} (by intro p hp; simp at hp; subst p; decide)
    norm_num [MidpointSeed.pairFactor] at h
    linarith
  have hmul : Multipliable (fun p : Odd => MidpointSeed.pairFactor p.val) := by
    by_contra hn
    exact hnon.ne (tprod_eq_one_of_not_multipliable hn)
  have hsets : Tendsto oddBelow atTop atTop := tendsto_atTop_finset_of_monotone
    (fun _ _ h _ hp => oddBelow_mem.mpr ((oddBelow_mem.mp hp).trans h))
    (fun p => ⟨p.val,oddBelow_mem.mpr le_rfl⟩)
  have hprod : Tendsto (fun K => ∏ p∈oddBelow K, MidpointSeed.pairFactor p.val) atTop (𝓝 twinProduct) :=
    hmul.hasProd.comp hsets
  have h := (tendsto_const_nhds (x:=(1:ℝ))).div (hprod.const_mul 2) MidpointSeed.singular_constant_pos.ne'
  have ho := (tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_natCast_atTop_atTop.const_div_atTop (3:ℝ))
  rw [sub_zero] at ho
  have hh := ho.mul h
  rw [one_mul] at hh
  exact hh.congr' (by filter_upwards [eventually_ge_atTop (2:ℕ)] with K hK; rw [smallCoefficient_eq K hK]; rfl)

#print axioms smallLabelSum_eq
#print axioms smallCoefficient_eq
#print axioms smallCoefficient_limit
end
end MidpointDebit
