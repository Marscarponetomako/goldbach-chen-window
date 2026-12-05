import MidpointRosser

/-!
# Progression errors for the actual midpoint sample
Copyright 2026 Yanhao Huang and Contributors from the Goldbach Open Conjecture.
SPDX-License-Identifier: MIT
-/

namespace MidpointSeed
open Finset MidpointRows MidpointWindow
open scoped Classical
noncomputable section

def primeClass (N m : ℕ) (a : ZMod m) : ℝ :=
  ((range (N+1)).filter (fun n => (N-n).Prime ∧ inWindow N (N-n) ∧
    ((N-n : ℕ) : ZMod m) = a)).card

def primeResidue (N q d : ℕ) (h : q.Coprime d) (b : ZMod q) : ZMod (q*d) :=
  (ZMod.chineseRemainder h).symm ((N:ZMod q)-b,(N:ZMod d))

private theorem crt_eq {N q d n : ℕ} (h : q.Coprime d) (hn : n ≤ N) (b : ZMod q) :
    (((N-n:ℕ):ZMod (q*d)) = primeResidue N q d h b) ↔
      (n:ZMod q) = b ∧ d ∣ n := by
  unfold primeResidue
  rw [RingEquiv.eq_symm_apply, map_natCast, Prod.ext_iff]
  change (((N-n : ℕ):ZMod q) = (N:ZMod q)-b ∧ ((N-n : ℕ):ZMod d) = N) ↔ _
  simp only [Nat.cast_sub hn,sub_right_inj,sub_eq_self, ZMod.natCast_eq_zero_iff]

theorem compatible_residue {N q d : ℕ} [Fact q.Prime] (h : q.Coprime d) (hd : N.Coprime d)
    {b : ZMod q} (hb : b ∈ allowed N q) : IsUnit (primeResidue N q d h b) := by
  have hne := (mem_erase.mp hb).1
  have h₁ : IsUnit ((N:ZMod q)-b) := isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have h₂ := (ZMod.isUnit_iff_coprime N d).mpr hd
  exact (Prod.isUnit_iff.mpr ⟨h₁,h₂⟩).map (ZMod.chineseRemainder h).symm.toRingHom

theorem slice_eq_classes (N q d : ℕ) [Fact q.Prime] (h : q.Coprime d) :
    sliceCount N q d = ∑ b ∈ allowed N q, primeClass N (q*d) (primeResidue N q d h b) := by
  let s := (range (N+1)).filter (fun n => (N-n).Prime ∧ inWindow N (N-n) ∧ d ∣ n)
  have heq : (sample N q).filter (fun n => d ∣ n) = s.filter (fun n : ℕ => (n:ZMod q) ∈ allowed N q) := by
    ext n; simp [s,sample,and_assoc,and_left_comm,and_comm]
  have hf (b : ZMod q) : (s.filter (fun n : ℕ => (n:ZMod q) = b)) =
      (range (N+1)).filter (fun n => (N-n).Prime ∧ inWindow N (N-n) ∧
        ((N-n : ℕ):ZMod (q*d)) = primeResidue N q d h b) := by
    ext n
    by_cases hn : n ≤ N
    · simp [s,crt_eq h hn,and_assoc,and_comm,and_left_comm]
    · have hr : n ∉ range (N+1) := by simp; omega
      simp [s,hr]
  have hs := Finset.sum_card_fiberwise_eq_card_filter s (allowed N q) (fun n : ℕ => (n:ZMod q))
  unfold sliceCount primeClass
  rw [heq, ← hs]
  simp_rw [hf]
  push_cast
  rfl

/-- All complements in this sample are coprime to Nq. In particular no
non-reduced class contributes an omitted error. -/
theorem sample_coprime {N q n : ℕ} [Fact q.Prime] (hN : 2 ≤ N) (hn : n ∈ sample N q) :
    n.Coprime (N*q) := by
  obtain ⟨hr,hp,hw,hb⟩ := mem_filter.mp hn
  have hnN : n ≤ N := by have := mem_range.mp hr; omega
  have hpos : 0 < n := Nat.pos_of_ne_zero (by
    intro e
    have hH : H N ≤ N := Nat.ceil_le.mpr (by
      calc (N:ℝ)^theta ≤ (N:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le
              (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num [theta])
           _ = _ := Real.rpow_one _)
    have hH' : (H N:ℝ) ≤ N := by exact_mod_cast hH
    have hu := hw.2
    simp only [e,Nat.sub_zero] at hu
    have : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    linarith)
  have hl := hw.1
  rw [Nat.cast_sub hnN] at hl
  have hnlt : n < N-n := by
    have hz : (0:ℝ) ≤ H N := by positivity
    exact_mod_cast (show (n:ℝ) < ((N-n:ℕ):ℝ) by rw [Nat.cast_sub hnN]; linarith)
  apply Nat.coprime_mul_iff_right.mpr
  constructor
  · by_contra! he
    obtain ⟨p,hpr,hpn,hpN⟩ := Nat.Prime.not_coprime_iff_dvd.mp he
    have heq := (Nat.prime_dvd_prime_iff_eq hpr hp).mp (Nat.dvd_sub hpN hpn)
    exact (not_lt_of_ge (Nat.le_of_dvd hpos (heq ▸ hpn))) hnlt
  · apply Nat.Coprime.symm
    apply (Fact.out : q.Prime).coprime_iff_not_dvd.mpr
    intro hq
    have he := (ZMod.natCast_eq_zero_iff n q).mpr hq
    have hχ := (mem_filter.mp (mem_erase.mp hb).2).2
    rw [he] at hχ
    simp at hχ

/-- Localizing a short-interval distribution estimate to the allowed
classes costs their cardinality, including all non-coprime moduli in the
original unweighted sum. -/
theorem seedError_of_AP (N q D : ℕ) [Fact q.Prime] (hN : 2 ≤ N)
    (E : ℕ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hAP : ∀ d < D, d.Coprime (N*q) → ∀ a : ZMod (q*d), IsUnit a →
      |primeClass N (q*d) a - primeMass N/((q*d).totient:ℝ)| ≤ E (q*d)) :
    seedError N q D ≤ ((allowed N q).card:ℝ)*(∑ d ∈ range D, E (q*d)) := by
  apply (modulus_errors N q D).trans
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro d hd
  by_cases hc : d.Coprime (N*q)
  · obtain ⟨hdN,hdq⟩ := Nat.coprime_mul_iff_right.mp hc
    let h := hdq.symm
    have hmodel : modelCount N q d = ∑ _b ∈ allowed N q, primeMass N/((q*d).totient:ℝ) := by
      unfold modelCount
      rw [ite_eq_left hc]
      simp only [Nat.totient_mul h, Nat.totient_prime (Fact.out : q.Prime),
        Nat.cast_mul, sum_const, nsmul_eq_mul]
      ring
    rw [slice_eq_classes _ _ _ h,hmodel,← sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    have hx := sum_le_sum (s := allowed N q) (fun b hb => hAP d (mem_range.mp hd) hc
      (primeResidue N q d h b) (compatible_residue h hdN.symm hb))
    simpa using hx
  · have hem : (sample N q).filter (fun n => d ∣ n) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro n hn
      obtain ⟨hs,hdiv⟩ := mem_filter.mp hn
      exact hc ((sample_coprime hN hs).of_dvd_left hdiv)
    unfold sliceCount modelCount
    rw [hem,ite_eq_right hc]
    simp only [card_empty, Nat.cast_zero, sub_self, abs_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (hE _)

#print axioms slice_eq_classes
#print axioms compatible_residue
#print axioms seedError_of_AP

end
end MidpointSeed
