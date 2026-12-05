import WorkbenchSuzuki01

/-! Apache-2.0. Selected from the Goldbach workbench at 064e51fa1ca0f23779381a45da25e4ec4f2944fb. See LICENSE-workbench.txt. -/

-- Source: MathlibNt.SieveTheory.LinearSieve.Rosser.LowerRosserSuzukiActualBridge
section

open scoped Classical BigOperators
open Finset

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple

noncomputable def suzukiSupportedBelowList (S : BoundingSieve) (z : ℕ) : List ℕ :=
  (suzukiSupportedBelow S z).sort (· ≤ ·)

@[simp] theorem suzukiSupportedBelowList_toFinset (S : BoundingSieve) (z : ℕ) :
    (suzukiSupportedBelowList S z).toFinset = suzukiSupportedBelow S z := by
  exact Finset.sort_toFinset _ _

private theorem foldr_insert_empty_eq_toFinset : ∀ qs : List ℕ,
    qs.foldr insert ∅ = qs.toFinset
  | [] => by simp
  | q :: qs => by simp [foldr_insert_empty_eq_toFinset qs]

private theorem lowerRosserBoundaryAccum_list_expansion
    (nu : ℕ → ℝ) (D : ℕ) : ∀ qs : List ℕ,
    qs.Nodup → qs.Pairwise (· < ·) →
    lowerRosserBoundaryAccum nu D ∅ qs =
      ∑ q ∈ qs.toFinset,
        nu q * (∏ r ∈ qs.toFinset.filter (fun r => r < q), (1 - nu r)) *
          lowerRosserBoundaryMass nu D q
            (qs.toFinset.filter (fun r => q < r))
  | [], _, _ => by simp [lowerRosserBoundaryAccum]
  | q :: qs, hnodup, hsorted => by
      have hn := List.nodup_cons.mp hnodup
      have hs := List.pairwise_cons.mp hsorted
      rw [lowerRosserBoundaryAccum,
        lowerRosserBoundaryAccum_list_expansion nu D qs hn.2 hs.2]
      have hqnot : q ∉ qs.toFinset := by simpa using hn.1
      simp only [List.toFinset_cons]
      have hlt : ∀ r ∈ qs.toFinset, q < r := by
        intro r hr
        exact hs.1 r (by simpa using hr)
      have hqPrefix : (insert q qs.toFinset).filter (fun r => r < q) = ∅ := by
        ext r
        simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨rfl | hr, hrq⟩
          · omega
          · exact False.elim ((Nat.not_lt_of_ge (hlt r hr).le) hrq)
        · intro h
          simp at h
      have hqSuffix : (insert q qs.toFinset).filter (fun r => q < r) = qs.toFinset := by
        ext r
        simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨rfl | hr, hqr⟩
          · omega
          · exact hr
        · intro hr
          exact ⟨Or.inr hr, hlt r hr⟩
      rw [Finset.sum_insert hqnot, hqPrefix, hqSuffix,
        foldr_insert_empty_eq_toFinset]
      simp only [Finset.prod_empty]
      have htail :
          (∑ r ∈ qs.toFinset,
            nu r * (∏ a ∈ (insert q qs.toFinset).filter (fun a => a < r),
              (1 - nu a)) *
              lowerRosserBoundaryMass nu D r
                ((insert q qs.toFinset).filter (fun a => r < a))) =
          (1 - nu q) *
            ∑ r ∈ qs.toFinset,
              nu r * (∏ a ∈ qs.toFinset.filter (fun a => a < r), (1 - nu a)) *
                lowerRosserBoundaryMass nu D r
                  (qs.toFinset.filter (fun a => r < a)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r hr
        have hqr := hlt r hr
        have hqnotPrefix : q ∉ qs.toFinset.filter (fun a => a < r) := by simp [hn.1]
        have hprefix :
            (insert q qs.toFinset).filter (fun a => a < r) =
              insert q (qs.toFinset.filter (fun a => a < r)) := by
          ext a
          simp only [mem_filter, mem_insert]
          constructor
          · rintro ⟨rfl | ha, har⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨ha, har⟩
          · rintro (rfl | ⟨ha, har⟩)
            · exact ⟨Or.inl rfl, hqr⟩
            · exact ⟨Or.inr ha, har⟩
        have hsuffix :
            (insert q qs.toFinset).filter (fun a => r < a) =
              qs.toFinset.filter (fun a => r < a) := by
          ext a
          simp only [mem_filter, mem_insert]
          constructor
          · rintro ⟨rfl | ha, hra⟩
            · exact False.elim ((Nat.not_lt_of_ge hqr.le) hra)
            · exact ⟨ha, hra⟩
          · rintro ⟨ha, hra⟩
            exact ⟨Or.inr ha, hra⟩
        rw [hprefix, hsuffix, Finset.prod_insert hqnotPrefix]
        ring
      rw [htail]
      ring

private theorem lowerRosserBoundaryMass_eq_sum_chains
    (nu : ℕ → ℝ) {D q : ℕ} {P : Finset ℕ}
    (hqP : q ∉ P) (hqprime : q.Prime) (hqmin : ∀ p ∈ P, q ≤ p) :
    lowerRosserBoundaryMass nu D q P =
      ∑ l ∈ lowerRosserBoundaryChains D q P, (l.map nu).prod := by
  unfold lowerRosserBoundaryMass
  rw [← sum_lowerRosserBoundary_eq_sum_chains D q P nu]
  apply Finset.sum_congr
  · apply Finset.filter_congr
    intro s hs
    have hsub : s ⊆ P := Finset.mem_powerset.mp hs
    exact (lowerRosserBoundarySet_iff_cube_le
      (fun h => hqP (hsub h)) hqprime
      (fun p hp => hqmin p (hsub hp))).symm
  · intro s hs
    rfl

theorem lowerRosserBoundaryMass_eq_sum_fixedPairDepth0Density
    (nu : ℕ → ℝ) {D q : ℕ} {P : Finset ℕ}
    (hqP : q ∉ P) (hqprime : q.Prime) (hqmin : ∀ p ∈ P, q ≤ p) :
    lowerRosserBoundaryMass nu D q P =
      ∑ k ∈ Finset.range (P.card + 1),
        lowerRosserBoundaryChainsFixedPairDepth0Density nu D q P k := by
  rw [lowerRosserBoundaryMass_eq_sum_chains nu hqP hqprime hqmin]
  unfold lowerRosserBoundaryChainsFixedPairDepth0Density
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l hl
  obtain ⟨k, hk, huniq⟩ := lowerRosserBoundaryChains_exists_unique_depth hl
  obtain ⟨hnodup, _, hlsub, _⟩ :=
    (mem_lowerRosserBoundaryChains_iff hqP hqprime hqmin).mp hl
  have hlenle : l.length ≤ P.card := by
    rw [← List.toFinset_card_of_nodup hnodup]
    exact Finset.card_le_card hlsub
  have hkRange : k ∈ Finset.range (P.card + 1) := by
    simp only [Finset.mem_range]
    omega
  rw [Finset.sum_eq_single k]
  · simp [hk]
  · intro j hj hjk
    simp only [ite_eq_right_iff]
    intro hjlen
    exact False.elim (hjk (huniq j hjlen))
  · intro hknot
    exact False.elim (hknot hkRange)

theorem lowerRosserBoundaryAccum_supportedBelow_eq_primeSum
    (S : BoundingSieve) (D z : ℕ) :
    lowerRosserBoundaryAccum S.nu D ∅ (suzukiSupportedBelowList S z) =
      ∑ q ∈ suzukiSupportedBelow S z,
        S.nu q * sourceDiscreteEuler S q *
          lowerRosserBoundaryMass S.nu D q
            ((suzukiSupportedBelow S z).filter (fun r => q < r)) := by
  classical
  rw [lowerRosserBoundaryAccum_list_expansion S.nu D
    (suzukiSupportedBelowList S z)
    (Finset.sort_nodup _ _) (Finset.sortedLT_sort _).pairwise,
    suzukiSupportedBelowList_toFinset]
  apply Finset.sum_congr rfl
  intro q hq
  have hqz : q < z := (Finset.mem_filter.mp hq).2
  apply congrArg (fun x : ℝ => S.nu q * x *
    lowerRosserBoundaryMass S.nu D q
      ((suzukiSupportedBelow S z).filter (fun r => q < r)))
  unfold sourceDiscreteEuler
  apply Finset.prod_congr
  · unfold suzukiSupportedBelow
    ext r
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hrS, hrz⟩, hrq⟩
      exact ⟨hrS, hrq⟩
    · rintro ⟨hrS, hrq⟩
      exact ⟨⟨hrS, hrq.trans hqz⟩, hrq⟩
  · intro r hr
    rfl

noncomputable def lowerSuzukiUnnormalizedLayer
    (S : BoundingSieve) (D z k : ℕ) : ℝ :=
  ∑ q ∈ suzukiSupportedBelow S z,
    S.nu q * sourceDiscreteEuler S q * lowerSuzukiDiscreteKernel S D z k q

theorem ceilDiv_ceilDiv_eq {D a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (D ⌈/⌉ a) ⌈/⌉ b = D ⌈/⌉ (a * b) := by
  apply Nat.le_antisymm
  · apply (ceilDiv_le_iff_le_mul hb).2
    apply (ceilDiv_le_iff_le_mul ha).2
    rw [← mul_assoc]
    exact (ceilDiv_le_iff_le_mul (Nat.mul_pos ha hb)).1 le_rfl
  · apply (ceilDiv_le_iff_le_mul (Nat.mul_pos ha hb)).2
    rw [mul_assoc]
    exact (ceilDiv_le_iff_le_mul ha).1
      ((ceilDiv_le_iff_le_mul hb).1 le_rfl)

private theorem lowerRosserEvenBoundaryLayerMass_succ_pair
    (S : BoundingSieve) (k D z : ℕ) :
    lowerRosserEvenBoundaryLayerMass S (k + 1) D z =
      ∑ p₀ ∈ suzukiSupportedBelow S z,
        S.nu p₀ *
          ∑ p₁ ∈ (suzukiSupportedBelow S p₀).filter
              (fun p₁ => p₁ ^ 3 < D ⌈/⌉ p₀),
            S.nu p₁ * lowerRosserEvenBoundaryLayerMass S k
              ((D ⌈/⌉ p₀) ⌈/⌉ p₁) p₁ := by
  unfold lowerRosserEvenBoundaryLayerMass
  rw [show 2 * (k + 1 + 1) = (2 * k + 2) + 2 by omega,
    lowerRosserBoundaryLayerMass]
  simp only [if_neg (show ¬ Odd (2 * k + 2 + 2) from
    Nat.not_odd_iff_even.mpr
      (show Even (2 * k + 2 + 2) from ⟨k + 2, by omega⟩))]
  apply Finset.sum_congr rfl
  intro p₀ hp₀
  congr 1
  rw [show 2 * k + 2 + 1 = (2 * k + 1) + 2 by omega,
    lowerRosserBoundaryLayerMass]
  simp only [if_pos (show Odd (2 * k + 1 + 2) from ⟨k + 1, by omega⟩)]
  rfl

theorem lowerRosserEvenBoundaryLayerMass_eq_unnormalizedLayer
    (S : BoundingSieve) (D z k : ℕ) (hzD : z ≤ D) :
    lowerRosserEvenBoundaryLayerMass S k D z =
      lowerSuzukiUnnormalizedLayer S D z k := by
  induction k using Nat.strong_induction_on generalizing D z with
  | ind k ih =>
      cases k with
      | zero =>
          classical
          unfold lowerRosserEvenBoundaryLayerMass lowerSuzukiUnnormalizedLayer
          simp only [lowerRosserBoundaryLayerMass, if_neg (by norm_num : ¬ Odd 2)]
          simp_rw [Finset.mul_sum]
          have hreindex :
              (∑ p ∈ suzukiSupportedBelow S z,
                ∑ q ∈ (suzukiSupportedBelow S p).filter
                    (fun q => D ⌈/⌉ p ≤ q ^ 3),
                  S.nu p * (S.nu q * sourceDiscreteEuler S q)) =
              ∑ p ∈ suzukiSupportedBelow S z,
                ∑ q ∈ (suzukiSupportedBelow S z).filter
                    (fun q => q < p ∧ D ⌈/⌉ p ≤ q ^ 3),
                  S.nu p * (S.nu q * sourceDiscreteEuler S q) := by
            apply Finset.sum_congr rfl
            intro p hp
            apply Finset.sum_congr
            · ext q
              simp only [suzukiSupportedBelow, Finset.mem_filter]
              constructor
              · rintro ⟨⟨hqS, hqp⟩, hDq⟩
                exact ⟨⟨hqS, hqp.trans (Finset.mem_filter.mp hp).2⟩, hqp, hDq⟩
              · rintro ⟨⟨hqS, hqz⟩, hqp, hDq⟩
                exact ⟨⟨hqS, hqp⟩, hDq⟩
            · intro q hq
              rfl
          rw [hreindex]
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro q hq
          have hqprime : q.Prime :=
            Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
          have hqnot : q ∉ (suzukiSupportedBelow S z).filter (fun p => q < p) := by simp
          have hqmin : ∀ p ∈ (suzukiSupportedBelow S z).filter (fun p => q < p), q ≤ p := by
            intro p hp
            exact (Finset.mem_filter.mp hp).2.le
          rw [lowerSuzukiDiscreteKernel,
            lowerRosserBoundaryChainsFixedPairDepth0Density_zero
              S.nu hqnot hqprime hqmin]
          have hcarrier :
              (suzukiSupportedBelow S z).filter
                  (fun p => q < p ∧ D ⌈/⌉ p ≤ q ^ 3) =
                ((suzukiSupportedBelow S z).filter (fun p => q < p)).filter
                  (fun p => p < D ∧ D ≤ p * q ^ 3) := by
            ext p
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hpSupport, hqp, hceil⟩
              have hp0 : 0 < p := (Nat.prime_of_mem_primeFactors
                (Finset.mem_filter.mp hpSupport).1).pos
              have hpD : p < D :=
                (Finset.mem_filter.mp hpSupport).2.trans_le hzD
              exact ⟨⟨hpSupport, hqp⟩, hpD,
                (ceilDiv_le_iff_le_mul hp0).1 hceil⟩
            · rintro ⟨⟨hpSupport, hqp⟩, hpD, hmul⟩
              have hp0 : 0 < p := (Nat.prime_of_mem_primeFactors
                (Finset.mem_filter.mp hpSupport).1).pos
              exact ⟨hpSupport, hqp, (ceilDiv_le_iff_le_mul hp0).2 hmul⟩
          rw [← Finset.sum_filter, hcarrier, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro p hp
          ring
      | succ k =>
          classical
          rw [lowerRosserEvenBoundaryLayerMass_succ_pair]
          have hleft :
              (∑ p₀ ∈ suzukiSupportedBelow S z,
                S.nu p₀ *
                  ∑ p₁ ∈ (suzukiSupportedBelow S p₀).filter
                      (fun p₁ => p₁ ^ 3 < D ⌈/⌉ p₀),
                    S.nu p₁ * lowerRosserEvenBoundaryLayerMass S k
                      ((D ⌈/⌉ p₀) ⌈/⌉ p₁) p₁) =
              ∑ p₀ ∈ suzukiSupportedBelow S z,
                S.nu p₀ *
                  ∑ p₁ ∈ (suzukiSupportedBelow S p₀).filter
                      (fun p₁ => p₁ ^ 3 < D ⌈/⌉ p₀),
                    S.nu p₁ * lowerSuzukiUnnormalizedLayer S
                      (D ⌈/⌉ (p₀ * p₁)) p₁ k := by
            apply Finset.sum_congr rfl
            intro p₀ hp₀
            congr 1
            apply Finset.sum_congr rfl
            intro p₁ hp₁
            have hp₀pos : 0 < p₀ := (Nat.prime_of_mem_primeFactors
              (Finset.mem_filter.mp hp₀).1).pos
            have hp₁prime : p₁.Prime := Nat.prime_of_mem_primeFactors
              (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).1
            have hp₁bound : p₁ ≤ (D ⌈/⌉ p₀) ⌈/⌉ p₁ := by
              by_contra hn
              have hceil : (D ⌈/⌉ p₀) ⌈/⌉ p₁ ≤ p₁ :=
                (Nat.lt_of_not_ge hn).le
              have hsmall := (ceilDiv_le_iff_le_mul hp₁prime.pos).1 hceil
              have hlarge := (Finset.mem_filter.mp hp₁).2
              nlinarith [hp₁prime.two_le]
            rw [ih k (Nat.lt_succ_self k) ((D ⌈/⌉ p₀) ⌈/⌉ p₁) p₁ hp₁bound,
              ceilDiv_ceilDiv_eq hp₀pos hp₁prime.pos]
          rw [hleft]
          have hcanonical :
              (∑ p₀ ∈ suzukiSupportedBelow S z,
                S.nu p₀ *
                  ∑ p₁ ∈ (suzukiSupportedBelow S p₀).filter
                      (fun p₁ => p₁ ^ 3 < D ⌈/⌉ p₀),
                    S.nu p₁ * lowerSuzukiUnnormalizedLayer S
                      (D ⌈/⌉ (p₀ * p₁)) p₁ k) =
              ∑ p₀ ∈ suzukiSupportedBelow S z,
                S.nu p₀ *
                  ∑ p₁ ∈ (suzukiSupportedBelow S z).filter
                      (fun p₁ => p₁ < p₀ ∧ p₀ * p₁ ^ 3 < D),
                    S.nu p₁ *
                      ∑ q ∈ (suzukiSupportedBelow S z).filter (fun q => q < p₁),
                        S.nu q * sourceDiscreteEuler S q *
                          lowerSuzukiDiscreteKernel S (D ⌈/⌉ (p₀ * p₁)) p₁ k q := by
            apply Finset.sum_congr rfl
            intro p₀ hp₀
            have hp₀z : p₀ < z := (Finset.mem_filter.mp hp₀).2
            have hp₀pos : 0 < p₀ := (Nat.prime_of_mem_primeFactors
              (Finset.mem_filter.mp hp₀).1).pos
            apply congrArg (fun x : ℝ => S.nu p₀ * x)
            apply Finset.sum_congr
            · apply Finset.ext
              intro p₁
              simp only [Finset.mem_filter, suzukiSupportedBelow]
              have hcut : p₁ ^ 3 < D ⌈/⌉ p₀ ↔ p₀ * p₁ ^ 3 < D := by
                rw [← not_le, ceilDiv_le_iff_le_mul hp₀pos]
                omega
              constructor
              · rintro ⟨⟨hp₁S, hp₁p₀⟩, hceil⟩
                exact ⟨⟨hp₁S, hp₁p₀.trans hp₀z⟩, hp₁p₀, hcut.mp hceil⟩
              · rintro ⟨⟨hp₁S, hp₁z⟩, hp₁p₀, hprod⟩
                exact ⟨⟨hp₁S, hp₁p₀⟩, hcut.mpr hprod⟩
            · intro p₁ hp₁
              have hp₁p₀ : p₁ < p₀ := (Finset.mem_filter.mp hp₁).2.1
              have hp₁z : p₁ < z :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2
              unfold lowerSuzukiUnnormalizedLayer
              apply congrArg (fun x : ℝ => S.nu p₁ * x)
              apply Finset.sum_congr
              · apply Finset.ext
                intro q
                simp only [Finset.mem_filter, suzukiSupportedBelow]
                constructor
                · intro hq
                  rcases hq with ⟨hqS, hqp₁⟩
                  exact ⟨⟨hqS, hqp₁.trans hp₁z⟩, hqp₁⟩
                · intro hq
                  rcases hq with ⟨⟨hqS, hqz⟩, hqp₁⟩
                  exact ⟨hqS, hqp₁⟩
              · intro q hq
                rfl
          rw [hcanonical]
          unfold lowerSuzukiUnnormalizedLayer
          have hswapInner (p₀ : ℕ) :
              (∑ p₁ ∈ (suzukiSupportedBelow S z).filter
                    (fun p₁ => p₁ < p₀ ∧ p₀ * p₁ ^ 3 < D),
                S.nu p₁ *
                  ∑ q ∈ (suzukiSupportedBelow S z).filter (fun q => q < p₁),
                    S.nu q * sourceDiscreteEuler S q *
                      lowerSuzukiDiscreteKernel S (D ⌈/⌉ (p₀ * p₁)) p₁ k q) =
              ∑ q ∈ (suzukiSupportedBelow S z).filter (fun q => q < p₀),
                S.nu q * sourceDiscreteEuler S q *
                  ∑ p₁ ∈ ((suzukiSupportedBelow S z).filter
                      (fun p => q < p)).filter
                      (fun p₁ => p₁ < p₀ ∧ p₀ * p₁ ^ 3 < D),
                    S.nu p₁ *
                      lowerSuzukiDiscreteKernel S (D ⌈/⌉ (p₀ * p₁)) p₁ k q := by
            calc
              _ = ∑ p₁ ∈ (suzukiSupportedBelow S z).filter
                      (fun p₁ => p₁ < p₀ ∧ p₀ * p₁ ^ 3 < D),
                    ∑ q ∈ (suzukiSupportedBelow S z).filter (fun q => q < p₁),
                      S.nu p₁ * (S.nu q * sourceDiscreteEuler S q *
                        lowerSuzukiDiscreteKernel S (D ⌈/⌉ (p₀ * p₁)) p₁ k q) := by
                  simp_rw [Finset.mul_sum]
              _ = ∑ q ∈ (suzukiSupportedBelow S z).filter (fun q => q < p₀),
                    ∑ p₁ ∈ ((suzukiSupportedBelow S z).filter
                        (fun p => q < p)).filter
                        (fun p₁ => p₁ < p₀ ∧ p₀ * p₁ ^ 3 < D),
                      S.nu p₁ * (S.nu q * sourceDiscreteEuler S q *
                        lowerSuzukiDiscreteKernel S (D ⌈/⌉ (p₀ * p₁)) p₁ k q) := by
                  apply Finset.sum_comm'
                  intro p₁ q
                  simp only [Finset.mem_filter]
                  constructor
                  · rintro ⟨⟨hp₁z, hp₁p₀, hcut⟩, hqz, hqp₁⟩
                    exact ⟨⟨⟨hp₁z, hqp₁⟩, hp₁p₀, hcut⟩,
                      hqz, hqp₁.trans hp₁p₀⟩
                  · rintro ⟨⟨⟨hp₁z, hqp₁⟩, hp₁p₀, hcut⟩, hqz, hqp₀⟩
                    exact ⟨⟨hp₁z, hp₁p₀, hcut⟩, hqz, hqp₁⟩
              _ = _ := by
                  apply Finset.sum_congr rfl
                  intro q hq
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro p₁ hp₁
                  ring
          simp_rw [hswapInner]
          have hright :
              (∑ q ∈ suzukiSupportedBelow S z,
                S.nu q * sourceDiscreteEuler S q *
                  lowerSuzukiDiscreteKernel S D z (k + 1) q) =
              ∑ q ∈ suzukiSupportedBelow S z,
                S.nu q * sourceDiscreteEuler S q *
                  ∑ p₀ ∈ (suzukiSupportedBelow S z).filter (fun p => q < p),
                    ∑ p₁ ∈ ((suzukiSupportedBelow S z).filter
                        (fun p => q < p)).filter
                        (fun p₁ => p₁ < p₀ ∧ p₀ * p₁ ^ 3 < D),
                      S.nu p₀ * S.nu p₁ *
                        lowerSuzukiDiscreteKernel S (D ⌈/⌉ (p₀ * p₁)) p₁ k q := by
            apply Finset.sum_congr rfl
            intro q hq
            rw [lowerSuzukiDiscreteKernel_succ S hq k]
          rw [hright]
          calc
            _ = ∑ p₀ ∈ suzukiSupportedBelow S z,
                  ∑ q ∈ (suzukiSupportedBelow S z).filter (fun q => q < p₀),
                    S.nu p₀ * (S.nu q * sourceDiscreteEuler S q *
                      ∑ p₁ ∈ ((suzukiSupportedBelow S z).filter
                          (fun p => q < p)).filter
                          (fun p₁ => p₁ < p₀ ∧ p₀ * p₁ ^ 3 < D),
                        S.nu p₁ * lowerSuzukiDiscreteKernel S
                          (D ⌈/⌉ (p₀ * p₁)) p₁ k q) := by
                simp_rw [Finset.mul_sum]
            _ = ∑ q ∈ suzukiSupportedBelow S z,
                  ∑ p₀ ∈ (suzukiSupportedBelow S z).filter (fun p => q < p),
                    S.nu p₀ * (S.nu q * sourceDiscreteEuler S q *
                      ∑ p₁ ∈ ((suzukiSupportedBelow S z).filter
                          (fun p => q < p)).filter
                          (fun p₁ => p₁ < p₀ ∧ p₀ * p₁ ^ 3 < D),
                        S.nu p₁ * lowerSuzukiDiscreteKernel S
                          (D ⌈/⌉ (p₀ * p₁)) p₁ k q) := by
                apply Finset.sum_comm'
                intro p₀ q
                simp only [Finset.mem_filter]
                tauto
            _ = _ := by
                apply Finset.sum_congr rfl
                intro q hq
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro p₀ hp₀
                simp_rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro p₁ hp₁
                ring

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiFiniteContinuousLayers
section

/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nous Research
-/

namespace MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers

open MeasureTheory intervalIntegral
open scoped Interval

def sourceEpsilon (n : ℕ) : ℕ := n % 2

@[simp] theorem sourceEpsilon_even {n : ℕ} (h : Even n) : sourceEpsilon n = 0 := by
  exact Nat.even_iff.mp h

noncomputable def dPowDensity (κ t : ℝ) : ℝ := κ * t ^ (κ - 1)

def baseLower (β s : ℝ) : ℝ := min s (β + 1)

def recursionLower (β s : ℝ) (n : ℕ) : ℝ :=
  min (max s (β + sourceEpsilon n)) (β + n)

noncomputable def suzukiLayer (κ β : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, s => (s ^ κ)⁻¹ *
      ∫ t in baseLower β s..(β + 1), dPowDensity κ t
  | n + 2, s => (s ^ κ)⁻¹ *
      ∫ t in recursionLower β s (n + 2)..(β + (n + 2)),
        suzukiLayer κ β (n + 1) (t - 1) * dPowDensity κ t

noncomputable def suzukiLayerNumerator (κ β : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, s => ∫ t in baseLower β s..(β + 1), dPowDensity κ t
  | n + 2, s =>
      ∫ t in recursionLower β s (n + 2)..(β + (n + 2)),
        suzukiLayer κ β (n + 1) (t - 1) * dPowDensity κ t

noncomputable def finiteSourceLayer (κ β : ℝ) (N : ℕ) (s : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N,
    if n % 2 = N % 2 then suzukiLayer κ β n s else 0

theorem suzukiLayer_one (κ β s : ℝ) :
    suzukiLayer κ β 1 s = (s ^ κ)⁻¹ *
      ∫ t in baseLower β s..(β + 1), dPowDensity κ t := rfl

theorem suzukiLayer_succ_succ (κ β s : ℝ) (n : ℕ) :
    suzukiLayer κ β (n + 2) s = (s ^ κ)⁻¹ *
      ∫ t in recursionLower β s (n + 2)..(β + (n + 2)),
        suzukiLayer κ β (n + 1) (t - 1) * dPowDensity κ t := rfl

theorem suzukiLayerNumerator_one (κ β s : ℝ) :
    suzukiLayerNumerator κ β 1 s =
      ∫ t in baseLower β s..(β + 1), dPowDensity κ t := rfl

theorem suzukiLayerNumerator_succ_succ (κ β s : ℝ) (n : ℕ) :
    suzukiLayerNumerator κ β (n + 2) s =
      ∫ t in recursionLower β s (n + 2)..(β + (n + 2)),
        suzukiLayer κ β (n + 1) (t - 1) * dPowDensity κ t := rfl

theorem suzukiLayer_eq_inv_rpow_mul_numerator (κ β : ℝ) (n : ℕ) (s : ℝ) :
    suzukiLayer κ β n s =
      (s ^ κ)⁻¹ * suzukiLayerNumerator κ β n s := by
  cases n with
  | zero => simp [suzukiLayer, suzukiLayerNumerator]
  | succ n =>
      cases n with
      | zero => rfl
      | succ n => rfl

theorem rpow_mul_suzukiLayer_of_ne (κ β : ℝ) (n : ℕ) (s : ℝ)
    (hs : s ^ κ ≠ 0) :
    s ^ κ * suzukiLayer κ β n s = suzukiLayerNumerator κ β n s := by
  rw [suzukiLayer_eq_inv_rpow_mul_numerator]
  field_simp

theorem rpow_mul_suzukiLayer (κ β : ℝ) (n : ℕ) {s : ℝ} (hs : 0 < s) :
    s ^ κ * suzukiLayer κ β n s = suzukiLayerNumerator κ β n s := by
  exact rpow_mul_suzukiLayer_of_ne κ β n s
    (ne_of_gt (Real.rpow_pos_of_pos hs κ))

@[simp] theorem baseLower_eq_upper {β s : ℝ} (hs : β + 1 ≤ s) :
    baseLower β s = β + 1 := by simp [baseLower, hs]

@[simp] theorem recursionLower_eq_upper {β s : ℝ} {n : ℕ}
    (hs : β + n ≤ s) : recursionLower β s n = β + n := by
  simp [recursionLower, hs]

theorem suzukiLayerNumerator_eq_zero_of_le (κ β : ℝ) (n : ℕ) {s : ℝ}
    (hs : β + n ≤ s) : suzukiLayerNumerator κ β n s = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
      cases n with
      | zero =>
          have hs' : β + 1 ≤ s := by norm_num at hs ⊢; exact hs
          rw [suzukiLayerNumerator_one, baseLower_eq_upper hs']
          exact intervalIntegral.integral_same
      | succ n =>
          have hlower : recursionLower β s (n + 2) = β + ((n : ℝ) + 2) := by
            simpa only [Nat.cast_add, Nat.cast_ofNat] using
              (recursionLower_eq_upper (β := β) (s := s) (n := n + 2) hs)
          rw [suzukiLayerNumerator_succ_succ, hlower]
          exact intervalIntegral.integral_same

theorem suzukiLayer_eq_zero_of_le (κ β : ℝ) (n : ℕ) {s : ℝ}
    (hs : β + n ≤ s) : suzukiLayer κ β n s = 0 := by
  rw [suzukiLayer_eq_inv_rpow_mul_numerator,
    suzukiLayerNumerator_eq_zero_of_le κ β n hs, mul_zero]

end MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiFiniteContinuousLayersKappaOne
section

namespace MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.KappaOneModel

open MeasureTheory intervalIntegral
open scoped Interval

noncomputable section

def eps (n : ℕ) : ℕ := n % 2

def closedDomain (β : ℝ) (n : ℕ) : Set ℝ := Set.Ici (β - eps n)

def parityDomain (β : ℝ) (n : ℕ) : Set ℝ :=
  if n % 2 = 1 then Set.Ioi (β - 1) else Set.Ici β

def lower (β s : ℝ) (n : ℕ) : ℝ :=
  min (max s (β + eps n)) (β + n)

noncomputable def layer (β : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, s => s⁻¹ * ∫ _t in min s (β + 1)..(β + 1), (1 : ℝ)
  | n + 2, s =>
      s⁻¹ * ∫ t in lower β s (n + 2)..(β + (n + 2)), layer β (n + 1) (t - 1)

lemma eps_succ_add (n : ℕ) : eps (n + 1) + eps n = 1 := by
  unfold eps
  omega

lemma eps_succ_succ_add (n : ℕ) : eps (n + 2) + eps (n + 1) = 1 := by
  simpa [Nat.add_assoc] using eps_succ_add (n + 1)

lemma parityDomain_subset_closedDomain (β : ℝ) (n : ℕ) :
    parityDomain β n ⊆ closedDomain β n := by
  intro s hs
  change β - ((n % 2 : ℕ) : ℝ) ≤ s
  unfold parityDomain at hs
  split at hs
  · simp only [Set.mem_Ioi] at hs
    norm_num [*]
    linarith
  · simp only [Set.mem_Ici] at hs ⊢
    have hn : n % 2 = 0 := by omega
    rw [hn]
    norm_num at hs ⊢
    exact hs

lemma closedDomain_pos {β : ℝ} (hβ : 1 < β) {n : ℕ} {s : ℝ}
    (hs : s ∈ closedDomain β n) : 0 < s := by
  unfold closedDomain eps at hs
  simp only [Set.mem_Ici] at hs
  have heN : n % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have he : ((n % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (Nat.le_of_lt_succ heN)
  linarith

lemma lower_mem (β s : ℝ) (n : ℕ) :
    lower β s n ∈ Set.Icc (β + eps n) (β + n) := by
  unfold lower
  constructor
  · apply le_min
    · exact le_max_right _ _
    · have : eps n ≤ n := by
        unfold eps
        omega
      have hcast : (eps n : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      simpa [add_comm] using add_le_add_left hcast β
  · exact min_le_right _ _

lemma lower_mono (β : ℝ) (n : ℕ) : Monotone (fun s => lower β s n) := by
  intro s t hst
  exact min_le_min_right _ (max_le_max_right _ hst)

lemma lower_continuous (β : ℝ) (n : ℕ) : Continuous (fun s => lower β s n) := by
  unfold lower
  exact (continuous_id.max continuous_const).min continuous_const

lemma continuousOn_integral_to_const {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    ContinuousOn (fun x => ∫ t in x..b, f t) (Set.Icc a b) := by
  have hInt : IntegrableOn f (Set.uIcc a b) := by
    simpa only [Set.uIcc_of_le hab] using hf.integrableOn_Icc
  simpa only [Set.uIcc_of_le hab] using
    intervalIntegral.continuousOn_primitive_interval_left hInt

structure Regular (β : ℝ) (n : ℕ) : Prop where
  continuous : ContinuousOn (layer β n) (closedDomain β n)
  nonneg : ∀ s ∈ closedDomain β n, 0 ≤ layer β n s
  weighted_antitone : AntitoneOn (fun s => s * layer β n s) (closedDomain β n)

lemma shifted_mem_previous {β : ℝ} {n : ℕ} {t : ℝ}
    (ht : β + eps (n + 2) ≤ t) : t - 1 ∈ closedDomain β (n + 1) := by
  unfold closedDomain
  simp only [Set.mem_Ici]
  have he := eps_succ_succ_add n
  have heR : (eps (n + 2) : ℝ) + eps (n + 1) = 1 := by exact_mod_cast he
  linarith

lemma regular_zero (β : ℝ) : Regular β 0 := by
  constructor
  · exact continuousOn_const
  · simp [layer]
  · intro a ha b hb hab
    simp [layer]

lemma regular_one {β : ℝ} (hβ : 1 < β) : Regular β 1 := by
  let a : ℝ := β - 1
  let b : ℝ := β + 1
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hF : ContinuousOn (fun x => ∫ _t in x..b, (1 : ℝ)) (Set.Icc a b) :=
    continuousOn_integral_to_const hab continuousOn_const
  have hmin_cont : ContinuousOn (fun s => min s b) (closedDomain β 1) :=
    (continuous_id.min continuous_const).continuousOn
  have hmin_map : Set.MapsTo (fun s => min s b) (closedDomain β 1) (Set.Icc a b) := by
    intro s hs
    change a ≤ min s b ∧ min s b ≤ b
    constructor
    · apply le_min
      · simpa [closedDomain, eps, a] using hs
      · exact hab
    · exact min_le_right _ _
  have hnum : ContinuousOn (fun s => ∫ _t in min s b..b, (1 : ℝ))
      (closedDomain β 1) := by
    change ContinuousOn ((fun x => ∫ _t in x..b, (1 : ℝ)) ∘ fun s => min s b)
      (closedDomain β 1)
    exact hF.comp hmin_cont hmin_map
  constructor
  · rw [show layer β 1 = (fun s => s⁻¹ * ∫ _t in min s b..b, (1 : ℝ)) by
      funext s; rfl]
    exact (continuousOn_id.inv₀ (fun s hs => ne_of_gt (closedDomain_pos hβ hs))).mul hnum
  · intro s hs
    rw [layer]
    exact mul_nonneg (le_of_lt (inv_pos.mpr (closedDomain_pos hβ hs)))
      (intervalIntegral.integral_nonneg (min_le_right _ _) (by simp))
  · intro s hs t ht hst
    have hspos := closedDomain_pos hβ hs
    have htpos := closedDomain_pos hβ ht
    simp only [layer]
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt htpos), one_mul,
      ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hspos), one_mul]
    apply intervalIntegral.integral_mono_interval
        (min_le_min_right b hst) (min_le_right _ _) le_rfl
    · filter_upwards [] with x
      norm_num
    · exact continuous_const.intervalIntegrable _ _

lemma regular_step {β : ℝ} (hβ : 1 < β) (n : ℕ)
    (ih : Regular β (n + 1)) : Regular β (n + 2) := by
  let a : ℝ := β + eps (n + 2)
  let b : ℝ := β + (n + 2)
  let g : ℝ → ℝ := fun t => layer β (n + 1) (t - 1)
  have hab : a ≤ b := by
    dsimp [a, b]
    have : eps (n + 2) ≤ n + 2 := by unfold eps; omega
    have hcast : (eps (n + 2) : ℝ) ≤ (n + 2 : ℕ) := by exact_mod_cast this
    simpa [add_comm, Nat.cast_add, Nat.cast_ofNat] using add_le_add_left hcast β
  have hg : ContinuousOn g (Set.Icc a b) := by
    apply ih.continuous.comp (continuous_id.sub continuous_const).continuousOn
    intro t ht
    exact shifted_mem_previous ht.1
  have hg_nonneg : ∀ t ∈ Set.Icc a b, 0 ≤ g t := by
    intro t ht
    exact ih.nonneg _ (shifted_mem_previous ht.1)
  have hF : ContinuousOn (fun x => ∫ t in x..b, g t) (Set.Icc a b) :=
    continuousOn_integral_to_const hab hg
  have hnum : Continuous (fun s => ∫ t in lower β s (n + 2)..b, g t) := by
    apply hF.comp_continuous (lower_continuous β (n + 2))
    intro s
    simpa [a, b] using lower_mem β s (n + 2)
  constructor
  · have hinv : ContinuousOn (fun s : ℝ => s⁻¹) (closedDomain β (n + 2)) :=
      continuousOn_id.inv₀ (fun s hs => ne_of_gt (closedDomain_pos hβ hs))
    rw [show layer β (n + 2) =
      (fun s => s⁻¹ * ∫ t in lower β s (n + 2)..b, g t) by funext s; rfl]
    exact hinv.mul hnum.continuousOn
  · intro s hs
    rw [layer]
    have hl := lower_mem β s (n + 2)
    have hI : 0 ≤ ∫ t in lower β s (n + 2)..(β + (n + 2 : ℕ)),
        layer β (n + 1) (t - 1) :=
      intervalIntegral.integral_nonneg hl.2 (by
        intro t ht
        apply hg_nonneg t
        constructor
        · exact hl.1.trans ht.1
        · simpa [b, Nat.cast_add, Nat.cast_ofNat] using ht.2)
    exact mul_nonneg (le_of_lt (inv_pos.mpr (closedDomain_pos hβ hs)))
      (by simpa [Nat.cast_add, Nat.cast_ofNat] using hI)
  · intro s hs t ht hst
    have hspos := closedDomain_pos hβ hs
    have htpos := closedDomain_pos hβ ht
    simp only [layer]
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt htpos), one_mul,
      ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hspos), one_mul]
    have hmono :
        (∫ x in lower β t (n + 2)..(β + (n + 2 : ℕ)), layer β (n + 1) (x - 1)) ≤
        ∫ x in lower β s (n + 2)..(β + (n + 2 : ℕ)), layer β (n + 1) (x - 1) := by
      apply intervalIntegral.integral_mono_interval
          (lower_mono β (n + 2) hst) (lower_mem β t (n + 2)).2 le_rfl
      · filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with x hx
        apply hg_nonneg x
        constructor
        · exact (lower_mem β s (n + 2)).1.trans hx.1.le
        · simpa [b, Nat.cast_add, Nat.cast_ofNat] using hx.2
      · apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le (lower_mem β s (n + 2)).2]
        apply hg.mono
        intro x hx
        constructor
        · exact (lower_mem β s (n + 2)).1.trans hx.1
        · simpa [b, Nat.cast_add, Nat.cast_ofNat] using hx.2
    simpa [Nat.cast_add, Nat.cast_ofNat] using hmono

theorem regular {β : ℝ} (hβ : 1 < β) (n : ℕ) : Regular β n := by
  induction n using Nat.twoStepInduction with
  | zero => exact regular_zero β
  | one => exact regular_one hβ
  | more n _ ih => exact regular_step hβ n ih

theorem continuousOn_parityDomain {β : ℝ} (hβ : 1 < β) (n : ℕ) :
    ContinuousOn (layer β n) (parityDomain β n) :=
  (regular hβ n).continuous.mono (parityDomain_subset_closedDomain β n)

theorem nonneg_on_parityDomain {β : ℝ} (hβ : 1 < β) (n : ℕ) :
    ∀ s ∈ parityDomain β n, 0 ≤ layer β n s := by
  intro s hs
  exact (regular hβ n).nonneg s (parityDomain_subset_closedDomain β n hs)

theorem weighted_antitoneOn_parityDomain {β : ℝ} (hβ : 1 < β) (n : ℕ) :
    AntitoneOn (fun s => s * layer β n s) (parityDomain β n) :=
  (regular hβ n).weighted_antitone.mono (parityDomain_subset_closedDomain β n)

theorem antitoneOn_parityDomain {β : ℝ} (hβ : 1 < β) (n : ℕ) :
    AntitoneOn (layer β n) (parityDomain β n) := by
  intro s hs t ht hst
  have hs' := parityDomain_subset_closedDomain β n hs
  have ht' := parityDomain_subset_closedDomain β n ht
  have hweighted := (regular hβ n).weighted_antitone hs' ht' hst
  have hscale : s * layer β n t ≤ t * layer β n t :=
    mul_le_mul_of_nonneg_right hst ((regular hβ n).nonneg t ht')
  nlinarith [hscale.trans hweighted, closedDomain_pos hβ hs']

theorem layer_eq_suzukiLayer (β : ℝ) (n : ℕ) (s : ℝ) :
    layer β n s = MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.suzukiLayer 1 β n s := by
  induction n using Nat.twoStepInduction generalizing s with
  | zero => rfl
  | one =>
      simp [layer, MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.suzukiLayer,
        MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.baseLower,
        MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.dPowDensity]
  | more n _ ih =>
      rw [layer, MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.suzukiLayer]
      have hinv : s⁻¹ = (s ^ (1 : ℝ))⁻¹ := by norm_num
      rw [← hinv]
      have hlower : lower β s (n + 2) =
          MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.recursionLower β s (n + 2) := rfl
      rw [hlower]
      congr 1
      apply intervalIntegral.integral_congr
      intro t _
      dsimp
      rw [ih]
      norm_num [MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.dPowDensity]

end
end MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.KappaOneModel

namespace MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers

abbrev suzukiParityDomainOne := KappaOneModel.parityDomain

theorem suzukiLayer_one_continuousOn_parityDomain {β : ℝ} (hβ : 1 < β) (n : ℕ) :
    ContinuousOn (suzukiLayer 1 β n) (suzukiParityDomainOne β n) := by
  exact (KappaOneModel.continuousOn_parityDomain hβ n).congr
    (fun s _ => (KappaOneModel.layer_eq_suzukiLayer β n s).symm)

theorem suzukiLayer_one_nonneg_on_parityDomain {β : ℝ} (hβ : 1 < β) (n : ℕ) :
    ∀ s ∈ suzukiParityDomainOne β n, 0 ≤ suzukiLayer 1 β n s := by
  simpa only [KappaOneModel.layer_eq_suzukiLayer] using
    KappaOneModel.nonneg_on_parityDomain hβ n

end MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiFiniteSourceLayerProp93
section

namespace MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers

open KappaOneModel

noncomputable section

theorem suzukiLayerNumerator_eq_sourceRecursion_of_two_le
    (β s : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    suzukiLayerNumerator 1 β n s =
      ∫ t in recursionLower β s n..(β + n),
        suzukiLayer 1 β (n - 1) (t - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  simpa [dPowDensity, Nat.cast_add, Nat.cast_ofNat] using
    suzukiLayerNumerator_succ_succ (1 : ℝ) β s k

private lemma parityDomain_eq_of_mod_eq {β : ℝ} {m n : ℕ}
    (h : m % 2 = n % 2) : parityDomain β m = parityDomain β n := by
  simp only [parityDomain, h]

private lemma sourceTerm_continuousOn {β : ℝ} (hβ : 1 < β) (N n : ℕ) :
    ContinuousOn (fun s => if n % 2 = N % 2 then suzukiLayer 1 β n s else 0)
      (parityDomain β N) := by
  by_cases h : n % 2 = N % 2
  · simp only [h, if_true]
    have hn := continuousOn_parityDomain hβ n
    rw [parityDomain_eq_of_mod_eq h] at hn
    exact hn.congr fun s _ => (layer_eq_suzukiLayer β n s).symm
  · simp only [h, if_false]
    exact continuousOn_const

private lemma sourceTerm_nonneg {β : ℝ} (hβ : 1 < β) (N n : ℕ)
    {s : ℝ} (hs : s ∈ parityDomain β N) :
    0 ≤ (if n % 2 = N % 2 then suzukiLayer 1 β n s else 0) := by
  by_cases h : n % 2 = N % 2
  · simp only [h, if_true]
    rw [← layer_eq_suzukiLayer]
    apply nonneg_on_parityDomain hβ n s
    rwa [parityDomain_eq_of_mod_eq h]
  · simp [h]

private lemma sourceTerm_weighted_antitone {β : ℝ} (hβ : 1 < β) (N n : ℕ) :
    AntitoneOn
      (fun s => s * (if n % 2 = N % 2 then suzukiLayer 1 β n s else 0))
      (parityDomain β N) := by
  by_cases h : n % 2 = N % 2
  · simp only [h, if_true]
    have hn := weighted_antitoneOn_parityDomain hβ n
    rw [parityDomain_eq_of_mod_eq h] at hn
    intro s hs t ht hst
    simpa only [← layer_eq_suzukiLayer] using hn hs ht hst
  · simp only [h, if_false, mul_zero]
    intro s hs t ht hst
    exact le_rfl

private lemma sourceTerm_antitone {β : ℝ} (hβ : 1 < β) (N n : ℕ) :
    AntitoneOn
      (fun s => if n % 2 = N % 2 then suzukiLayer 1 β n s else 0)
      (parityDomain β N) := by
  by_cases h : n % 2 = N % 2
  · simp only [h, if_true]
    have hn := antitoneOn_parityDomain hβ n
    rw [parityDomain_eq_of_mod_eq h] at hn
    intro s hs t ht hst
    simpa only [← layer_eq_suzukiLayer] using hn hs ht hst
  · simp only [h, if_false]
    intro s hs t ht hst
    exact le_rfl

theorem finiteSourceLayer_continuousOn_parityDomain {β : ℝ} (hβ : 1 < β)
    (N : ℕ) : ContinuousOn (finiteSourceLayer 1 β N) (parityDomain β N) := by
  classical
  unfold finiteSourceLayer
  exact continuousOn_finsetSum _ fun n _ => sourceTerm_continuousOn hβ N n

theorem finiteSourceLayer_nonneg_on_parityDomain {β : ℝ} (hβ : 1 < β)
    (N : ℕ) {s : ℝ} (hs : s ∈ parityDomain β N) :
    0 ≤ finiteSourceLayer 1 β N s := by
  unfold finiteSourceLayer
  exact Finset.sum_nonneg fun n _ => sourceTerm_nonneg hβ N n hs

theorem finiteSourceLayer_weighted_antitoneOn_parityDomain
    {β : ℝ} (hβ : 1 < β) (N : ℕ) :
    AntitoneOn (fun s => s * finiteSourceLayer 1 β N s) (parityDomain β N) := by
  intro s hs t ht hst
  unfold finiteSourceLayer
  simp only [Finset.mul_sum]
  exact Finset.sum_le_sum fun n _ =>
    sourceTerm_weighted_antitone hβ N n hs ht hst

theorem finiteSourceLayer_antitoneOn_parityDomain
    {β : ℝ} (hβ : 1 < β) (N : ℕ) :
    AntitoneOn (finiteSourceLayer 1 β N) (parityDomain β N) := by
  intro s hs t ht hst
  unfold finiteSourceLayer
  exact Finset.sum_le_sum fun n _ => sourceTerm_antitone hβ N n hs ht hst

theorem finiteSourceLayer_eq_zero_of_le (β : ℝ) (N : ℕ) {s : ℝ}
    (hs : β + N ≤ s) : finiteSourceLayer 1 β N s = 0 := by
  classical
  unfold finiteSourceLayer
  apply Finset.sum_eq_zero
  intro n hn
  have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
  have hcast : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
  have hβnN : β + (n : ℝ) ≤ β + (N : ℝ) := by linarith
  have hns : β + n ≤ s := hβnN.trans hs
  rw [suzukiLayer_eq_zero_of_le 1 β n hns]
  split <;> rfl

theorem finiteSourceLayer_add_two (β : ℝ) (N : ℕ) (s : ℝ) :
    finiteSourceLayer 1 β (N + 2) s =
      finiteSourceLayer 1 β N s + suzukiLayer 1 β (N + 2) s := by
  unfold finiteSourceLayer
  have hpar : (N + 2) % 2 = N % 2 := by omega
  rw [hpar]
  rw [show N + 2 = (N + 1) + 1 by omega]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1 + 1)]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
  have hskip : (N + 1) % 2 ≠ N % 2 := by omega
  have htake : (N + 1 + 1) % 2 = N % 2 := by omega
  simp only [hskip, htake, if_false, if_true, add_zero]

end
end MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144BaseOne
section

open scoped Classical BigOperators Interval
open Finset

namespace MathlibNt.SieveTheory
namespace SwitchingPrinciple

open SuzukiFiniteContinuousLayers

noncomputable def suzukiYOne (D β : ℝ) : ℝ := D ^ (1 / (β + 1))

noncomputable def suzukiVOneNormalized
    (S : BoundingSieve) (D β z : ℝ) : ℝ :=
  suzukiLemmaEightSixPrimeSum S D (suzukiYOne D β) z (fun _ => 1)

noncomputable def suzukiVProduct (S : BoundingSieve) (z : ℝ) : ℝ :=
  ∏ p ∈ S.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < z),
    (1 - S.nu p)

noncomputable def suzukiVOne
    (S : BoundingSieve) (D β z : ℝ) : ℝ :=
  suzukiVProduct S z * suzukiVOneNormalized S D β z

theorem suzukiVProduct_pos (S : BoundingSieve) (z : ℝ) :
    0 < suzukiVProduct S z := by
  unfold suzukiVProduct
  apply Finset.prod_pos
  intro p hp
  have hpS : p ∈ S.prodPrimes.primeFactors := (Finset.mem_filter.mp hp).1
  have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hpS
  have hpdiv : p ∣ S.prodPrimes := (Nat.mem_primeFactors.mp hpS).2.1
  exact sub_pos.mpr (S.nu_lt_one_of_prime p hpprime hpdiv)

theorem suzukiVOneNormalized_eq_localRatio_sub_one
    (S : BoundingSieve) (D β z : ℝ)
    (hyz : suzukiYOne D β ≤ z) :
    suzukiVOneNormalized S D β z =
      suzukiLocalRatio S (suzukiYOne D β) z - 1 := by
  rw [suzukiVOneNormalized]
  rw [← suzukiFiniteNodeAtomSum_eq_lemmaEightSixPrimeSum
    S D (suzukiYOne D β) z (fun _ => 1) hyz]
  rw [suzukiFiniteNodeAbel_atoms]
  have hvar : ∀ nodes : List ℝ,
      LinearSieve.finiteNodeVariationSum (fun x => suzukiLocalRatio S x z) (fun _ => 1) nodes = 0 := by
    intro nodes
    induction nodes with
    | nil => rfl
    | cons x xs ih =>
        cases xs with
        | nil => rfl
        | cons y ys => simp [LinearSieve.finiteNodeVariationSum, ih]
  rw [hvar]
  simp [suzukiLocalRatio]

theorem suzukiLayer_one_eq_base_main
    {β s : ℝ} (hs : 0 < s) (hsβ : s ≤ β + 1) :
    suzukiLayer 1 β 1 s = (β + 1 - s) / s := by
  rw [suzukiLayer_one]
  simp only [baseLower, min_eq_left hsβ, dPowDensity]
  norm_num
  field_simp

theorem finiteSourceLayer_one_eq_suzukiLayer (β s : ℝ) :
    finiteSourceLayer 1 β 1 s = suzukiLayer 1 β 1 s := by
  simp [finiteSourceLayer]

theorem suzukiLocalRatio_eq_max_two
    (S : BoundingSieve) (w z : ℝ) :
    suzukiLocalRatio S w z = suzukiLocalRatio S (max w 2) z := by
  unfold suzukiLocalRatio
  congr 1
  ext p
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hp, hwp, hpz⟩
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpprime.two_le
    exact ⟨hp, max_le hwp hp2, hpz⟩
  · rintro ⟨hp, hwp, hpz⟩
    exact ⟨hp, (le_max_left w 2).trans hwp, hpz⟩

theorem suzukiVOneNormalized_le_fOne_add_localError
    {S : BoundingSieve} {D β z s K : ℝ}
    (hD : 1 < D) (hβ : 1 < β) (hs : 0 < s) (hsβ : s ≤ β + 1)
    (hz : z = D ^ (1 / s))
    (hz2 : 2 ≤ z)
    (hK : 0 ≤ K)
    (hlocal : HasDimensionOneLocalProductBound S K) :
    suzukiVOneNormalized S D β z ≤
      finiteSourceLayer 1 β 1 s + K * (β + 1) ^ 2 / (s * Real.log D) := by
  have hβp : 0 < β + 1 := by linarith
  have hD0 : 0 < D := zero_lt_one.trans hD
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hy_formula : Real.log (suzukiYOne D β) = Real.log D / (β + 1) := by
    rw [suzukiYOne, Real.log_rpow hD0]
    ring
  have hz_formula : Real.log z = Real.log D / s := by
    rw [hz, Real.log_rpow hD0]
    ring
  have hExp : 1 / (β + 1) ≤ 1 / s := by
    exact one_div_le_one_div_of_le hs hsβ
  have hyz : suzukiYOne D β ≤ z := by
    rw [suzukiYOne, hz]
    exact Real.rpow_le_rpow_of_exponent_le hD.le hExp
  let w : ℝ := max (suzukiYOne D β) 2
  have hw2 : 2 ≤ w := le_max_right _ _
  have hwz : w ≤ z := max_le hyz hz2
  have hy1 : 1 < suzukiYOne D β := by
    rw [suzukiYOne]
    exact Real.one_lt_rpow hD (by positivity)
  have hw1 : 1 < w := hy1.trans_le (le_max_left _ _)
  have hlogy : 0 < Real.log (suzukiYOne D β) := Real.log_pos hy1
  have hlogw : 0 < Real.log w := Real.log_pos hw1
  have hlogz : 0 < Real.log z := Real.log_pos (lt_of_lt_of_le (by norm_num) hz2)
  have hyw : suzukiYOne D β ≤ w := le_max_left _ _
  have hlogyw : Real.log (suzukiYOne D β) ≤ Real.log w :=
    Real.strictMonoOn_log.monotoneOn (zero_lt_one.trans hy1) (zero_lt_one.trans hw1) hyw
  have hinv : 1 / Real.log w ≤ 1 / Real.log (suzukiYOne D β) :=
    one_div_le_one_div_of_le hlogy hlogyw
  have hquot : Real.log z / Real.log w ≤
      Real.log z / Real.log (suzukiYOne D β) := by
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv hlogz.le
  have hKquot : K / Real.log w ≤ K / Real.log (suzukiYOne D β) := by
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv hK
  have hprodmono :
      (Real.log z / Real.log w) * (1 + K / Real.log w) ≤
        (Real.log z / Real.log (suzukiYOne D β)) *
          (1 + K / Real.log (suzukiYOne D β)) := by
    exact mul_le_mul hquot (by linarith [hKquot])
      (by positivity) (by positivity)
  rw [suzukiVOneNormalized_eq_localRatio_sub_one S D β z hyz]
  have hprod := hlocal w z hw2 hwz
  have hratioMax : suzukiLocalRatio S w z - 1 ≤
      (Real.log z / Real.log (suzukiYOne D β)) *
        (1 + K / Real.log (suzukiYOne D β)) - 1 :=
    (sub_le_sub_right hprod 1).trans (sub_le_sub_right hprodmono 1)
  have hratio : suzukiLocalRatio S (suzukiYOne D β) z - 1 ≤
      (Real.log z / Real.log (suzukiYOne D β)) *
        (1 + K / Real.log (suzukiYOne D β)) - 1 :=
    by simpa [w, suzukiLocalRatio_eq_max_two] using hratioMax
  calc
    suzukiLocalRatio S (suzukiYOne D β) z - 1 ≤
        (Real.log z / Real.log (suzukiYOne D β)) *
          (1 + K / Real.log (suzukiYOne D β)) - 1 := hratio
    _ = (β + 1 - s) / s + K * (β + 1) ^ 2 / (s * Real.log D) := by
      rw [hy_formula, hz_formula]
      field_simp
      ring
    _ = finiteSourceLayer 1 β 1 s + K * (β + 1) ^ 2 /
          (s * Real.log D) := by
      rw [finiteSourceLayer_one_eq_suzukiLayer,
        suzukiLayer_one_eq_base_main hs hsβ]

theorem suzukiVOne_le_V_mul_fOne_add_localError
    {S : BoundingSieve} {D β z s K : ℝ}
    (hD : 1 < D) (hβ : 1 < β) (hs : 0 < s) (hsβ : s ≤ β + 1)
    (hz : z = D ^ (1 / s)) (hz2 : 2 ≤ z) (hK : 0 ≤ K)
    (hlocal : HasDimensionOneLocalProductBound S K) :
    suzukiVOne S D β z ≤ suzukiVProduct S z *
      (finiteSourceLayer 1 β 1 s + K * (β + 1) ^ 2 / (s * Real.log D)) := by
  unfold suzukiVOne
  exact mul_le_mul_of_nonneg_left
    (suzukiVOneNormalized_le_fOne_add_localError
      hD hβ hs hsβ hz hz2 hK hlocal)
    (suzukiVProduct_pos S z).le

end SwitchingPrinciple
end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiVOneNaturalBridge
section

open scoped Classical BigOperators Interval
open Finset
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple

theorem SwitchingPrinciple.suzukiVProduct_natCeil_eq
    (S : BoundingSieve) {x : ℝ} {z : ℕ} (hz : z = ⌈x⌉₊) :
    suzukiVProduct S (z : ℝ) = suzukiVProduct S x := by
  classical
  unfold suzukiVProduct
  congr 1
  ext p
  simp only [Finset.mem_filter]
  rw [Nat.cast_lt, hz, Nat.lt_ceil]

 theorem cube_carrier_bridge (Dnat p : ℕ) :
    Dnat ≤ p ^ 3 ↔ (Dnat : ℝ) ^ (1 / 3 : ℝ) ≤ (p : ℝ) := by
  have hcast : (Dnat : ℝ) ≤ (p : ℝ) ^ 3 ↔ Dnat ≤ p ^ 3 := by
    norm_cast
  have hr := Real.rpow_inv_le_iff_of_pos
    (x := (Dnat : ℝ)) (y := (p : ℝ)) (z := (3 : ℝ))
    (by positivity) (by positivity) (by norm_num)
  norm_num [one_div] at hr ⊢
  exact hcast.symm.trans hr.symm

@[simp] theorem suzukiYOne_two (D : ℝ) :
    suzukiYOne D 2 = D ^ (1 / 3 : ℝ) := by
  norm_num [suzukiYOne]
theorem suzukiVProduct_mul_localRatio_eq_sourceDiscreteEuler
    (S : BoundingSieve) {p : ℕ} {z : ℝ} (hpz : (p : ℝ) < z) :
    suzukiVProduct S z * suzukiLocalRatio S (p : ℝ) z = sourceDiscreteEuler S p := by
  classical
  let B := S.prodPrimes.primeFactors.filter (fun q : ℕ => (q : ℝ) < z)
  let A := S.prodPrimes.primeFactors.filter (fun q : ℕ => q < p)
  let C := S.prodPrimes.primeFactors.filter
    (fun q : ℕ => (p : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) < z)
  have hA : B.filter (fun q => q < p) = A := by
    ext q
    simp only [B, A, Finset.mem_filter]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · rintro ⟨hqP, hqp⟩
      have hqr : (q : ℝ) < (p : ℝ) := by exact_mod_cast hqp
      exact ⟨⟨hqP, hqr.trans hpz⟩, hqp⟩
  have hC : B.filter (fun q => ¬ q < p) = C := by
    ext q
    simp only [B, C, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hqP, hqz⟩, hnqp⟩
      have hpq : p ≤ q := Nat.le_of_not_gt hnqp
      exact ⟨hqP, (by exact_mod_cast hpq), hqz⟩
    · rintro ⟨hqP, hpq, hqz⟩
      have hpq' : p ≤ q := by exact_mod_cast hpq
      exact ⟨⟨hqP, hqz⟩, Nat.not_lt_of_ge hpq'⟩
  have hpartition :
      (∏ q ∈ B, (1 - S.nu q)) =
        (∏ q ∈ A, (1 - S.nu q)) * (∏ q ∈ C, (1 - S.nu q)) := by
    rw [← hA, ← hC]
    exact (Finset.prod_filter_mul_prod_filter_not B (fun q => q < p)
      (fun q => 1 - S.nu q)).symm
  have hCne : (∏ q ∈ C, (1 - S.nu q)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro q hq
    have hqP : q ∈ S.prodPrimes.primeFactors := by
      exact (Finset.mem_filter.mp hq).1
    have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hqP
    have hqdiv : q ∣ S.prodPrimes := (Nat.mem_primeFactors.mp hqP).2.1
    exact ne_of_gt (sub_pos.mpr (S.nu_lt_one_of_prime q hqprime hqdiv))
  unfold suzukiVProduct suzukiLocalRatio sourceDiscreteEuler suzukiSupportedBelow
  change (∏ q ∈ B, (1 - S.nu q)) *
      (∏ q ∈ C, (1 - S.nu q)⁻¹) = ∏ q ∈ A, (1 - S.nu q)
  rw [Finset.prod_inv_distrib, hpartition, mul_assoc, mul_inv_cancel₀ hCne, mul_one]

end MathlibNt.SieveTheory
end

-- Source: MathlibNt.SieveTheory.LinearSieve.Rosser.LowerRosserAccumulatorNormalization
section

open scoped Classical BigOperators
open Finset

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple

private theorem lowerRosserBoundaryChainsFixedPairDepth0Density_eq_zero_of_card_lt
    (nu : ℕ → ℝ) {D q k : ℕ} {P : Finset ℕ}
    (hqP : q ∉ P) (hqprime : q.Prime) (hqmin : ∀ p ∈ P, q ≤ p)
    (hk : P.card < k) :
    lowerRosserBoundaryChainsFixedPairDepth0Density nu D q P k = 0 := by
  classical
  unfold lowerRosserBoundaryChainsFixedPairDepth0Density
  apply Finset.sum_eq_zero
  intro l hl
  have hl' := Finset.mem_filter.mp hl
  have hnodup : l.Nodup :=
    (mem_lowerRosserBoundaryChains_iff hqP hqprime hqmin).mp hl'.1 |>.1
  have hlsub : l.toFinset ⊆ P := by
    unfold lowerRosserBoundaryChains at hl'
    obtain ⟨s, hs, hsort⟩ := Finset.mem_image.mp hl'.1
    have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
    simpa [← hsort] using hsub
  have hlenle : l.length ≤ P.card := by
    rw [← List.toFinset_card_of_nodup hnodup]
    exact Finset.card_le_card hlsub
  omega

private theorem lowerRosserBoundaryMass_eq_sum_commonPairDepth
    (S : BoundingSieve) {D z q : ℕ} (hq : q ∈ suzukiSupportedBelow S z) :
    lowerRosserBoundaryMass S.nu D q
        ((suzukiSupportedBelow S z).filter (fun p => q < p)) =
      ∑ k ∈ Finset.range ((suzukiSupportedBelow S z).card + 1),
        lowerSuzukiDiscreteKernel S D z k q := by
  classical
  let P := (suzukiSupportedBelow S z).filter (fun p => q < p)
  have hqprime : q.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  have hqP : q ∉ P := by simp [P]
  have hqmin : ∀ p ∈ P, q ≤ p := by
    intro p hp
    exact (Finset.mem_filter.mp hp).2.le
  rw [lowerRosserBoundaryMass_eq_sum_fixedPairDepth0Density
    S.nu hqP hqprime hqmin]
  have hsub : P ⊆ suzukiSupportedBelow S z := by
    intro p hp
    exact (Finset.mem_filter.mp hp).1
  have hcard : P.card + 1 ≤ (suzukiSupportedBelow S z).card + 1 := by
    exact Nat.succ_le_succ (Finset.card_le_card hsub)
  apply Finset.sum_subset (Finset.range_mono hcard)
  intro k hkGlobal hkLocal
  have hklt : P.card < k := by
    simp only [Finset.mem_range] at hkGlobal hkLocal
    omega
  change lowerSuzukiDiscreteKernel S D z k q = 0
  unfold lowerSuzukiDiscreteKernel
  exact lowerRosserBoundaryChainsFixedPairDepth0Density_eq_zero_of_card_lt
    S.nu hqP hqprime hqmin hklt

theorem lowerRosserBoundaryAccum_supportedBelow_eq_sum_unnormalizedLayers
    (S : BoundingSieve) (D z : ℕ) :
    lowerRosserBoundaryAccum S.nu D ∅ (suzukiSupportedBelowList S z) =
      ∑ k ∈ Finset.range ((suzukiSupportedBelow S z).card + 1),
        lowerSuzukiUnnormalizedLayer S D z k := by
  classical
  rw [lowerRosserBoundaryAccum_supportedBelow_eq_primeSum]
  calc
    (∑ q ∈ suzukiSupportedBelow S z,
        S.nu q * sourceDiscreteEuler S q *
          lowerRosserBoundaryMass S.nu D q
            ((suzukiSupportedBelow S z).filter (fun r => q < r))) =
      ∑ q ∈ suzukiSupportedBelow S z,
        S.nu q * sourceDiscreteEuler S q *
          (∑ k ∈ Finset.range ((suzukiSupportedBelow S z).card + 1),
            lowerSuzukiDiscreteKernel S D z k q) := by
              apply Finset.sum_congr rfl
              intro q hq
              rw [lowerRosserBoundaryMass_eq_sum_commonPairDepth S hq]
    _ = ∑ k ∈ Finset.range ((suzukiSupportedBelow S z).card + 1),
          lowerSuzukiUnnormalizedLayer S D z k := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            unfold lowerSuzukiUnnormalizedLayer
            rfl

theorem sourceDiscreteEuler_mul_suzukiSuffixRatio
    (S : BoundingSieve) {z q : ℕ} (hq : q ∈ suzukiSupportedBelow S z) :
    sourceDiscreteEuler S z * suzukiSuffixRatio S z q =
      sourceDiscreteEuler S q := by
  have hqz : q < z := (Finset.mem_filter.mp hq).2
  have hreal := suzukiVProduct_mul_localRatio_eq_sourceDiscreteEuler S
    (show (q : ℝ) < (z : ℝ) by exact_mod_cast hqz)
  have hVz : suzukiVProduct S (z : ℝ) = sourceDiscreteEuler S z := by
    unfold suzukiVProduct sourceDiscreteEuler suzukiSupportedBelow
    congr 1
    ext p
    simp
  have hratio : suzukiLocalRatio S (q : ℝ) (z : ℝ) =
      suzukiSuffixRatio S z q := by
    rw [suzukiLocalRatio_nat_right S z (by positivity : (0 : ℝ) ≤ (q : ℝ))]
    norm_num
  simpa [hVz, hratio] using hreal

theorem lowerSuzukiUnnormalizedLayer_eq_euler_mul_normalizedLayer
    (S : BoundingSieve) (D z k : ℕ) :
    lowerSuzukiUnnormalizedLayer S D z k =
      sourceDiscreteEuler S z * lowerSuzukiNormalizedLayer S D 0 z k := by
  classical
  rw [lowerSuzukiNormalizedLayer_eq_primeSum]
  simp only [Nat.zero_le, Finset.filter_true]
  rw [Finset.mul_sum]
  unfold lowerSuzukiUnnormalizedLayer
  apply Finset.sum_congr rfl
  intro q hq
  rw [← sourceDiscreteEuler_mul_suzukiSuffixRatio S hq]
  ring

theorem lowerRosserBoundaryAccum_supportedBelow_eq_euler_mul_sum_normalizedLayers
    (S : BoundingSieve) (D z : ℕ) :
    lowerRosserBoundaryAccum S.nu D ∅ (suzukiSupportedBelowList S z) =
      sourceDiscreteEuler S z *
        ∑ k ∈ Finset.range ((suzukiSupportedBelow S z).card + 1),
          lowerSuzukiNormalizedLayer S D 0 z k := by
  rw [lowerRosserBoundaryAccum_supportedBelow_eq_sum_unnormalizedLayers]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [lowerSuzukiUnnormalizedLayer_eq_euler_mul_normalizedLayer]

theorem suzukiActualT_even_eq_euler_mul_sum_normalizedLayers
    (S : BoundingSieve) (D z m : ℕ) (hzD : z ≤ D) :
    suzukiActualT S (2 * m) D z =
      sourceDiscreteEuler S z *
        ∑ k ∈ Finset.range m, lowerSuzukiNormalizedLayer S D 0 z k := by
  rw [suzukiActualT_even_eq_sum_lowerRosserEvenBoundaryLayerMass,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [lowerRosserEvenBoundaryLayerMass_eq_unnormalizedLayer S D z k hzD,
    lowerSuzukiUnnormalizedLayer_eq_euler_mul_normalizedLayer]

theorem suzukiActualT_all_supported_depths_eq_lowerRosserBoundaryAccum
    (S : BoundingSieve) (D z : ℕ) (hzD : z ≤ D) :
    suzukiActualT S (2 * ((suzukiSupportedBelow S z).card + 1)) D z =
      lowerRosserBoundaryAccum S.nu D ∅ (suzukiSupportedBelowList S z) := by
  rw [suzukiActualT_even_eq_euler_mul_sum_normalizedLayers S D z _ hzD,
    lowerRosserBoundaryAccum_supportedBelow_eq_euler_mul_sum_normalizedLayers]

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma87DimensionOne
section

open scoped Classical BigOperators
open MeasureTheory Set

namespace MathlibNt.SieveTheory.SwitchingPrinciple

set_option maxHeartbeats 800000 in
noncomputable def suzukiLemmaEightSevenPrimeSum
    (S : BoundingSieve) (D w v z : ℝ) (H : ℝ → ℝ) : ℝ :=
  ∑ p ∈ S.prodPrimes.primeFactors.filter
      (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < v),
    S.nu p *
      (∏ q ∈ S.prodPrimes.primeFactors.filter
        (fun q : ℕ => p ≤ q ∧ (q : ℝ) < z), (1 - S.nu q)⁻¹) *
      H (Real.log D / Real.log p)

set_option maxHeartbeats 800000 in
private theorem suzuki_suffix_product_split
    (S : BoundingSieve) {p : ℕ} {v z : ℝ}
    (hpv : (p : ℝ) < v) (hvz : v ≤ z) :
    (∏ q ∈ S.prodPrimes.primeFactors.filter
        (fun q : ℕ => p ≤ q ∧ (q : ℝ) < z), (1 - S.nu q)⁻¹) =
      (∏ q ∈ S.prodPrimes.primeFactors.filter
        (fun q : ℕ => p ≤ q ∧ (q : ℝ) < v), (1 - S.nu q)⁻¹) *
      suzukiLocalRatio S v z := by
  classical
  let A := S.prodPrimes.primeFactors.filter
    (fun q : ℕ => p ≤ q ∧ (q : ℝ) < v)
  let B := S.prodPrimes.primeFactors.filter
    (fun q : ℕ => v ≤ (q : ℝ) ∧ (q : ℝ) < z)
  let C := S.prodPrimes.primeFactors.filter
    (fun q : ℕ => p ≤ q ∧ (q : ℝ) < z)
  have hdis : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro q hqA hqB
    have hA := Finset.mem_filter.mp hqA
    have hB := Finset.mem_filter.mp hqB
    exact (not_lt_of_ge hB.2.1) hA.2.2
  have hcup : A ∪ B = C := by
    ext q
    simp only [A, B, C, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hq, hpq, hqv⟩ | ⟨hq, hvq, hqz⟩)
      · exact ⟨hq, hpq, hqv.trans_le hvz⟩
      · exact ⟨hq, by exact_mod_cast (le_trans (le_of_lt hpv) hvq), hqz⟩
    · rintro ⟨hq, hpq, hqz⟩
      by_cases hqv : (q : ℝ) < v
      · exact Or.inl ⟨hq, hpq, hqv⟩
      · exact Or.inr ⟨hq, le_of_not_gt hqv, hqz⟩
  unfold suzukiLocalRatio
  change (∏ q ∈ C, (1 - S.nu q)⁻¹) =
    (∏ q ∈ A, (1 - S.nu q)⁻¹) * (∏ q ∈ B, (1 - S.nu q)⁻¹)
  rw [← hcup, Finset.prod_union hdis]

set_option maxHeartbeats 800000 in
theorem suzukiLemmaEightSevenPrimeSum_eq_localRatio_mul
    (S : BoundingSieve) (D w v z : ℝ) (H : ℝ → ℝ) (hvz : v ≤ z) :
    suzukiLemmaEightSevenPrimeSum S D w v z H =
      suzukiLocalRatio S v z * suzukiLemmaEightSixPrimeSum S D w v H := by
  classical
  unfold suzukiLemmaEightSevenPrimeSum suzukiLemmaEightSixPrimeSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hpv := (Finset.mem_filter.mp hp).2.2
  rw [suzuki_suffix_product_split S hpv hvz]
  ring

set_option maxHeartbeats 800000 in
private theorem suzukiLocalRatio_nonneg
    (S : BoundingSieve) (v z : ℝ) : 0 ≤ suzukiLocalRatio S v z := by
  classical
  unfold suzukiLocalRatio
  apply Finset.prod_nonneg
  intro p hp
  have hpS := (Finset.mem_filter.mp hp).1
  have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hpS
  have hpdiv : p ∣ S.prodPrimes := (Nat.mem_primeFactors.mp hpS).2.1
  exact inv_nonneg.mpr (sub_nonneg.mpr (S.nu_lt_one_of_prime p hpprime hpdiv).le)

set_option maxHeartbeats 800000 in
private theorem exponent_pos_of_two_le_rpow
    {D x a : ℝ} (hD : 1 < D) (hx : 2 ≤ x) (ha : x = D ^ (1 / a)) :
    0 < a := by
  have hD0 : 0 < D := zero_lt_one.trans hD
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hx1 : 1 < x := lt_of_lt_of_le (by norm_num) hx
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have halog : Real.log x = Real.log D / a := by
    rw [ha, Real.log_rpow hD0]
    ring
  have hdiv : 0 < Real.log D / a := halog ▸ hlogx
  rcases (div_pos_iff.mp hdiv) with h | h
  · exact h.2
  · exact False.elim ((not_lt_of_ge hlogD.le) h.1)

set_option maxHeartbeats 800000 in
private theorem coordinate_orders
    {D z v w s τ σ : ℝ}
    (hD : 1 < D) (hz2 : 2 ≤ z) (hv2 : 2 ≤ v) (hw2 : 2 ≤ w)
    (hwv : w ≤ v) (hvz : v ≤ z)
    (hz : z = D ^ (1 / s)) (hv : v = D ^ (1 / τ))
    (hw : w = D ^ (1 / σ)) :
    0 < s ∧ 0 < τ ∧ 0 < σ ∧ s ≤ τ ∧ τ ≤ σ := by
  have hs := exponent_pos_of_two_le_rpow hD hz2 hz
  have hτ := exponent_pos_of_two_le_rpow hD hv2 hv
  have hσ := exponent_pos_of_two_le_rpow hD hw2 hw
  have hD0 : 0 < D := zero_lt_one.trans hD
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hlogs : Real.log z = Real.log D / s := by
    rw [hz, Real.log_rpow hD0]
    ring
  have hlogτ : Real.log v = Real.log D / τ := by
    rw [hv, Real.log_rpow hD0]
    ring
  have hlogσ : Real.log w = Real.log D / σ := by
    rw [hw, Real.log_rpow hD0]
    ring
  have hw0 : 0 < w := lt_of_lt_of_le (by norm_num) hw2
  have hv0 : 0 < v := lt_of_lt_of_le (by norm_num) hv2
  have hz0 : 0 < z := lt_of_lt_of_le (by norm_num) hz2
  have hlog_wv : Real.log w ≤ Real.log v :=
    Real.strictMonoOn_log.monotoneOn hw0 hv0 hwv
  have hlog_vz : Real.log v ≤ Real.log z :=
    Real.strictMonoOn_log.monotoneOn hv0 hz0 hvz
  have hsτ : s ≤ τ := by
    rw [hlogτ, hlogs] at hlog_vz
    have hmul := (div_le_div_iff₀ hτ hs).mp hlog_vz
    nlinarith
  have hτσ : τ ≤ σ := by
    rw [hlogσ, hlogτ] at hlog_wv
    have hmul := (div_le_div_iff₀ hσ hτ).mp hlog_wv
    nlinarith
  exact ⟨hs, hτ, hσ, hsτ, hτσ⟩

set_option maxHeartbeats 800000 in
theorem suzukiLemmaEightSevenDimensionOne
    {S : BoundingSieve} {D z v w s τ σ K : ℝ} {H : ℝ → ℝ}
    (hD : 1 < D) (hz2 : 2 ≤ z) (hv2 : 2 ≤ v) (hw2 : 2 ≤ w)
    (hwv : w ≤ v) (hvz : v ≤ z)
    (hz : z = D ^ (1 / s)) (hv : v = D ^ (1 / τ))
    (hw : w = D ^ (1 / σ))
    (hHcont : Continuous H)
    (hH0 : ∀ t ∈ Set.Icc τ σ, 0 ≤ H t)
    (hHt : AntitoneOn (fun t => H t * t) (Set.Icc τ σ))
    (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K) :
    suzukiLemmaEightSevenPrimeSum S D w v z H ≤
      (1 / s) * (∫ t in τ..σ, H t) +
        (6 * K ^ 2 * H τ / Real.log w) * (τ / s) := by
  have hord := coordinate_orders hD hz2 hv2 hw2 hwv hvz hz hv hw
  rcases hord with ⟨hs, hτ, hσ, hsτ, hτσ⟩
  have h86 := suzukiLemmaEightSixDimensionOne hD hw2 hτ hτσ hv hw
    hHcont hH0 hHt (show 0 ≤ K by linarith) hlocal
  have hratio0 := suzukiLocalRatio_nonneg S v z
  have hfac := suzukiLemmaEightSevenPrimeSum_eq_localRatio_mul S D w v z H hvz
  rw [hfac]
  calc
    suzukiLocalRatio S v z * suzukiLemmaEightSixPrimeSum S D w v H ≤
        suzukiLocalRatio S v z *
          ((1 / τ) * (∫ t in τ..σ, H t) + 2 * K * H τ / Real.log w) :=
      mul_le_mul_of_nonneg_left h86 hratio0
    _ ≤ (1 / s) * (∫ t in τ..σ, H t) +
        (6 * K ^ 2 * H τ / Real.log w) * (τ / s) := by
      let I : ℝ := ∫ t in τ..σ, H t
      have hw1 : 1 < w := lt_of_lt_of_le (by norm_num) hw2
      have hv1 : 1 < v := lt_of_lt_of_le (by norm_num) hv2
      have hlogw : 0 < Real.log w := Real.log_pos hw1
      have hlogv : 0 < Real.log v := Real.log_pos hv1
      have hHτ0 : 0 ≤ H τ := hH0 τ ⟨le_rfl, hτσ⟩
      have hI0 : 0 ≤ I := by
        dsimp [I]
        exact intervalIntegral.integral_nonneg hτσ hH0
      have hHle : ∀ t ∈ Set.Icc τ σ, H t ≤ H τ := by
        intro t ht
        have ht0 : 0 < t := hτ.trans_le ht.1
        have hHt0 : 0 ≤ H t := hH0 t ht
        have hprod := hHt (show τ ∈ Set.Icc τ σ from ⟨le_rfl, hτσ⟩) ht ht.1
        have hscale : H t * τ ≤ H t * t :=
          mul_le_mul_of_nonneg_left ht.1 hHt0
        have : H t * τ ≤ H τ * τ := by nlinarith
        nlinarith
      have hIle : I ≤ H τ * (σ - τ) := by
        have hmono := intervalIntegral.integral_mono_on hτσ
          (hHcont.intervalIntegrable τ σ)
          (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => H τ) volume τ σ)
          hHle
        simpa [I, mul_comm] using hmono
      have hratio : suzukiLocalRatio S v z ≤
          (τ / s) * (1 + K / Real.log v) := by
        have hloc := hlocal v z hv2 hvz
        unfold suzukiLocalRatio
        calc
          (∏ p ∈ S.prodPrimes.primeFactors.filter
              (fun p : ℕ => v ≤ (p : ℝ) ∧ (p : ℝ) < z),
              (1 - S.nu p)⁻¹) ≤
              Real.log z / Real.log v * (1 + K / Real.log v) := hloc
          _ = (τ / s) * (1 + K / Real.log v) := by
            have hD0 : 0 < D := zero_lt_one.trans hD
            have hlogs : Real.log z = Real.log D / s := by
              rw [hz, Real.log_rpow hD0]
              ring
            have hlogτ : Real.log v = Real.log D / τ := by
              rw [hv, Real.log_rpow hD0]
              ring
            rw [hlogs, hlogτ]
            field_simp [ne_of_gt (Real.log_pos hD)]
      have hB0 : 0 ≤ (1 / τ) * I + 2 * K * H τ / Real.log w := by
        positivity
      have hmul := mul_le_mul_of_nonneg_right hratio hB0
      have hlogv_formula : Real.log v = Real.log D / τ := by
        have hD0 : 0 < D := zero_lt_one.trans hD
        rw [hv, Real.log_rpow hD0]
        ring
      have hlogw_formula : Real.log w = Real.log D / σ := by
        have hD0 : 0 < D := zero_lt_one.trans hD
        rw [hw, Real.log_rpow hD0]
        ring
      have hcross : K / Real.log v * (I / s) ≤
          (K * H τ / Real.log w) * (τ / s) := by
        have hK0 : 0 ≤ K := by linarith
        have hστ : σ - τ ≤ σ := by linarith
        have hIσ : I ≤ H τ * σ :=
          hIle.trans (mul_le_mul_of_nonneg_left hστ hHτ0)
        let C : ℝ := K * τ / (Real.log D * s)
        have hC0 : 0 ≤ C := by
          dsimp [C]
          exact div_nonneg (mul_nonneg hK0 hτ.le)
            (mul_nonneg (Real.log_pos hD).le hs.le)
        have hmulI := mul_le_mul_of_nonneg_left hIσ hC0
        rw [hlogv_formula, hlogw_formula]
        have hs0 : s ≠ 0 := ne_of_gt hs
        have hτ0 : τ ≠ 0 := ne_of_gt hτ
        have hσ0' : σ ≠ 0 := ne_of_gt hσ
        have hlogD0 : Real.log D ≠ 0 := ne_of_gt (Real.log_pos hD)
        calc
          K / (Real.log D / τ) * (I / s) = C * I := by
            dsimp [C]
            field_simp
          _ ≤ C * (H τ * σ) := hmulI
          _ = (K * H τ / (Real.log D / σ)) * (τ / s) := by
            dsimp [C]
            field_simp
      have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by
        have h := Real.log_two_gt_d9
        norm_num at h ⊢
        linarith
      have hlog2v : Real.log 2 ≤ Real.log v := by
        exact Real.strictMonoOn_log.monotoneOn (by norm_num)
          (zero_lt_one.trans hv1) hv2
      have hlogv23 : (2 / 3 : ℝ) < Real.log v := hlog2.trans_le hlog2v
      have honeK : 1 + K / Real.log v ≤ 2 * K := by
        have hdiv : K / Real.log v ≤ (3 / 2 : ℝ) * K := by
          rw [div_le_iff₀ hlogv]
          have hK0 : 0 ≤ K := by linarith
          nlinarith
        linarith
      have hA0 : 0 ≤ τ / s := div_nonneg hτ.le hs.le
      have herr0 : 0 ≤ 2 * K * H τ / Real.log w := by positivity
      have herrScale :
          (τ / s) * (1 + K / Real.log v) *
              (2 * K * H τ / Real.log w) ≤
            (4 * K^2 * H τ / Real.log w) * (τ / s) := by
        have hm := mul_le_mul_of_nonneg_left honeK hA0
        have hm' := mul_le_mul_of_nonneg_right hm herr0
        calc
          (τ / s) * (1 + K / Real.log v) *
              (2 * K * H τ / Real.log w) ≤
              ((τ / s) * (2 * K)) * (2 * K * H τ / Real.log w) := hm'
          _ = (4 * K^2 * H τ / Real.log w) * (τ / s) := by ring
      have hcoarse :
          (K * H τ / Real.log w) * (τ / s) +
              (4 * K^2 * H τ / Real.log w) * (τ / s) ≤
            (6 * K^2 * H τ / Real.log w) * (τ / s) := by
        have hunit : 0 ≤ (H τ / Real.log w) * (τ / s) := by positivity
        have hK0 : 0 ≤ K := by linarith
        calc
          (K * H τ / Real.log w) * (τ / s) +
              (4 * K^2 * H τ / Real.log w) * (τ / s) =
              (K + 4 * K^2) * ((H τ / Real.log w) * (τ / s)) := by ring
          _ ≤ (6 * K^2) * ((H τ / Real.log w) * (τ / s)) := by
            apply mul_le_mul_of_nonneg_right _ hunit
            nlinarith
          _ = (6 * K^2 * H τ / Real.log w) * (τ / s) := by ring
      calc
        suzukiLocalRatio S v z *
            ((1 / τ) * I + 2 * K * H τ / Real.log w) ≤
            (τ / s) * (1 + K / Real.log v) *
              ((1 / τ) * I + 2 * K * H τ / Real.log w) := hmul
        _ = (1 / s) * I + K / Real.log v * (I / s) +
              (τ / s) * (1 + K / Real.log v) *
                (2 * K * H τ / Real.log w) := by
              field_simp
        _ ≤ (1 / s) * I +
              (K * H τ / Real.log w) * (τ / s) +
              (4 * K^2 * H τ / Real.log w) * (τ / s) := by
            nlinarith
        _ ≤ (1 / s) * I +
              (6 * K^2 * H τ / Real.log w) * (τ / s) := by
            linarith
        _ = _ := rfl

end MathlibNt.SieveTheory.SwitchingPrinciple

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144ErrorObjects
section

open scoped Classical BigOperators
open Set

namespace MathlibNt.SieveTheory.SwitchingPrinciple
namespace SuzukiLemma144KappaOne

inductive ErrorSign
  | plus
  | minus
  deriving DecidableEq, Repr

namespace ErrorSign

def opposite : ErrorSign → ErrorSign
  | .plus => .minus
  | .minus => .plus

@[simp] theorem opposite_plus : opposite .plus = .minus := rfl
@[simp] theorem opposite_minus : opposite .minus = .plus := rfl

def ofDepth (N : ℕ) : ErrorSign := if Odd N then .plus else .minus

@[simp] theorem ofDepth_of_odd {N : ℕ} (hN : Odd N) : ofDepth N = .plus := by
  simp [ofDepth, hN]

@[simp] theorem ofDepth_of_even {N : ℕ} (hN : Even N) : ofDepth N = .minus := by
  have hnodd : ¬ Odd N := Nat.not_odd_iff_even.mpr hN
  simp [ofDepth, hnodd]

def epsilon : ErrorSign → ℝ
  | .plus => 1
  | .minus => 0

theorem ofDepth_pred_eq_opposite {N : ℕ} (hN : 1 ≤ N) :
    ofDepth (N - 1) = (ofDepth N).opposite := by
  rcases Nat.even_or_odd N with hEven | hOdd
  · have hPredOdd : Odd (N - 1) := by
      obtain ⟨k, hk⟩ := hEven
      have hkpos : 0 < k := by omega
      refine ⟨k - 1, ?_⟩
      omega
    simp [ofDepth_of_even hEven, ofDepth_of_odd hPredOdd, opposite]
  · have hPredEven : Even (N - 1) := by
      obtain ⟨k, hk⟩ := hOdd
      refine ⟨k, ?_⟩
      omega
    simp [ofDepth_of_odd hOdd, ofDepth_of_even hPredEven, opposite]

end ErrorSign

structure Section13HatLayers where
  betaHat : ℝ
  Tplus : ℝ → ℝ
  Tminus : ℝ → ℝ

def Section13HatLayers.T (H : Section13HatLayers) : ErrorSign → ℝ → ℝ
  | .plus => H.Tplus
  | .minus => H.Tminus

def Section13HatLayers.kappaHat (_H : Section13HatLayers) : ℝ := 1

noncomputable def errorEnvelope
    (H : Section13HatLayers) (N : ℕ) (D d s : ℝ) : ℝ :=
  (1 + s ^ d / Real.log D) ^ s *
    s ^ (H.kappaHat - 1 + 1) * H.T (ErrorSign.ofDepth N) s

noncomputable def qD
    (H : Section13HatLayers) (sign : ErrorSign) (D d Δ s : ℝ) : ℝ :=
  (1 + s ^ d / Real.log D) ^ (s - 1) *
    (s - 1) ^ (H.kappaHat - 1 + 1) * H.T sign (s - 1) *
      (s / (s - 1)) ^ Δ

noncomputable def lambda
    (H : Section13HatLayers) (sign : ErrorSign) (D d ε t : ℝ) : ℝ :=
  (1 + (t + ε) ^ d / Real.log D) ^ t *
    t ^ (H.kappaHat + 1) * H.T sign t

theorem errorEnvelope_odd {N : ℕ} (hN : Odd N) (H : Section13HatLayers) (D d s : ℝ) :
    errorEnvelope H N D d s =
      (1 + s ^ d / Real.log D) ^ s * s * H.Tplus s := by
  simp [errorEnvelope, Section13HatLayers.kappaHat, ErrorSign.ofDepth_of_odd hN,
    Section13HatLayers.T]

theorem errorEnvelope_even {N : ℕ} (hN : Even N) (H : Section13HatLayers) (D d s : ℝ) :
    errorEnvelope H N D d s =
      (1 + s ^ d / Real.log D) ^ s * s * H.Tminus s := by
  simp [errorEnvelope, Section13HatLayers.kappaHat, ErrorSign.ofDepth_of_even hN,
    Section13HatLayers.T]

theorem equation14_13_source_normalization
    (H : Section13HatLayers) {N : ℕ} (hN : 1 ≤ N) (x d s : ℝ) :
    errorEnvelope H (N - 1) x d (s - 1) =
      (1 + (s - 1) ^ d / Real.log x) ^ (s - 1) *
        (s - 1) *
          H.T (ErrorSign.ofDepth N).opposite (s - 1) := by
  unfold errorEnvelope Section13HatLayers.kappaHat
  rw [ErrorSign.ofDepth_pred_eq_opposite hN]
  norm_num [Real.rpow_one]

def Claim14_13PointwisePremise
    (H : Section13HatLayers) (N : ℕ) (D d Δ s x : ℝ) : Prop :=
  errorEnvelope H (N - 1) x d (s - 1) * (Real.log x) ^ (-Δ) ≤
    (Real.log D) ^ (-Δ) * qD H (ErrorSign.ofDepth N).opposite D d Δ s

theorem equation14_14
    (H : Section13HatLayers) (sign : ErrorSign) (D d Δ t : ℝ)
    (ht : 1 < t) :
    qD H sign D d Δ t * t =
      (1 + t ^ d / Real.log D) ^ (t - 1) *
        (t - 1) ^ (H.kappaHat + 1) * H.T sign (t - 1) *
          (t / (t - 1)) ^ (1 + Δ) := by
  have ht0 : 0 < t := lt_trans (by norm_num) ht
  have htm0 : 0 < t - 1 := sub_pos.mpr ht
  have hratio : 0 < t / (t - 1) := div_pos ht0 htm0
  rw [qD]
  rw [show H.kappaHat - 1 + 1 = H.kappaHat by ring]
  rw [Real.rpow_add htm0, Real.rpow_add hratio]
  rw [Real.rpow_one, Real.rpow_one]
  field_simp

theorem equation14_15
    (H : Section13HatLayers) (sign : ErrorSign) (D d Δ t : ℝ)
    (ht : 1 < t) :
    lambda H sign D d 1 (t - 1) * (t / (t - 1)) ^ (1 + Δ) =
      qD H sign D d Δ t * t := by
  rw [lambda]
  norm_num
  exact (equation14_14 H sign D d Δ t ht).symm

private lemma errorBase_pos {D d s : ℝ} (hD : 1 < D) (hs : 0 ≤ s) :
    0 < 1 + s ^ d / Real.log D := by
  exact add_pos_of_pos_of_nonneg zero_lt_one
    (div_nonneg (Real.rpow_nonneg hs _) (Real.log_pos hD).le)

theorem errorEnvelope_nonneg
    (H : Section13HatLayers) (N : ℕ) {D d s : ℝ}
    (hD : 1 < D) (hs : 0 ≤ s) (hT : 0 ≤ H.T (ErrorSign.ofDepth N) s) :
    0 ≤ errorEnvelope H N D d s := by
  unfold errorEnvelope
  have hbase : 0 ≤ 1 + s ^ d / Real.log D := (errorBase_pos hD hs).le
  exact mul_nonneg
    (mul_nonneg (Real.rpow_nonneg hbase _) (Real.rpow_nonneg hs _)) hT

theorem lambda_nonneg
    (H : Section13HatLayers) (sign : ErrorSign) {D d ε t : ℝ}
    (hD : 1 < D) (hε : 0 ≤ ε) (ht : 0 ≤ t) (hT : 0 ≤ H.T sign t) :
    0 ≤ lambda H sign D d ε t := by
  unfold lambda
  have hte : 0 ≤ t + ε := add_nonneg ht hε
  have hbase : 0 ≤ 1 + (t + ε) ^ d / Real.log D := (errorBase_pos hD hte).le
  exact mul_nonneg
    (mul_nonneg (Real.rpow_nonneg hbase _) (Real.rpow_nonneg ht _)) hT

theorem qD_pos
    (H : Section13HatLayers) (sign : ErrorSign) {D d Δ s : ℝ}
    (hD : 1 < D) (hs : 1 < s) (hT : 0 < H.T sign (s - 1)) :
    0 < qD H sign D d Δ s := by
  unfold qD
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hsm0 : 0 < s - 1 := sub_pos.mpr hs
  have hbase : 0 < 1 + s ^ d / Real.log D := errorBase_pos hD hs0.le
  exact mul_pos
    (mul_pos
      (mul_pos (Real.rpow_pos_of_pos hbase _) (Real.rpow_pos_of_pos hsm0 _)) hT)
    (Real.rpow_pos_of_pos (div_pos hs0 hsm0) _)

theorem lambda_pos
    (H : Section13HatLayers) (sign : ErrorSign) {D d ε t : ℝ}
    (hD : 1 < D) (hε : 0 ≤ ε) (ht : 0 < t) (hT : 0 < H.T sign t) :
    0 < lambda H sign D d ε t := by
  unfold lambda
  have hte : 0 < t + ε := add_pos_of_pos_of_nonneg ht hε
  have hbase : 0 < 1 + (t + ε) ^ d / Real.log D := errorBase_pos hD hte.le
  exact mul_pos
    (mul_pos (Real.rpow_pos_of_pos hbase _) (Real.rpow_pos_of_pos ht _)) hT

def Claim14_6_MonotoneLambdaPremise
    (H : Section13HatLayers) (D d σ : ℝ) : Prop :=
  ∀ sign ε, ε = 0 ∨ ε = 1 →
    AntitoneOn (lambda H sign D d ε) (Icc (H.betaHat + sign.epsilon) σ)

def Claim14_6_MonotoneQPremise
    (H : Section13HatLayers) (D d Δ σ : ℝ) : Prop :=
  ∀ sign : ErrorSign,
    AntitoneOn (fun t => qD H sign.opposite D d Δ t * t)
      (Ioc (H.betaHat + sign.epsilon) σ)

end SuzukiLemma144KappaOne
end MathlibNt.SieveTheory.SwitchingPrinciple

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiSection13HatLayersKappaOne
section

open Set Filter Topology MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

def weightedHat (H : Section13HatLayers) (sign : ErrorSign) (s : ℝ) : ℝ :=
  s ^ 2 * H.T sign s

structure Section13HatContract (H : Section13HatLayers) (β : ℝ) : Prop where
  betaHat_eq : H.betaHat = β
  beta_gt_one : 1 < β
  continuous : ∀ sign, ContinuousOn (H.T sign) (Ioi 0)
  positive : ∀ sign s, 0 < s → 0 < H.T sign s
  initial_plus : ∀ s, 0 < s → s ≤ β + 1 → weightedHat H .plus s = β - 1
  initial_minus : ∀ s, 0 < s → s ≤ β → weightedHat H .minus s = β
  dde : ∀ sign s, β + sign.epsilon < s →
    HasDerivAt (weightedHat H sign) (-s * H.T sign.opposite (s - 1)) s
  weighted_tendsto_zero : ∀ sign,
    Tendsto (weightedHat H sign) atTop (𝓝 0)

@[simp] theorem lambda_eq_perturb_mul_weightedHat
    (H : Section13HatLayers) (sign : ErrorSign) (D d ε t : ℝ) :
    lambda H sign D d ε t =
      (1 + (t + ε) ^ d / Real.log D) ^ t * weightedHat H sign t := by
  norm_num [lambda, weightedHat, Section13HatLayers.kappaHat]
  ac_rfl

theorem AntitoneOn.mul_nonneg_on {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : AntitoneOn f S) (hg : AntitoneOn g S)
    (hf0 : ∀ x ∈ S, 0 ≤ f x) (hg0 : ∀ x ∈ S, 0 ≤ g x) :
    AntitoneOn (fun x => f x * g x) S := by
  intro x hx y hy hxy
  exact mul_le_mul (hf hx hy hxy) (hg hx hy hxy) (hg0 y hy) (hf0 x hx)

theorem ratio_rpow_antitoneOn_Ioi {Δ : ℝ} (hΔ : -1 ≤ Δ) :
    AntitoneOn (fun t : ℝ => (t / (t - 1)) ^ (1 + Δ)) (Ioi 1) := by
  intro x hx y hy hxy
  have hxm : 0 < x - 1 := sub_pos.mpr hx
  have hym : 0 < y - 1 := sub_pos.mpr hy
  have hratio : y / (y - 1) ≤ x / (x - 1) := by
    rw [div_le_div_iff₀ hym hxm]
    nlinarith
  exact Real.rpow_le_rpow
    (div_nonneg (zero_lt_one.trans hy).le (sub_nonneg.mpr hy.le)) hratio (by linarith)

theorem qD_mul_antitoneOn_of_factors
    (H : Section13HatLayers) (sign : ErrorSign) (D d Δ : ℝ) {S : Set ℝ}
    (hLambda : AntitoneOn (fun t => lambda H sign.opposite D d 1 (t - 1)) S)
    (hRatio : AntitoneOn (fun t : ℝ => (t / (t - 1)) ^ (1 + Δ)) S)
    (hLambda0 : ∀ t ∈ S, 0 ≤ lambda H sign.opposite D d 1 (t - 1))
    (hRatio0 : ∀ t ∈ S, 0 ≤ (t / (t - 1)) ^ (1 + Δ))
    (hgt1 : ∀ t ∈ S, 1 < t) :
    AntitoneOn (fun t => qD H sign.opposite D d Δ t * t) S := by
  intro x hx y hy hxy
  change qD H sign.opposite D d Δ y * y ≤ qD H sign.opposite D d Δ x * x
  rw [← equation14_15 H sign.opposite D d Δ x (hgt1 x hx),
      ← equation14_15 H sign.opposite D d Δ y (hgt1 y hy)]
  exact AntitoneOn.mul_nonneg_on hLambda hRatio hLambda0 hRatio0 hx hy hxy

theorem qD_mul_antitoneOn_of_shifted_lambda
    (H : Section13HatLayers) (sign : ErrorSign) (D d Δ : ℝ) {S : Set ℝ}
    (hΔ : -1 ≤ Δ) (hS : S ⊆ Ioi (1 : ℝ))
    (hLambda : AntitoneOn (fun t => lambda H sign.opposite D d 1 (t - 1)) S)
    (hLambda0 : ∀ t ∈ S, 0 ≤ lambda H sign.opposite D d 1 (t - 1)) :
    AntitoneOn (fun t => qD H sign.opposite D d Δ t * t) S := by
  apply qD_mul_antitoneOn_of_factors H sign D d Δ hLambda
  · exact (ratio_rpow_antitoneOn_Ioi hΔ).mono hS
  · exact hLambda0
  · intro t ht
    exact Real.rpow_nonneg
      (div_nonneg (zero_lt_one.trans (hS ht)).le (sub_nonneg.mpr (hS ht).le)) _
  · exact fun t ht => hS ht

def hatTailIntegrand (H : Section13HatLayers) (sign : ErrorSign) (t : ℝ) : ℝ :=
  t * H.T sign.opposite (t - 1)

theorem integrableOn_hatTailIntegrand_Ioi
    {H : Section13HatLayers} {β a : ℝ} (hH : Section13HatContract H β)
    (sign : ErrorSign) (ha : β + sign.epsilon < a) :
    IntegrableOn (hatTailIntegrand H sign) (Ioi a) := by
  let f : ℝ → ℝ := weightedHat H sign
  let f' : ℝ → ℝ := fun t => -hatTailIntegrand H sign t
  have hcont : ContinuousWithinAt f (Ici a) a :=
    (hH.dde sign a ha).continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ Ioi a, HasDerivAt f (f' x) x := by
    intro x hx
    simpa [f, f', hatTailIntegrand, neg_mul] using hH.dde sign x (ha.trans hx)
  have hnonpos : ∀ x ∈ Ioi a, f' x ≤ 0 := by
    intro x hx
    have hx1 : 1 < x := by
      have hβ : 1 < β := hH.beta_gt_one
      have hax : a < x := hx
      cases sign <;> simp [ErrorSign.epsilon] at ha <;> linarith
    dsimp only [f', hatTailIntegrand]
    exact neg_nonpos.mpr (mul_nonneg (zero_le_one.trans hx1.le)
      (le_of_lt (hH.positive sign.opposite (x - 1) (sub_pos.mpr hx1))))
  have hi : IntegrableOn f' (Ioi a) :=
    integrableOn_Ioi_deriv_of_nonpos hcont hderiv hnonpos
      (by simpa only [f] using hH.weighted_tendsto_zero sign)
  have hineg := hi.neg
  change IntegrableOn (fun t => -f' t) (Ioi a) at hineg
  dsimp only [f'] at hineg
  simpa only [neg_neg] using hineg

theorem integral_Ioi_hatTailIntegrand
    {H : Section13HatLayers} {β a : ℝ} (hH : Section13HatContract H β)
    (sign : ErrorSign) (ha : β + sign.epsilon < a) :
    (∫ t in Ioi a, hatTailIntegrand H sign t) = weightedHat H sign a := by
  let f : ℝ → ℝ := weightedHat H sign
  let f' : ℝ → ℝ := fun t => -hatTailIntegrand H sign t
  have hcont : ContinuousWithinAt f (Ici a) a :=
    (hH.dde sign a ha).continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ Ioi a, HasDerivAt f (f' x) x := by
    intro x hx
    simpa [f, f', hatTailIntegrand, neg_mul] using hH.dde sign x (ha.trans hx)
  have hnonpos : ∀ x ∈ Ioi a, f' x ≤ 0 := by
    intro x hx
    have hx1 : 1 < x := by
      have hβ : 1 < β := hH.beta_gt_one
      have hax : a < x := hx
      cases sign <;> simp [ErrorSign.epsilon] at ha <;> linarith
    dsimp only [f', hatTailIntegrand]
    exact neg_nonpos.mpr (mul_nonneg (zero_le_one.trans hx1.le)
      (le_of_lt (hH.positive sign.opposite (x - 1) (sub_pos.mpr hx1))))
  have h := integral_Ioi_of_hasDerivAt_of_nonpos hcont hderiv hnonpos
    (by simpa only [f] using hH.weighted_tendsto_zero sign)
  simpa only [f', MeasureTheory.integral_neg, zero_sub, neg_inj] using h

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma133WeightedTail
section

open Set Filter Topology MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

lemma integral_hatTailIntegrand_closedThreshold
    {H : Section13HatLayers} {β a b : ℝ} (hH : Section13HatContract H β)
    (sign : ErrorSign) (ha : β + sign.epsilon ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, hatTailIntegrand H sign t) =
      weightedHat H sign a - weightedHat H sign b := by
  let g : ℝ → ℝ := fun t => hatTailIntegrand H sign t
  let f : ℝ → ℝ := -weightedHat H sign
  have heps : 0 ≤ sign.epsilon := by
    cases sign <;> simp [ErrorSign.epsilon]
  have ha1 : 1 < a := by linarith [hH.beta_gt_one]
  have hTcont : ContinuousOn (H.T sign) (Icc a b) :=
    (hH.continuous sign).mono (by
      intro x hx
      exact (zero_lt_one.trans ha1).trans_le hx.1)
  have hfcont : ContinuousOn f (Icc a b) := by
    exact ((continuousOn_id.pow 2).mul hTcont).neg
  have hgcont : ContinuousOn g (Icc a b) := by
    apply continuousOn_id.mul
    exact (hH.continuous sign.opposite).comp
      (continuousOn_id.sub continuousOn_const) (by
        intro x hx
        exact sub_pos.mpr (ha1.trans_le hx.1))
  have hderiv : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x := by
    intro x hx
    simpa [f, g, hatTailIntegrand, neg_mul] using
      (hH.dde sign x (lt_of_le_of_lt ha hx.1)).neg
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    hfcont hderiv (hgcont.intervalIntegrable_of_Icc hab)
  change (∫ t in a..b, g t) = _
  rw [hFTC]
  change -weightedHat H sign b - (-weightedHat H sign a) = _
  ring

theorem lemma13_3_weightedTail_strict_closedRange
    {H : Section13HatLayers} {β θ s σ : ℝ}
    (hH : Section13HatContract H β) (sign : ErrorSign)
    (hθ : 0 ≤ θ) (hs : β + sign.epsilon ≤ s) (hsσ : s ≤ σ) :
    (∫ t in s..σ, ((t - 1) / t) ^ θ * hatTailIntegrand H sign t) <
      weightedHat H sign s := by
  have heps : 0 ≤ sign.epsilon := by
    cases sign <;> simp [ErrorSign.epsilon]
  have hs1 : 1 < s := by linarith [hH.beta_gt_one]
  have hs0 : 0 < s := zero_lt_one.trans hs1
  have hWs : 0 < weightedHat H sign s :=
    mul_pos (sq_pos_of_pos hs0) (hH.positive sign s hs0)
  rcases hsσ.eq_or_lt with rfl | hsσlt
  · simpa using hWs
  · have hσ1 : 1 < σ := hs1.trans hsσlt
    have hWσ : 0 < weightedHat H sign σ := by
      have hσ0 : 0 < σ := zero_lt_one.trans hσ1
      exact mul_pos (sq_pos_of_pos hσ0) (hH.positive sign σ hσ0)
    have htailcont : ContinuousOn (hatTailIntegrand H sign) (Icc s σ) := by
      apply continuousOn_id.mul
      exact (hH.continuous sign.opposite).comp
        (continuousOn_id.sub continuousOn_const) (by
          intro t ht
          exact sub_pos.mpr (hs1.trans_le ht.1))
    have hratio : ContinuousOn (fun t : ℝ => (t - 1) / t) (Icc s σ) :=
      (continuousOn_id.sub continuousOn_const).div continuousOn_id (by
        intro t ht
        exact ne_of_gt (hs0.trans_le ht.1))
    have hweightcont : ContinuousOn (fun t : ℝ => ((t - 1) / t) ^ θ) (Icc s σ) := by
      apply hratio.rpow continuousOn_const
      intro t ht
      left
      exact ne_of_gt (div_pos (sub_pos.mpr (hs1.trans_le ht.1))
        (hs0.trans_le ht.1))
    have hweightedcont : ContinuousOn
        (fun t : ℝ => ((t - 1) / t) ^ θ * hatTailIntegrand H sign t)
        (Icc s σ) := hweightcont.mul htailcont
    have hpoint : ∀ t ∈ Icc s σ,
        ((t - 1) / t) ^ θ * hatTailIntegrand H sign t ≤
          hatTailIntegrand H sign t := by
      intro t ht
      have ht1 : 1 < t := hs1.trans_le ht.1
      have ht0 : 0 < t := zero_lt_one.trans ht1
      have hbase0 : 0 ≤ (t - 1) / t := (div_pos (sub_pos.mpr ht1) ht0).le
      have hbase1 : (t - 1) / t ≤ 1 := (div_le_one ht0).2 (by linarith)
      have hw1 : ((t - 1) / t) ^ θ ≤ 1 := Real.rpow_le_one hbase0 hbase1 hθ
      have htail0 : 0 ≤ hatTailIntegrand H sign t :=
        (mul_pos ht0 (hH.positive sign.opposite (t - 1) (sub_pos.mpr ht1))).le
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hw1 htail0
    have hmono :
        (∫ t in s..σ, ((t - 1) / t) ^ θ * hatTailIntegrand H sign t) ≤
          ∫ t in s..σ, hatTailIntegrand H sign t :=
      intervalIntegral.integral_mono_on hsσ
        (hweightedcont.intervalIntegrable_of_Icc hsσ)
        (htailcont.intervalIntegrable_of_Icc hsσ) hpoint
    have hfinite := integral_hatTailIntegrand_closedThreshold hH sign hs hsσ
    have hunweighted :
        (∫ t in s..σ, hatTailIntegrand H sign t) < weightedHat H sign s := by
      rw [hfinite]
      linarith
    exact hmono.trans_lt hunweighted

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiClaim146Integral
section

open Set Filter Topology MeasureTheory intervalIntegral

namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

lemma continuousOn_qD_Icc_of_contract
    {H : Section13HatLayers} {β D d Δ s σ : ℝ}
    (hH : Section13HatContract H β) (sign : ErrorSign)
    (hD : 1 < D) (hs : 1 < s) :
    ContinuousOn (qD H sign D d Δ) (Icc s σ) := by
  unfold qD
  have hlog : 0 < Real.log D := Real.log_pos hD
  have htpos : ∀ t ∈ Icc s σ, 0 < t := fun t ht => (zero_lt_one.trans hs).trans_le ht.1
  have htmpos : ∀ t ∈ Icc s σ, 0 < t - 1 := fun t ht => sub_pos.mpr (hs.trans_le ht.1)
  have htpow : ContinuousOn (fun t : ℝ => t ^ d) (Icc s σ) :=
    continuousOn_id.rpow continuousOn_const (fun t ht => Or.inl (ne_of_gt (htpos t ht)))
  have hbase : ContinuousOn (fun t : ℝ => 1 + t ^ d / Real.log D) (Icc s σ) :=
    continuousOn_const.add (htpow.div_const _)
  have hbasePos : ∀ t ∈ Icc s σ, 0 < 1 + t ^ d / Real.log D := by
    intro t ht
    have : 0 ≤ t ^ d / Real.log D :=
      div_nonneg (Real.rpow_nonneg (htpos t ht).le _) hlog.le
    linarith
  have houter : ContinuousOn
      (fun t : ℝ => (1 + t ^ d / Real.log D) ^ (t - 1)) (Icc s σ) :=
    hbase.rpow (continuousOn_id.sub continuousOn_const)
      (fun t ht => Or.inl (ne_of_gt (hbasePos t ht)))
  have hshift : ContinuousOn (fun t : ℝ => (t - 1) ^ (H.kappaHat - 1 + 1))
      (Icc s σ) :=
    (continuousOn_id.sub continuousOn_const).rpow continuousOn_const
      (fun t ht => Or.inl (ne_of_gt (htmpos t ht)))
  have hratio : ContinuousOn (fun t : ℝ => t / (t - 1)) (Icc s σ) :=
    continuousOn_id.div (continuousOn_id.sub continuousOn_const)
      (fun t ht => ne_of_gt (htmpos t ht))
  have hratioPow : ContinuousOn (fun t : ℝ => (t / (t - 1)) ^ Δ) (Icc s σ) :=
    hratio.rpow continuousOn_const (fun t ht =>
      Or.inl (ne_of_gt (div_pos (htpos t ht) (htmpos t ht))))
  have hTshift : ContinuousOn (fun t : ℝ => H.T sign (t - 1)) (Icc s σ) := by
    exact (hH.continuous sign).comp (continuousOn_id.sub continuousOn_const) (by
      intro t ht
      exact sub_pos.mpr (hs.trans_le ht.1))
  exact ((houter.mul hshift).mul hTshift).mul hratioPow

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiClaim146Quantitative
section

open Set Filter Topology
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

noncomputable def perturbation (D d ε t : ℝ) : ℝ :=
  (1 + (t + ε) ^ d / Real.log D) ^ t

lemma tendsto_fixed_perturbation
    (d t : ℝ) :
    Tendsto (fun D : ℝ => perturbation D d 0 t) atTop (𝓝 1) := by
  have hdiv : Tendsto (fun D : ℝ => t ^ d / Real.log D) atTop (𝓝 0) :=
    Real.tendsto_log_atTop.const_div_atTop (t ^ d)
  have hbase : Tendsto (fun D : ℝ => 1 + t ^ d / Real.log D) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hdiv
  simpa [perturbation] using hbase.rpow_const (Or.inl one_ne_zero)

noncomputable def perturbationSlope (D d ε t : ℝ) : ℝ :=
  Real.log (1 + (t + ε) ^ d / Real.log D) +
    t * (d * (t + ε) ^ (d - 1) / Real.log D) /
      (1 + (t + ε) ^ d / Real.log D)

lemma perturbationSlope_le
    {D d ε t σ : ℝ} (hlog : 0 < Real.log D) (hd : 0 ≤ d)
    (ht : 1 ≤ t) (htσ : t ≤ σ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    perturbationSlope D d ε t ≤
      (1 + σ * d) * (σ + 1) ^ d / Real.log D := by
  let x := t + ε
  let u := x ^ d / Real.log D
  have hx1 : 1 ≤ x := by dsimp [x]; linarith
  have hx0 : 0 ≤ x := le_trans (by norm_num) hx1
  have hu0 : 0 ≤ u := div_nonneg (Real.rpow_nonneg hx0 _) hlog.le
  have hB1 : 1 ≤ 1 + u := by linarith
  have hBpos : 0 < 1 + u := lt_of_lt_of_le (by norm_num) hB1
  have hlogB : Real.log (1 + u) ≤ u := by
    linarith [Real.log_le_sub_one_of_pos hBpos]
  have hxm : x ^ (d - 1) ≤ x ^ d :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hnum0 : 0 ≤ d * x ^ (d - 1) / Real.log D :=
    div_nonneg (mul_nonneg hd (Real.rpow_nonneg hx0 _)) hlog.le
  have hdiv : (d * x ^ (d - 1) / Real.log D) / (1 + u) ≤
      d * x ^ (d - 1) / Real.log D := div_le_self hnum0 hB1
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hσ0 : 0 ≤ σ := ht0.trans htσ
  have hterm1 : (t * (d * x ^ (d - 1) / Real.log D)) / (1 + u) ≤
      σ * (d * x ^ d / Real.log D) := by
    rw [show (t * (d * x ^ (d - 1) / Real.log D)) / (1 + u) =
      t * ((d * x ^ (d - 1) / Real.log D) / (1 + u)) by ring]
    calc
      t * ((d * x ^ (d - 1) / Real.log D) / (1 + u)) ≤
          t * (d * x ^ (d - 1) / Real.log D) :=
        mul_le_mul_of_nonneg_left hdiv ht0
      _ ≤ t * (d * x ^ d / Real.log D) := by
        gcongr
      _ ≤ σ * (d * x ^ d / Real.log D) := by
        gcongr
  have hxσ : x ≤ σ + 1 := by dsimp [x]; linarith
  have hxpow : x ^ d ≤ (σ + 1) ^ d :=
    Real.rpow_le_rpow hx0 hxσ hd
  dsimp [perturbationSlope, x, u] at *
  calc
    Real.log (1 + (t + ε) ^ d / Real.log D) +
        t * (d * (t + ε) ^ (d - 1) / Real.log D) /
          (1 + (t + ε) ^ d / Real.log D) ≤
        (t + ε) ^ d / Real.log D +
          σ * (d * (t + ε) ^ d / Real.log D) := add_le_add hlogB hterm1
    _ = (1 + σ * d) * (t + ε) ^ d / Real.log D := by ring
    _ ≤ (1 + σ * d) * (σ + 1) ^ d / Real.log D := by
      gcongr

private lemma rpow_deriv_factor {B F t : ℝ} (hB : 0 < B) :
    F * t * B ^ (t - 1) + B ^ t * Real.log B =
      B ^ t * (Real.log B + t * F / B) := by
  rw [Real.rpow_sub hB, Real.rpow_one]
  field_simp [ne_of_gt hB]
  ring

lemma hasDerivAt_perturbation
    {D d ε t : ℝ} (hlog : 0 < Real.log D) (hte : 0 < t + ε) :
    HasDerivAt (perturbation D d ε)
      (perturbation D d ε t *
        (Real.log (1 + (t + ε) ^ d / Real.log D) +
          t * (d * (t + ε) ^ (d - 1) / Real.log D) /
            (1 + (t + ε) ^ d / Real.log D))) t := by
  let B : ℝ → ℝ := fun x => 1 + (x + ε) ^ d / Real.log D
  have hpow0 := ((hasDerivAt_id t).add_const ε).rpow_const
    (p := d) (Or.inl (ne_of_gt hte))
  have hpow : HasDerivAt (fun x : ℝ => (x + ε) ^ d)
      (d * (t + ε) ^ (d - 1)) t := by
    convert hpow0 using 1 <;> simp only [id_eq]; ring
  have hB : HasDerivAt B (d * (t + ε) ^ (d - 1) / Real.log D) t := by
    simpa [B] using hpow.div_const (Real.log D) |>.const_add 1
  have hBpos : 0 < B t := by
    dsimp [B]
    have hu : 0 ≤ (t + ε) ^ d / Real.log D :=
      div_nonneg (Real.rpow_nonneg hte.le _) hlog.le
    linarith
  have hout := hB.rpow (hasDerivAt_id t) hBpos
  have hout' : HasDerivAt (fun x => B x ^ x)
      ((d * (t + ε) ^ (d - 1) / Real.log D) * t * B t ^ (t - 1) +
        B t ^ t * Real.log (B t)) t := by
    simpa only [id_eq, one_mul] using hout
  have hfac := rpow_deriv_factor (B := B t)
    (F := d * (t + ε) ^ (d - 1) / Real.log D) (t := t) hBpos
  rw [show perturbation D d ε = fun x => B x ^ x by rfl]
  change HasDerivAt (fun x => B x ^ x)
    (B t ^ t * (Real.log (B t) +
      t * (d * (t + ε) ^ (d - 1) / Real.log D) / B t)) t
  rw [← hfac]
  exact hout'

lemma hasDerivAt_lambda_of_contract
    {H : Section13HatLayers} {β D d ε t : ℝ}
    (hH : Section13HatContract H β) (sign : ErrorSign)
    (hlog : 0 < Real.log D) (hte : 0 < t + ε)
    (hthreshold : β + sign.epsilon < t) :
    HasDerivAt (lambda H sign D d ε)
      (perturbation D d ε t *
        (weightedHat H sign t *
          (Real.log (1 + (t + ε) ^ d / Real.log D) +
            t * (d * (t + ε) ^ (d - 1) / Real.log D) /
              (1 + (t + ε) ^ d / Real.log D)) -
          t * H.T sign.opposite (t - 1))) t := by
  have hfun : lambda H sign D d ε =
      fun x => perturbation D d ε x * weightedHat H sign x := by
    funext x
    simp only [lambda_eq_perturb_mul_weightedHat, perturbation]
  rw [hfun]
  change HasDerivAt (perturbation D d ε * weightedHat H sign)
    (perturbation D d ε t *
      (weightedHat H sign t *
        (Real.log (1 + (t + ε) ^ d / Real.log D) +
          t * (d * (t + ε) ^ (d - 1) / Real.log D) /
            (1 + (t + ε) ^ d / Real.log D)) -
        t * H.T sign.opposite (t - 1))) t
  have hp := hasDerivAt_perturbation (d := d) hlog hte
  have hw := hH.dde sign t hthreshold
  have hprod := hp.mul hw
  rw [show perturbation D d ε t *
      (weightedHat H sign t *
        (Real.log (1 + (t + ε) ^ d / Real.log D) +
          t * (d * (t + ε) ^ (d - 1) / Real.log D) /
            (1 + (t + ε) ^ d / Real.log D)) -
        t * H.T sign.opposite (t - 1)) =
      perturbation D d ε t *
          (Real.log (1 + (t + ε) ^ d / Real.log D) +
            t * (d * (t + ε) ^ (d - 1) / Real.log D) /
              (1 + (t + ε) ^ d / Real.log D)) * weightedHat H sign t +
        perturbation D d ε t * (-t * H.T sign.opposite (t - 1)) by ring]
  exact hprod

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiClaim146ShortInterval
section

open Set Filter Topology
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

private lemma hasDerivAt_shifted_perturbation
    {D d t : ℝ} (hlog : 0 < Real.log D) (ht : 1 < t) :
    HasDerivAt (fun x => perturbation D d 1 (x - 1))
      (perturbation D d 1 (t - 1) * perturbationSlope D d 1 (t - 1)) t := by
  simpa only [Function.comp_def, id_eq, one_mul, mul_one, perturbationSlope, sub_add_cancel] using
    ((hasDerivAt_perturbation (D := D) (d := d) (ε := 1)
      (t := t - 1) hlog (by linarith)).comp t ((hasDerivAt_id t).sub_const 1))

private lemma hasDerivAt_ratio_rpow
    {Δ t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun x : ℝ => (x / (x - 1)) ^ (1 + Δ))
      (-((1 + Δ) * (t / (t - 1)) ^ (1 + Δ) / (t * (t - 1)))) t := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have htm0 : 0 < t - 1 := sub_pos.mpr ht
  have hr : 0 < t / (t - 1) := div_pos ht0 htm0
  have hq : HasDerivAt (fun x : ℝ => x / (x - 1)) (-1 / (t - 1) ^ 2) t := by
    have h' : HasDerivAt (fun x : ℝ => x / (x - 1))
        ((1 * (t - 1) - t * 1) / (t - 1) ^ 2) t :=
      (hasDerivAt_id t).div ((hasDerivAt_id t).sub_const 1) (ne_of_gt htm0)
    apply h'.congr_deriv
    ring
  have hp := hq.rpow_const (p := 1 + Δ) (Or.inl (ne_of_gt hr))
  convert hp using 1
  rw [Real.rpow_sub_one (ne_of_gt hr)]
  field_simp [ne_of_gt ht0, ne_of_gt htm0, ne_of_gt hr]

lemma perturbationSlope_shift_one_le
    {D d u σ : ℝ} (hlog : 0 < Real.log D) (hd : 0 ≤ d)
    (hu : 0 ≤ u) (huσ : u ≤ σ) :
    perturbationSlope D d 1 u ≤
      (1 + σ * d) * (σ + 1) ^ d / Real.log D := by
  let x := u + 1
  let z := x ^ d / Real.log D
  have hx1 : 1 ≤ x := by dsimp [x]; linarith
  have hx0 : 0 ≤ x := zero_le_one.trans hx1
  have hz0 : 0 ≤ z := div_nonneg (Real.rpow_nonneg hx0 _) hlog.le
  have hB1 : 1 ≤ 1 + z := by linarith
  have hlogB : Real.log (1 + z) ≤ z := by
    linarith [Real.log_le_sub_one_of_pos (lt_of_lt_of_le (by norm_num) hB1)]
  have hxm : x ^ (d - 1) ≤ x ^ d :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hnum0 : 0 ≤ d * x ^ (d - 1) / Real.log D :=
    div_nonneg (mul_nonneg hd (Real.rpow_nonneg hx0 _)) hlog.le
  have hdiv : (d * x ^ (d - 1) / Real.log D) / (1 + z) ≤
      d * x ^ (d - 1) / Real.log D := div_le_self hnum0 hB1
  have hσ0 : 0 ≤ σ := hu.trans huσ
  have hterm : u * (d * x ^ (d - 1) / Real.log D) / (1 + z) ≤
      σ * (d * x ^ d / Real.log D) := by
    rw [show u * (d * x ^ (d - 1) / Real.log D) / (1 + z) =
      u * ((d * x ^ (d - 1) / Real.log D) / (1 + z)) by ring]
    calc
      _ ≤ u * (d * x ^ (d - 1) / Real.log D) :=
        mul_le_mul_of_nonneg_left hdiv hu
      _ ≤ u * (d * x ^ d / Real.log D) := by gcongr
      _ ≤ σ * (d * x ^ d / Real.log D) := by gcongr
  have hxσ : x ≤ σ + 1 := by dsimp [x]; linarith
  have hxpow : x ^ d ≤ (σ + 1) ^ d := Real.rpow_le_rpow hx0 hxσ hd
  dsimp [perturbationSlope, x, z] at *
  calc
    Real.log (1 + (u + 1) ^ d / Real.log D) +
        u * (d * (u + 1) ^ (d - 1) / Real.log D) /
          (1 + (u + 1) ^ d / Real.log D) ≤
        (u + 1) ^ d / Real.log D +
          σ * (d * (u + 1) ^ d / Real.log D) := add_le_add hlogB hterm
    _ = (1 + σ * d) * (u + 1) ^ d / Real.log D := by ring
    _ ≤ (1 + σ * d) * (σ + 1) ^ d / Real.log D := by gcongr

lemma qD_mul_eq_short_minus
    {H : Section13HatLayers} {β D d Δ t : ℝ}
    (hH : Section13HatContract H β) (ht : 1 < t) (htop : t ≤ β + 2) :
    qD H ErrorSign.plus D d Δ t * t =
      (β - 1) * perturbation D d 1 (t - 1) *
        (t / (t - 1)) ^ (1 + Δ) := by
  rw [← equation14_15 H ErrorSign.plus D d Δ t ht]
  rw [lambda_eq_perturb_mul_weightedHat]
  rw [hH.initial_plus (t - 1) (by linarith) (by linarith)]
  simp only [perturbation]
  ring

lemma qD_mul_antitoneOn_short_minus
    {H : Section13HatLayers} {β D d Δ τ σ ρ : ℝ}
    (hH : Section13HatContract H β)
    (hd : 0 ≤ d) (_hΔ : -1 ≤ Δ) (hρ : 0 < ρ)
    (hlog : 0 < Real.log D)
    (hDlarge : (1 + σ * d) * (σ + 1) ^ d ≤ ρ * Real.log D)
    (hτlower : β ≤ τ) (hτupper : τ ≤ β + 2) (hτσ : τ ≤ σ)
    (hshort : ρ * (σ * (σ - 1)) ≤ 1 + Δ) :
    AntitoneOn (fun t => qD H ErrorSign.plus D d Δ t * t) (Ioc β τ) := by
  have hβ1 : 1 < β := hH.beta_gt_one
  let f : ℝ → ℝ := fun t =>
    (β - 1) * perturbation D d 1 (t - 1) * (t / (t - 1)) ^ (1 + Δ)
  have hEq : ∀ t ∈ Ioc β τ, qD H ErrorSign.plus D d Δ t * t = f t := by
    intro t ht
    exact qD_mul_eq_short_minus hH (hβ1.trans ht.1) (ht.2.trans hτupper)
  have hf : AntitoneOn f (Icc β τ) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc β τ)
    · intro t ht
      have ht1 : 1 < t := hβ1.trans_le ht.1
      exact ((((hasDerivAt_shifted_perturbation hlog ht1).const_mul (β - 1)).mul
        (hasDerivAt_ratio_rpow ht1)).continuousAt.continuousWithinAt)
    · intro t ht
      have htI : t ∈ Icc β τ := interior_subset ht
      have ht1 : 1 < t := hβ1.trans_le htI.1
      exact (((hasDerivAt_shifted_perturbation hlog ht1).const_mul (β - 1)).mul
        (hasDerivAt_ratio_rpow ht1)).differentiableAt.differentiableWithinAt
    · intro t ht
      have htI : t ∈ Icc β τ := interior_subset ht
      have htβ : β < t := by
        rw [interior_Icc] at ht
        exact ht.1
      have ht1 : 1 < t := hβ1.trans htβ
      have htσ : t ≤ σ := htI.2.trans hτσ
      have hslope := perturbationSlope_shift_one_le (D := D) (d := d)
        (u := t - 1) (σ := σ) hlog hd (by linarith) (by linarith)
      have hC : (1 + σ * d) * (σ + 1) ^ d / Real.log D ≤ ρ :=
        (div_le_iff₀ hlog).2 (by simpa [mul_comm] using hDlarge)
      have hslopeρ : perturbationSlope D d 1 (t - 1) ≤ ρ := hslope.trans hC
      have htt : 0 < t * (t - 1) := mul_pos (zero_lt_one.trans ht1) (sub_pos.mpr ht1)
      have httσ : t * (t - 1) ≤ σ * (σ - 1) := by nlinarith
      have hratio : ρ ≤ (1 + Δ) / (t * (t - 1)) := by
        rw [le_div_iff₀ htt]
        calc
          ρ * (t * (t - 1)) ≤ ρ * (σ * (σ - 1)) :=
            mul_le_mul_of_nonneg_left httσ hρ.le
          _ ≤ 1 + Δ := hshort
      have hbracket : perturbationSlope D d 1 (t - 1) -
          (1 + Δ) / (t * (t - 1)) ≤ 0 := by linarith
      have hp0 : 0 ≤ perturbation D d 1 (t - 1) := by
        apply Real.rpow_nonneg
        have : 0 ≤ t ^ d / Real.log D :=
          div_nonneg (Real.rpow_nonneg (zero_lt_one.trans ht1).le _) hlog.le
        simpa [perturbation] using (show 0 ≤ 1 + t ^ d / Real.log D by linarith)
      have hr0 : 0 ≤ (t / (t - 1)) ^ (1 + Δ) := Real.rpow_nonneg
        (div_nonneg (zero_lt_one.trans ht1).le (sub_pos.mpr ht1).le) _
      have hβ0 : 0 ≤ β - 1 := by linarith
      have hderiv : deriv f t =
          ((β - 1) * perturbation D d 1 (t - 1)) *
              perturbationSlope D d 1 (t - 1) * (t / (t - 1)) ^ (1 + Δ) +
            ((β - 1) * perturbation D d 1 (t - 1)) *
              (-((1 + Δ) * (t / (t - 1)) ^ (1 + Δ) / (t * (t - 1)))) := by
        have hraw := (((hasDerivAt_shifted_perturbation
          (D := D) (d := d) (t := t) hlog ht1).const_mul (β - 1)).mul
          (hasDerivAt_ratio_rpow (Δ := Δ) (t := t) ht1)).deriv
        change deriv ((fun y => (β - 1) * perturbation D d 1 (y - 1)) *
          fun x => (x / (x - 1)) ^ (1 + Δ)) t = _
        rw [hraw]
        ring
      rw [hderiv]
      rw [show ((β - 1) * perturbation D d 1 (t - 1)) *
              perturbationSlope D d 1 (t - 1) * (t / (t - 1)) ^ (1 + Δ) +
            ((β - 1) * perturbation D d 1 (t - 1)) *
              (-((1 + Δ) * (t / (t - 1)) ^ (1 + Δ) / (t * (t - 1)))) =
          (β - 1) * perturbation D d 1 (t - 1) *
            (t / (t - 1)) ^ (1 + Δ) *
              (perturbationSlope D d 1 (t - 1) - (1 + Δ) / (t * (t - 1))) by ring]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg hβ0 hp0) hr0) hbracket
  intro x hx y hy hxy
  change qD H ErrorSign.plus D d Δ y * y ≤ qD H ErrorSign.plus D d Δ x * x
  rw [hEq x hx, hEq y hy]
  exact hf ⟨hx.1.le, hx.2⟩ ⟨hy.1.le, hy.2⟩ hxy

end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiClaim145CaseAssembly
section

open scoped Classical BigOperators
open MeasureTheory Set

namespace MathlibNt.SieveTheory.SwitchingPrinciple
namespace SuzukiLemma144KappaOne

set_option maxHeartbeats 800000 in
noncomputable def claim14_5VProduct (S : BoundingSieve) (x : ℝ) : ℝ :=
  ∏ p ∈ S.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < x),
    (1 - S.nu p)

set_option maxHeartbeats 800000 in
noncomputable def claim14_5Scale
    (S : BoundingSieve) (H : Section13HatLayers) (N : ℕ)
    (D d Δ σ K s : ℝ) : ℝ :=
  claim14_5VProduct S D * (Real.exp (Real.sqrt K) / (Real.log D * σ)) *
    errorEnvelope H N D d s * (Real.log D) ^ (-Δ)

set_option maxHeartbeats 800000 in
def Claim14_5Bound
    (Tdisc : ℕ → ℝ → ℝ → ℝ) (S : BoundingSieve) (H : Section13HatLayers)
    (N : ℕ) (D z d Δ σ K s C145 : ℝ) : Prop :=
  Tdisc N D z ≤ C145 * claim14_5Scale S H N D d Δ σ K s

set_option maxHeartbeats 800000 in
def Claim14_5Regime (β D σ C1 K ΘK s : ℝ) : Prop :=
  β ≤ s ∧ (Real.log D ≤ C1 * K ^ ΘK ∨ σ ≤ s)

set_option maxHeartbeats 800000 in
noncomputable def qDClamp
    (H : Section13HatLayers) (sign : ErrorSign)
    (D d Δ τ t : ℝ) : ℝ :=
  qD H sign D d Δ (max τ t)

set_option maxHeartbeats 800000 in
@[simp] theorem qDClamp_eq_of_le
    (H : Section13HatLayers) (sign : ErrorSign) (D d Δ : ℝ)
    {τ t : ℝ} (hτt : τ ≤ t) :
    qDClamp H sign D d Δ τ t = qD H sign D d Δ t := by
  simp [qDClamp, max_eq_right hτt]

set_option maxHeartbeats 800000 in
theorem one_div_mul_lambda_eq_errorEnvelope
    (H : Section13HatLayers) {N : ℕ} {D d s : ℝ} (hs : 0 < s) :
    (1 / s) * lambda H (ErrorSign.ofDepth N) D d 0 s =
      errorEnvelope H N D d s := by
  simp only [lambda, errorEnvelope, Section13HatLayers.kappaHat]
  norm_num [Real.rpow_one]
  field_simp [ne_of_gt hs]

end SuzukiLemma144KappaOne
end MathlibNt.SieveTheory.SwitchingPrinciple

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiClaim145CaseII
section

open scoped Classical BigOperators Interval
open MeasureTheory Set Finset

namespace MathlibNt.SieveTheory.SwitchingPrinciple
namespace SuzukiLemma144KappaOne

open SuzukiFiniteContinuousLayers

set_option maxHeartbeats 800000 in
theorem odd_layer_weighted_eq_at_beta_add_one
    {β s : ℝ} {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n)
    (hs : 0 < s) (hsβ : s ≤ β + 1) :
    s * suzukiLayer 1 β n s =
      (β + 1) * suzukiLayer 1 β n (β + 1) := by
  obtain ⟨k, hk⟩ := hn
  have hkpos : 0 < k := by omega
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkpos)
  subst k
  subst n
  let m : ℕ := 2 * j + 1
  have hnform : 2 * (j + 1) + 1 = m + 2 := by dsimp [m]; omega
  rw [hnform]
  have hbpos : 0 < β + 1 := hs.trans_le hsβ
  have hlower_s : recursionLower β s (m + 2) = β + 1 := by
    unfold recursionLower sourceEpsilon
    have hmod : (m + 2) % 2 = 1 := by dsimp [m]; omega
    rw [hmod]
    norm_num only [Nat.cast_one]
    rw [max_eq_right hsβ]
    apply min_eq_left
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    push_cast
    linarith
  have hlower_b : recursionLower β (β + 1) (m + 2) = β + 1 := by
    unfold recursionLower sourceEpsilon
    have hmod : (m + 2) % 2 = 1 := by dsimp [m]; omega
    rw [hmod]
    norm_num only [Nat.cast_one, max_self]
    apply min_eq_left
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    push_cast
    linarith
  calc
    s * suzukiLayer 1 β (m + 2) s =
        s ^ (1 : ℝ) * suzukiLayer 1 β (m + 2) s := by norm_num
    _ = suzukiLayerNumerator 1 β (m + 2) s :=
      rpow_mul_suzukiLayer 1 β (m + 2) hs
    _ = suzukiLayerNumerator 1 β (m + 2) (β + 1) := by
      rw [suzukiLayerNumerator_succ_succ, suzukiLayerNumerator_succ_succ,
        hlower_s, hlower_b]
    _ = (β + 1) ^ (1 : ℝ) * suzukiLayer 1 β (m + 2) (β + 1) :=
      (rpow_mul_suzukiLayer 1 β (m + 2) hbpos).symm
    _ = (β + 1) * suzukiLayer 1 β (m + 2) (β + 1) := by norm_num

set_option maxHeartbeats 800000 in
theorem finiteSourceLayer_caseII_identity
    {β s : ℝ} {N : ℕ} (hN : Odd N)
    (hs : 0 < s) (hsβ : s ≤ β + 1) :
    ((β + 1) / s) * finiteSourceLayer 1 β N (β + 1) +
        finiteSourceLayer 1 β 1 s = finiteSourceLayer 1 β N s := by
  classical
  have hN1 : 1 ≤ N := by rcases hN with ⟨k, rfl⟩; omega
  have hpar : N % 2 = 1 := Nat.odd_iff.mp hN
  have hrepr (x : ℝ) : finiteSourceLayer 1 β N x =
      ∑ n ∈ sourceParityIndices N, suzukiLayer 1 β n x := by
    unfold finiteSourceLayer sourceParityIndices
    rw [hpar]
    simp only [Finset.sum_filter]
  have hone_mem : 1 ∈ sourceParityIndices N := by
    simp [sourceParityIndices, hN1, hpar]
  rw [hrepr, hrepr, finiteSourceLayer_one_eq_suzukiLayer]
  have hsplit_s := Finset.sum_erase_add (sourceParityIndices N)
    (fun n => suzukiLayer 1 β n s) hone_mem
  have hsplit_b := Finset.sum_erase_add (sourceParityIndices N)
    (fun n => suzukiLayer 1 β n (β + 1)) hone_mem
  rw [← hsplit_s, ← hsplit_b]
  have hbase_b : suzukiLayer 1 β 1 (β + 1) = 0 := by
    apply suzukiLayer_eq_zero_of_le 1 β 1
    norm_num
  rw [hbase_b, add_zero]
  have hsum : s * (∑ x ∈ (sourceParityIndices N).erase 1, suzukiLayer 1 β x s) =
      (β + 1) * (∑ x ∈ (sourceParityIndices N).erase 1,
        suzukiLayer 1 β x (β + 1)) := by
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hnmem
    have hnidx := Finset.mem_of_mem_erase hnmem
    have hnrange : 1 ≤ n ∧ n ≤ N := by
      exact Finset.mem_Icc.mp (Finset.mem_filter.mp hnidx).1
    have hnpar : n % 2 = 1 := (Finset.mem_filter.mp hnidx).2.trans hpar
    have hnodd : Odd n := Nat.odd_iff.mpr hnpar
    have hnneq : n ≠ 1 := (Finset.mem_erase.mp hnmem).1
    exact odd_layer_weighted_eq_at_beta_add_one hnodd (by omega) hs hsβ
  have hsne : s ≠ 0 := ne_of_gt hs
  field_simp [hsne]
  nlinarith

end SuzukiLemma144KappaOne
end MathlibNt.SieveTheory.SwitchingPrinciple

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiCaseIEndpointBridge
section

open scoped Classical BigOperators
open Finset

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple

theorem suzukiSupportedBelow_ceil_real
    (S : BoundingSieve) (y : ℝ) :
    suzukiSupportedBelow S ⌈y⌉₊ =
      S.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < y) := by
  ext p
  simp [suzukiSupportedBelow, Nat.lt_ceil]

namespace SwitchingPrinciple.SuzukiLemma144KappaOne

open SuzukiFiniteContinuousLayers

end SwitchingPrinciple.SuzukiLemma144KappaOne
end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiCaseISourceRecurrence
section

open scoped Classical BigOperators
open Finset

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne

theorem suzukiSourceV_eq_recurrence_of_supported_cube
    (S : BoundingSieve) {n D z : ℕ} (hn : 2 ≤ n)
    (hcube : Odd n → ∀ p ∈ suzukiSupportedBelow S z, p ^ 3 < D) :
    suzukiSourceV S n D z =
      ∑ p ∈ suzukiSupportedBelow S z,
        S.nu p * suzukiSourceV S (n - 1) (D ⌈/⌉ p) p := by
  classical
  have hpred : 0 < n - 1 := by omega
  have hnrepr : n - 1 + 1 = n := by omega
  rw [← hnrepr, suzukiSourceV_succ_of_pos S hpred]
  apply sum_subset
  · intro p hp
    exact (mem_filter.mp hp).1
  · intro p hpfull hpsource
    have hpP : p ∈ S.prodPrimes.primeFactors := (mem_filter.mp hpfull).1
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hpP
    have hp0 : 0 < p := hpprime.pos
    have hnotPred : ¬ (D ≤ p ^ ((n - 1 + 1) + 2) ∧
        (Odd (n - 1 + 1) → p ^ 3 < D)) := by
      intro hpreds
      apply hpsource
      exact mem_filter.mpr ⟨hpfull, hpreds⟩
    have hlowerFail : ¬ D ≤ p ^ (n + 2) := by
      intro hlower
      apply hnotPred
      refine ⟨?_, ?_⟩
      · simpa [hnrepr] using hlower
      · intro hnodd
        exact hcube (by simpa [hnrepr] using hnodd) p hpfull
    have hzero : suzukiSourceV S (n - 1) (D ⌈/⌉ p) p = 0 := by
      apply suzukiSourceV_inner_eq_zero_of_outer_lower_fails S (by omega) hp0
      simpa [show n - 1 + 3 = n + 2 by omega] using hlowerFail
    rw [hzero, mul_zero]

theorem sourceParityIndices_odd_eq_insert_image_pred
    {N : ℕ} (hN : Odd N) :
    sourceParityIndices N =
      insert 1 ((sourceParityIndices (N - 1)).image (fun m => m + 1)) := by
  classical
  ext n
  simp only [sourceParityIndices, mem_filter, mem_Icc, mem_insert, mem_image]
  have hN1 : 1 ≤ N := by
    obtain ⟨k, rfl⟩ := hN
    omega
  constructor
  · rintro ⟨⟨hn1, hnN⟩, hpar⟩
    by_cases hn : n = 1
    · exact Or.inl hn
    · right
      refine ⟨n - 1, ?_, by omega⟩
      constructor
      · constructor <;> omega
      · have hNodd : N % 2 = 1 := Nat.odd_iff.mp hN
        omega
  · rintro (rfl | ⟨m, ⟨⟨hm1, hmN⟩, hmpar⟩, rfl⟩)
    · exact ⟨⟨le_rfl, hN1⟩, by simpa using (Nat.odd_iff.mp hN).symm⟩
    · constructor
      · constructor <;> omega
      · have hNodd : N % 2 = 1 := Nat.odd_iff.mp hN
        omega

theorem suzukiSourceParitySum_recurrence_of_odd_of_supported_cube
    (S : BoundingSieve) {N D z : ℕ} (hN : Odd N)
    (hcube : ∀ p ∈ suzukiSupportedBelow S z, p ^ 3 < D) :
    (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D z) =
      ∑ p ∈ suzukiSupportedBelow S z, S.nu p *
        (∑ m ∈ sourceParityIndices (N - 1),
          suzukiSourceV S m (D ⌈/⌉ p) p) := by
  classical
  rw [sourceParityIndices_odd_eq_insert_image_pred hN, sum_insert]
  · have hbase : suzukiSourceV S 1 D z = 0 := by
      rw [suzukiSourceV_one]
      apply sum_eq_zero
      intro p hp
      have hpfull : p ∈ suzukiSupportedBelow S z := (mem_filter.mp hp).1
      exact False.elim ((Nat.not_lt_of_ge (mem_filter.mp hp).2) (hcube p hpfull))
    rw [hbase, zero_add]
    rw [sum_image]
    · apply Eq.trans (sum_congr rfl (fun n hn =>
        suzukiSourceV_eq_recurrence_of_supported_cube S (by
          simp only [sourceParityIndices, mem_filter, mem_Icc] at hn
          omega) (fun _ p hp => hcube p hp)))
      rw [sum_comm]
      simp_rw [mul_sum, Nat.add_sub_cancel]
    · intro a ha b hb hab
      exact Nat.add_right_cancel hab
  · simp only [mem_image]
    rintro ⟨m, hm, h⟩
    simp only [sourceParityIndices, mem_filter, mem_Icc] at hm
    omega

noncomputable def caseITau (D s : ℝ) : ℝ :=
  max s (1 - Real.log 2 / Real.log D)⁻¹

end MathlibNt.SieveTheory

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144Equation1410
section

open scoped Classical BigOperators
open Finset

namespace MathlibNt.SieveTheory.SwitchingPrinciple
namespace SuzukiLemma144Equation1410

open SuzukiFiniteContinuousLayers
open SuzukiLemma144KappaOne

noncomputable def sigmaOneCarrier
    (support : Finset ℕ) (D : ℕ) (σ τ : ℝ) : Finset ℕ :=
  support.filter fun p =>
    (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) ∧ (p : ℝ) < (D : ℝ) ^ (1 / τ)

noncomputable def inheritedCoordinate (D p : ℕ) : ℝ :=
  Real.log (D : ℝ) / Real.log (p : ℝ) - 1

noncomputable def recursiveCoordinate (D p : ℕ) : ℝ :=
  Real.log ((D ⌈/⌉ p : ℕ) : ℝ) / Real.log (p : ℝ)

lemma ceilDiv_mul_bounds {D p : ℕ} (hp : 0 < p) :
    D ≤ (D ⌈/⌉ p) * p ∧ (D ⌈/⌉ p) * p ≤ D + p - 1 := by
  rw [Nat.ceilDiv_eq_add_pred_div]
  constructor
  · have hmod := Nat.mod_lt (D + p - 1) hp
    have hdecomp := Nat.div_add_mod (D + p - 1) p
    have hcomm : p * ((D + p - 1) / p) = ((D + p - 1) / p) * p := Nat.mul_comm _ _
    omega
  · exact Nat.div_mul_le_self _ _

lemma inheritedCoordinate_eq_log_div (D p : ℕ) (hD : 0 < D) (hp : 2 ≤ p) :
    inheritedCoordinate D p = Real.log ((D : ℝ) / p) / Real.log p := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hlogp : Real.log (p : ℝ) ≠ 0 := ne_of_gt (Real.log_pos hp1)
  rw [inheritedCoordinate, Real.log_div (Nat.cast_ne_zero.mpr (ne_of_gt hD))
    (Nat.cast_ne_zero.mpr (by omega))]
  field_simp [hlogp]

theorem coordinate_bounds {D p : ℕ} (hp : 2 ≤ p) (hDp : 2 * p ≤ D) :
    inheritedCoordinate D p ≤ recursiveCoordinate D p ∧
      recursiveCoordinate D p ≤ inheritedCoordinate D p +
        Real.log (3 / 2 : ℝ) / Real.log (p : ℝ) := by
  have hp0 : 0 < p := by omega
  have hD0 : 0 < D := by omega
  have hpR : (0 : ℝ) < (p : ℝ) := by positivity
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by
    exact_mod_cast (show 1 < p by omega))
  have hmul := ceilDiv_mul_bounds (D := D) (p := p) hp0
  have hlowerNat := hmul.1
  have hupperNat := hmul.2
  have hlowerR : (D : ℝ) / p ≤ ((D ⌈/⌉ p : ℕ) : ℝ) := by
    rw [div_le_iff₀ hpR]
    exact_mod_cast hlowerNat
  have hDdivpos : (0 : ℝ) < (D : ℝ) / p := div_pos (by positivity) hpR
  have hqpos : (0 : ℝ) < ((D ⌈/⌉ p : ℕ) : ℝ) :=
    hDdivpos.trans_le hlowerR
  have hloglower : Real.log ((D : ℝ) / p) ≤ Real.log ((D ⌈/⌉ p : ℕ) : ℝ) :=
    Real.strictMonoOn_log.monotoneOn hDdivpos hqpos hlowerR
  have hupperProdR : (((D ⌈/⌉ p : ℕ) : ℝ) * p) ≤ (3 / 2 : ℝ) * D := by
    have hraw : (((D ⌈/⌉ p : ℕ) : ℝ) * p) ≤ (D : ℝ) + p := by
      have : (D ⌈/⌉ p) * p ≤ D + p := hupperNat.trans (Nat.sub_le _ _)
      exact_mod_cast this
    have hhalf : (2 : ℝ) * p ≤ D := by exact_mod_cast hDp
    linarith
  have hupperR : (((D ⌈/⌉ p : ℕ) : ℝ)) ≤ (3 / 2 : ℝ) * ((D : ℝ) / p) := by
    calc
      (((D ⌈/⌉ p : ℕ) : ℝ)) ≤ ((3 / 2 : ℝ) * D) / p :=
        (le_div_iff₀ hpR).2 hupperProdR
      _ = (3 / 2 : ℝ) * ((D : ℝ) / p) := by ring
  have hthreepos : (0 : ℝ) < 3 / 2 := by norm_num
  have hrhspos : 0 < (3 / 2 : ℝ) * ((D : ℝ) / p) := mul_pos hthreepos hDdivpos
  have hlogupper : Real.log ((D ⌈/⌉ p : ℕ) : ℝ) ≤
      Real.log ((3 / 2 : ℝ) * ((D : ℝ) / p)) :=
    Real.strictMonoOn_log.monotoneOn hqpos hrhspos hupperR
  rw [inheritedCoordinate_eq_log_div D p hD0 hp]
  constructor
  · exact (div_le_div_iff_of_pos_right hlogp).2 hloglower
  · rw [Real.log_mul (ne_of_gt hthreepos) (ne_of_gt hDdivpos)] at hlogupper
    calc
      Real.log ((D ⌈/⌉ p : ℕ) : ℝ) / Real.log (p : ℝ) ≤
          (Real.log (3 / 2 : ℝ) + Real.log ((D : ℝ) / p)) / Real.log p :=
        (div_le_div_iff_of_pos_right hlogp).2 hlogupper
      _ = Real.log ((D : ℝ) / p) / Real.log p +
          Real.log (3 / 2 : ℝ) / Real.log p := by ring

theorem finiteSourceLayer_recursive_le_inherited
    {β : ℝ} (hβ : 1 < β) (N D p : ℕ) (hp : 2 ≤ p) (hDp : 2 * p ≤ D)
    (hx : inheritedCoordinate D p ∈ KappaOneModel.parityDomain β N)
    (hy : recursiveCoordinate D p ∈ KappaOneModel.parityDomain β N) :
    finiteSourceLayer 1 β N (recursiveCoordinate D p) ≤
      finiteSourceLayer 1 β N (inheritedCoordinate D p) := by
  exact finiteSourceLayer_antitoneOn_parityDomain hβ N hx hy (coordinate_bounds hp hDp).1

theorem ceilDiv_log_rpow_neg_le_div_log_rpow_neg
    {D p : ℕ} {Δ : ℝ} (hp : 2 ≤ p) (hDp : 2 * p ≤ D) (hΔ : 0 ≤ Δ) :
    (Real.log ((D ⌈/⌉ p : ℕ) : ℝ)) ^ (-Δ) ≤
      (Real.log ((D : ℝ) / (p : ℝ))) ^ (-Δ) := by
  have hp0 : 0 < p := by omega
  have hpR : (0 : ℝ) < (p : ℝ) := by positivity
  have hdiv2 : (2 : ℝ) ≤ (D : ℝ) / (p : ℝ) := by
    rw [le_div_iff₀ hpR]
    exact_mod_cast hDp
  have hdivpos : (0 : ℝ) < (D : ℝ) / (p : ℝ) := zero_lt_two.trans_le hdiv2
  have hceilLower : (D : ℝ) / (p : ℝ) ≤ ((D ⌈/⌉ p : ℕ) : ℝ) := by
    rw [div_le_iff₀ hpR]
    exact_mod_cast (ceilDiv_mul_bounds (D := D) (p := p) hp0).1
  have hceilpos : (0 : ℝ) < ((D ⌈/⌉ p : ℕ) : ℝ) := hdivpos.trans_le hceilLower
  have hlogdiv : 0 < Real.log ((D : ℝ) / (p : ℝ)) :=
    Real.log_pos (lt_of_lt_of_le (by norm_num) hdiv2)
  have hlogceil : Real.log ((D : ℝ) / (p : ℝ)) ≤
      Real.log ((D ⌈/⌉ p : ℕ) : ℝ) :=
    Real.strictMonoOn_log.monotoneOn hdivpos hceilpos hceilLower
  exact Real.rpow_le_rpow_of_nonpos hlogdiv hlogceil (neg_nonpos.mpr hΔ)

theorem errorEnvelope_antitone_cutoff
    (H : Section13HatLayers) (n : ℕ) {X Y d s : ℝ}
    (hX : 1 < X) (hXY : X ≤ Y) (hs : 0 ≤ s)
    (hT : 0 ≤ H.T (ErrorSign.ofDepth n) s) :
    errorEnvelope H n Y d s ≤ errorEnvelope H n X d s := by
  have hY : 1 < Y := hX.trans_le hXY
  have hlogX : 0 < Real.log X := Real.log_pos hX
  have hlogY : 0 < Real.log Y := Real.log_pos hY
  have hlogXY : Real.log X ≤ Real.log Y :=
    Real.strictMonoOn_log.monotoneOn (zero_lt_one.trans hX)
      (zero_lt_one.trans hY) hXY
  have hsd : 0 ≤ s ^ d := Real.rpow_nonneg hs _
  have hquot : s ^ d / Real.log Y ≤ s ^ d / Real.log X :=
    div_le_div_of_nonneg_left hsd hlogX hlogXY
  have hbase : 1 + s ^ d / Real.log Y ≤ 1 + s ^ d / Real.log X := by
    linarith
  have hbaseY : 0 ≤ 1 + s ^ d / Real.log Y := by
    have : 0 ≤ s ^ d / Real.log Y := div_nonneg hsd hlogY.le
    linarith
  have hpow := Real.rpow_le_rpow hbaseY hbase hs
  have hspow : 0 ≤ s ^ (H.kappaHat - 1 + 1) := Real.rpow_nonneg hs _
  unfold errorEnvelope
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hpow hspow) hT

def NaturalCeilPointwiseInductionContract
    (support : Finset ℕ) (T : ℕ → ℕ → ℕ → ℝ)
    (V : ℕ → ℝ) (E : ℕ → ℕ → ℝ → ℝ)
    (β C K Δ : ℝ) (N D : ℕ) (σ τ : ℝ) : Prop :=
  ∀ p ∈ sigmaOneCarrier support D σ τ,
    T (N - 1) (D ⌈/⌉ p) p ≤
      V p *
        (finiteSourceLayer 1 β (N - 1) (recursiveCoordinate D p) +
          C * Real.exp (Real.sqrt K) *
            E (N - 1) (D ⌈/⌉ p) (recursiveCoordinate D p) *
              (Real.log ((D ⌈/⌉ p : ℕ) : ℝ)) ^ (-Δ))

def PointwiseInductionContract
    (support : Finset ℕ) (T : ℕ → ℕ → ℕ → ℝ)
    (V : ℕ → ℝ) (E : ℕ → ℕ → ℝ → ℝ)
    (β C K Δ : ℝ) (N D : ℕ) (σ τ : ℝ) : Prop :=
  ∀ p ∈ sigmaOneCarrier support D σ τ,
    T (N - 1) (D ⌈/⌉ p) p ≤
      V p *
        (finiteSourceLayer 1 β (N - 1) (inheritedCoordinate D p) +
          C * Real.exp (Real.sqrt K) *
            E (N - 1) (D ⌈/⌉ p) (inheritedCoordinate D p) *
              (Real.log ((D ⌈/⌉ p : ℕ) : ℝ)) ^ (-Δ))

theorem naturalCeilContract_to_sourceCoordinate
    (support : Finset ℕ) (T : ℕ → ℕ → ℕ → ℝ)
    (V : ℕ → ℝ) (E : ℕ → ℕ → ℝ → ℝ)
    (β C K Δ : ℝ) (N D : ℕ) (σ τ : ℝ)
    (hV : ∀ p ∈ sigmaOneCarrier support D σ τ, 0 ≤ V p)
    (hC : 0 ≤ C)
    (hlog : ∀ p ∈ sigmaOneCarrier support D σ τ,
      0 ≤ Real.log ((D ⌈/⌉ p : ℕ) : ℝ))
    (hSource : ∀ p ∈ sigmaOneCarrier support D σ τ,
      finiteSourceLayer 1 β (N - 1) (recursiveCoordinate D p) ≤
        finiteSourceLayer 1 β (N - 1) (inheritedCoordinate D p))
    (hError : ∀ p ∈ sigmaOneCarrier support D σ τ,
      E (N - 1) (D ⌈/⌉ p) (recursiveCoordinate D p) ≤
        E (N - 1) (D ⌈/⌉ p) (inheritedCoordinate D p))
    (hIH : NaturalCeilPointwiseInductionContract support T V E β C K Δ N D σ τ) :
    PointwiseInductionContract support T V E β C K Δ N D σ τ := by
  intro p hp
  calc
    T (N - 1) (D ⌈/⌉ p) p ≤
        V p *
          (finiteSourceLayer 1 β (N - 1) (recursiveCoordinate D p) +
            C * Real.exp (Real.sqrt K) *
              E (N - 1) (D ⌈/⌉ p) (recursiveCoordinate D p) *
                (Real.log ((D ⌈/⌉ p : ℕ) : ℝ)) ^ (-Δ)) := hIH p hp
    _ ≤ V p *
          (finiteSourceLayer 1 β (N - 1) (inheritedCoordinate D p) +
            C * Real.exp (Real.sqrt K) *
              E (N - 1) (D ⌈/⌉ p) (inheritedCoordinate D p) *
                (Real.log ((D ⌈/⌉ p : ℕ) : ℝ)) ^ (-Δ)) := by
      apply mul_le_mul_of_nonneg_left _ (hV p hp)
      apply add_le_add (hSource p hp)
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (hlog p hp) _)
      exact mul_le_mul_of_nonneg_left (hError p hp)
        (mul_nonneg hC (Real.exp_nonneg _))

noncomputable def sigmaOne
    (support : Finset ℕ) (omega : ℕ → ℝ) (T : ℕ → ℕ → ℕ → ℝ)
    (N D : ℕ) (σ τ : ℝ) : ℝ :=
  ∑ p ∈ sigmaOneCarrier support D σ τ,
    omega p * T (N - 1) (D ⌈/⌉ p) p

noncomputable def sigmaEleven
    (support : Finset ℕ) (omega V : ℕ → ℝ) (Vz β : ℝ)
    (N D : ℕ) (σ τ : ℝ) : ℝ :=
  Vz * ∑ p ∈ sigmaOneCarrier support D σ τ,
    omega p * V p / Vz *
      finiteSourceLayer 1 β (N - 1) (inheritedCoordinate D p)

noncomputable def sigmaTwelve
    (support : Finset ℕ) (omega V : ℕ → ℝ)
    (E : ℕ → ℕ → ℝ → ℝ) (Vz C K Δ : ℝ)
    (N D : ℕ) (σ τ : ℝ) : ℝ :=
  C * Real.exp (Real.sqrt K) * Vz *
    ∑ p ∈ sigmaOneCarrier support D σ τ,
      omega p * V p / Vz *
        E (N - 1) (D ⌈/⌉ p) (inheritedCoordinate D p) *
          (Real.log ((D ⌈/⌉ p : ℕ) : ℝ)) ^ (-Δ)

theorem equation14_10_finset_assembly
    (support : Finset ℕ) (omega V : ℕ → ℝ)
    (T : ℕ → ℕ → ℕ → ℝ) (E : ℕ → ℕ → ℝ → ℝ)
    (Vz β C K Δ : ℝ) (N D : ℕ) (σ τ : ℝ)
    (hVz : Vz ≠ 0)
    (homega : ∀ p ∈ sigmaOneCarrier support D σ τ, 0 ≤ omega p)
    (hIH : PointwiseInductionContract support T V E β C K Δ N D σ τ) :
    sigmaOne support omega T N D σ τ ≤
      sigmaEleven support omega V Vz β N D σ τ +
        sigmaTwelve support omega V E Vz C K Δ N D σ τ := by
  unfold sigmaOne sigmaEleven sigmaTwelve
  calc
    (∑ p ∈ sigmaOneCarrier support D σ τ,
        omega p * T (N - 1) (D ⌈/⌉ p) p) ≤
      ∑ p ∈ sigmaOneCarrier support D σ τ,
        omega p *
          (V p *
            (finiteSourceLayer 1 β (N - 1) (inheritedCoordinate D p) +
              C * Real.exp (Real.sqrt K) *
                E (N - 1) (D ⌈/⌉ p) (inheritedCoordinate D p) *
                  (Real.log ((D ⌈/⌉ p : ℕ) : ℝ)) ^ (-Δ))) := by
      apply Finset.sum_le_sum
      intro p hp
      exact mul_le_mul_of_nonneg_left (hIH p hp) (homega p hp)
    _ = Vz *
          (∑ p ∈ sigmaOneCarrier support D σ τ,
            omega p * V p / Vz *
              finiteSourceLayer 1 β (N - 1) (inheritedCoordinate D p)) +
        C * Real.exp (Real.sqrt K) * Vz *
          ∑ p ∈ sigmaOneCarrier support D σ τ,
            omega p * V p / Vz *
              E (N - 1) (D ⌈/⌉ p) (inheritedCoordinate D p) *
                (Real.log ((D ⌈/⌉ p : ℕ) : ℝ)) ^ (-Δ) := by
      simp only [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p hp
      field_simp

end SuzukiLemma144Equation1410
end MathlibNt.SieveTheory.SwitchingPrinciple

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiErrorEnvelopeCeilBridge
section

open Set

namespace MathlibNt.SieveTheory.SwitchingPrinciple
namespace SuzukiLemma144KappaOne

open SuzukiLemma144Equation1410

theorem errorEnvelope_eq_lambda_div
    (H : Section13HatLayers) {N : ℕ} {D d s : ℝ} (hs : 0 < s) :
    errorEnvelope H N D d s =
      lambda H (ErrorSign.ofDepth N) D d 0 s / s := by
  simp only [lambda, errorEnvelope, Section13HatLayers.kappaHat]
  norm_num [Real.rpow_one]
  field_simp [ne_of_gt hs]

theorem errorEnvelope_antitoneOn_of_claim14_6
    {H : Section13HatLayers} {β D d σ : ℝ} (N : ℕ)
    (hH : Section13HatContract H β) (hD : 1 < D)
    (hi : Claim14_6_MonotoneLambdaPremise H D d σ) :
    AntitoneOn (errorEnvelope H N D d)
      (Icc (H.betaHat + (ErrorSign.ofDepth N).epsilon) σ) := by
  let sign := ErrorSign.ofDepth N
  have heps : 0 ≤ sign.epsilon := by
    cases sign <;> simp [ErrorSign.epsilon]
  have hleft : 0 < H.betaHat + sign.epsilon := by
    rw [hH.betaHat_eq]
    linarith [hH.beta_gt_one]
  intro x hx y hy hxy
  have hx0 : 0 < x := hleft.trans_le hx.1
  have hy0 : 0 < y := hleft.trans_le hy.1
  have hlam : lambda H sign D d 0 y ≤ lambda H sign D d 0 x :=
    hi sign 0 (Or.inl rfl) hx hy hxy
  have hlamx0 : 0 ≤ lambda H sign D d 0 x :=
    lambda_nonneg H sign hD (by norm_num) hx0.le
      (hH.positive sign x hx0).le
  change errorEnvelope H N D d y ≤ errorEnvelope H N D d x
  rw [errorEnvelope_eq_lambda_div H hy0, errorEnvelope_eq_lambda_div H hx0]
  exact (div_le_div_of_nonneg_right hlam hy0.le).trans
    (div_le_div_of_nonneg_left hlamx0 hx0 hxy)

end SuzukiLemma144KappaOne
end MathlibNt.SieveTheory.SwitchingPrinciple

end

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiCaseIEndpointRegime
section

open scoped Classical BigOperators
open Finset

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne

theorem caseITau_eq_s_of_beta_le
    {β D s : ℝ} (hβ : 1 < β) (hβs : β ≤ s)
    (hDcorr : 1 / β ≤ 1 - Real.log 2 / Real.log D) :
    caseITau D s = s := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hden : 0 < 1 - Real.log 2 / Real.log D :=
    (div_pos (by norm_num) hβ0).trans_le hDcorr
  rw [caseITau, max_eq_left]
  exact ((inv_le_comm₀ hden hβ0).2 (by simpa [one_div] using hDcorr)).trans hβs

theorem caseITau_eq_s_of_log_threshold
    {β D s : ℝ} (hβ : 1 < β) (hβs : β ≤ s) (hD : 1 < D)
    (hDlarge : β * Real.log 2 ≤ (β - 1) * Real.log D) :
    caseITau D s = s := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hlog2 : Real.log 2 ≤ ((β - 1) * Real.log D) / β := by
    rw [le_div_iff₀ hβ0]
    simpa [mul_comm] using hDlarge
  have hratio : Real.log 2 / Real.log D ≤ (β - 1) / β := by
    rw [div_le_iff₀ hlogD]
    calc
      Real.log 2 ≤ ((β - 1) * Real.log D) / β := hlog2
      _ = ((β - 1) / β) * Real.log D := by ring
  apply caseITau_eq_s_of_beta_le hβ hβs
  have hid : (β - 1) / β = 1 - 1 / β := by
    field_simp [ne_of_gt hβ0]
  rw [hid] at hratio
  linarith

theorem claim14_5_sigma_endpoint_regime
    {β D σ C1 K ΘK : ℝ} (hβσ : β ≤ σ) :
    Claim14_5Regime β D σ C1 K ΘK σ :=
  ⟨hβσ, Or.inr le_rfl⟩

end MathlibNt.SieveTheory

end
