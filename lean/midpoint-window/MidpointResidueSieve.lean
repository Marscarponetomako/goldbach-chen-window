import MidpointSelberg

/-!
# A finite Selberg bound for simultaneous forbidden residues

Each interval index carries the product of the primes at which it violates
a local condition. Aggregating equal products preserves the exact count.
-/

namespace MidpointDebit
open Finset MidpointWorkbench
open MidpointWorkbench.OAI.Problem337.SelbergOptimal
open scoped Classical
noncomputable section

private def densityAt (C : (p : ℕ) → Finset (ZMod p)) (p : ℕ) : ℝ :=
  ((C p).card:ℝ)/(p:ℝ)

def residueWeight (C : (p : ℕ) → Finset (ZMod p)) (p : ℕ) : ℝ :=
  ((C p).card:ℝ)/((p:ℝ)-(C p).card)

private def hitPrimes (P : Finset ℕ) (C : (p : ℕ) → Finset (ZMod p)) (j : ℕ) :=
  P.filter fun p => (j : ZMod p) ∈ C p

private def hitProduct (P : Finset ℕ) (C : (p : ℕ) → Finset (ZMod p)) (j : ℕ) :=
  (hitPrimes P C j).prod id

private theorem prime_product_sq {P : Finset ℕ} (hp : ∀ p∈P, p.Prime) :
    Squarefree (P.prod id) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p h q h' hne
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp p h) (hp q h')).mpr hne)
  · exact fun p h => (hp p h).squarefree

private theorem factors_prod {P : Finset ℕ} (hp : ∀ p∈P, p.Prime) : (P.prod id).primeFactors = P :=
  Nat.primeFactors_prod hp

private def residueSieve (P I : Finset ℕ) (C : (p : ℕ) → Finset (ZMod p))
    (hp : ∀ p∈P, p.Prime) (hc : ∀ p∈P, 0<(C p).card ∧ (C p).card<p) : BoundingSieve where
  support := I.image (hitProduct P C)
  weights n := ((I.filter fun j => hitProduct P C j=n).card : ℝ)
  weights_nonneg _ := Nat.cast_nonneg _
  prodPrimes := P.prod id
  prodPrimes_squarefree := prime_product_sq hp
  totalMass := I.card
  nu := ArithmeticFunction.prodPrimeFactors (densityAt C)
  nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _
  nu_pos_of_prime p hpr hd := by
    have h := Nat.mem_primeFactors.mpr ⟨hpr,hd,(prime_product_sq hp).ne_zero⟩
    rw [factors_prod hp] at h
    simp only [ArithmeticFunction.prodPrimeFactors_apply hpr.ne_zero,hpr.primeFactors,prod_singleton]
    exact div_pos (by exact_mod_cast (hc p h).1) (by exact_mod_cast hpr.pos)
  nu_lt_one_of_prime p hpr hd := by
    have h := Nat.mem_primeFactors.mpr ⟨hpr,hd,(prime_product_sq hp).ne_zero⟩
    rw [factors_prod hp] at h
    simp only [ArithmeticFunction.prodPrimeFactors_apply hpr.ne_zero,hpr.primeFactors,prod_singleton]
    exact (div_lt_one (by exact_mod_cast hpr.pos)).mpr (by exact_mod_cast (hc p h).2)

private theorem weighted_image_count (I : Finset ℕ) (f : ℕ → ℕ) (T : ℕ → Prop)
    [DecidablePred T] :
    (∑ n ∈ I.image f, if T n then ((I.filter fun j => f j=n).card : ℝ) else 0) =
      ((I.filter fun j => T (f j)).card : ℝ) := by
  let J := I.filter fun j => T (f j)
  have hm : ∀ j ∈ J, f j ∈ I.image f := fun j hj => mem_image_of_mem f (mem_filter.mp hj).1
  have h := card_eq_sum_card_fiberwise hm
  change _ = (J.card:ℝ)
  rw [h,Nat.cast_sum]
  apply sum_congr rfl
  intro n _
  by_cases ht : T n
  · rw [ite_eq_left ht]
    congr 2
    ext j
    simp only [J,mem_filter]
    grind
  · rw [ite_eq_right ht]
    have h0 : (J.filter fun j => f j=n) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hj
      exact ht (h₂ ▸ (mem_filter.mp h₁).2)
    simp [h0]

private theorem no_hits {P : Finset ℕ} (C : (p : ℕ) → Finset (ZMod p))
    (hp : ∀ p∈P, p.Prime) (j : ℕ) :
    (P.prod id).Coprime (hitProduct P C j) ↔ ∀ p ∈ P, (j:ZMod p) ∉ C p := by
  rw [Nat.coprime_prod_left_iff]
  constructor
  · intro h p hP hC
    exact (hp p hP).coprime_iff_not_dvd.mp (h p hP)
      (dvd_prod_of_mem id (mem_filter.mpr ⟨hP,hC⟩))
  · intro h p hP
    have h0 : hitPrimes P C j = ∅ := eq_empty_iff_forall_notMem.mpr (fun r hr =>
      h r (mem_filter.mp hr).1 (mem_filter.mp hr).2)
    simp [hitProduct,h0]

private theorem all_hits {P : Finset ℕ} (C : (p : ℕ) → Finset (ZMod p))
    (hp : ∀ p∈P, p.Prime) {d : ℕ} (hd : d ∣ P.prod id) (j : ℕ) :
    d ∣ hitProduct P C j ↔ ∀ p ∈ d.primeFactors, (j:ZMod p) ∈ C p := by
  have hd' := (prime_product_sq hp).squarefree_of_dvd hd
  have hp' : ∀ p∈hitPrimes P C j, p.Prime := fun p h => hp p (mem_filter.mp h).1
  have hz := (prime_product_sq hp').ne_zero
  have hm := Nat.primeFactors_mono hd (prime_product_sq hp).ne_zero
  rw [factors_prod hp] at hm
  constructor
  · intro h p hpd
    have h' := Nat.primeFactors_mono h hz hpd
    change p ∈ ((hitPrimes P C j).prod id).primeFactors at h'
    rw [factors_prod hp'] at h'
    exact (mem_filter.mp h').2
  · intro h
    rw [←Nat.prod_primeFactors_of_squarefree hd']
    exact Finset.prod_dvd_prod_of_subset _ _ id (fun p hpd => mem_filter.mpr ⟨hm hpd,h p hpd⟩)

private theorem joint_residues (S : Finset ℕ) (hp : ∀ p∈S, p.Prime)
    (C : (p : ℕ) → Finset (ZMod p)) (lo len : ℕ) :
    |(((Ico lo (lo+len)).filter (fun j => ∀ p ∈ S, (j:ZMod p) ∈ C p)).card:ℝ) -
      (len:ℝ)*(∏ p∈S, densityAt C p)| ≤ ∏ p∈S, ((C p).card:ℝ) := by
  let f := fun p : S => p.val
  letI (i : S) : NeZero (f i) := ⟨(hp i i.property).ne_zero⟩
  letI : NeZero (∏ i, f i) := ⟨Finset.prod_ne_zero_iff.mpr (fun i _ => (hp i i.property).ne_zero)⟩
  have hpair : Pairwise fun i j : S => (f i).Coprime (f j) :=
    fun i j h => (Nat.coprime_primes (hp i i.property) (hp j j.property)).mpr (fun e => h (Subtype.ext e))
  let D := SquarefreeCRT.crtClasses f hpair (fun i => C (f i))
  have h := OAI.Problem337.zmod_predicate_Ico_discrepancy (∏ i, f i) (fun x => x ∈ D) lo len
  rw [show univ.filter (fun x => x ∈ D) = D by ext x; exact ⟨fun hx => (mem_filter.mp hx).2, fun hx => mem_filter.mpr ⟨mem_univ _,hx⟩⟩] at h
  simp only [D,SquarefreeCRT.natCast_mem_crtClasses,SquarefreeCRT.crtClasses_card,Nat.cast_prod] at h
  unfold densityAt
  rw [Finset.prod_div_distrib, ←mul_div_assoc]
  have hprod : (∏ i : S, ((C (f i)).card:ℝ)) = ∏ p ∈ S, ((C p).card:ℝ) :=
    Finset.prod_coe_sort (s := S) (f := fun p : ℕ => ((C p).card:ℝ))
  rw [hprod] at h
  simpa only [f,Subtype.forall,Finset.prod_coe_sort] using h

private theorem sieve_rem {P : Finset ℕ} (C : (p : ℕ) → Finset (ZMod p))
    (hp : ∀ p∈P, p.Prime) (hc : ∀ p∈P, 0<(C p).card ∧ (C p).card<p)
    (h₂ : ∀ p∈P, (C p).card≤2) (lo len : ℕ) {d : ℕ} (hd : d ∣ P.prod id) :
    |(residueSieve P (Ico lo (lo+len)) C hp hc).rem d| ≤ (2:ℝ)^d.primeFactors.card := by
  have hz := ((prime_product_sq hp).squarefree_of_dvd hd).ne_zero
  have hm := Nat.primeFactors_mono hd (prime_product_sq hp).ne_zero
  rw [factors_prod hp] at hm
  let I := Ico lo (lo+len)
  have hsum := weighted_image_count I (hitProduct P C) (fun n => d ∣ n)
  change |(∑ n ∈ I.image (hitProduct P C), if d∣n then
    ((I.filter fun j => hitProduct P C j=n).card:ℝ) else 0) -
    ArithmeticFunction.prodPrimeFactors (densityAt C) d*(I.card:ℝ)| ≤ _
  rw [hsum,ArithmeticFunction.prodPrimeFactors_apply hz]
  dsimp only [I]
  simp only [Nat.card_Ico,Nat.add_sub_cancel_left,all_hits C hp hd]
  rw [mul_comm (∏ p ∈ d.primeFactors, densityAt C p)]
  apply (joint_residues d.primeFactors (fun p h => hp p (hm h)) C lo len).trans
  calc
    _ ≤ ∏ _p ∈ d.primeFactors, (2:ℝ) := prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
      (fun p h => by exact_mod_cast h₂ p (hm h))
    _ = _ := by simp

/-- Actual sifted interval cardinality, with no assumed remainder estimate.
The denominator uses the individual local counts, including singleton roots. -/
theorem residue_sifted_upper (P : Finset ℕ) (C : (p : ℕ) → Finset (ZMod p))
    (hp : ∀ p∈P, p.Prime) (hc : ∀ p∈P, 0<(C p).card ∧ (C p).card<p)
    (h₂ : ∀ p∈P, (C p).card≤2) (lo len R : ℕ) (hR : 1≤R) :
    (((Ico lo (lo+len)).filter (fun j => ∀ p ∈ P, (j:ZMod p) ∉ C p)).card:ℝ) ≤
      (len:ℝ)/subsetDen P R (residueWeight C) + (R:ℝ)^2*(1+Real.log R)^4 := by
  let I := Ico lo (lo+len)
  let S := residueSieve P I C hp hc
  have hs := siftedSum_le_log_error S hR (by
    intro a ha b hb
    have ha' := (Nat.mem_divisors.mp ha).1
    have hb' := (Nat.mem_divisors.mp hb).1
    have h := sieve_rem C hp hc h₂ lo len (Nat.lcm_dvd ha' hb')
    have hz := S.prodPrimes_ne_zero
    have hab := Nat.primeFactors_mono (Nat.lcm_dvd_mul a b)
      (Nat.mul_ne_zero (ne_zero_of_dvd_ne_zero hz ha') (ne_zero_of_dvd_ne_zero hz hb'))
    rw [Nat.primeFactors_mul (ne_zero_of_dvd_ne_zero hz ha') (ne_zero_of_dvd_ne_zero hz hb')] at hab
    rw [←pow_add]
    exact h.trans (pow_le_pow_right₀ (by norm_num) ((card_le_card hab).trans (card_union_le _ _))))
  have hcount : S.siftedSum = _ := weighted_image_count I (hitProduct P C) (fun n => (P.prod id).Coprime n)
  simp only [no_hits C hp] at hcount
  have hnorm : normalizer S R = subsetDen P R (residueWeight C) := by
    rw [normalizer_eq_subsetDen]
    change subsetDen (P.prod id).primeFactors R _ = _
    rw [factors_prod hp]
    unfold subsetDen
    apply sum_congr rfl
    intro T hT
    split_ifs
    · apply prod_congr rfl
      intro p h
      have hp' := hp p (mem_powerset.mp hT h)
      change (ArithmeticFunction.prodPrimeFactors _ p)/(1-ArithmeticFunction.prodPrimeFactors _ p) = _
      simp only [ArithmeticFunction.prodPrimeFactors_apply hp'.ne_zero,hp'.primeFactors,prod_singleton,densityAt,residueWeight]
      have h₁ : (0:ℝ)<p := by exact_mod_cast hp'.pos
      have h₂' : (0:ℝ)<(p:ℝ)-(C p).card := sub_pos.mpr (by exact_mod_cast (hc p (mem_powerset.mp hT h)).2)
      field_simp
    · rfl
  rw [hcount,hnorm] at hs
  simpa [S,residueSieve,I] using hs

#print axioms residue_sifted_upper
end
end MidpointDebit
