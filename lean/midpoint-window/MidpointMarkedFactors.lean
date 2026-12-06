import MidpointMarkedDenominator

/-! # Singular-series and auxiliary-prime factors in the marked denominator
SPDX-License-Identifier: MIT
-/
namespace MidpointDebit
open Finset MidpointWindow MidpointRows
open scoped Classical
noncomputable section

private def oddFactors (n : ℕ) := n.primeFactors.filter (2 < ·)
private def factor (p : ℕ) : ℝ := ((p:ℝ)-2)/((p:ℝ)-1)
def markRetention (n : ℕ) : ℝ := ∏ p∈oddFactors n, factor p

private theorem factor_bounds {p : ℕ} (hp : 2<p) : 0<factor p ∧ factor p≤1 := by
  have h : (2:ℝ)<p := by exact_mod_cast hp
  unfold factor
  exact ⟨div_pos (by linarith) (by linarith),(div_le_one (by linarith)).mpr (by linarith)⟩

private def atFactor (n p : ℕ) := if p∈oddFactors n then factor p else 1

private theorem atFactor_nonneg (n p : ℕ) : 0≤atFactor n p := by
  unfold atFactor
  split <;> first | exact (factor_bounds (mem_filter.mp (by assumption : p∈oddFactors n)).2).1.le | norm_num

private theorem retention_le_partial (P : Finset ℕ) (n : ℕ) :
    markRetention n ≤ ∏ p∈P, atFactor n p := by
  unfold markRetention atFactor
  rw [←prod_filter]
  apply prod_le_prod_of_subset_of_le_one₀ (fun p hp => (mem_filter.mp hp).2)
  · exact fun p hp => (factor_bounds (mem_filter.mp hp).2).1.le
  · exact fun p hp _ => (factor_bounds (mem_filter.mp hp).2).2

private theorem positive_retention (n : ℕ) : 0<markRetention n :=
  prod_pos (fun p hp => (factor_bounds (mem_filter.mp hp).2).1)

private theorem local_loss {N d q Z p : ℕ} (hN : 0<N) (hd : 0<d) (hev : Even N)
    (hcop : d.Coprime N) (hq : 2<q) (hqN : ¬q∣N) (hqd : ¬q∣d) (hp : p.Prime) :
    (if p=q then ((q:ℝ)-2)/q else 1)*atFactor N p*atFactor d p ≤
    (1+markedOdds N d q ((Z:ℝ)+1) p)/(1+referenceWeight Z p) := by
  have cut : (p:ℝ)<(Z:ℝ)+1 ↔ p≤Z := by exact_mod_cast Nat.lt_succ_iff
  have mem (n : ℕ) (h : 0<n) : p∈oddFactors n ↔ p∣n ∧ 2<p := by
    simp [oddFactors,Nat.mem_primeFactors,h.ne',hp]
  by_cases ht : p=2
  · subst p
    have hn := even_iff_two_dvd.mp hev
    have hd' : ¬2∣d := fun e => (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) e hn) hcop
    have hneq : 2≠q := by omega
    simp [atFactor,oddFactors,markedOdds,markedNu,referenceWeight,hneq,hn,hd'] <;> norm_num
  have hodd : 2<p := by have := hp.two_le; omega
  have h : (2:ℝ)<p := by exact_mod_cast hodd
  have h₁ : 0<(p:ℝ)-1 := by linarith
  have h₂ : 0<(p:ℝ)-2 := by linarith
  have h₀ : 0<(p:ℝ) := by linarith
  have hh₁ : 0<1+1/((p:ℝ)-1) := by positivity
  have hh₂ : 0<1+2/((p:ℝ)-2) := by positivity
  have hex : ¬(p∣d ∧ p∣N) := fun e => (Nat.not_coprime_of_dvd_of_dvd hp.one_lt e.1 e.2) hcop
  unfold atFactor markedOdds markedNu referenceWeight
  simp only [mem N hN,mem d hd,hodd,and_true,ht,ite_false,cut]
  by_cases heq : p=q
  · subst q
    simp only [ite_true,hqN,hqd,ite_false,mul_one,Nat.cast_zero,zero_div,add_zero]
    split_ifs <;> apply (le_div_iff₀ (by positivity)).mpr <;>
      field_simp <;> nlinarith
  · simp only [heq,ite_false,one_mul]
    unfold factor
    have e₁ : 1+1/((p:ℝ)-1) = p/((p:ℝ)-1) := by field_simp; ring
    have e₂ : 1+2/((p:ℝ)-2) = p/((p:ℝ)-2) := by field_simp; ring
    have hb₁ : ((p:ℝ)-2)/((p:ℝ)-1) ≤ (p/((p:ℝ)-1))/(p/((p:ℝ)-2)) := by
      field_simp <;> nlinarith
    have hb₂ : ((p:ℝ)-2)/((p:ℝ)-1) ≤ 1/(p/((p:ℝ)-1)) := by
      field_simp <;> nlinarith
    have hb₃ : ((p:ℝ)-2)/((p:ℝ)-1) ≤ 1 := (div_le_one h₁).mpr (by linarith)
    by_cases hpd : p∣d <;> by_cases hpn : p∣N <;> by_cases hz : p≤Z <;>
      first | exact (hex ⟨hpd,hpn⟩).elim |
        simp only [hpd,hpn,hz,not_true_eq_false,not_false_eq_true,and_self,and_false,false_and,
          true_and,ite_true,ite_false,Nat.cast_one,Nat.cast_zero,Nat.cast_ofNat,zero_div,add_zero,
          mul_one,one_mul,e₁,e₂,div_self (div_pos h₀ h₁).ne',div_self (div_pos h₀ h₂).ne'] <;>
          first | exact hb₁ | exact hb₂ | exact hb₃ | rfl

/-- Actual local loss, uniform in the radius and the marking cutoff. Factors
outside the sieve are included by monotonicity, even when q exceeds R. -/
theorem marked_product_retention (N d q R Z : ℕ) (hN : 0<N) (hd : 0<d)
    (hev : Even N) (hcop : d.Coprime N) (hq : 2<q) (hqN : ¬q∣N) (hqd : ¬q∣d) :
    let P := (range (R+1)).filter Nat.Prime
    (((q:ℝ)-2)/q)*markRetention N*markRetention d ≤
    ∏ p∈P, (1+markedOdds N d q ((Z:ℝ)+1) p)/(1+referenceWeight Z p) := by
  let P := (range (R+1)).filter Nat.Prime
  let cost := ((q:ℝ)-2)/q
  have h : (2:ℝ)<q := by exact_mod_cast hq
  have hc : 0≤cost := div_nonneg (by linarith) (by linarith)
  have hc' : cost≤1 := (div_le_one (by linarith)).mpr (by linarith)
  have hqprod : cost ≤ ∏ p∈P, if p=q then cost else 1 := by
    by_cases hm : q∈P <;> simp [hm,hc']
  change cost*markRetention N*markRetention d ≤ _
  calc
    _ ≤ ((∏ p∈P, if p=q then cost else 1)*(∏ p∈P, atFactor N p))*(∏ p∈P, atFactor d p) := by
      exact mul_le_mul (mul_le_mul hqprod (retention_le_partial P N) (positive_retention N).le
        (hc.trans hqprod)) (retention_le_partial P d) (positive_retention d).le
        (mul_nonneg (hc.trans hqprod) ((positive_retention N).le.trans (retention_le_partial P N)))
    _ ≤ _ := by
      rw [←prod_mul_distrib,←prod_mul_distrib]
      apply prod_le_prod₀
      · intro p hp
        apply mul_nonneg _ (atFactor_nonneg _ _)
        exact mul_nonneg (by split <;> first | exact hc | norm_num) (atFactor_nonneg _ _)
      · intro p hp
        exact local_loss hN hd hev hcop hq hqN hqd (mem_filter.mp hp).2

theorem singular_mul_retention (N : ℕ) : singularSeries N*markRetention N=2*twinProduct := by
  unfold singularSeries markRetention oddFactors
  rw [mul_assoc,←prod_mul_distrib]
  suffices he : (∏ p∈N.primeFactors.filter (2 < ·), (((p:ℝ)-1)/((p:ℝ)-2))*factor p)=1 by rw [he,mul_one]
  apply prod_eq_one
  intro p hp
  have h : (2:ℝ)<p := by exact_mod_cast (mem_filter.mp hp).2
  unfold factor
  field_simp [show (p:ℝ)-2≠0 by linarith, show (p:ℝ)-1≠0 by linarith]

/-- Uniform, explicit loss for the four marked primes. The common lower
cutoff is the smallest inner marking exponent in all modified rows. -/
theorem four_mark_retention :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ r : ℕ, r.Prime → modified N r →
      ∀ T∈(markRange N r).powersetCard 3,
      let W := (N:ℝ)^(c/2*u)
      (1-1/(W-1))^4 ≤ markRetention (r*T.prod id) := by
  have hpow := ((tendsto_rpow_atTop (by norm_num [c,u] : 0<c/2*u)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop 3
  filter_upwards [hpow,Filter.eventually_ge_atTop (2:ℕ)] with N hW hN
  intro r hr hm T hT
  let W := (N:ℝ)^(c/2*u)
  change 3≤W at hW
  have h₁ : (1:ℝ)<N := by exact_mod_cast hN
  have h₀ : (0:ℝ)<N := by linarith
  have hre : (N:ℝ)^(exponent N r) = r := by
    rw [Real.rpow_def_of_pos h₀,exponent,
      show Real.log N*(Real.log r/Real.log N)=Real.log r by field_simp [(Real.log_pos h₁).ne'],
      Real.exp_log (by exact_mod_cast hr.pos)]
  have hWr : W≤r := (Real.rpow_le_rpow_of_exponent_le h₁.le
    ((by norm_num [c,u,x₀] : c/2*u≤x₀).trans hm.1)).trans_eq hre
  have hWa : W≤aCut N r := Real.rpow_le_rpow_of_exponent_le h₁.le
    (mul_le_mul_of_nonneg_right (by linarith only [hm.2]) (by norm_num [u]))
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hT
  have ht (p : ℕ) (hp : p∈T) := (mem_filter.mp (hsub hp)).2
  have hTpos : 0<T.prod id := prod_pos (fun p h => (ht p h).1.pos)
  let S := oddFactors (r*T.prod id)
  have hs : S ⊆ insert r T := by
    intro p hp
    have h := (mem_filter.mp hp).1
    have htpr : (T.prod id).primeFactors=T := Nat.primeFactors_prod (fun p h => (ht p h).1)
    rw [Nat.primeFactors_mul hr.ne_zero hTpos.ne',hr.primeFactors,htpr] at h
    simpa using h
  have hsc : S.card≤4 := (card_le_card hs).trans (by simpa [hcard] using card_insert_le r T)
  let v := 1-1/(W-1)
  have hpos : 0 ≤ v := by dsimp [v]; have := (div_le_one (by linarith : 0<W-1)).mpr (by linarith : 1≤W-1); linarith
  have hv : v≤1 := by dsimp [v]; have := one_div_pos.mpr (by linarith : 0<W-1); linarith
  change v^4 ≤ ∏ p∈S, factor p
  calc
    _ ≤ v^S.card := pow_le_pow_of_le_one hpos hv hsc
    _ = ∏ _p∈S, v := by simp
    _ ≤ _ := by
      apply prod_le_prod₀ (fun _ _ => hpos)
      intro p hp
      have hWp : W≤p := (mem_insert.mp (hs hp)).elim (fun e => e ▸ hWr) (fun h => hWa.trans (ht p h).2.1)
      have hdp : 0<(p:ℝ)-1 := by linarith
      have hf : factor p=1-1/((p:ℝ)-1) := by unfold factor; field_simp; ring
      rw [hf]
      exact sub_le_sub_left (one_div_le_one_div_of_le (by linarith) (by linarith)) 1

/-- Any positive lower bound M for the indicated reference rectangle
yields an upper bound for the original marked count, with the exact b_q.
This statement is uniform over all choices of the rectangle. -/
theorem marked_fiber_from_rectangle {B : ℝ} (hB : 0≤B) :
    ∀ᶠ N : ℕ in Filter.atTop, Even N → ∀ (q : ℕ) [Fact q.Prime], eligible B N q →
    ∀ r : ℕ, r.Prime → modified N r → ∀ T∈(markRange N r).powersetCard 3,
    ∀ P₀ Z Y : ℕ, P₀≤Z → Z*Y≤radius B N r → (Z:ℝ)+1≤aCut N r →
    let d := r*T.prod id
    let P := (range (radius B N r+1)).filter Nat.Prime
    ∀ M : ℝ, 0<M → M≤∑ st∈labelledPairs P Z Y,
      (∏ p∈st.1, firstLabel P₀ Z p)*(∏ p∈st.2,secondLabel P₀ p) →
    ((tripleFiber N q r T).card:ℝ) ≤
      bq N q*windowLength N/((d:ℝ)*markRetention N*markRetention d*M) +
      ((allowed N q).card:ℝ)*windowLength N/((d:ℝ)*q)*(2/(Real.log N)^3) := by
  filter_upwards [marked_fiber_at_radius hB,Filter.eventually_ge_atTop (2:ℕ)] with N hu hN
  intro hev q inst he r hr hm T hT P₀ Z Y hP hZY hcut
  let d := r*T.prod id
  let R := radius B N r
  let P := (range (R+1)).filter Nat.Prime
  dsimp only
  intro M hM hrect
  have htp : 0<T.prod id := prod_pos (fun t ht =>
    (mem_filter.mp (mem_powersetCard.mp hT |>.1 ht)).2.1.pos)
  have hd : 0<d := Nat.mul_pos hr.pos htp
  have hq : (2:ℝ)<q := by exact_mod_cast (show 2<q by have := he.1; omega)
  have hb : 0≤bq N q := div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hbase : 0≤((allowed N q).card:ℝ)*(windowLength N/((d:ℝ)*q)) := by
    unfold windowLength; positivity
  have ha := positive_retention N
  have hc := positive_retention d
  have hL := Real.log_pos (by exact_mod_cast hN : (1:ℝ)<N)
  by_cases hf : (tripleFiber N q r T).Nonempty
  · obtain ⟨hdN,hdq⟩ := Nat.coprime_mul_iff_right.mp (marked_divisor_coprime hN hf)
    have hqd : ¬q∣d := fun e => (Nat.not_coprime_of_dvd_of_dvd (Fact.out : q.Prime).one_lt e dvd_rfl) hdq
    have hQ₂ : 2<q := by exact_mod_cast hq
    let Z' : ℝ := (Z:ℝ)+1
    let G := markedDen N d q R Z'
    let K := (((q:ℝ)-2)/q)*markRetention N*markRetention d
    have hK : 0<K := mul_pos (mul_pos (div_pos (by linarith) (by linarith)) ha) hc
    have hprod := marked_product_retention N d q R Z (by omega) hd hev hdN hQ₂ he.2.2.2 hqd
    have hG : K*M≤G := (mul_le_mul hprod hrect hM.le (hK.le.trans hprod)).trans
      (markedDen_ge_rectangle N d q R P₀ Z Y hev hP hZY)
    have hi := one_div_le_one_div_of_le (mul_pos hK hM) hG
    have hu' := hu hev q he r hr.pos hm T hT Z' hcut
    change ((tripleFiber N q r T).card:ℝ) ≤ ((allowed N q).card:ℝ)*(windowLength N/((d:ℝ)*q))*
      (1/G+2/(Real.log N)^3) at hu'
    refine hu'.trans ((mul_le_mul_of_nonneg_left (add_le_add hi le_rfl) hbase).trans_eq ?_)
    change ((allowed N q).card:ℝ)*(windowLength N/((d:ℝ)*q))*(1/(K*M)+2/(Real.log N)^3) = _
    change _ = bq N q*windowLength N/((d:ℝ)*markRetention N*markRetention d*M)+
      ((allowed N q).card:ℝ)*windowLength N/((d:ℝ)*q)*(2/(Real.log N)^3)
    unfold K bq
    have hdc : (0:ℝ)<d := by exact_mod_cast hd
    have hqc : (0:ℝ)<q := by linarith
    have hqm : (q:ℝ)-2≠0 := by linarith
    field_simp [hqm,ha.ne',hc.ne',hM.ne',hdc.ne',hqc.ne',hL.ne'] <;> ring
  · rw [not_nonempty_iff_eq_empty.mp hf,card_empty,Nat.cast_zero]
    change 0 ≤ bq N q*windowLength N/((d:ℝ)*markRetention N*markRetention d*M)+_
    unfold windowLength
    positivity

#print axioms marked_fiber_from_rectangle

#print axioms four_mark_retention

#print axioms marked_product_retention
#print axioms singular_mul_retention
end
end MidpointDebit
