import MidpointMarkedSharp

/-! # Assembling the marked bound with the remaining row estimates -/
namespace MidpointDebit
open Finset Filter MidpointRows MidpointWindow
open scoped Classical
noncomputable section

/-- The part of the actual debit consisting of base counts and the
single-mark credit, with the original outer weights. -/
def baseMinusCredit (N q : ℕ) [Fact q.Prime] : ℝ :=
  ∑ r∈range (N+1), (weight N r:ℝ)*
    (if modified N r then
       2*((rowBase N q r).card:ℝ) -
         ∑ n∈rowBase N q r, ((auxiliary N n r).card:ℝ)
     else 2*((plainBase N q r).card:ℝ))

/-- Unconditional upper envelope for the actual cubic cost, whose
outer prime sum still has to be compared with the paper's integral. -/
def cubicEnvelope (N q : ℕ) [Fact q.Prime] (δ K : ℝ) : ℝ :=
  ∑ r∈(range (N+1)).filter (fun r => r.Prime ∧ modified N r ∧ r∈outerMarks N q r),
    (weight N r:ℝ)*
      (((1+δ)*(bq N q*U N/((r:ℝ)*markExponent N r*(rho N r-markExponent N r))))*
        ((Real.log (z/u)+K/Real.log N)^3/6))

theorem debit_le_base_add_cubic {B δ : ℝ} (hB : 0≤B) (hδ : 0<δ) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ (q : ℕ) [Fact q.Prime], eligible B N q →
      (debit N q:ℝ) ≤ baseMinusCredit N q+cubicEnvelope N q δ K := by
  obtain ⟨K,hK,h⟩ := marked_row_cubic_upper hB hδ
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with N h
  intro hev q inst hq
  rw [debit_eq_row_costs]
  unfold baseMinusCredit cubicEnvelope
  rw [sum_filter,←sum_add_distrib]
  apply sum_le_sum
  intro r _
  have hw : 0≤(weight N r:ℝ) := by unfold weight; split <;> norm_num
  by_cases hm : modified N r
  · rw [rowCost,ite_eq_left hm,ite_eq_left hm,mul_add]
    apply add_le_add le_rfl
    by_cases hp : r.Prime ∧ r∈outerMarks N q r
    · rw [if_pos ⟨hp.1,hm,hp.2⟩,←triple_fibers_eq]
      exact mul_le_mul_of_nonneg_left (h hev q hq r hp.1 hm) hw
    · rw [if_neg (fun h => hp ⟨h.1,h.2.2⟩)]
      have hz : ∀ S, (tripleFiber N q r S).card=0 := by
        intro S
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro n hn
        have hmark : r∈outerMarks N q n := (mem_filter.mp (mem_filter.mp hn).1).2.1
        have hprime := Nat.prime_of_mem_primeFactors (mem_filter.mp hmark).1
        exact hp ⟨hprime,mem_filter.mpr
          ⟨by simp [hprime.primeFactors],(mem_filter.mp hmark).2⟩⟩
      simp [hz]
  · simp [rowCost,hm]

def cubicCoefficient : ℝ :=
  ∫ x in x₀..(c/2),
    let a := (c-x)*u
    let ρ := 1/4+(c-x)*(1-3*z)/2
    Real.log (z/u)^3/(12*a*(ρ-a)*x)

def debitCoefficient : ℝ := direct x₀-direct yStar-correction

/-- The two paper-specific estimates that remain after the marked-fiber
lemma and finite row decomposition. -/
structure RemainingDebitRows (B : ℝ) : Prop where
  base_credit : ∀ ε : ℝ, 0<ε → ∀ᶠ N : ℕ in atTop, Even N →
    ∀ (q : ℕ) [Fact q.Prime], eligible B N q →
      baseMinusCredit N q ≤ 2*(bq N q*(debitCoefficient-cubicCoefficient)+ε)*U N
  outer_cubic : ∀ K : ℝ, 0<K → ∀ δ ε : ℝ, 0<δ → 0<ε →
    ∀ᶠ N : ℕ in atTop, Even N → ∀ (q : ℕ) [Fact q.Prime], eligible B N q →
      cubicEnvelope N q δ K ≤ 2*((1+δ)*bq N q*cubicCoefficient+ε)*U N

/-- The explicit weighted cubic estimate and the remaining row inputs
give the precise `DebitUpper` statement used by the signed theorem. -/
theorem debitUpper_of_remaining_rows {B : ℝ} (hB : 0≤B) (hrows : RemainingDebitRows B) :
    DebitUpper B := by
  intro ε hε
  let δ := ε/(8*(1+|cubicCoefficient|))
  have hd : 0<δ := by dsimp [δ]; positivity
  obtain ⟨K,hK,hdebit⟩ := debit_le_base_add_cubic hB hd
  have ht : ∀ᶠ N : ℕ in atTop, Even N →
      ∀ (q : ℕ) [Fact q.Prime], eligible B N q →
        (debit N q:ℝ) ≤ 2*(bq N q*debitCoefficient+ε)*U N := by
    filter_upwards [hdebit,hrows.base_credit (ε/4) (by positivity),
      hrows.outer_cubic K hK δ (ε/4) hd (by positivity),eventually_ge_atTop (2:ℕ)]
      with N hh hb hc hN
    intro he q inst hq
    have hU := U_pos (N:=N) hN
    have hbq₀ : 0≤bq N q := div_nonneg (Nat.cast_nonneg _) (by
      have h : (7:ℝ)≤q := by exact_mod_cast hq.1
      linarith)
    have hbq₁ : bq N q≤2 := by
      have h : (7:ℝ)≤q := by exact_mod_cast hq.1
      have hcard : (allowed N q).card≤q := by
        simpa only [ZMod.card] using (card_le_univ (allowed N q))
      have hh : ((allowed N q).card:ℝ)≤q := by exact_mod_cast hcard
      unfold bq
      exact (div_le_iff₀ (by linarith)).mpr (by linarith)
    have hδcoef : δ*|cubicCoefficient|≤ε/8 := by
      dsimp only [δ]
      calc
        _ ≤ ε/(8*(1+|cubicCoefficient|))*(1+|cubicCoefficient|) :=
          mul_le_mul_of_nonneg_left (by linarith) hd.le
        _ = _ := by field_simp
    have hbound : δ*bq N q*cubicCoefficient≤ε/4 := by
      calc
        _ ≤ δ*bq N q*|cubicCoefficient| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg hd.le hbq₀)
        _ ≤ δ*2*|cubicCoefficient| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbq₁ hd.le) (abs_nonneg _)
        _ ≤ _ := by linarith only [hδcoef]
    refine (hh he q hq).trans ((add_le_add (hb he q hq) (hc he q hq)).trans ?_)
    rw [←add_mul]
    apply mul_le_mul_of_nonneg_right _ hU.le
    nlinarith only [hbound,hε]
  exact eventually_atTop.mp ht

#print axioms debit_le_base_add_cubic
#print axioms debitUpper_of_remaining_rows
end
end MidpointDebit
