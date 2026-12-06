import MidpointDebitRectangle
import MidpointMarkedLocal

/-! # Comparing the denominator of the actual marked progression with the reference rectangle -/
namespace MidpointDebit
open Finset MidpointRows MidpointWindow
open scoped Classical
noncomputable section

private theorem subsetDen_congr' (P : Finset ℕ) (R : ℕ) {v w : ℕ → ℝ}
    (h : ∀ p∈P, v p=w p) : subsetDen P R v = subsetDen P R w := by
  apply sum_congr rfl
  intro S hS
  split_ifs
  · exact prod_congr rfl (fun p hp => h p (mem_powerset.mp hS hp))
  · rfl

private theorem subsetDen_nonneg' (P : Finset ℕ) (R : ℕ) (w : ℕ → ℝ)
    (hw : ∀ p∈P, 0≤w p) : 0≤subsetDen P R w := by
  apply sum_nonneg
  intro S hS
  split_ifs
  · exact prod_nonneg (fun p hp => hw p (mem_powerset.mp hS hp))
  · rfl

/-- Simultaneous finite loss from decreasing local odds in a truncated
denominator. No independence or asymptotic approximation is needed. -/
theorem simultaneous_retention (P : Finset ℕ) (R : ℕ) (w v : ℕ → ℝ)
    (hp : ∀ p∈P, 1≤p) (hv : ∀ p∈P, 0≤v p) (hle : ∀ p∈P, v p≤w p) :
    (∏ p∈P, (1+v p)/(1+w p))*subsetDen P R w ≤ subsetDen P R v := by
  let mix := fun (E : Finset ℕ) (p : ℕ) => if p ∈ E then v p else w p
  have hind (E : Finset ℕ) (hE : E⊆P) :
      (∏ p∈E, (1+v p)/(1+w p))*subsetDen P R w ≤ subsetDen P R (mix E) := by
    induction E using Finset.induction_on with
    | empty => simp [mix]
    | @insert p E hpe ih =>
      have hP := hE (mem_insert_self p E)
      have hE' : E⊆P := fun t ht => hE (mem_insert_of_mem ht)
      have hw : 0≤w p := (hv p hP).trans (hle p hP)
      have hden : 0<1+w p := by linarith
      have hret := local_retention (P.erase p) (R:=R) (notMem_erase p P) (hp p hP)
        (mix E) (mix (insert p E)) (by
          intro t ht
          simp [mix,(mem_erase.mp ht).1]) (by
          intro t ht
          have h' := hv t (mem_of_mem_erase ht)
          dsimp [mix]; split <;> first | exact h' | exact h'.trans (hle t (mem_of_mem_erase ht)))
        (by simpa [mix,hpe] using hle p hP)
      rw [insert_erase hP] at hret
      simp only [mix,mem_insert_self,ite_true,ite_eq_right hpe] at hret
      rw [prod_insert hpe,mul_assoc]
      refine (mul_le_mul_of_nonneg_left (ih hE') (div_nonneg (by linarith [hv p hP]) hden.le)).trans ?_
      rw [div_mul_eq_mul_div,div_le_iff₀ hden]
      simpa only [mix,mul_comm] using hret
  exact (hind P (Subset.rfl)).trans_eq (subsetDen_congr' P R (fun p h => by simp [mix,h]))

private theorem subsetDen_zero (P : Finset ℕ) (R : ℕ) (v : ℕ → ℝ)
    (take : ℕ → Prop) [DecidablePred take] (hz : ∀ p∈P, ¬take p → v p=0) :
    subsetDen (P.filter take) R v = subsetDen P R v := by
  unfold subsetDen
  apply sum_subset (powerset_mono.mpr (filter_subset ..))
  intro S hS hn
  have hn' : ¬ S ⊆ P.filter take := fun h => hn (mem_powerset.mpr h)
  obtain ⟨p,hp,hf⟩ := not_subset.mp hn'
  have hP := mem_powerset.mp hS hp
  have hzero := hz p hP (fun h => hf (mem_filter.mpr ⟨hP,h⟩))
  split_ifs <;> first | exact prod_eq_zero hp hzero | rfl

def markedOdds (N d q : ℕ) (Z : ℝ) (p : ℕ) : ℝ :=
  (markedNu N d q Z p:ℝ)/((p:ℝ)-markedNu N d q Z p)

private theorem marked_local_odds {N d q Z p : ℕ} (hev : Even N) (hp : p.Prime) :
    0≤markedOdds N d q ((Z:ℝ)+1) p ∧ markedOdds N d q ((Z:ℝ)+1) p≤referenceWeight Z p := by
  have hcut : (p:ℝ)<(Z:ℝ)+1 ↔ p≤Z := by exact_mod_cast Nat.lt_succ_iff
  by_cases htwo : p=2
  · subst p
    have hN := even_iff_two_dvd.mp hev
    unfold markedOdds markedNu referenceWeight
    simp only [hcut]
    split_ifs <;> norm_num at * <;> omega
  have h : (2:ℝ)<p := by exact_mod_cast (show 2<p by have := hp.two_le; omega)
  have h₁ : 0<(p:ℝ)-1 := by linarith
  have h₂ : 0<(p:ℝ)-2 := by linarith
  have hh : 1/((p:ℝ)-1)≤2/((p:ℝ)-2) := by
    apply (div_le_div_iff₀ h₁ h₂).mpr
    linarith
  unfold markedOdds markedNu referenceWeight
  simp only [hcut]
  split_ifs <;> push_cast <;> constructor <;> first | positivity | exact hh | linarith | rfl | exact div_nonneg (by norm_num) h₂.le | exact hp.one_le | (simp <;> first | exact hp.one_le | exact div_nonneg (by norm_num) h₂.le)

/-- The reference rectangle supplied by the convolution proof has exactly
the local loss in front of it that accounts for N, the four marks and q. -/
theorem markedDen_ge_rectangle (N d q R P₀ Z Y : ℕ) (hev : Even N) (hP₀ : P₀≤Z)
    (hR : Z*Y≤R) :
    let P := (range (R+1)).filter Nat.Prime
    let v := markedOdds N d q ((Z:ℝ)+1)
    (∏ p∈P, (1+v p)/(1+referenceWeight Z p))*
      (∑ st∈labelledPairs P Z Y,
        (∏ p∈st.1, firstLabel P₀ Z p)*(∏ p∈st.2,secondLabel P₀ p)) ≤
      markedDen N d q R ((Z:ℝ)+1) := by
  let P := (range (R+1)).filter Nat.Prime
  let v := markedOdds N d q ((Z:ℝ)+1)
  have hp : ∀ p∈P, p.Prime := fun p h => (mem_filter.mp h).2
  have hw (p : ℕ) (h : p∈P) := marked_local_odds (d:=d) (q:=q) (Z:=Z) hev (hp p h)
  have hm := simultaneous_retention P R (referenceWeight Z) v (fun p h => (hp p h).one_le)
    (fun p h => (hw p h).1) (fun p h => (hw p h).2)
  have hrect := reference_rectangle P P₀ Z Y R hp hP₀ hR
  refine (mul_le_mul_of_nonneg_left hrect (prod_nonneg (fun p h => ?_))).trans (hm.trans_eq ?_)
  · have ha := (hw p h).1
    have hb := ha.trans (hw p h).2
    exact div_nonneg (by linarith) (by linarith)
  · let take := fun p => 0<markedNu N d q ((Z:ℝ)+1) p
    have ht : P.filter take = (range (R+1)).filter (fun p => p.Prime ∧ take p) := by
      ext p; simp [P,and_assoc]
    change subsetDen P R v = subsetDen _ R v
    rw [←ht]
    exact (subsetDen_zero P R v take (by
      intro p _ hn
      have hz : markedNu N d q ((Z:ℝ)+1) p=0 := Nat.eq_zero_of_not_pos hn
      simp [v,markedOdds,hz])).symm

#print axioms simultaneous_retention
#print axioms markedDen_ge_rectangle
end
end MidpointDebit
