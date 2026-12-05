import MidpointSelberg

/-! # Squarefree labelled rectangle for the marked Selberg denominator -/
namespace MidpointDebit
open Finset
open scoped Classical
noncomputable section

/-- Both factors are squarefree products. Disjoint prime sets impose
coprimality. Each ordered pair is counted once. -/
def labelledPairs (P : Finset ℕ) (X Y : ℕ) :=
  (P.powerset ×ˢ P.powerset).filter fun st =>
    Disjoint st.1 st.2 ∧ st.1.prod id ≤ X ∧ st.2.prod id ≤ Y

theorem labelled_rectangle_le (P : Finset ℕ) (X Y R : ℕ) (hR : X*Y ≤ R)
    (a b g : ℕ → ℝ) (ha : ∀ p ∈ P, 0≤a p) (hb : ∀ p ∈ P, 0≤b p)
    (hg : ∀ p ∈ P, a p+b p ≤ g p) :
    (∑ st ∈ labelledPairs P X Y, (∏ p ∈ st.1, a p)*(∏ p ∈ st.2, b p)) ≤
      subsetDen P R g := by
  let pairs := labelledPairs P X Y
  let join := fun st : Finset ℕ × Finset ℕ => st.1 ∪ st.2
  let wt := fun st : Finset ℕ × Finset ℕ => (∏ p ∈ st.1, a p)*(∏ p ∈ st.2, b p)
  have hmap (st) (h : st ∈ pairs) : join st ∈ P.powerset := by
    obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp h).1
    exact mem_powerset.mpr (union_subset (mem_powerset.mp h₁) (mem_powerset.mp h₂))
  change (∑ st ∈ pairs, wt st) ≤ _
  rw [←sum_fiberwise_of_maps_to hmap wt]
  unfold subsetDen
  apply sum_le_sum
  intro E hE
  let fibre := pairs.filter (fun st => join st=E)
  let term := fun S : Finset ℕ => (∏ p ∈ S, a p)*(∏ p ∈ E \ S, b p)
  have data (st) (h : st ∈ fibre) :
      st.1 ⊆ E ∧ E \ st.1 = st.2 ∧ E.prod id ≤ R := by
    obtain ⟨hp,he⟩ := mem_filter.mp h
    obtain ⟨_,hd,h₁,h₂⟩ := mem_filter.mp hp
    change st.1 ∪ st.2 = E at he
    subst E
    refine ⟨subset_union_left,?_,?_⟩
    · ext p
      simp only [mem_sdiff,mem_union]
      constructor
      · rintro ⟨h|h,hn⟩
        · exact (hn h).elim
        · exact h
      · intro h; exact ⟨Or.inr h,fun hh => disjoint_left.mp hd hh h⟩
    · rw [prod_union hd]; exact (Nat.mul_le_mul h₁ h₂).trans hR
  by_cases hsize : E.prod id ≤ R
  · rw [ite_eq_left hsize]
    have hinj : (fibre : Set (Finset ℕ × Finset ℕ)).InjOn Prod.fst := by
      intro x hx y hy hh
      apply Prod.ext hh
      rw [←(data x hx).2.1,←(data y hy).2.1,hh]
    have hsub : fibre.image Prod.fst ⊆ E.powerset := by
      intro s hs
      obtain ⟨x,h,rfl⟩ := mem_image.mp hs
      exact mem_powerset.mpr (data x h).1
    have hle := sum_le_sum_of_subset_of_nonneg (f := term) hsub (fun s hs _ =>
      mul_nonneg (prod_nonneg (fun p hp => ha p (mem_powerset.mp hE (mem_powerset.mp hs hp))))
        (prod_nonneg (fun p hp => hb p (mem_powerset.mp hE (mem_sdiff.mp hp).1))))
    rw [sum_image hinj] at hle
    have hf : (∑ st ∈ fibre, wt st) = ∑ st ∈ fibre, term st.1 :=
      sum_congr rfl (fun st h => by dsimp [wt,term]; rw [(data st h).2.1])
    change (∑ st ∈ fibre, wt st) ≤ _
    rw [hf]
    apply hle.trans
    change (∑ s ∈ E.powerset, (∏ p ∈ s, a p)*(∏ p ∈ E \ s, b p)) ≤ _
    rw [←prod_add]
    exact prod_le_prod₀ (fun p hp => add_nonneg (ha p (mem_powerset.mp hE hp))
      (hb p (mem_powerset.mp hE hp))) (fun p hp => hg p (mem_powerset.mp hE hp))
  · rw [ite_eq_right hsize]
    have hf : fibre = ∅ := eq_empty_iff_forall_notMem.mpr fun st h => hsize (data st h).2.2
    change (∑ st ∈ fibre, wt st) ≤ 0
    simp [hf]

def labelWeight (P₀ p : ℕ) : ℝ :=
  if p ≤ P₀ then 1/((p:ℝ)-2) else 1/((p:ℝ)-1)
def firstLabel (P₀ Z p : ℕ) : ℝ :=
  if p=2 ∨ Z<p then 0 else labelWeight P₀ p
def secondLabel (P₀ p : ℕ) : ℝ := if p=2 then 1 else labelWeight P₀ p
def referenceWeight (Z p : ℕ) : ℝ :=
  if p=2 then 1 else if p≤Z then 2/((p:ℝ)-2) else 1/((p:ℝ)-1)

/-- The exact finite comparison in the marked-triple lemma, with the
one-class factor at two and the one-label rule above Z. -/
theorem reference_rectangle (P : Finset ℕ) (P₀ Z Y R : ℕ) (hP : ∀ p ∈ P, p.Prime)
    (h₀ : P₀ ≤ Z) (hR : Z*Y ≤ R) :
    (∑ st ∈ labelledPairs P Z Y,
      (∏ p ∈ st.1, firstLabel P₀ Z p)*(∏ p ∈ st.2, secondLabel P₀ p)) ≤
        subsetDen P R (referenceWeight Z) := by
  apply labelled_rectangle_le P Z Y R hR
  all_goals
    intro p hp
    by_cases h : p=2
    · simp [firstLabel,secondLabel,referenceWeight,h]
    have hpr := (hP p hp).two_le
    have ht : (2:ℝ) < p := by exact_mod_cast (show 2<p by omega)
    have h₁ : 0<(p:ℝ)-1 := by linarith
    have h₂ : 0<(p:ℝ)-2 := by linarith
    have hh := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1) h₂
      (show (p:ℝ)-2 ≤ p-1 by linarith)
    simp only [firstLabel,secondLabel,referenceWeight,labelWeight] <;>
      split_ifs <;> first | positivity | omega | linarith | ring_nf at * <;> linarith

#print axioms labelled_rectangle_le
#print axioms reference_rectangle
end
end MidpointDebit
