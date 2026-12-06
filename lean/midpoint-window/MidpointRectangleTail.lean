import MidpointDebitConvolution

/-! # Discarding repeated and shared large prime factors in a harmonic rectangle
SPDX-License-Identifier: MIT
-/
namespace MidpointDebit
open Finset
open scoped Classical
noncomputable section

def invNat (n : ℕ) : ℝ := 1/(n:ℝ)
def boxMass (A : Finset ℕ) : ℝ := ∑ n∈A, invNat n

/-- Relative, finite bound. A divisor-closed set may already exclude all
multiples of an arbitrary fixed set of small primes. -/
theorem multiples_mass_le (A : Finset ℕ) (k : ℕ) (hk : 0<k)
    (hA : ∀ n∈A, k∣n → n/k∈A) :
    (∑ n∈A, if k∣n then invNat n else 0) ≤ (1/(k:ℝ))*boxMass A := by
  let S := A.filter (k∣·)
  have hinj : (S : Set ℕ).InjOn (fun n => n/k) := by
    intro x hx y hy he
    change x/k=y/k at he
    rw [←Nat.div_mul_cancel (mem_filter.mp hx).2,←Nat.div_mul_cancel (mem_filter.mp hy).2,he]
  have hsub : S.image (fun n=>n/k) ⊆ A := by
    intro y hy
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hy
    exact hA n (mem_filter.mp hn).1 (mem_filter.mp hn).2
  have heq : ∑ n∈S, invNat n = (1/(k:ℝ))*∑ n∈S.image (fun n=>n/k), invNat n := by
    rw [sum_image hinj,mul_sum]; apply sum_congr rfl
    intro n hn
    have h : (n/k)*k=n := Nat.div_mul_cancel (mem_filter.mp hn).2
    have hh : ((n/k:ℕ):ℝ)*(k:ℝ)=(n:ℝ) := by exact_mod_cast h
    unfold invNat
    rw [←hh]; ring
  rw [←sum_filter]
  exact heq.le.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hsub (by intros; unfold invNat; positivity)) (by positivity))

private def flags (p : ℕ) (st : ℕ × ℕ) : ℝ :=
  ((if p*p∣st.1 then invNat st.1 else 0)*invNat st.2 +
    invNat st.1*(if p*p∣st.2 then invNat st.2 else 0)) +
    (if p∣st.1 then invNat st.1 else 0)*(if p∣st.2 then invNat st.2 else 0)

private theorem flags_nonneg (p : ℕ) (st : ℕ×ℕ) : 0≤flags p st := by
  unfold flags invNat; split_ifs <;> positivity

def tailGood (E : Finset ℕ) (st : ℕ×ℕ) : Prop :=
  ∀ p∈E, ¬p*p∣st.1 ∧ ¬p*p∣st.2 ∧ ¬(p∣st.1 ∧ p∣st.2)

private theorem flags_cover (E : Finset ℕ) (st : ℕ×ℕ) :
    invNat st.1*invNat st.2 ≤ (if tailGood E st then invNat st.1*invNat st.2 else 0)+
      ∑ p∈E, flags p st := by
  by_cases hg : tailGood E st
  · simpa [hg] using (le_add_of_nonneg_right (a:=invNat st.1*invNat st.2)
      (sum_nonneg fun p _ => flags_nonneg p st))
  · have hn : ∃ p∈E, ¬(¬p*p∣st.1 ∧ ¬p*p∣st.2 ∧ ¬(p∣st.1 ∧ p∣st.2)) := by
      simpa only [tailGood,not_forall,exists_prop] using hg
    obtain ⟨p,hp,hbad⟩ := hn
    rw [ite_eq_right hg,zero_add]
    refine le_trans ?_ (single_le_sum (f:=fun p=>flags p st) (fun p _ => flags_nonneg p st) hp)
    unfold flags invNat
    split_ifs <;> simp_all <;> positivity

/-- Three bad events per prime: a square on either side, or the prime on
both sides. Each costs at most 1/p² of the same pre-sieved harmonic mass. -/
theorem rectangle_tail_lower (A B E : Finset ℕ)
    (hA : ∀ n∈A, ∀ k : ℕ, k∣n → n/k∈A) (hB : ∀ n∈B, ∀ k : ℕ, k∣n → n/k∈B)
    (hE : ∀ p∈E, 0<p) :
    (1-3*(∑ p∈E, 1/(p:ℝ)^2))*(boxMass A*boxMass B) ≤
      ∑ st∈(A ×ˢ B).filter (tailGood E), invNat st.1*invNat st.2 := by
  let mass := boxMass A*boxMass B
  have ha : 0≤boxMass A := sum_nonneg (by intros; unfold invNat; positivity)
  have hb : 0≤boxMass B := sum_nonneg (by intros; unfold invNat; positivity)
  have sum_pair (f g : ℕ → ℝ) :
      ∑ st∈A ×ˢ B, f st.1*g st.2 = (∑ n∈A, f n)*(∑ n∈B, g n) := by
    rw [sum_product,sum_mul]; exact sum_congr rfl (fun n _ => (Finset.mul_sum B g (f n)).symm)
  have hlocal (p : ℕ) (hp : p∈E) : (∑ st∈A ×ˢ B, flags p st) ≤ (3/(p:ℝ)^2)*mass := by
    let m := fun (s : Finset ℕ) (k : ℕ) => ∑ n∈s, if k∣n then invNat n else 0
    have m₀ (s : Finset ℕ) (k : ℕ) : 0≤m s k := sum_nonneg (by intros; split <;> first | exact le_rfl | unfold invNat; positivity)
    have h₁ := multiples_mass_le A (p*p) (Nat.mul_pos (hE p hp) (hE p hp)) (fun n hn => hA n hn _)
    have h₂ := multiples_mass_le B (p*p) (Nat.mul_pos (hE p hp) (hE p hp)) (fun n hn => hB n hn _)
    have h₃ := multiples_mass_le A p (hE p hp) (fun n hn => hA n hn _)
    have h₄ := multiples_mass_le B p (hE p hp) (fun n hn => hB n hn _)
    let f (k n : ℕ) := if k∣n then invNat n else 0
    change (∑ st∈A ×ˢ B, ((f (p*p) st.1*invNat st.2+invNat st.1*f (p*p) st.2)+f p st.1*f p st.2)) ≤ _
    rw [sum_add_distrib,sum_add_distrib,sum_pair (f (p*p)) invNat,sum_pair invNat (f (p*p)),sum_pair (f p) (f p)]
    change m A (p*p)*boxMass B+boxMass A*m B (p*p)+m A p*m B p ≤ _
    refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_right h₁ hb)
      (mul_le_mul_of_nonneg_left h₂ ha)) (mul_le_mul h₃ h₄ (m₀ B p) (by positivity))).trans_eq ?_
    dsimp [mass]; push_cast; ring
  have hcover := sum_le_sum (s:=A ×ˢ B) (fun st _ => flags_cover E st)
  rw [sum_pair,sum_add_distrib,sum_comm (s:=A ×ˢ B) (t:=E),←sum_filter] at hcover
  have hsum := sum_le_sum hlocal
  have heq : (∑ p∈E, (3/(p:ℝ)^2)*mass) = (3*∑ p∈E, 1/(p:ℝ)^2)*mass := by
    rw [mul_sum,sum_mul]; apply sum_congr rfl; intros; ring
  rw [heq] at hsum
  change mass ≤ _ + _ at hcover
  change (1-3*(∑ p∈E, 1/(p:ℝ)^2))*mass ≤ _
  linarith only [hcover,hsum]

#print axioms multiples_mass_le
#print axioms rectangle_tail_lower
end
end MidpointDebit
