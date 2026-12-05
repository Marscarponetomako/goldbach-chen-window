import Mathlib.Tactic

/-!
SPDX-License-Identifier: Apache-2.0

Verbatim reciprocal-square tail lemma from the Goldbach workbench,
lean/Conjectures/Cuts/Refute6bf02ae1b2fbace8cb5ae0fa.lean,
revision 159a159a7976ed2d17e4fcb403dbabdd76eb1162,
Git blob 295267d91968db6923f9c495406d16d0c1b26fc2.
See LICENSE-workbench.txt.
-/

namespace MidpointWorkbench

lemma sum_inv_sq_Ioc_le (a b : ℕ) (ha : 2 ≤ a) :
    (∑ n ∈ Finset.Ioc a b, (1 : ℝ) / ((n : ℝ) ^ 2)) ≤ (1 : ℝ) / ((a : ℝ) - 1) := by
  have hterm : ∀ n ∈ Finset.Ioc a b,
      (1 : ℝ) / ((n : ℝ) ^ 2) ≤ (1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ) := by
    intro n hn
    have hn2 : 2 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    have h1 : (1 : ℝ) / ((n : ℝ) - 1) - (1 : ℝ) / (n : ℝ) = (1 : ℝ) / (((n : ℝ) - 1) * (n : ℝ)) := by
      field_simp [(show (n : ℝ) - 1 ≠ 0 by linarith), (show (n : ℝ) ≠ 0 by linarith)]
      ring
    rw [h1]
    apply one_div_le_one_div_of_le (by nlinarith)
    nlinarith
  calc
    (∑ n ∈ Finset.Ioc a b, (1 : ℝ) / ((n : ℝ) ^ 2))
      ≤ ∑ n ∈ Finset.Ioc a b, ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ)) :=
        Finset.sum_le_sum hterm
    _ ≤ (1 : ℝ) / ((a : ℝ) - 1) := by
        by_cases hab : b ≤ a
        · have hE : Finset.Ioc a b = ∅ := Finset.Ioc_eq_empty (by omega)
          rw [hE, Finset.sum_empty]
          have : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
          exact div_nonneg zero_le_one (by linarith)
        · have htel :
              (∑ n ∈ Finset.Ioc a b, ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ))) =
                (1 : ℝ) / (a : ℝ) - (1 : ℝ) / (b : ℝ) := by
            obtain ⟨m, rfl⟩ : ∃ m, b = a + 1 + m := ⟨b - (a + 1), by omega⟩
            clear hab hterm
            induction m with
            | zero =>
              have hIoc : Finset.Ioc a (a + 1 + 0) = {a + 1} := by
                ext k; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
              rw [hIoc, Finset.sum_singleton]
              have : a + 1 + 0 - 1 = a := by omega
              rw [this]
            | succ m ih =>
              have hIoc : Finset.Ioc a (a + 1 + (m + 1)) =
                  insert (a + 1 + (m + 1)) (Finset.Ioc a (a + 1 + m)) := by
                ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
              rw [hIoc, Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega), ih]
              have : a + 1 + (m + 1) - 1 = a + 1 + m := by omega
              rw [this]
              ring
          rw [htel]
          have haR : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
          have h1 : (1 : ℝ) / (a : ℝ) ≤ (1 : ℝ) / ((a : ℝ) - 1) :=
            one_div_le_one_div_of_le (by linarith) (by linarith)
          have h2 : (0 : ℝ) ≤ (1 : ℝ) / (b : ℝ) := by positivity
          linarith

end MidpointWorkbench
