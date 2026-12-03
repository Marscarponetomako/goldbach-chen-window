import Mathlib

namespace ChenMarkedPacking

/-- At every slot the product of the two remaining capacities covers its square. -/
def Fits : List ℝ → ℝ → Prop
  | [], _ => True
  | p :: ps, cap => 1 ≤ p ∧ p^2 ≤ cap ∧ Fits ps (cap/p)

/-- Groups retain the slots assigned to each side, with their multiplicities. -/
inductive Groups : List ℝ → List ℝ → List ℝ → Prop
  | nil : Groups [] [] []
  | left {p ps a b} : Groups ps a b → Groups (p :: ps) (p :: a) b
  | right {p ps a b} : Groups ps a b → Groups (p :: ps) a (p :: b)

/-- A single assignment of slot upper endpoints works for the whole box. -/
theorem two_groups (ps : List ℝ) {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hs : Fits ps (u*v)) :
    ∃ a b, Groups ps a b ∧ a.prod ≤ u ∧ b.prod ≤ v := by
  induction ps generalizing u v with
  | nil => exact ⟨[], [], .nil, hu, hv⟩
  | cons p ps ih =>
    obtain ⟨hp, hsq, htail⟩ := hs
    have hp0 : 0 < p := by linarith
    by_cases hpu : p ≤ u
    · have hr : 1 ≤ u/p := (one_le_div hp0).mpr hpu
      rw [show u*v/p = u/p*v by ring] at htail
      obtain ⟨a,b,hg,ha,hb⟩ := ih hr hv htail
      refine ⟨p::a,b,.left hg, ?_, hb⟩
      simpa [List.prod_cons, mul_comm] using ((le_div_iff₀ hp0).mp ha)
    · have hpv : p ≤ v := by
        by_contra! hvp
        have hlt := mul_lt_mul_of_pos_right (lt_of_not_ge hpu) (by linarith : 0 < v)
        have hlt' := mul_lt_mul_of_pos_left hvp hp0
        nlinarith
      have hr : 1 ≤ v/p := (one_le_div hp0).mpr hpv
      rw [show u*v/p = u*(v/p) by ring] at htail
      obtain ⟨a,b,hg,ha,hb⟩ := ih hu hr htail
      refine ⟨a,p::b,.right hg,ha, ?_⟩
      simpa [List.prod_cons, mul_comm] using ((le_div_iff₀ hp0).mp hb)

/-- A single convolution with unique factorizations has rank at most one
on a Cartesian product of two sets of factors. -/
theorem four_cells_impossible (x y u v : ℂ)
    (h11 : x*u=0) (h12 : x*v= -(1/2)) (h21 : y*u= -(1/2))
    (h22 : y*v= -(1/2)) : False := by
  have hd : (x*u)*(y*v)=(x*v)*(y*u) := by ring
  rw [h11,h12,h21,h22] at hd
  norm_num at hd

#print axioms two_groups
#print axioms four_cells_impossible

end ChenMarkedPacking
