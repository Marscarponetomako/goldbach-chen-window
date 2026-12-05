import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

/-!
# Rational certificate for Zenodo 24854295, §5

Copyright 2026 Yanhao Huang and Contributors from the Goldbach Open Conjecture.
SPDX-License-Identifier: MIT

The mesh, endpoint choices and outward rounding are those of `certificate.zip`.
The integer arithmetic clears denominators before rounding. Both logarithmic
upper bounds used outside the mesh are proved for the real logarithm.
All three long sums are reduced by the Lean kernel.
-/

namespace MidpointGrid

def cells : Nat := 16384
def scale : Nat := 10^13

/-- Sum a block of length 2^depth, with logarithmic recursion depth. -/
def block {α : Type} [Add α] (f : Nat → α) : Nat → Nat → α
  | 0, start => f start
  | k+1, start => block f k start + block f k (start + 2^k)

/-- Numerator of the degree-eight alternating logarithm polynomial at n/d
over 2520 d^8. Consecutive terms are paired; all subtractions are exact
when 0 ≤ n ≤ d/4, as on the two grids below. -/
def poly8 (n d : Nat) : Nat :=
  1260*n*(2*d-n)*d^6 + 210*n^3*(4*d-3*n)*d^4 +
    84*n^5*(6*d-5*n)*d^2 + 45*n^7*(8*d-7*n)

/-- Right sample of the positive integral, rounded down in units of 10^-13. -/
def creditTick (j : Nat) : Nat :=
  let den := 120*cells
  let v := 37*cells + 6*(j+1)
  let d := 37*cells
  let n := 46*cells-v
  (scale * poly8 n d * den^2) / (2520*d^8*v*(den-v))

/-- Left sample of the subtracted integral, rounded up in the same units. -/
def costTick (j : Nat) : Nat :=
  let den := 120*cells
  let v := 37*cells + 3*j
  let n := den-3*v
  let poly9 := v * poly8 n v + 280*n^9
  let bot := 2520*v^9*v*(den-v)
  (scale*poly9*den^2 + bot - 1) / bot

def creditSum := block creditTick 14 0
def costSum := block costTick 14 0

set_option maxRecDepth 8000
set_option maxHeartbeats 0

theorem creditSum_eq : creditSum = 110998734144306384 := by decide +kernel
theorem costSum_eq : costSum = 83294278437421584 := by decide +kernel

def credit : ℚ := ((creditSum : ℚ) - costSum) / (20*cells*scale : ℚ)

theorem credit_gt : (845472 / 10^8 : ℚ) < credit := by
  norm_num [credit, creditSum_eq, costSum_eq, cells, scale]

def cubicTicks : Nat := 33940845657

/-- The real upper bound used for the cubic logarithmic cost. -/
theorem logCube_le : Real.log (43/37 : ℝ)^3 ≤ (cubicTicks : ℝ)/scale := by
  let t : ℝ := 1502822030494 / 10^13
  have ht : 0 ≤ t := by norm_num [t]
  have hl : Real.log (43/37 : ℝ) ≤ t := by
    apply (Real.log_le_iff_le_exp (by norm_num)).2
    have h := Real.sum_le_exp_of_nonneg ht 10
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ, Nat.factorial_succ, t]
  calc
    _ ≤ t^3 := pow_le_pow_left₀ (Real.log_nonneg (by norm_num)) hl 3
    _ ≤ _ := by norm_num [t, cubicTicks, scale]

/-- One outer-cell lower tick. With common denominator d, x = xn/d,
b = bn/d and ρ−bu = (60d−83bn)/(240d). Integer division is floor,
also for a negative numerator. The common factor 10^13 cancels. -/
def outerTick (diff j : Nat) : Int :=
  let d := 8000*cells
  let xn := 784*cells + 701*j
  let bn := 2970*cells - xn
  let leftDen := 20*cells*(xn+701)*(bn-701)
  let rightDen := 37*xn*bn*(60*d-83*bn)
  let lhs : Nat := diff*d^2*rightDen
  let rhs : Nat := cubicTicks*2400*d^3*leftDen
  ((lhs : Int) - (rhs : Int)) / ((leftDen*rightDen : Nat) : Int)

def outerSum := block (outerTick (creditSum-costSum)) 14 0

theorem outerSum_eq : outerSum = 15724728090900333 := by
  unfold outerSum
  rw [creditSum_eq, costSum_eq]
  decide +kernel

/-- Lower sum for the outer integral, using step 701/(8000·16384). -/
def gain : ℚ := (outerSum : ℚ) * 701 / (8000*cells*scale : ℚ)

theorem gain_eq : gain = 11023034391721133433 / 1310720000000000000000 := by
  norm_num [gain, outerSum_eq, cells, scale]

theorem gain_gt : (840990/10^8 : ℚ) < gain := by rw [gain_eq]; norm_num

/-- The final logarithm is bounded directly in ℝ by six exponential terms. -/
theorem penaltyLog_le :
    Real.log (185769/185481 : ℝ) ≤ 15515154627492 / 10^16 := by
  let t : ℝ := 15515154627492 / 10^16
  apply (Real.log_le_iff_le_exp (by norm_num)).2
  have h := Real.sum_le_exp_of_nonneg (show 0 ≤ t by norm_num [t]) 6
  refine le_trans ?_ h
  norm_num [Finset.sum_range_succ, Nat.factorial_succ, t]

/-- Published lower coefficient, with the actual real logarithm. -/
theorem net_ge :
    (515753713 / 10^13 : ℝ) ≤
      (gain : ℝ) - (1600/297) * Real.log (185769/185481 : ℝ) := by
  rw [gain_eq]
  push_cast
  linarith only [penaltyLog_le]

#print axioms net_ge
#print axioms logCube_le

end MidpointGrid
