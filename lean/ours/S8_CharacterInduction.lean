import Mathlib

/-!
# §8 — 字符诱导与总系数 `λ′_m` 的符号规律

Formalization of the algebraic content of §8 of `逐偶数陈氏筛-单侧余项.html`:

* the sign law `λ′_m ∈ {μ(m), μ(m)/2}`, coming from `m = ℓ d` with `(ℓ, d) = 1`;
* the regrouping `m = e r` with `(e, r) = 1` and `m` squarefree;
* the induction of a character modulo `m = e r` from the primitive conductor `r`, and the fact
  that on primes `p > D ≥ m` the induced character takes the same values as the primitive one,
  so the prime sums `S_I(χ)` are unchanged.

No analytic input is used here; everything is a finite algebraic identity.
-/

namespace S8CharacterInduction

/-! ### 1. The sign law for the total coefficient -/

/-- For a prime `ℓ` not dividing `d`, `μ(ℓ d) = - μ d`. -/
theorem moebius_prime_mul {ℓ d : ℕ} (hℓ : ℓ.Prime) (hnd : ¬ ℓ ∣ d) :
    ArithmeticFunction.moebius (ℓ * d) = - ArithmeticFunction.moebius d := by
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
        (hℓ.coprime_iff_not_dvd.mpr hnd), ArithmeticFunction.moebius_apply_prime hℓ]
  ring

/-- Hence the one-mark term `-μ(d)/2` is exactly `μ(ℓ d)/2`: these are the two shapes of `λ′_m`
in §8 (`λ′_m = μ(m)` from the direct side, `λ′_m = μ(m)/2` from the switched side). -/
theorem lambda_prime_half {ℓ d : ℕ} (hℓ : ℓ.Prime) (hnd : ¬ ℓ ∣ d) :
    ((ArithmeticFunction.moebius (ℓ * d) : ℤ) : ℚ) / 2 = - ((ArithmeticFunction.moebius d : ℤ) : ℚ) / 2 := by
  rw [moebius_prime_mul hℓ hnd]
  push_cast
  ring

/-- `μ` is multiplicative on the coprime regrouping `m = e r`. -/
theorem moebius_mul_of_coprime {e r : ℕ} (h : e.Coprime r) :
    ArithmeticFunction.moebius (e * r) = ArithmeticFunction.moebius e * ArithmeticFunction.moebius r :=
  ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h

/-- For `(e, r) = 1` the modulus `m = e r` is squarefree exactly when both factors are. -/
theorem squarefree_mul_of_coprime {e r : ℕ} (h : e.Coprime r) :
    Squarefree (e * r) ↔ Squarefree e ∧ Squarefree r := Nat.squarefree_mul h

/-- On a squarefree modulus the coefficient `μ m` is a sign. -/
theorem abs_moebius_of_squarefree {m : ℕ} (hm : Squarefree m) :
    |(ArithmeticFunction.moebius m : ℤ)| = 1 := ArithmeticFunction.abs_moebius_eq_one_of_squarefree hm

theorem abs_moebius_le_one_int (m : ℕ) : |(ArithmeticFunction.moebius m : ℤ)| ≤ 1 :=
  ArithmeticFunction.abs_moebius_le_one

/-- The two sieve contributions have disjoint supports (the switched prime `ℓ` is the unique
prime factor `≥ z` of `m = ℓ d`), so the total coefficient `λ′_m = a - b/2` satisfies
`|λ′_m| ≤ 1`, as claimed in §3. -/
theorem signed_coeff_abs_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (h : a = 0 ∨ b = 0) :
    |a - b / 2| ≤ 1 := by
  rcases h with rfl | rfl
  · rw [abs_le]; constructor <;> linarith [abs_le.mp hb]
  · rw [abs_le]; constructor <;> linarith [abs_le.mp ha]

/-! ### 2. Induction of characters from the primitive conductor -/

/-- A multiplicative character modulo `n`, as a homomorphism on the unit group. -/
abbrev Char (n : ℕ) : Type := (ZMod n)ˣ →* ℂˣ

/-- The value of a character at a natural number; zero off the units. -/
noncomputable def charApply {n : ℕ} (χ : Char n) (k : ℕ) : ℂ :=
  if hk : k.Coprime n then (χ (ZMod.unitOfCoprime k hk) : ℂ) else 0

/-- The character modulo `m` induced by a character modulo the conductor `r` (`r ∣ m`). -/
def inducedChar {r m : ℕ} (h : r ∣ m) (χ : Char r) : Char m :=
  χ.comp (ZMod.unitsMap h)

/-- On the unit coming from `k` the induced character takes the primitive value. -/
theorem inducedChar_unitOfCoprime {r m : ℕ} (h : r ∣ m) (χ : Char r) (k : ℕ)
    (hk : k.Coprime m) (hk' : k.Coprime r) :
    inducedChar h χ (ZMod.unitOfCoprime k hk) = χ (ZMod.unitOfCoprime k hk') := by
  unfold inducedChar
  have hunit : ZMod.unitsMap h (ZMod.unitOfCoprime k hk) = ZMod.unitOfCoprime k hk' := by
    apply Units.ext
    rw [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime]
    exact ZMod.cast_natCast h k
  rw [MonoidHom.comp_apply, hunit]

/-- Consequently the induced character and the primitive character agree at every `k` coprime
to `m`. -/
theorem charApply_induced {r m : ℕ} (h : r ∣ m) (χ : Char r) (k : ℕ) (hk : k.Coprime m) :
    charApply (inducedChar h χ) k = charApply χ k := by
  have hk' : k.Coprime r := Nat.Coprime.of_dvd_right h hk
  unfold charApply
  rw [dif_pos hk, dif_pos hk', inducedChar_unitOfCoprime h χ k hk hk']

/-- The prime sums agree: `S_I(χ mod m) = S_I(χ mod r)` on any set of numbers coprime to `m`. -/
theorem sum_induced_eq {r m : ℕ} (h : r ∣ m) (χ : Char r) (I : Finset ℕ)
    (hI : ∀ p ∈ I, p.Coprime m) :
    ∑ p ∈ I, charApply (inducedChar h χ) p = ∑ p ∈ I, charApply χ p :=
  Finset.sum_congr rfl fun p hp => charApply_induced h χ p (hI p hp)

/-- In the application `I ⊂ (T, 5T/4]` consists of primes `p > D ≥ m`, hence every `p ∈ I` is
coprime to `m` and the sums `S_I` are literally equal. -/
theorem sum_induced_eq_of_gt {r m D : ℕ} (h : r ∣ m) (χ : Char r) (I : Finset ℕ)
    (hm0 : 0 < m) (hmD : m ≤ D) (hI : ∀ p ∈ I, p.Prime ∧ D < p) :
    ∑ p ∈ I, charApply (inducedChar h χ) p = ∑ p ∈ I, charApply χ p := by
  refine sum_induced_eq h χ I fun p hp => ?_
  obtain ⟨hpp, hgt⟩ := hI p hp
  have hlt : m < p := lt_of_le_of_lt hmD hgt
  refine hpp.coprime_iff_not_dvd.mpr fun hdvd => ?_
  have := Nat.le_of_dvd hm0 hdvd
  omega

#print axioms moebius_prime_mul
#print axioms lambda_prime_half
#print axioms moebius_mul_of_coprime
#print axioms signed_coeff_abs_le_one
#print axioms charApply_induced
#print axioms sum_induced_eq_of_gt

end S8CharacterInduction
