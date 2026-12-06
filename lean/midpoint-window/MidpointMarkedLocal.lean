import MidpointMarkedFiber

/-! # Removing the auxiliary residue from the actual marked-fiber denominator -/
namespace MidpointDebit
open Finset Filter MidpointWindow MidpointRows
open scoped Classical
noncomputable section

/-- Number of forbidden residues at p on an occupied marked progression. -/
def markedNu (N d q : ℕ) (Z : ℝ) (p : ℕ) : ℕ :=
  if p=q then 0 else if p∣d then (if (p:ℝ)<Z then 1 else 0)
  else if (p:ℝ)<Z ∧ ¬p∣N then 2 else 1

def markedDen (N d q R : ℕ) (Z : ℝ) : ℝ :=
  let P := (range (R+1)).filter fun p => p.Prime ∧ 0<markedNu N d q Z p
  subsetDen P R fun p => (markedNu N d q Z p:ℝ)/((p:ℝ)-markedNu N d q Z p)

theorem marked_divisor_coprime {N q r : ℕ} [Fact q.Prime] (hN : 2≤N)
    {T : Finset ℕ} (hf : (tripleFiber N q r T).Nonempty) : (r*T.prod id).Coprime (N*q) := by
  obtain ⟨n,hn⟩ := hf
  have hpool := (mem_filter.mp (mem_filter.mp hn).1).1
  obtain ⟨hb,hpr,hw,hsq,ha⟩ := mem_filter.mp hpool
  exact Nat.Coprime.of_dvd_left (fiber_divides hn)
    (MidpointSeed.sample_coprime hN (mem_filter.mpr ⟨hb,hpr,hw,ha⟩))

private theorem class_nonzero {N q d s : ℕ} [Fact q.Prime] (hs : s∈fiberClasses N d q) :
    (s:ZMod q)≠0 ∧ (d:ZMod q)*s≠N := by
  have ha := (mem_filter.mp hs).2
  obtain ⟨he,hr⟩ := mem_erase.mp ha
  have hh := (mem_filter.mp hr).2
  rw [Nat.cast_mul] at he hh
  refine ⟨fun e => ?_,he⟩
  rw [e,mul_zero] at hh
  simpa using hh

theorem fiberRoots_card {N q d s p : ℕ} [Fact q.Prime] (hpr : p.Prime)
    (hd : d.Coprime N) (hs : s∈fiberClasses N d q) (Z : ℝ) :
    (fiberRoots N d s q Z p).card = markedNu N d q Z p := by
  letI : Fact p.Prime := ⟨hpr⟩
  by_cases hq : p=q
  · subst p
    obtain ⟨h₁,h₂⟩ := class_nonzero hs
    simp [fiberRoots,markedNu,Fact.out (p := q.Prime),local_count_auxiliary _ _ _ _ h₁ h₂]
  · have hqn : (q:ZMod p)≠0 := fun e =>
      hq ((Nat.prime_dvd_prime_iff_eq hpr Fact.out).mp ((ZMod.natCast_eq_zero_iff _ _).mp e))
    by_cases hpd : p∣d
    · have hpn : (N:ZMod p)≠0 := fun e =>
        (Nat.not_coprime_of_dvd_of_dvd hpr.one_lt hpd ((ZMod.natCast_eq_zero_iff _ _).mp e)) hd
      have hdz := (ZMod.natCast_eq_zero_iff d p).mpr hpd
      simp [fiberRoots,hpr,markedNu,hq,hpd,hdz,local_count_marked _ _ _ _ hpn hqn]
    · have hdz : (d:ZMod p)≠0 := fun e => hpd ((ZMod.natCast_eq_zero_iff _ _).mp e)
      simp [fiberRoots,hpr,markedNu,hq,hpd,local_count_regular _ _ _ _ _ hdz hqn,ZMod.natCast_eq_zero_iff]

theorem fiberDen_eq {N q d s R : ℕ} [Fact q.Prime] (hev : Even N)
    (hd : d.Coprime N) (hs : s∈fiberClasses N d q) (Z : ℝ) :
    fiberDen N d s q R Z = markedDen N d q R Z := by
  let P := (range (R+1)).filter fun p => p.Prime ∧ 0<markedNu N d q Z p
  have heq : fiberPrimes N d s q R Z=P := by
    ext p
    by_cases hp : p.Prime
    · simp only [fiberPrimes,P,mem_filter,hp,true_and,fiberRoots_card hp hd hs]
      have h₂ : markedNu N d q Z p ≤ 2 := by unfold markedNu; split_ifs <;> decide
      have hlt : markedNu N d q Z p < p := by
        by_cases he : p=2
        · subst p
          have hN := even_iff_two_dvd.mp hev
          unfold markedNu; split_ifs <;> omega
        · have hh := hp.two_le; omega
      simp [hlt,h₂]
    · simp [fiberPrimes,P,hp]
  unfold fiberDen markedDen
  change subsetDen _ R _ = subsetDen P R _
  rw [heq]
  unfold subsetDen
  apply sum_congr rfl
  intro S hS
  split_ifs
  · apply prod_congr rfl
    intro p hp
    unfold residueWeight
    rw [fiberRoots_card (mem_filter.mp ((mem_powerset.mp hS) hp)).2.1 hd hs]
  · rfl

theorem fiberClasses_card {N d q : ℕ} [Fact q.Prime] (hd : d.Coprime q) :
    (fiberClasses N d q).card = (allowed N q).card := by
  have hunit := (ZMod.isUnit_iff_coprime d q).mpr hd
  have hne := hunit.ne_zero
  apply card_bij (fun (s : ℕ) _ => (d:ZMod q)*(s:ZMod q))
  · intro s hs
    simpa only [Nat.cast_mul] using (mem_filter.mp hs).2
  · intro a ha b hb he
    have h := mul_left_cancel₀ hne he
    have hv := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp ha).1),
      ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hb).1)] at hv
  · intro b hb
    let a := b/(d:ZMod q)
    have hav : ((a.val:ℕ):ZMod q)=a := ZMod.natCast_zmod_val _
    have he : (d:ZMod q)*(a.val:ℕ)=b := by rw [hav]; dsimp [a]; field_simp
    exact ⟨a.val,mem_filter.mpr ⟨mem_range.mpr a.val_lt,by rwa [Nat.cast_mul,he]⟩,he⟩

/-- All occupied classes have exactly the same denominator; their total
number is the paper's |C_q|. Empty fibers need no coprimality argument. -/
theorem marked_upper_common_den {N q r R : ℕ} [Fact q.Prime] (T : Finset ℕ)
    (hN : 2≤N) (hev : Even N) (hR : 1≤R) (hsize : (R:ℝ)≤(N:ℝ)/2)
    (Z : ℝ) (hZ : Z≤aCut N r) (hf : (tripleFiber N q r T).Nonempty) :
    let d := r*T.prod id
    ((tripleFiber N q r T).card:ℝ) ≤ ((allowed N q).card:ℝ)*
      ((windowLength N/((d:ℝ)*q)+1)/markedDen N d q R Z+(R:ℝ)^2*(1+Real.log R)^4) := by
  let d := r*T.prod id
  obtain ⟨hdN,hdq⟩ := Nat.coprime_mul_iff_right.mp (marked_divisor_coprime hN hf)
  have hu := marked_fiber_upper N q r R T hR hsize Z hZ
  apply hu.trans_eq
  calc
    _ = ∑ _s∈fiberClasses N d q, ((windowLength N/((d:ℝ)*q)+1)/markedDen N d q R Z+
        (R:ℝ)^2*(1+Real.log R)^4) := sum_congr rfl (fun s hs => by rw [fiberDen_eq hev hdN hs])
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,fiberClasses_card (N:=N) (d:=d) hdq]

theorem one_le_markedDen (N d q R : ℕ) (Z : ℝ) (hR : 1≤R) : 1≤markedDen N d q R Z := by
  apply den_one_le _ _ hR
  intro p hp
  have hprime := (mem_filter.mp hp).2.1
  have hν : markedNu N d q Z p ≤ 2 := by unfold markedNu; split_ifs <;> decide
  exact div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hν.trans hprime.two_le))

/-- Endpoint rounding and the whole Selberg remainder together cost at most
two inverse cubes of log N relative to the exact marked progression mass. -/
theorem marked_fiber_at_radius {B : ℝ} (hB : 0≤B) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ (q : ℕ) [Fact q.Prime], eligible B N q →
      ∀ r : ℕ, 0<r → modified N r → ∀ T ∈ (markRange N r).powersetCard 3,
      ∀ Z : ℝ, Z≤aCut N r →
      let d := r*T.prod id
      let R := radius B N r
      ((tripleFiber N q r T).card:ℝ) ≤ ((allowed N q).card:ℝ)*
        (windowLength N/((d:ℝ)*q))*(1/markedDen N d q R Z + 2/(Real.log N)^3) := by
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  filter_upwards [hlog,selberg_error_scale hB,eventually_ge_atTop (2:ℕ)] with N hlog hscale hN
  intro hev q inst he r hr hm T hT Z hZ
  let d := r*T.prod id
  let R := radius B N r
  let G := markedDen N d q R Z
  let base := windowLength N/((d:ℝ)*q)
  have hbase : 0≤base := by unfold base windowLength; positivity
  change 2≤Real.log (N:ℝ) at hlog
  have hlog' : 0<Real.log N := by linarith
  obtain ⟨hR,herr⟩ := hscale q r he.2.1 (Fact.out : q.Prime).pos hr hm T hT
  have hG : 1≤G := one_le_markedDen _ _ _ _ _ hR
  change ((tripleFiber N q r T).card:ℝ) ≤ ((allowed N q).card:ℝ)*base*(1/G+2/(Real.log N)^3)
  by_cases hf : (tripleFiber N q r T).Nonempty
  · have hsize : (R:ℝ)≤(N:ℝ)/2 := by
      have h₁ : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
      have hρ : rho N r ≤ 1 := by
        have a := hm.1
        have b := hm.2
        unfold rho theta c z
        unfold x₀ at a; unfold c at b
        linarith
      have hpow := (Real.rpow_le_rpow_of_exponent_le h₁ hρ).trans_eq (Real.rpow_one _)
      have hden : (2:ℝ)≤(Real.log N)^(B+5) := hlog.trans (by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : 1≤Real.log N)
          (by linarith : 1≤B+5))
      exact (Nat.floor_le (by positivity)).trans (div_le_div₀ (by exact_mod_cast Nat.zero_le N)
        hpow (by norm_num) hden)
    have hu := marked_upper_common_den T hN hev hR hsize Z hZ hf
    have hR' : (1:ℝ)≤R := by exact_mod_cast hR
    have hRlog := Real.log_nonneg hR'
    have hone : 1≤(R:ℝ)^2*(1+Real.log R)^4 := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ hR') (one_le_pow₀ (by linarith))
    have hquot : windowLength N/((q:ℝ)*(r*T.prod id:ℕ)*(Real.log N)^3) = base/(Real.log N)^3 := by
      unfold base d; ring
    rw [hquot] at herr
    have hinv : 1/G≤1 := (div_le_one (by linarith)).mpr hG
    have hh := hone.trans herr
    apply hu.trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    change (base+1)/G+(R:ℝ)^2*(1+Real.log R)^4 ≤ base*(1/G+2/(Real.log N)^3)
    rw [add_div]
    change (R:ℝ)^2*(1+Real.log R)^4 ≤ base/(Real.log N)^3 at herr
    calc
      _ ≤ base/G + base/(Real.log N)^3 + base/(Real.log N)^3 :=
        add_le_add (add_le_add le_rfl (hinv.trans hh)) herr
      _ = _ := by ring
  · rw [not_nonempty_iff_eq_empty.mp hf,card_empty,Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hbase)
      (add_nonneg (div_nonneg zero_le_one (by linarith)) (by positivity))

#print axioms marked_fiber_at_radius
#print axioms marked_divisor_coprime
#print axioms fiberDen_eq
#print axioms marked_upper_common_den
end
end MidpointDebit
