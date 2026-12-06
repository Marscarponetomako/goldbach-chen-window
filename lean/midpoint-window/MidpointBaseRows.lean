import MidpointMarkedFiber

/-!
# Uniform base rows with a free roughness cutoff

The modified row and the plain row of the debit are the two instances of one
base set with a free cutoff. The sifted upper bound is proved once for that
uniform set, by the same progression-index argument used for the marked fiber.
-/

namespace MidpointDebit
open Finset Filter MidpointRows MidpointWindow
open scoped Classical
noncomputable section

/-- The base row of an outer mark, with the roughness cutoff left free. -/
def baseSet (N q r : ℕ) [Fact q.Prime] (cut : ℝ) : Finset ℕ :=
  (pool N q).filter fun n => r ∈ outerMarks N q n ∧ rough (cofactorPrimes n r) cut

theorem rowBase_eq_baseSet (N q r : ℕ) [Fact q.Prime] :
    rowBase N q r = baseSet N q r (aCut N r) := rfl

theorem plainBase_eq_baseSet (N q r : ℕ) [Fact q.Prime] :
    plainBase N q r = baseSet N q r (rowCut N r) := rfl

private theorem baseDen_pos (N r s q R : ℕ) (cut : ℝ) (hR : 1≤R) :
    0<fiberDen N r s q R cut := by
  apply zero_lt_one.trans_le (den_one_le _ R hR _ ?_)
  intro p hp
  have h := (mem_filter.mp hp).2.2.2.1
  exact div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast h.le))

private def baseStart (N r s q : ℕ) : ℝ :=
  (((N:ℝ)-windowLeft N-windowLength N)/(r:ℝ)-s)/(q:ℝ)

private def baseWidth (N r q : ℕ) : ℝ := windowLength N/((r:ℝ)*q)

private theorem baseCeilWidth (a h : ℝ) (hh : 0≤h) :
    ((⌈a+h⌉₊-⌈a⌉₊:ℕ):ℝ) ≤ h+1 := by
  have hle := Nat.ceil_mono (show a≤a+h by linarith)
  rw [Nat.cast_sub hle]
  by_cases hpos : 0≤a+h
  · have := Nat.ceil_lt_add_one hpos
    linarith only [this,Nat.le_ceil a]
  · have hz : ⌈a+h⌉₊ = 0 := Nat.eq_zero_of_le_zero (Nat.ceil_le.mpr (by push_cast; linarith))
    rw [hz,Nat.cast_zero]; linarith [show (0:ℝ)≤(⌈a⌉₊:ℝ) by positivity]

private theorem base_divides {N q r n : ℕ} [Fact q.Prime] {cut : ℝ}
    (hn : n ∈ baseSet N q r cut) : r ∣ n := by
  obtain ⟨_,hmark,_⟩ := mem_filter.mp hn
  exact Nat.dvd_of_mem_primeFactors (mem_filter.mp hmark).1

/-- Maps each base complement to the progression index of its cofactor.
The reflected half-open endpoints are rounded in opposite membership tests. -/
private theorem base_index_survives {N q r n R : ℕ} [Fact q.Prime] (hr : r.Prime)
    {cut : ℝ} (hn : n ∈ baseSet N q r cut) (hR : (R:ℝ)≤(N:ℝ)/2) :
    let m := n/r
    let s := m % q
    let j := m/q
    s ∈ fiberClasses N r q ∧
      j ∈ (Ico ⌈baseStart N r s q⌉₊ ⌈baseStart N r s q + baseWidth N r q⌉₊).filter
        (fun j => ∀ p ∈ fiberPrimes N r s q R cut, (j:ZMod p) ∉ fiberRoots N r s q cut p) := by
  let m := n/r
  let s := m % q
  let j := m/q
  have hdvd : r∣n := base_divides hn
  obtain ⟨hpool,hmark,hrough⟩ := mem_filter.mp hn
  obtain ⟨hnN,hprime,hw,hsq,ha⟩ := mem_filter.mp hpool
  have hn0 := hsq.ne_zero
  have hd : 0<(r:ℝ) := by exact_mod_cast hr.pos
  have hq' : q.Prime := Fact.out
  have hq : 0<(q:ℝ) := by exact_mod_cast hq'.pos
  have he : r*m=n := Nat.mul_div_cancel' hdvd
  have hj : s+q*j=m := Nat.mod_add_div m q
  have hnr : n≤N := by have := mem_range.mp hnN; omega
  have hlow : windowLeft N < (N:ℝ)-n := by
    rw [←Nat.cast_sub hnr]; exact hw.1
  have hhigh : (N:ℝ)-n ≤ windowLeft N+windowLength N := by
    rw [←Nat.cast_sub hnr]; unfold windowLeft windowLength
    linarith only [hw.2]
  have hn_eq : (n:ℝ)=(r:ℝ)*((s:ℝ)+q*j) := by exact_mod_cast (by rw [hj,he] : n=r*(s+q*j))
  have hstart : baseStart N r s q ≤ (j:ℝ) := by
    unfold baseStart
    apply (div_le_iff₀ hq).mpr
    apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ hd).mpr
    linarith only [hhigh,hn_eq]
  have hend : (j:ℝ)<baseStart N r s q+baseWidth N r q := by
    have hid : baseStart N r s q+baseWidth N r q = (((N:ℝ)-windowLeft N)/r-s)/q := by
      unfold baseStart baseWidth; field_simp; ring
    rw [hid]
    apply (lt_div_iff₀ hq).mpr
    apply lt_sub_iff_add_lt.mpr
    apply (lt_div_iff₀ hd).mpr
    linarith only [hlow,hn_eq]
  have hclass : s ∈ fiberClasses N r q := by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq'.pos),?_⟩
    change ((r*(m % q):ℕ):ZMod q) ∈ _
    simpa only [Nat.cast_mul,ZMod.natCast_mod] using
      (show ((r*m:ℕ):ZMod q) ∈ allowed N q by rwa [he])
  refine ⟨hclass,mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.ceil_le.mpr hstart,Nat.lt_ceil.mpr hend⟩,?_⟩⟩
  intro p hp bad
  have hpr := (mem_filter.mp hp).2.1
  letI : NeZero p := ⟨hpr.ne_zero⟩
  have hpb : p≤R := by have := mem_range.mp (mem_filter.mp hp).1; omega
  change (j:ZMod p) ∈ fiberRoots N r s q cut p at bad
  simp only [fiberRoots,dite_eq_left hpr,localRoots,mem_filter,mem_univ,true_and,badIndex,
    decide_eq_true_eq] at bad
  have hc : (s:ZMod p)+q*j=(m:ZMod p) := by rw [←Nat.cast_mul,←Nat.cast_add,hj]
  rw [hc] at bad
  rcases bad with bad|⟨hz,bad⟩
  · have hcast : (n:ZMod p)=(N:ZMod p) := by rw [←he,Nat.cast_mul]; exact bad
    have h0 : ((N-n:ℕ):ZMod p)=0 := by rw [Nat.cast_sub hnr,hcast,sub_self]
    have heq := (Nat.prime_dvd_prime_iff_eq hpr hprime).mp ((ZMod.natCast_eq_zero_iff _ _).mp h0)
    have hlarge : (N:ℝ)/2 < (N-n:ℕ) := by
      have : 0 ≤ (H N:ℝ) := Nat.cast_nonneg _
      linarith only [hw.1,this]
    have : (p:ℝ)≤R := by exact_mod_cast hpb
    rw [←heq] at hlarge
    linarith
  · have hm : p∣m := (ZMod.natCast_eq_zero_iff _ _).mp bad
    have hpd : ¬p∣r := fun h =>
      (Nat.not_coprime_of_dvd_of_dvd hpr.one_lt h hm) (Nat.coprime_of_squarefree_mul (he.symm ▸ hsq))
    have hne : p≠r := by
      intro e
      exact hpd (by rw [e])
    have hpn : p∣n := by
      have hmm : p ∣ r*m := dvd_mul_of_dvd_right hm r
      rwa [he] at hmm
    have hco : p ∈ cofactorPrimes n r := mem_erase.mpr ⟨hne,Nat.mem_primeFactors.mpr ⟨hpr,hpn,hn0⟩⟩
    exact (not_lt_of_ge (hrough p hco)) hz

set_option maxHeartbeats 1200000 in
/-- Finite upper bound for a uniform base row, for any roughness cutoff.
There is one endpoint unit per occupied residue class, for any shift. -/
theorem baseSet_upper (N q r R : ℕ) [Fact q.Prime] (hr : r.Prime)
    (hR : 1 ≤ R) (hsize : (R:ℝ) ≤ (N:ℝ)/2) (cut : ℝ) :
    ((baseSet N q r cut).card : ℝ) ≤
      ∑ s ∈ fiberClasses N r q,
        ((windowLength N/((r:ℝ)*q) + 1) / fiberDen N r s q R cut + (R:ℝ)^2*(1+Real.log R)^4) := by
  let F := baseSet N q r cut
  let residue := fun n : ℕ => (n/r) % q
  have hm : ∀ n∈F, residue n ∈ fiberClasses N r q :=
    fun _ hn => (base_index_survives hr hn hsize).1
  have hsum := card_eq_sum_card_fiberwise hm
  change (F.card:ℝ) ≤ _
  rw [hsum,Nat.cast_sum]
  apply sum_le_sum
  intro s hs
  let P := fiberPrimes N r s q R cut
  let C := fiberRoots N r s q cut
  let a := baseStart N r s q
  let h := baseWidth N r q
  let lo := ⌈a⌉₊
  let len := ⌈a+h⌉₊-lo
  have hh : 0≤h := by unfold h baseWidth windowLength; positivity
  have hlen : lo+len = ⌈a+h⌉₊ := Nat.add_sub_of_le (Nat.ceil_mono (by linarith : a≤a+h))
  let J := (Ico lo (lo+len)).filter fun j => ∀ p∈P, (j:ZMod p) ∉ C p
  let f := fun n : ℕ => (n/r)/q
  have hmap : ∀ n∈F.filter (fun n => residue n=s), f n ∈ J := by
    intro n hn
    obtain ⟨hn,he⟩ := mem_filter.mp hn
    have hx := (base_index_survives hr hn hsize).2
    change (f n) ∈ (Ico ⌈baseStart N r (residue n) q⌉₊
      ⌈baseStart N r (residue n) q+baseWidth N r q⌉₊).filter
      (fun j => ∀ p ∈ fiberPrimes N r (residue n) q R cut,
        (j:ZMod p) ∉ fiberRoots N r (residue n) q cut p) at hx
    rw [he] at hx
    simpa only [J,hlen,lo,a,h,P,C] using hx
  have hinj : Set.InjOn f (F.filter (fun n => residue n=s) : Finset ℕ) := by
    intro n hn n' hn' eq
    have h₁ := (mem_filter.mp hn).2
    have h₂ := (mem_filter.mp hn').2
    have he : n/r=n'/r := by
      have ha := Nat.mod_add_div (n/r) q
      have hb := Nat.mod_add_div (n'/r) q
      change (n/r)/q=(n'/r)/q at eq
      change (n/r) % q=s at h₁
      change (n'/r) % q=s at h₂
      rw [h₁,eq] at ha
      rw [h₂] at hb
      exact ha.symm.trans hb
    calc n = r*(n/r) := (Nat.mul_div_cancel' (base_divides (mem_filter.mp hn).1)).symm
         _ = r*(n'/r) := by rw [he]
         _ = n' := Nat.mul_div_cancel' (base_divides (mem_filter.mp hn').1)
  have hc := (card_le_card_of_injOn f hmap hinj)
  have hu := residue_sifted_upper P C (fun p hp => (mem_filter.mp hp).2.1)
    (fun p hp => ⟨(mem_filter.mp hp).2.2.1,(mem_filter.mp hp).2.2.2.1⟩)
    (fun p hp => (mem_filter.mp hp).2.2.2.2) lo len R hR
  apply le_trans (by exact_mod_cast hc : _ ≤ (J.card:ℝ))
  apply hu.trans
  exact add_le_add (div_le_div_of_nonneg_right (baseCeilWidth a h hh)
    (baseDen_pos N r s q R cut hR).le) le_rfl

#print axioms baseSet_upper
#print axioms rowBase_eq_baseSet
#print axioms plainBase_eq_baseSet

end
end MidpointDebit
