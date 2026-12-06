import MidpointResidueSieve

/-! # The actual prime and rough-cofactor conditions on a marked fiber -/
namespace MidpointDebit
open Finset Filter MidpointRows MidpointWindow
open scoped Classical
noncomputable section

def fiberClasses (N d q : ℕ) [Fact q.Prime] : Finset ℕ :=
  (range q).filter fun s => ((d*s:ℕ):ZMod q) ∈ allowed N q

def fiberRoots (N d s q : ℕ) (Z : ℝ) (p : ℕ) : Finset (ZMod p) :=
  if hp : p.Prime then
    letI : NeZero p := ⟨hp.ne_zero⟩
    localRoots (decide ((p:ℝ)<Z)) (N:ZMod p) d s q
  else ∅

def fiberPrimes (N d s q R : ℕ) (Z : ℝ) : Finset ℕ :=
  (range (R+1)).filter fun p => p.Prime ∧
    let k := (fiberRoots N d s q Z p).card
    0<k ∧ k<p ∧ k≤2

def fiberDen (N d s q R : ℕ) (Z : ℝ) :=
  subsetDen (fiberPrimes N d s q R Z) R (residueWeight (fiberRoots N d s q Z))

theorem den_one_le (P : Finset ℕ) (R : ℕ) (hR : 1≤R) (g : ℕ→ℝ)
    (hg : ∀ p∈P, 0≤g p) : 1≤subsetDen P R g := by
  unfold subsetDen
  classical
  have h := Finset.single_le_sum (s := P.powerset)
    (f := fun S : Finset ℕ => if S.prod id ≤ R then ∏ p∈S, g p else 0)
    (fun S h => by split <;> first | exact prod_nonneg (fun p h' => hg p (mem_powerset.mp h h')) | rfl)
    (a := ∅) (mem_powerset.mpr (empty_subset P))
  simpa [hR] using h

private theorem fiberDen_pos (N d s q R : ℕ) (Z : ℝ) (hR : 1≤R) : 0<fiberDen N d s q R Z := by
  apply zero_lt_one.trans_le (den_one_le _ R hR _ ?_)
  intro p hp
  have h := (mem_filter.mp hp).2.2.2.1
  exact div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast h.le))

private def fiberStart (N d s q : ℕ) : ℝ :=
  (((N:ℝ)-windowLeft N-windowLength N)/(d:ℝ)-s)/(q:ℝ)

private def fiberWidth (N d q : ℕ) : ℝ := windowLength N/((d:ℝ)*q)

private theorem ceil_width (a h : ℝ) (hh : 0≤h) :
    ((⌈a+h⌉₊-⌈a⌉₊:ℕ):ℝ) ≤ h+1 := by
  have hle := Nat.ceil_mono (show a≤a+h by linarith)
  rw [Nat.cast_sub hle]
  by_cases hpos : 0≤a+h
  · have := Nat.ceil_lt_add_one hpos
    linarith only [this,Nat.le_ceil a]
  · have hz : ⌈a+h⌉₊ = 0 := Nat.eq_zero_of_le_zero (Nat.ceil_le.mpr (by push_cast; linarith))
    rw [hz,Nat.cast_zero]; linarith [show (0:ℝ)≤(⌈a⌉₊:ℝ) by positivity]

theorem fiber_divides {N q r n : ℕ} [Fact q.Prime] {T : Finset ℕ}
    (hn : n ∈ tripleFiber N q r T) : r*T.prod id ∣ n := by
  obtain ⟨hrow,hT⟩ := mem_filter.mp hn
  obtain ⟨_,hmark,_⟩ := mem_filter.mp hrow
  have hr := (mem_filter.mp hmark).1
  have hsub : T ⊆ n.primeFactors.erase r := fun p hp => (mem_filter.mp (hT hp)).1
  have hrT : r∉T := fun h => (mem_erase.mp (hsub h)).1 rfl
  have hdiv := prod_dvd_prod_of_subset (insert r T) n.primeFactors id
    (insert_subset hr (fun p hp => mem_of_mem_erase (hsub hp)))
  rw [prod_insert hrT] at hdiv
  exact hdiv.trans (Nat.prod_primeFactors_dvd n)

/-- Maps each marked complement to the progression index of its cofactor.
The reflected half-open endpoints are rounded in opposite membership tests. -/
private theorem index_survives {N q r n R : ℕ} [Fact q.Prime] {T : Finset ℕ}
    (hn : n ∈ tripleFiber N q r T) (hR : (R:ℝ)≤(N:ℝ)/2) (Z : ℝ) (hZ : Z≤aCut N r) :
    let d := r*T.prod id
    let m := n/d
    let s := m%q
    let j := m/q
    s ∈ fiberClasses N d q ∧
      j ∈ (Ico ⌈fiberStart N d s q⌉₊ ⌈fiberStart N d s q + fiberWidth N d q⌉₊).filter
        (fun j => ∀ p ∈ fiberPrimes N d s q R Z, (j:ZMod p) ∉ fiberRoots N d s q Z p) := by
  let d := r*T.prod id
  let m := n/d
  let s := m%q
  let j := m/q
  have hdvd : d∣n := fiber_divides hn
  obtain ⟨hrow,hT⟩ := mem_filter.mp hn
  obtain ⟨hpool,hmark,hrough⟩ := mem_filter.mp hrow
  obtain ⟨hnN,hprime,hw,hsq,ha⟩ := mem_filter.mp hpool
  have hn0 := hsq.ne_zero
  have hd0 : d≠0 := ne_zero_of_dvd_ne_zero hn0 hdvd
  have hd : 0<(d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd0
  have hq' : q.Prime := Fact.out
  have hq : 0<(q:ℝ) := by exact_mod_cast hq'.pos
  have he : d*m=n := Nat.mul_div_cancel' hdvd
  have hj : s+q*j=m := Nat.mod_add_div m q
  have hnr : n≤N := by have := mem_range.mp hnN; omega
  have hlow : windowLeft N < (N:ℝ)-n := by
    rw [←Nat.cast_sub hnr]; exact hw.1
  have hhigh : (N:ℝ)-n ≤ windowLeft N+windowLength N := by
    rw [←Nat.cast_sub hnr]; unfold windowLeft windowLength
    linarith only [hw.2]
  have hn_eq : (n:ℝ)=(d:ℝ)*((s:ℝ)+q*j) := by exact_mod_cast (by rw [hj,he] : n=d*(s+q*j))
  have hstart : fiberStart N d s q ≤ (j:ℝ) := by
    unfold fiberStart
    apply (div_le_iff₀ hq).mpr
    apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ hd).mpr
    linarith only [hhigh,hn_eq]
  have hend : (j:ℝ)<fiberStart N d s q+fiberWidth N d q := by
    have hid : fiberStart N d s q+fiberWidth N d q = (((N:ℝ)-windowLeft N)/d-s)/q := by
      unfold fiberStart fiberWidth; field_simp; ring
    rw [hid]
    apply (lt_div_iff₀ hq).mpr
    apply lt_sub_iff_add_lt.mpr
    apply (lt_div_iff₀ hd).mpr
    linarith only [hlow,hn_eq]
  have hclass : s ∈ fiberClasses N d q := by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq'.pos),?_⟩
    change ((d*(m%q):ℕ):ZMod q) ∈ _
    simpa only [Nat.cast_mul,ZMod.natCast_mod] using
      (show ((d*m:ℕ):ZMod q) ∈ allowed N q by rwa [he])
  refine ⟨hclass,mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.ceil_le.mpr hstart,Nat.lt_ceil.mpr hend⟩,?_⟩⟩
  intro p hp bad
  have hpr := (mem_filter.mp hp).2.1
  letI : NeZero p := ⟨hpr.ne_zero⟩
  have hpb : p≤R := by have := mem_range.mp (mem_filter.mp hp).1; omega
  change (j:ZMod p) ∈ fiberRoots N d s q Z p at bad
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
    have hpd : ¬p∣d := fun h =>
      (Nat.not_coprime_of_dvd_of_dvd hpr.one_lt h hm) (Nat.coprime_of_squarefree_mul (he.symm ▸ hsq))
    have hne : p≠r := fun e => hpd (e ▸ dvd_mul_right r (T.prod id))
    have hpn : p∣n := he ▸ dvd_mul_of_dvd_right hm d
    have hco : p ∈ cofactorPrimes n r := mem_erase.mpr ⟨hne,Nat.mem_primeFactors.mpr ⟨hpr,hpn,hn0⟩⟩
    exact (not_lt_of_ge (hZ.trans (hrough p hco))) hz

set_option maxHeartbeats 1200000 in
/-- Finite upper bound for the prime-and-rough marked fiber itself. There
is one endpoint unit per occupied residue class, for any shift. -/
theorem marked_fiber_upper (N q r R : ℕ) [Fact q.Prime] (T : Finset ℕ)
    (hR : 1≤R) (hsize : (R:ℝ)≤(N:ℝ)/2) (Z : ℝ) (hZ : Z≤aCut N r) :
    let d := r*T.prod id
    ((tripleFiber N q r T).card:ℝ) ≤
      ∑ s∈fiberClasses N d q, ((windowLength N/((d:ℝ)*q)+1)/fiberDen N d s q R Z +
        (R:ℝ)^2*(1+Real.log R)^4) := by
  let d := r*T.prod id
  let F := tripleFiber N q r T
  let residue := fun n : ℕ => (n/d)%q
  have hm : ∀ n∈F, residue n ∈ fiberClasses N d q := fun _ hn => (index_survives hn hsize Z hZ).1
  have hsum := card_eq_sum_card_fiberwise hm
  change (F.card:ℝ) ≤ _
  rw [hsum,Nat.cast_sum]
  apply sum_le_sum
  intro s hs
  let P := fiberPrimes N d s q R Z
  let C := fiberRoots N d s q Z
  let a := fiberStart N d s q
  let h := fiberWidth N d q
  let lo := ⌈a⌉₊
  let len := ⌈a+h⌉₊-lo
  have hh : 0≤h := by unfold h fiberWidth windowLength; positivity
  have hlen : lo+len = ⌈a+h⌉₊ := Nat.add_sub_of_le (Nat.ceil_mono (by linarith : a≤a+h))
  let J := (Ico lo (lo+len)).filter fun j => ∀ p∈P, (j:ZMod p) ∉ C p
  let f := fun n : ℕ => (n/d)/q
  have hmap : ∀ n∈F.filter (fun n => residue n=s), f n ∈ J := by
    intro n hn
    obtain ⟨hn,he⟩ := mem_filter.mp hn
    have hx := (index_survives hn hsize Z hZ).2
    change (f n) ∈ (Ico ⌈fiberStart N d (residue n) q⌉₊
      ⌈fiberStart N d (residue n) q+fiberWidth N d q⌉₊).filter
      (fun j => ∀ p ∈ fiberPrimes N d (residue n) q R Z, (j:ZMod p) ∉ fiberRoots N d (residue n) q Z p) at hx
    rw [he] at hx
    simpa only [J,hlen,lo,a,h,P,C] using hx
  have hinj : Set.InjOn f (F.filter (fun n => residue n=s) : Finset ℕ) := by
    intro n hn n' hn' eq
    have h₁ := (mem_filter.mp hn).2
    have h₂ := (mem_filter.mp hn').2
    have he : n/d=n'/d := by
      have ha := Nat.mod_add_div (n/d) q
      have hb := Nat.mod_add_div (n'/d) q
      change (n/d)/q=(n'/d)/q at eq
      change (n/d)%q=s at h₁
      change (n'/d)%q=s at h₂
      rw [h₁,eq] at ha
      rw [h₂] at hb
      exact ha.symm.trans hb
    calc n = d*(n/d) := (Nat.mul_div_cancel' (fiber_divides (mem_filter.mp hn).1)).symm
         _ = d*(n'/d) := by rw [he]
         _ = n' := Nat.mul_div_cancel' (fiber_divides (mem_filter.mp hn').1)
  have hc := (card_le_card_of_injOn f hmap hinj)
  have hu := residue_sifted_upper P C (fun p hp => (mem_filter.mp hp).2.1)
    (fun p hp => ⟨(mem_filter.mp hp).2.2.1,(mem_filter.mp hp).2.2.2.1⟩)
    (fun p hp => (mem_filter.mp hp).2.2.2.2) lo len R hR
  apply le_trans (by exact_mod_cast hc : _ ≤ (J.card:ℝ))
  apply hu.trans
  exact add_le_add (div_le_div_of_nonneg_right (ceil_width a h hh)
    (fiberDen_pos N d s q R Z hR).le) le_rfl

#print axioms marked_fiber_upper
end
end MidpointDebit
