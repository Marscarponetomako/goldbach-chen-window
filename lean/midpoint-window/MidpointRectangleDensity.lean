import MidpointRectangleTail

/-! # Harmonic density after removing a fixed finite set of small primes
SPDX-License-Identifier: MIT
-/
namespace MidpointDebit
open Finset Filter
open scoped Topology Classical
noncomputable section

def cleanBox (P : Finset ℕ) (d X : ℕ) : Finset ℕ :=
  (Icc 1 (X/d)).filter fun n => ∀ r∈P, ¬r∣n

private theorem mem_clean {P : Finset ℕ} {n d X : ℕ} (hd : 0<d) :
    n∈cleanBox P d X ↔ 0<n ∧ n*d≤X ∧ ∀ r∈P, ¬r∣n := by
  simp only [cleanBox,mem_filter,mem_Icc,Nat.le_div_iff_mul_le hd]
  exact ⟨fun h=>⟨h.1.1,h.1.2,h.2⟩,fun h=>⟨⟨h.1,h.2.1⟩,h.2.2⟩⟩

theorem cleanBox_closed (P : Finset ℕ) (d X : ℕ) (hd : 0<d)
    (n : ℕ) (hn : n∈cleanBox P d X) (k : ℕ) (hk : k∣n) : n/k∈cleanBox P d X := by
  obtain ⟨hn₀,hX,hP⟩ := (mem_clean hd).mp hn
  have hk₀ : 0<k := Nat.pos_of_dvd_of_pos hk hn₀
  exact (mem_clean hd).mpr ⟨Nat.div_pos (Nat.le_of_dvd hn₀ hk) hk₀,
    (Nat.mul_le_mul_right d (Nat.div_le_self n k)).trans hX,
    fun r hr hv => hP r hr (hv.trans (Nat.div_dvd_of_dvd hk))⟩

theorem cleanBox_insert {P : Finset ℕ} {p d : ℕ} (hp : p.Prime) (hn : p∉P)
    (hP : ∀ r∈P, r.Prime) (hd : 0<d) (X : ℕ) :
    boxMass (cleanBox (insert p P) d X) =
      boxMass (cleanBox P d X) - (1/(p:ℝ))*boxMass (cleanBox P (d*p) X) := by
  let A := cleanBox P d X
  let C := cleanBox P (d*p) X
  have hdp := Nat.mul_pos hd hp.pos
  have hclean (m : ℕ) : (∀ r∈P, ¬r∣p*m) ↔ ∀ r∈P, ¬r∣m := by
    constructor
    · exact fun h r hr hv => h r hr (dvd_mul_of_dvd_right hv p)
    · intro h r hr hv
      exact ((hP r hr).dvd_mul.mp hv).elim
        (fun h' => hn ((Nat.prime_dvd_prime_iff_eq (hP r hr) hp).mp h' ▸ hr)) (h r hr)
  have himg : A.filter (p∣·) = C.image (p*·) := by
    ext n
    constructor
    · rintro hn'
      obtain ⟨hA,⟨m,rfl⟩⟩ := mem_filter.mp hn'
      obtain ⟨hm,hX,hc⟩ := (mem_clean hd).mp hA
      exact mem_image.mpr ⟨m,(mem_clean hdp).mpr ⟨Nat.pos_of_mul_pos_left hm,
        by simpa only [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using hX,(hclean m).mp hc⟩,rfl⟩
    · intro h
      obtain ⟨m,hm,rfl⟩ := mem_image.mp h
      obtain ⟨hm₀,hX,hc⟩ := (mem_clean hdp).mp hm
      exact mem_filter.mpr ⟨(mem_clean hd).mpr ⟨Nat.mul_pos hp.pos hm₀,
        by simpa only [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using hX,(hclean m).mpr hc⟩,dvd_mul_right ..⟩
  have hkeep : cleanBox (insert p P) d X = A.filter fun n => ¬p∣n := by
    ext n; simp [cleanBox,A,and_assoc,and_comm,and_left_comm]
  have removed : (∑ n∈A.filter (p∣·), invNat n) = (1/(p:ℝ))*boxMass C := by
    rw [himg,sum_image (fun x _ y _ he => Nat.eq_of_mul_eq_mul_left hp.pos he)]
    unfold boxMass
    rw [mul_sum]; exact sum_congr rfl (fun n _ => by unfold invNat; push_cast; ring)
  have hsum := sum_filter_add_sum_filter_not A (fun n=>p∣n) invNat
  rw [hkeep]
  unfold boxMass
  change _ = (∑ n∈A, invNat n) - (1/(p:ℝ))*boxMass C
  linarith only [removed,hsum]

/-- With any fixed rescaling d of the endpoint, the pre-sieved harmonic
sum has exactly the finite Euler density. -/
theorem cleanBox_density (P : Finset ℕ) (hP : ∀ p∈P, p.Prime) :
    ∀ d : ℕ, 0<d → Tendsto (fun X : ℕ => boxMass (cleanBox P d X)/Real.log X)
      atTop (𝓝 (∏ p∈P, (1-1/(p:ℝ)))) := by
  induction P using Finset.induction_on with
  | empty =>
    intro d hd
    have h := (harmonicRatio_limit ⟨d,hd⟩).comp tendsto_natCast_atTop_atTop
    simpa [harmonicRatio,Function.comp_def,boxMass,cleanBox,invNat,harmonic_eq_sum_Icc,
      Nat.floor_div_natCast] using h
  | @insert p P hn ih =>
    intro d hd
    have hp := hP p (mem_insert_self p P)
    have hh : ∀ r∈P, r.Prime := fun r h=>hP r (mem_insert_of_mem h)
    have h := (ih hh d hd).sub ((ih hh (d*p) (Nat.mul_pos hd hp.pos)).const_mul (1/(p:ℝ)))
    rw [prod_insert hn,sub_mul,one_mul]
    convert h using 1
    funext X
    rw [cleanBox_insert hp hn hh hd]
    ring

private theorem invsq_tail_Ioc (K H : ℕ) (hK : 0<K) (hH : K≤H) :
    (∑ n∈Ioc K H, 1/(n:ℝ)^2) ≤ 1/(K:ℝ)-1/(H:ℝ) := by
  induction H, hH using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    rw [show Ioc K (t+1)=insert (t+1) (Ioc K t) by ext n; simp; omega,
      sum_insert (by simp)]
    have h : (0:ℝ)<t := by exact_mod_cast hK.trans_le ht
    have hh : 1/((t:ℝ)+1)^2 ≤ 1/(t:ℝ)-1/((t:ℝ)+1) := by field_simp; nlinarith
    push_cast; linarith only [hh,ih]

/-- The loss from primes greater than K is at most 3/K for all finite
endpoints, including the case where one clean interval is empty. -/
theorem clean_coprime_squarefree_lower (K X Y a b : ℕ) (hK : 0<K) (ha : 0<a) (hb : 0<b) :
    let P := (range (K+1)).filter Nat.Prime
    let A := cleanBox P a X
    let B := cleanBox P b Y
    (1-3/(K:ℝ))*(boxMass A*boxMass B) ≤
      ∑ st∈(A ×ˢ B).filter (fun st => Squarefree st.1 ∧ Squarefree st.2 ∧ st.1.Coprime st.2),
        invNat st.1*invNat st.2 := by
  let P := (range (K+1)).filter Nat.Prime
  let A := cleanBox P a X
  let B := cleanBox P b Y
  let H := max K (max X Y)
  let E := (Ioc K H).filter Nat.Prime
  have htail := rectangle_tail_lower A B E (cleanBox_closed P a X ha) (cleanBox_closed P b Y hb)
    (fun p hp => (mem_filter.mp hp).2.pos)
  have hsum : (∑ p∈E, 1/(p:ℝ)^2) ≤ 1/(K:ℝ) := by
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros; positivity)).trans
      ((invsq_tail_Ioc K H hK (le_max_left ..)).trans ?_)
    have : (0:ℝ)≤1/(H:ℝ) := by positivity
    linarith
  have hprod : 0≤boxMass A*boxMass B := mul_nonneg
    (sum_nonneg (by intros; unfold invNat; positivity)) (sum_nonneg (by intros; unfold invNat; positivity))
  have hcoef := sub_le_sub_left (mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ)≤3)) 1
  rw [show (3:ℝ)*(1/(K:ℝ))=3/K by ring] at hcoef
  apply le_trans (mul_le_mul_of_nonneg_right hcoef hprod) (htail.trans ?_)
  apply sum_le_sum_of_subset_of_nonneg _ (by intros; unfold invNat; positivity)
  intro st hst
  obtain ⟨hAB,hg⟩ := mem_filter.mp hst
  obtain ⟨ham,hbm⟩ := mem_product.mp hAB
  obtain ⟨hx,hax,hc₁⟩ := (mem_clean ha).mp ham
  obtain ⟨hy,hby,hc₂⟩ := (mem_clean hb).mp hbm
  have h₁ : st.1≤H := (Nat.le_mul_of_pos_right _ ha).trans (hax.trans
    ((le_max_left X Y).trans (le_max_right K (max X Y))))
  have h₂ : st.2≤H := (Nat.le_mul_of_pos_right _ hb).trans (hby.trans
    ((le_max_right X Y).trans (le_max_right K (max X Y))))
  have loc {n p : ℕ} (hn : 0<n) (hu : n≤H) (hc : ∀ r∈P, ¬r∣n) (hp : p.Prime) (hv : p∣n) : p∈E := by
    have hlow : K<p := by
      by_contra! hh
      exact hc p (mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩) hv
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlow,(Nat.le_of_dvd hn hv).trans hu⟩,hp⟩
  refine mem_filter.mpr ⟨hAB,Nat.squarefree_iff_prime_squarefree.mpr ?_,
    Nat.squarefree_iff_prime_squarefree.mpr ?_,Nat.coprime_of_dvd ?_⟩
  · intro p hp hv
    exact (hg p (loc hx h₁ hc₁ hp ((dvd_mul_right p p).trans hv))).1 hv
  · intro p hp hv
    exact (hg p (loc hy h₂ hc₂ hp ((dvd_mul_right p p).trans hv))).2.1 hv
  · intro p hp hm hn
    exact (hg p (loc hx h₁ hc₁ hp hm)).2.2 ⟨hm,hn⟩

#print axioms clean_coprime_squarefree_lower

#print axioms cleanBox_density
#print axioms cleanBox_closed
end
end MidpointDebit
