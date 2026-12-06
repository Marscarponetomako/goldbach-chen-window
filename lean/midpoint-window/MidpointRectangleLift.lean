import MidpointRectangleEuler

/-! # Injecting the pre-sieved cofactor rectangles into the actual labelled sum
SPDX-License-Identifier: MIT
-/
namespace MidpointDebit
open Finset Filter
open scoped Classical Topology
noncomputable section

def labelMass (K X : ℕ) (st : Finset ℕ × Finset ℕ) : ℝ :=
  (∏ p∈st.1, firstLabel K X p)*(∏ p∈st.2, secondLabel K p)

private theorem label_nonneg {p : ℕ} (hp : p.Prime) (K X : ℕ) :
    0≤firstLabel K X p ∧ 0≤secondLabel K p := by
  by_cases h : p=2
  · simp [firstLabel,secondLabel,h]
  have h₂ : (2:ℝ)<p := by exact_mod_cast (show 2<p by have := hp.two_le; omega)
  have h₁ : 0<(p:ℝ)-1 := by linarith
  have h₂' : 0<(p:ℝ)-2 := by linarith
  unfold firstLabel secondLabel labelWeight
  split_ifs <;> constructor <;> positivity

private theorem cutoff_mem {p K : ℕ} : p∈cutoffPrimes K ↔ p.Prime ∧ p≤K := by
  simp [cutoffPrimes,and_comm]

private def smallPart (K : ℕ) (st : Finset ℕ × Finset ℕ) :=
  (st.1 ∩ cutoffPrimes K,st.2 ∩ cutoffPrimes K)

private def liftPair (A B : Finset ℕ) (st : ℕ×ℕ) :=
  (A ∪ st.1.primeFactors,B ∪ st.2.primeFactors)

private theorem lift_side {K X R n : ℕ} {A : Finset ℕ}
    (hA : A⊆cutoffPrimes K) (hK : K≤R) (hX : X≤R)
    (hn : n∈cleanBox (cutoffPrimes K) (A.prod id) X) (hs : Squarefree n) :
    Disjoint (cutoffPrimes K) n.primeFactors ∧ A∪n.primeFactors⊆cutoffPrimes R ∧
    (A∪n.primeFactors).prod id≤X ∧ (A∪n.primeFactors)∩cutoffPrimes K=A ∧
    ∀ p∈n.primeFactors, K<p ∧ p≤X := by
  obtain ⟨hI,hclean⟩ := mem_filter.mp hn
  obtain ⟨hn₀,hbound⟩ := mem_Icc.mp hI
  have ha : 0<A.prod id := prod_pos (fun p hp => (cutoff_mem.mp (hA hp)).1.pos)
  have hnx : n≤X := hbound.trans (Nat.div_le_self ..)
  have hh : Disjoint (cutoffPrimes K) n.primeFactors := disjoint_left.mpr (by
    intro p hp hn'
    exact hclean p hp (Nat.mem_primeFactors.mp hn').2.1)
  have hlarge {p : ℕ} (hp : p∈n.primeFactors) : K<p ∧ p≤X := by
    obtain ⟨hpr,hd,-⟩ := Nat.mem_primeFactors.mp hp
    refine ⟨?_,(Nat.le_of_dvd hn₀ hd).trans hnx⟩
    by_contra! hk
    exact disjoint_left.mp hh (cutoff_mem.mpr ⟨hpr,hk⟩) hp
  have hprod : n.primeFactors.prod id=n := Nat.prod_primeFactors_of_squarefree hs
  refine ⟨hh,union_subset (fun p hp => cutoff_mem.mpr ⟨(cutoff_mem.mp (hA hp)).1,
    (cutoff_mem.mp (hA hp)).2.trans hK⟩) (fun p hp => cutoff_mem.mpr
    ⟨(Nat.mem_primeFactors.mp hp).1,(hlarge hp).2.trans hX⟩),?_,?_,fun p hp=>hlarge hp⟩
  · rw [prod_union (hh.mono_left hA),hprod,Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le ha).mp hbound
  · ext p; simp only [mem_inter,mem_union]
    exact ⟨fun h=>h.1.elim id (fun hv=>(disjoint_left.mp hh h.2 hv).elim),
      fun hp=>⟨Or.inl hp,hA hp⟩⟩

def goodBox (K X Y : ℕ) (A B : Finset ℕ) :=
  ((cleanBox (cutoffPrimes K) (A.prod id) X) ×ˢ (cleanBox (cutoffPrimes K) (B.prod id) Y)).filter
    fun st => Squarefree st.1 ∧ Squarefree st.2 ∧ st.1.Coprime st.2

private theorem mass_nonneg {P : Finset ℕ} {st : Finset ℕ×Finset ℕ} {K X : ℕ}
    (hP : ∀ p∈P, p.Prime) (h₁ : st.1⊆P) (h₂ : st.2⊆P) : 0≤labelMass K X st :=
  mul_nonneg (prod_nonneg fun p hp=>(label_nonneg (hP p (h₁ hp)) K X).1)
    (prod_nonneg fun p hp=>(label_nonneg (hP p (h₂ hp)) K X).2)

theorem lift_small_labels {K X Y R : ℕ} (h₂ : 2≤K) (hk : K≤X) (hx : X≤R) (hy : Y≤R)
    {A B : Finset ℕ} (hA : A⊆cutoffPrimes K) (hB : B⊆cutoffPrimes K) (hab : Disjoint A B) :
    labelMass K X (A,B)*(∑ st∈goodBox K X Y A B, invNat st.1*invNat st.2) ≤
      ∑ st∈(labelledPairs (cutoffPrimes R) X Y).filter (fun st => smallPart K st=(A,B)), labelMass K X st := by
  let V := goodBox K X Y A B
  let F := (labelledPairs (cutoffPrimes R) X Y).filter (fun st => smallPart K st=(A,B))
  have data {st : ℕ×ℕ} (hst : st∈V) := mem_filter.mp hst
  have lift_data {st : ℕ×ℕ} (hst : st∈V) := And.intro
    (lift_side hA (hk.trans hx) hx (mem_product.mp (data hst).1).1 (data hst).2.1)
    (lift_side hB (hk.trans hx) hy (mem_product.mp (data hst).1).2 (data hst).2.2.1)
  have hmap : V.image (liftPair A B) ⊆ F := by
    intro w hw
    obtain ⟨st,hst,rfl⟩ := mem_image.mp hw
    obtain ⟨l,r⟩ := lift_data hst
    have hd := (data hst).2.2.2.disjoint_primeFactors
    have hd' : Disjoint (A∪st.1.primeFactors) (B∪st.2.primeFactors) :=
      disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hab,r.1.mono_left hA⟩,
        disjoint_union_right.mpr ⟨(l.1.mono_left hB).symm,hd⟩⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr l.2.1,
      mem_powerset.mpr r.2.1⟩,hd',l.2.2.1,r.2.2.1⟩,Prod.ext l.2.2.2.1 r.2.2.2.1⟩
  have inj : (V:Set (ℕ×ℕ)).InjOn (liftPair A B) := by
    intro v hv w hw he
    obtain ⟨lv,rv⟩ := lift_data hv
    obtain ⟨lw,rw'⟩ := lift_data hw
    have recover (S : Finset ℕ) {n m : ℕ} (hs : Squarefree n) (ht : Squarefree m)
        (hn : Disjoint S n.primeFactors) (hm : Disjoint S m.primeFactors)
        (he : S∪n.primeFactors = S∪m.primeFactors) : n=m := by
      have h : n.primeFactors=m.primeFactors := by
        ext p
        by_cases hp : p∈S
        · simp [disjoint_left.mp hn hp,disjoint_left.mp hm hp]
        · simpa [hp] using (Finset.ext_iff.mp he p)
      rw [←Nat.prod_primeFactors_of_squarefree hs,←Nat.prod_primeFactors_of_squarefree ht,h]
    exact Prod.ext (recover A (data hv).2.1 (data hw).2.1 (lv.1.mono_left hA) (lw.1.mono_left hA)
      (congrArg Prod.fst he)) (recover B (data hv).2.2.1 (data hw).2.2.1 (rv.1.mono_left hB)
      (rw'.1.mono_left hB) (congrArg Prod.snd he))
  have nonnegF {st : Finset ℕ×Finset ℕ} (hs : st∈F) : 0≤labelMass K X st := by
    obtain ⟨v,w⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp hs).1).1
    exact mass_nonneg (fun p hp=>(cutoff_mem.mp hp).1) (mem_powerset.mp v) (mem_powerset.mp w)
  have hsub := sum_le_sum_of_subset_of_nonneg (f:=labelMass K X) hmap (fun _ hs _ => nonnegF hs)
  rw [sum_image inj] at hsub
  apply le_trans ?_ hsub
  rw [mul_sum]
  apply sum_le_sum
  intro st hst
  obtain ⟨l,r⟩ := lift_data hst
  have hbnd (n : ℕ) (hs : Squarefree n) (f : ℕ→ℝ)
      (h : ∀ p∈n.primeFactors, 1/(p:ℝ)≤f p) : invNat n≤∏ p∈n.primeFactors, f p := by
    have hp : n.primeFactors.prod id=n := Nat.prod_primeFactors_of_squarefree hs
    have hr : (∏ p∈n.primeFactors,(p:ℝ))=(n:ℝ) := by
      simpa only [Nat.cast_prod] using congrArg (fun t : ℕ => (t:ℝ)) (Nat.prod_primeFactors_of_squarefree hs)
    have he : invNat n = ∏ p∈n.primeFactors, 1/(p:ℝ) := by simp [invNat,one_div,hr,prod_inv_distrib]
    rw [he]; exact prod_le_prod₀ (by intros; positivity) h
  have lo {p : ℕ} (hp : K<p) : 1/(p:ℝ)≤1/((p:ℝ)-1) := by
    have hh : (2:ℝ)<p := by exact_mod_cast (h₂.trans_lt hp)
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have hl := hbnd st.1 (data hst).2.1 (firstLabel K X) (by
    intro p hp
    obtain ⟨hk',hx'⟩ := l.2.2.2.2 p hp
    simpa [firstLabel,labelWeight,show p≠2 by omega,not_lt.mpr hx',not_le.mpr hk'] using lo hk')
  have hr := hbnd st.2 (data hst).2.2.1 (secondLabel K) (by
    intro p hp
    have hk' := (r.2.2.2.2 p hp).1
    simpa [secondLabel,labelWeight,show p≠2 by omega,not_le.mpr hk'] using lo hk')
  have hp : 0≤labelMass K X (A,B) := mass_nonneg (fun p hp=>(cutoff_mem.mp hp).1) hA hB
  have hx₀ : 0 ≤ invNat st.1 := by unfold invNat; positivity
  have hy₀ : 0 ≤ invNat st.2 := by unfold invNat; positivity
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hl hr hy₀ (hx₀.trans hl)) hp).trans_eq ?_
  simp only [labelMass,liftPair,prod_union (l.1.mono_left hA),prod_union (r.1.mono_left hB)]
  ring

def referenceMass (K X Y R : ℕ) : ℝ :=
  ∑ st∈labelledPairs (cutoffPrimes R) X Y, labelMass K X st

private def labels (K : ℕ) : Finset (Finset ℕ × Finset ℕ) :=
  let P := cutoffPrimes K
  (P.powerset ×ˢ P.powerset).filter (fun st=>Disjoint st.1 st.2)

private theorem mem_labels {K : ℕ} {st : Finset ℕ×Finset ℕ} :
    st∈labels K ↔ st.1⊆cutoffPrimes K ∧ st.2⊆cutoffPrimes K ∧ Disjoint st.1 st.2 := by
  simp [labels,and_assoc]

private def cleanMass (K X : ℕ) (S : Finset ℕ) := boxMass (cleanBox (cutoffPrimes K) (S.prod id) X)

theorem reference_finite_lower {K X Y R : ℕ} (h₂ : 2≤K) (hk : K≤X) (hx : X≤R) (hy : Y≤R) :
    (1-3/(K:ℝ))*(∑ st∈labels K,
      labelMass K K st*(cleanMass K X st.1*cleanMass K Y st.2)) ≤ referenceMass K X Y R := by
  let V := labelledPairs (cutoffPrimes R) X Y
  have hm (st : Finset ℕ×Finset ℕ) (h : st∈V) : smallPart K st ∈ labels K := by
    have hd := (mem_filter.mp h).2.1
    exact mem_labels.mpr ⟨inter_subset_right,inter_subset_right,
      hd.mono inter_subset_left inter_subset_left⟩
  unfold referenceMass
  rw [←sum_fiberwise_of_maps_to hm (labelMass K X),mul_sum]
  apply sum_le_sum
  intro st hst
  obtain ⟨hA,hB,hd⟩ := mem_labels.mp hst
  have hcut : labelMass K K st=labelMass K X st := by
    unfold labelMass
    congr 1
    apply prod_congr rfl
    intro p hp
    have h := (cutoff_mem.mp (hA hp)).2
    simp [firstLabel,not_lt.mpr h,not_lt.mpr (h.trans hk)]
  have hs : 0≤labelMass K X st := mass_nonneg (fun p hp=>(cutoff_mem.mp hp).1) hA hB
  have hpos (C : Finset ℕ) (hC : C⊆cutoffPrimes K) : 0<C.prod id :=
    prod_pos (fun p hp=>(cutoff_mem.mp (hC hp)).1.pos)
  have ht := clean_coprime_squarefree_lower K X Y _ _ (by omega) (hpos _ hA) (hpos _ hB)
  have hl := lift_small_labels h₂ hk hx hy hA hB hd
  rw [hcut,mul_left_comm]
  exact (mul_le_mul_of_nonneg_left ht hs).trans hl

private theorem sum_labels (P : Finset ℕ) (f g : ℕ→ℝ) :
    (∑ st∈(P.powerset ×ˢ P.powerset).filter (fun st=>Disjoint st.1 st.2),
      (∏ p∈st.1, f p)*(∏ p∈st.2, g p)) = smallLabelSum P f g := by
  rw [sum_filter,sum_product]
  apply sum_congr rfl
  intro A hA
  rw [mul_sum]
  change (∑ B∈P.powerset, if Disjoint A B then (∏ p∈A,f p)*(∏ p∈B,g p) else 0) = _
  rw [←sum_filter]
  suffices hh : P.powerset.filter (Disjoint A)=(P\A).powerset by rw [hh]
  ext B
  simp only [mem_filter,mem_powerset]
  constructor
  · rintro ⟨hB,hd⟩ p hp
    exact mem_sdiff.mpr ⟨hB hp,fun h=>disjoint_left.mp hd h hp⟩
  · intro hh
    exact ⟨fun p hp=>(mem_sdiff.mp (hh hp)).1,disjoint_left.mpr
      (by intro p ha hb; exact (mem_sdiff.mp (hh hb)).2 ha)⟩

private theorem normalized_limit (K : ℕ) :
    Tendsto (fun xy : ℕ×ℕ => (1-3/(K:ℝ))*(∑ st∈labels K,
      labelMass K K st*((cleanMass K xy.1 st.1/Real.log xy.1)*(cleanMass K xy.2 st.2/Real.log xy.2))))
      atTop (𝓝 ((1-3/(K:ℝ))*smallCoefficient K)) := by
  let P := cutoffPrimes K
  let v := ∏ p∈P, (1-1/(p:ℝ))
  have hf : Tendsto (fun xy : ℕ×ℕ => xy.1) atTop atTop := tendsto_atTop.mpr
    (fun b=>eventually_atTop.mpr ⟨(b,0),fun _ h=>h.1⟩)
  have hg : Tendsto (fun xy : ℕ×ℕ => xy.2) atTop atTop := tendsto_atTop.mpr
    (fun b=>eventually_atTop.mpr ⟨(0,b),fun _ h=>h.2⟩)
  have hh (S : Finset ℕ) (hs : S⊆P) : Tendsto (fun X : ℕ => cleanMass K X S/Real.log X) atTop (𝓝 v) :=
    cleanBox_density P (fun p h=>(cutoff_mem.mp h).1) _ (prod_pos (fun p h=>(cutoff_mem.mp (hs h)).1.pos))
  have heq : smallCoefficient K = ∑ st∈labels K, labelMass K K st*(v*v) := by
    rw [←sum_mul,show (∑ st∈labels K, labelMass K K st)=smallLabelSum P (firstLabel K K) (secondLabel K)
      from sum_labels P _ _]
    unfold smallCoefficient; dsimp [v,P]; ring
  rw [heq]
  apply Filter.Tendsto.const_mul
  apply tendsto_finsetSum
  intro st hst
  obtain ⟨ha,hb,-⟩ := mem_labels.mp hst
  exact (((hh _ ha).comp hf).mul ((hh _ hb).comp hg)).const_mul _

/-- Uniform sharp lower bound for the reference rectangle. First choose K;
the same threshold works for every pair of independently large sides. -/
theorem reference_rectangle_sharp {ε : ℝ} (hε : 0<ε) :
    ∃ K : ℕ, 4≤K ∧ ∃ T : ℕ, K≤T ∧ ∀ X Y R : ℕ, T≤X → T≤Y → X≤R → Y≤R →
      (1/(2*MidpointWindow.twinProduct)-ε)*(Real.log X*Real.log Y) ≤ referenceMass K X Y R := by
  let c := 1/(2*MidpointWindow.twinProduct)
  obtain ⟨K,hK,hc⟩ := ((eventually_ge_atTop (4:ℕ)).and
    ((tendsto_order.mp smallCoefficient_limit).1 (c-ε) (by dsimp [c]; linarith))).exists
  obtain ⟨t,ht⟩ := eventually_atTop.mp ((tendsto_order.mp (normalized_limit K)).1 (c-ε) hc)
  let T := max K (max t.1 t.2)
  refine ⟨K,hK,T,le_max_left ..,?_⟩
  intro X Y R hX hY hx hy
  have hkx : K≤X := (le_max_left ..).trans hX
  have hky : K≤Y := (le_max_left ..).trans hY
  have hx' : (0:ℝ)<Real.log X := Real.log_pos (by exact_mod_cast (show 1<X by omega))
  have hy' : (0:ℝ)<Real.log Y := Real.log_pos (by exact_mod_cast (show 1<Y by omega))
  have ht' := ht (X,Y) (show t≤(X,Y) from
    ⟨((le_max_left t.1 t.2).trans (le_max_right ..)).trans hX,
     ((le_max_right t.1 t.2).trans (le_max_right ..)).trans hY⟩)
  have hlow := reference_finite_lower (by omega : 2≤K) hkx hx hy
  apply le_trans ?_ hlow
  apply (le_div_iff₀ (mul_pos hx' hy')).mp
  refine ht'.le.trans_eq ?_
  dsimp only
  rw [show (1-3/(K:ℝ))*(∑ st∈labels K, labelMass K K st*(cleanMass K X st.1*cleanMass K Y st.2))/
      (Real.log X*Real.log Y)=(1-3/(K:ℝ))*((∑ st∈labels K, labelMass K K st*(cleanMass K X st.1*cleanMass K Y st.2))/
      (Real.log X*Real.log Y)) by ring, sum_div]
  congr 1
  apply sum_congr rfl
  intros
  ring

#print axioms reference_finite_lower
#print axioms reference_rectangle_sharp

#print axioms lift_small_labels
end
end MidpointDebit
