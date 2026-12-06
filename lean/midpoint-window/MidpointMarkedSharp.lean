import MidpointRectangleLift
import MidpointMarkedFactors

/-! # The sharp upper bound for each actual marked triple in the midpoint window
SPDX-License-Identifier: MIT
-/
namespace MidpointDebit
open Filter Finset MidpointRows MidpointWindow
open scoped Topology Classical
noncomputable section

def markExponent (N r : ℕ) := (c-exponent N r)*u

private theorem mark_bounds {N r : ℕ} (hm : modified N r) :
    1/20 ≤ markExponent N r ∧ 1/20 ≤ rho N r-markExponent N r ∧ rho N r≤1 := by
  obtain ⟨hl,hu⟩ := hm
  unfold x₀ at hl; unfold c at hu
  unfold markExponent rho c u z theta
  constructor <;> first | linarith | constructor <;> linarith

/-- Shrinking the two exponents by a fixed factor absorbs the logarithmic
radius divisor and both integer roundings uniformly over the moving marks. -/
private theorem rectangle_sides (B t : ℝ) (ht : 0<t) (ht' : t<1) (T : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ r : ℕ, modified N r →
    ∃ X Y : ℕ, T≤X ∧ T≤Y ∧ X≤radius B N r ∧ Y≤radius B N r ∧
      X*Y≤radius B N r ∧ (X:ℝ)+1≤aCut N r ∧
      t*markExponent N r*Real.log N≤Real.log X ∧
      t*(rho N r-markExponent N r)*Real.log N≤Real.log Y := by
  let e := (1-t)/20
  have he : 0<e := by dsimp [e]; linarith
  have hlim := (isLittleO_log_rpow_rpow_atTop (B+5) he).comp_tendsto tendsto_natCast_atTop_atTop
  have hpow := ((tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 3
  have hside := ((tendsto_rpow_atTop (by positivity : 0<t*(1/20:ℝ))).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (T:ℝ)
  filter_upwards [hlim.def (by norm_num : (0:ℝ)<1/4),hpow,hside,eventually_ge_atTop (2:ℕ)]
    with N hlog hbase hside hN
  intro r hm
  let a := markExponent N r
  let b := rho N r-a
  let L := Real.log N
  obtain ⟨ha,hb,hρ⟩ := mark_bounds hm
  change 1/20≤a at ha
  change 1/20≤b at hb
  have h₁ : (1:ℝ)<N := by exact_mod_cast hN
  have h₀ : (0:ℝ)<N := by linarith
  have hL : 0<L := Real.log_pos h₁
  have hden : 0<L^(B+5) := Real.rpow_pos_of_pos hL _
  change ‖L^(B+5)‖ ≤ 1/4*‖(N:ℝ)^e‖ at hlog
  rw [Real.norm_of_nonneg hden.le,Real.norm_of_nonneg (Real.rpow_nonneg h₀.le _)] at hlog
  change 3≤(N:ℝ)^e at hbase
  change (T:ℝ)≤(N:ℝ)^(t*(1/20:ℝ)) at hside
  let A := (N:ℝ)^(t*a)
  let C := (N:ℝ)^(t*b)
  have hA : 1≤A := Real.one_le_rpow h₁.le (mul_nonneg ht.le (by linarith))
  have hC : 1≤C := Real.one_le_rpow h₁.le (mul_nonneg ht.le (by linarith))
  let X := ⌈A⌉₊
  let Y := ⌈C⌉₊
  have hcA : A≤(X:ℝ) := Nat.le_ceil _
  have hcC : C≤(Y:ℝ) := Nat.le_ceil _
  have hcx : (X:ℝ)<A+1 := Nat.ceil_lt_add_one (by linarith)
  have hcy : (Y:ℝ)<C+1 := Nat.ceil_lt_add_one (by linarith)
  have hdif : 3≤(N:ℝ)^((1-t)*a) := hbase.trans (Real.rpow_le_rpow_of_exponent_le h₁.le
    (by dsimp [e]; nlinarith [mul_nonneg (sub_nonneg.mpr ht'.le) (sub_nonneg.mpr ha)]))
  have hroom : 4*L^(B+5)≤(N:ℝ)^((1-t)*rho N r) := by
    refine (show 4*L^(B+5)≤(N:ℝ)^e by linarith only [hlog]).trans
      (Real.rpow_le_rpow_of_exponent_le h₁.le ?_)
    have hρ' : 1/20≤rho N r := by dsimp [b] at hb; linarith
    dsimp [e]; nlinarith [mul_nonneg (sub_nonneg.mpr ht'.le) (sub_nonneg.mpr hρ')]
  have hx : (X:ℝ)≤2*A := by linarith
  have hy : (Y:ℝ)≤2*C := by linarith
  have hxy : X*Y≤radius B N r := by
    apply Nat.le_floor
    rw [Nat.cast_mul]
    apply (le_div_iff₀ hden).mpr
    calc
      _ ≤ (2*A*(2*C))*L^(B+5) := mul_le_mul_of_nonneg_right
        (mul_le_mul hx hy (by positivity) (by linarith)) hden.le
      _ = (A*C)*(4*L^(B+5)) := by ring
      _ ≤ (A*C)*(N:ℝ)^((1-t)*rho N r) :=
        mul_le_mul_of_nonneg_left hroom (mul_nonneg (by linarith) (by linarith))
      _ = _ := by dsimp [A,C,b]; rw [←Real.rpow_add h₀,←Real.rpow_add h₀]; congr 1; ring
  have Xpos : 0<X := by exact_mod_cast (lt_of_lt_of_le (by linarith : 0<A) hcA)
  have Ypos : 0<Y := by exact_mod_cast (lt_of_lt_of_le (by linarith : 0<C) hcC)
  refine ⟨X,Y,?_,?_,(Nat.le_mul_of_pos_right X Ypos).trans hxy,
    (Nat.le_mul_of_pos_left Y Xpos).trans hxy,hxy,?_,?_,?_⟩
  · exact_mod_cast (hside.trans ((Real.rpow_le_rpow_of_exponent_le h₁.le
      (mul_le_mul_of_nonneg_left ha ht.le)).trans hcA))
  · exact_mod_cast (hside.trans ((Real.rpow_le_rpow_of_exponent_le h₁.le
      (mul_le_mul_of_nonneg_left hb ht.le)).trans hcC))
  · change (X:ℝ)+1≤(N:ℝ)^a
    calc
      _ ≤ A*3 := by linarith
      _ ≤ A*(N:ℝ)^((1-t)*a) := mul_le_mul_of_nonneg_left hdif (by linarith)
      _ = _ := by dsimp [A]; rw [←Real.rpow_add h₀]; congr 1; ring
  · simpa only [A,Real.log_rpow h₀] using Real.log_le_log (by linarith : 0<A) hcA
  · simpa only [C,Real.log_rpow h₀] using Real.log_le_log (by linarith : 0<C) hcC

private theorem four_mark_eventually {t : ℝ} (ht : t<1) :
    ∀ᶠ N : ℕ in atTop, ∀ r : ℕ, r.Prime → modified N r →
      ∀ S∈(markRange N r).powersetCard 3, t≤markRetention (r*S.prod id) := by
  have hpow : Tendsto (fun N : ℕ => (N:ℝ)^(c/2*u)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num [c,u] : 0<c/2*u)).comp tendsto_natCast_atTop_atTop
  have hadd : Tendsto (fun N : ℕ => (N:ℝ)^(c/2*u)-1) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1:ℝ) hpow
  have hinv := hadd.const_div_atTop (1:ℝ)
  have hlim := ((tendsto_const_nhds (x:=(1:ℝ))).sub hinv).pow 4
  rw [sub_zero,one_pow] at hlim
  filter_upwards [four_mark_retention,(tendsto_order.mp hlim).1 t ht] with N h₁ h₂
  exact fun r hr hm S hS => h₂.le.trans (h₁ r hr hm S hS)

/-- The marked-triple lemma of §4 with its paper coefficient. The threshold
for N is uniform in q, the outer prime and every unordered triple. -/
theorem marked_fiber_sharp {B ε : ℝ} (hB : 0≤B) (hε : 0<ε) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ (q : ℕ) [Fact q.Prime], eligible B N q →
      ∀ r : ℕ, r.Prime → modified N r → ∀ S∈(markRange N r).powersetCard 3,
      let a := markExponent N r
      let d := r*S.prod id
      ((tripleFiber N q r S).card:ℝ) ≤ (1+ε)*(bq N q*U N/
        ((d:ℝ)*a*(rho N r-a))) := by
  let κ := 2*twinProduct
  have hκ : 0<κ := MidpointSeed.singular_constant_pos
  let s := 1+ε/2
  have hs : 1<s := by dsimp [s]; linarith
  have hs₀ : 0<s := by linarith
  let t := Real.sqrt (Real.sqrt (1/s))
  have ht : 0<t := by dsimp [t]; positivity
  have ht4 : t^4=1/s := by
    rw [show t^4=(t^2)^2 by ring,show t^2=Real.sqrt (1/s) from Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity)]
  have ht' : t<1 := by
    by_contra! hh
    have := one_le_pow₀ (n:=4) hh
    rw [ht4] at this
    exact (not_le_of_gt ((div_lt_one hs₀).mpr hs)) this
  have hs' : s=1/t^4 := by rw [ht4]; simp
  obtain ⟨K,hK,T,hT,hrect⟩ := reference_rectangle_sharp (show 0<(1-t)/κ by positivity)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (4/(ε*κ))
  filter_upwards [marked_fiber_from_rectangle hB,rectangle_sides B t ht ht' T,
    four_mark_eventually ht',hlog,eventually_ge_atTop (2:ℕ)] with N hf hgeom hdmark hlog hN
  intro hev q inst he r hr hm S hS
  let a := markExponent N r
  let b := rho N r-a
  let d := r*S.prod id
  let L := Real.log N
  let H := windowLength N
  let σ := singularSeries N
  let J := markRetention N
  let V := (bq N q*H)/(d:ℝ)*(σ/(L^2*(a*b)))
  have hL : 0<L := Real.log_pos (by exact_mod_cast hN : (1:ℝ)<N)
  have hσ : κ≤σ := singular_series_lower N
  have hσ₀ : 0<σ := hκ.trans_le hσ
  have hJ : J=κ/σ := (eq_div_iff hσ₀.ne').mpr (by rw [mul_comm]; exact singular_mul_retention N)
  have hJpos : 0<J := hJ ▸ div_pos hκ hσ₀
  have hdc : (0:ℝ)<d := by exact_mod_cast Nat.mul_pos hr.pos (prod_pos (fun p hp =>
    (mem_filter.mp ((mem_powersetCard.mp hS).1 hp)).2.1.pos))
  obtain ⟨h₁,h₂,hρ⟩ := mark_bounds hm
  change 1/20≤a at h₁
  change 1/20≤b at h₂
  have ha : 0<a := by linarith
  have hb : 0<b := by linarith
  have hab : a*b≤1 := by
    have heq : a+b=rho N r := by dsimp [b]; ring
    exact (mul_le_mul (by linarith : a≤1) (by linarith : b≤1) hb.le zero_le_one).trans_eq (one_mul 1)
  have hq : (2:ℝ)<q := by exact_mod_cast (show 2<q by have := he.1; omega)
  have hqc : (0:ℝ)<q := by linarith
  have hqsub : (q:ℝ)-2≠0 := by linarith
  have hbq : 0≤bq N q := div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hH : 0≤H := by dsimp [H,windowLength]; positivity
  have hbase : 0≤bq N q*H/(d:ℝ) := div_nonneg (mul_nonneg hbq hH) hdc.le
  obtain ⟨X,Y,hX,hY,hXR,hYR,hXY,hcut,hlogX,hlogY⟩ := hgeom r hm
  let M := t^3*(a*b)*L^2/κ
  have hM : 0<M := by dsimp [M]; positivity
  have hcoeff : 1/(2*twinProduct)-(1-t)/κ=t/κ := by change 1/κ-(1-t)/κ=t/κ; ring
  have hrec := hrect X Y (radius B N r) hX hY hXR hYR
  rw [hcoeff] at hrec
  have hMrect : M≤referenceMass K X Y (radius B N r) := by
    refine le_trans ?_ hrec
    change t^3*(a*b)*L^2/κ ≤ _
    calc
      _ = (t/κ)*((t*a*L)*(t*b*L)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul hlogX hlogY (by positivity : 0≤t*b*L)
        ((by positivity : 0≤t*a*L).trans hlogX)) (div_nonneg ht.le hκ.le)
  have hu := hf hev q he r hr hm S hS K X Y (hT.trans hX) hXY hcut M hM hMrect
  have hdJ : t≤markRetention d := hdmark r hr hm S hS
  have hmain : bq N q*H/((d:ℝ)*J*markRetention d*M) ≤ s*V := by
    calc
      _ ≤ bq N q*H/((d:ℝ)*J*t*M) := div_le_div_of_nonneg_left (mul_nonneg hbq hH)
        (by positivity) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdJ (by positivity)) hM.le)
      _ = _ := by rw [hJ,hs']; dsimp [M,V]; field_simp
  have hlog' : 4≤L*(ε*κ) := (div_le_iff₀ (mul_pos hε hκ)).mp hlog
  have hbig : (2:ℝ)≤(ε/2)*(σ*L) := by
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hσ hL.le) (div_nonneg hε.le (by norm_num : (0:ℝ)≤2))
    linarith only [h,hlog']
  have herr : 2/L^3≤(ε/2)*(σ/(L^2*(a*b))) := by
    calc
      _ ≤ (((ε/2)*(σ*L))/(a*b))/L^3 := by
        apply div_le_div_of_nonneg_right _ (pow_nonneg hL.le 3)
        apply (le_div_iff₀ (mul_pos ha hb)).mpr
        linarith only [hab,hbig]
      _ = _ := by field_simp
  have hallowed : ((allowed N q).card:ℝ)=bq N q*((q:ℝ)-2) := by
    exact (div_mul_cancel₀ _ hqsub).symm
  have hcq : ((allowed N q).card:ℝ)/q≤bq N q := by
    apply (div_le_iff₀ hqc).mpr
    rw [hallowed]; exact mul_le_mul_of_nonneg_left (by linarith) hbq
  have hrem : ((allowed N q).card:ℝ)*H/((d:ℝ)*q)*(2/L^3) ≤ (ε/2)*V := by
    calc
      _ = ((((allowed N q).card:ℝ)/q)*(H/(d:ℝ)))*(2/L^3) := by ring
      _ ≤ (bq N q*(H/(d:ℝ)))*((ε/2)*(σ/(L^2*(a*b)))) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hcq (div_nonneg hH hdc.le)) herr (by positivity)
          (mul_nonneg hbq (div_nonneg hH hdc.le))
      _ = _ := by dsimp [V]; ring
  apply hu.trans ((add_le_add hmain hrem).trans_eq ?_)
  change s*V+ε/2*V=(1+ε)*(bq N q*U N/((d:ℝ)*a*b))
  dsimp [s,V,σ,L,H,windowLength,U]
  ring

/-- Summed cubic cost in a modified row with its unordered-triple factor.
The harmonic-error constant is uniform in the auxiliary prime and marks. -/
theorem marked_row_cubic_upper {B ε : ℝ} (hB : 0≤B) (hε : 0<ε) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∀ (q : ℕ) [Fact q.Prime], eligible B N q → ∀ r : ℕ, r.Prime → modified N r →
    let a := markExponent N r
    (∑ n∈rowBase N q r, ((auxiliary N n r).card.choose 3:ℝ)) ≤
      ((1+ε)*(bq N q*U N/((r:ℝ)*a*(rho N r-a))))*
        ((Real.log (z/u)+K/Real.log N)^3/6) := by
  obtain ⟨K,hK,h⟩ := triple_cost_of_marked_count
  refine ⟨K,hK,?_⟩
  filter_upwards [h,marked_fiber_sharp hB hε,eventually_ge_atTop (2:ℕ)] with N hsum hcount hN
  intro hev q inst he r hr hm
  let a := markExponent N r
  let b := rho N r-a
  let J := (1+ε)*(bq N q*U N/((r:ℝ)*a*b))
  have hq : (2:ℝ)<q := by exact_mod_cast (show 2<q by have := he.1; omega)
  have hbq : 0≤bq N q := div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hU := U_pos (N:=N) hN
  obtain ⟨h₁,h₂,-⟩ := mark_bounds hm
  change 1/20≤a at h₁
  change 1/20≤b at h₂
  have ha : 0≤a := by linarith
  have hb : 0≤b := by linarith
  apply hsum q r hm J (by dsimp [J]; positivity)
  intro S hS
  refine (hcount hev q he r hr hm S hS).trans_eq ?_
  change (1+ε)*(bq N q*U N/((↑(r*S.prod id):ℝ)*a*b))=J*_
  rw [Nat.cast_mul,Nat.cast_prod]
  simp only [J,id_eq,one_div,prod_inv_distrib]
  ring

#print axioms marked_row_cubic_upper

#print axioms marked_fiber_sharp


end
end MidpointDebit
