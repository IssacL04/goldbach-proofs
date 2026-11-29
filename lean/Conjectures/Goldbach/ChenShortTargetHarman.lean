import Conjectures.Goldbach.ChenShortTargetWindow
import Conjectures.Goldbach.ChenShortTargetDispersion
import Batteries.Tactic.OpenPrivate

/-!
# Localized Selberg weights for the Chen short-target window

The left summand belongs to the genuine Chen set. The right summand is tested by
the product of the first and second von Mangoldt weights with a correction for
prime squares. Its divisor expansion uses six terms. The bounds below control
joint periods through `v^71` at scale `v^96`, and give a complementary-divisor
identity for the longer periods. The exact prime and semiprime weight in the
second half has two divisor coefficients of height one. Its high-period energy is
controlled for all left divisors through `v^36` and factorable right divisors
through `v^41`.
-/

namespace Conjectures.Goldbach.ChenWindow

open Finset Filter ErdosStraus.BrunHooley GoldbachRoughFifth
open scoped BigOperators Classical
open private harmonic_real_nonneg wheel_upper_indicator wheel_unit_iff from Conjectures.Goldbach.ChenShortTargetWindow


private theorem chen_power_square_tail {z N : ℕ} (S : Finset ℕ) (f : ℕ→ℕ)
    (hz : 4≤z) (hle : ∀p∈S,f p≤N) (hrough : ∀p∈S,z<(f p).minFac)
    (hinj : Set.InjOn f (S : Set ℕ)) :
    (S.filter (fun p => ¬Squarefree (f p))).card≤N/z := by
  classical
  apply le_trans _ (largeSquares_card N z (by omega))
  apply card_le_card_of_injOn f
  · intro p hp
    obtain ⟨hp,hs⟩ := mem_filter.mp hp
    have h₁ := hle p hp
    have h₂ := hrough p hp
    have h₃ : 0<f p := by
      by_contra! he
      have he' : f p=0 := by omega
      simp only [he',Nat.minFac_zero] at h₂
      omega
    rw [Nat.squarefree_iff_prime_squarefree] at hs
    push_neg at hs
    obtain ⟨q,hq,hd⟩ := hs
    have hd' : q∣f p := dvd_trans (dvd_mul_right q q) hd
    have hq₁ := (Nat.minFac_le_of_dvd hq.two_le hd')
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h₃,h₁⟩,q,mem_Icc.mpr ⟨by omega,(Nat.le_of_dvd h₃ hd').trans h₁⟩,
      by simpa only [pow_two] using hd⟩
  · exact hinj.mono (filter_subset _ _)

theorem chen_power_squarefree_reflections (S : Finset ℕ) {z x n : ℕ}
    (hz : 4≤z) (hpx : ∀p∈S,p≤x) (hxn : x≤n) (hn : n≤2*x)
    (hrough : ∀p∈S,z<(n-p).minFac ∧ z<(n-p+2).minFac) :
    S.card≤(S.filter (fun p => Squarefree (n-p) ∧ Squarefree (n-p+2))).card+2*((2*x+2)/z) := by
  classical
  let G := S.filter (fun p => Squarefree (n-p) ∧ Squarefree (n-p+2))
  let B₁ := S.filter (fun p => ¬Squarefree (n-p))
  let B₂ := S.filter (fun p => ¬Squarefree (n-p+2))
  have h₁ : B₁.card≤(2*x+2)/z := chen_power_square_tail S (fun p => n-p) hz (by intros; omega)
    (fun p hp => (hrough p hp).1) (by
      intro a ha b hb hab; have := hpx a ha; have := hpx b hb; dsimp only at hab; omega)
  have h₂ : B₂.card≤(2*x+2)/z := chen_power_square_tail S (fun p => n-p+2) hz (by intros; omega)
    (fun p hp => (hrough p hp).2) (by
      intro a ha b hb hab; have := hpx a ha; have := hpx b hb; dsimp only at hab; omega)
  have hcov : S⊆G∪(B₁∪B₂) := by
    intro p hp
    by_cases h₁ : Squarefree (n-p)
    · by_cases h₂ : Squarefree (n-p+2)
      · exact mem_union_left _ (mem_filter.mpr ⟨hp,h₁,h₂⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hp,h₂⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hp,h₁⟩))
  have h := (card_le_card hcov).trans (card_union_le _ _)
  have h' := card_union_le B₁ B₂
  change S.card≤G.card+_; omega

private theorem chen_power_square_absorption {D : ℕ} (hD : 0<D) {c : ℝ} (hc : 0<c) :
    ∀ᶠ x : ℕ in atTop,∀ z : ℕ,4≤z → x<(z+1)^D →
    (2*((2*x+2)/z):ℕ) ≤ (c/2)*((x:ℝ)/(Real.log (x:ℝ))^4) := by
  let L := fun x : ℕ => Real.log (x:ℝ)
  have hd : 0<(D:ℝ) := by exact_mod_cast hD
  have hl := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1
  have h := ((isLittleO_log_rpow_rpow_atTop 4 (by positivity : (0:ℝ)<(D:ℝ)⁻¹)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))).bound (show 0<c/32 by positivity)
  filter_upwards [h,hl,eventually_ge_atTop (2:ℕ)] with x h hl hx
  intro z hz hpow
  have hz' : (0:ℝ)<z := by exact_mod_cast (show 0<z by omega)
  have hx' : (0:ℝ)<x := by exact_mod_cast (show 0<x by omega)
  have hp : (x:ℝ)^(D:ℝ)⁻¹<((z+1:ℕ):ℝ) := by
    apply (Real.rpow_inv_lt_iff_of_pos hx'.le (Nat.cast_nonneg _) hd).mpr
    rw [Real.rpow_natCast]; exact_mod_cast hpow
  have hL : 0<L x := zero_lt_one.trans_le hl
  change ‖L x^(4:ℝ)‖≤c/32*‖(x:ℝ)^(D:ℝ)⁻¹‖ at h
  rw [show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)] at h
  have h4 : (L x)^4≤c/16*(z:ℝ) := by
    have hz2 : ((z+1:ℕ):ℝ)≤2*z := by exact_mod_cast (show z+1≤2*z by omega)
    exact h.trans ((mul_le_mul_of_nonneg_left (hp.le.trans hz2) (by positivity)).trans_eq (by ring))
  have hpay : 6/(z:ℝ)≤(c/2)/(L x)^4 := by
    apply (div_le_div_iff₀ hz' (pow_pos hL _)).mpr
    linarith only [h4,mul_nonneg hc.le hz'.le]
  have hdiv := (Nat.cast_div_le (m:=2*x+2) (n:=z) (α:=ℝ))
  push_cast at hdiv ⊢
  have hx'' : 2*(x:ℝ)+2≤3*x := by exact_mod_cast (show 2*x+2≤3*x by omega)
  calc _ ≤ 2*((2*(x:ℝ)+2)/(z:ℝ)) := mul_le_mul_of_nonneg_left hdiv (by norm_num)
       _ ≤ 2*((3*x)/(z:ℝ)) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hx'' hz'.le) (by norm_num)
       _ = (x:ℝ)*(6/(z:ℝ)) := by ring
       _ ≤ (x:ℝ)*((c/2)/(L x)^4) := mul_le_mul_of_nonneg_left hpay hx'.le
       _ = _ := by dsimp only [L]; ring

-- On an exceptional target the positive part of the Selberg minorant requires a large square.

open private secondMangoldt second_bounds second_detects mem_roughChenPrimes from Conjectures.Goldbach.ChenShortTargetWindow

def chenSmallSquareFactors (Y m : ℕ) := (Nat.primesLE Y).filter (fun p => p^2∣m)

noncomputable def chenMangoldtProduct (N q : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt q*secondMangoldt (q+2)/(Real.log (N:ℝ))^3

noncomputable def chenHarmanMinorant (N Y q : ℕ) : ℝ :=
  chenMangoldtProduct N q*(1-(chenSmallSquareFactors Y q).card-(chenSmallSquareFactors Y (q+2)).card)

private theorem chen_mangoldt_product_bounds {N q : ℕ} (h : q+2≤N) :
    0≤chenMangoldtProduct N q ∧ chenMangoldtProduct N q≤1 := by
  have hL : 0<Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  obtain ⟨hsec,hsec'⟩ := second_bounds (m:=q+2) (by omega)
  dsimp only [chenMangoldtProduct]
  refine ⟨div_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg hsec) (pow_pos hL _).le,
    (div_le_one (pow_pos hL _)).mpr ?_⟩
  by_cases hq : q=0
  · simp only [hq,ArithmeticFunction.map_zero,zero_mul]; positivity
  have hlq : Real.log (q:ℝ)≤Real.log (N:ℝ) := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hq) (by exact_mod_cast (show q≤N by omega))
  have hlt := Real.log_le_log (by positivity : (0:ℝ)<(q+2:ℕ)) (by exact_mod_cast h : ((q+2:ℕ):ℝ)≤N)
  exact (mul_le_mul (ArithmeticFunction.vonMangoldt_le_log.trans hlq)
    (hsec'.trans (pow_le_pow_left₀ (Real.log_natCast_nonneg _) hlt 2)) hsec hL.le).trans_eq (by ring)

private theorem chen_small_square_or_tail {N Y q : ℕ} (hq : 0<q) (hN : q≤N) (hs : ¬Squarefree q) :
    (chenSmallSquareFactors Y q).Nonempty ∨ q∈largeSquares N Y := by
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨p,hp,hd⟩ := hs
  have hd' : p^2∣q := by simpa only [pow_two] using hd
  by_cases hY : p≤Y
  · exact Or.inl ⟨p,mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hY,hp⟩,hd'⟩⟩
  · have hpq := Nat.le_of_dvd hq ((dvd_mul_right p p).trans hd)
    exact Or.inr (mem_filter.mpr ⟨mem_Icc.mpr ⟨hq,hN⟩,p,mem_Icc.mpr ⟨by omega,hpq.trans hN⟩,hd'⟩)

private theorem chen_harman_minorant_off {N Y q : ℕ} (hN : q+2≤N) (hq : ¬chen q) :
    chenHarmanMinorant N Y q ≤ (if q∈largeSquares N Y then 1 else 0)+(if q+2∈largeSquares N Y then 1 else 0) := by
  have ⟨hp,hp'⟩ := chen_mangoldt_product_bounds hN
  let c₁ : ℝ := (chenSmallSquareFactors Y q).card
  let c₂ : ℝ := (chenSmallSquareFactors Y (q+2)).card
  have hc₁ : 0≤c₁ := Nat.cast_nonneg _
  have hc₂ : 0≤c₂ := Nat.cast_nonneg _
  have hle : chenHarmanMinorant N Y q≤1 :=
    (mul_le_of_le_one_right hp (by change 1-c₁-c₂≤1; linarith)).trans hp'
  by_cases ht₁ : q∈largeSquares N Y
  · split_ifs <;> linarith
  by_cases ht₂ : q+2∈largeSquares N Y
  · split_ifs <;> linarith
  rw [ite_eq_right ht₁,ite_eq_right ht₂,add_zero]
  change chenMangoldtProduct N q*(1-c₁-c₂)≤0
  by_cases hs₁ : (chenSmallSquareFactors Y q).Nonempty
  · have h : 1≤c₁ := by dsimp only [c₁]; exact_mod_cast (show 1≤(chenSmallSquareFactors Y q).card from card_pos.mpr hs₁)
    exact mul_nonpos_of_nonneg_of_nonpos hp (by linarith)
  by_cases hs₂ : (chenSmallSquareFactors Y (q+2)).Nonempty
  · have h : 1≤c₂ := by dsimp only [c₂]; exact_mod_cast (show 1≤(chenSmallSquareFactors Y (q+2)).card from card_pos.mpr hs₂)
    exact mul_nonpos_of_nonneg_of_nonpos hp (by linarith)
  have hzero : chenMangoldtProduct N q=0 := by
    by_cases hq₀ : q=0
    · simp [chenMangoldtProduct,hq₀]
    have hsq₁ : Squarefree q := by
      by_contra h; exact ht₁ ((chen_small_square_or_tail (Nat.pos_of_ne_zero hq₀) (by omega : q≤N) h).resolve_left hs₁)
    have hsq₂ : Squarefree (q+2) := by
      by_contra h; exact ht₂ ((chen_small_square_or_tail (by omega) hN h).resolve_left hs₂)
    by_cases hΛ : ArithmeticFunction.vonMangoldt q=0
    · simp [chenMangoldtProduct,hΛ]
    have hprime := Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hsq₁,ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ⟩
    have hsec : secondMangoldt (q+2)=0 := le_antisymm
      (le_of_not_gt (fun h=>hq ⟨hprime,second_detects hsq₂ h⟩)) (second_bounds (m:=q+2) (by omega)).1
    simp [chenMangoldtProduct,hsec]
  rw [hzero,zero_mul]

theorem chen_harman_exception_budget {X H n x Y : ℕ} (hn : n∈exceptions X H)
    (hxn : x≤n) (hnx : n≤2*x) (hY : 0<Y) :
    (∑ p∈roughChenPrimes x,chenHarmanMinorant (2*x+2) Y (n-p))≤2*(((2*x+2)/Y:ℕ):ℝ) := by
  classical
  let S := roughChenPrimes x
  let T := largeSquares (2*x+2) Y
  have hpall (p : ℕ) (hp : p∈S) : p≤x ∧ chen p := ⟨(mem_Ioc.mp (mem_roughChenPrimes.mp hp).1).2,(mem_roughChenPrimes.mp hp).2.2.1⟩
  have hrow (p : ℕ) (hp : p∈S) := chen_harman_minorant_off (N:=2*x+2) (Y:=Y) (q:=n-p) (by omega)
    (fun h=> (mem_filter.mp hn).2.2 ⟨p,n-p,(hpall p hp).2,h,by have := (hpall p hp).1; omega⟩)
  have hslice (a : ℕ) : ((S.filter (fun p=>n-p+a∈T)).card:ℝ)≤(((2*x+2)/Y:ℕ):ℝ) := by
    apply Nat.cast_le.mpr
    apply le_trans _ (largeSquares_card _ _ hY)
    apply card_le_card_of_injOn (fun p=>n-p+a)
    · exact fun p h=>(mem_filter.mp h).2
    · intro p h q h' he
      have hp := (hpall p (mem_filter.mp h).1).1; have hq := (hpall q (mem_filter.mp h').1).1
      dsimp only at he; omega
  have hmain := sum_le_sum hrow
  rw [sum_add_distrib] at hmain
  have hs₁ := hslice 0; have hs₂ := hslice 2
  simp only [Nat.add_zero,card_filter,Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at hs₁ hs₂
  change (∑ p∈S,chenHarmanMinorant (2*x+2) Y (n-p))≤_
  dsimp only [T] at hs₁ hs₂
  linarith only [hmain,hs₁,hs₂]

noncomputable def chenRoughSelbergDifference (x z Y : ℕ) (κ : ℝ) (q : ℕ) : ℝ :=
  (if z<q.minFac ∧ z<(q+2).minFac then κ else 0)-chenHarmanMinorant (2*x+2) Y q

private theorem chen_small_square_log_cost {c : ℝ} (hc : 0<c) :
    ∀ᶠ x : ℕ in atTop,∀ Y : ℕ,(Real.log (x:ℝ))^6≤Y →
    0<Y ∧ 2*(((2*x+2)/Y:ℕ):ℝ)≤(c/2)*((x:ℝ)/(Real.log (x:ℝ))^4) := by
  have hlogs := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hlogs.eventually_ge_atTop (12/c),hlogs.eventually_ge_atTop 1,eventually_ge_atTop (2:ℕ)] with x hL' hLx hx
  let L := Real.log (x:ℝ)
  change 1≤L at hLx
  change 12/c≤L at hL'
  have hl := zero_lt_one.trans_le hLx
  intro Y hY
  have hy : (0:ℝ)<Y := (pow_pos hl 6).trans_le hY
  refine ⟨by exact_mod_cast hy,?_⟩
  have hc' : 12≤c*L^2 := by
    have h := (div_le_iff₀ hc).mp hL'
    have h' := mul_le_mul_of_nonneg_left (le_self_pow₀ hLx (by decide : 2≠0)) hc.le
    linarith only [h,h']
  have hq := Nat.cast_div_le (m:=2*x+2) (n:=Y) (α:=ℝ)
  push_cast at hq
  have hx' : 2*(x:ℝ)+2≤3*x := by exact_mod_cast (show 2*x+2≤3*x by omega)
  have hrate : 6/(L^6)≤(c/2)/(L^4) := by
    apply (div_le_div_iff₀ (pow_pos hl _) (pow_pos hl _)).mpr
    have ht := mul_le_mul_of_nonneg_right hc' (pow_nonneg hl.le 4)
    linarith only [ht]
  calc 2*(((2*x+2)/Y:ℕ):ℝ) ≤ 2*((2*(x:ℝ)+2)/(Y:ℝ)) := mul_le_mul_of_nonneg_left hq (by norm_num)
       _ ≤ 2*((3*(x:ℝ))/L^6) := mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hx' (pow_pos hl _) hY) (by norm_num)
       _ = (x:ℝ)*(6/L^6) := by ring
       _ ≤ (x:ℝ)*((c/2)/L^4) := mul_le_mul_of_nonneg_left hrate (Nat.cast_nonneg _)
       _ = _ := by dsimp only [L]; ring

theorem chen_harman_localized_deficit_of_switched (hsw : ChenPowerWheelSwitchedUpperThirteen) (κ : ℝ) (hκ : 0<κ) :
    ∃ D : ℕ,0<D ∧ ∃ c : ℝ,0<c ∧ ∀ᶠ X : ℕ in atTop,∃ z : ℕ,4≤z ∧ z^D≤X ∧ X<(z+1)^D ∧
    ∀ H Y : ℕ,H≤X → (Real.log (X:ℝ))^6≤Y →
    (exceptions X H).card*(c*((X:ℝ)/(Real.log (X:ℝ))^4)) ≤
      ∑ n∈exceptions X H,∑ p∈roughChenPrimes X,chenRoughSelbergDifference X z Y κ (n-p) := by
  classical
  obtain ⟨D,hD,c,hc,hpos⟩ := chen_power_wheel_almost_prime_of_switched hsw
  refine ⟨D,hD,κ*c/2,by positivity,?_⟩
  filter_upwards [hpos,chen_small_square_log_cost (mul_pos hκ hc)] with X hpos hcost
  obtain ⟨z,hz,hzp,hzn,hgood⟩ := hpos
  refine ⟨z,hz,hzp,hzn,?_⟩
  intro H Y hHX hY
  obtain ⟨hy,hcost⟩ := hcost Y hY
  let B := (X:ℝ)/(Real.log (X:ℝ))^4
  have hpt (n : ℕ) (hn : n∈exceptions X H) : (κ*c/2)*B≤
      ∑ p∈roughChenPrimes X,chenRoughSelbergDifference X z Y κ (n-p) := by
    obtain ⟨hI,h6,_⟩ := mem_filter.mp hn
    obtain ⟨hXn,hnX⟩ := mem_Icc.mp hI
    have hn2 : n≤2*X := by omega
    let S := (roughChenPrimes X).filter (fun p=>z<(n-p).minFac ∧ z<(n-p+2).minFac)
    have hS : c*B≤(S.card:ℝ) := (hgood n hXn hn2 h6).trans (Nat.cast_le.mpr (card_le_card (fun p hp=>by
      obtain ⟨hp,h₁,h₂,_⟩ := mem_filter.mp hp; exact mem_filter.mpr ⟨hp,h₁,h₂⟩)))
    have hm := chen_harman_exception_budget hn hXn hn2 hy
    have hside : (∑ p∈roughChenPrimes X,if z<(n-p).minFac ∧ z<(n-p+2).minFac then κ else 0)
        =(S.card:ℝ)*κ := by rw [←sum_filter,sum_const,nsmul_eq_mul]
    simp only [chenRoughSelbergDifference,sum_sub_distrib,hside]
    have hb := mul_le_mul_of_nonneg_right hS hκ.le
    change 2*(((2*X+2)/Y:ℕ):ℝ)≤(κ*c/2)*B at hcost
    linarith only [hb,hm,hcost]
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hpt

-- Keep the target set inside the convolution when exchanging the two finite sums.

noncomputable def chenWindowDualCount (E P : Finset ℕ) (q : ℕ) : ℝ :=
  ((P.filter (fun p=>p+q∈E)).card:ℝ)

theorem chen_exact_window_dual (E P : Finset ℕ) (U : ℕ) (g : ℕ→ℝ)
    (hlo : ∀n∈E,∀p∈P,p≤n) (hhi : ∀n∈E,n≤U) :
    (∑n∈E,∑p∈P,g (n-p)) = ∑ q∈range (U+1),g q*chenWindowDualCount E P q := by
  classical
  have hrow (p : ℕ) (hp : p∈P) : (∑n∈E,g (n-p)) =
      ∑q∈range (U+1),if p+q∈E then g q else 0 := by
    have hi : Set.InjOn (fun n : ℕ=>n-p) (E:Set ℕ) := by
      intro n hn m hm he; have := hlo n hn p hp; have := hlo m hm p hp; dsimp only at he; omega
    have he : E.image (fun n : ℕ=>n-p)=(range (U+1)).filter (fun q=>p+q∈E) := by
      ext q
      constructor
      · intro h; obtain ⟨n,hn,rfl⟩ := mem_image.mp h
        have h' := hlo n hn p hp; have h'' := hhi n hn
        exact mem_filter.mpr ⟨mem_range.mpr (by omega),by simpa only [Nat.add_sub_of_le h'] using hn⟩
      · intro h; obtain ⟨_,h⟩ := mem_filter.mp h
        exact mem_image.mpr ⟨p+q,h,by omega⟩
    rw [←sum_image hi,he,sum_filter]
  rw [sum_comm,sum_congr rfl hrow,sum_comm]
  apply sum_congr rfl; intro q _
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rfl

noncomputable def chenHarmanWindowDifference (X H z Y : ℕ) (κ : ℝ) : ℝ :=
  ∑ q∈range (2*X+1),chenRoughSelbergDifference X z Y κ q*
    chenWindowDualCount (exceptions X H) (roughChenPrimes X) q

theorem chen_harman_single_window_difference_of_switched (hsw : ChenPowerWheelSwitchedUpperThirteen) (κ : ℝ) (hκ : 0<κ) :
    ∃ D : ℕ,0<D ∧ ∃ c : ℝ,0<c ∧ ∀ᶠ X : ℕ in atTop,∃ z : ℕ,4≤z ∧ z^D≤X ∧ X<(z+1)^D ∧
    ∀ H Y : ℕ,H≤X → (Real.log (X:ℝ))^6≤Y →
    (exceptions X H).card*(c*((X:ℝ)/(Real.log (X:ℝ))^4)) ≤ chenHarmanWindowDifference X H z Y κ := by
  obtain ⟨D,hD,c,hc,h⟩ := chen_harman_localized_deficit_of_switched hsw κ hκ
  refine ⟨D,hD,c,hc,?_⟩
  filter_upwards [h] with X hx
  obtain ⟨z,hz,hzpow,hz',hx⟩ := hx
  refine ⟨z,hz,hzpow,hz',?_⟩
  intro H Y hX hY
  apply (hx H Y hX hY).trans_eq
  exact chen_exact_window_dual _ _ _ _ (fun n hn p hp=>((mem_Ioc.mp (mem_roughChenPrimes.mp hp).1).2).trans
    (mem_Icc.mp (mem_filter.mp hn).1).1) (fun n hn=>by have := (mem_Icc.mp (mem_filter.mp hn).1).2; omega)

theorem chen_harman_single_window_difference (κ : ℝ) (hκ : 0<κ) :
    ∃ D : ℕ,0<D ∧ ∃ c : ℝ,0<c ∧ ∀ᶠ X : ℕ in atTop,∃ z : ℕ,4≤z ∧ z^D≤X ∧ X<(z+1)^D ∧
    ∀ H Y : ℕ,H≤X → (Real.log (X:ℝ))^6≤Y →
    (exceptions X H).card*(c*((X:ℝ)/(Real.log (X:ℝ))^4)) ≤ chenHarmanWindowDifference X H z Y κ :=
  chen_harman_single_window_difference_of_switched chen_power_wheel_switched_upper_thirteen κ hκ

-- Absorb a squared prime into its actual joint period using the least common multiple.

noncomputable def chenMobiusLog (k d : ℕ) : ℝ := (ArithmeticFunction.moebius d:ℝ)*(Real.log (d:ℝ))^k

private theorem chen_mobius_log_one (n : ℕ) :
    (∑d∈n.divisors,chenMobiusLog 1 d) = -ArithmeticFunction.vonMangoldt n := by
  simpa only [chenMobiusLog,pow_one,ArithmeticFunction.log_apply] using ArithmeticFunction.sum_moebius_mul_log_eq (n:=n)

private theorem chen_second_fixed_coefficients {n : ℕ} (hn : 1<n) :
    secondMangoldt n = (∑d∈n.divisors,chenMobiusLog 2 d)-2*Real.log (n:ℝ)*(∑d∈n.divisors,chenMobiusLog 1 d) := by
  have hz : (∑d∈n.divisors,(ArithmeticFunction.moebius d:ℝ))=0 := by
    rw [←Int.cast_sum,←ArithmeticFunction.coe_mul_zeta_apply,ArithmeticFunction.moebius_mul_coe_zeta]
    simp [show n≠1 by omega]
  have he (d : ℕ) (hd : d∈n.divisors) : (ArithmeticFunction.moebius d:ℝ)*(Real.log ((n/d:ℕ):ℝ))^2 =
      (ArithmeticFunction.moebius d:ℝ)*(Real.log (n:ℝ))^2+chenMobiusLog 2 d-2*Real.log (n:ℝ)*chenMobiusLog 1 d := by
    have hd0 : (d:ℝ)≠0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
    rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) hd0,Real.log_div (by exact_mod_cast (show n≠0 by omega)) hd0]
    dsimp only [chenMobiusLog]; ring
  rw [second_mangoldt_divisors,sum_congr rfl he,sum_sub_distrib,sum_add_distrib,←sum_mul,hz,zero_mul,zero_add,←mul_sum]

noncomputable def chenSquareFold (Y : ℕ) (a : ℕ→ℝ) (v : ℕ) : ℝ :=
  ∑d∈v.divisors,∑p∈Nat.primesLE Y,if d.lcm (p^2)=v then a d else 0

private theorem chen_square_fold_exact (Y n : ℕ) (a : ℕ→ℝ) :
    (∑v∈n.divisors,chenSquareFold Y a v)=(∑d∈n.divisors,a d)*(chenSmallSquareFactors Y n).card := by
  classical
  let P := Nat.primesLE Y
  let f (v d p : ℕ) := if d.lcm (p^2)=v then a d else 0
  have hrow (v : ℕ) (hv : v∈n.divisors) : chenSquareFold Y a v=∑d∈n.divisors,∑p∈P,f v d p := by
    apply sum_subset (fun d hd=>Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hd).trans (Nat.dvd_of_mem_divisors hv),(Nat.mem_divisors.mp hv).2⟩)
    intro d hd hnot
    apply sum_eq_zero; intro p _
    change (if d.lcm (p^2)=v then a d else 0)=0
    apply ite_eq_right
    intro he; exact hnot (Nat.mem_divisors.mpr ⟨he ▸ Nat.dvd_lcm_left d (p^2),(Nat.pos_of_mem_divisors hv).ne'⟩)
  have hlast (d : ℕ) (hd : d∈n.divisors) : (∑v∈n.divisors,∑p∈P,f v d p)=a d*(chenSmallSquareFactors Y n).card := by
    rw [sum_comm]
    have hh (p : ℕ) : (∑v∈n.divisors,f v d p)=(if p^2∣n then a d else 0) := by
      have hn : n≠0 := (Nat.mem_divisors.mp hd).2
      simp [f,Nat.lcm_dvd_iff,Nat.dvd_of_mem_divisors hd,hn]
    simp_rw [hh]
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    rfl
  rw [sum_congr rfl hrow,sum_comm,sum_congr rfl hlast,sum_mul]

private theorem chen_square_fold_height {Y v : ℕ} {a : ℕ→ℝ} {M : ℝ}
    (ha : ∀d∈v.divisors,|a d|≤M) :
    |chenSquareFold Y a v|≤(v.divisors.card:ℝ)*(Nat.primesLE Y).card*M := by
  dsimp only [chenSquareFold]
  apply (abs_sum_le_sum_abs ..).trans
  have ht (d : ℕ) (hd : d∈v.divisors) :
      |∑p∈Nat.primesLE Y,if d.lcm (p^2)=v then a d else 0| ≤ (Nat.primesLE Y).card*M := by
    apply (abs_sum_le_sum_abs ..).trans
    have hM := (abs_nonneg _).trans (ha d hd)
    have hterm (p : ℕ) : |if d.lcm (p^2)=v then a d else 0|≤M := by
      split_ifs with hh
      · exact ha d hd
      · simpa only [abs_zero] using hM
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s:=Nat.primesLE Y) (fun p _=>hterm p)
  exact (sum_le_sum ht).trans_eq (by rw [sum_const,nsmul_eq_mul]; ring)

noncomputable def chenDivisorProduct (a b : ℕ→ℝ) (q : ℕ) : ℝ :=
  (∑d∈q.divisors,a d)*(∑e∈(q+2).divisors,b e)

noncomputable def chenSquareCorrectedProduct (Y : ℕ) (a b : ℕ→ℝ) (q : ℕ) : ℝ :=
  chenDivisorProduct a b q-chenDivisorProduct (chenSquareFold Y a) b q-
    chenDivisorProduct a (chenSquareFold Y b) q

private theorem chen_square_corrected_exact (Y q : ℕ) (a b : ℕ→ℝ) :
    chenSquareCorrectedProduct Y a b q=chenDivisorProduct a b q*
      (1-(chenSmallSquareFactors Y q).card-(chenSmallSquareFactors Y (q+2)).card) := by
  dsimp only [chenSquareCorrectedProduct,chenDivisorProduct]
  rw [chen_square_fold_exact,chen_square_fold_exact]; ring

theorem chen_harman_divisor_expansion (N Y q : ℕ) :
    chenHarmanMinorant N Y q =
      (2*Real.log ((q+2:ℕ):ℝ)*chenSquareCorrectedProduct Y (chenMobiusLog 1) (chenMobiusLog 1) q-
        chenSquareCorrectedProduct Y (chenMobiusLog 1) (chenMobiusLog 2) q)/(Real.log (N:ℝ))^3 := by
  dsimp only [chenHarmanMinorant,chenMangoldtProduct]
  rw [chen_square_corrected_exact,chen_square_corrected_exact,chen_second_fixed_coefficients (show 1<q+2 by omega)]
  dsimp only [chenDivisorProduct]
  rw [chen_mobius_log_one q]
  ring

-- A square-free divisor and a prime square have at most two preimages under their lcm.

private theorem chen_square_lcm_recovers_prime {d e p r : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hs : Squarefree e) (h : d.lcm (p^2)=e.lcm (r^2)) : p=r := by
  by_contra hpr
  have hcop : p.Coprime r := (Nat.coprime_primes hp hr).mpr hpr
  have hcop' : (p^2).Coprime (r^2) := (Nat.coprime_pow_left_iff (by decide : 0<2) p (r^2)).mpr
    ((Nat.coprime_pow_right_iff (by decide : 0<2) p r).mpr hcop)
  have hd := (Nat.dvd_lcm_right d (p^2)).trans (h.symm ▸ Nat.lcm_dvd_mul e (r^2))
  have hd' := hcop'.dvd_of_dvd_mul_right hd
  exact (Nat.squarefree_iff_prime_squarefree.mp hs p hp) (by simpa only [sq] using hd')

private theorem chen_square_lcm_fiber {d e p : ℕ} (hd : Squarefree d) (he : Squarefree e) (hp : p.Prime)
    (hh : d.lcm (p^2)=e.lcm (p^2)) (hbit : p∣d ↔ p∣e) : d=e := by
  have hrest {a b q : ℕ} (ha : q.Prime) (hq : q≠p) (hab : a.lcm (p^2)=b.lcm (p^2)) (h : q∣a) : q∣b := by
    have h' := (h.trans (Nat.dvd_lcm_left a (p^2))).trans (hab.symm ▸ Nat.lcm_dvd_mul b (p^2))
    exact (ha.dvd_mul.mp h').resolve_right (fun hs=>hq ((Nat.prime_dvd_prime_iff_eq ha hp).mp (ha.dvd_of_dvd_pow hs)))
  have hpf : d.primeFactors=e.primeFactors := by
    ext q
    by_cases hq : q=p
    · subst q; constructor
      · intro h; exact Nat.mem_primeFactors.mpr ⟨hp,hbit.mp (Nat.dvd_of_mem_primeFactors h),he.ne_zero⟩
      · intro h; exact Nat.mem_primeFactors.mpr ⟨hp,hbit.mpr (Nat.dvd_of_mem_primeFactors h),hd.ne_zero⟩
    · constructor
      · intro h
        exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors h,
          hrest (Nat.prime_of_mem_primeFactors h) hq hh (Nat.dvd_of_mem_primeFactors h),he.ne_zero⟩
      · intro h
        exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors h,
          hrest (Nat.prime_of_mem_primeFactors h) hq hh.symm (Nat.dvd_of_mem_primeFactors h),hd.ne_zero⟩
  exact (Nat.prod_primeFactors_of_squarefree hd).symm.trans
    ((congrArg (fun s : Finset ℕ=>∏p∈s,p) hpf).trans (Nat.prod_primeFactors_of_squarefree he))

private theorem chen_square_fold_sharp {Y v : ℕ} (a : ℕ→ℝ) {M : ℝ} (hM : 0≤M)
    (hs : ∀d,¬Squarefree d → a d=0) (ha : ∀d∈v.divisors,|a d|≤M) : |chenSquareFold Y a v|≤2*M := by
  classical
  let P := v.divisors ×ˢ Nat.primesLE Y
  let F := P.filter (fun t=>Squarefree t.1 ∧ t.1.lcm (t.2^2)=v)
  have hcard : F.card≤2 := by
    rw [←card_range 2]
    apply card_le_card_of_injOn (fun t : ℕ×ℕ=>if t.2∣t.1 then 1 else 0)
    · intro t _; apply mem_range.mpr; dsimp only; split <;> decide
    · rintro ⟨d,p⟩ h₁ ⟨e,r⟩ h₂ heq
      obtain ⟨h₁,hd,hv⟩ := mem_filter.mp h₁
      obtain ⟨h₂,he,hv'⟩ := mem_filter.mp h₂
      have hp := (Nat.mem_primesLE.mp (mem_product.mp h₁).2).2
      have hr := (Nat.mem_primesLE.mp (mem_product.mp h₂).2).2
      have hpr : p=r := chen_square_lcm_recovers_prime hp hr he (hv.trans hv'.symm)
      subst r
      have hbit : p∣d ↔ p∣e := by
        change (if p∣d then (1:ℕ) else 0)=(if p∣e then 1 else 0) at heq
        by_cases h : p∣d <;> by_cases h' : p∣e <;> simp_all only [ite_true,ite_false,not_false_eq_true,not_true_eq_false,one_ne_zero,zero_ne_one,iff_self]
      exact Prod.ext (chen_square_lcm_fiber hd he hp (hv.trans hv'.symm) hbit) rfl
  have hf : chenSquareFold Y a v=∑t∈F,a t.1 := by
    dsimp only [chenSquareFold,F,P]; rw [sum_filter,sum_product]
    apply sum_congr rfl; intro d _
    apply sum_congr rfl; intro p _
    by_cases h : Squarefree d
    · simp only [h,true_and]
    · simp [h,hs d h]
  rw [hf]
  apply (abs_sum_le_sum_abs ..).trans
  have hh := sum_le_sum (s:=F) (g:=fun _=>M) (fun t ht=>ha t.1 (mem_product.mp (mem_filter.mp ht).1).1)
  rw [sum_const,nsmul_eq_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hM)

private theorem chen_log_normal_height (N k d : ℕ) (hd : 0<d) (hNd : d≤N) :
    |chenMobiusLog k d| ≤ (Real.log (N:ℝ))^k := by
  dsimp only [chenMobiusLog]
  rw [abs_mul,abs_of_nonneg (pow_nonneg (Real.log_natCast_nonneg _) _)]
  have hμ : |(ArithmeticFunction.moebius d:ℝ)|≤1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=d)
  exact (mul_le_of_le_one_left (pow_nonneg (Real.log_natCast_nonneg _) _) hμ).trans
    (pow_le_pow_left₀ (Real.log_natCast_nonneg _) (Real.log_le_log (by exact_mod_cast hd) (by exact_mod_cast hNd)) k)

private theorem chen_square_log_height (N Y k d : ℕ) (hNd : d≤N) :
    |chenSquareFold Y (chenMobiusLog k) d| ≤ 2*(Real.log (N:ℝ))^k := by
  apply chen_square_fold_sharp _ (pow_nonneg (Real.log_natCast_nonneg _) _)
  · intro d hs; simp only [chenMobiusLog,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs,Int.cast_zero,zero_mul]
  · intro r hr; exact chen_log_normal_height N k r (Nat.pos_of_mem_divisors hr) ((Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hr).2) (Nat.dvd_of_mem_divisors hr)).trans hNd)

open private periodPairs periodSum small_period_exact divisorPairs supported_joint_exact from Conjectures.Goldbach.ChenShortTargetWindow

noncomputable def chenNormalizedDivisor (N Y k : ℕ) (fold : Bool) (d : ℕ) : ℝ :=
  (if fold then chenSquareFold Y (chenMobiusLog k) d else chenMobiusLog k d)/(Real.log (N:ℝ))^k

private theorem chen_normalized_divisor_height {N Y k d : ℕ} (hN : 2≤N) (hd : 0<d) (hle : d≤N) (fold : Bool) :
    |chenNormalizedDivisor N Y k fold d|≤2 := by
  have hL : 0<Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  rw [chenNormalizedDivisor,abs_div,abs_of_pos (pow_pos hL _)]
  apply (div_le_iff₀ (pow_pos hL _)).mpr
  cases fold
  · exact (chen_log_normal_height N k d hd hle).trans (by linarith [pow_nonneg hL.le k])
  · exact chen_square_log_height N Y k d hle

theorem chen_harman_low_period_power : ∀ᶠ v : ℕ in atTop, ∀ q A H M N Y k j : ℕ, ∀ [NeZero q],
    ∀ χ : (ZMod q)ˣ,∀ ξ : ℂ,‖ξ‖=1 → ‖ξ-ZMod.stdAddChar (-(χ:ZMod q))‖≤1/(v:ℝ)^48 →
    v^8≤q → q≤v^32 → 0<M → M≤v^64 → H≤A+1 → v^48≤2*H → H≤v^48 → M≤N → 2≤N →
    ∀ f g : Bool,
    (∑u : Fin (v^96),‖∑i : Fin H,ξ^i.val*periodSum M
      (fun d=>(chenNormalizedDivisor N Y k f d:ℂ)) (fun e=>(chenNormalizedDivisor N Y j g e:ℂ)) (A+u.val-i.val)‖^2)
      ≤300000*(v:ℝ)^186 := by
  filter_upwards [chen_square_joint_minor,eventually_ge_atTop (4:ℕ)] with v hv hv₄
  intro q A H M N Y k j _ χ ξ hξ hξ' hq hq' hM hMv hA hH hH' hN hN' f g
  apply hv q A H M χ ξ hξ hξ' hq hq' hM hMv hA hH hH'
  intro p hp
  obtain ⟨hp₁,hp₂⟩ := mem_product.mp (mem_filter.mp hp).1
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  exact (mul_le_mul (chen_normalized_divisor_height hN' (mem_Icc.mp hp₁).1 ((mem_Icc.mp hp₁).2.trans hN) f)
    (chen_normalized_divisor_height hN' (mem_Icc.mp hp₂).1 ((mem_Icc.mp hp₂).2.trans hN) g) (abs_nonneg _) (by norm_num)).trans
    (by exact_mod_cast (show 2*2≤v by omega))

open MathlibNt.SieveTheory.LinearSieve in
noncomputable def chenRosserRoughCoeff (z R d : ℕ) : ℝ :=
  if d ∣ _root_.primorial z ∧ d<R then upperRosserWeight (_root_.primorial z) R d else 0

noncomputable def chenRosserRoughPair (z R n : ℕ) : ℝ :=
  chenDivisorProduct (chenRosserRoughCoeff z R) (chenRosserRoughCoeff z R) n

open MathlibNt.SieveTheory.LinearSieve in
private theorem chen_rosser_rough_single {z R n : ℕ} (hz : 2≤z) (hR : z<R) (hn : 0<n) :
    (if z<n.minFac then (1:ℝ) else 0)≤∑d∈n.divisors,chenRosserRoughCoeff z R d := by
  classical
  let W := _root_.primorial z
  have hW0 : W≠0 := (_root_.primorial_pos z).ne'
  have hcert : IsUpperRosserCertificate W R := by
    apply upperRosserWeight_certificate (squarefree_primorial z) hW0 (by omega)
    intro p hp
    have hpz : p≤z := (Nat.prime_of_mem_primeFactors hp).dvd_primorial_iff.mp (Nat.dvd_of_mem_primeFactors hp)
    omega
  have hu := wheel_upper_indicator W R n hW0 hcert
  have hmass : (∑r∈W.divisors.filter (fun r=>r<R),if r∣n then upperRosserWeight W R r else 0)=
      ∑d∈n.divisors,chenRosserRoughCoeff z R d := by
    dsimp only [chenRosserRoughCoeff]
    rw [←sum_filter,←sum_filter]
    apply sum_congr _ (fun _ _=>rfl)
    ext d; simp only [mem_filter,Nat.mem_divisors,W]
    constructor
    · rintro ⟨⟨⟨hW,_⟩,hR⟩,hd⟩; exact ⟨⟨hd,hn.ne'⟩,hW,hR⟩
    · rintro ⟨⟨hd,_⟩,hW,hR⟩; exact ⟨⟨⟨hW,(_root_.primorial_pos z).ne'⟩,hR⟩,hd⟩
  apply le_trans _ (hu.trans_eq hmass)
  by_cases hr : z<n.minFac
  · have hcop : n.Coprime W := (wheel_unit_iff hW0).mpr (fun p hp hd=>by
      have hpz := (Nat.prime_of_mem_primeFactors hp).dvd_primorial_iff.mp (Nat.dvd_of_mem_primeFactors hp)
      exact (not_le_of_gt hr) ((Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hp).two_le hd).trans hpz))
    rw [ite_eq_left hr,ite_eq_left hcop]
  · simp only [hr,ite_false]; split <;> norm_num

theorem chen_rosser_rough_pair_majorant {z R n : ℕ} (hz : 2≤z) (hR : z<R) (hn : 0<n) :
    (if z<n.minFac ∧ z<(n+2).minFac then (1:ℝ) else 0)≤chenRosserRoughPair z R n := by
  let a := fun m : ℕ => if z < m.minFac then (1:ℝ) else 0
  have ha (m : ℕ) : 0≤a m := by dsimp only [a]; split <;> norm_num
  have h₁ := chen_rosser_rough_single hz hR hn
  have h₂ := chen_rosser_rough_single hz hR (by omega : 0<n+2)
  have hmul := mul_le_mul h₁ h₂ (ha (n+2)) ((ha n).trans h₁)
  change _ ≤ (∑d∈n.divisors,chenRosserRoughCoeff z R d)*(∑d∈(n+2).divisors,chenRosserRoughCoeff z R d)
  exact (show (if z<n.minFac ∧ z<(n+2).minFac then (1:ℝ) else 0)=a n*a (n+2) by
    by_cases h : z<n.minFac <;> by_cases h' : z<(n+2).minFac <;> simp [a,h,h']).le.trans hmul

theorem chen_rosser_rough_pair_low {n z R M : ℕ} (hn : 0<n) (hM : R^2≤M) :
    (chenRosserRoughPair z R n:ℂ)=periodSum M (fun d=>(chenRosserRoughCoeff z R d:ℂ)) (fun d=>(chenRosserRoughCoeff z R d:ℂ)) n := by
  have hs (d : ℕ) (hd : R<d) : (chenRosserRoughCoeff z R d:ℂ)=0 := by
    simp [chenRosserRoughCoeff,show ¬d<R by omega]
  rw [supported_joint_exact R R M n hn (by simpa only [sq] using hM) _ _ hs hs]
  dsimp only [chenRosserRoughPair,chenDivisorProduct]
  push_cast; rfl

-- Excluding a prescribed family of bad primes preserves the localized lower bound.

def chenAvoidBadPrimes (B : Finset ℕ) (q : ℕ) : Prop :=
  ∀l∈B,¬l∣q ∧ ¬l∣q+2

private theorem chen_bad_prime_fiber (S : Finset ℕ) (n a l : ℕ) (hS : ∀ p∈S,p≤n) :
    (S.filter (fun p=>l∣n-p+a)).card≤(n+a)/l+1 := by
  classical
  rw [←card_range ((n+a)/l+1)]
  apply card_le_card_of_injOn (fun p=>(n-p+a)/l)
  · intro p _; apply mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
  · intro p hp q hq he
    obtain ⟨hp,hdp⟩ := mem_filter.mp hp; obtain ⟨hq,hdq⟩ := mem_filter.mp hq
    have hp' := hS p hp; have hq' := hS q hq
    have he' := congrArg (fun a=>a*l) he
    change (n-p+a)/l*l=(n-q+a)/l*l at he'
    rw [Nat.div_mul_cancel hdp,Nat.div_mul_cancel hdq] at he'; omega

theorem chen_fixed_rough_bad_moduli (S B : Finset ℕ) {z n x : ℕ} (hz : 0<z)
    (hp : ∀l∈B,l.Prime) (hS : ∀p∈S,p≤n) (hn : n≤2*x)
    (hr : ∀p∈S,z<(n-p).minFac ∧ z<(n-p+2).minFac) :
    S.card≤(S.filter (fun p=>chenAvoidBadPrimes B (n-p))).card+2*B.card*((2*x+2)/z+1) := by
  classical
  let G := S.filter (fun p=>chenAvoidBadPrimes B (n-p))
  let F (l : ℕ) (a : ℕ) := S.filter (fun p=>l∣n-p+a)
  let U (l : ℕ) := F l 0∪F l 2
  have hsub : S⊆G∪B.biUnion U := by
    intro p hsp
    by_cases hb : chenAvoidBadPrimes B (n-p)
    · exact mem_union_left _ (mem_filter.mpr ⟨hsp,hb⟩)
    · apply mem_union_right _; unfold chenAvoidBadPrimes at hb; push Not at hb
      obtain ⟨l,hl,hbad⟩ := hb
      refine mem_biUnion.mpr ⟨l,hl,?_⟩
      by_cases h : l∣n-p
      · exact mem_union_left _ (mem_filter.mpr ⟨hsp,by simpa only [Nat.add_zero] using h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hsp,hbad h⟩)
  have hf (l : ℕ) (hl : l∈B) (a : ℕ) (ha : a=0 ∨ a=2) : (F l a).card≤(2*x+2)/z+1 := by
    by_cases h : l≤z
    · have hempty : F l a=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p hh
        obtain ⟨hsp,hd⟩ := mem_filter.mp hh
        obtain rfl | rfl := ha
        · rw [Nat.add_zero] at hd
          exact (not_le_of_gt (hr p hsp).1) ((Nat.minFac_le_of_dvd (hp l hl).two_le hd).trans h)
        · exact (not_le_of_gt (hr p hsp).2) ((Nat.minFac_le_of_dvd (hp l hl).two_le hd).trans h)
      simp only [hempty,card_empty,zero_le]
    · exact (chen_bad_prime_fiber S n a l hS).trans (Nat.add_le_add_right
        ((Nat.div_le_div_right (show n+a≤2*x+2 by omega)).trans (Nat.div_le_div_left (by omega : z≤l) hz)) _)
  have hu (l : ℕ) (hl : l∈B) : (U l).card≤2*((2*x+2)/z+1) := by
    have h := card_union_le (F l 0) (F l 2)
    have h₁ := hf l hl 0 (Or.inl rfl); have h₂ := hf l hl 2 (Or.inr rfl)
    dsimp only [U]; omega
  have hU := (card_biUnion_le (s:=B) (t:=U)).trans (sum_le_sum hu)
  have hG := (card_le_card hsub).trans (card_union_le ..)
  simp only [sum_const,nsmul_eq_mul] at hU
  change S.card≤G.card+_
  have hU' : (B.biUnion U).card≤2*B.card*((2*x+2)/z+1) := hU.trans_eq (by
    change B.card*(2*((2*x+2)/z+1))=2*B.card*((2*x+2)/z+1); ring)
  exact hG.trans (Nat.add_le_add_left hU' _)

private theorem chen_power_rough_zero_small_squares {z q : ℕ} (h : z<q.minFac) :
    chenSmallSquareFactors z q=∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr; intro l hl
  obtain ⟨hl,hd⟩ := mem_filter.mp hl
  obtain ⟨hz,hp⟩ := Nat.mem_primesLE.mp hl
  exact (not_le_of_gt h) ((Nat.minFac_le_of_dvd hp.two_le ((dvd_pow_self l (by decide : 2≠0)).trans hd)).trans hz)

noncomputable def chenRoughParityDifference (x z : ℕ) (B : Finset ℕ) (κ : ℝ) (q : ℕ) : ℝ := by
  classical
  exact if z<q.minFac ∧ z<(q+2).minFac ∧ chenAvoidBadPrimes B q then κ-chenMangoldtProduct (2*x+2) q else 0

theorem chen_rough_parity_exception {X H n x z : ℕ} (hn : n∈exceptions X H) (hx : x≤n)
    (hnx : n≤2*x) (hz : 0<z) (B : Finset ℕ) (hB : ∀q∈B,q.Prime) (κ : ℝ) (hκ : 0≤κ) :
    κ*(((roughChenPrimes x).filter (fun p=>z<(n-p).minFac ∧ z<(n-p+2).minFac)).card:ℝ) ≤
    (∑p∈roughChenPrimes x,chenRoughParityDifference x z B κ (n-p))+
    κ*(2*B.card*((2*x+2)/z+1):ℕ)+2*(((2*x+2)/z:ℕ):ℝ) := by
  classical
  let S := (roughChenPrimes x).filter (fun p=>z<(n-p).minFac ∧ z<(n-p+2).minFac)
  let G := S.filter (fun p=>chenAvoidBadPrimes B (n-p))
  have hpp (p : ℕ) (hp : p∈roughChenPrimes x) : p≤n ∧ chen p :=
    ⟨((mem_Ioc.mp (mem_roughChenPrimes.mp hp).1).2).trans hx,(mem_roughChenPrimes.mp hp).2.2.1⟩
  have hd := chen_fixed_rough_bad_moduli S B hz hB (fun p h=>(hpp p (mem_filter.mp h).1).1) hnx (fun _ h=>(mem_filter.mp h).2)
  have hrow (p : ℕ) (hp : p∈G) :
      chenMangoldtProduct (2*x+2) (n-p)≤(if n-p∈largeSquares (2*x+2) z then 1 else 0)+
      (if n-p+2∈largeSquares (2*x+2) z then 1 else 0) := by
    obtain ⟨hs,_⟩ := mem_filter.mp hp; obtain ⟨hp,h₁,h₂⟩ := mem_filter.mp hs
    have hnc : ¬chen (n-p) := fun h=>(mem_filter.mp hn).2.2 ⟨p,n-p,(hpp p hp).2,h,by have := (hpp p hp).1; omega⟩
    have h := chen_harman_minorant_off (N:=2*x+2) (Y:=z) (by omega : n-p+2≤2*x+2) hnc
    simpa only [chenHarmanMinorant,chen_power_rough_zero_small_squares h₁,chen_power_rough_zero_small_squares h₂,
      card_empty,Nat.cast_zero,sub_zero,mul_one] using h
  have hslice (a : ℕ) : ((G.filter (fun p=>n-p+a∈largeSquares (2*x+2) z)).card:ℝ)≤(((2*x+2)/z:ℕ):ℝ) := by
    apply Nat.cast_le.mpr; apply le_trans _ (largeSquares_card _ _ hz)
    apply card_le_card_of_injOn (fun p=>n-p+a)
    · exact fun _ h=>(mem_filter.mp h).2
    · intro p h q h' he
      have hp := (hpp p (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).1).1
      have hq := (hpp q (mem_filter.mp (mem_filter.mp (mem_filter.mp h').1).1).1).1
      dsimp only at he; omega
  have hraw := sum_le_sum hrow
  rw [sum_add_distrib] at hraw
  have h₁ := hslice 0; have h₂ := hslice 2
  simp only [Nat.add_zero,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] at h₁ h₂
  have hsum : (∑p∈roughChenPrimes x,chenRoughParityDifference x z B κ (n-p))=
      (G.card:ℝ)*κ-∑p∈G,chenMangoldtProduct (2*x+2) (n-p) := by
    have he : (G.card:ℝ)*κ=∑_p∈G,κ := by simp only [sum_const,nsmul_eq_mul]
    rw [he,←sum_sub_distrib]
    dsimp only [chenRoughParityDifference,G,S]
    rw [←sum_filter,filter_filter]
    apply sum_congr _ (fun _ _=>rfl)
    ext p; simp only [mem_filter,and_assoc]
  have hd' : (S.card:ℝ)≤(G.card:ℝ)+(2*B.card*((2*x+2)/z+1):ℕ) := by exact_mod_cast hd
  have hm := mul_le_mul_of_nonneg_left hd' hκ
  rw [hsum]
  change κ*(S.card:ℝ)≤_
  linarith only [hm,hraw,h₁,h₂]

private theorem chen_power_bad_square_absorption {D : ℕ} (hD : 0<D) {a c : ℝ} (ha : 0<a) (hc : 0<c) :
    ∀ᶠ x : ℕ in atTop,∀ z b : ℕ,4≤z → z^D≤x → x<(z+1)^D → b^2≤z →
    a*(2*b*((2*x+2)/z+1):ℕ)+2*(((2*x+2)/z:ℕ):ℝ)≤(c/2)*((x:ℝ)/(Real.log (x:ℝ))^4) := by
  let t := 2*a+1
  have ht : 0<t := by dsimp only [t]; linarith
  filter_upwards [chen_power_square_absorption (show 0<2*D by omega) (div_pos hc ht),
    eventually_ge_atTop (16^D)] with x hx hx₀
  intro z b hz hzpow hnext hb
  have hz₁ : 16≤z := by
    by_contra! h
    exact (not_lt_of_ge ((Nat.pow_le_pow_left (by omega : z+1≤16) D).trans hx₀)) hnext
  let w := z.sqrt
  have hw : 4≤w := Nat.le_sqrt'.mpr (by omega)
  have hwz : w^2≤z := Nat.sqrt_le' z
  have hwn : z<(w+1)^2 := Nat.lt_succ_sqrt' z
  have hpow : x<(w+1)^(2*D) := by
    rw [pow_mul]; exact hnext.trans_le (Nat.pow_le_pow_left (by omega : z+1≤(w+1)^2) D)
  have hcost := hx w hw hpow
  let N := 2*x+2
  have hzx : z≤x := (le_self_pow₀ (by omega : 1≤z) hD.ne').trans hzpow
  have hbw : b≤w := Nat.le_sqrt'.mpr hb
  have hw' : 0<w := by omega
  have hwz' : w≤z := ((le_self_pow₀ (by omega : 1≤w) (by decide : 2≠0))).trans hwz
  have hsmall : N/z≤N/w := Nat.div_le_div_left hwz' hw'
  have hN : 1≤N/z := (Nat.le_div_iff_mul_le (by omega : 0<z)).mpr (by dsimp only [N]; omega)
  have hpair : b*(N/z)≤N/w := by
    apply (Nat.le_div_iff_mul_le hw').mpr
    have hbw' : b*w≤z := (Nat.mul_le_mul_right w hbw).trans (by simpa only [sq] using hwz)
    calc (b*(N/z))*w=(N/z)*(b*w) := by ring
         _ ≤ (N/z)*z := Nat.mul_le_mul_left _ hbw'
         _ ≤ _ := Nat.div_mul_le_self N z
  have hbox : 2*b*(N/z+1)≤4*(N/w) := by
    calc 2*b*(N/z+1) ≤ 2*b*(N/z+N/z) := Nat.mul_le_mul_left _ (by omega)
         _ = 4*(b*(N/z)) := by ring
         _ ≤ 4*(N/w) := Nat.mul_le_mul_left _ hpair
  have hbox' : ((2*b*(N/z+1):ℕ):ℝ)≤4*((N/w:ℕ):ℝ) := by exact_mod_cast hbox
  have hsmall' : ((N/z:ℕ):ℝ)≤((N/w:ℕ):ℝ) := by exact_mod_cast hsmall
  have h₁ := mul_le_mul_of_nonneg_left hbox' ha.le
  have h₂ := mul_le_mul_of_nonneg_left hcost ht.le
  change a*((2*b*(N/z+1):ℕ):ℝ)+2*((N/z:ℕ):ℝ)≤_
  change t*(↑(2*(N/w))) ≤ t*(c/t/2*((x:ℝ)/(Real.log (x:ℝ))^4)) at h₂
  push_cast at h₂
  have he : t*(c/t/2*((x:ℝ)/(Real.log (x:ℝ))^4))=(c/2)*((x:ℝ)/(Real.log (x:ℝ))^4) := by field_simp
  rw [he] at h₂; dsimp only [t] at h₂; linarith only [h₁,h₂,hsmall']

theorem chen_all_bad_moduli_localized (κ : ℝ) (hκ : 0<κ) :
    ∃ D : ℕ,0<D ∧ ∃ c : ℝ,0<c ∧ ∀ᶠ X : ℕ in atTop,∃ z : ℕ,4≤z ∧ z^D≤X ∧ X<(z+1)^D ∧
    ∀ H : ℕ,H≤X → ∀ B : Finset ℕ,(∀ l∈B,l.Prime) → B.card^2≤z →
    (exceptions X H).card*(c*((X:ℝ)/(Real.log (X:ℝ))^4)) ≤
      ∑q∈range (2*X+1),chenRoughParityDifference X z B κ q*chenWindowDualCount (exceptions X H) (roughChenPrimes X) q := by
  classical
  obtain ⟨D,hD,c,hc,hm⟩ := chen_power_wheel_almost_prime_of_switched chen_power_wheel_switched_upper_thirteen
  refine ⟨D,hD,κ*c/2,by positivity,?_⟩
  filter_upwards [hm,chen_power_bad_square_absorption hD hκ (mul_pos hκ hc)] with X hX hcost
  obtain ⟨z,hz,hzpow,hz',hX⟩ := hX
  refine ⟨z,hz,hzpow,hz',?_⟩
  intro H hH B hB hcard
  have hcost := hcost z B.card hz hzpow hz' hcard
  have hpt (n : ℕ) (hn : n∈exceptions X H) : (κ*c/2)*((X:ℝ)/(Real.log (X:ℝ))^4)≤
      ∑p∈roughChenPrimes X,chenRoughParityDifference X z B κ (n-p) := by
    obtain ⟨hnI,h6,_⟩ := mem_filter.mp hn
    obtain ⟨hn₀,hn₁⟩ := mem_Icc.mp hnI
    have hn' : n≤2*X := by omega
    have h := hX n hn₀ hn' h6
    let S := (roughChenPrimes X).filter (fun p=>z<(n-p).minFac ∧ z<(n-p+2).minFac)
    have hS : c*((X:ℝ)/(Real.log (X:ℝ))^4)≤(S.card:ℝ) :=
      h.trans (Nat.cast_le.mpr (card_le_card (fun _ hp=>by
        obtain ⟨hp,h₁,h₂,_⟩ := mem_filter.mp hp; exact mem_filter.mpr ⟨hp,h₁,h₂⟩)))
    have hb := chen_rough_parity_exception hn hn₀ hn' (by omega : 0<z) B hB κ hκ.le
    change κ*(S.card:ℝ)≤_ at hb
    linarith only [mul_le_mul_of_nonneg_left hS hκ.le,hb,hcost]
  have hs := sum_le_sum hpt
  rw [sum_const,nsmul_eq_mul] at hs
  apply hs.trans_eq
  exact chen_exact_window_dual _ _ _ _ (fun n hn p hp=>((mem_Ioc.mp (mem_roughChenPrimes.mp hp).1).2).trans
    (mem_Icc.mp (mem_filter.mp hn).1).1) (fun n hn=>by have := (mem_Icc.mp (mem_filter.mp hn).1).2; omega)

-- Möbius support allows complementary-divisor switching on the radical of each integer.

def chenRad (n : ℕ) := ∏p∈n.primeFactors,p

private theorem chen_squarefree_divides_rad {n d : ℕ} (hn : n≠0) (hd : d∣n) (hs : Squarefree d) : d∣chenRad n := by
  conv_lhs => rw [←Nat.prod_primeFactors_of_squarefree hs]
  exact prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono hd hn)

private theorem chen_sum_mobius_rad {n : ℕ} (hn : n≠0) (f : ℕ→ℝ) :
    (∑d∈n.divisors,(ArithmeticFunction.moebius d:ℝ)*f d)=
      ∑d∈(chenRad n).divisors,(ArithmeticFunction.moebius d:ℝ)*f d := by
  classical
  symm
  refine sum_subset (Nat.divisors_subset_of_dvd hn (Nat.prod_primeFactors_dvd n)) (fun d hd hnot=>?_)
  have hns : ¬Squarefree d := fun hs=>hnot (Nat.mem_divisors.mpr ⟨chen_squarefree_divides_rad hn (Nat.dvd_of_mem_divisors hd) hs,(Nat.squarefree_prod_primeFactors n).ne_zero⟩)
  simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hns]

private theorem chen_mobius_complement {n d : ℕ} (hs : Squarefree n) (hd : d∣n) :
    (ArithmeticFunction.moebius (n/d):ℝ)=(ArithmeticFunction.moebius n:ℝ)*(ArithmeticFunction.moebius d:ℝ) := by
  have hmul : d*(n/d)=n := Nat.mul_div_cancel' hd
  have hcop : d.Coprime (n/d) := Nat.coprime_of_squarefree_mul (hmul.symm ▸ hs)
  have hsquare := ArithmeticFunction.moebius_sq_eq_one_of_squarefree (hs.squarefree_of_dvd hd)
  have he := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
  rw [hmul] at he
  exact_mod_cast show ArithmeticFunction.moebius (n/d)=ArithmeticFunction.moebius n*ArithmeticFunction.moebius d from
    calc ArithmeticFunction.moebius (n/d)=1*ArithmeticFunction.moebius (n/d) := by ring
         _=(ArithmeticFunction.moebius d)^2*ArithmeticFunction.moebius (n/d) := by rw [hsquare]
         _=ArithmeticFunction.moebius n*ArithmeticFunction.moebius d := by rw [he]; ring

private theorem chen_divisor_hyperbola (n : ℕ) (f : ℕ→ℝ) :
    (∑d∈n.divisors,f d)=(∑d∈n.divisors.filter (fun d=>d≤n/d),f d)+
      ∑d∈n.divisors.filter (fun d=>d<n/d),f (n/d) := by
  classical
  have he := Nat.sum_div_divisors n (fun d=>if n/d<d then f d else 0)
  have hp : (∑d∈n.divisors,if n/(n/d)<n/d then f (n/d) else 0)=
      ∑d∈n.divisors,if d<n/d then f (n/d) else 0 := by
    apply sum_congr rfl; intro d hd
    rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) (Nat.mem_divisors.mp hd).2]
  rw [sum_filter,sum_filter,←hp,he,←sum_add_distrib]
  apply sum_congr rfl; intro d _
  by_cases h : d≤n/d <;> simp [h,show (n/d<d) ↔ ¬d≤n/d by omega]

def chenHalfDivisors (n : ℕ) (upper : Bool) :=
  (chenRad n).divisors.filter (fun d=>if upper then d<chenRad n/d else d≤chenRad n/d)

def chenOrientedDivisor (n : ℕ) (upper : Bool) (d : ℕ) := if upper then chenRad n/d else d

def chenParityFactor (n : ℕ) (upper : Bool) : ℝ := if upper then (ArithmeticFunction.moebius (chenRad n):ℝ) else 1

private theorem chen_mobius_two_halves {n : ℕ} (hn : n≠0) (f : ℕ→ℝ) :
    (∑d∈n.divisors,(ArithmeticFunction.moebius d:ℝ)*f d)=∑i : Bool,chenParityFactor n i*
      ∑d∈chenHalfDivisors n i,(ArithmeticFunction.moebius d:ℝ)*f (chenOrientedDivisor n i d) := by
  classical
  rw [chen_sum_mobius_rad hn,chen_divisor_hyperbola]
  simp only [Fintype.sum_bool,chenParityFactor,chenHalfDivisors,chenOrientedDivisor,Bool.false_eq_true,ite_false,ite_true,one_mul]
  rw [mul_sum,add_comm]
  congr 1
  apply sum_congr rfl; intro d hd
  rw [chen_mobius_complement (n:=chenRad n) (Nat.squarefree_prod_primeFactors n) (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)]
  ring

theorem chen_two_shift_divisor_hyperbola {q : ℕ} (hq : 0<q) (f : ℕ→ℕ→ℝ) :
    (∑d∈q.divisors,(ArithmeticFunction.moebius d:ℝ)*
      ∑e∈(q+2).divisors,(ArithmeticFunction.moebius e:ℝ)*f d e)=
    ∑i : Bool,∑j : Bool,chenParityFactor q i*chenParityFactor (q+2) j*
      ∑d∈chenHalfDivisors q i,(ArithmeticFunction.moebius d:ℝ)*
      ∑e∈chenHalfDivisors (q+2) j,(ArithmeticFunction.moebius e:ℝ)*f (chenOrientedDivisor q i d) (chenOrientedDivisor (q+2) j e) := by
  classical
  rw [chen_mobius_two_halves hq.ne']
  apply sum_congr rfl; intro i _
  simp_rw [chen_mobius_two_halves (show q+2≠0 by omega)]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro j _
  apply sum_congr rfl; intro d _
  apply sum_congr rfl; intro e _
  ring

private theorem chen_large_radical_cutoff {q d e M : ℕ} (hd : d∈chenHalfDivisors q true) (he : e∈chenHalfDivisors (q+2) true)
    (h₁ : 2*M≤chenRad q) (h₂ : 2*M≤chenRad (q+2)) :
    M<Nat.lcm (chenOrientedDivisor q true d) (chenOrientedDivisor (q+2) true e) := by
  let a := chenRad q / d
  let b := chenRad (q+2) / e
  have had := Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
  have hbe := Nat.dvd_of_mem_divisors (mem_filter.mp he).1
  have hada : d*a=chenRad q := Nat.mul_div_cancel' had
  have hbeb : e*b=chenRad (q+2) := Nat.mul_div_cancel' hbe
  have hda : d<a := (mem_filter.mp hd).2
  have heb : e<b := (mem_filter.mp he).2
  have haq : a∣q := (Nat.div_dvd_of_dvd had).trans (Nat.prod_primeFactors_dvd _)
  have hbq : b∣q+2 := (Nat.div_dvd_of_dvd hbe).trans (Nat.prod_primeFactors_dvd _)
  have hgd : a.gcd b∣2 := (Nat.dvd_add_right ((Nat.gcd_dvd_left a b).trans haq)).mp ((Nat.gcd_dvd_right a b).trans hbq)
  have hg := Nat.le_of_dvd (by decide : 0<2) hgd
  have hmul : 2*M<a*b := by
    rcases le_total a b with h|h
    · exact (h₁.trans_eq hada.symm).trans_lt ((Nat.mul_lt_mul_of_pos_right hda (by omega : 0<a)).trans_le (Nat.mul_le_mul_left a h))
    · have ht := (h₂.trans_eq hbeb.symm).trans_lt ((Nat.mul_lt_mul_of_pos_right heb (by omega : 0<b)).trans_le (Nat.mul_le_mul_left b h))
      simpa only [Nat.mul_comm b a] using ht
  change M<a.lcm b
  by_contra! hh
  exact hmul.not_ge ((Nat.gcd_mul_lcm a b).symm.trans_le (Nat.mul_le_mul hg hh))

theorem chen_small_radical_rows (N T M : ℕ) (hT : 0<T) :
    ((Icc 1 N).filter (fun q=>2*M*T^2<q ∧ chenRad q≤2*M)).card≤N/T := by
  classical
  apply le_trans _ (largeSquares_card N T hT)
  apply card_le_card
  intro q hq
  obtain ⟨hq,hql,hqr⟩ := mem_filter.mp hq
  obtain ⟨hq₀,hqN⟩ := mem_Icc.mp hq
  obtain ⟨a,b,ha,hb,he,hs⟩ := Nat.sq_mul_squarefree_of_pos hq₀
  have had : a∣q := he ▸ dvd_mul_left a (b^2)
  have haR := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.squarefree_prod_primeFactors q).ne_zero) (chen_squarefree_divides_rad (by omega) had hs)
  have hbT : T<b := by
    by_contra! hc
    have hh := Nat.mul_le_mul (Nat.pow_le_pow_left hc 2) (haR.trans hqr)
    rw [he,Nat.mul_comm (T^2)] at hh
    omega
  have hsqd : b^2∣q := he ▸ dvd_mul_right (b^2) a
  have hbn : b≤N := (Nat.le_of_dvd hq₀ ((dvd_pow_self b (by decide : 2≠0)).trans hsqd)).trans hqN
  exact mem_filter.mpr ⟨hq,b,mem_Icc.mpr ⟨by omega,hbn⟩,hsqd⟩

def chenPeriodMask (M c d e : ℕ) : Prop := M<(d.lcm e).lcm c

noncomputable def chenLargeDivisorBlock (k n : ℕ) : ℝ :=
  ∑d∈chenHalfDivisors n true,(ArithmeticFunction.moebius d:ℝ)*(Real.log ((chenRad n/d:ℕ):ℝ))^k

noncomputable def chenHighCell (q M c k j : ℕ) (i h : Bool) : ℝ := by
  classical
  exact ∑d∈chenHalfDivisors q i,(ArithmeticFunction.moebius d:ℝ)*
    ∑e∈chenHalfDivisors (q+2) h,(ArithmeticFunction.moebius e:ℝ)*
      (if chenPeriodMask M c (chenOrientedDivisor q i d) (chenOrientedDivisor (q+2) h e)
       then (Real.log ((chenOrientedDivisor q i d:ℕ):ℝ))^k*(Real.log ((chenOrientedDivisor (q+2) h e:ℕ):ℝ))^j else 0)

noncomputable def chenHighDivisorSum (q M c k j : ℕ) : ℝ := by
  classical
  exact ∑d∈q.divisors,(ArithmeticFunction.moebius d:ℝ)*∑e∈(q+2).divisors,(ArithmeticFunction.moebius e:ℝ)*
    (if chenPeriodMask M c d e then (Real.log (d:ℝ))^k*(Real.log (e:ℝ))^j else 0)

private theorem chen_large_block_exact {q M c : ℕ} (hc : 0<c) (h₁ : 2*M≤chenRad q) (h₂ : 2*M≤chenRad (q+2)) (k j : ℕ) :
    chenHighCell q M c k j true true=chenLargeDivisorBlock k q*chenLargeDivisorBlock j (q+2) := by
  classical
  dsimp only [chenHighCell,chenLargeDivisorBlock]
  rw [sum_mul]
  apply sum_congr rfl; intro d hd
  rw [mul_assoc]; simp_rw [mul_sum]
  apply sum_congr rfl; intro e he
  have hbig := chen_large_radical_cutoff hd he h₁ h₂
  let l := (chenOrientedDivisor q true d).lcm (chenOrientedDivisor (q+2) true e)
  have hl : 0<l := by dsimp only [l]; omega
  have hcut : chenPeriodMask M c (chenOrientedDivisor q true d) (chenOrientedDivisor (q+2) true e) :=
    hbig.trans_le (Nat.le_of_dvd (Nat.lcm_pos hl hc) (Nat.dvd_lcm_left l c))
  rw [if_pos hcut]
  simp only [chenOrientedDivisor,decide_true,ite_true,Bool.true_eq]
  ring

theorem chen_high_period_parities {q M c : ℕ} (hq : 0<q) (hc : 0<c) (h₁ : 2*M≤chenRad q)
    (h₂ : 2*M≤chenRad (q+2)) (k j : ℕ) :
    chenHighDivisorSum q M c k j =
      chenHighCell q M c k j false false+(ArithmeticFunction.moebius (chenRad (q+2)):ℝ)*chenHighCell q M c k j false true+
      (ArithmeticFunction.moebius (chenRad q):ℝ)*chenHighCell q M c k j true false+
      (ArithmeticFunction.moebius (chenRad q):ℝ)*(ArithmeticFunction.moebius (chenRad (q+2)):ℝ)*
        (chenLargeDivisorBlock k q*chenLargeDivisorBlock j (q+2)) := by
  classical
  unfold chenHighDivisorSum
  rw [chen_two_shift_divisor_hyperbola hq]
  change (∑i : Bool,∑h : Bool,chenParityFactor q i*chenParityFactor (q+2) h*chenHighCell q M c k j i h)=_
  simp only [Fintype.sum_bool,chenParityFactor,Bool.false_eq_true,ite_false,ite_true,one_mul,mul_one,chen_large_block_exact hc h₁ h₂]
  ring

-- Expand the square correction before switching complementary divisors in the long periods.

private theorem chen_square_fold_test (Y n : ℕ) (a g : ℕ→ℝ) :
    (∑v∈n.divisors,chenSquareFold Y a v*g v)=
      ∑p∈chenSmallSquareFactors Y n,∑d∈n.divisors,a d*g (d.lcm (p^2)) := by
  classical
  let P := Nat.primesLE Y
  let f (v d p : ℕ) := if d.lcm (p^2)=v then a d*g v else 0
  have hrow (v : ℕ) (hv : v∈n.divisors) : chenSquareFold Y a v*g v=∑d∈n.divisors,∑p∈P,f v d p := by
    dsimp only [chenSquareFold]
    simp_rw [sum_mul,ite_mul,zero_mul]
    apply sum_subset (fun d hd=>Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hd).trans (Nat.dvd_of_mem_divisors hv),(Nat.mem_divisors.mp hv).2⟩)
    intro d _ hnot
    apply sum_eq_zero; intro p _
    change (if d.lcm (p^2)=v then a d*g v else 0)=0
    apply ite_eq_right
    intro he; exact hnot (Nat.mem_divisors.mpr ⟨he ▸ Nat.dvd_lcm_left d (p^2),(Nat.pos_of_mem_divisors hv).ne'⟩)
  have hlast (d : ℕ) (hd : d∈n.divisors) (p : ℕ) :
      (∑v∈n.divisors,f v d p)= (if p^2∣n then a d*g (d.lcm (p^2)) else 0) := by
    have hne : n≠0 := (Nat.mem_divisors.mp hd).2
    simp [f,eq_comm,Nat.lcm_dvd_iff,Nat.dvd_of_mem_divisors hd,hne]
  rw [sum_congr rfl hrow]
  have hflip (v : ℕ) : (∑d∈n.divisors,∑p∈P,f v d p)=∑p∈P,∑d∈n.divisors,f v d p := sum_comm
  rw [sum_congr rfl (fun v _=>hflip v),sum_comm (s:=n.divisors) (t:=P)]
  apply Eq.trans _ (sum_filter (s:=P) (p:=fun p=>p^2∣n) (fun p=>∑d∈n.divisors,a d*g (d.lcm (p^2)))).symm
  apply sum_congr rfl; intro p _
  rw [sum_comm]
  simp_rw [sum_congr rfl (fun d hd=>hlast d hd p)]
  by_cases h : p^2∣n <;> simp [h]

noncomputable def chenJointDivisorTest (q : ℕ) (a b : ℕ→ℝ) (f : ℕ→ℕ→ℝ) : ℝ :=
  ∑d∈q.divisors,a d*∑e∈(q+2).divisors,b e*f d e

private theorem chen_square_fold_joint_left (Y q : ℕ) (a b : ℕ→ℝ) (f : ℕ→ℕ→ℝ) :
    chenJointDivisorTest q (chenSquareFold Y a) b f =
      ∑p∈chenSmallSquareFactors Y q,chenJointDivisorTest q a b (fun d e=>f (d.lcm (p^2)) e) := by
  apply chen_square_fold_test

private theorem chen_square_fold_joint_right (Y q : ℕ) (a b : ℕ→ℝ) (f : ℕ→ℕ→ℝ) :
    chenJointDivisorTest q a (chenSquareFold Y b) f =
      ∑p∈chenSmallSquareFactors Y (q+2),chenJointDivisorTest q a b (fun d e=>f d (e.lcm (p^2))) := by
  dsimp only [chenJointDivisorTest]
  simp_rw [chen_square_fold_test,mul_sum]
  rw [sum_comm]

noncomputable def chenHighSquareCorrected (Y M q k j : ℕ) : ℝ :=
  let f (d e : ℕ) : ℝ := if M<d.lcm e then 1 else 0
  let a := chenMobiusLog k
  let b := chenMobiusLog j
  chenJointDivisorTest q a b f-chenJointDivisorTest q (chenSquareFold Y a) b f-chenJointDivisorTest q a (chenSquareFold Y b) f

theorem chen_true_high_square_periods (Y M q k j : ℕ) :
    chenHighSquareCorrected Y M q k j=chenHighDivisorSum q M 1 k j-
      (∑p∈chenSmallSquareFactors Y q,chenHighDivisorSum q M (p^2) k j)-
      ∑p∈chenSmallSquareFactors Y (q+2),chenHighDivisorSum q M (p^2) k j := by
  classical
  have he (c : ℕ) :
      chenJointDivisorTest q (chenMobiusLog k) (chenMobiusLog j) (fun d e=>if M<(d.lcm e).lcm c then 1 else 0)=
        chenHighDivisorSum q M c k j := by
    dsimp only [chenJointDivisorTest,chenMobiusLog,chenHighDivisorSum,chenPeriodMask]
    apply sum_congr rfl; intro d _
    rw [mul_assoc,mul_sum]
    congr 1
    apply sum_congr rfl; intro e _
    by_cases h : M<(d.lcm e).lcm c <;> simp only [h,ite_true,ite_false,mul_one,mul_zero] <;> ring
  dsimp only [chenHighSquareCorrected]
  rw [chen_square_fold_joint_left,chen_square_fold_joint_right,←he 1]
  simp only [Nat.lcm_one_right]
  congr 1
  · congr 1
    apply sum_congr rfl; intro p _
    rw [←he (p^2)]
    congr 1; funext d e
    rw [Nat.lcm_assoc,Nat.lcm_comm (p^2) e,←Nat.lcm_assoc]
  · apply sum_congr rfl; intro p _
    rw [←he (p^2)]
    congr 1; funext d e
    rw [Nat.lcm_assoc]

-- Small radicals require a large square divisor outside a short initial interval.

def chenBadRadicalRows (N M : ℕ) : Finset ℕ :=
  (range (N+1)).filter (fun q=>chenRad q<2*M ∨ chenRad (q+2)<2*M)

theorem chen_bad_radical_count (N M T : ℕ) (hT : 0<T) :
    (chenBadRadicalRows N M).card ≤ 2*M*T^2+1+2*((N+2)/T) := by
  classical
  let C := 2*M*T^2
  let B := (Icc 1 (N+2)).filter (fun q=>C<q ∧ chenRad q≤2*M)
  let V := (range (N+1)).filter (fun q=>q+2∈B)
  have hB : B.card≤(N+2)/T := chen_small_radical_rows _ _ _ hT
  have hV : V.card≤B.card := by
    apply card_le_card_of_injOn (fun q:ℕ=>q+2)
    · intro q h; exact (mem_filter.mp h).2
    · intro q _ r _ h; dsimp only at h; omega
  have hsub : chenBadRadicalRows N M ⊆ (range (C+1) ∪ B) ∪ V := by
    intro q hq
    obtain ⟨hq,hr⟩ := mem_filter.mp hq
    have hN := mem_range.mp hq
    by_cases hc : q≤C
    · exact mem_union_left _ (mem_union_left _ (mem_range.mpr (by omega)))
    rcases hr with h|h
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by omega,by omega⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hq,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by omega,by omega⟩⟩)
  have hh := (card_le_card hsub).trans (card_union_le ..)
  have hj := card_union_le (range (C+1)) B
  rw [card_range] at hj
  change _≤C+1+2*((N+2)/T)
  omega

private theorem chen_sparse_row_energy {A H B : ℕ} (hA : H≤A+1) (S : Finset ℕ) (w : Fin B→Fin H→ℂ)
    (L : ℝ) (hL : 0≤L) (hw : ∀u i,‖w u i‖≤L)
    (hoff : ∀u i,A+u.val-i.val∉S → w u i=0) :
    (∑u : Fin B,‖∑i : Fin H,w u i‖^2)≤(H:ℝ)^2*S.card*L^2 := by
  classical
  let f (u : Fin B) (i : Fin H) : ℝ := if A+u.val-i.val∈S then L^2 else 0
  have hrow (u : Fin B) : ‖∑i : Fin H,w u i‖^2≤H*∑i : Fin H,f u i := by
    have hcs := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le univ (w u)) 2).trans sq_sum_le_card_mul_sum_sq
    simp only [card_univ,Fintype.card_fin] at hcs
    apply hcs.trans (mul_le_mul_of_nonneg_left (sum_le_sum (fun i _=>?_)) (Nat.cast_nonneg H))
    dsimp only [f]
    by_cases h : A+u.val-i.val∈S
    · simpa only [h,ite_true] using pow_le_pow_left₀ (norm_nonneg _) (hw u i) 2
    · simp [h,hoff u i h]
  have hcol (i : Fin H) : (∑u : Fin B,f u i) ≤ S.card*L^2 := by
    let T := (univ : Finset (Fin B)).filter (fun u=>A+u.val-i.val∈S)
    have hcard : T.card≤S.card := by
      apply card_le_card_of_injOn (fun u : Fin B=>A+u.val-i.val)
      · intro u hu; exact (mem_filter.mp hu).2
      · intro u _ v _ he
        apply Fin.ext; dsimp only at he; have := i.isLt; omega
    change (∑u : Fin B,if A+u.val-i.val∈S then L^2 else 0) ≤ _
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard : (T.card:ℝ)≤(S.card:ℝ)) (sq_nonneg _)
  have hsum := sum_le_sum (s:=univ) (fun u _=>hrow u)
  rw [←mul_sum,sum_comm] at hsum
  apply hsum.trans ((mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) (fun i _=>hcol i)) (Nat.cast_nonneg H)).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

theorem chen_radical_exceptional_energy {v N M A H : ℕ} (hv : 2≤v) (hN : N+2≤4*v^96) (hM : M≤v^64)
    (hH : H≤v^48) (hA : H≤A+1) (w : Fin (v^96)→Fin H→ℂ) (L : ℝ) (hL : 0≤L)
    (hw : ∀u i,‖w u i‖≤L*(v:ℝ)^2)
    (hoff : ∀u i,A+u.val-i.val∉chenBadRadicalRows N M → w u i=0) :
    (∑u : Fin (v^96),‖∑i : Fin H,w u i‖^2)≤12*L^2*(v:ℝ)^186 := by
  let S := chenBadRadicalRows N M
  have hv₁ : 1≤v := by omega
  have hv₀ : 0<v := by omega
  have hB := chen_bad_radical_count N M (v^10) (pow_pos hv₀ _)
  have hcu : 2*M*(v^10)^2≤2*v^84 := by
    calc 2*M*(v^10)^2≤2*v^64*(v^10)^2 := by gcongr
         _=2*v^84 := by ring
  have hd : (N+2)/v^10≤4*v^86 := by
    apply (Nat.div_le_div_right hN).trans_eq
    rw [show 4*v^96=(4*v^86)*v^10 by ring,Nat.mul_div_cancel _ (pow_pos hv₀ _)]
  have hB₀ : S.card≤12*v^86 := by
    dsimp only [S]
    have hpow := pow_le_pow_right₀ hv₁ (by decide : 84≤86)
    have h1 : 1≤v^86 := one_le_pow₀ hv₁; omega
  have hE := chen_sparse_row_energy hA S w (L*(v:ℝ)^2) (mul_nonneg hL (sq_nonneg _)) hw hoff
  have hbR : (S.card:ℝ)≤12*(v:ℝ)^86 := by exact_mod_cast hB₀
  have hhR : (H:ℝ)≤(v:ℝ)^48 := by exact_mod_cast hH
  apply hE.trans
  calc (H:ℝ)^2*(S.card:ℝ)*(L*(v:ℝ)^2)^2≤((v:ℝ)^48)^2*(12*(v:ℝ)^86)*(L*(v:ℝ)^2)^2 := by gcongr
       _ = 12*L^2*(v:ℝ)^186 := by ring

theorem chen_radical_high_exceptional_energy {v N M A H : ℕ} (hv : 2≤v) (hN : N+2≤4*v^96) (hM : M≤v^71)
    (hH : H≤v^48) (hA : H≤A+1) (w : Fin (v^96)→Fin H→ℂ) (L : ℝ) (hL : 0≤L)
    (hw : ∀u i,‖w u i‖≤L*(v:ℝ)^2)
    (hoff : ∀u i,A+u.val-i.val∉chenBadRadicalRows N M → w u i=0) :
    (∑u : Fin (v^96),‖∑i : Fin H,w u i‖^2)≤12*L^2*(v:ℝ)^188 := by
  let S := chenBadRadicalRows N M
  have hv₁ : 1≤v := by omega
  have hv₀ : 0<v := by omega
  have hB := chen_bad_radical_count N M (v^8) (pow_pos hv₀ _)
  have hcu : 2*M*(v^8)^2≤2*v^87 := by
    calc 2*M*(v^8)^2≤2*v^71*(v^8)^2 := by gcongr
         _=2*v^87 := by ring
  have hd : (N+2)/v^8≤4*v^88 := by
    apply (Nat.div_le_div_right hN).trans_eq
    rw [show 4*v^96=(4*v^88)*v^8 by ring,Nat.mul_div_cancel _ (pow_pos hv₀ _)]
  have hB₀ : S.card≤12*v^88 := by
    dsimp only [S]
    have hpow := pow_le_pow_right₀ hv₁ (by decide : 87≤88)
    have h1 : 1≤v^88 := one_le_pow₀ hv₁; omega
  have hE := chen_sparse_row_energy hA S w (L*(v:ℝ)^2) (mul_nonneg hL (sq_nonneg _)) hw hoff
  have hbR : (S.card:ℝ)≤12*(v:ℝ)^88 := by exact_mod_cast hB₀
  have hhR : (H:ℝ)≤(v:ℝ)^48 := by exact_mod_cast hH
  apply hE.trans
  calc (H:ℝ)^2*(S.card:ℝ)*(L*(v:ℝ)^2)^2≤((v:ℝ)^48)^2*(12*(v:ℝ)^88)*(L*(v:ℝ)^2)^2 := by gcongr
       _ = 12*L^2*(v:ℝ)^188 := by ring

-- Retain a power saving with periods beyond the initial v^64 cutoff.

open private cofactor_short_height from Conjectures.Goldbach.ChenShortTargetWindow

theorem chen_joint_complete_minor : ∀ᶠ v : ℕ in atTop,∀ q A H M : ℕ,∀ [NeZero q],
    ∀ χ : (ZMod q)ˣ,∀ ξ : ℂ,‖ξ‖=1 → ‖ξ-ZMod.stdAddChar (-(χ:ZMod q))‖≤1/(v:ℝ)^48 →
    v^4≤q → q≤v^44 → 0<M → M≤v^71 → H≤A+1 → v^48≤2*H → H≤v^48 →
    ∀ a c : ℕ→ℂ,(∀ p∈periodPairs M,‖a p.1*c p.2‖≤4) →
    (∑u : Fin (v^96),‖∑i : Fin H,ξ^i.val*periodSum M a c (A+u.val-i.val)‖^2)≤5000000*(v:ℝ)^191 := by
  classical
  filter_upwards [cofactor_short_height,eventually_ge_atTop (2:ℕ)] with v hv hv₂
  intro q A H M _ χ ξ hξ hclose hq hq' hM₀ hM hA hlo hH a c hw
  let T := (v:ℝ)^(1/32:ℝ)
  let s := (v:ℝ)/4
  let b := Nat.log 2 (v^3)
  let Q : ℕ := 2^b
  let C := 4*(2*T)*(harmonic M:ℝ)
  let V := Nat.log 2 M+1
  have hv₀ : 0<v := by omega
  have hrv : (0:ℝ)<v := by exact_mod_cast hv₀
  have hr : (1:ℝ)≤v := by exact_mod_cast (show 1≤v by omega)
  have hT : 1≤T := Real.one_le_rpow hr (by norm_num)
  have hT₀ : 0≤T := by linarith
  have hmono (i j : ℕ) (h : i≤j) : v^i≤v^j := Nat.pow_le_pow_right hv₀ h
  have hmon (i j : ℕ) (h : i≤j) : (v:ℝ)^i≤(v:ℝ)^j := pow_le_pow_right₀ hr h
  have hTpow (j : ℕ) (hj : j≤32) : T^j≤(v:ℝ) := by
    change ((v:ℝ)^(1/32:ℝ))^j≤(v:ℝ)
    rw [←Real.rpow_natCast,←Real.rpow_mul hrv.le]
    calc (v:ℝ)^((1/32:ℝ)*(j:ℝ)) ≤ (v:ℝ)^(1:ℝ) := by
           apply Real.rpow_le_rpow_of_exponent_le hr
           have hh : (j:ℝ)≤32 := by exact_mod_cast hj
           linarith
         _ = _ := Real.rpow_one _
  have hQ : Q≤v^3 := Nat.pow_log_le_self 2 (pow_ne_zero _ hv₀.ne')
  have hQ₂ : v^3≤2*Q := by
    have hh := (Nat.lt_pow_succ_log_self (by decide : 1<2) (v^3)).le; rw [pow_succ] at hh; exact hh.trans_eq (Nat.mul_comm ..)
  have hQr : (Q:ℝ)≤(v:ℝ)^3 := by exact_mod_cast hQ
  have hm := hM.trans (hmono 71 100 (by decide))
  have hτ (l : ℕ) (hl : l∈Ioc 0 M) : (l.divisors.card:ℝ)≤T := (hv l ((mem_Ioc.mp hl).2.trans hm)).1
  have hlM : Real.log M≤T := (hv M hm).2
  have hhM : (harmonic M:ℝ)≤2*T := (harmonic_le_one_add_log M).trans (by linarith)
  have hhM₂ : 1+(harmonic (M^2):ℝ)≤4*T := by
    have h := harmonic_le_one_add_log (M^2); rw [Nat.cast_pow,Real.log_pow] at h; norm_num at h; linarith
  have hhQ₂ : (harmonic (Q^2):ℝ)≤2*T := (harmonic_le_one_add_log _).trans (by
    have hh : Q^2≤v^100 := (Nat.pow_le_pow_left hQ 2).trans ((show (v^3)^2=v^6 by ring).le.trans (hmono _ _ (by decide)))
    have := (hv (Q^2) hh).2; linarith)
  have hV : (V:ℝ)≤3*T := by
    have h₂ := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    have hp : (2:ℝ)^(Nat.log 2 M)≤M := by exact_mod_cast Nat.pow_log_le_self 2 hM₀.ne'
    have hh := Real.log_le_log (by positivity) hp
    rw [Real.log_pow] at hh; dsimp only [V]; push_cast
    have h₂' : (1:ℝ)/2≤Real.log 2 := by norm_num at h₂ ⊢; exact h₂
    linarith only [hh,mul_le_mul_of_nonneg_left h₂' (Nat.cast_nonneg (Nat.log 2 M) (α:=ℝ)),hlM,hT]
  have hs : 0 ≤ s := by dsimp only [s]; positivity
  have hsQ : s≤(Q:ℝ) := by
    have h : (v:ℝ)^3≤2*(Q:ℝ) := by exact_mod_cast hQ₂
    have hx : (v:ℝ)≤(v:ℝ)^3 := by simpa only [pow_one] using hmon 1 3 (by decide)
    dsimp only [s]; linarith
  have hsq : s^2=(v:ℝ)^2/16 := by dsimp only [s]; ring
  have hH' : (H:ℝ)≤(v:ℝ)^48 := by exact_mod_cast hH
  have hl : (v:ℝ)^48≤2*(H:ℝ) := by exact_mod_cast hlo
  have hqR : (q:ℝ)≤(v:ℝ)^44 := by exact_mod_cast hq'
  have he := chen_twisted_joint_period_mean A (v^96) H M b q χ a c ξ hξ hA 4 T s (by norm_num) hT₀ hs hτ hw
    (hQ.trans ((hmono 3 4 (by decide)).trans hq)) (by
      have h₂ : (2:ℝ)^b≤(v:ℝ)^3 := by exact_mod_cast hQ
      calc _ ≤ (v:ℝ)^44*(v:ℝ)^3*(1/(v:ℝ)^48) := by gcongr
           _ ≤ 1 := by rw [mul_one_div,div_le_one (by positivity)]; exact (show (v:ℝ)^44*v^3=(v:ℝ)^47 by ring).le.trans (hmon _ _ (by decide)))
    hsQ (by rw [hsq,Nat.cast_pow]; linarith only [hmon 2 96 (by decide),pow_nonneg hrv.le 96])
    (by rw [hsq]; linarith only [hl,hmon 2 48 (by decide),pow_nonneg hrv.le 48])
    (by
      have h₁ : (M:ℝ)≤(v:ℝ)^71 := by exact_mod_cast hM
      rw [hsq,Nat.cast_pow]
      calc _ ≤ ((v:ℝ)^71)^2*((v:ℝ)^2/16) := by gcongr
           _ = (v:ℝ)^96*((v:ℝ)^48/16) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg H (α:=ℝ)]) (by positivity))
  have hC : C≤16*T^2 := (mul_le_mul_of_nonneg_left hhM (show 0≤4*(2*T) by positivity)).trans_eq (by ring)
  have hnC : 0 ≤ C := mul_nonneg (by positivity) (harmonic_real_nonneg _)
  have hL : (v:ℝ)^96+(Q:ℝ)^2*(harmonic (Q^2):ℝ)≤3*(v:ℝ)^96 := by
    have hT' : T≤(v:ℝ) := by simpa only [pow_one] using hTpow 1 (by decide)
    have h₀ := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hQr 2) (hhQ₂.trans (mul_le_mul_of_nonneg_left hT' (by norm_num : (0:ℝ)≤2))) (harmonic_real_nonneg _) (by positivity)
    nlinarith only [h₀,hmon 7 96 (by decide)]
  let F := ∑u : Fin (v^96),‖∑i : Fin H,ξ^i.val*periodSum M a c (A+u.val-i.val)‖^2
  change F*s^2≤2*(((v^96:ℕ):ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*Q^2*(C*q)^2*s^2+
      2*(V:ℝ)^2*(4*((v^96:ℕ):ℝ)*(C*(1+(harmonic (M^2):ℝ))*H)^2) at he
  rw [Nat.cast_pow,hsq] at he
  have hn := harmonic_real_nonneg (M^2)
  have hlow : 2*((v:ℝ)^96+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(Q:ℝ)^2*(C*q)^2*((v:ℝ)^2/16)≤
      96*(v:ℝ)^193 := calc
    _ ≤ 2*(3*(v:ℝ)^96)*((v:ℝ)^3)^2*(16*T^2*(v:ℝ)^44)^2*((v:ℝ)^2/16) := by gcongr
    _ = 96*(v:ℝ)^192*T^4 := by ring
    _ ≤ 96*(v:ℝ)^192*(v:ℝ) := by gcongr; exact hTpow 4 (by decide)
    _ = _ := by ring
  have hhi : 2*(V:ℝ)^2*(4*(v:ℝ)^96*(C*(1+(harmonic (M^2):ℝ))*H)^2)≤294912*(v:ℝ)^193 := calc
    _ ≤ 2*(3*T)^2*(4*(v:ℝ)^96*(16*T^2*(4*T)*(v:ℝ)^48)^2) := by gcongr
    _ = 294912*(v:ℝ)^192*T^8 := by ring
    _ ≤ 294912*(v:ℝ)^192*(v:ℝ) := by gcongr; exact hTpow 8 (by decide)
    _ = _ := by ring
  apply le_of_mul_le_mul_right (a:=(v:ℝ)^2/16) _ (by positivity)
  change F*((v:ℝ)^2/16)≤_
  apply he.trans ((add_le_add hlow hhi).trans ?_)
  nlinarith only [hmon 193 193 (by decide),pow_nonneg hrv.le 193]

theorem chen_threequarter_joint_period : ∀ᶠ v : ℕ in atTop,∀ q A H M : ℕ,∀ [NeZero q],
    ∀ χ : (ZMod q)ˣ,∀ ξ : ℂ,‖ξ‖=1 → ‖ξ-ZMod.stdAddChar (-(χ:ZMod q))‖≤1/(v:ℝ)^48 →
    v^8≤q → q≤v^32 → 0<M → M≤v^71 → H≤A+1 → v^48≤2*H → H≤v^48 →
    ∀ a c : ℕ→ℂ,(∀ p∈periodPairs M,‖a p.1*c p.2‖≤4) →
    (∑u : Fin (v^96),‖∑i : Fin H,ξ^i.val*periodSum M a c (A+u.val-i.val)‖^2)≤5000000*(v:ℝ)^191 := by
  filter_upwards [chen_joint_complete_minor,eventually_ge_atTop (1:ℕ)] with v h hv
  intro q A H M _ χ ξ hξ he hq hq' hM hM' hA hH hH'
  exact h q A H M χ ξ hξ he ((Nat.pow_le_pow_right hv (by decide : 4≤8)).trans hq)
    (hq'.trans (Nat.pow_le_pow_right hv (by decide : 32≤44))) hM hM' hA hH hH'

noncomputable def chenHarmanPeriodRow (M N Y k j : ℕ) (f g : Bool) (n : ℕ) : ℂ :=
  periodSum M (fun d=>(chenNormalizedDivisor N Y k f d:ℂ)) (fun e=>(chenNormalizedDivisor N Y j g e:ℂ)) n

theorem chen_harman_threequarter_period : ∀ᶠ v : ℕ in atTop,∀ q A H M N Y k j : ℕ,∀ [NeZero q],
    ∀ χ : (ZMod q)ˣ,∀ ξ : ℂ,‖ξ‖=1 → ‖ξ-ZMod.stdAddChar (-(χ:ZMod q))‖≤1/(v:ℝ)^48 →
    v^8≤q → q≤v^32 → 0<M → M≤v^71 → H≤A+1 → v^48≤2*H → H≤v^48 → M≤N → 2≤N →
    ∀ f g : Bool,
    (∑u : Fin (v^96),‖∑i : Fin H,ξ^i.val*chenHarmanPeriodRow M N Y k j f g (A+u.val-i.val)‖^2)
      ≤5000000*(v:ℝ)^191 := by
  filter_upwards [chen_threequarter_joint_period] with v hv
  intro q A H M N Y k j _ χ ξ hξ hξ' hq hq' hM hMv hA hH hH' hN hN' f g
  apply hv q A H M χ ξ hξ hξ' hq hq' hM hMv hA hH hH'
  intro p hp
  obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hp).1
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  exact (mul_le_mul (chen_normalized_divisor_height hN' (mem_Icc.mp h₁).1 ((mem_Icc.mp h₁).2.trans hN) f)
    (chen_normalized_divisor_height hN' (mem_Icc.mp h₂).1 ((mem_Icc.mp h₂).2.trans hN) g) (abs_nonneg _) (by norm_num)).trans (by norm_num)

private theorem chen_sum_sub_energy {ι : Type*} [Fintype ι] (x y : ι→ℂ) :
    (∑u,‖x u-y u‖^2)≤2*((∑u,‖x u‖^2)+∑u,‖y u‖^2) := by
  have hpt (u : ι) : ‖x u-y u‖^2≤2*(‖x u‖^2+‖y u‖^2) :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le ..) 2).trans (by nlinarith only [sq_nonneg (‖x u‖-‖y u‖)])
  exact (sum_le_sum (fun u _=>hpt u)).trans_eq (by rw [←mul_sum,sum_add_distrib])

theorem chen_harman_high_annulus : ∀ᶠ v : ℕ in atTop,∀ q A H N Y k j : ℕ,∀ [NeZero q],
    ∀ χ : (ZMod q)ˣ,∀ ξ : ℂ,‖ξ‖=1 → ‖ξ-ZMod.stdAddChar (-(χ:ZMod q))‖≤1/(v:ℝ)^48 →
    v^8≤q → q≤v^32 → H≤A+1 → v^48≤2*H → H≤v^48 → v^71≤N → 2≤N →
    ∀ f g : Bool,
    (∑u : Fin (v^96),‖∑i : Fin H,ξ^i.val*(chenHarmanPeriodRow (v^71) N Y k j f g (A+u.val-i.val)-
      chenHarmanPeriodRow (v^64) N Y k j f g (A+u.val-i.val))‖^2)≤20000000*(v:ℝ)^191 := by
  filter_upwards [chen_harman_threequarter_period,eventually_ge_atTop (1:ℕ)] with v hv hv₁
  intro q A H N Y k j _ χ ξ hξ hξ' hq hq' hA hH hH' hN hN' f g
  have hv₀ : 0<v := by omega
  have hpow := Nat.pow_le_pow_right hv₀ (by decide : 64≤71)
  have hp (M : ℕ) (hM : 0<M) (h : M≤v^71) := hv q A H M N Y k j χ ξ hξ hξ' hq hq' hM h hA hH hH' (h.trans hN) hN' f g
  have h₁ := hp _ (pow_pos hv₀ 71) le_rfl
  have h₂ := hp _ (pow_pos hv₀ 64) hpow
  simp_rw [mul_sub,sum_sub_distrib]
  exact (chen_sum_sub_energy ..).trans (by linarith only [h₁,h₂])

-- The six long-period pieces have height controlled by the product of the two divisor counts.

private theorem chen_joint_test_bound (q : ℕ) (a b : ℕ→ℝ) (f : ℕ→ℕ→ℝ) (U V : ℝ)
    (hU : 0≤U) (hV : 0≤V) (ha : ∀d∈q.divisors,|a d|≤U) (hb : ∀e∈(q+2).divisors,|b e|≤V)
    (hf : ∀d e,|f d e|≤1) :
    |chenJointDivisorTest q a b f|≤(q.divisors.card:ℝ)*(q+2).divisors.card*U*V := by
  unfold chenJointDivisorTest
  apply (abs_sum_le_sum_abs ..).trans
  have hrow (d : ℕ) : |∑e∈(q+2).divisors,b e*f d e|≤(q+2).divisors.card*V := by
    apply (abs_sum_le_sum_abs ..).trans
    have he (e : ℕ) (h : e∈(q+2).divisors) : |b e*f d e|≤V := by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (hf d e)).trans (hb e h)
    exact (sum_le_sum he).trans_eq (by rw [sum_const,nsmul_eq_mul])
  have hd (d : ℕ) (h : d∈q.divisors) : |a d*∑e∈(q+2).divisors,b e*f d e|≤U*((q+2).divisors.card*V) := by
    rw [abs_mul]; exact mul_le_mul (ha d h) (hrow d) (abs_nonneg _) hU
  exact (sum_le_sum hd).trans_eq (by rw [sum_const,nsmul_eq_mul]; ring)

private theorem chen_corrected_high_height {N q : ℕ} (hN : q+2≤N) (Y M k j : ℕ) :
    |chenHighSquareCorrected Y M q k j|≤5*(q.divisors.card:ℝ)*(q+2).divisors.card*(Real.log (N:ℝ))^(k+j) := by
  let f (d e : ℕ) : ℝ := if M<d.lcm e then 1 else 0
  let D := q.divisors
  let E := (q+2).divisors
  let K := (Real.log (N:ℝ))^k
  let J := (Real.log (N:ℝ))^j
  have hK : 0≤K := pow_nonneg (Real.log_natCast_nonneg _) _
  have hJ : 0≤J := pow_nonneg (Real.log_natCast_nonneg _) _
  have hf (d e : ℕ) : |f d e|≤1 := by dsimp only [f]; split <;> norm_num
  have hu {m : ℕ} (hm : m≤N) (t : ℕ) (d : ℕ) (hd : d∈m.divisors) :
      |chenMobiusLog t d|≤(Real.log (N:ℝ))^t := chen_log_normal_height _ _ _ (Nat.pos_of_mem_divisors hd)
        ((Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.dvd_of_mem_divisors hd)).trans hm)
  have hf' {m : ℕ} (hm : m≤N) (t : ℕ) (d : ℕ) (hd : d∈m.divisors) :
      |chenSquareFold Y (chenMobiusLog t) d|≤2*(Real.log (N:ℝ))^t := chen_square_log_height _ _ _ _
        ((Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.dvd_of_mem_divisors hd)).trans hm)
  let a := chenMobiusLog k
  let b := chenMobiusLog j
  have hqN : q≤N := by omega
  have h₁ := chen_joint_test_bound q a b f K J hK hJ (hu hqN k) (hu hN j) hf
  have h₂ := chen_joint_test_bound q (chenSquareFold Y a) b f (2*K) J (by positivity) hJ (hf' hqN k) (hu hN j) hf
  have h₃ := chen_joint_test_bound q a (chenSquareFold Y b) f K (2*J) hK (by positivity) (hu hqN k) (hf' hN j) hf
  change |chenJointDivisorTest q a b f-chenJointDivisorTest q (chenSquareFold Y a) b f-chenJointDivisorTest q a (chenSquareFold Y b) f|≤_
  rw [pow_add]
  apply (abs_sub ..).trans
  apply (add_le_add ((abs_sub ..).trans (add_le_add h₁ h₂)) h₃).trans_eq
  change _=5*(q.divisors.card:ℝ)*(q+2).divisors.card*(K*J)
  ring

noncomputable def chenHarmanHigh (N Y M q : ℕ) : ℝ :=
  (2*Real.log ((q+2:ℕ):ℝ)*chenHighSquareCorrected Y M q 1 1-chenHighSquareCorrected Y M q 1 2)/(Real.log (N:ℝ))^3

private theorem chen_harman_high_height {N q : ℕ} (hN : q+2≤N) (Y M : ℕ) :
    |chenHarmanHigh N Y M q|≤15*(q.divisors.card:ℝ)*(q+2).divisors.card := by
  let L := Real.log (N:ℝ)
  let T := (q.divisors.card:ℝ)*(q+2).divisors.card
  have hL : 0<L := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have ht : 0≤T := by dsimp only [T]; positivity
  have hlq : Real.log ((q+2:ℕ):ℝ)≤L := Real.log_le_log (by positivity) (by exact_mod_cast hN)
  have h₁ := chen_corrected_high_height hN Y M 1 1
  have h₂ := chen_corrected_high_height hN Y M 1 2
  have h₃ := mul_le_mul (mul_le_mul_of_nonneg_left hlq (by norm_num : (0:ℝ)≤2)) h₁ (abs_nonneg _) (by positivity : 0≤2*L)
  unfold chenHarmanHigh
  rw [abs_div,abs_of_pos (pow_pos hL _)]
  apply (div_le_iff₀ (pow_pos hL _)).mpr
  apply (abs_sub ..).trans
  rw [abs_mul,abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) (Real.log_natCast_nonneg _))]
  apply (add_le_add h₃ h₂).trans_eq
  dsimp only [L]; ring


-- Low periods, high periods, and the contribution of small radicals.

noncomputable def chenJointLow (q M : ℕ) (a b : ℕ→ℝ) : ℝ :=
  chenJointDivisorTest q a b (fun d e=>if d.lcm e≤M then 1 else 0)

noncomputable def chenLowSquareCorrected (Y M q k j : ℕ) : ℝ :=
  let a := chenMobiusLog k
  let b := chenMobiusLog j
  chenJointLow q M a b-chenJointLow q M (chenSquareFold Y a) b-chenJointLow q M a (chenSquareFold Y b)

noncomputable def chenHarmanLow (N Y M q : ℕ) : ℝ :=
  (2*Real.log ((q+2:ℕ):ℝ)*chenLowSquareCorrected Y M q 1 1-chenLowSquareCorrected Y M q 1 2)/(Real.log (N:ℝ))^3

private theorem chen_full_period_split (q M : ℕ) (a b : ℕ→ℝ) :
    chenDivisorProduct a b q=chenJointLow q M a b+
      chenJointDivisorTest q a b (fun d e=>if M<d.lcm e then 1 else 0) := by
  dsimp only [chenDivisorProduct,chenJointLow,chenJointDivisorTest]
  rw [sum_mul,←sum_add_distrib]
  apply sum_congr rfl; intro d _
  rw [←mul_add,←sum_add_distrib]
  congr 1
  apply sum_congr rfl;intro e _
  by_cases h : d.lcm e≤M
  · simp [h,not_lt.mpr h]
  · simp [h,lt_of_not_ge h]

theorem chen_harman_low_high_exact (N Y M q : ℕ) :
    chenHarmanMinorant N Y q=chenHarmanLow N Y M q+chenHarmanHigh N Y M q := by
  rw [chen_harman_divisor_expansion]
  dsimp only [chenSquareCorrectedProduct,chenHarmanHigh,chenHarmanLow,chenHighSquareCorrected,chenLowSquareCorrected]
  simp_rw [chen_full_period_split q M]
  ring

private theorem chen_normalized_period_eq {q M : ℕ} (hq : 0<q) (a b : ℕ→ℝ) (K J : ℝ) :
    periodSum M (fun d=>((a d/K:ℝ):ℂ)) (fun e=>((b e/J:ℝ):ℂ)) q =
      ((chenJointLow q M a b/(K*J):ℝ):ℂ) := by
  classical
  rw [small_period_exact _ _ hq,sum_filter,divisorPairs,sum_product]
  dsimp only [chenJointLow,chenJointDivisorTest]
  rw [sum_div]; push_cast
  apply sum_congr rfl; intro d _
  rw [mul_sum,sum_div]
  apply sum_congr rfl;intro e _
  by_cases h : d.lcm e≤M <;> simp [h,div_eq_mul_inv,mul_inv_rev] <;> ring

private theorem chen_harman_bad_rows {v N A H M : ℕ} (hv : 2≤v) (hN : A+v^96+2≤4*v^96) (hM : M≤v^71)
    (hH : H≤v^48) (hA : H≤A+1) (Y : ℕ) (ξ : ℂ) (hξ : ‖ξ‖=1) (hupper : A+v^96+2≤N)
    (ht : ∀m≤A+v^96+2,(m.divisors.card:ℝ)≤v) :
    (∑u : Fin (v^96),‖∑i : Fin H,let q := A+u.val-i.val
      if q∈chenBadRadicalRows (A+v^96) M then ξ^i.val*(chenHarmanHigh N Y M q:ℂ) else 0‖^2) ≤2700*(v:ℝ)^188 := by
  classical
  let S := chenBadRadicalRows (A+v^96) M
  let w (u : Fin (v^96)) (i : Fin H) : ℂ :=
    let q := A+u.val-i.val
    if q∈S then ξ^i.val*(chenHarmanHigh N Y M q:ℂ) else 0
  have h := chen_radical_high_exceptional_energy hv hN hM hH hA w 15 (by norm_num)
    (fun u i=>by
      let q := A+u.val-i.val
      have hq : q+2≤A+v^96+2 := by dsimp only [q]; have := u.isLt; omega
      dsimp only [w]
      split
      · rw [norm_mul,norm_pow,hξ,one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs]
        have hh := chen_harman_high_height (hN:=hq.trans hupper) Y M
        apply hh.trans
        calc 15*(q.divisors.card:ℝ)*(q+2).divisors.card ≤ 15*(v:ℝ)*v := by
               gcongr <;> exact_mod_cast ht _ (by omega)
             _ = _ := by ring
      · simp)
    (fun u i h=>by dsimp only [w,S]; exact ite_eq_right h)
  convert h using 1 <;> ring

-- Exact prime and semiprime weights with bounded Möbius coefficients.

open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

noncomputable def chenExactPrime : ArithmeticFunction ℝ :=
  ⟨fun n=>if n.Prime then Real.log n else 0,by simp⟩

noncomputable def chenExactSecond : ArithmeticFunction ℝ :=
  ⟨fun n=>chenExactPrime n*Real.log n+(chenExactPrime*chenExactPrime) n,by simp⟩

private theorem chen_exact_prime_le (n : ℕ) :
    0≤chenExactPrime n ∧ chenExactPrime n≤ArithmeticFunction.vonMangoldt n := by
  change 0≤(if n.Prime then Real.log n else 0) ∧ _≤_
  by_cases h : n.Prime
  · simp [chenExactPrime,h,ArithmeticFunction.vonMangoldt_apply_prime h,Real.log_natCast_nonneg]
  · simp [chenExactPrime,h,ArithmeticFunction.vonMangoldt_nonneg]

private theorem chen_exact_second_apply (n : ℕ) : chenExactSecond n=
    chenExactPrime n*Real.log n+∑d∈n.divisors,chenExactPrime d*chenExactPrime (n/d) := by
  change chenExactPrime n*Real.log n+(chenExactPrime*chenExactPrime) n=_
  rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun i j=>chenExactPrime i*chenExactPrime j)]

private theorem chen_exact_second_le (n : ℕ) : 0≤chenExactSecond n ∧ chenExactSecond n ≤ secondMangoldt n := by
  rw [chen_exact_second_apply,secondMangoldt]
  refine ⟨add_nonneg (mul_nonneg (chen_exact_prime_le _).1 (Real.log_natCast_nonneg _)) (sum_nonneg (fun i _=>mul_nonneg (chen_exact_prime_le _).1 (chen_exact_prime_le _).1)),?_⟩
  exact add_le_add (mul_le_mul_of_nonneg_right (chen_exact_prime_le _).2 (Real.log_natCast_nonneg _))
    (sum_le_sum (fun d _=>mul_le_mul (chen_exact_prime_le _).2 (chen_exact_prime_le _).2 (chen_exact_prime_le _).1 ArithmeticFunction.vonMangoldt_nonneg))

private theorem chen_exact_prime_detects {n : ℕ} (hp : chenExactPrime n≠0) : n.Prime := by
  by_contra h; exact hp (by simp [chenExactPrime,h])

private theorem chen_exact_second_detects {n : ℕ} (hp : chenExactSecond n≠0) : n.primeFactorsList.length≤2 := by
  by_contra h
  apply hp
  rw [chen_exact_second_apply]
  have hnot : ¬n.Prime := fun h₁=>h (by simp [Nat.primeFactorsList_prime h₁])
  have hzero : chenExactPrime n=0 := by simp [chenExactPrime,hnot]
  rw [hzero,zero_mul,zero_add]
  apply sum_eq_zero; intro d hd
  by_contra! hprod
  have h₁ := chen_exact_prime_detects (left_ne_zero_of_mul hprod)
  have h₂ := chen_exact_prime_detects (right_ne_zero_of_mul hprod)
  have he := (Nat.perm_primeFactorsList_mul h₁.ne_zero h₂.ne_zero).length_eq
  rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd),Nat.primeFactorsList_prime h₁,Nat.primeFactorsList_prime h₂] at he
  exact h (by simpa using he.le)

noncomputable def chenMobiusInverse (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ := f*(μ : ArithmeticFunction ℝ)

private theorem chen_mobius_inverse_sum (f : ArithmeticFunction ℝ) (n : ℕ) :
    (∑d∈n.divisors,chenMobiusInverse f d)=f n := by
  rw [←ArithmeticFunction.coe_mul_zeta_apply,chenMobiusInverse,mul_assoc,ArithmeticFunction.coe_moebius_mul_coe_zeta,mul_one]

private theorem chen_inverse_height (f : ArithmeticFunction ℝ) (hf : ∀n,0≤f n) (n : ℕ) :
    |chenMobiusInverse f n|≤∑d∈n.divisors,f d := by
  rw [chenMobiusInverse,ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun i j=>f i*((μ : ArithmeticFunction ℝ) j))]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum; intro d _
  rw [abs_mul,abs_of_nonneg (hf d)]
  apply mul_le_of_le_one_right (hf d)
  change |(ArithmeticFunction.moebius (n/d):ℝ)|≤1
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=n/d)

noncomputable def chenLogSquare : ArithmeticFunction ℝ := ⟨fun n=>(Real.log n)^2,by simp⟩

private theorem chen_second_divisor_cumulative (n : ℕ) : (∑d∈n.divisors,secondMangoldt d)=(Real.log n)^2 := by
  have h (m : ℕ) : secondMangoldt m=chenMobiusInverse chenLogSquare m := by
    rw [second_mangoldt_divisors,chenMobiusInverse,mul_comm,ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun i j=>((μ : ArithmeticFunction ℝ) i)*chenLogSquare j)]
    rfl
  simp_rw [h]
  exact chen_mobius_inverse_sum chenLogSquare n

theorem chen_exact_inverse_heights (n : ℕ) :
    |chenMobiusInverse chenExactPrime n|≤Real.log n ∧ |chenMobiusInverse chenExactSecond n|≤(Real.log n)^2 := by
  exact ⟨(chen_inverse_height _ (fun m=>(chen_exact_prime_le m).1) n).trans ((sum_le_sum (fun d _=>(chen_exact_prime_le d).2)).trans_eq ArithmeticFunction.vonMangoldt_sum),
    (chen_inverse_height _ (fun m=>(chen_exact_second_le m).1) n).trans ((sum_le_sum (fun d _=>(chen_exact_second_le d).2)).trans_eq (chen_second_divisor_cumulative n))⟩

noncomputable def chenExactProduct (N q : ℕ) : ℝ :=
  chenExactPrime q*chenExactSecond (q+2)/(Real.log N)^3

theorem chen_exact_weight_zero {N q : ℕ} (hq : ¬chen q) : chenExactProduct N q=0 := by
  by_cases h : chenExactPrime q=0
  · simp [chenExactProduct,h]
  have h₂ : chenExactSecond (q+2)=0 := by
    by_contra h₂; exact hq ⟨chen_exact_prime_detects h,chen_exact_second_detects h₂⟩
  simp [chenExactProduct,h₂]

noncomputable def chenExactPrimeCoeff (N d : ℕ) : ℝ := chenMobiusInverse chenExactPrime d/Real.log N
noncomputable def chenExactSecondCoeff (N e : ℕ) : ℝ := chenMobiusInverse chenExactSecond e/(Real.log N)^2

theorem chen_exact_single_product (N q : ℕ) : chenExactProduct N q=chenDivisorProduct (chenExactPrimeCoeff N) (chenExactSecondCoeff N) q := by
  dsimp only [chenDivisorProduct,chenExactPrimeCoeff,chenExactSecondCoeff,chenExactProduct]
  rw [←sum_div,←sum_div,chen_mobius_inverse_sum,chen_mobius_inverse_sum]
  ring

private theorem chen_exact_coeff_height {N d : ℕ} (hN : 2≤N) (hd : 0<d) (hle : d≤N) :
    |chenExactPrimeCoeff N d|≤1 ∧ |chenExactSecondCoeff N d|≤1 := by
  have hL := Real.log_pos (by exact_mod_cast (show 1<N by omega) : (1:ℝ)<N)
  have hl := Real.log_le_log (by exact_mod_cast hd : (0:ℝ)<d) (by exact_mod_cast hle : (d:ℝ)≤N)
  rw [chenExactPrimeCoeff,chenExactSecondCoeff,abs_div,abs_div,abs_of_pos hL,abs_of_pos (pow_pos hL 2)]
  exact ⟨(div_le_one hL).mpr ((chen_exact_inverse_heights d).1.trans hl),
    (div_le_one (pow_pos hL 2)).mpr ((chen_exact_inverse_heights d).2.trans (pow_le_pow_left₀ (Real.log_natCast_nonneg _) hl 2))⟩

theorem chen_exact_low_period_minor : ∀ᶠ v : ℕ in atTop,∀ q A H M N : ℕ,∀ [NeZero q],
    ∀ χ : (ZMod q)ˣ,∀ ξ : ℂ,‖ξ‖=1 → ‖ξ-ZMod.stdAddChar (-(χ:ZMod q))‖≤1/(v:ℝ)^48 →
    v^8≤q → q≤v^32 → 0<M → M≤v^71 → H≤A+1 → v^48≤2*H → H≤v^48 → M≤N → 2≤N →
    (∑u : Fin (v^96),‖∑i : Fin H,ξ^i.val*periodSum M (fun d=>(chenExactPrimeCoeff N d:ℂ))
      (fun e=>(chenExactSecondCoeff N e:ℂ)) (A+u.val-i.val)‖^2)≤5000000*(v:ℝ)^191 := by
  filter_upwards [chen_threequarter_joint_period] with v hv
  intro q A H M N _ χ ξ hs hs' hq hq' hM hM' hA hH hH' hN hN'
  apply hv q A H M χ ξ hs hs' hq hq' hM hM' hA hH hH'
  intro p hp
  obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hp).1
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  exact (mul_le_mul (chen_exact_coeff_height hN' (mem_Icc.mp h₁).1 ((mem_Icc.mp h₁).2.trans hN)).1
    (chen_exact_coeff_height hN' (mem_Icc.mp h₂).1 ((mem_Icc.mp h₂).2.trans hN)).2 (abs_nonneg _) (by norm_num)).trans (by norm_num)

open private short_shape from Conjectures.Goldbach.ChenShortTargetWindow

private theorem chen_exact_second_floor {m z : ℕ} (hm : 1 < m) (hs : m.primeFactorsList.length≤2) (hz : 0<z)
    (hr : ∀p∈m.primeFactors,z≤p) : (Real.log (z:ℝ))^2≤chenExactSecond m := by
  have hfactor {p : ℕ} (hp : p.Prime) (hd : p∣m) : Real.log (z:ℝ)≤Real.log (p:ℝ) :=
    Real.log_le_log (by exact_mod_cast hz) (by exact_mod_cast hr p (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩))
  have hnon (d : ℕ) (_ : d∈m.divisors) : 0≤chenExactPrime d*chenExactPrime (m/d) :=
    mul_nonneg (chen_exact_prime_le _).1 (chen_exact_prime_le _).1
  rcases short_shape hm hs with hp|⟨a,b,ha,hb,he⟩
  · rw [chen_exact_second_apply]
    calc (Real.log (z:ℝ))^2≤(Real.log (m:ℝ))^2 := pow_le_pow_left₀ (Real.log_natCast_nonneg _) (hfactor hp (dvd_refl _)) 2
         _=chenExactPrime m*Real.log (m:ℝ) := by simp [chenExactPrime,hp,sq]
         _≤_ := le_add_of_nonneg_right (sum_nonneg hnon)
  · have had : a∣m := he ▸ dvd_mul_right a b
    have hbd : b∣m := he ▸ dvd_mul_left b a
    have haD : a∈m.divisors := Nat.mem_divisors.mpr ⟨had,by omega⟩
    have hh := single_le_sum hnon haD
    have hdiv : m/a=b := by rw [←he,Nat.mul_div_right _ ha.pos]
    rw [hdiv] at hh
    have hmul := mul_le_mul (hfactor ha had) (hfactor hb hbd) (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
    rw [chen_exact_second_apply,sq]
    exact hmul.trans ((show Real.log (a:ℝ)*Real.log (b:ℝ)≤_ from (by simpa [chenExactPrime,ha,hb] using hh)).trans
      (le_add_of_nonneg_left (mul_nonneg (chen_exact_prime_le _).1 (Real.log_natCast_nonneg _))))

theorem chen_exact_weight_iff {N q : ℕ} (hN : 2≤N) : 0<chenExactProduct N q ↔ chen q := by
  constructor
  · intro h; by_contra hq; rw [chen_exact_weight_zero hq] at h; exact h.false
  · intro h
    have h₂ := chen_exact_second_floor (m:=q+2) (z:=2) (by omega) h.2 (by decide) (fun p hp=>(Nat.prime_of_mem_primeFactors hp).two_le)
    have hL : 0<Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1<N by omega))
    have hp : 0<chenExactPrime q := by simp only [chenExactPrime,ArithmeticFunction.coe_mk,h.1,ite_true]; exact Real.log_pos (by exact_mod_cast h.1.one_lt)
    exact div_pos (mul_pos hp ((sq_pos_of_pos (Real.log_pos (by norm_num : (1:ℝ)<(2:ℕ)))).trans_le h₂)) (pow_pos hL 3)

theorem chen_exact_rough_mass_floor {x p : ℕ} (hx : 4≤x) (hp : p∈roughChenPrimes x) :
    (1:ℝ)/1024≤chenExactProduct (2*x+2) p := by
  obtain ⟨hpI,_,hpc,hr⟩ := mem_roughChenPrimes.mp hp
  obtain ⟨hpx,hpx'⟩ := mem_Ioc.mp hpI
  let N := 2*x+2
  let L := Real.log (N:ℝ)
  let z := Taske724d7d203de1af512de02c5_z x
  have hx₀ : (0:ℝ)<x := by exact_mod_cast (show 0<x by omega)
  have hp₀ : (0:ℝ)<p := by exact_mod_cast hpc.1.pos
  have hL : 0<L := Real.log_pos (by exact_mod_cast (show 1<N by dsimp only [N]; omega))
  have hz' : (x:ℝ)^(1/8:ℝ)≤(z:ℝ) := Nat.le_ceil _
  have hz₀ : 0<z := by exact_mod_cast (Real.rpow_pos_of_pos hx₀ (1/8:ℝ)).trans_le hz'
  have hzl := Real.log_le_log (Real.rpow_pos_of_pos hx₀ _) hz'
  rw [Real.log_rpow hx₀] at hzl
  have hNx : N≤x^2 := by
    have hh := Nat.mul_le_mul_right x hx; dsimp only [N]; rw [sq]; omega
  have hxp : x≤p^2 := (show x≤2*p by omega).trans (by rw [sq];exact Nat.mul_le_mul_right _ hpc.1.two_le)
  have hNp : N≤p^4 := hNx.trans ((Nat.pow_le_pow_left hxp 2).trans_eq (by ring))
  have hxL := Real.log_le_log (by exact_mod_cast (show 0<N by dsimp only [N]; omega) : (0:ℝ)<N) (by exact_mod_cast hNx : (N:ℝ)≤(x:ℝ)^2)
  have hpL := Real.log_le_log (by exact_mod_cast (show 0<N by dsimp only [N]; omega) : (0:ℝ)<N) (by exact_mod_cast hNp : (N:ℝ)≤(p:ℝ)^4)
  rw [Real.log_pow] at hxL hpL
  have hlz : L/16≤Real.log (z:ℝ) := by dsimp only [L]; norm_num at hxL; linarith only [hxL,hzl]
  have hlp : L/4≤chenExactPrime p := by dsimp only [L]; simp only [chenExactPrime,ArithmeticFunction.coe_mk,hpc.1,ite_true];norm_num at hpL;linarith only [hpL]
  have hsec := chen_exact_second_floor (m:=p+2) (z:=z) (by omega) hpc.2 hz₀ hr
  have hprod := mul_le_mul hlp ((pow_le_pow_left₀ (by positivity : 0≤L/16) hlz 2).trans hsec) (sq_nonneg _) (chen_exact_prime_le p).1
  change 1/1024≤chenExactPrime p*chenExactSecond (p+2)/L^3
  apply (le_div_iff₀ (pow_pos hL 3)).mpr
  exact (show (1:ℝ)/1024*L^3=L/4*(L/16)^2 by ring).le.trans hprod

noncomputable def chenExactDifference (X z : ℕ) (κ : ℝ) (q : ℕ) : ℝ :=
  (if z<q.minFac ∧ z<(q+2).minFac then κ else 0)-chenExactProduct (2*X+2) q

theorem chen_exact_localized_deficit (κ : ℝ) (hκ : 0<κ) :
    ∃ D : ℕ,0<D ∧ ∃ c : ℝ,0<c ∧ ∀ᶠ X : ℕ in atTop,∃ z : ℕ,4≤z ∧ z^D≤X ∧ X<(z+1)^D ∧
    ∀ H : ℕ,H≤X → (exceptions X H).card*(c*((X:ℝ)/(Real.log (X:ℝ))^4)) ≤
      ∑q∈range (2*X+1),chenExactDifference X z κ q*chenWindowDualCount (exceptions X H) (roughChenPrimes X) q := by
  classical
  obtain ⟨D,hD,c,hc,hm⟩ := chen_power_wheel_almost_prime_of_switched chen_power_wheel_switched_upper_thirteen
  refine ⟨D,hD,κ*c,mul_pos hκ hc,?_⟩
  filter_upwards [hm] with X hX
  obtain ⟨z,hz,h₁,h₂,hX⟩ := hX
  refine ⟨z,hz,h₁,h₂,?_⟩
  intro H hH
  let E := exceptions X H
  let P := roughChenPrimes X
  have hpt (n : ℕ) (hn : n∈E) : (κ*c)*((X:ℝ)/(Real.log (X:ℝ))^4)≤∑p∈P,chenExactDifference X z κ (n-p) := by
    obtain ⟨hnI,h6,hoff⟩ := mem_filter.mp hn
    obtain ⟨hn₀,hn₁⟩ := mem_Icc.mp hnI
    have h := hX n hn₀ (by omega) h6
    let S := P.filter (fun p=>z<(n-p).minFac ∧ z<(n-p+2).minFac)
    have hS : c*((X:ℝ)/(Real.log (X:ℝ))^4)≤(S.card:ℝ) := h.trans (Nat.cast_le.mpr (card_le_card (fun p hp=>by
      obtain ⟨hp,h₁,h₂,_⟩ := mem_filter.mp hp; exact mem_filter.mpr ⟨hp,h₁,h₂⟩)))
    have he (p : ℕ) (hp : p∈P) : chenExactDifference X z κ (n-p)=(if z<(n-p).minFac ∧ z<(n-p+2).minFac then κ else 0) := by
      have hp' := mem_roughChenPrimes.mp hp
      rw [chenExactDifference,chen_exact_weight_zero (fun hx=>hoff ⟨p,n-p,hp'.2.2.1,hx,by have := (mem_Ioc.mp hp'.1).2;omega⟩),sub_zero]
    rw [sum_congr rfl he,←sum_filter,sum_const,nsmul_eq_mul,mul_assoc,mul_comm κ]
    exact mul_le_mul_of_nonneg_right hS hκ.le
  have hs := sum_le_sum hpt
  rw [sum_const,nsmul_eq_mul] at hs
  apply hs.trans_eq
  exact chen_exact_window_dual _ _ _ _ (fun n hn p hp=>((mem_Ioc.mp (mem_roughChenPrimes.mp hp).1).2).trans
    (mem_Icc.mp (mem_filter.mp hn).1).1) (fun n hn=>by have := (mem_Icc.mp (mem_filter.mp hn).1).2; omega)

private theorem chen_exact_nonneg (N q : ℕ) : 0≤chenExactProduct N q :=
  div_nonneg (mul_nonneg (chen_exact_prime_le q).1 (chen_exact_second_le (q+2)).1) (pow_nonneg (Real.log_natCast_nonneg _) _)

theorem chen_exact_product_bounds {N q : ℕ} (hN : q+2≤N) : 0≤chenExactProduct N q ∧ chenExactProduct N q≤1 := by
  refine ⟨chen_exact_nonneg N q,le_trans ?_ (chen_mangoldt_product_bounds hN).2⟩
  apply div_le_div_of_nonneg_right _ (pow_nonneg (Real.log_natCast_nonneg _) _)
  exact mul_le_mul (chen_exact_prime_le q).2 (chen_exact_second_le (q+2)).2 (chen_exact_second_le (q+2)).1 ArithmeticFunction.vonMangoldt_nonneg

theorem chen_exact_pair_detection {n N : ℕ} (hN : 2≤N) :
    0<(∑p∈range (n+1),chenExactProduct N p*chenExactProduct N (n-p)) ↔
      ∃p q : ℕ,chen p ∧ chen q ∧ p+q=n := by
  have hsum := sum_pos_iff_of_nonneg (s:=range (n+1)) (fun p _=>mul_nonneg (chen_exact_nonneg N p) (chen_exact_nonneg N (n-p)))
  rw [hsum]
  constructor
  · rintro ⟨p,hp,hpos⟩
    have h₁ := pos_of_mul_pos_left hpos (chen_exact_nonneg _ _)
    have h₂ := pos_of_mul_pos_right hpos (chen_exact_nonneg _ _)
    exact ⟨p,n-p,(chen_exact_weight_iff hN).mp h₁,(chen_exact_weight_iff hN).mp h₂,by have := mem_range.mp hp;omega⟩
  · rintro ⟨p,q,hp,hq,he⟩
    refine ⟨p,mem_range.mpr (by omega),?_⟩
    rw [show n-p=q by omega]; exact mul_pos ((chen_exact_weight_iff hN).mpr hp) ((chen_exact_weight_iff hN).mpr hq)

theorem chen_exact_rough_sum_floor {x : ℕ} (hx : 4≤x) (P : Finset ℕ) (hP : P⊆roughChenPrimes x) :
    (P.card:ℝ)/1024≤∑p∈P,chenExactProduct (2*x+2) p := by
  have h := sum_le_sum (fun p hp=>chen_exact_rough_mass_floor hx (hP hp))
  rw [sum_const,nsmul_eq_mul] at h
  exact (show (P.card:ℝ)/1024=P.card*(1/1024:ℝ) by ring).le.trans h

-- The large-divisor cell on a localized exceptional target.

def chenNativeHalf (n : ℕ) (large : Bool) : Finset ℕ :=
  n.divisors.filter (fun d=>if large then n/d<d else d≤n/d)

noncomputable def chenNativeSmall (n : ℕ) (a : ℕ→ℝ) := ∑d∈chenNativeHalf n false,a d

noncomputable def chenNativeLongCell (q M : ℕ) (a b : ℕ→ℝ) (i j : Bool) : ℝ :=
  ∑d∈chenNativeHalf q i,∑e∈chenNativeHalf (q+2) j,if M<d.lcm e then a d*b e else 0

private theorem chen_native_halves (n : ℕ) (a : ℕ→ℝ) : (∑d∈n.divisors,a d)=
    (∑d∈chenNativeHalf n false,a d)+∑d∈chenNativeHalf n true,a d := by
  simpa only [chenNativeHalf,Bool.false_eq_true,ite_false,ite_true,not_le] using
    (sum_filter_add_sum_filter_not n.divisors (fun d=>d≤n/d) a).symm

private theorem chen_native_large_period {q M d e : ℕ} (hd : d∈chenNativeHalf q true) (he : e∈chenNativeHalf (q+2) true)
    (hcut : 2*M≤q) : M<d.lcm e := by
  have hdv := Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
  have hev := Nat.dvd_of_mem_divisors (mem_filter.mp he).1
  have hd₀ := Nat.pos_of_mem_divisors (mem_filter.mp hd).1
  have he₀ := Nat.pos_of_mem_divisors (mem_filter.mp he).1
  have hq : q/d<d := (mem_filter.mp hd).2
  have hq' : (q+2)/e<e := (mem_filter.mp he).2
  have hgd := (Nat.dvd_add_right ((Nat.gcd_dvd_left d e).trans hdv)).mp ((Nat.gcd_dvd_right d e).trans hev)
  have hg := Nat.le_of_dvd (by decide : 0<2) hgd
  have hmul : 2*M<d*e := by
    rcases le_total d e with h|h
    · exact (hcut.trans_eq (Nat.div_mul_cancel hdv).symm).trans_lt ((Nat.mul_lt_mul_of_pos_right hq hd₀).trans_le (Nat.mul_le_mul_left d h))
    · have hh := (Nat.mul_lt_mul_of_pos_right hq' he₀).trans_le (Nat.mul_le_mul_left e h)
      rw [Nat.div_mul_cancel hev,Nat.mul_comm e d] at hh
      omega
  by_contra! hh
  exact hmul.not_ge ((Nat.gcd_mul_lcm d e).symm.trans_le (Nat.mul_le_mul hg hh))

private theorem chen_native_large_cell {q M : ℕ} (hcut : 2*M≤q) (a b : ℕ→ℝ) :
    chenNativeLongCell q M a b true true=((∑d∈q.divisors,a d)-chenNativeSmall q a)*
      ((∑e∈(q+2).divisors,b e)-chenNativeSmall (q+2) b) := by
  classical
  rw [chen_native_halves q a,chen_native_halves (q+2) b]
  simp only [chenNativeSmall,add_sub_cancel_left]
  rw [chenNativeLongCell,sum_mul]
  apply sum_congr rfl;intro d hd
  rw [mul_sum];apply sum_congr rfl;intro e he
  rw [ite_eq_left (chen_native_large_period hd he hcut)]

private theorem chen_native_split (q M : ℕ) (a b : ℕ→ℝ) :
    (∑d∈q.divisors,∑e∈(q+2).divisors,if M<d.lcm e then a d*b e else 0)=
      chenNativeLongCell q M a b false false+chenNativeLongCell q M a b false true+
      chenNativeLongCell q M a b true false+chenNativeLongCell q M a b true true := by
  rw [chen_native_halves q]
  simp_rw [chen_native_halves (q+2),sum_add_distrib]
  dsimp only [chenNativeLongCell];ring

private theorem chen_native_exact_long_product {N q M : ℕ} (hcut : 2*M≤q) :
    chenNativeLongCell q M (chenExactPrimeCoeff N) (chenExactSecondCoeff N) true true=
      (chenExactPrime q/Real.log N-chenNativeSmall q (chenExactPrimeCoeff N))*
      (chenExactSecond (q+2)/(Real.log N)^2-chenNativeSmall (q+2) (chenExactSecondCoeff N)) := by
  rw [chen_native_large_cell hcut]
  dsimp only [chenExactPrimeCoeff,chenExactSecondCoeff]
  rw [←sum_div,←sum_div,chen_mobius_inverse_sum,chen_mobius_inverse_sum]

theorem chen_exceptional_double_large {N q M : ℕ} (hcut : 2*M≤q) (hq : ¬chen q) :
    let A := chenNativeSmall q (chenExactPrimeCoeff N)
    let B := chenNativeSmall (q+2) (chenExactSecondCoeff N)
    chenNativeLongCell q M (chenExactPrimeCoeff N) (chenExactSecondCoeff N) true true=
      A*B-(chenExactPrime q/Real.log N)*B-(chenExactSecond (q+2)/(Real.log N)^2)*A := by
  intro A B
  have hzero := chen_exact_weight_zero (N:=N) hq
  rw [chen_native_exact_long_product hcut]
  change (chenExactPrime q/Real.log N-A)*(chenExactSecond (q+2)/(Real.log N)^2-B)=_
  have he : chenExactPrime q/Real.log N*(chenExactSecond (q+2)/(Real.log N)^2)=0 :=
    (show _=chenExactProduct N q by dsimp only [chenExactProduct];ring).trans hzero
  linarith only [he]

theorem chen_exceptional_long_cells {N q M : ℕ} (hcut : 2*M≤q) (hq : ¬chen q) :
    let a := chenExactPrimeCoeff N
    let b := chenExactSecondCoeff N
    let A := chenNativeSmall q a
    let B := chenNativeSmall (q+2) b
    (∑d∈q.divisors,∑e∈(q+2).divisors,if M<d.lcm e then a d*b e else 0)=
      chenNativeLongCell q M a b false false+chenNativeLongCell q M a b false true+
      chenNativeLongCell q M a b true false+(A*B-(chenExactPrime q/Real.log N)*B-(chenExactSecond (q+2)/(Real.log N)^2)*A) := by
  intro a b A B
  rw [chen_native_split,chen_exceptional_double_large hcut hq]

noncomputable def chenExactHigh (M N q : ℕ) : ℝ :=
  chenJointDivisorTest q (chenExactPrimeCoeff N) (chenExactSecondCoeff N) (fun d e=>if M<d.lcm e then 1 else 0)

private theorem chen_exact_high_native (M N q : ℕ) : chenExactHigh M N q=
    ∑d∈q.divisors,∑e∈(q+2).divisors,if M<d.lcm e then chenExactPrimeCoeff N d*chenExactSecondCoeff N e else 0 := by
  dsimp only [chenExactHigh,chenJointDivisorTest]
  apply sum_congr rfl;intro d _
  rw [mul_sum]; apply sum_congr rfl;intro e _
  by_cases h : M<d.lcm e <;> simp [h]

theorem chen_exact_high_split (M N q : ℕ) : chenExactProduct N q=
    chenJointLow q M (chenExactPrimeCoeff N) (chenExactSecondCoeff N)+chenExactHigh M N q := by
  rw [chen_exact_single_product,chen_full_period_split q M]
  rfl

noncomputable def chenTwoPeriodContrast (z R M N : ℕ) (κ : ℝ) (q : ℕ) : ℝ :=
  if 0<q then
    ((κ:ℂ)*periodSum M (fun d=>(chenRosserRoughCoeff z R d:ℂ)) (fun e=>(chenRosserRoughCoeff z R e:ℂ)) q-
      periodSum M (fun d=>(chenExactPrimeCoeff N d:ℂ)) (fun e=>(chenExactSecondCoeff N e:ℂ)) q).re else 0

private theorem chen_exact_contrast_bound {z R M X : ℕ} (hz : 2≤z) (hR : z<R) (hM : R^2≤M) {κ : ℝ} (hκ : 0≤κ) (q : ℕ) :
    chenExactDifference X z κ q≤chenTwoPeriodContrast z R M (2*X+2) κ q-chenExactHigh M (2*X+2) q := by
  by_cases hq : 0<q
  · have hm := mul_le_mul_of_nonneg_left (chen_rosser_rough_pair_majorant (n:=q) hz hR hq) hκ
    have hW := chen_rosser_rough_pair_low (z:=z) hq hM
    have hP := chen_normalized_period_eq (M:=M) hq (chenExactPrimeCoeff (2*X+2)) (chenExactSecondCoeff (2*X+2)) 1 1
    simp only [div_one,mul_one] at hP
    rw [chenExactDifference,chenTwoPeriodContrast,ite_eq_left hq,←hW,hP,←Complex.ofReal_mul,←Complex.ofReal_sub,Complex.ofReal_re,
      chen_exact_high_split M (2*X+2) q]
    by_cases h : z<q.minFac ∧ z<(q+2).minFac <;> simp [h] at hm ⊢ <;> linarith
  · have h : q=0 := by omega
    subst q
    simp [chenExactDifference,chenTwoPeriodContrast,chenExactHigh,chenJointDivisorTest,chenExactProduct,show ¬z≤1 by omega]

theorem chen_only_long_window (κ : ℝ) (hκ : 0<κ) :
    ∃ D : ℕ,0<D ∧ ∃ c : ℝ,0<c ∧ ∀ᶠ X : ℕ in atTop,∃ z : ℕ,4≤z ∧ z^D≤X ∧ X<(z+1)^D ∧
    ∀ H R M : ℕ,H≤X → z<R → R^2≤M → (exceptions X H).card*(c*((X:ℝ)/(Real.log (X:ℝ))^4)) ≤
      ∑q∈range (2*X+1),(chenTwoPeriodContrast z R M (2*X+2) κ q-chenExactHigh M (2*X+2) q)*
        chenWindowDualCount (exceptions X H) (roughChenPrimes X) q := by
  obtain ⟨D,hD,c,hc,h⟩ := chen_exact_localized_deficit κ hκ
  refine ⟨D,hD,c,hc,?_⟩
  filter_upwards [h] with X hX
  obtain ⟨z,hz,h₁,h₂,hX⟩ := hX
  refine ⟨z,hz,h₁,h₂,?_⟩
  intro H R M hH hR hM
  exact (hX H hH).trans (sum_le_sum (fun q _=>mul_le_mul_of_nonneg_right (chen_exact_contrast_bound (by omega : 2≤z) hR hM hκ.le q)
    (Nat.cast_nonneg _)))

-- Reciprocal cancellation for a rectangle of the exact shifted divisors.

open OAI.Problem337
open private reciprocal_shared_const_box from Conjectures.Goldbach.ChenShortTargetDispersion
open private dispersionFactor backward_interval_sum from Conjectures.Goldbach.ChenShortTargetWindow

private theorem chen_balanced_actual_rectangle_kernel : ∀ᶠ v : ℕ in atTop,∀ q : ℕ,∀ S : Finset ℕ,
    ∀ a w : ℕ→ℂ,∀ θ : ℝ,∀ c : ℤ,S⊆Icc 1 (v^41) → (∀s∈S,∃u∈Icc 1 (v^11),∃r∈Icc 1 (v^36),u*r=s) → (∀s∈S,Nat.Coprime 2 s) → v^8≤q → q*v^8≤v^48 →
    IsCoprime c (q:ℤ) → |θ-(c:ℝ)/q|≤1/(q:ℝ)^2 →
    (∀m∈range (v^36),‖a (v^36+m)‖≤1) → (∀s∈S,‖w s‖≤1) →
    chenSievedBoxEnergy (v^36) (v^36) (v^48) (v^12) (4*v^60) (16*v^96) S a (fun _=>1) w θ*
      (v:ℝ)^(7/20:ℝ)≤88000*(v:ℝ)^192 := by
  filter_upwards [reciprocal_shared_const_box,eventually_ge_atTop (4:ℕ)] with v h hv
  intro q S a w θ c hS hfac hodd hq hqH hc hθ ha hw
  have hv₀ : 0<v := by omega
  have hv₁ : 1≤v := by omega
  have hvR : (1:ℝ)≤v := by exact_mod_cast hv₁
  have hm (i j : ℕ) (hh : i≤j) : v^i≤v^j := Nat.pow_le_pow_right hv₀ hh
  have hcoeff (j : ℕ) {r : ℝ} (hh : (j:ℝ)≤r) : ((v^j:ℕ):ℝ)≤(v:ℝ)^r := by
    rw [Nat.cast_pow,←Real.rpow_natCast];exact Real.rpow_le_rpow_of_exponent_le hvR hh
  have hsize : 2*max (v^36) (v^11*((v^36)^2+1))≤v^100 := by
    have h2 : v^36≤v^83 := hm _ _ (by decide)
    have h3 : v^11≤v^83 := hm _ _ (by decide)
    have hu : 4*v^83≤v^100 := ((Nat.mul_le_mul_right (v^83) hv).trans_eq (show v*v^83=v^84 by ring)).trans (hm _ _ (by decide))
    rw [Nat.mul_add,show v^11*(v^36)^2=v^83 by ring,mul_one,max_eq_right (by omega)]
    omega
  have hA₂ : (2*v^36)^2≤v^100 := by
    calc (2*v^36)^2=4*v^72 := by ring
         _≤v*v^72 := Nat.mul_le_mul_right _ hv
         _=v^73 := by ring
         _≤_ := hm _ _ (by decide)
  have hU : 16*v^96+2≤v^100 := by
    have hb : 18≤v^4 := (by decide : 18≤4^4).trans (Nat.pow_le_pow_left hv 4)
    have h1 : 1≤v^96 := one_le_pow₀ hv₁
    have hh := (Nat.mul_le_mul_right (v^96) hb).trans_eq (show v^4*v^96=v^100 by ring)
    omega
  have hbox (m : ℕ) (hm' : m∈range (v^36)) (i : ℕ) (hi : i∈Ico (v^12) (v^12+4*v^60)) :
      v^48≤(v^36+m)*i ∧ (v^36+m)*i≤16*v^96 := by
    obtain ⟨hi₁,hi₂⟩ := mem_Ico.mp hi
    have hmv := mem_range.mp hm'
    refine ⟨(show v^48=v^36*v^12 by ring).le.trans (Nat.mul_le_mul (by omega) hi₁),?_⟩
    have hc := hm 12 60 (by decide)
    calc (v^36+m)*i≤2*v^36*(5*v^60) := Nat.mul_le_mul (by omega) (by omega)
         _=10*v^96 := by ring
         _≤_ := by omega
  have hh := h (v^36) (v^36) (v^48) (v^12) (4*v^60) (4*v^60) (v^12) (16*v^96) (v^36) (v^11) q S a w θ c
    (pow_pos hv₀ _) le_rfl (hcoeff 36 (r:=217/6) (by norm_num)) (pow_pos hv₀ _)
    ((hcoeff 36 (r:=4563/125) (by norm_num)).trans (le_mul_of_one_le_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by norm_num : (1:ℝ)≤4)))
    ((hcoeff 11 (r:=57/5) (by norm_num)).trans (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ)≤2)))
    (hm _ _ (by decide)) ((show (v^36)^2=v^72 by ring).le.trans (hm _ _ (by decide))) hA₂ hsize le_rfl le_rfl
    (show v^36*v^12≤v^48 by apply le_of_eq;ring) (by rw [Nat.mul_add,show v^36*v^12=v^48 by ring];exact Nat.le_add_right ..)
    (by omega) (Nat.mul_le_mul_left _ (by omega))
    (fun r hr=>(mem_Icc.mp (hS hr)).2) hfac hodd hq hqH
    (by have he:=hm 48 96 (by decide);omega) hU hc hθ ha hw hbox
  apply hh.trans_eq
  push_cast; ring

private theorem chen_window_phase_reverse (K H : ℕ) (hH : H≤K) (t : ℂ) (ht : ‖t‖=1) (F : ℕ→ℂ) :
    ‖∑i : Fin H,(t⁻¹)^i.val*F (K-i.val)‖=‖∑n∈Ioc (K-H) K,t^n*F n‖ := by
  have ht₀ : t≠0 := norm_ne_zero_iff.mp (ht ▸ one_ne_zero)
  have h (i : Fin H) : (t⁻¹)^i.val*F (K-i.val)=(t^K)⁻¹*(t^(K-i.val)*F (K-i.val)) := by
    have hi : i.val≤K := by have := i.isLt;omega
    rw [show t^K=t^i.val*t^(K-i.val) by rw [←pow_add,Nat.add_sub_of_le hi],inv_pow]
    field_simp
  rw [sum_congr rfl (fun i _=>h i),←mul_sum,backward_interval_sum K H hH (fun n=>t^n*F n),norm_mul,norm_inv,norm_pow,ht,one_pow,inv_one,one_mul]

private theorem chen_box_multiples_swap {u H A B M J : ℕ} (F : ℕ→ℕ→ℂ) :
    (∑n∈Ioc u (u+H),∑r∈range B,if A+r∣n ∧ n/(A+r)∈Ico M (M+J) then F (A+r) (n/(A+r)) else 0)=
    ∑r∈range B,∑i∈(Ico M (M+J)).filter (fun i=>u<(A+r)*i ∧ (A+r)*i≤u+H),F (A+r) i := by
  classical
  rw [sum_comm]
  apply sum_congr rfl;intro r _
  set d := A+r
  rw [←sum_filter]
  apply sum_bij (fun n _=>n/d)
  · intro n hn
    obtain ⟨hn,hd,hI⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨hI,?_⟩
    rw [Nat.mul_div_cancel' hd]
    exact mem_Ioc.mp hn
  · intro n hn m hm he
    have h₁ := (mem_filter.mp hn).2.1;have h₂ := (mem_filter.mp hm).2.1
    exact (Nat.mul_div_cancel' h₁).symm.trans ((congrArg (d*·) he).trans (Nat.mul_div_cancel' h₂))
  · intro i hi
    obtain ⟨hI,hu,hH⟩ := mem_filter.mp hi
    have hd : d≠0 := by intro hzero;rw [hzero,zero_mul] at hu;omega
    have he : (d*i)/d=i := Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd)
    exact ⟨d*i,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hu,hH⟩,dvd_mul_right ..,by simpa only [he] using hI⟩,he⟩
  · intro n _;rfl

noncomputable def chenRectValue (D : ℕ) (S : Finset ℕ) (a w : ℕ→ℂ) (n : ℕ) : ℂ :=
  (∑r∈range D,if D+r∣n then a (D+r) else 0)*(∑e∈S,if e∣n+2 then w e else 0)

private theorem chen_rectangle_physical {K H D M J : ℕ} (S : Finset ℕ) (a w : ℕ→ℂ) (θ : ℝ) (hH : H≤K)
    (hwin : ∀n∈Ioc (K-H) K,∀r∈range D,D+r∣n → n/(D+r)∈Ico M (M+J)) :
    ‖∑i : Fin H,((RealPhase.phase θ)⁻¹)^i.val*chenRectValue D S a w (K-i.val)‖=
    ‖∑r∈range D,a (D+r)*∑i∈(Ico M (M+J)).filter (fun i=>K-H<(D+r)*i ∧ (D+r)*i≤K),
      dispersionFactor θ (fun _=>1) w S (D+r) i‖ := by
  classical
  let t := RealPhase.phase θ
  let G (n : ℕ) := ∑e∈S,if e∣n+2 then w e else 0
  let F (d i : ℕ) := a d*(t^(d*i)*G (d*i))
  have hr (n : ℕ) (hn : n∈Ioc (K-H) K) : t^n*chenRectValue D S a w n=
      ∑r∈range D,if D+r∣n ∧ n/(D+r)∈Ico M (M+J) then F (D+r) (n/(D+r)) else 0 := by
    dsimp only [chenRectValue]
    change t^n*((∑r∈range D,if D+r∣n then a (D+r) else 0)*G n)=_
    rw [sum_mul,mul_sum]
    apply sum_congr rfl;intro r hr
    by_cases hd : D+r∣n
    · have hI := hwin n hn r hr hd
      simp only [hd,hI,and_self,ite_true,F,Nat.mul_div_cancel' hd]
      dsimp only [G];ring
    · simp [hd]
  rw [chen_window_phase_reverse K H hH _ (RealPhase.norm_phase θ),sum_congr rfl hr]
  have he := chen_box_multiples_swap (u:=K-H) (H:=H) (A:=D) (B:=D) (M:=M) (J:=J) F
  rw [Nat.sub_add_cancel hH] at he
  rw [he]
  congr 1
  apply sum_congr rfl;intro r _
  rw [mul_sum]
  apply sum_congr rfl;intro i _
  simp only [F,G,t,dispersionFactor,one_mul]

private theorem chen_rectangle_dyadic_transfer {v T : ℕ} (hv : 4≤v) (hlo : v^96≤T) (hhi : T≤2*v^96)
    (S : Finset ℕ) (a w : ℕ→ℂ) (θ : ℝ) :
    (∑u : Fin (v^96),‖∑i : Fin (v^48),((RealPhase.phase θ)⁻¹)^i.val*chenRectValue (v^36) S a w (T+u.val-i.val)‖^2)≤
      chenSievedBoxEnergy (v^36) (v^36) (v^48) (v^12) (4*v^60) (16*v^96) S a (fun _=>1) w θ := by
  classical
  let D := v^36
  let H := v^48
  let x := v^96
  let M := v^12
  let J := 4*v^60
  let I := Ico M (M+J)
  let F (u : ℕ) := ‖∑r∈range D,a (D+r)*∑i∈I.filter (fun i=>u<(D+r)*i ∧ (D+r)*i≤u+H),
    dispersionFactor θ (fun _=>1) w S (D+r) i‖^2
  let B (u : Fin x) := T+u.val-H
  have hD : 0<D := pow_pos (by omega) _
  have hH : H≤x := Nat.pow_le_pow_right (by omega) (by decide : 48≤96)
  have h4 : 4*H≤x := ((Nat.mul_le_mul_right H hv).trans_eq (show v*H=v^49 by dsimp only [H]; ring)).trans
    (Nat.pow_le_pow_right (by omega) (by decide : 49≤96))
  have hDM : D*M=H := by dsimp only [D,M,H];ring
  have hDx : D*v^60=x := by dsimp only [D,x];ring
  have hrow (u : Fin x) : ‖∑i : Fin H,((RealPhase.phase θ)⁻¹)^i.val*chenRectValue D S a w (T+u.val-i.val)‖^2=F (B u) := by
    have hu := u.isLt
    have hxT : x≤T := hlo
    have hT : T≤2*x := hhi
    have hHT : H≤T+u.val := by omega
    have hwin (n : ℕ) (hn : n∈Ioc (T+u.val-H) (T+u.val)) (r : ℕ) (hr : r∈range D) (_ : D+r∣n) :
        n/(D+r)∈I := by
      have hr' := mem_range.mp hr
      obtain ⟨hn₁,hn₂⟩ := mem_Ioc.mp hn
      have hd : 0<D+r := by omega
      apply mem_Ico.mpr
      constructor
      · apply (Nat.le_div_iff_mul_le hd).mpr
        have hh := Nat.mul_le_mul_left M (show D+r≤2*D by omega)
        calc M*(D+r)≤M*(2*D) := hh
             _=2*H := by rw [←hDM];ring
             _≤n := by omega
      · apply (Nat.div_lt_iff_lt_mul hd).mpr
        calc n < 4*x := by omega
             _ = J*D := by dsimp only [J]; rw [←hDx];ring
             _ ≤ (M+J)*(D+r) := Nat.mul_le_mul (by omega) (by omega)
    have hh := congrArg (fun t : ℝ=>t^2) (chen_rectangle_physical S a w θ hHT hwin)
    simpa only [F,B,Nat.sub_add_cancel hHT,I] using hh
  have hinj : Set.InjOn B ((Finset.univ : Finset (Fin x)):Set (Fin x)) := by
    intro u _ w _ h;apply Fin.ext;dsimp only [B] at h;have hxT : x≤T := hlo;omega
  have hsub : (univ.image B)⊆range (16*x) := by
    intro y hy;obtain ⟨u,_,rfl⟩ := mem_image.mp hy
    apply mem_range.mpr;dsimp only [B];have := u.isLt;have hT : T≤2*x := hhi;omega
  change (∑u : Fin x,_)≤∑u∈range (16*x),F u
  rw [sum_congr rfl (fun u _=>hrow u),←sum_image hinj]
  exact sum_le_sum_of_subset_of_nonneg hsub (fun i _ _=>sq_nonneg _)

def chenDyadicCut (D : ℕ) (a : ℕ→ℂ) (d : ℕ) : ℂ :=
  if d∈Ico D (D+D) then a d else 0

noncomputable def chenSelectCut (S : Finset ℕ) (b : ℕ→ℂ) (e : ℕ) : ℂ :=
  if e∈S then b e else 0

noncomputable def chenRectLong (D C : ℕ) (S : Finset ℕ) (a b : ℕ→ℂ) (n : ℕ) : ℂ :=
  ∑r∈range D,∑e∈S,if D+r∣n ∧ e∣n+2 ∧ C<Nat.lcm (D+r) e then a (D+r)*b e else 0

private theorem chen_select_divisors {n : ℕ} (hn : 0<n) (S : Finset ℕ) (f : ℕ→ℂ) :
    (∑d∈n.divisors,if d∈S then f d else 0)=∑d∈S,if d∣n then f d else 0 := by
  classical
  rw [←sum_filter,←sum_filter]
  apply sum_congr _ (fun _ _=>rfl)
  ext d
  have hz : n≠0 := hn.ne'
  simp only [mem_filter,Nat.mem_divisors]; tauto

private theorem chen_dyadic_high_exact {n : ℕ} (hn : 0<n) (D C : ℕ) (S : Finset ℕ) (a b : ℕ→ℂ) :
    chenRectLong D C S a b n=chenRectValue D S a b n-periodSum C (chenDyadicCut D a) (chenSelectCut S b) n := by
  classical
  let I := Ico D (D+D)
  let F (d e : ℕ) := if Nat.lcm d e≤C then a d*b e else 0
  have he : periodSum C (chenDyadicCut D a) (chenSelectCut S b) n=
      ∑d∈n.divisors,if d∈I then ∑e∈(n+2).divisors,if e∈S then F d e else 0 else 0 := by
    rw [small_period_exact _ _ hn,sum_filter,divisorPairs,sum_product]
    apply sum_congr rfl;intro d _
    by_cases hd : d∈I
    · rw [ite_eq_left hd];apply sum_congr rfl;intro e _
      by_cases hs : e∈S <;> by_cases hc : d.lcm e≤C <;>
        simp only [chenDyadicCut,chenSelectCut,F,I] at hd ⊢ <;> simp [hd,hs,hc]
    · rw [ite_eq_right hd];apply sum_eq_zero;intro e _
      change d∉Ico D (D+D) at hd;by_cases hc : d.lcm e≤C <;> simp [chenDyadicCut,hd,hc]
  rw [chen_select_divisors hn I] at he
  simp_rw [chen_select_divisors (show 0<n+2 by omega) S] at he
  dsimp only [I] at he
  rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left] at he
  rw [he,chenRectValue,chenRectLong,sum_mul,←sum_sub_distrib]
  apply sum_congr rfl;intro r _
  by_cases hd : D+r∣n
  · rw [ite_eq_left hd,ite_eq_left hd,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl;intro e _
    by_cases hs : e∣n+2 <;> by_cases hc : (D+r).lcm e≤C <;> simp [hd,hs,hc,F,not_lt.mpr,lt_of_not_ge]
  · simp [hd]


theorem chen_true_high_factorable_rectangular_minor : ∀ᶠ v : ℕ in atTop,∀ q T N : ℕ,∀ [NeZero q],∀ χ : (ZMod q)ˣ,
    ∀ S : Finset ℕ,∀ θ : ℝ,∀ c : ℤ,v^96≤T → T≤2*v^96 → v^71≤N → 2≤N →
    S⊆Icc 1 (v^41) → (∀s∈S,∃u∈Icc 1 (v^11),∃r∈Icc 1 (v^36),u*r=s) → (∀s∈S,Nat.Coprime 2 s) → v^8≤q → q≤v^32 →
    IsCoprime c (q:ℤ) → |θ-(c:ℝ)/q|≤1/(q:ℝ)^2 → ‖(RealPhase.phase θ)⁻¹-ZMod.stdAddChar (-(χ:ZMod q))‖≤1/(v:ℝ)^48 →
    (∑u : Fin (v^96),‖∑i : Fin (v^48),((RealPhase.phase θ)⁻¹)^i.val*
      chenRectLong (v^36) (v^71) S (fun d=>(chenExactPrimeCoeff N d:ℂ)) (fun e=>(chenExactSecondCoeff N e:ℂ)) (T+u.val-i.val)‖^2)*
      (v:ℝ)^(7/20:ℝ)≤10200000*(v:ℝ)^192 := by
  classical
  filter_upwards [chen_balanced_actual_rectangle_kernel,chen_threequarter_joint_period,eventually_ge_atTop (4:ℕ)] with v hbox hlow hv
  intro q T N _ χ S θ c hT hT' hN hN' hS hfac hodd hq hq' hc hθ hξ
  let D := v^36
  let H := v^48
  let x := v^96
  let C := v^71
  let L := (v:ℝ)^(7/20:ℝ)
  let ξ := (RealPhase.phase θ)⁻¹
  let a (d : ℕ) : ℂ := (chenExactPrimeCoeff N d:ℝ)
  let b (e : ℕ) : ℂ := (chenExactSecondCoeff N e:ℝ)
  let W (f : ℕ→ℂ) (u : Fin x) := ∑i : Fin H,ξ^i.val*f (T+u.val-i.val)
  let P := periodSum C (chenDyadicCut D a) (chenSelectCut S b)
  let F := chenRectValue D S a b
  have hv₀ : 0<v := by omega
  have hr : (1:ℝ)≤v := by exact_mod_cast (show 1≤v by omega)
  have hL : 0≤L := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hξ₁ : ‖ξ‖=1 := by simp [ξ,RealPhase.norm_phase]
  have hm (i j : ℕ) (hh : i≤j) : v^i≤v^j := Nat.pow_le_pow_right hv₀ hh
  have hD : 0<D := pow_pos hv₀ _
  have hxT : x≤T := hT
  have hHx : H≤x := hm _ _ (by decide)
  have hD₂ : 2*D≤C := (Nat.mul_le_mul_right D (show 2≤v by omega)).trans
    ((show v*D=v^37 by dsimp only [D]; ring).le.trans (hm _ _ (by decide)))
  have hqH : q*v^8≤v^48 := (Nat.mul_le_mul_right _ hq').trans ((show v^32*v^8=v^40 by ring).le.trans (hm _ _ (by decide)))
  have ha (d : ℕ) (hd : 0<d) (hle : d≤C) : ‖a d‖≤1 := by
    rw [show ‖a d‖=|chenExactPrimeCoeff N d| by simp [a,Real.norm_eq_abs]]; exact (chen_exact_coeff_height hN' hd (hle.trans hN)).1
  have hb (e : ℕ) (he : 0<e) (hle : e≤C) : ‖b e‖≤1 := by
    rw [show ‖b e‖=|chenExactSecondCoeff N e| by simp [b,Real.norm_eq_abs]]; exact (chen_exact_coeff_height hN' he (hle.trans hN)).2
  have ht := chen_rectangle_dyadic_transfer hv hT hT' S a b θ
  have hcbo := hbox q S a b θ c hS hfac hodd hq hqH hc hθ (fun m hh=>ha _ (by omega) (by
    have := mem_range.mp hh;change v^36+m≤v^71;change 2*v^36≤v^71 at hD₂;omega))
    (fun e he=>hb _ (mem_Icc.mp (hS he)).1 ((mem_Icc.mp (hS he)).2.trans (hm _ _ (by decide))))
  have hF : (∑u : Fin x,‖W F u‖^2)*L≤88000*(v:ℝ)^192 := (mul_le_mul_of_nonneg_right ht hL).trans hcbo
  have hp := hlow q T H C χ ξ hξ₁ hξ hq hq' (pow_pos hv₀ _) le_rfl (by omega) (by change H≤2*H;omega) le_rfl
    (chenDyadicCut D a) (chenSelectCut S b) (fun p hp=>by
      obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hp).1
      have a₁ := ha p.1 (mem_Icc.mp h₁).1 (mem_Icc.mp h₁).2
      have b₂ := hb p.2 (mem_Icc.mp h₂).1 (mem_Icc.mp h₂).2
      by_cases hd : p.1∈Ico D (D+D) <;> by_cases he : p.2∈S <;> simp [chenDyadicCut,chenSelectCut,hd,he,norm_mul] <;>
        exact (mul_le_mul a₁ b₂ (norm_nonneg _) (by norm_num)).trans (by norm_num))
  have hLv : L≤(v:ℝ) := (Real.rpow_le_rpow_of_exponent_le hr (by norm_num : (7/20:ℝ)≤1)).trans_eq (Real.rpow_one _)
  have hP : (∑u : Fin x,‖W P u‖^2)*L≤5000000*(v:ℝ)^192 := (mul_le_mul hp hLv hL (by positivity)).trans_eq (by ring)
  have hdiff (u : Fin x) : W (chenRectLong D C S a b) u=W F u-W P u := by
    unfold W
    rw [←sum_sub_distrib]
    apply sum_congr rfl;intro i _
    have := i.isLt
    rw [chen_dyadic_high_exact (by omega : 0<T+u.val-i.val)];ring
  change (∑u : Fin x,‖W (chenRectLong D C S a b) u‖^2)*L≤_
  simp_rw [hdiff]
  apply (mul_le_mul_of_nonneg_right (chen_sum_sub_energy (W F) (W P)) hL).trans
  linarith only [hF,hP,show 0≤(v:ℝ)^192 by positivity]

theorem chen_true_high_rectangular_minor : ∀ᶠ v : ℕ in atTop,∀ q T N : ℕ,∀ [NeZero q],∀ χ : (ZMod q)ˣ,
    ∀ S : Finset ℕ,∀ θ : ℝ,∀ c : ℤ,v^96≤T → T≤2*v^96 → v^71≤N → 2≤N →
    S⊆Icc 1 (v^36) → (∀s∈S,Nat.Coprime 2 s) → v^8≤q → q≤v^32 →
    IsCoprime c (q:ℤ) → |θ-(c:ℝ)/q|≤1/(q:ℝ)^2 → ‖(RealPhase.phase θ)⁻¹-ZMod.stdAddChar (-(χ:ZMod q))‖≤1/(v:ℝ)^48 →
    (∑u : Fin (v^96),‖∑i : Fin (v^48),((RealPhase.phase θ)⁻¹)^i.val*
      chenRectLong (v^36) (v^71) S (fun d=>(chenExactPrimeCoeff N d:ℂ)) (fun e=>(chenExactSecondCoeff N e:ℂ)) (T+u.val-i.val)‖^2)*
      (v:ℝ)^(7/20:ℝ)≤10200000*(v:ℝ)^192 := by
  filter_upwards [chen_true_high_factorable_rectangular_minor,eventually_ge_atTop (1:ℕ)] with v h hv
  intro q T N inst χ S θ c hT hT' hN hN' hS hodd hq hq' hc hθ hξ
  exact h q T N χ S θ c hT hT' hN hN' (fun r hr=>mem_Icc.mpr ⟨(mem_Icc.mp (hS hr)).1,
    (mem_Icc.mp (hS hr)).2.trans (Nat.pow_le_pow_right hv (by decide : 36≤41))⟩)
    (fun r hr=>⟨1,mem_Icc.mpr ⟨by decide,one_le_pow₀ hv⟩,r,hS hr,one_mul r⟩) hodd hq hq' hc hθ hξ



-- A maximal small divisor extracts the short factor required by the reciprocal estimate.
private theorem chen_smooth_rectangle_factors {B C P n : ℕ} (hB : 0<B) (hC : 0<C) (hP : 0<P)
    (hn : 0<n) (hsize : n≤B*C) (hs : ∀p,p.Prime → p∣n → p≤P) :
    ∃u∈Icc 1 (B*P),∃r∈Icc 1 C,u*r=n := by
  classical
  let S := n.divisors.filter (fun d=>d≤B*P)
  have hnS : S.Nonempty := ⟨1,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _,hn.ne'⟩,Nat.mul_pos hB hP⟩⟩
  let u := S.max' hnS
  have hu := mem_filter.mp (S.max'_mem hnS)
  have hud : u∣n := Nat.dvd_of_mem_divisors hu.1
  have hu₀ : 0<u := Nat.pos_of_mem_divisors hu.1
  let r := n/u
  have hur : u*r=n := Nat.mul_div_cancel' hud
  have hr₀ : 0<r := Nat.div_pos (Nat.le_of_dvd hn hud) hu₀
  refine ⟨u,mem_Icc.mpr ⟨hu₀,hu.2⟩,r,mem_Icc.mpr ⟨hr₀,?_⟩,hur⟩
  by_contra! hlarge
  have huB : u≤B := by
    by_contra! h
    have hh := Nat.mul_lt_mul_of_pos_left hlarge hu₀
    have hmul := Nat.mul_le_mul_right C h.le
    omega
  let p := r.minFac
  have hprime : p.Prime := Nat.minFac_prime (by omega)
  have hdiv : p∣r := Nat.minFac_dvd _
  have hpn : p∣n := hdiv.trans (hur ▸ dvd_mul_left r u)
  have hup : u*p∈S := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hur ▸ Nat.mul_dvd_mul_left u hdiv,hn.ne'⟩,
    Nat.mul_le_mul huB (hs p hprime hpn)⟩
  have hle : u*p≤u := S.le_max' _ hup
  have hlt : u<u*p := by simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left hprime.one_lt hu₀
  exact hlt.not_ge hle

theorem chen_true_high_smooth_rectangular_minor : ∀ᶠ v : ℕ in atTop,∀ q T N : ℕ,∀ [NeZero q],∀ χ : (ZMod q)ˣ,
    ∀ S : Finset ℕ,∀ θ : ℝ,∀ c : ℤ,v^96≤T → T≤2*v^96 → v^71≤N → 2≤N →
    S⊆Icc 1 (v^41) → (∀s∈S,s≤v^36 ∨ ∀p,p.Prime → p∣s → p≤v^6) → (∀s∈S,Nat.Coprime 2 s) →
    v^8≤q → q≤v^32 → IsCoprime c (q:ℤ) → |θ-(c:ℝ)/q|≤1/(q:ℝ)^2 →
    ‖(RealPhase.phase θ)⁻¹-ZMod.stdAddChar (-(χ:ZMod q))‖≤1/(v:ℝ)^48 →
    (∑u : Fin (v^96),‖∑i : Fin (v^48),((RealPhase.phase θ)⁻¹)^i.val*
      chenRectLong (v^36) (v^71) S (fun d=>(chenExactPrimeCoeff N d:ℂ)) (fun e=>(chenExactSecondCoeff N e:ℂ)) (T+u.val-i.val)‖^2)*
      (v:ℝ)^(7/20:ℝ)≤10200000*(v:ℝ)^192 := by
  filter_upwards [chen_true_high_factorable_rectangular_minor,eventually_ge_atTop (1:ℕ)] with v h hv
  intro q T N inst χ S θ c hT hT' hN hN' hS hs hodd hq hq' hc hθ hξ
  apply h q T N χ S θ c hT hT' hN hN' hS _ hodd hq hq' hc hθ hξ
  intro s hh
  obtain ⟨hs₀,hs₁⟩ := mem_Icc.mp (hS hh)
  rcases hs s hh with h₁|h₂
  · exact ⟨1,mem_Icc.mpr ⟨by decide,one_le_pow₀ hv⟩,s,mem_Icc.mpr ⟨hs₀,h₁⟩,one_mul s⟩
  · have hp := chen_smooth_rectangle_factors (B:=v^5) (C:=v^36) (P:=v^6) (pow_pos hv _) (pow_pos hv _) (pow_pos hv _)
      hs₀ (hs₁.trans_eq (by ring)) h₂
    simpa only [show v^5*v^6=v^11 by ring] using hp



open private phase_close_integer from Conjectures.Goldbach.ChenShortTargetWindow

private theorem chen_minor_arc_unit {q : ℕ} [NeZero q] {c : ℤ} (hc : IsCoprime c (q:ℤ)) (θ : ℝ) :
    ∃χ : (ZMod q)ˣ,‖(RealPhase.phase θ)⁻¹-ZMod.stdAddChar (-(χ:ZMod q))‖≤2*Real.pi*|θ-(c:ℝ)/q| := by
  have hu : IsUnit (c:ZMod q) := by
    apply isCoprime_zero_right.mp
    simpa using hc.map (Int.castRingHom (ZMod q))
  let χ := hu.unit
  refine ⟨χ,?_⟩
  have he : ZMod.stdAddChar (-(χ:ZMod q))=RealPhase.phase (-((c:ℝ)/q)) := by
    rw [show (χ:ZMod q)=(c:ZMod q) from hu.unit_spec,←Int.cast_neg,ZMod.stdAddChar_coe,RealPhase.phase];congr 1;push_cast;ring
  have hinv : (RealPhase.phase θ)⁻¹=RealPhase.phase (-θ) := by
    rw [RealPhase.phase,RealPhase.phase,←Complex.exp_neg]; congr 1; push_cast;ring
  let r := (c:ℝ)/q
  have hd : RealPhase.phase (-θ)-RealPhase.phase (-r)=(RealPhase.phase (r-θ)-1)*RealPhase.phase (-r) := by
    rw [sub_mul,one_mul,←RealPhase.phase_add,show r-θ + -r = -θ by ring]
  rw [he,hinv,show (c:ℝ)/q=r from rfl,hd,norm_mul,RealPhase.norm_phase,mul_one]
  simpa only [Int.cast_zero,sub_zero,abs_sub_comm r θ] using phase_close_integer (r-θ) 0

theorem chen_true_high_smooth_minor_arc : ∀ᶠ v : ℕ in atTop,∀ q T N : ℕ,∀ [NeZero q],∀ S : Finset ℕ,∀ θ : ℝ,∀ c : ℤ,
    v^96≤T → T≤2*v^96 → v^71≤N → 2≤N → S⊆Icc 1 (v^41) →
    (∀s∈S,s≤v^36 ∨ ∀p,p.Prime → p∣s → p≤v^6) → (∀s∈S,Nat.Coprime 2 s) →
    v^8≤q → q≤v^32 → IsCoprime c (q:ℤ) → |θ-(c:ℝ)/q|≤1/(q:ℝ)^2 →
    2*Real.pi*|θ-(c:ℝ)/q|≤1/(v:ℝ)^48 →
    (∑u : Fin (v^96),‖∑i : Fin (v^48),((RealPhase.phase θ)⁻¹)^i.val*
      chenRectLong (v^36) (v^71) S (fun d=>(chenExactPrimeCoeff N d:ℂ)) (fun e=>(chenExactSecondCoeff N e:ℂ)) (T+u.val-i.val)‖^2)*
      (v:ℝ)^(7/20:ℝ)≤10200000*(v:ℝ)^192 := by
  filter_upwards [chen_true_high_smooth_rectangular_minor] with v h
  intro q T N _ S θ c hT hT' hN hN' hS hs hodd hq hq' hc hθ hξ
  obtain ⟨χ,hχ⟩ := chen_minor_arc_unit hc θ
  exact h q T N χ S θ c hT hT' hN hN' hS hs hodd hq hq' hc hθ (hχ.trans hξ)

-- Omitting divisors divisible by a prescribed set of large moduli.

noncomputable def chenAvoidingCoeff (B : Finset ℕ) (a : ℕ→ℝ) (d : ℕ) : ℝ :=
  if ∀l∈B,¬l∣d then a d else 0

def chenBadModulusRows (N : ℕ) (B : Finset ℕ) :=
  (range (N+1)).filter (fun q=>∃l∈B,l∣q ∨ l∣q+2)

private theorem chen_bad_forward_fiber (N a l : ℕ) :
    ((range (N+1)).filter (fun q=>l∣q+a)).card≤(N+a)/l+1 := by
  classical
  rw [←card_range ((N+a)/l+1)]
  apply card_le_card_of_injOn (fun q:ℕ=>(q+a)/l)
  · intro q h; have hq := mem_range.mp (mem_filter.mp h).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  · intro q hq r hr h
    have hh := congrArg (fun t:ℕ=>t*l) h
    dsimp only at hh
    rw [Nat.div_mul_cancel (mem_filter.mp hq).2,Nat.div_mul_cancel (mem_filter.mp hr).2] at hh
    omega

private theorem chen_bad_modulus_row_count {N L : ℕ} (hL : 0<L) (B : Finset ℕ) (hB : ∀l∈B,L≤l) :
    (chenBadModulusRows N B).card≤2*B.card*((N+2)/L+1) := by
  classical
  let V (l a : ℕ) := (range (N+1)).filter (fun q=>l∣q+a)
  let S (l : ℕ) := V l 0 ∪ V l 2
  have hsub : chenBadModulusRows N B ⊆ B.biUnion S := by
    intro q hq; obtain ⟨hh,l,hl,h⟩ := mem_filter.mp hq
    apply mem_biUnion.mpr ⟨l,hl,?_⟩
    rcases h with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hh,by simpa only [Nat.add_zero] using h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hh,h⟩)
  have hrow (l : ℕ) (hl : l∈B) : (S l).card≤2*((N+2)/L+1) := by
    have h₁ := chen_bad_forward_fiber N 0 l
    have h₂ := chen_bad_forward_fiber N 2 l
    have hd := Nat.div_le_div_left (a:=N+2) (hB l hl) hL
    have hd' : (N+0)/l≤(N+2)/l := Nat.div_le_div_right (by omega)
    have hu := card_union_le (V l 0) (V l 2)
    change (V l 0).card≤_ at h₁
    change (V l 2).card≤_ at h₂
    change (V l 0∪V l 2).card≤_
    omega
  have hh := (card_le_card hsub).trans ((card_biUnion_le).trans (sum_le_sum hrow))
  exact hh.trans_eq (by simp [Nat.mul_comm,Nat.mul_left_comm])

private theorem chen_avoid_coeff_exact {B : Finset ℕ} {q : ℕ} (hq : ∀l∈B,¬l∣q ∧ ¬l∣q+2)
    (a b : ℕ→ℝ) (f : ℕ→ℕ→ℝ) :
    chenJointDivisorTest q (chenAvoidingCoeff B a) (chenAvoidingCoeff B b) f=chenJointDivisorTest q a b f := by
  classical
  dsimp only [chenJointDivisorTest]
  apply sum_congr rfl;intro d hd
  rw [chenAvoidingCoeff,ite_eq_left (fun l hl h=>(hq l hl).1 (h.trans (Nat.dvd_of_mem_divisors hd)))]
  congr 1;apply sum_congr rfl;intro e he
  rw [chenAvoidingCoeff,ite_eq_left (fun l hl h=>(hq l hl).2 (h.trans (Nat.dvd_of_mem_divisors he)))]

theorem chen_true_period_bad_prime_energy : ∀ᶠ v : ℕ in atTop,∀ N A H : ℕ,∀ B : Finset ℕ,
    A+v^96+2≤4*v^96 → A+v^96+2≤N → H≤v^48 → H≤A+1 → B.card≤v → (∀l∈B,v^8≤l) →
    ∀ f : ℕ→ℕ→ℝ,(∀d e,|f d e|≤1) → ∀ ξ : ℂ,‖ξ‖=1 →
    let a := chenExactPrimeCoeff N
    let b := chenExactSecondCoeff N
    (∑u : Fin (v^96),‖∑i : Fin H,let q := A+u.val-i.val
      ξ^i.val*((chenJointDivisorTest q a b f-chenJointDivisorTest q (chenAvoidingCoeff B a) (chenAvoidingCoeff B b) f:ℝ):ℂ)‖^2)
      ≤40*(v:ℝ)^189 := by
  classical
  filter_upwards [cofactor_short_height,eventually_ge_atTop (2:ℕ)] with v hv hv₂
  intro N A H B hAupper hN hH hA hB hbad f hf ξ hξ a b
  let Z := A+v^96
  let S := chenBadModulusRows Z B
  have hv₀ : 0<v := by omega
  have hv₁ : 1≤v := by omega
  have hvR : (1:ℝ)≤v := by exact_mod_cast hv₁
  have hN' : 2≤N := by omega
  have hd : (Z+2)/v^8≤4*v^88 := (Nat.div_le_div_right hAupper).trans_eq (by
    rw [show 4*v^96=(4*v^88)*v^8 by ring,Nat.mul_div_cancel _ (pow_pos hv₀ _)])
  have hv88 : 1≤v^88 := one_le_pow₀ hv₁
  have hS : S.card≤10*v^89 :=
    (chen_bad_modulus_row_count (N:=Z) (pow_pos hv₀ 8) B hbad).trans (calc
      2*B.card*((Z+2)/v^8+1)≤2*v*(5*v^88) := by gcongr <;> omega
      _=10*v^89 := by ring)
  have ht (m : ℕ) (hm : m≤Z+2) : (m.divisors.card:ℝ)≤v := by
    have hu : 4*v^96≤v^100 := by
      have h₄ : 4≤v^4 := (by decide : 4≤2^4).trans (Nat.pow_le_pow_left hv₂ 4)
      exact (Nat.mul_le_mul_right _ h₄).trans_eq (by ring)
    have hh := (hv m (hm.trans (hAupper.trans hu))).1
    exact hh.trans ((Real.rpow_le_rpow_of_exponent_le hvR (by norm_num : (1/32:ℝ)≤1)).trans_eq (Real.rpow_one _))
  let w (u : Fin (v^96)) (i : Fin H) : ℂ := let q := A+u.val-i.val
    ξ^i.val*((chenJointDivisorTest q a b f-chenJointDivisorTest q (chenAvoidingCoeff B a) (chenAvoidingCoeff B b) f:ℝ):ℂ)
  have hw (u : Fin (v^96)) (i : Fin H) : ‖w u i‖≤2*(v:ℝ)^2 := by
    let q := A+u.val-i.val
    have hq : q+2≤Z+2 := by dsimp [q,Z];have := u.isLt;omega
    have hh (m : ℕ) (hm : m≤Z+2) (r : ℕ) (hr : r∈m.divisors) := chen_exact_coeff_height hN' (Nat.pos_of_mem_divisors hr)
      ((Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hr).2) (Nat.dvd_of_mem_divisors hr)).trans (hm.trans hN))
    have ha (d : ℕ) (hd : d∈q.divisors) : |a d|≤1 := (hh q (by omega) d hd).1
    have hb (e : ℕ) (he : e∈(q+2).divisors) : |b e|≤1 := (hh _ hq e he).2
    have havoid (g : ℕ→ℝ) (r : ℕ) (h : |g r|≤1) : |chenAvoidingCoeff B g r|≤1 := by
      dsimp only [chenAvoidingCoeff];split <;> simp_all
    have h₁ := chen_joint_test_bound q a b f 1 1 (by norm_num) (by norm_num) ha hb hf
    have h₂ := chen_joint_test_bound q (chenAvoidingCoeff B a) (chenAvoidingCoeff B b) f 1 1 (by norm_num) (by norm_num)
      (fun d hd=>havoid a d (ha d hd)) (fun e he=>havoid b e (hb e he)) hf
    have hhτ := mul_le_mul (ht q (by omega)) (ht (q+2) hq) (Nat.cast_nonneg _) (Nat.cast_nonneg v)
    dsimp only [w]
    rw [norm_mul,norm_pow,hξ,one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs]
    apply (abs_sub ..).trans
    apply (add_le_add h₁ h₂).trans
    change _≤2*(v:ℝ)^2; nlinarith only [hhτ]
  have hoff (u : Fin (v^96)) (i : Fin H) (h : A+u.val-i.val∉S) : w u i=0 := by
    let q := A+u.val-i.val
    have hq : q≤Z := by dsimp [q,Z];have := u.isLt;omega
    have havoid (l : ℕ) (hl : l∈B) : ¬l∣q ∧ ¬l∣q+2 := by
      constructor <;> intro he
      · exact h (mem_filter.mpr ⟨mem_range.mpr (by omega),l,hl,Or.inl he⟩)
      · exact h (mem_filter.mpr ⟨mem_range.mpr (by omega),l,hl,Or.inr he⟩)
    dsimp only [w]
    change ξ^i.val*((chenJointDivisorTest q a b f-chenJointDivisorTest q (chenAvoidingCoeff B a) (chenAvoidingCoeff B b) f:ℝ):ℂ)=0
    rw [chen_avoid_coeff_exact havoid,sub_self,Complex.ofReal_zero,mul_zero]
  have hh := chen_sparse_row_energy hA S w (2*(v:ℝ)^2) (by positivity) hw hoff
  have hbR : (S.card:ℝ)≤10*(v:ℝ)^89 := by exact_mod_cast hS
  have hhR : (H:ℝ)≤(v:ℝ)^48 := by exact_mod_cast hH
  apply hh.trans
  calc (H:ℝ)^2*(S.card:ℝ)*(2*(v:ℝ)^2)^2≤((v:ℝ)^48)^2*(10*(v:ℝ)^89)*(2*(v:ℝ)^2)^2 := by gcongr
       _=40*(v:ℝ)^189 := by ring

-- Combine the longer lag range with explicit reciprocal cost bounds.

open OAI.Problem337
open private reciprocal_height reciprocal_shared_cost_scales from Conjectures.Goldbach.ChenShortTargetDispersion
open private factor_assignment shared_energy_eq from Conjectures.Goldbach.ChenShortTargetWindow
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open OAI.Problem337 in
set_option maxHeartbeats 700000 in
set_option maxRecDepth 3000 in
private theorem chen_arbitrary_cost_box : ∀ᶠ v : ℕ in atTop,∀ A N H M J B j K U C V D q : ℕ,
    ∀ S : Finset ℕ,∀ a w : ℕ→ℂ,∀ θ : ℝ,∀ c : ℤ,
    0<A → N≤A → 0<C → V≤D → D≤v^49 →
    (let T := (v:ℝ)^(1/256:ℝ)
     let W := (v:ℝ)^(7/20:ℝ)
     T^8*W*((D:ℝ)*C*Real.sqrt A+D*A*Real.sqrt A)≤10*(v:ℝ)^96 ∧
       (A:ℝ)*V*T^4*W≤2*(v:ℝ)^48 ∧ T*W≤(v:ℝ)^3) → C^2≤v^100 → (2*A)^2≤v^100 → 2*max A (V*(C^2+1))≤v^100 →
    v^48≤H → K≤v^18 → N*K≤H → H≤A*(K+1) → v^96≤B*j → N*J≤B*(2*j) →
    (∀s∈S,s≤D) → (∀s∈S,∃u∈Icc 1 V,∃r∈Icc 1 C,u*r=s) → (∀s∈S,Nat.Coprime 2 s) →
    v^4≤q → q*v^4≤H → 2*H≤v^100 → U+2≤v^100 → IsCoprime c (q:ℤ) → |θ-(c:ℝ)/q|≤1/(q:ℝ)^2 →
    (∀m∈range N,‖a (A+m)‖≤1) → (∀s∈S,‖w s‖≤1) →
    (∀m∈range N,∀i∈Ico M (M+J),H≤(A+m)*i ∧ (A+m)*i≤U) →
    chenSievedBoxEnergy A N H M J U S a (fun _=>1) w θ*(v:ℝ)^(7/20:ℝ)≤44000*(B:ℝ)*j*(H:ℝ)^2 := by
  filter_upwards [chen_shared_unit_longer_lags,reciprocal_height,eventually_ge_atTop (1:ℕ)] with v hu ht hv
  intro A N H M J B j K U C V D q S a w θ c hA hN hC hVD hD49 hscale hC₂ hA₂ hsize hH hK hNK hcut hj hNJ hD hfac hodd hq hqH hH' hU hc hθ ha hw hx
  let T := (v:ℝ)^(1/256:ℝ)
  let W := (v:ℝ)^(7/20:ℝ)
  have hv₁ : (1:ℝ)≤v := by exact_mod_cast hv
  have hT : 1≤T := Real.one_le_rpow hv₁ (by norm_num)
  have hT₀ := zero_le_one.trans hT
  have hW₀ : 0≤W := Real.rpow_nonneg (Nat.cast_nonneg _) _
  obtain ⟨F,hF,hFS,he⟩ := factor_assignment V C S w hfac
  let G := Icc 1 V
  let Z (u : ℕ) := min C (D/u)
  have hz (u : ℕ) (hg : u∈G) : 0<Z u ∧ Z u≤C ∧ u*Z u≤D := by
    obtain ⟨hp,hl⟩:=mem_Icc.mp hg
    exact ⟨lt_min hC ((Nat.div_pos (hl.trans hVD) hp)),min_le_left ..,(Nat.mul_le_mul_left u (min_le_right ..)).trans (Nat.mul_div_le ..)⟩
  have hF' (u : ℕ) (hg : u∈G) : F u⊆Icc 1 (Z u) := by
    intro r hr; obtain ⟨h₁,h₂⟩:=mem_Icc.mp (hF u hg hr)
    exact mem_Icc.mpr ⟨h₁,le_min h₂ ((Nat.le_div_iff_mul_le (mem_Icc.mp hg).1).mpr (by simpa only [Nat.mul_comm r u] using hD _ (hFS u hg r hr)))⟩
  have hsmall (u : ℕ) (hg : u∈G) : 2*max A (u*((Z u)^2+1))≤v^100 := by
    apply le_trans _ hsize; gcongr; exact (mem_Icc.mp hg).2; exact (hz u hg).2.1
  have harm (n : ℕ) (hn : n≤v^100) : (harmonic n:ℝ)≤2*T := (harmonic_le_one_add_log _).trans (by linarith only [(ht _ hn).2,hT])
  have hRV := harm V (hVD.trans (hD49.trans (Nat.pow_le_pow_right hv (by decide : 49≤100))))
  have ho (u : ℕ) (hg : u∈G) (r : ℕ) (hr : r∈F u) := hodd _ (hFS u hg r hr)
  have hdiv (u : ℕ) (hg : u∈G) (m : ℕ) (hm : m≤2*max A (u*((Z u)^2+1))) := (ht m (hm.trans (hsmall u hg))).1
  have hec := chen_shared_modulus_cost A N H K C D V hA hN ((pow_pos (by omega :0<v) 48).trans_le hH)
    G F Z (fun _ hg=>hg) hz hF' ho (fun d=>(d:ℝ)*θ) (fun _=>M) (fun d=>J-d) T hT hdiv (harm _ hA₂)
    (fun u hg=>harm _ (by have hh := hsmall u hg; have hl := le_max_right A (u*((Z u)^2+1)); omega))
  let E := chenSharedCenteredMass N H K G F (fun d=>(d:ℝ)*θ) (fun _=>M) (fun d=>J-d) (fun _=>A) (fun _ _=>1)
  let Y := (D:ℝ)*C*Real.sqrt A+(D:ℝ)*A*Real.sqrt A
  let Q := chenSharedUnitMass A N H K G F θ
  let L := (harmonic V:ℝ)
  let R := (B:ℝ)*(j:ℝ)*(H:ℝ)^2
  have hQ := hu A N H K C q G F θ c hF hC₂ hNK hK hH hq hqH hH' hc hθ
  change Q*(v:ℝ)^3≤_ at hQ
  have hQ₀ : 0≤Q := by dsimp only [Q,chenSharedUnitMass]; positivity
  have hY₀ : 0≤Y := by dsimp only [Y]; positivity
  have hL₀ : 0≤L := OAI.LargePrimeGaps.harmonic_real_nonneg _
  have hL : L≤2*T := hRV
  change T^8*W*Y≤10*(v:ℝ)^96 ∧ (A:ℝ)*V*T^4*W≤2*(v:ℝ)^48 ∧ T*W≤(v:ℝ)^3 at hscale
  have hNK' : (N:ℝ)*K≤H := by exact_mod_cast hNK
  have hNJ' : (N:ℝ)*J≤2*((B:ℝ)*j) := by
    have h : (N:ℝ)*J≤(B:ℝ)*(2*j) := by exact_mod_cast hNJ
    linarith only [h]
  have hR : (v:ℝ)^96≤(B:ℝ)*j := by exact_mod_cast hj
  have hd : (N:ℝ)*L*(J*N*H*V*T^3)*W ≤ 8*R := calc
    _ = (N*J:ℝ)*H*((N:ℝ)*V*T^3*L*W) := by ring
    _ ≤ (2*((B:ℝ)*j))*H*((A:ℝ)*V*T^3*(2*T)*W) := by gcongr <;> first | exact hNJ' | exact_mod_cast hN | exact hL
    _ = 4*((B:ℝ)*j)*H*((A:ℝ)*V*T^4*W) := by ring
    _ ≤ 4*((B:ℝ)*j)*H*(2*(v:ℝ)^48) := mul_le_mul_of_nonneg_left hscale.2.1 (by positivity)
    _ ≤ 4*((B:ℝ)*j)*H*(2*H) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by exact_mod_cast hH : (v:ℝ)^48≤H) (by norm_num : (0:ℝ)≤2)) (by positivity)
    _ = _ := by dsimp only [R]; ring
  have hg : (N:ℝ)*L*(J*Q)*W ≤ 432*R := calc
    _ ≤ (N:ℝ)*(2*T)*(J*Q)*W := by gcongr
    _ = 2*(N*J:ℝ)*(Q*(T*W)) := by ring
    _ ≤ 2*(2*((B:ℝ)*j))*(Q*(v:ℝ)^3) := by gcongr <;> first | exact hNJ' | exact hscale.2.2
    _ ≤ 2*(2*((B:ℝ)*j))*(108*(H:ℝ)^2) := by gcongr
    _ = _ := by dsimp only [R]; ring
  change E≤512*K*H*T^6*L*Y at hec
  have hcen : (N:ℝ)*L*E*W ≤ 20480*R := calc
    _ ≤ (N:ℝ)*L*(512*K*H*T^6*L*Y)*W := by gcongr
    _ = 512*(N*K:ℝ)*H*T^6*L^2*(W*Y) := by ring
    _ ≤ 512*(H:ℝ)*H*T^6*(2*T)^2*(W*Y) := by gcongr
    _ = 2048*(H:ℝ)^2*(T^8*W*Y) := by ring
    _ ≤ 2048*(H:ℝ)^2*(10*(v:ℝ)^96) := mul_le_mul_of_nonneg_left hscale.1 (by positivity)
    _ ≤ 2048*(H:ℝ)^2*(10*((B:ℝ)*j)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR (by norm_num : (0:ℝ)≤10)) (by positivity)
    _ = _ := by dsimp only [R]; ring
  have hbound := chen_shared_box_centering A N H M J U K V G F a (fun _=>1) (fun u r=>w (u*r)) θ (fun _ hg=>hg) ho ha (by simp)
    (fun u hg r hr=>hw _ (hFS u hg r hr)) hcut hx T (fun m hm i hi=>(ht _ (by have := (hx m hm i hi).2; omega)).1)
  have hlag : chenLagCoefficient (fun _=>1) M=(fun _ _=>1) := by funext d i; simp [chenLagCoefficient]
  rw [hlag] at hbound
  rw [←shared_energy_eq _ _ _ _ _ _ _ F S a (fun _=>1) w θ he]
  apply (mul_le_mul_of_nonneg_right hbound hW₀).trans
  change (N:ℝ)*L*(J*N*H*V*T^3+2*(E+J*Q))*W≤_
  apply LE.le.trans _ (show 44000*R=44000*(B:ℝ)*j*(H:ℝ)^2 by dsimp only [R]; ring).le
  linarith only [hd,hg,hcen,show 0≤R by dsimp only [R]; positivity]

-- Move the left dyadic block throughout the range v^30 to v^36.

private theorem chen_long_block_sizes {v D : ℕ} (hv : 4≤v) (hD₀ : v^30≤D) (hD₁ : D≤v^48) :
    let H := v^48
    let x := v^96
    let K := H/D
    let M := K+1
    let J := 4*(x/D+1)
    0<D ∧ K≤v^18 ∧ D*K≤H ∧ H≤D*(K+1) ∧ D*J≤8*x ∧ 4*H≤x ∧ D≤H ∧ H≤D*M ∧ D*M≤2*H ∧ 4*x≤D*J := by
  intro H x K M J
  have hv₀ : 0<v := by omega
  have hm (i j : ℕ) (hh : i≤j) : v^i≤v^j := Nat.pow_le_pow_right hv₀ hh
  have hD : 0<D := (pow_pos hv₀ 30).trans_le hD₀
  have hDH : D≤H := hD₁
  have hHx : H≤x := hm _ _ (by decide)
  have hu (n : ℕ) : D*(n/D+1)≤n+D := by rw [Nat.mul_add,Nat.mul_one];exact Nat.add_le_add_right (Nat.mul_div_le ..) _
  have hl (n : ℕ) : n≤D*(n/D+1) := by
    rw [Nat.mul_comm]
    exact ((Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_succ_self (n/D))).le
  have hk : K≤v^18 := (Nat.div_le_div_left hD₀ (pow_pos hv₀ _)).trans_eq (by
    dsimp only [H];rw [show v^48=v^18*v^30 by ring,Nat.mul_div_cancel _ (pow_pos hv₀ _)])
  have hDJ : D*J=4*(D*(x/D+1)) := by dsimp only [J];ring
  have h4 : 4*H≤x := ((Nat.mul_le_mul_right H hv).trans_eq (show v*H=v^49 by dsimp only [H]; ring)).trans (hm _ _ (by decide))
  have hJ := hu x
  have hJ' := hl x
  have hM := hu H
  exact ⟨hD,hk,Nat.mul_div_le ..,hl H,by omega,h4,hDH,hl H,hM.trans (by omega),by omega⟩

private theorem chen_flexible_untruncated : ∀ᶠ v : ℕ in atTop,∀ D q T C V E : ℕ,∀ S : Finset ℕ,
    ∀ a w : ℕ→ℂ,∀ θ : ℝ,∀ c : ℤ,v^30≤D → D≤v^48 → v^96≤T → T≤2*v^96 →
    0<C → V≤E → E≤v^49 → C^2≤v^100 → (2*D)^2≤v^100 → 2*max D (V*(C^2+1))≤v^100 →
    (let t := (v:ℝ)^(1/256:ℝ)
     let L := (v:ℝ)^(7/20:ℝ)
     t^8*L*((E:ℝ)*C*Real.sqrt D+E*D*Real.sqrt D)≤10*(v:ℝ)^96 ∧
       (D:ℝ)*V*t^4*L≤2*(v:ℝ)^48 ∧ t*L≤(v:ℝ)^3) →
    S⊆Icc 1 E → (∀s∈S,∃u∈Icc 1 V,∃r∈Icc 1 C,u*r=s) → (∀s∈S,Nat.Coprime 2 s) →
    v^4≤q → q≤v^44 → IsCoprime c (q:ℤ) → |θ-(c:ℝ)/q|≤1/(q:ℝ)^2 →
    (∀m∈range D,‖a (D+m)‖≤1) → (∀s∈S,‖w s‖≤1) →
    (∑u : Fin (v^96),‖∑i : Fin (v^48),((RealPhase.phase θ)⁻¹)^i.val*chenRectValue D S a w (T+u.val-i.val)‖^2)*
      (v:ℝ)^(7/20:ℝ)≤352000*(v:ℝ)^192 := by
  classical
  filter_upwards [chen_arbitrary_cost_box,eventually_ge_atTop (4:ℕ)] with v h hv
  intro D q T C V E S a w θ c hD₀ hD₁ hT hT' hC hVE hE hC₂ hA₂ hsize hs hS hfac hodd hq hq' hc hθ ha hw
  let H := v^48
  let x := v^96
  let K := H/D
  let M := K+1
  let J := 4*(x/D+1)
  let U := 32*x
  let J₀ := 8*x
  let ξ := (RealPhase.phase θ)⁻¹
  let L := (v:ℝ)^(7/20:ℝ)
  have hv₀ : 0<v := by omega
  have hv₁ : 1≤v := by omega
  have hr : (1:ℝ)≤v := by exact_mod_cast hv₁
  have hr₀ := zero_lt_one.trans_le hr
  have hm (i j : ℕ) (hh : i≤j) : v^i≤v^j := Nat.pow_le_pow_right hv₀ hh
  obtain ⟨hD,hK,hDK,hcut,hDJ,h4,hDH,hDM,hDM',h4x⟩ := chen_long_block_sizes hv hD₀ hD₁
  change 0<D at hD
  change D*J≤8*x at hDJ
  change 4*H≤x at h4
  change H≤D*M at hDM
  change D*M≤2*H at hDM'
  change 4*x≤D*J at h4x
  change D≤H at hDH
  have hHT : H≤x := by omega
  have hxT : x≤T := hT
  have hxT' : T≤2*x := hT'
  have hU : U+2≤v^100 := by
    have hb : 34≤v^4 := (by decide : 34≤4^4).trans (Nat.pow_le_pow_left hv 4)
    have hx : 1≤v^96 := one_le_pow₀ hv₁
    have hh := (Nat.mul_le_mul_right (v^96) hb).trans_eq (show v^4*v^96=v^100 by ring)
    dsimp only [U,x];omega
  have hqH : q*v^4≤H := (Nat.mul_le_mul_right _ hq').trans_eq (show v^44*v^4=H by dsimp only [H];ring)
  have hbnds (m : ℕ) (hm₁ : m∈range D) (i : ℕ) (hi : i∈Ico M (M+J)) : H≤(D+m)*i ∧ (D+m)*i≤U := by
    obtain ⟨hi₁,hi₂⟩ := mem_Ico.mp hi
    have hmd := mem_range.mp hm₁
    refine ⟨hDM.trans (Nat.mul_le_mul (by omega) hi₁),?_⟩
    calc (D+m)*i≤(2*D)*(M+J) := Nat.mul_le_mul (by omega) hi₂.le
         _=2*(D*M+D*J) := by ring
         _≤U := by dsimp only [U];omega
  have hbox := h D D H M J 1 J₀ K U C V E q S a w θ c hD le_rfl hC hVE hE hs hC₂ hA₂ hsize
    le_rfl hK hDK hcut (by dsimp only [J₀,x];rw [one_mul];omega) (by dsimp only [J₀];omega)
    (fun e he=>(mem_Icc.mp (hS he)).2) hfac hodd hq hqH (by
      have hU' : H≤x := hHT; have hU'' : U+2≤v^100 := hU; dsimp only [U] at hU'';omega) hU hc hθ ha hw hbnds
  let I := Ico M (M+J)
  let F (u : ℕ) := ‖∑r∈range D,a (D+r)*∑i∈I.filter (fun i=>u<(D+r)*i ∧ (D+r)*i≤u+H),
    dispersionFactor θ (fun _=>1) w S (D+r) i‖^2
  let B (u : Fin x) := T+u.val-H
  have hHlarge : 6*H≤x := by
    have hc : 6≤v^2 := (by decide : 6≤4^2).trans (Nat.pow_le_pow_left hv 2)
    exact ((Nat.mul_le_mul_right H hc).trans_eq (show v^2*H=v^50 by dsimp only [H];ring)).trans (hm _ _ (by decide))
  have hrow (u : Fin x) : ‖∑i : Fin H,ξ^i.val*chenRectValue D S a w (T+u.val-i.val)‖^2=F (B u) := by
    have hu := u.isLt
    have hHTu : H≤T+u.val := by omega
    have hwin (n : ℕ) (hn : n∈Ioc (T+u.val-H) (T+u.val)) (r : ℕ) (hr : r∈range D) (_ : D+r∣n) :
        n/(D+r)∈I := by
      have hr' := mem_range.mp hr
      obtain ⟨hn₁,hn₂⟩ := mem_Ioc.mp hn
      have hd : 0<D+r := by omega
      apply mem_Ico.mpr
      constructor
      · apply (Nat.le_div_iff_mul_le hd).mpr
        calc M*(D+r)≤M*(2*D) := Nat.mul_le_mul_left M (by omega)
             _=2*(D*M) := by ring
             _≤n := by omega
      · apply (Nat.div_lt_iff_lt_mul hd).mpr
        calc n < 4*x := by omega
             _≤J*D := by simpa only [Nat.mul_comm J D] using h4x
             _≤(M+J)*(D+r) := Nat.mul_le_mul (Nat.le_add_left J M) (Nat.le_add_right D r)
    have hh := congrArg (fun t : ℝ=>t^2) (chen_rectangle_physical S a w θ hHTu hwin)
    simpa only [F,B,Nat.sub_add_cancel hHTu,I,ξ] using hh
  have hinj : Set.InjOn B ((Finset.univ : Finset (Fin x)):Set (Fin x)) := by
    intro u _ w _ h;apply Fin.ext;dsimp only [B] at h;omega
  have hsub : (univ.image B)⊆range U := by
    intro y hy;obtain ⟨u,_,rfl⟩ := mem_image.mp hy
    apply mem_range.mpr;dsimp only [B,U];have := u.isLt;omega
  have hfeed : (∑u : Fin x,‖∑i : Fin H,ξ^i.val*chenRectValue D S a w (T+u.val-i.val)‖^2)≤∑u∈range U,F u := by
    rw [sum_congr rfl (fun u _=>hrow u),←sum_image hinj]
    exact sum_le_sum_of_subset_of_nonneg hsub (fun i _ _=>sq_nonneg _)
  apply ((mul_le_mul_of_nonneg_right hfeed (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans hbox).trans_eq
  dsimp only [x,J₀,H];push_cast;ring

private theorem chen_long_block_untruncated : ∀ᶠ v : ℕ in atTop,∀ D q T : ℕ,∀ S : Finset ℕ,
    ∀ a w : ℕ→ℂ,∀ θ : ℝ,∀ c : ℤ,v^30≤D → D≤v^36 → v^96≤T → T≤2*v^96 →
    S⊆Icc 1 (v^41) → (∀s∈S,∃u∈Icc 1 (v^11),∃r∈Icc 1 (v^36),u*r=s) → (∀s∈S,Nat.Coprime 2 s) →
    v^4≤q → q≤v^44 → IsCoprime c (q:ℤ) → |θ-(c:ℝ)/q|≤1/(q:ℝ)^2 →
    (∀m∈range D,‖a (D+m)‖≤1) → (∀s∈S,‖w s‖≤1) →
    (∑u : Fin (v^96),‖∑i : Fin (v^48),((RealPhase.phase θ)⁻¹)^i.val*chenRectValue D S a w (T+u.val-i.val)‖^2)*
      (v:ℝ)^(7/20:ℝ)≤352000*(v:ℝ)^192 := by
  filter_upwards [chen_flexible_untruncated,eventually_ge_atTop (4:ℕ)] with v h hv
  intro D q T S a w θ c hD₀ hD₁ hT hT' hS hfac hodd hq hq' hc hθ ha hw
  let L := (v:ℝ)^(7/20:ℝ)
  have hv₀ : 0<v := by omega
  have hv₁ : 1≤v := by omega
  have hr : (1:ℝ)≤v := by exact_mod_cast hv₁
  have hr₀ := zero_lt_one.trans_le hr
  have hm (i j : ℕ) (hh : i≤j) : v^i≤v^j := Nat.pow_le_pow_right hv₀ hh
  have hcoeff (j : ℕ) {r : ℝ} (hh : (j:ℝ)≤r) : ((v^j:ℕ):ℝ)≤(v:ℝ)^r := by
    rw [Nat.cast_pow,←Real.rpow_natCast];exact Real.rpow_le_rpow_of_exponent_le hr hh
  have hscale := reciprocal_shared_cost_scales v D (v^36) (v^41) (v^11) hv₁
    ((Nat.cast_le.mpr hD₁).trans (hcoeff 36 (by norm_num)))
    ((hcoeff 36 (r:=4563/125) (by norm_num)).trans (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ)≤4))) le_rfl
    ((hcoeff 11 (r:=57/5) (by norm_num)).trans (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ)≤2)))
  let t := (v:ℝ)^(1/256:ℝ)
  let y := ((v^41:ℕ):ℝ)*(v^36:ℕ)*Real.sqrt D+((v^41:ℕ):ℝ)*D*Real.sqrt D
  have hs : t^8*L*y≤10*(v:ℝ)^96 ∧ (D:ℝ)*(v^11:ℕ)*t^4*L≤2*(v:ℝ)^48 ∧ t*L≤(v:ℝ)^3 := by
    refine ⟨hscale.1.trans (by gcongr <;> norm_num),hscale.2.1,?_⟩
    dsimp only [t,L]; rw [←Real.rpow_add hr₀,←Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hr;norm_num
  have hsize : 2*max D (v^11*((v^36)^2+1))≤v^100 := by
    have h2 := hD₁.trans (hm 36 83 (by decide))
    have h3 := hm 11 83 (by decide)
    have hu := ((Nat.mul_le_mul_right (v^83) hv).trans_eq (show v*v^83=v^84 by ring)).trans (hm 84 100 (by decide))
    rw [Nat.mul_add,show v^11*(v^36)^2=v^83 by ring,mul_one,max_eq_right (by omega)];omega
  have hA₂ : (2*D)^2≤v^100 := by
    calc (2*D)^2≤(2*v^36)^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hD₁) 2
         _=4*v^72 := by ring
         _≤v*v^72 := Nat.mul_le_mul_right _ hv
         _=v^73 := by ring
         _≤_ := hm _ _ (by decide)
  exact h D q T (v^36) (v^11) (v^41) S a w θ c hD₀ (hD₁.trans (hm 36 48 (by decide))) hT hT' (pow_pos hv₀ _)
    (hm _ _ (by decide)) (hm _ _ (by decide)) ((show (v^36)^2=v^72 by ring).le.trans (hm _ _ (by decide))) hA₂ hsize hs
    hS hfac hodd hq hq' hc hθ ha hw

private theorem chen_square_untruncated : ∀ᶠ v : ℕ in atTop,∀ D q T : ℕ,∀ S : Finset ℕ,
    ∀ a w : ℕ→ℂ,∀ θ : ℝ,∀ c : ℤ,v^30≤D → D≤v^38 → v^96≤T → T≤2*v^96 →
    S⊆Icc 1 (v^38) → (∀s∈S,Nat.Coprime 2 s) →
    v^4≤q → q≤v^44 → IsCoprime c (q:ℤ) → |θ-(c:ℝ)/q|≤1/(q:ℝ)^2 →
    (∀m∈range D,‖a (D+m)‖≤1) → (∀s∈S,‖w s‖≤1) →
    (∑u : Fin (v^96),‖∑i : Fin (v^48),((RealPhase.phase θ)⁻¹)^i.val*chenRectValue D S a w (T+u.val-i.val)‖^2)*
      (v:ℝ)^(7/20:ℝ)≤352000*(v:ℝ)^192 := by
  filter_upwards [chen_flexible_untruncated,eventually_ge_atTop (4:ℕ)] with v h hv
  intro D q T S a w θ c hD₀ hD₁ hT hT' hS hodd hq hq' hc hθ ha hw
  let L := (v:ℝ)^(7/20:ℝ)
  let t := (v:ℝ)^(1/256:ℝ)
  have hv₀ : 0<v := by omega
  have hv₁ : 1≤v := by omega
  have hr : (1:ℝ)≤v := by exact_mod_cast hv₁
  have hr₀ := zero_lt_one.trans_le hr
  have hm (i j : ℕ) (hh : i≤j) : v^i≤v^j := Nat.pow_le_pow_right hv₀ hh
  have h₁ : (D:ℝ)≤(v:ℝ)^38 := by exact_mod_cast hD₁
  have hroot : Real.sqrt D≤(v:ℝ)^19 := Real.sqrt_le_iff.mpr ⟨by positivity,h₁.trans_eq (by ring)⟩
  have hts (k : ℕ) (hk : k≤8) : t^k*L≤(v:ℝ) := by
    dsimp only [t,L];rw [←Real.rpow_mul_natCast hr₀.le,←Real.rpow_add hr₀]
    apply (Real.rpow_le_rpow_of_exponent_le hr _).trans_eq (Real.rpow_one _)
    have hh : (k:ℝ)≤8 := by exact_mod_cast hk
    linarith only [hh]
  let Y := ((v^38:ℕ):ℝ)*(v^38:ℕ)*Real.sqrt D+((v^38:ℕ):ℝ)*D*Real.sqrt D
  have hY : Y≤2*(v:ℝ)^95 := by
    dsimp only [Y];push_cast
    calc _ ≤ (v:ℝ)^38*(v:ℝ)^38*(v:ℝ)^19+(v:ℝ)^38*(v:ℝ)^38*(v:ℝ)^19 := by gcongr
         _ = _ := by ring
  have hcost : t^8*L*Y≤10*(v:ℝ)^96 ∧ (D:ℝ)*(1:ℕ)*t^4*L≤2*(v:ℝ)^48 ∧ t*L≤(v:ℝ)^3 := by
    constructor
    · calc _≤(v:ℝ)*(2*(v:ℝ)^95) := mul_le_mul (hts _ (by decide)) hY (by dsimp only [Y];positivity) (Nat.cast_nonneg _)
           _=2*(v:ℝ)^96 := by ring
           _≤_ := by gcongr <;> norm_num
    constructor
    · calc _=(D:ℝ)*(t^4*L) := by push_cast;ring
           _≤(v:ℝ)^38*(v:ℝ) := mul_le_mul h₁ (hts _ (by decide)) (by dsimp only [t,L];positivity) (by positivity)
           _=(v:ℝ)^39 := by ring
           _≤(v:ℝ)^48 := pow_le_pow_right₀ hr (by decide)
           _≤_ := by linarith only [show 0≤(v:ℝ)^48 by positivity]
    · have h₁ : t*L≤(v:ℝ) := by simpa only [pow_one] using hts 1 (by decide)
      have h₂ : (v:ℝ)≤(v:ℝ)^3 := by simpa only [pow_one] using pow_le_pow_right₀ hr (by decide : 1≤3)
      exact h₁.trans h₂
  have hA₂ : (2*D)^2≤v^100 := by
    calc (2*D)^2≤(2*v^38)^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hD₁) 2
         _=4*v^76 := by ring
         _≤v*v^76 := Nat.mul_le_mul_right _ hv
         _=v^77 := by ring
         _≤_ := hm _ _ (by decide)
  have hsize : 2*max D (1*((v^38)^2+1))≤v^100 := by
    have h₁ := hD₁.trans (hm 38 76 (by decide))
    have h₂ : 1≤v^76 := one_le_pow₀ hv₁
    have h₃ := ((Nat.mul_le_mul_right (v^76) hv).trans_eq (show v*v^76=v^77 by ring)).trans (hm 77 100 (by decide))
    rw [one_mul,show (v^38)^2=v^76 by ring,max_eq_right (by omega)];omega
  exact h D q T (v^38) 1 (v^38) S a w θ c hD₀ (hD₁.trans (hm 38 48 (by decide))) hT hT'
    (pow_pos hv₀ _) (one_le_pow₀ hv₁) (hm _ _ (by decide)) ((show (v^38)^2=v^76 by ring).le.trans (hm _ _ (by decide))) hA₂ hsize hcost
    hS (fun e he=>⟨1,by simp,e,hS he,one_mul e⟩) hodd hq hq' hc hθ ha hw

-- Sum the dyadic blocks and subtract the already bounded low periods.

open private index_middle_block from Conjectures.Goldbach.ChenShortTargetWindow
open private reciprocal_height from Conjectures.Goldbach.ChenShortTargetDispersion

noncomputable def chenPrefixLong (D C : ℕ) (S : Finset ℕ) (a b : ℕ→ℂ) (n : ℕ) : ℂ :=
  ∑d∈n.divisors,if d≤D then ∑e∈S,if e∣n+2 ∧ C<d.lcm e then a d*b e else 0 else 0

noncomputable def chenMiddleCut (lo hi : ℕ) (a : ℕ→ℂ) (d : ℕ) : ℂ := if d∈Icc lo hi then a d else 0

private theorem chen_rectangle_divisor_form {n : ℕ} (hn : 0<n) (D : ℕ) (S : Finset ℕ) (a b : ℕ→ℂ) :
    chenRectValue D S a b n=(∑d∈n.divisors,if d∈Ico D (2*D) then a d else 0)*(∑e∈S,if e∣n+2 then b e else 0) := by
  dsimp only [chenRectValue]
  rw [chen_select_divisors hn,sum_Ico_eq_sum_range,show 2*D-D=D by omega]

private theorem chen_rectangle_prefix_split {v n : ℕ} (hv : 0<v) (hn : 0<n) (k : ℕ) (S : Finset ℕ) (hS : S⊆Icc 1 (v^41)) (a b : ℕ→ℂ) :
    let t := v^30
    let Z := v^(30+k)
    let C := v^71
    let I := range (Nat.log 2 (v^k)+1)
    let A (j : ℕ) := t*2^j
    let a' := chenMiddleCut t Z a
    chenPrefixLong Z C S a b n=(∑j∈I,chenRectValue (A j) S a' b n)-periodSum C a' (chenSelectCut S b) n := by
  classical
  intro t Z C I A a'
  have ht : 0<t := pow_pos hv _
  have hZ : Z=t*v^k := by dsimp only [t,Z];rw [pow_add]
  have hC : t*v^41=C := by dsimp only [t,C];ring
  have hbin (d : ℕ) : (∑ j∈I,if d∈Ico (A j) (2*A j) then a' d else 0)=a' d := by
    by_cases hd : d∈Icc t Z
    · obtain ⟨hd₁,hd₂⟩ := mem_Icc.mp hd
      have hh : d/t≤v^k := (Nat.div_le_div_right hd₂).trans_eq (by rw [hZ,Nat.mul_div_right _ ht])
      have hj : Nat.log 2 (d/t)∈I := mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hh))
      simp_rw [show ∀j,d∈Ico (A j) (2*A j) ↔ Nat.log 2 (d/t)=j from fun j=>index_middle_block t d j ht hd₁]
      rw [sum_eq_single_of_mem (Nat.log 2 (d/t)) hj (fun j _ hne=>if_neg (Ne.symm hne)),if_pos rfl]
    · have hz : a' d=0 := if_neg hd
      simp [hz]
  have hex : (∑j∈I,chenRectValue (A j) S a' b n)=(∑d∈n.divisors,a' d)*(∑e∈S,if e∣n+2 then b e else 0) := by
    simp_rw [chen_rectangle_divisor_form hn]
    rw [←sum_mul,sum_comm]
    simp_rw [hbin]
  let F (d e : ℕ) := if d.lcm e≤C then a' d*b e else 0
  have hper : periodSum C a' (chenSelectCut S b) n=∑d∈n.divisors,∑e∈S,if e∣n+2 then F d e else 0 := by
    rw [small_period_exact _ _ hn,sum_filter,divisorPairs,sum_product]
    apply sum_congr rfl;intro d _
    rw [←chen_select_divisors (by omega : 0<n+2)]
    apply sum_congr rfl;intro e _
    by_cases hc : d.lcm e≤C <;> by_cases he : e∈S <;> simp [F,chenSelectCut,hc,he]
  rw [hex,hper,chenPrefixLong,sum_mul,←sum_sub_distrib]
  apply sum_congr rfl;intro d hd
  have hd₀ := Nat.pos_of_mem_divisors hd
  by_cases hdZ : d≤Z
  · rw [ite_eq_left hdZ,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl;intro e he
    obtain ⟨he₀,hemax⟩ := mem_Icc.mp (hS he)
    by_cases hd' : t≤d
    · have heq : a' d=a d := if_pos (mem_Icc.mpr ⟨hd',hdZ⟩)
      by_cases he' : e∣n+2 <;> by_cases hc : d.lcm e≤C
      · simp [he',hc,not_lt.mpr hc,F,heq]
      · simp [he',hc,lt_of_not_ge hc,F,heq]
      · simp [he',F]
      · simp [he',F]
    · have heq : a' d=0 := if_neg (fun h=>hd' (mem_Icc.mp h).1)
      have hh : d.lcm e≤C := (Nat.lcm_le_mul hd₀ he₀).trans ((Nat.mul_le_mul (le_of_not_ge hd') hemax).trans_eq hC)
      simp [F,heq,hh,not_lt.mpr hh]
  · have heq : a' d=0 := if_neg (fun h=>hdZ (mem_Icc.mp h).2)
    simp [hdZ,heq,F]

private theorem chen_grid_sum_energy {ι τ : Type*} [Fintype τ] (J : Finset ι) (G : ι→τ→ℂ) (W K : ℝ) (hW : 0≤W)
    (h : ∀j∈J,(∑u,‖G j u‖^2)*W≤K) :
    (∑u,‖∑j∈J,G j u‖^2)*W≤(J.card:ℝ)^2*K := by
  have hp (u : τ) : ‖∑j∈J,G j u‖^2≤(J.card:ℝ)*∑j∈J,‖G j u‖^2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans sq_sum_le_card_mul_sum_sq
  have hh := sum_le_sum (s:=univ) (fun u _=>hp u)
  rw [←mul_sum,sum_comm] at hh
  have hh' := sum_le_sum h
  rw [sum_const,nsmul_eq_mul] at hh'
  calc (∑u,‖∑j∈J,G j u‖^2)*W ≤ (J.card*(∑j∈J,∑u,‖G j u‖^2))*W := mul_le_mul_of_nonneg_right hh hW
       _ = J.card*(∑j∈J,(∑u,‖G j u‖^2)*W) := by rw [←sum_mul];ring
       _ ≤ J.card*(J.card*K) := mul_le_mul_of_nonneg_left hh' (Nat.cast_nonneg _)
       _ = _ := by ring

-- All unfactored left divisors through v^36, including every high-period dyadic block.
private theorem chen_aggregate_blocks : ∀ᶠ v : ℕ in atTop,∀ q T k : ℕ,∀ [NeZero q],∀ S : Finset ℕ,
    ∀ a b : ℕ→ℂ,∀ θ : ℝ,∀ c : ℤ,k≤70 → v^96≤T → T≤2*v^96 →
    (∀d,0<d → d≤v^(30+k) → ‖a d‖≤1) → (∀e∈S,‖b e‖≤1) → S⊆Icc 1 (v^41) →
    v^4≤q → q≤v^44 → IsCoprime c (q:ℤ) → 2*Real.pi*|θ-(c:ℝ)/q|≤1/(v:ℝ)^48 →
    (∀ D:ℕ,v^30≤D → D≤v^(30+k) → ∀ a' : ℕ→ℂ,(∀m∈range D,‖a' (D+m)‖≤1) →
      (∑u : Fin (v^96),‖∑i : Fin (v^48),((RealPhase.phase θ)⁻¹)^i.val*
        chenRectValue D S a' b (T+u.val-i.val)‖^2)*(v:ℝ)^(7/20:ℝ)≤352000*(v:ℝ)^192) →
    (∑u : Fin (v^96),‖∑i : Fin (v^48),((RealPhase.phase θ)⁻¹)^i.val*
      chenPrefixLong (v^(30+k)) (v^71) S a b (T+u.val-i.val)‖^2)*(v:ℝ)^(1/3:ℝ)≤17000000*(v:ℝ)^192 := by
  classical
  filter_upwards [chen_joint_complete_minor,reciprocal_height,eventually_ge_atTop (4:ℕ)] with v hper ht hv
  intro q T k _ S a b θ c hk hT hT' ha₀ hb hS hq hq' hc hξ hbox
  let H := v^48
  let x := v^96
  let C := v^71
  let t := v^30
  let Z := v^(30+k)
  let I := range (Nat.log 2 (v^k)+1)
  let D (j : ℕ) := t*2^j
  let ξ := (RealPhase.phase θ)⁻¹
  let L := (v:ℝ)^(7/20:ℝ)
  let L' := (v:ℝ)^(1/3:ℝ)
  let τ := (v:ℝ)^(1/256:ℝ)
  let a' := chenMiddleCut t Z a
  let F (f : ℕ→ℂ) (u : Fin x) := ∑i : Fin H,ξ^i.val*f (T+u.val-i.val)
  let G (j : ℕ) := F (chenRectValue (D j) S a' b)
  let P := F (periodSum C a' (chenSelectCut S b))
  have hv₀ : 0<v := by omega
  have hr : (1:ℝ)≤v := by exact_mod_cast (show 1≤v by omega)
  have hr₀ := zero_lt_one.trans_le hr
  have hτ : 1≤τ := Real.one_le_rpow hr (by norm_num)
  have hL : 0<L := Real.rpow_pos_of_pos hr₀ _
  have hL' : 0≤L' := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hξ₁ : ‖ξ‖=1 := by simp [ξ,RealPhase.norm_phase]
  have hm (i j : ℕ) (hh : i≤j) : v^i≤v^j := Nat.pow_le_pow_right hv₀ hh
  have hT₀ : x≤T := hT
  have hHx : H≤x := hm _ _ (by decide)
  have ha (d : ℕ) : ‖a' d‖≤1 := by
    dsimp only [a',chenMiddleCut]
    split
    next hd =>
      have hd₀ : 0<d := (pow_pos hv₀ 30).trans_le (mem_Icc.mp hd).1
      exact ha₀ d hd₀ (mem_Icc.mp hd).2
    next => simp
  have hG (j : ℕ) (hj : j∈I) : (∑u : Fin x,‖G j u‖^2)*L≤352000*(v:ℝ)^192 := by
    have hmin : t≤D j := Nat.le_mul_of_pos_right t (pow_pos (by decide) _)
    have hpow : 2^j≤v^k := Nat.pow_le_of_le_log (pow_pos hv₀ k).ne' (Nat.le_of_lt_succ (mem_range.mp hj))
    have hmax : D j≤Z := (Nat.mul_le_mul_left t hpow).trans_eq (show t*v^k=Z by dsimp only [t,Z];rw [pow_add])
    exact hbox (D j) hmin hmax a' (fun m _=>ha _)
  have hcard : (I.card:ℝ)≤3*τ := by
    have hlog : Real.log ((v^k:ℕ):ℝ)≤τ := (ht _ (hm k 100 (by omega))).2
    have h₂ := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    have hp : (2:ℝ)^(Nat.log 2 (v^k))≤(v^k:ℕ) := by exact_mod_cast Nat.pow_log_le_self 2 (pow_pos hv₀ k).ne'
    have hh := Real.log_le_log (by positivity) hp
    rw [Real.log_pow] at hh;dsimp only [I];rw [card_range];push_cast
    have h₂' : (1:ℝ)/2≤Real.log 2 := by norm_num at h₂ ⊢;exact h₂
    linarith only [hh,mul_le_mul_of_nonneg_left h₂' (Nat.cast_nonneg (Nat.log 2 (v^k)) (α:=ℝ)),hlog,hτ]
  have hgain : τ^2*L'≤L := by
    dsimp only [τ,L',L]
    rw [←Real.rpow_mul_natCast hr₀.le,←Real.rpow_add hr₀]
    apply Real.rpow_le_rpow_of_exponent_le hr;norm_num
  have hpay := chen_grid_sum_energy I G L (352000*(v:ℝ)^192) hL.le hG
  let ZG := ∑u : Fin x,‖∑j∈I,G j u‖^2
  have hZ : ZG*L≤9*τ^2*(352000*(v:ℝ)^192) := hpay.trans (by
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2
    rw [mul_pow] at hh; norm_num at hh; gcongr)
  have hZG : ZG*L'≤3168000*(v:ℝ)^192 := by
    apply (mul_le_mul_iff_left₀ hL).mp
    calc ZG*L'*L=(ZG*L)*L' := by ring
         _≤(9*τ^2*(352000*(v:ℝ)^192))*L' := mul_le_mul_of_nonneg_right hZ hL'
         _=(3168000*(v:ℝ)^192)*(τ^2*L') := by ring
         _≤(3168000*(v:ℝ)^192)*L := mul_le_mul_of_nonneg_left hgain (by positivity)
  obtain ⟨χ,hχ⟩ := chen_minor_arc_unit hc θ
  have hlow := hper q T H C χ ξ hξ₁ (hχ.trans hξ) hq hq' (pow_pos hv₀ _) le_rfl (by omega) (by change H≤2*H;omega) le_rfl
    a' (chenSelectCut S b) (fun p hp=>by
      by_cases hh : p.2∈S
      · rw [chenSelectCut,ite_eq_left hh,norm_mul];exact (mul_le_mul (ha _) (hb _ hh) (norm_nonneg _) (by norm_num)).trans (by norm_num)
      · simp [chenSelectCut,hh])
  have hLv : L'≤(v:ℝ) := (Real.rpow_le_rpow_of_exponent_le hr (by norm_num : (1/3:ℝ)≤1)).trans_eq (Real.rpow_one _)
  have hP : (∑u : Fin x,‖P u‖^2)*L'≤5000000*(v:ℝ)^192 := (mul_le_mul hlow hLv hL' (by positivity)).trans_eq (by ring)
  have hsum (u : Fin x) : F (chenPrefixLong Z C S a b) u=(∑j∈I,G j u)-P u := by
    dsimp only [F,G,P]
    have hpt (i : Fin H) := chen_rectangle_prefix_split hv₀ (by have := i.isLt;omega : 0<T+u.val-i.val) k S hS a b
    have he (i : Fin H) : chenPrefixLong Z C S a b (T+u.val-i.val)=
        (∑j∈I,chenRectValue (D j) S a' b (T+u.val-i.val))-periodSum C a' (chenSelectCut S b) (T+u.val-i.val) := hpt i
    rw [sum_congr rfl (fun i _=>congrArg (fun z:ℂ=>ξ^i.val*z) (he i))]
    simp only [mul_sub,mul_sum,sum_sub_distrib]
    rw [sum_comm]
  change (∑u : Fin x,‖F (chenPrefixLong Z C S a b) u‖^2)*L'≤_
  simp_rw [hsum]
  apply (mul_le_mul_of_nonneg_right (chen_sum_sub_energy (fun u=>∑j∈I,G j u) P) hL').trans
  change 2*(ZG+_)*L'≤_
  linarith only [hZG,hP,show 0≤(v:ℝ)^192 by positivity]

theorem chen_divisor_prefix_minor : ∀ᶠ v : ℕ in atTop,∀ q T : ℕ,∀ [NeZero q],∀ S : Finset ℕ,∀ a b : ℕ→ℂ,∀ θ : ℝ,∀ c : ℤ,
    v^96≤T → T≤2*v^96 → (∀d,0<d → d≤v^36 → ‖a d‖≤1) → (∀e∈S,‖b e‖≤1) → S⊆Icc 1 (v^41) →
    (∀s∈S,∃u∈Icc 1 (v^11),∃r∈Icc 1 (v^36),u*r=s) → (∀s∈S,Nat.Coprime 2 s) →
    v^4≤q → q≤v^44 → IsCoprime c (q:ℤ) → |θ-(c:ℝ)/q|≤1/(q:ℝ)^2 →
    2*Real.pi*|θ-(c:ℝ)/q|≤1/(v:ℝ)^48 →
    (∑u : Fin (v^96),‖∑i : Fin (v^48),((RealPhase.phase θ)⁻¹)^i.val*
      chenPrefixLong (v^36) (v^71) S a b (T+u.val-i.val)‖^2)*
      (v:ℝ)^(1/3:ℝ)≤17000000*(v:ℝ)^192 := by
  filter_upwards [chen_aggregate_blocks,chen_long_block_untruncated] with v h hbox
  intro q T _ S a b θ c hT hT' ha hb hS hfac hodd hq hq' hc hθ hξ
  exact h q T 6 S a b θ c (by decide) hT hT' ha hb hS hq hq' hc hξ
    (fun D hlo hhi a' ha'=>hbox D q T S a' b θ c hlo hhi hT hT' hS hfac hodd hq hq' hc hθ ha' hb)

theorem chen_square_divisor_minor : ∀ᶠ v : ℕ in atTop,∀ q T : ℕ,∀ [NeZero q],∀ S : Finset ℕ,∀ a b : ℕ→ℂ,∀ θ : ℝ,∀ c : ℤ,
    v^96≤T → T≤2*v^96 → (∀d,0<d → d≤v^38 → ‖a d‖≤1) → (∀e∈S,‖b e‖≤1) → S⊆Icc 1 (v^38) →
    (∀s∈S,Nat.Coprime 2 s) → v^4≤q → q≤v^44 → IsCoprime c (q:ℤ) → |θ-(c:ℝ)/q|≤1/(q:ℝ)^2 →
    2*Real.pi*|θ-(c:ℝ)/q|≤1/(v:ℝ)^48 →
    (∑u : Fin (v^96),‖∑i : Fin (v^48),((RealPhase.phase θ)⁻¹)^i.val*
      chenPrefixLong (v^38) (v^71) S a b (T+u.val-i.val)‖^2)*(v:ℝ)^(1/3:ℝ)≤17000000*(v:ℝ)^192 := by
  filter_upwards [chen_aggregate_blocks,chen_square_untruncated,eventually_ge_atTop (1:ℕ)] with v h hbox hv
  intro q T _ S a b θ c hT hT' ha hb hS hodd hq hq' hc hθ hξ
  have hS' : S⊆Icc 1 (v^41) := fun d hd=>mem_Icc.mpr ⟨(mem_Icc.mp (hS hd)).1,
    (mem_Icc.mp (hS hd)).2.trans (Nat.pow_le_pow_right hv (by decide : 38≤41))⟩
  exact h q T 8 S a b θ c (by decide) hT hT' ha hb hS' hq hq' hc hξ
    (fun D hlo hhi a' ha'=>hbox D q T S a' b θ c hlo hhi hT hT' hS hodd hq hq' hc hθ ha' hb)

theorem chen_true_high_prefix_minor : ∀ᶠ v : ℕ in atTop,∀ q T N : ℕ,∀ [NeZero q],∀ S : Finset ℕ,∀ θ : ℝ,∀ c : ℤ,
    v^96≤T → T≤2*v^96 → v^71≤N → 2≤N → S⊆Icc 1 (v^41) →
    (∀s∈S,∃u∈Icc 1 (v^11),∃r∈Icc 1 (v^36),u*r=s) → (∀s∈S,Nat.Coprime 2 s) →
    v^4≤q → q≤v^44 → IsCoprime c (q:ℤ) → |θ-(c:ℝ)/q|≤1/(q:ℝ)^2 →
    2*Real.pi*|θ-(c:ℝ)/q|≤1/(v:ℝ)^48 →
    (∑u : Fin (v^96),‖∑i : Fin (v^48),((RealPhase.phase θ)⁻¹)^i.val*
      chenPrefixLong (v^36) (v^71) S (fun d=>(chenExactPrimeCoeff N d:ℂ)) (fun e=>(chenExactSecondCoeff N e:ℂ)) (T+u.val-i.val)‖^2)*
      (v:ℝ)^(1/3:ℝ)≤17000000*(v:ℝ)^192 := by
  filter_upwards [chen_divisor_prefix_minor,eventually_ge_atTop (1:ℕ)] with v h hv
  intro q T N inst S θ c hT hT' hN hN' hS hfac hodd hq hq' hc hθ hξ
  apply h q T S _ _ θ c hT hT' _ _ hS hfac hodd hq hq' hc hθ hξ
  · intro d hd hd'
    simpa only [Complex.norm_real,Real.norm_eq_abs] using (chen_exact_coeff_height hN' hd
      (hd'.trans ((Nat.pow_le_pow_right hv (by decide : 36≤71)).trans hN))).1
  · intro e he
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (hS he)
    simpa only [Complex.norm_real,Real.norm_eq_abs] using (chen_exact_coeff_height hN' h₁
      (h₂.trans ((Nat.pow_le_pow_right hv (by decide : 41≤71)).trans hN))).2

theorem chen_true_original_square_minor : ∀ᶠ v : ℕ in atTop,∀ q T N : ℕ,∀ [NeZero q],∀ S : Finset ℕ,∀ θ : ℝ,∀ c : ℤ,
    v^96≤T → T≤2*v^96 → v^71≤N → 2≤N → S⊆Icc 1 (v^38) →
    (∀s∈S,Nat.Coprime 2 s) →
    v^4≤q → q≤v^44 → IsCoprime c (q:ℤ) → |θ-(c:ℝ)/q|≤1/(q:ℝ)^2 →
    2*Real.pi*|θ-(c:ℝ)/q|≤1/(v:ℝ)^48 →
    (∑u : Fin (v^96),‖∑i : Fin (v^48),((RealPhase.phase θ)⁻¹)^i.val*
      chenPrefixLong (v^38) (v^71) S (fun d=>(chenExactPrimeCoeff N d:ℂ)) (fun e=>(chenExactSecondCoeff N e:ℂ)) (T+u.val-i.val)‖^2)*
      (v:ℝ)^(1/3:ℝ)≤17000000*(v:ℝ)^192 := by
  filter_upwards [chen_square_divisor_minor,eventually_ge_atTop (1:ℕ)] with v h hv
  intro q T N inst S θ c hT hT' hN hN' hS hodd hq hq' hc hθ hξ
  apply h q T S _ _ θ c hT hT' _ _ hS hodd hq hq' hc hθ hξ
  · intro d hd hd'
    simpa only [Complex.norm_real,Real.norm_eq_abs] using (chen_exact_coeff_height hN' hd
      (hd'.trans ((Nat.pow_le_pow_right hv (by decide : 38≤71)).trans hN))).1
  · intro e he
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (hS he)
    simpa only [Complex.norm_real,Real.norm_eq_abs] using (chen_exact_coeff_height hN' h₁
      (h₂.trans ((Nat.pow_le_pow_right hv (by decide : 38≤71)).trans hN))).2



-- Removing positive divisor columns below the square root preserves half the true Chen weight.
noncomputable def chenDropPositive (Y : ℕ) (f : ℕ→ℝ) (d : ℕ) : ℝ := if d≤Y then max (f d) 0 else 0

noncomputable def chenClipPositive (Y : ℕ) (f : ℕ→ℝ) (d : ℕ) : ℝ := f d-chenDropPositive Y f d

private theorem chen_drop_positive_nonneg (Y d : ℕ) (a : ℕ→ℝ) : 0≤chenDropPositive Y a d := by
  dsimp only [chenDropPositive]; split <;> first | exact le_max_right .. | exact le_rfl

theorem chen_clip_positive_height {Y d : ℕ} (f : ℕ→ℝ) (hf : |f d|≤1) : |chenClipPositive Y f d|≤1 := by
  by_cases h : d≤Y
  · by_cases hf' : 0≤f d
    · simp [chenClipPositive,chenDropPositive,h,max_eq_left hf']
    · simpa [chenClipPositive,chenDropPositive,h,max_eq_right (le_of_not_ge hf')] using hf
  · simpa [chenClipPositive,chenDropPositive,h] using hf

private theorem chen_inverse_at_one (f : ArithmeticFunction ℝ) : chenMobiusInverse f 1=f 1 := by
  simpa using chen_mobius_inverse_sum f 1

private theorem chen_second_at_one : chenExactSecond 1=0 := by
  simp [chen_exact_second_apply,chenExactPrime]

private theorem chen_second_at_prime {p : ℕ} (hp : p.Prime) : chenExactSecond p=(Real.log p)^2 := by
  rw [chen_exact_second_apply,hp.divisors,Finset.sum_insert (by simpa using hp.ne_one.symm),Finset.sum_singleton]
  simp [chenExactPrime,hp,hp.ne_zero,sq]

private theorem chen_second_coeff_prime {p : ℕ} (hp : p.Prime) (N : ℕ) : chenExactSecondCoeff N p=(Real.log p)^2/(Real.log N)^2 := by
  have hh := chen_mobius_inverse_sum chenExactSecond p
  rw [hp.divisors,Finset.sum_insert (by simpa using hp.ne_one.symm),Finset.sum_singleton,chen_inverse_at_one,chen_second_at_one,zero_add,
    chen_second_at_prime hp] at hh
  rw [chenExactSecondCoeff,hh]

theorem chen_clip_all_small_prime_columns {p Y : ℕ} (hp : p.Prime) (hY : p≤Y) (N : ℕ) :
    chenClipPositive Y (chenExactSecondCoeff N) p=0 := by
  have hh : 0≤chenExactSecondCoeff N p := by rw [chen_second_coeff_prime hp];positivity
  simp [chenClipPositive,chenDropPositive,hY,max_eq_left hh]

private theorem chen_second_convolution_pair {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hdiff : p≠r) :
    2*(Real.log p*Real.log r)≤chenExactSecond (p*r) := by
  rw [chen_exact_second_apply]
  let f (d : ℕ) := chenExactPrime d*chenExactPrime (p*r/d)
  have hsub : ({p,r}:Finset ℕ)⊆(p*r).divisors := by
    intro d hd
    rcases (by simpa only [mem_insert,mem_singleton] using hd : d=p ∨ d=r) with rfl|rfl
    · exact Nat.mem_divisors.mpr ⟨dvd_mul_right ..,Nat.mul_ne_zero hp.ne_zero hr.ne_zero⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_mul_left ..,Nat.mul_ne_zero hp.ne_zero hr.ne_zero⟩
  have h := sum_le_sum_of_subset_of_nonneg (f:=f) hsub (fun d _ _=>mul_nonneg (chen_exact_prime_le _).1 (chen_exact_prime_le _).1)
  rw [Finset.sum_insert (by simpa only [mem_singleton] using hdiff),Finset.sum_singleton] at h
  dsimp only [f] at h
  rw [Nat.mul_div_right _ hp.pos,Nat.mul_div_cancel _ hr.pos] at h
  have hpp : chenExactPrime p=Real.log p := by simp [chenExactPrime,hp]
  have hrr : chenExactPrime r=Real.log r := by simp [chenExactPrime,hr]
  rw [hpp,hrr] at h
  exact ((show 2*(Real.log (p:ℝ)*Real.log r)=Real.log p*Real.log r+Real.log r*Real.log p by ring).le.trans h).trans
    (le_add_of_nonneg_left (mul_nonneg (chen_exact_prime_le _).1 (Real.log_natCast_nonneg _)))

private theorem chen_drop_second_semiprime {p r Y : ℕ} (N : ℕ) (hp : p.Prime) (hr : r.Prime) (hpr : p≤r)
    (hY : Y^2<p*r) :
    2*(∑d∈(p*r).divisors,chenDropPositive Y (chenExactSecondCoeff N) d)≤chenExactSecond (p*r)/(Real.log N)^2 := by
  have hYr : Y<r := by
    by_contra! hh
    exact hY.not_ge ((Nat.mul_le_mul (hpr.trans hh) hh).trans_eq (sq Y).symm)
  have hzero : chenExactSecondCoeff N 1=0 := by simp [chenExactSecondCoeff,chen_inverse_at_one,chen_second_at_one]
  have h₁ : chenDropPositive Y (chenExactSecondCoeff N) 1=0 := by simp [chenDropPositive,hzero]
  have hrest (d : ℕ) (hd : d∈(p*r).divisors) (hdp : d≠p) : chenDropPositive Y (chenExactSecondCoeff N) d=0 := by
    by_cases hdy : d≤Y
    · obtain ⟨u,v,hu,hv,he⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.dvd_of_mem_divisors hd)
      rcases (Nat.dvd_prime hp).mp hu with h₁|h₁ <;> rcases (Nat.dvd_prime hr).mp hv with h₂|h₂ <;>
        rw [h₁,h₂] at he <;> try simp only [one_mul,mul_one] at he
      · simpa only [he] using (show chenDropPositive Y (chenExactSecondCoeff N) 1=0 by simp [chenDropPositive,hzero])
      · omega
      · omega
      · have hle : r≤p*r := Nat.le_mul_of_pos_left r hp.pos
        omega
    · simp [chenDropPositive,hdy]
  have hpD : p∈(p*r).divisors := Nat.mem_divisors.mpr ⟨dvd_mul_right ..,Nat.mul_ne_zero hp.ne_zero hr.ne_zero⟩
  rw [sum_eq_single_of_mem p hpD hrest]
  by_cases hpY : p≤Y
  · have hpne : p≠r := by omega
    have hcast := Real.log_le_log (by exact_mod_cast hp.pos : (0:ℝ)<p) (by exact_mod_cast hpr : (p:ℝ)≤r)
    have hl : (Real.log (p:ℝ))^2≤Real.log p*Real.log r := by simpa only [sq] using mul_le_mul_of_nonneg_left hcast (Real.log_natCast_nonneg _)
    rw [chenDropPositive,ite_eq_left hpY,chen_second_coeff_prime hp,max_eq_left (by positivity),←mul_div_assoc]
    exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ)≤2)).trans (chen_second_convolution_pair hp hr hpne)) (sq_nonneg _)
  · simp only [chenDropPositive,ite_eq_right hpY,mul_zero]
    exact div_nonneg (chen_exact_second_le _).1 (sq_nonneg _)

private theorem chen_drop_second_half {m Y : ℕ} (N : ℕ) (hm : 1 < m) (hs : m.primeFactorsList.length≤2) (hY : Y^2 < m) :
    2*(∑d∈m.divisors,chenDropPositive Y (chenExactSecondCoeff N) d)≤chenExactSecond m/(Real.log N)^2 := by
  rcases short_shape hm hs with hp|⟨p,r,hp,hr,he⟩
  · have hY' : ¬m≤Y := by have hh : Y≤Y^2 := Nat.le_self_pow (by decide) _;omega
    have hzero : chenExactSecondCoeff N 1=0 := by simp [chenExactSecondCoeff,chen_inverse_at_one,chen_second_at_one]
    rw [hp.divisors,Finset.sum_insert (by simpa using hp.ne_one.symm),Finset.sum_singleton]
    simp [chenDropPositive,hY',hzero,div_nonneg (chen_exact_second_le _).1 (sq_nonneg _)]
  · rw [←he] at hY ⊢
    rcases le_total p r with h|h
    · exact chen_drop_second_semiprime N hp hr h hY
    · rw [Nat.mul_comm p r] at hY ⊢
      exact chen_drop_second_semiprime N hr hp h hY

noncomputable def chenColumnMinorant (N Y q : ℕ) : ℝ :=
  chenDivisorProduct (chenExactPrimeCoeff N) (chenClipPositive Y (chenExactSecondCoeff N)) q

theorem chen_clipped_column_bounds (N Y q : ℕ) : chenColumnMinorant N Y q≤chenExactProduct N q ∧
    (chen q → Y^2<q+2 → chenExactProduct N q/2≤chenColumnMinorant N Y q) := by
  let A := chenExactPrime q/Real.log N
  let B := chenExactSecond (q+2)/(Real.log N)^2
  let D := ∑d∈(q+2).divisors,chenDropPositive Y (chenExactSecondCoeff N) d
  have hA : 0≤A := div_nonneg (chen_exact_prime_le _).1 (Real.log_natCast_nonneg _)
  have hD : 0≤D := sum_nonneg (fun d _=>chen_drop_positive_nonneg ..)
  have hF : chenExactProduct N q=A*B := by dsimp only [chenExactProduct,A,B];ring
  have hP : chenColumnMinorant N Y q=A*(B-D) := by
    rw [chenColumnMinorant,chenDivisorProduct]
    dsimp only [chenClipPositive]
    rw [sum_sub_distrib]
    dsimp only [chenExactPrimeCoeff,chenExactSecondCoeff]
    rw [←sum_div,←sum_div,chen_mobius_inverse_sum,chen_mobius_inverse_sum]
  rw [hF,hP]
  refine ⟨mul_le_mul_of_nonneg_left (sub_le_self _ hD) hA,?_⟩
  intro hq hY
  have hh : 2*D≤B := chen_drop_second_half N (by omega : 1<q+2) hq.2 hY
  have hz : B/2≤B-D := by linarith only [hh]
  calc A*B/2=A*(B/2) := by ring
       _≤_ := mul_le_mul_of_nonneg_left hz hA

theorem chen_clipped_true_floor {x p Y : ℕ} (hx : 4≤x) (hp : p∈roughChenPrimes x) (hY : Y^2<p+2) :
    1/2048≤chenColumnMinorant (2*x+2) Y p := by
  have h := (chen_clipped_column_bounds (2*x+2) Y p).2 (mem_roughChenPrimes.mp hp).2.2.1 hY
  linarith only [h,chen_exact_rough_mass_floor hx hp]



-- Restrict small input values before Möbius inversion. The full physical weight stays exact.
def chenSeedHasDivisor (v k : ℕ) : Prop := ∃u∈Icc (v^5) (v^11),u∣k

noncomputable def chenSecondSeed (v : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun k=>if v^41<k ∨ chenSeedHasDivisor v k then chenExactSecond k else 0,by simp⟩

noncomputable def chenShiftedSeedCoeff (v N e : ℕ) : ℝ :=
  if Nat.Coprime 2 e then chenMobiusInverse (chenSecondSeed v) e/(Real.log N)^2 else 0

private theorem chen_seed_bounds (v k : ℕ) : 0≤chenSecondSeed v k ∧ chenSecondSeed v k≤chenExactSecond k := by
  by_cases h : v^41<k ∨ chenSeedHasDivisor v k <;> simp [chenSecondSeed,h,(chen_exact_second_le k).1]

private theorem chen_seed_height {v N e : ℕ} (hN : 2≤N) (he : 0<e) (hmax : e≤N) : |chenShiftedSeedCoeff v N e|≤1 := by
  have hL := Real.log_pos (by exact_mod_cast (show 1<N by omega) : (1:ℝ)<N)
  have hl := Real.log_le_log (by exact_mod_cast he : (0:ℝ)<e) (by exact_mod_cast hmax : (e:ℝ)≤N)
  rw [chenShiftedSeedCoeff]
  split
  · rw [abs_div,abs_of_pos (pow_pos hL _)]
    apply (div_le_one (pow_pos hL _)).mpr
    exact (chen_inverse_height _ (fun d=>(chen_seed_bounds v d).1) e).trans ((sum_le_sum (fun d _=>
      (chen_seed_bounds v d).2.trans (chen_exact_second_le d).2)).trans ((chen_second_divisor_cumulative e).le.trans
        (pow_le_pow_left₀ (Real.log_natCast_nonneg _) hl 2)))
  · norm_num

private theorem chen_seed_small_zero {v N e : ℕ} (he : e≤v^41) (hs : ¬chenSeedHasDivisor v e) :
    chenShiftedSeedCoeff v N e=0 := by
  have hzero : chenMobiusInverse (chenSecondSeed v) e=0 := by
    rw [chenMobiusInverse,ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun i j=>chenSecondSeed v i*((μ : ArithmeticFunction ℝ) j))]
    apply sum_eq_zero;intro k hk
    have hdiv := Nat.dvd_of_mem_divisors hk
    have hkle := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hk).2) hdiv
    have hsk : ¬chenSeedHasDivisor v k := by
      rintro ⟨u,hu,hd⟩; exact hs ⟨u,hu,hd.trans hdiv⟩
    simp [chenSecondSeed,not_lt.mpr (hkle.trans he),hsk]
  simp [chenShiftedSeedCoeff,hzero]

theorem chen_seed_physical_exact {v N q : ℕ} (hq : 2<q) (hY : v^41<q+2) :
    chenDivisorProduct (chenExactPrimeCoeff N) (chenShiftedSeedCoeff v N) q=chenExactProduct N q := by
  rw [chenDivisorProduct]
  dsimp only [chenExactPrimeCoeff]
  rw [←sum_div,chen_mobius_inverse_sum]
  by_cases hp : q.Prime
  · have hodd := Nat.coprime_two_left.mpr ((hp.odd_of_ne_two (by omega)).add_even (by decide : Even 2))
    have he (d : ℕ) (hd : d∈(q+2).divisors) : chenShiftedSeedCoeff v N d=chenMobiusInverse (chenSecondSeed v) d/(Real.log N)^2 :=
      if_pos (hodd.coprime_dvd_right (Nat.dvd_of_mem_divisors hd))
    rw [sum_congr rfl he,←sum_div,chen_mobius_inverse_sum,chenExactProduct]
    have hB : chenSecondSeed v (q+2)=chenExactSecond (q+2) := if_pos (Or.inl hY)
    rw [hB];ring
  · simp [chenExactProduct,chenExactPrime,hp]

noncomputable def chenCertifiedDivisors (v : ℕ) : Finset ℕ :=
  (Icc 1 (v^41)).filter fun e=>Nat.Coprime 2 e ∧ chenSeedHasDivisor v e

private theorem chen_seed_factor {v e : ℕ} (hv : 0<v) (he : e∈chenCertifiedDivisors v) :
    ∃u∈Icc 1 (v^11),∃r∈Icc 1 (v^36),u*r=e := by
  obtain ⟨hh,_,u,hu,hud⟩ := mem_filter.mp he
  obtain ⟨hu₁,hu₂⟩ := mem_Icc.mp hu
  obtain ⟨he₁,he₂⟩ := mem_Icc.mp hh
  have hp : 0<v^5 := pow_pos hv _
  have hu₀ := hp.trans_le hu₁
  have hr := Nat.div_pos (Nat.le_of_dvd he₁ hud) hu₀
  have hr' : e/u≤v^36 := ((Nat.div_le_div_right he₂).trans (Nat.div_le_div_left hu₁ hp)).trans_eq (by
    rw [show v^41=v^36*v^5 by ring,Nat.mul_div_cancel _ hp])
  exact ⟨u,mem_Icc.mpr ⟨hu₀,hu₂⟩,e/u,mem_Icc.mpr ⟨hr,hr'⟩,Nat.mul_div_cancel' hud⟩

private theorem chen_certified_prefix_exact (v D C N n : ℕ) (a : ℕ→ℂ) :
    chenPrefixLong D C (Icc 1 (v^41)) a (fun e=>(chenShiftedSeedCoeff v N e:ℂ)) n=
      chenPrefixLong D C (chenCertifiedDivisors v) a (fun e=>(chenShiftedSeedCoeff v N e:ℂ)) n := by
  classical
  dsimp only [chenPrefixLong]
  apply sum_congr rfl;intro d hd
  split
  · rw [chenCertifiedDivisors,sum_filter]
    apply sum_congr rfl;intro e he
    by_cases h : Nat.Coprime 2 e ∧ chenSeedHasDivisor v e
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      have hzero : chenShiftedSeedCoeff v N e=0 := by
        by_cases hh : Nat.Coprime 2 e
        · exact chen_seed_small_zero (mem_Icc.mp he).2 (fun h'=>h ⟨hh,h'⟩)
        · exact if_neg hh
      simp [hzero]
  · rfl

theorem chen_unrestricted_true_prefix_minor : ∀ᶠ v : ℕ in atTop,∀ q T N : ℕ,∀ [NeZero q],∀ θ : ℝ,∀ c : ℤ,
    v^96≤T → T≤2*v^96 → v^71≤N → 2≤N → v^4≤q → q≤v^44 → IsCoprime c (q:ℤ) →
    |θ-(c:ℝ)/q|≤1/(q:ℝ)^2 → 2*Real.pi*|θ-(c:ℝ)/q|≤1/(v:ℝ)^48 →
    (∑u : Fin (v^96),‖∑i : Fin (v^48),((RealPhase.phase θ)⁻¹)^i.val*
      chenPrefixLong (v^36) (v^71) (Icc 1 (v^41)) (fun d=>(chenExactPrimeCoeff N d:ℂ))
        (fun e=>(chenShiftedSeedCoeff v N e:ℂ)) (T+u.val-i.val)‖^2)*(v:ℝ)^(1/3:ℝ)≤17000000*(v:ℝ)^192 := by
  filter_upwards [chen_divisor_prefix_minor,eventually_ge_atTop (1:ℕ)] with v h hv
  intro q T N _ θ c hT hT' hN hN' hq hq' hc hθ hξ
  let S := chenCertifiedDivisors v
  have hS : S⊆Icc 1 (v^41) := filter_subset .. 
  simp_rw [chen_certified_prefix_exact]
  apply h q T S _ _ θ c hT hT' _ _ hS (fun e he=>chen_seed_factor hv he) (fun e he=>(mem_filter.mp he).2.1) hq hq' hc hθ hξ
  · intro d hd hd'
    simpa only [Complex.norm_real,Real.norm_eq_abs] using (chen_exact_coeff_height hN' hd
      (hd'.trans ((Nat.pow_le_pow_right hv (by decide : 36≤71)).trans hN))).1
  · intro e he
    obtain ⟨he₁,he₂⟩ := mem_Icc.mp (hS he)
    simpa only [Complex.norm_real,Real.norm_eq_abs] using chen_seed_height (v:=v) hN' he₁
      (he₂.trans ((Nat.pow_le_pow_right hv (by decide : 41≤71)).trans hN))



-- Pass from the power scale to the original integer square-root windows.
private theorem chen_succ_power_gap (v : ℕ) (hv : 1≤v) (k : ℕ) :
    (v+1)^(k+1)≤v^(k+1)+3^(k+1)*v^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow := Nat.pow_le_pow_right (by omega : 0<v) (by omega : k≤k+1)
    have hc : 1≤3^(k+1) := one_le_pow₀ (by decide : 1≤3)
    calc (v+1)^(k+1+1)=(v+1)^(k+1)*(v+1) := pow_succ ..
         _≤(v^(k+1)+3^(k+1)*v^k)*(v+1) := Nat.mul_le_mul_right _ ih
         _=v^(k+1+1)+v^(k+1)+3^(k+1)*v^(k+1)+3^(k+1)*v^k := by ring
         _≤v^(k+1+1)+3^(k+1)*v^(k+1)+3^(k+1)*v^(k+1)+3^(k+1)*v^(k+1) := by
           gcongr;exact Nat.le_mul_of_pos_left _ hc
         _=v^(k+1+1)+3^(k+1+1)*v^(k+1) := by ring

private theorem chen_two_center_blocks {X x : ℕ} (hlo : x≤X) (hhi : X≤2*x) (F : ℕ→ℝ) (hF : ∀n,0≤F n) :
    (∑u : Fin X,F (X+u.val))≤(∑u : Fin x,F (X+u.val))+(∑u : Fin x,F (X+(X-x)+u.val)) := by
  rw [Fin.sum_univ_eq_sum_range (fun u=>F (X+u)) X,Fin.sum_univ_eq_sum_range (fun u=>F (X+u)) x,
    Fin.sum_univ_eq_sum_range (fun u=>F (X+(X-x)+u)) x,←sum_range_add_sum_Ico (fun u=>F (X+u)) hlo]
  refine add_le_add le_rfl ?_
  calc (∑u∈Ico x X,F (X+u))≤∑u∈Ico (X-x) X,F (X+u) := by
         apply sum_le_sum_of_subset_of_nonneg _ (fun u _ _=>hF _)
         intro u hu;obtain ⟨hu₁,hu₂⟩ := mem_Ico.mp hu;exact mem_Ico.mpr ⟨by omega,hu₂⟩
       _ = _ := by rw [sum_Ico_eq_sum_range,show X-(X-x)=x by omega];simp only [Nat.add_assoc]

private theorem chen_prefix_height {D C n : ℕ} (S : Finset ℕ) (a b : ℕ→ℂ) (ha : ∀d,0<d → d≤D → ‖a d‖≤1) (hb : ∀e∈S,‖b e‖≤1) :
    ‖chenPrefixLong D C S a b n‖≤(n.divisors.card:ℝ)*(n+2).divisors.card := by
  classical
  have hcount : ((S.filter (fun e=>e∣n+2)).card:ℝ)≤(n+2).divisors.card := by
    exact_mod_cast card_le_card (fun e he=>Nat.mem_divisors.mpr ⟨(mem_filter.mp he).2,by omega⟩)
  let G (d e : ℕ) : ℂ := if e∣n+2 ∧ C<d.lcm e then a d*b e else 0
  have hi (d : ℕ) (hd : d∈n.divisors) (hd' : d≤D) : ‖∑e∈S,G d e‖≤(n+2).divisors.card := by
    have hrow (e : ℕ) (he : e∈S) : ‖G d e‖≤(if e∣n+2 then (1:ℝ) else 0) := by
      by_cases hh : e∣n+2
      · rw [ite_eq_left hh]
        by_cases hC : C<d.lcm e
        · simp only [G,hh,hC,and_self,ite_true,norm_mul]
          exact (mul_le_mul (ha _ (Nat.pos_of_mem_divisors hd) hd') (hb _ he) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        · simp [G,hC]
      · simp [G,hh]
    apply ((norm_sum_le ..).trans (sum_le_sum hrow)).trans
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one];exact hcount
  have hrow (d : ℕ) (hd : d∈n.divisors) : ‖if d≤D then ∑e∈S,G d e else 0‖≤(n+2).divisors.card := by
    by_cases h : d≤D
    · rw [ite_eq_left h];exact hi d hd h
    · simp [h]
  exact ((norm_sum_le ..).trans (sum_le_sum hrow)).trans_eq (by rw [sum_const,nsmul_eq_mul])

noncomputable def chenMovingRow (K : ℕ) (ξ : ℂ) (f : ℕ→ℂ) (s : ℕ) : ℂ := ∑i : Fin K,ξ^i.val*f (s-i.val)

private theorem chen_longer_window_bound {K H s : ℕ} (hHK : H≤K) (ξ : ℂ) (hξ : ‖ξ‖=1) (f : ℕ→ℂ) (B : ℝ) (hf : ∀ n ≤ s,‖f n‖≤B) :
    ‖chenMovingRow H ξ f s-chenMovingRow K ξ f s‖≤((K-H:ℕ):ℝ)*B := by
  dsimp only [chenMovingRow]
  rw [norm_sub_rev,Fin.sum_univ_eq_sum_range (fun i=>ξ^i*f (s-i)) K,Fin.sum_univ_eq_sum_range (fun i=>ξ^i*f (s-i)) H,←sum_Ico_eq_sub _ hHK]
  apply (norm_sum_le ..).trans
  have hrow (i : ℕ) (_ : i∈Ico H K) : ‖ξ^i*f (s-i)‖≤B := by
    rw [norm_mul,norm_pow,hξ,one_pow,one_mul];exact hf _ (Nat.sub_le ..)
  exact (sum_le_sum hrow).trans_eq (by rw [sum_const,nsmul_eq_mul,Nat.card_Ico])

private theorem chen_sqrt_transfer_block {v X T : ℕ} (hv : 1≤v) (hlo : v^96≤X) (hhi : X<(v+1)^96) (hT : T≤2*v^96)
    (ξ : ℂ) (hξ : ‖ξ‖=1) (f : ℕ→ℂ) (w : ℝ) (hw : 0≤w) (K : ℝ)
    (hf : ∀n≤3*v^96,‖f n‖≤((v:ℝ)^(1/256:ℝ))^2)
    (hpow : (∑u : Fin (v^96),‖chenMovingRow (v^48) ξ f (T+u.val)‖^2)*w≤K)
    (hwmax : w≤(v:ℝ)^(1/3:ℝ)) :
    (∑u : Fin (v^96),‖chenMovingRow X.sqrt ξ f (T+u.val)‖^2)*w≤2*(K+((3^48:ℕ):ℝ)^2*(v:ℝ)^192) := by
  let t := (v:ℝ)^(1/256:ℝ)
  let B := ((3^48:ℕ):ℝ)*(v:ℝ)^47*t^2
  let F (u : Fin (v^96)) := chenMovingRow (v^48) ξ f (T+u.val)
  let G (u : Fin (v^96)) := F u-chenMovingRow X.sqrt ξ f (T+u.val)
  have hr : (1:ℝ)≤v := by exact_mod_cast hv
  have hr₀ := zero_lt_one.trans_le hr
  have hB : 0≤B := by dsimp only [B,t];positivity
  have hH : v^48≤X.sqrt := Nat.le_sqrt.mpr (by rw [show v^48*v^48=v^96 by ring];exact hlo)
  have hK : X.sqrt<(v+1)^48 := Nat.sqrt_lt.mpr (by rw [show (v+1)^48*(v+1)^48=(v+1)^96 by ring];exact hhi)
  have hgap : X.sqrt-v^48≤3^48*v^47 := by
    have hh : (v+1)^48≤v^48+3^48*v^47 := chen_succ_power_gap v hv 47
    omega
  have hn (u : Fin (v^96)) : T+u.val≤3*v^96 := by have := u.isLt;omega
  have hG (u : Fin (v^96)) : ‖G u‖≤B := (chen_longer_window_bound hH ξ hξ f (t^2) (fun n h=>hf n (h.trans (hn u)))).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hgap) (sq_nonneg _))
  have htail := sum_le_sum (s:=univ) (fun u _=>pow_le_pow_left₀ (norm_nonneg _) (hG u) 2)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow] at htail
  have hsmall : t^4*w≤(v:ℝ)^2 := by
    apply (mul_le_mul_of_nonneg_left hwmax (by dsimp only [t];positivity : 0≤t^4)).trans
    dsimp only [t]; rw [←Real.rpow_mul_natCast hr₀.le,←Real.rpow_add hr₀,←Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hr;norm_num
  have ht : (∑u,‖G u‖^2)*w≤((3^48:ℕ):ℝ)^2*(v:ℝ)^192 := calc
    _≤((v:ℝ)^96*B^2)*w := mul_le_mul_of_nonneg_right htail hw
    _=((3^48:ℕ):ℝ)^2*(v:ℝ)^190*(t^4*w) := by dsimp only [B];ring
    _≤((3^48:ℕ):ℝ)^2*(v:ℝ)^190*(v:ℝ)^2 := mul_le_mul_of_nonneg_left hsmall (by positivity)
    _=_ := by ring
  have hg := mul_le_mul_of_nonneg_right (chen_sum_sub_energy F G) hw
  have he (u : Fin (v^96)) : F u-G u=chenMovingRow X.sqrt ξ f (T+u.val) := by dsimp only [G];abel
  simp_rw [he] at hg
  exact hg.trans (by change 2*((∑u,‖F u‖^2)+∑u,‖G u‖^2)*w≤_;change (∑u,‖F u‖^2)*w≤K at hpow;linarith only [hpow,ht])

theorem chen_square_minor_all_integer_scales : ∀ᶠ X : ℕ in atTop,
    let v := Nat.nthRoot 96 X
    ∀ q : ℕ,∀ [NeZero q],∀ S : Finset ℕ,∀ a b : ℕ→ℂ,∀ θ : ℝ,∀ c : ℤ,
    (∀d,0<d → d≤v^38 → ‖a d‖≤1) → (∀e∈S,‖b e‖≤1) → S⊆Icc 1 (v^38) → (∀s∈S,Nat.Coprime 2 s) →
    v^4≤q → q≤v^44 → IsCoprime c (q:ℤ) → |θ-(c:ℝ)/q|≤1/(q:ℝ)^2 → 2*Real.pi*|θ-(c:ℝ)/q|≤1/(v:ℝ)^48 →
    (∑u : Fin X,‖∑i : Fin X.sqrt,((RealPhase.phase θ)⁻¹)^i.val*chenPrefixLong (v^38) (v^71) S a b (X+u.val-i.val)‖^2)*
      (X:ℝ)^(1/288:ℝ)≤8*(17000000+((3^48:ℕ):ℝ)^2)*(X:ℝ)^2 := by
  classical
  obtain ⟨V,hV⟩ := eventually_atTop.1 (chen_square_divisor_minor.and reciprocal_height)
  let D := max V (2*3^96)
  filter_upwards [eventually_ge_atTop (D^96)] with X hX₀
  intro v q _ S a b θ c ha hb hS hodd hq hq' hc hθ hξ
  let x := v^96
  let ξ := (RealPhase.phase θ)⁻¹
  let w := (v:ℝ)^(1/3:ℝ)
  let f := chenPrefixLong (v^38) (v^71) S a b
  let C := ((3^48:ℕ):ℝ)^2
  have hvD : D≤v := (Nat.le_nthRoot_iff (by decide : 96≠0)).mpr hX₀
  have hvV := (le_max_left V (2*3^96)).trans hvD
  have hvl := (le_max_right V (2*3^96)).trans hvD
  have hv : 4≤v := (by decide : 4≤2*3^96).trans hvl
  have hv₀ : 0<v := by omega
  have hv₁ : 1≤v := by omega
  have hr : (1:ℝ)≤v := by exact_mod_cast hv₁
  have hlo : v^96≤X := Nat.pow_nthRoot_le_iff.mpr (Or.inl (by decide))
  have hhi : X<(v+1)^96 := Nat.lt_pow_nthRoot_add_one (by decide : 96≠0) X
  have hX : x≤X := hlo
  have hX' : 2*X≤3*x := by
    have hh : (v+1)^96≤v^96+3^96*v^95 := chen_succ_power_gap v hv₁ 95
    have hmul := (Nat.mul_le_mul_right (v^95) hvl).trans_eq (show v*v^95=v^96 by ring)
    change 2*X≤3*v^96;omega
  have hcap (n : ℕ) (hn : n≤3*x+2) : n≤v^100 := by
    have hh : 5≤v^4 := (by decide : 5≤4^4).trans (Nat.pow_le_pow_left hv 4)
    have hy := (Nat.mul_le_mul_right x hh).trans_eq (show v^4*x=v^100 by dsimp only [x];ring)
    have hx : 1≤x := one_le_pow₀ hv₁
    omega
  have hf (n : ℕ) (hn : n≤3*x) : ‖f n‖≤((v:ℝ)^(1/256:ℝ))^2 := by
    have h₁ := ((hV v hvV).2 n (hcap n (by omega))).1
    have h₂ := ((hV v hvV).2 (n+2) (hcap (n+2) (by omega))).1
    exact (chen_prefix_height S a b ha hb).trans ((mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (by positivity)).trans_eq (sq _).symm)
  have hw : 0≤w := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hξ₀ : ‖ξ‖=1 := by simp only [ξ,norm_inv,RealPhase.norm_phase,inv_one]
  let F (s : ℕ) := ‖chenMovingRow X.sqrt ξ f s‖^2
  have hrow (T : ℕ) (h₁ : x≤T) (h₂ : T≤2*x) : (∑u : Fin x,F (T+u.val))*w≤2*(17000000+C)*(v:ℝ)^192 := by
    have hh := (hV v hvV).1 q T S a b θ c h₁ h₂ ha hb hS hodd hq hq' hc hθ hξ
    have ht := chen_sqrt_transfer_block hv₁ hlo hhi h₂ ξ hξ₀ f w hw (17000000*(v:ℝ)^192) hf hh le_rfl
    exact ht.trans_eq (by dsimp only [C];ring)
  have hfirst := hrow X hX (by omega)
  have hlast := hrow (X+(X-x)) (by omega) (by omega)
  have hcover := chen_two_center_blocks hX (by omega : X≤2*x) F (fun _=>sq_nonneg _)
  have hsum : (∑u : Fin X,F (X+u.val))*w≤4*(17000000+C)*(v:ℝ)^192 := by
    apply (mul_le_mul_of_nonneg_right hcover hw).trans;linarith only [hfirst,hlast]
  have hXR : (X:ℝ)≤2*(v:ℝ)^96 := by exact_mod_cast (show X≤2*v^96 by change X≤2*x;omega)
  have hconv : (X:ℝ)^(1/288:ℝ)≤2*w := by
    have h₂ : (2:ℝ)^(1/288:ℝ)≤2 := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1/288:ℝ)≤1)).trans_eq (Real.rpow_one _)
    have hp : ((v:ℝ)^96)^(1/288:ℝ)=w := by
      rw [←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg v)];dsimp only [w];norm_num
    apply (Real.rpow_le_rpow (Nat.cast_nonneg _) hXR (by norm_num : (0:ℝ)≤1/288)).trans
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (by positivity),hp];exact mul_le_mul_of_nonneg_right h₂ hw
  have hxpow : (v:ℝ)^192≤(X:ℝ)^2 := calc
    _=((v:ℝ)^96)^2 := by ring
    _≤_ := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hlo) 2
  change (∑u : Fin X,F (X+u.val))*(X:ℝ)^(1/288:ℝ)≤8*(17000000+C)*(X:ℝ)^2
  calc _ ≤ (∑u : Fin X,F (X+u.val))*(2*w) := mul_le_mul_of_nonneg_left hconv (sum_nonneg (fun _ _=>sq_nonneg _))
       _ = 2*((∑u : Fin X,F (X+u.val))*w) := by ring
       _ ≤ 2*(4*(17000000+C)*(v:ℝ)^192) := mul_le_mul_of_nonneg_left hsum (by norm_num)
       _ ≤ 8*(17000000+C)*(X:ℝ)^2 := by
         rw [show 2*(4*(17000000+C)*(v:ℝ)^192)=8*(17000000+C)*(v:ℝ)^192 by ring]
         exact mul_le_mul_of_nonneg_left hxpow (by dsimp only [C];positivity)



noncomputable def chenOddSecondCoeff (N e : ℕ) : ℝ :=
  if Nat.Coprime 2 e then chenExactSecondCoeff N e else 0

theorem chen_odd_divisor_physical {N n : ℕ} (hn : 2<n) :
    chenDivisorProduct (chenExactPrimeCoeff N) (chenOddSecondCoeff N) n=chenExactProduct N n := by
  rw [chenDivisorProduct]
  dsimp only [chenExactPrimeCoeff]
  rw [←sum_div,chen_mobius_inverse_sum]
  by_cases hp : n.Prime
  · have hodd := Nat.coprime_two_left.mpr ((hp.odd_of_ne_two (by omega)).add_even (by decide : Even 2))
    have he (d : ℕ) (hd : d∈(n+2).divisors) : chenOddSecondCoeff N d=chenMobiusInverse chenExactSecond d/(Real.log N)^2 :=
      ite_eq_left (hodd.coprime_dvd_right (Nat.dvd_of_mem_divisors hd))
    rw [sum_congr rfl he,←sum_div,chen_mobius_inverse_sum,chenExactProduct];ring
  · simp [chenExactProduct,chenExactPrime,hp]

noncomputable def chenOuterDivisorSum (D E M : ℕ) (a b : ℕ→ℂ) (n : ℕ) : ℂ :=
  ∑d∈n.divisors,∑e∈(n+2).divisors,if M<d.lcm e ∧ (D<d ∨ E<e) then a d*b e else 0

private theorem chen_divisor_sector_partition {n : ℕ} (hn : 0<n) (D E M : ℕ) (a b : ℕ→ℂ) :
    (∑d∈n.divisors,a d)*(∑e∈(n+2).divisors,b e)=
      periodSum M a b n+chenPrefixLong D M (Icc 1 E) a b n+chenOuterDivisorSum D E M a b n := by
  classical
  rw [small_period_exact _ _ hn,sum_filter,divisorPairs,sum_product,chenPrefixLong,chenOuterDivisorSum,sum_mul,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl;intro d hd
  rw [mul_sum]
  have hsum : (∑e∈Icc 1 E,if e∣n+2 ∧ M<d.lcm e then a d*b e else 0)=
      ∑e∈(n+2).divisors,if e∈Icc 1 E then (if M<d.lcm e then a d*b e else 0) else 0 := by
    rw [chen_select_divisors (by omega : 0<n+2)]
    apply sum_congr rfl;intro e he
    by_cases h₁ : e∣n+2 <;> by_cases h₂ : M<d.lcm e <;> simp [h₁,h₂]
  rw [hsum]
  by_cases hD : d≤D
  · rw [ite_eq_left hD,←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl;intro e he
    have he₀ := Nat.pos_of_mem_divisors he
    by_cases hM : d.lcm e≤M <;> by_cases hE : e≤E <;>
      simp [mem_Icc,he₀,he₀.ne',hM,hE,hD,not_lt.mpr,lt_of_not_ge]
  · rw [ite_eq_right hD,add_zero,←sum_add_distrib]
    apply sum_congr rfl;intro e he
    by_cases hM : d.lcm e≤M
    · simp [hM,not_lt.mpr hM]
    · simp [hM,lt_of_not_ge hM,lt_of_not_ge hD]

noncomputable def chenOddPrefixSet (E : ℕ) := (Icc 1 E).filter (fun e=>Nat.Coprime 2 e)

private theorem chen_original_square_contrast {n : ℕ} (hn : 2<n) (D E M N : ℕ) :
    (chenExactProduct N n:ℂ)-periodSum M (fun d=>(chenExactPrimeCoeff N d:ℂ)) (fun e=>(chenOddSecondCoeff N e:ℂ)) n-
      chenOuterDivisorSum D E M (fun d=>(chenExactPrimeCoeff N d:ℂ)) (fun e=>(chenOddSecondCoeff N e:ℂ)) n=
    chenPrefixLong D M (chenOddPrefixSet E) (fun d=>(chenExactPrimeCoeff N d:ℂ)) (fun e=>(chenExactSecondCoeff N e:ℂ)) n := by
  classical
  rw [←chen_odd_divisor_physical hn,chenDivisorProduct]
  push_cast
  rw [chen_divisor_sector_partition (by omega : 0<n) D E M]
  have hbox : chenPrefixLong D M (Icc 1 E) (fun d=>(chenExactPrimeCoeff N d:ℂ)) (fun e=>(chenOddSecondCoeff N e:ℂ)) n=
      chenPrefixLong D M (chenOddPrefixSet E) (fun d=>(chenExactPrimeCoeff N d:ℂ)) (fun e=>(chenExactSecondCoeff N e:ℂ)) n := by
    dsimp only [chenPrefixLong,chenOddPrefixSet]
    apply sum_congr rfl;intro d hd
    split
    · rw [sum_filter];apply sum_congr rfl;intro e he
      by_cases h : Odd e <;> simp [chenOddSecondCoeff,Nat.coprime_two_left,h]
    · rfl
  rw [hbox];ring

theorem chen_true_outer_remainder_at_integer_scale : ∀ᶠ X : ℕ in atTop,
    let v := Nat.nthRoot 96 X
    ∀ q N : ℕ,∀ [NeZero q],∀ θ : ℝ,∀ c : ℤ,v^71≤N → 2≤N →
    v^4≤q → q≤v^44 → IsCoprime c (q:ℤ) → |θ-(c:ℝ)/q|≤1/(q:ℝ)^2 → 2*Real.pi*|θ-(c:ℝ)/q|≤1/(v:ℝ)^48 →
    let a (d : ℕ) : ℂ := chenExactPrimeCoeff N d
    let b (e : ℕ) : ℂ := chenOddSecondCoeff N e
    (∑u : Fin X,‖∑i : Fin X.sqrt,let n := X+u.val-i.val
      ((RealPhase.phase θ)⁻¹)^i.val*((chenExactProduct N n:ℂ)-periodSum (v^71) a b n-chenOuterDivisorSum (v^38) (v^38) (v^71) a b n)‖^2)*
      (X:ℝ)^(1/288:ℝ)≤8*(17000000+((3^48:ℕ):ℝ)^2)*(X:ℝ)^2 := by
  filter_upwards [chen_square_minor_all_integer_scales,eventually_ge_atTop (16^96:ℕ)] with X h hX
  intro v q N _ θ c hN hN' hq hq' hc hθ hξ a b
  let S := chenOddPrefixSet (v^38)
  have hv : 16≤v := (Nat.le_nthRoot_iff (by decide : 96≠0)).mpr hX
  have hv₀ : 0<v := by omega
  have hlarge : 10≤X := (by decide : 10≤16^96).trans hX
  have hroot : X.sqrt≤X-3 := by
    by_contra! hh
    have hx := Nat.sqrt_le X
    have hmul := Nat.mul_le_mul hh.le hh.le
    have h₁ : 2≤X-3 := by omega
    have hk := Nat.mul_le_mul_left (X-3) h₁
    nlinarith only [hx,hmul,hk,show X-3+3=X by omega,hlarge]
  have hS : S⊆Icc 1 (v^38) := filter_subset ..
  have he (u : Fin X) (i : Fin X.sqrt) := chen_original_square_contrast (by have := i.isLt;omega : 2<X+u.val-i.val)
    (v^38) (v^38) (v^71) N
  let b' (e : ℕ) : ℂ := chenExactSecondCoeff N e
  have hr (u : Fin X) (i : Fin X.sqrt) :
      (chenExactProduct N (X+u.val-i.val):ℂ)-periodSum (v^71) a b (X+u.val-i.val)-
        chenOuterDivisorSum (v^38) (v^38) (v^71) a b (X+u.val-i.val)=chenPrefixLong (v^38) (v^71) S a b' (X+u.val-i.val) := he u i
  dsimp only
  simp_rw [hr]
  apply h q S a b' θ c _ _ hS (fun e he=>(mem_filter.mp he).2) hq hq' hc hθ hξ
  · intro d hd hd'
    simpa only [a,Complex.norm_real,Real.norm_eq_abs] using (chen_exact_coeff_height hN' hd
      (hd'.trans ((Nat.pow_le_pow_right hv₀ (by decide : 38≤71)).trans hN))).1
  · intro e he
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (hS he)
    simpa only [b',Complex.norm_real,Real.norm_eq_abs] using (chen_exact_coeff_height hN' h₁
      (h₂.trans ((Nat.pow_le_pow_right hv₀ (by decide : 38≤71)).trans hN))).2



/-- The rational arcs left by the power-saving estimates at scale `v^96`. -/
def chenPowerMajorArc (v : ℕ) (θ : ℝ) : Prop :=
  ∃ r : ℚ,r.den<16*v^4 ∧ |θ-(r:ℝ)|≤1/((r.den:ℝ)*((v:ℝ)^44+1))

private theorem chen_complete_minor_approx {v : ℕ} (hv : 1≤v) (θ : ℝ) (hm : ¬chenPowerMajorArc v θ) :
    ∃ r : ℚ,16*v^4≤r.den ∧ r.den≤v^44 ∧ |θ-(r:ℝ)|≤1/(r.den:ℝ)^2 ∧
      2*Real.pi*|θ-(r:ℝ)|≤1/(2*(v:ℝ)^48) := by
  obtain ⟨r,hh,hd⟩ := Real.exists_rat_abs_sub_le_and_den_le θ (pow_pos hv 44)
  have h : |θ-(r:ℝ)|≤1/((r.den:ℝ)*((v:ℝ)^44+1)) := by simpa only [Nat.cast_pow,mul_comm (r.den:ℝ)] using hh
  have hlarge : 16*v^4≤r.den := by by_contra! hsmall;exact hm ⟨r,hsmall,h⟩
  have hd₀ : (0:ℝ)<r.den := by exact_mod_cast r.den_pos
  have hv₀ : (0:ℝ)<v := by exact_mod_cast hv
  have hd' : (r.den:ℝ)≤(v:ℝ)^44 := by exact_mod_cast hd
  have hl : 16*(v:ℝ)^4≤r.den := by exact_mod_cast hlarge
  refine ⟨r,hlarge,hd,h.trans (one_div_le_one_div_of_le (by positivity) ?_),?_⟩
  · rw [sq];exact mul_le_mul_of_nonneg_left (by linarith only [hd'] : (r.den:ℝ)≤(v:ℝ)^44+1) hd₀.le
  · apply (mul_le_mul_of_nonneg_left h (by positivity : 0≤2*Real.pi)).trans
    rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have hlow := mul_le_mul_of_nonneg_right hl (pow_nonneg hv₀.le 44)
    have hπ := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (pow_nonneg hv₀.le 48)
    nlinarith only [hlow,hπ,hd₀.le]

private theorem chen_real_low_integer {v X : ℕ} (hv : 2*3^48≤v) (hlo : v^96≤X) (hhi : X<(v+1)^96)
    (hper : ∀ q A H M : ℕ,∀ [NeZero q],∀ χ : (ZMod q)ˣ,∀ ξ : ℂ,‖ξ‖=1 →
      ‖ξ-ZMod.stdAddChar (-(χ:ZMod q))‖≤1/((v+1:ℕ):ℝ)^48 → (v+1)^4≤q → q≤(v+1)^44 →
      0<M → M≤(v+1)^71 → H≤A+1 → (v+1)^48≤2*H → H≤(v+1)^48 →
      ∀ a c : ℕ→ℂ,(∀ p∈periodPairs M,‖a p.1*c p.2‖≤4) →
      (∑u : Fin ((v+1)^96),‖∑i : Fin H,ξ^i.val*periodSum M a c (A+u.val-i.val)‖^2)≤5000000*((v+1:ℕ):ℝ)^191)
    (N : ℕ) (hN : v^71≤N) (hN' : 2≤N) (θ : ℝ) (r : ℚ) (hlr : 16*v^4≤r.den) (hur : r.den≤v^44)
    (hθ : 2*Real.pi*|θ-(r:ℝ)|≤1/(2*(v:ℝ)^48)) :
    let a (d : ℕ) : ℂ := chenExactPrimeCoeff N d
    let b (e : ℕ) : ℂ := chenOddSecondCoeff N e
    (∑u : Fin X,‖∑i : Fin X.sqrt,((RealPhase.phase θ)⁻¹)^i.val*periodSum (v^71) a b (X+u.val-i.val)‖^2)*
      (X:ℝ)^(1/288:ℝ)≤(5000000*(2:ℝ)^192)*(X:ℝ)^2 := by
  classical
  intro a b
  have hv₁ : 1≤v := (by decide : 1≤2*3^48).trans hv
  have hv₀ : (0:ℝ)<v := by exact_mod_cast hv₁
  have hr : (1:ℝ)≤v := by exact_mod_cast hv₁
  letI : NeZero r.den := ⟨r.den_pos.ne'⟩
  obtain ⟨χ,hχ⟩ := chen_minor_arc_unit r.isCoprime_num_den θ
  rw [←Rat.cast_def] at hχ
  let ξ := (RealPhase.phase θ)⁻¹
  have hphase : ‖ξ‖=1 := by simp [ξ,RealPhase.norm_phase]
  have hu : v+1≤2*v := by omega
  have hl : (v+1)^4≤r.den := (Nat.pow_le_pow_left hu 4).trans ((show (2*v)^4=16*v^4 by ring).le.trans hlr)
  have hh : (v+1)^48≤2*v^48 := by
    have h := chen_succ_power_gap v hv₁ 47
    change (v+1)^48≤v^48+3^48*v^47 at h
    have hs : 3^48≤v := by omega
    have he := (Nat.mul_le_mul_right (v^47) hs).trans_eq (show v*v^47=v^48 by ring)
    omega
  have hξ : ‖ξ-ZMod.stdAddChar (-(χ:ZMod r.den))‖≤1/((v+1:ℕ):ℝ)^48 :=
    hχ.trans (hθ.trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hh)))
  have hH : v^48≤X.sqrt := Nat.le_sqrt.mpr (by rw [show v^48*v^48=v^96 by ring];exact hlo)
  have hH' : X.sqrt<(v+1)^48 := Nat.sqrt_lt.mpr (by rw [show (v+1)^48*(v+1)^48=(v+1)^96 by ring];exact hhi)
  have hA : X.sqrt≤X+1 := (Nat.sqrt_le_self _).trans (Nat.le_succ _)
  have hw (p : ℕ×ℕ) (hp : p∈periodPairs (v^71)) : ‖a p.1*b p.2‖≤4 := by
    obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hp).1
    have ha := (chen_exact_coeff_height hN' (mem_Icc.mp h₁).1 ((mem_Icc.mp h₁).2.trans hN)).1
    have hb := (chen_exact_coeff_height hN' (mem_Icc.mp h₂).1 ((mem_Icc.mp h₂).2.trans hN)).2
    dsimp only [a,b,chenOddSecondCoeff]
    split
    · rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
      exact (mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans (by norm_num)
    · simp
  have he := hper r.den X X.sqrt (v^71) χ ξ hphase hξ hl (hur.trans (Nat.pow_le_pow_left (Nat.le_succ _) _))
    (pow_pos hv₁ _) (Nat.pow_le_pow_left (Nat.le_succ _) _) hA (by omega) hH'.le a b hw
  let F (u : ℕ) := ‖∑i : Fin X.sqrt,ξ^i.val*periodSum (v^71) a b (X+u-i.val)‖^2
  have hsmall : (∑u : Fin X,F u.val)≤∑u : Fin ((v+1)^96),F u.val := by
    rw [Fin.sum_univ_eq_sum_range F X,Fin.sum_univ_eq_sum_range F ((v+1)^96)]
    exact sum_le_sum_of_subset_of_nonneg (range_mono hhi.le) (fun u _ _=>sq_nonneg _)
  have hxr : (X:ℝ)≤((v+1:ℕ):ℝ)^96 := by exact_mod_cast hhi.le
  have hwgt : (X:ℝ)^(1/288:ℝ)≤((v+1:ℕ):ℝ) := by
    apply (Real.rpow_le_rpow (Nat.cast_nonneg _) hxr (by norm_num : (0:ℝ)≤1/288)).trans
    rw [←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg _)]
    apply (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos v : (1:ℝ)≤((v+1:ℕ):ℝ)) (by norm_num : (96:ℝ)*(1/288)≤1)).trans_eq (Real.rpow_one _)
  have hu' : ((v+1:ℕ):ℝ)≤2*(v:ℝ) := by exact_mod_cast hu
  have hxpow : (v:ℝ)^192≤(X:ℝ)^2 := (show (v:ℝ)^192=((v:ℝ)^96)^2 by ring).le.trans (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hlo) 2)
  change (∑u : Fin X,F u.val)*(X:ℝ)^(1/288:ℝ)≤_
  apply (mul_le_mul (hsmall.trans he) hwgt (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)).trans
  calc _=5000000*((v+1:ℕ):ℝ)^192 := by ring
       _≤5000000*(2*(v:ℝ))^192 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hu' 192) (by norm_num)
       _=(5000000*(2:ℝ)^192)*(v:ℝ)^192 := by ring
       _≤_ := mul_le_mul_of_nonneg_left hxpow (by positivity)

theorem chen_true_outer_all_minor_arcs : ∀ᶠ X : ℕ in atTop,
    let v := Nat.nthRoot 96 X
    ∀ N : ℕ,v^71≤N → 2≤N → ∀ θ : ℝ,¬chenPowerMajorArc v θ →
    let a (d : ℕ) : ℂ := chenExactPrimeCoeff N d
    let b (e : ℕ) : ℂ := chenOddSecondCoeff N e
    (∑u : Fin X,‖∑i : Fin X.sqrt,let n := X+u.val-i.val
      ((RealPhase.phase θ)⁻¹)^i.val*((chenExactProduct N n:ℂ)-chenOuterDivisorSum (v^38) (v^38) (v^71) a b n)‖^2)*
      (X:ℝ)^(1/288:ℝ)≤2*(8*(17000000+((3^48:ℕ):ℝ)^2)+5000000*(2:ℝ)^192)*(X:ℝ)^2 := by
  obtain ⟨V,hV⟩ := eventually_atTop.1 chen_joint_complete_minor
  filter_upwards [chen_true_outer_remainder_at_integer_scale,eventually_ge_atTop ((max V (2*3^48))^96)] with X hx hl
  intro v N hN hN' θ hm a b
  have hv' : max V (2*3^48)≤v := (Nat.le_nthRoot_iff (by decide : 96≠0)).mpr hl
  have hv := (le_max_right ..).trans hv'
  have hv₁ : 1≤v := (by decide : 1≤2*3^48).trans hv
  have hv₀ : (0:ℝ)<v := by exact_mod_cast hv₁
  obtain ⟨r,hq,hq',hθ,hθ'⟩ := chen_complete_minor_approx hv₁ θ hm
  letI : NeZero r.den := ⟨r.den_pos.ne'⟩
  have hlo : v^96≤X := Nat.pow_nthRoot_le_iff.mpr (Or.inl (by decide))
  have hhi : X<(v+1)^96 := Nat.lt_pow_nthRoot_add_one (by decide : 96≠0) X
  have hl := chen_real_low_integer hv hlo hhi (hV (v+1) (((le_max_left ..).trans hv').trans (Nat.le_succ _))) N hN hN' θ r hq hq' hθ'
  have hξ : 2*Real.pi*|θ-(r:ℝ)|≤1/(v:ℝ)^48 := hθ'.trans (one_div_le_one_div_of_le (by positivity) (by linarith only [pow_nonneg hv₀.le 48]))
  rw [Rat.cast_def] at hθ hξ
  have hb := hx r.den N θ r.num hN hN' (show v^4≤r.den by omega) hq' r.isCoprime_num_den hθ hξ
  let ξ := (RealPhase.phase θ)⁻¹
  let f (n : ℕ) := (chenExactProduct N n:ℂ)-chenOuterDivisorSum (v^38) (v^38) (v^71) a b n
  let P := periodSum (v^71) a b
  let R (u : Fin X) := ∑i : Fin X.sqrt,ξ^i.val*(f (X+u.val-i.val)-P (X+u.val-i.val))
  let L (u : Fin X) := ∑i : Fin X.sqrt,ξ^i.val*P (X+u.val-i.val)
  have hrow (u : Fin X) : R u-(-L u)=∑i : Fin X.sqrt,ξ^i.val*f (X+u.val-i.val) := by
    dsimp only [R,L];simp only [mul_sub,sum_sub_distrib];abel
  have he := chen_sum_sub_energy R (fun u=> -L u)
  simp_rw [hrow,norm_neg] at he
  have hR : (∑u,‖R u‖^2)*(X:ℝ)^(1/288:ℝ)≤8*(17000000+((3^48:ℕ):ℝ)^2)*(X:ℝ)^2 := by
    have hsub (n : ℕ) : f n-P n=(chenExactProduct N n:ℂ)-periodSum (v^71) a b n-chenOuterDivisorSum (v^38) (v^38) (v^71) a b n := by
      dsimp only [f,P];abel
    dsimp only [R];simp_rw [hsub];exact hb
  change (∑u : Fin X,‖∑i : Fin X.sqrt,ξ^i.val*f (X+u.val-i.val)‖^2)*(X:ℝ)^(1/288:ℝ)≤_
  apply (mul_le_mul_of_nonneg_right he (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans
  change (∑u,‖L u‖^2)*(X:ℝ)^(1/288:ℝ)≤_ at hl
  linarith only [hl,hR]

open private circleSegment shortTwist grid_phase freqPart targetConvolution freqPart_add_compl mem_roughChenPrimes from Conjectures.Goldbach.ChenShortTargetWindow

noncomputable def chenRawOuter (v N n : ℕ) : ℂ :=
  chenOuterDivisorSum (v^38) (v^38) (v^71) (fun d=>(chenExactPrimeCoeff N d:ℂ)) (fun e=>(chenOddSecondCoeff N e:ℂ)) n

noncomputable def chenOuterResidual (v N n : ℕ) : ℂ := (chenExactProduct N n:ℂ)-chenRawOuter v N n

noncomputable def chenOuterEnergyConstant : ℝ :=
  2*(8*(17000000+((3^48:ℕ):ℝ)^2)+5000000*(2:ℝ)^192)+8

private theorem chen_outer_residual_height {x N n : ℕ} (hx : 4≤x) (hN : 2*x+2≤N) (hn : n∈Ico x (2*x))
    (T : ℝ) (hT : 0≤T) (hτ : ∀d,d≤2*x+2 → (d.divisors.card:ℝ)≤T) (v : ℕ) :
    ‖chenOuterResidual v N n‖≤2*T^2 := by
  have hn' := mem_Ico.mp hn
  have hN' : 2≤N := by omega
  let a (d : ℕ) : ℂ := chenExactPrimeCoeff N d
  let b (e : ℕ) : ℂ := chenOddSecondCoeff N e
  have ha (d : ℕ) (hd : d∈n.divisors) : ‖a d‖≤1 := by
    simpa only [a,Complex.norm_real,Real.norm_eq_abs] using (chen_exact_coeff_height hN' (Nat.pos_of_mem_divisors hd) ((Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.dvd_of_mem_divisors hd)).trans (by omega : n≤N))).1
  have hb (e : ℕ) (he : e∈(n+2).divisors) : ‖b e‖≤1 := by
    dsimp only [b,chenOddSecondCoeff];split
    · simpa only [Complex.norm_real,Real.norm_eq_abs] using (chen_exact_coeff_height hN' (Nat.pos_of_mem_divisors he) ((Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp he).2) (Nat.dvd_of_mem_divisors he)).trans (by omega : n+2≤N))).2
    · simp
  have hdh := hτ n (by omega)
  have heh := hτ (n+2) (by omega)
  have hhA : ‖∑d∈n.divisors,a d‖≤T := ((norm_sum_le ..).trans (sum_le_sum ha)).trans (by simpa using hdh)
  have hhB : ‖∑e∈(n+2).divisors,b e‖≤T := ((norm_sum_le ..).trans (sum_le_sum hb)).trans (by simpa using heh)
  have hprod : ‖(chenExactProduct N n:ℂ)‖≤T^2 := by
    rw [←chen_odd_divisor_physical (by omega : 2<n),chenDivisorProduct]
    push_cast
    change ‖(∑d∈n.divisors,a d)*(∑e∈(n+2).divisors,b e)‖≤T^2
    rw [norm_mul];exact (mul_le_mul hhA hhB (norm_nonneg _) hT).trans_eq (sq _).symm
  have hR (d : ℕ) (hd : d∈n.divisors) (e : ℕ) (he : e∈(n+2).divisors) :
      ‖if v^71<d.lcm e ∧ (v^38<d ∨ v^38<e) then a d*b e else 0‖≤1 := by
    split
    · rw [norm_mul];exact mul_le_one₀ (ha d hd) (norm_nonneg _) (hb e he)
    · simp
  have hrow (d : ℕ) (hd : d∈n.divisors) :
      ‖∑e∈(n+2).divisors,if v^71<d.lcm e ∧ (v^38<d ∨ v^38<e) then a d*b e else 0‖≤T :=
    ((norm_sum_le ..).trans (sum_le_sum (hR d hd))).trans (by simpa using heh)
  have houter : ‖chenRawOuter v N n‖≤T^2 := by
    change ‖∑d∈n.divisors,∑e∈(n+2).divisors,if v^71<d.lcm e ∧ (v^38<d ∨ v^38<e) then a d*b e else 0‖≤T^2
    apply ((norm_sum_le ..).trans (sum_le_sum hrow)).trans
    rw [sum_const,nsmul_eq_mul];exact (mul_le_mul_of_nonneg_right hdh hT).trans_eq (sq _).symm
  exact (norm_sub_le ..).trans (by linarith only [hprod,houter])

/-- The two endpoints of the physical dyadic support cost at most twice the length of a short window. -/
theorem chen_outer_cyclic_twists : ∀ᶠ x : ℕ in atTop,
    let v := Nat.nthRoot 96 x
    ∀J N : ℕ,∀ [NeZero J],2*x≤J → 2*x+2≤N → ∀ω : ZMod J,¬chenPowerMajorArc v (((-ω).val:ℝ)/J) →
    (∑u : ZMod J,‖shortTwist x.sqrt ω (circleSegment x x (chenOuterResidual v N)) u‖^2)*(x:ℝ)^(1/288:ℝ)≤
      chenOuterEnergyConstant*(x:ℝ)^2 := by
  filter_upwards [chen_true_outer_all_minor_arcs,reciprocal_height,eventually_ge_atTop (16:ℕ)] with x hmean hp hx
  intro v J N _ hJ hN ω hm
  let H := x.sqrt
  let T := (x:ℝ)^(1/256:ℝ)
  let W := 2*T^2
  let w := (x:ℝ)^(1/288:ℝ)
  let K : ℝ := 2*(8*(17000000+((3^48:ℕ):ℝ)^2)+5000000*(2:ℝ)^192)
  have hx₁ : 1≤x := by omega
  have hx₀ : (0:ℝ)<x := by exact_mod_cast hx₁
  have hr : (1:ℝ)≤x := by exact_mod_cast hx₁
  have hw : 0≤w := Real.rpow_nonneg hx₀.le _
  have hroot : 0<H := Nat.sqrt_pos.mpr hx₁
  have hH : H≤x := Nat.sqrt_le_self _
  have hlo : v^96≤x := Nat.pow_nthRoot_le_iff.mpr (Or.inl (by decide))
  have hv : 0<v := (Nat.le_nthRoot_iff (by decide : 96≠0)).mpr (by simpa using hx₁)
  have hcut : v^71≤N := ((Nat.pow_le_pow_right hv (by decide : 71≤96)).trans hlo).trans (by omega)
  have hτ (d : ℕ) (hd : d≤2*x+2) : (d.divisors.card:ℝ)≤T := by
    have h4 := (Nat.mul_le_mul_right x (show 4≤x by omega)).trans_eq (show x*x=x^2 by ring)
    exact (hp d (hd.trans ((by omega : 2*x+2≤x^2).trans (Nat.pow_le_pow_right hx₁ (by decide))))).1
  have hs := chen_segment_circle_energy x x H hroot hH (by omega : x+x≤J) (chenOuterResidual v N) ω W (by dsimp [W];positivity)
    (fun n hn=>chen_outer_residual_height (by omega : 4≤x) hN (by simpa [two_mul] using hn) T (Real.rpow_nonneg hx₀.le _) hτ v)
  have he := hmean N hcut (by omega) (((-ω).val:ℝ)/J) hm
  have heq : (RealPhase.phase (((-ω).val:ℝ)/J))⁻¹=ZMod.stdAddChar ω := by rw [←grid_phase,AddChar.map_neg_eq_inv,inv_inv]
  rw [heq] at he
  let F := ∑u : Fin x,‖∑i : Fin H,(ZMod.stdAddChar ω)^i.val*chenOuterResidual v N (x+u.val-i.val)‖^2
  change F*w≤K*(x:ℝ)^2 at he
  have hHsq : (H:ℝ)^2≤x := by exact_mod_cast (show H^2≤x by simpa only [sq] using Nat.sqrt_le x)
  have hHsqrt : (H:ℝ)≤Real.sqrt x := (Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr hHsq
  have hTw : T^4*w≤Real.sqrt x := by
    dsimp only [T,w];rw [←Real.rpow_mul_natCast hx₀.le,←Real.rpow_add hx₀,Real.sqrt_eq_rpow]
    apply Real.rpow_le_rpow_of_exponent_le hr;norm_num
  have hed : 2*(H:ℝ)*((H:ℝ)*W)^2*w≤8*(x:ℝ)^2 := calc
    _=8*(H:ℝ)^2*((H:ℝ)*(T^4*w)) := by dsimp only [W];ring
    _≤8*(x:ℝ)*(Real.sqrt x*Real.sqrt x) := by gcongr
    _=_ := by rw [Real.mul_self_sqrt hx₀.le];ring
  apply (mul_le_mul_of_nonneg_right hs hw).trans
  change (F+2*(H:ℝ)*((H:ℝ)*W)^2)*w≤(K+8)*(x:ℝ)^2
  linarith only [he,hed]

/-- The discarded bins contain every Fourier mode whose bin meets a rational major arc. -/
noncomputable def chenPaddedMinorModes (v J B : ℕ) [NeZero J] : Finset (ZMod J) :=
  univ.filter fun k=>∀e∈range B,¬chenPowerMajorArc v (((-(k-(B:ZMod J)+(e:ZMod J))).val:ℝ)/J)

theorem chen_padded_major_witness {v J B : ℕ} [NeZero J] {k : ZMod J} (hk : k∉chenPaddedMinorModes v J B) :
    ∃ e<B,∃r : ℚ,r.den<16*v^4 ∧ |((-(k-(B:ZMod J)+(e:ZMod J))).val:ℝ)/J-(r:ℝ)|≤1/((r.den:ℝ)*((v:ℝ)^44+1)) := by
  classical
  simp only [chenPaddedMinorModes,mem_filter,mem_univ,true_and,mem_range,not_forall,not_not] at hk
  obtain ⟨e,he,r,hr,hh⟩ := hk
  exact ⟨e,he,r,hr,hh⟩

noncomputable def chenDyadicPartner (x J : ℕ) [NeZero J] (p : ZMod J) : ℂ := if p.val∈roughChenPrimes x then 1 else 0

noncomputable def chenPaidMinorTarget (x J N B : ℕ) [NeZero J] (n : ℕ) : ℂ :=
  let v := Nat.nthRoot 96 x
  targetConvolution (freqPart (chenPaddedMinorModes v J B) (circleSegment x x (chenOuterResidual v N))) (chenDyadicPartner x J) (n:ZMod J)

theorem chen_outer_minor_target_energy : ∀ᶠ x : ℕ in atTop,∀J Y B N : ℕ,∀ [NeZero J],
    0<B → 16*x.sqrt*B≤J → J≤128*x.sqrt*B → Y+x.sqrt<J → 2*x≤J → 2*x+2≤N →
    (x.sqrt:ℝ)*(∑n∈Icc Y (Y+x.sqrt),‖chenPaidMinorTarget x J N B n‖^2)*(x:ℝ)^(1/288:ℝ)≤
      2048*(J:ℝ)*chenOuterEnergyConstant*(x:ℝ)^2 := by
  filter_upwards [chen_outer_cyclic_twists,eventually_ge_atTop (16:ℕ)] with x hcycle hx
  intro J Y B N _ hB hwidth hupper hY hJ hN
  let v := Nat.nthRoot 96 x
  let H := x.sqrt
  let S := chenPaddedMinorModes v J B
  let D := univ.filter (fun ω : ZMod J=>chenPowerMajorArc v (((-ω).val:ℝ)/J))
  let w := (x:ℝ)^(1/288:ℝ)
  let A := chenOuterEnergyConstant*(x:ℝ)^2
  let T := A/(w*(H:ℝ)^2)
  let f := circleSegment (J:=J) x x (chenOuterResidual v N)
  let g := chenDyadicPartner x J
  have hH : 0<H := Nat.sqrt_pos.mpr (by omega)
  have hr : (0:ℝ)<H := by exact_mod_cast hH
  have hw : 0<w := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<x by omega)) _
  have hT : 0≤T := by dsimp [T,A,chenOuterEnergyConstant];positivity
  have hmean (ω : ZMod J) (hω : ω∉D) : (∑u,‖shortTwist H ω f u‖^2)≤T*(H:ℝ)^2 := by
    have hm : ¬chenPowerMajorArc v (((-ω).val:ℝ)/J) := by simpa [D] using hω
    have he := hcycle J N hJ hN ω hm
    apply le_of_mul_le_mul_right (a:=w) _ hw
    change (∑u,‖shortTwist H ω f u‖^2)*w≤_
    exact he.trans_eq (by dsimp [T,A];field_simp [hw.ne',hr.ne'])
  have hsep (k : ZMod J) (hk : k∈S) (e : ℕ) (he : e∈range B) : k-(B:ZMod J)+(e:ZMod J)∉D := by
    have hh := (mem_filter.mp hk).2 e he
    simpa [D] using hh
  have he := chen_minor_window_from_twisted_means hH hB hwidth hupper hY f g S D T hT hsep hmean
  have hg : (∑u : ZMod J,‖g u‖^2)≤(J:ℝ) := by
    have h (u : ZMod J) (_ : u∈univ) : ‖g u‖^2≤1 := by dsimp only [g,chenDyadicPartner];split <;> norm_num
    simpa [ZMod.card] using (sum_le_sum h)
  have hbound := he.trans (mul_le_mul_of_nonneg_left hg (by positivity : 0≤2048*(H:ℝ)*T))
  apply ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbound hr.le) hw.le).trans_eq ?_)
  dsimp only [T,A];field_simp [hr.ne',hw.ne']

noncomputable def chenTargetMinorError (x N n : ℕ) : ℂ := chenPaidMinorTarget x (36*x+6) N x.sqrt n

noncomputable def chenTargetMinorConstant : ℝ := 262144*chenOuterEnergyConstant

private theorem chen_outer_target_energy_fixed : ∀ᶠ x : ℕ in atTop,∀ Y N : ℕ,Y+x.sqrt<36*x+6 → 2*x+2≤N →
    (∑n∈Icc Y (Y+x.sqrt),‖chenTargetMinorError x N n‖^2)*(x:ℝ)^(1/288:ℝ)≤chenTargetMinorConstant*x.sqrt*(x:ℝ)^2 := by
  filter_upwards [chen_outer_minor_target_energy,eventually_ge_atTop (16:ℕ)] with x h hx
  intro Y N hY hN
  let H := x.sqrt
  have hHₙ : 4≤H := Nat.le_sqrt.mpr (by omega)
  have hHsq : H*H≤x := Nat.sqrt_le _
  have hHlt : x<(H+1)*(H+1) := by simpa only [sq] using Nat.lt_succ_sqrt' x
  have hwidth : 16*H*H≤36*x+6 := by nlinarith only [hHsq]
  have hupper : 36*x+6≤128*H*H := by nlinarith only [hHlt,Nat.mul_le_mul_right H hHₙ,hHₙ]
  have he := h (36*x+6) Y H N (by omega) hwidth hupper hY (by omega) hN
  have hr : (0:ℝ)<H := by exact_mod_cast (show 0<H by omega)
  have hu : (36*x+6:ℕ)≤128*H*H := hupper
  have hcast : ((36*x+6:ℕ):ℝ)≤128*(H:ℝ)*H := by exact_mod_cast hu
  have hconst : 0≤2048*chenOuterEnergyConstant*(x:ℝ)^2 := by dsimp [chenOuterEnergyConstant];positivity
  apply le_of_mul_le_mul_left (a:=(H:ℝ)) _ hr
  change (H:ℝ)*((∑n∈Icc Y (Y+H),‖chenTargetMinorError x N n‖^2)*(x:ℝ)^(1/288:ℝ))≤_
  rw [←mul_assoc]
  apply he.trans
  dsimp only [chenTargetMinorConstant]
  linarith only [mul_le_mul_of_nonneg_right hcast hconst]

/-- The arbitrary target mask only costs its cardinality in the squared error. -/
theorem chen_outer_target_mask_moment : ∀ᶠ x : ℕ in atTop,∀ Y N : ℕ,Y+x.sqrt<36*x+6 → 2*x+2≤N →
    ∀ E : Finset ℕ,E⊆Icc Y (Y+x.sqrt) →
    (∑n∈E,‖chenTargetMinorError x N n‖)^2*(x:ℝ)^(1/288:ℝ)≤
      (E.card:ℝ)*(chenTargetMinorConstant*x.sqrt*(x:ℝ)^2) := by
  filter_upwards [chen_outer_target_energy_fixed] with x hx
  intro Y N hY hN E hE
  have h := sq_sum_le_card_mul_sum_sq (s:=E) (f:=fun n=>‖chenTargetMinorError x N n‖)
  have hh := sum_le_sum_of_subset_of_nonneg hE (fun n _ _=>sq_nonneg ‖chenTargetMinorError x N n‖)
  have hw : 0≤(x:ℝ)^(1/288:ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  calc _ ≤ ((E.card:ℝ)*∑n∈E,‖chenTargetMinorError x N n‖^2)*(x:ℝ)^(1/288:ℝ) := mul_le_mul_of_nonneg_right h hw
       _ = (E.card:ℝ)*((∑n∈E,‖chenTargetMinorError x N n‖^2)*(x:ℝ)^(1/288:ℝ)) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hh hw).trans (hx Y N hY hN)) (Nat.cast_nonneg _)

theorem chen_outer_bad_target_count : ∀ᶠ x : ℕ in atTop,∀ Y N : ℕ,Y+x.sqrt<36*x+6 → 2*x+2≤N →
    (((Icc Y (Y+x.sqrt)).filter fun n=>(x:ℝ)^(1-1/1152:ℝ)≤‖chenTargetMinorError x N n‖).card:ℝ)*
      (x:ℝ)^(1/576:ℝ)≤chenTargetMinorConstant*x.sqrt := by
  classical
  filter_upwards [chen_outer_target_energy_fixed,eventually_ge_atTop (1:ℕ)] with x hx hx₁
  intro Y N hY hN
  let S := (Icc Y (Y+x.sqrt)).filter fun n=>(x:ℝ)^(1-1/1152:ℝ)≤‖chenTargetMinorError x N n‖
  let t := (x:ℝ)^(1-1/1152:ℝ)
  let w := (x:ℝ)^(1/288:ℝ)
  have hr : (0:ℝ)<x := by exact_mod_cast hx₁
  have hw : 0≤w := Real.rpow_nonneg hr.le _
  have he := sum_le_sum (s:=S) (fun n hn=>pow_le_pow_left₀ (Real.rpow_nonneg hr.le _) (mem_filter.mp hn).2 2)
  rw [sum_const,nsmul_eq_mul] at he
  have hh := he.trans (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun n _ _=>sq_nonneg ‖chenTargetMinorError x N n‖))
  have hmass : ((S.card:ℝ)*t^2)*w≤chenTargetMinorConstant*x.sqrt*(x:ℝ)^2 := (mul_le_mul_of_nonneg_right hh hw).trans (hx Y N hY hN)
  have hpow : t^2*w=(x:ℝ)^(1/576:ℝ)*(x:ℝ)^2 := by
    dsimp only [t,w];rw [←Real.rpow_mul_natCast hr.le,←Real.rpow_add hr,←Real.rpow_natCast (x:=(x:ℝ)) (n:=2),←Real.rpow_add hr];norm_num
  rw [mul_assoc,hpow,←mul_assoc] at hmass
  exact le_of_mul_le_mul_right hmass (sq_pos_of_pos hr)

noncomputable def chenOuterMajorTarget (x N n : ℕ) : ℂ :=
  let J := 36*x+6
  let v := Nat.nthRoot 96 x
  let f := circleSegment (J:=J) x x (chenOuterResidual v N)
  let o := circleSegment (J:=J) x x (chenRawOuter v N)
  let S := chenPaddedMinorModes v J x.sqrt
  targetConvolution (freqPart Sᶜ f) (chenDyadicPartner x J) (n:ZMod J)+targetConvolution o (chenDyadicPartner x J) (n:ZMod J)

private theorem chen_segment_residual_add {J : ℕ} [NeZero J] (v N x : ℕ) :
    circleSegment (J:=J) x x (chenOuterResidual v N)+circleSegment x x (chenRawOuter v N)=circleSegment x x (fun n=>(chenExactProduct N n:ℂ)) := by
  funext a;dsimp only [Pi.add_apply,circleSegment,chenOuterResidual];split <;> simp

private theorem chen_conv_add_self {J : ℕ} [NeZero J] (a b g : ZMod J→ℂ) (n : ZMod J) :
    targetConvolution (a+b) g n=targetConvolution a g n+targetConvolution b g n := by
  simp only [targetConvolution,Pi.add_apply,add_mul,sum_add_distrib]

private theorem chen_full_target_split (x N n : ℕ) :
    chenTargetMinorError x N n+chenOuterMajorTarget x N n=
      targetConvolution (circleSegment x x (fun d=>(chenExactProduct N d:ℂ))) (chenDyadicPartner x (36*x+6)) (n:ZMod (36*x+6)) := by
  dsimp only [chenTargetMinorError,chenPaidMinorTarget,chenOuterMajorTarget]
  rw [←add_assoc,←chen_conv_add_self,freqPart_add_compl,←chen_conv_add_self,chen_segment_residual_add]

private theorem chen_full_exception_zero {x Y H n : ℕ} (hn : n∈exceptions Y H) (hJ : n<36*x+6) (N : ℕ) :
    targetConvolution (circleSegment x x (fun d=>(chenExactProduct N d:ℂ))) (chenDyadicPartner x (36*x+6)) (n:ZMod (36*x+6))=0 := by
  classical
  obtain ⟨_,_,hn'⟩ := mem_filter.mp hn
  apply sum_eq_zero;intro a ha
  let j := 36*x+6
  let b := (n:ZMod j)-a
  by_cases hseg : x≤a.val ∧ a.val<x+x
  · rw [circleSegment,ite_eq_left hseg]
    by_cases hp : b.val∈roughChenPrimes x
    · have hpc := (mem_roughChenPrimes.mp hp).2.2.1
      have hpb := (mem_Ioc.mp (mem_roughChenPrimes.mp hp).1).2
      have he : ((a.val+b.val:ℕ):ZMod j)=(n:ZMod j) := by rw [Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val];dsimp only [b];abel
      have hs : a.val+b.val=n := by
        have h := congrArg ZMod.val he
        rw [ZMod.val_natCast_of_lt (by dsimp only [j];omega),ZMod.val_natCast_of_lt hJ] at h
        exact h
      have hz : chenExactProduct N a.val=0 := chen_exact_weight_zero (fun h=>hn' ⟨a.val,b.val,h,hpc,hs⟩)
      rw [hz,Complex.ofReal_zero,zero_mul]
    · change (chenExactProduct N a.val:ℂ)*(if b.val∈roughChenPrimes x then 1 else 0)=0
      rw [ite_eq_right hp,mul_zero]
  · rw [circleSegment,ite_eq_right hseg,zero_mul]

theorem chen_true_exceptional_outer_major {x N Y H n : ℕ} (hn : n∈exceptions Y H) (hJ : n<36*x+6) :
    chenOuterMajorTarget x N n= -chenTargetMinorError x N n := by
  have he := chen_full_target_split x N n
  rw [chen_full_exception_zero hn hJ N] at he
  linear_combination he

/-- In every target window the remaining major part and the outer divisor sector determine the true exceptional equation up to a power-saving number of targets. -/
theorem chen_frozen_outer_major_bad_count : ∀ᶠ X : ℕ in atTop,
    let x := X/2
    ∀N : ℕ,2*x+2≤N →
      (((exceptions X X.sqrt).filter fun n=>(x:ℝ)^(1-1/1152:ℝ)≤‖chenOuterMajorTarget x N n‖).card:ℝ)*
       (x:ℝ)^(1/576:ℝ)≤3*chenTargetMinorConstant*x.sqrt := by
  classical
  obtain ⟨V,hV⟩ := eventually_atTop.1 chen_outer_bad_target_count
  filter_upwards [eventually_ge_atTop (2*(max V 16)+2:ℕ)] with X hX
  intro x N hN
  have hxV : max V 16≤x := by dsimp only [x];omega
  have hx : 16≤x := (le_max_right ..).trans hxV
  have h₁ : 0<x.sqrt := Nat.sqrt_pos.mpr (by omega)
  have hH : 4≤x.sqrt := Nat.le_sqrt.mpr (by omega)
  have hroot := Nat.sqrt_le X
  have hrootx := Nat.lt_succ_sqrt' x
  have hXx : X≤2*x+1 := by dsimp only [x];omega
  have hsize : X.sqrt≤3*x.sqrt := by
    by_contra! h
    have hh := Nat.mul_le_mul h h
    nlinarith only [hh,hroot,hrootx,hXx,hH,Nat.mul_le_mul_right x.sqrt hH]
  have hxs := Nat.sqrt_le_self x
  have hJ : X+3*x.sqrt<36*x+6 := by omega
  let A := (exceptions X X.sqrt).filter fun n=>(x:ℝ)^(1-1/1152:ℝ)≤‖chenOuterMajorTarget x N n‖
  let S (Y : ℕ) := (Icc Y (Y+x.sqrt)).filter fun n=>(x:ℝ)^(1-1/1152:ℝ)≤‖chenTargetMinorError x N n‖
  have hc (Y : ℕ) (hY : Y+x.sqrt<36*x+6) : ((S Y).card:ℝ)*(x:ℝ)^(1/576:ℝ)≤chenTargetMinorConstant*x.sqrt :=
    hV x ((le_max_left ..).trans hxV) Y N hY hN
  have hcov : A⊆S X∪S (X+x.sqrt)∪S (X+2*x.sqrt) := by
    intro n hn
    obtain ⟨he,hm⟩ := mem_filter.mp hn
    have hnI := mem_Icc.mp (mem_filter.mp he).1
    rw [chen_true_exceptional_outer_major he (by omega),norm_neg] at hm
    by_cases h₁ : n≤X+x.sqrt
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hnI.1,h₁⟩,hm⟩))
    by_cases h₂ : n≤X+2*x.sqrt
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hm⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hm⟩)
  have hc₁ := card_union_le (S X) (S (X+x.sqrt))
  have hc₂ := card_union_le (S X∪S (X+x.sqrt)) (S (X+2*x.sqrt))
  have hnat := (card_le_card hcov).trans (hc₂.trans (Nat.add_le_add_right hc₁ _))
  have hreal : (A.card:ℝ)≤(S X).card+(S (X+x.sqrt)).card+((S (X+2*x.sqrt)).card:ℝ) := by exact_mod_cast hnat
  apply (mul_le_mul_of_nonneg_right hreal (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans
  linarith only [hc X (by omega),hc (X+x.sqrt) (by omega),hc (X+2*x.sqrt) (by omega)]

open private short_convolution_energy target_dft cycle_parseval from Conjectures.Goldbach.ChenShortTargetWindow

noncomputable def chenMaskOnCircle {J : ℕ} [NeZero J] (E : Finset (ZMod J)) (u : ZMod J) : ℂ := if u∈E then 1 else 0

def chenOverlappingBins {J : ℕ} [NeZero J] (B : ℕ) (a b : ZMod J) : Prop :=
  ∃u<B,∃v<B,a+(u:ZMod J)=b+(v:ZMod J)

private theorem chen_bin_symm {J B : ℕ} [NeZero J] (a b : ZMod J) :
    chenOverlappingBins B a b → chenOverlappingBins B b a := by
  rintro ⟨u,hu,v,hv,hh⟩;exact ⟨v,hv,u,hu,hh.symm⟩

private theorem chen_disjoint_peak_cover {J B : ℕ} [NeZero J] (hB : 0<B) (K : Finset (ZMod J)) :
    ∃ C⊆K,(∀a∈C,∀b∈C,a≠b → ¬chenOverlappingBins B a b) ∧ ∀k∈K,∃a∈C,chenOverlappingBins B k a := by
  classical
  let P (C : Finset (ZMod J)) := ∀a∈C,∀b∈C,a≠b → ¬chenOverlappingBins B a b
  let F := K.powerset.filter P
  have hF : F.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset K),by simp [P]⟩⟩
  obtain ⟨C,hC,hmax⟩ := exists_max_image F card hF
  obtain ⟨hsub,hsep⟩ := mem_filter.mp hC
  have hCK := mem_powerset.mp hsub
  refine ⟨C,hCK,hsep,?_⟩
  intro k hk
  by_contra! hn
  have hkC : k∉C := fun h=>hn k h ⟨0,hB,0,hB,rfl⟩
  have hnew : insert k C∈F := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (insert_subset hk hCK),?_⟩
    intro a ha b hb hab
    rcases mem_insert.mp ha with hak|ha
    · subst a
      rcases mem_insert.mp hb with hbk|hb
      · exact (hab hbk.symm).elim
      · exact hn b hb
    · rcases mem_insert.mp hb with hbk|hb
      · subst b
        exact fun h=>hn a ha (chen_bin_symm a _ h)
      · exact hsep a ha b hb hab
  have h := hmax _ hnew
  rw [card_insert_of_notMem hkC] at h;omega

private theorem chen_disjoint_band_size {J B : ℕ} [NeZero J] (hB : B≤J) (C : Finset (ZMod J))
    (hs : ∀a∈C,∀b∈C,a≠b → ¬chenOverlappingBins B a b) (k : ZMod J) :
    ((range B).filter (fun r : ℕ=>k-(r:ZMod J)∈C)).card≤1 := by
  classical
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨hi,hc⟩ := mem_filter.mp hi
  obtain ⟨hj,hd⟩ := mem_filter.mp hj
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  have he : k-(i:ZMod J)=k-(j:ZMod J) := by
    by_contra! h
    exact hs _ hc _ hd h ⟨i,hi',j,hj',by abel⟩
  have hh : (i:ZMod J)=(j:ZMod J) := sub_right_inj.mp he
  simpa only [ZMod.val_natCast_of_lt (hi'.trans_le hB),ZMod.val_natCast_of_lt (hj'.trans_le hB)] using congrArg ZMod.val hh

private theorem chen_mask_sampling_bound {J B Y H : ℕ} [NeZero J] (hB : 0<B) (hBJ : B≤J) (hwidth : 16*H*B≤J) (hY : Y+H<J)
    (C E : Finset (ZMod J)) (hsep : ∀a∈C,∀b∈C,a≠b → ¬chenOverlappingBins B a b)
    (hE : E⊆(Icc Y (Y+H)).image (fun n : ℕ=>(n:ZMod J))) :
    (∑k∈C,‖ZMod.dft (chenMaskOnCircle E) k‖^2)*(B:ℝ)≤4*(J:ℝ)*E.card := by
  classical
  let U := chenMaskOnCircle E
  let g := freqPart C U
  let f := ZMod.dft.symm (fun k : ZMod J=>if k∈C then (1:ℂ) else 0)
  let A := ∑u : ZMod J,‖g u‖^2
  have hA : 0≤A := sum_nonneg (fun _ _=>sq_nonneg _)
  have hq : (0:ℝ)<J := by exact_mod_cast NeZero.pos J
  have hB' : (0:ℝ)<B := by exact_mod_cast hB
  have hfg : ZMod.dft f=(fun k : ZMod J=>if k∈C then (1:ℂ) else 0) := ZMod.dft.apply_symm_apply _
  have hg : ZMod.dft g=(fun k : ZMod J=>if k∈C then ZMod.dft U k else 0) := ZMod.dft.apply_symm_apply _
  have hband (k : ZMod J) : (∑r∈range B,‖ZMod.dft f (k-(r:ZMod J))‖^2)≤1 := by
    rw [hfg]
    have hr (r : ℕ) (_ : r∈range B) : ‖if k-(r:ZMod J)∈C then (1:ℂ) else 0‖^2=(if k-(r:ZMod J)∈C then (1:ℝ) else 0) := by split <;> norm_num
    rw [sum_congr rfl hr,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast chen_disjoint_band_size hBJ C hsep k
  have hfixed : targetConvolution f g=g := by
    apply ZMod.dft.injective;funext k;rw [target_dft,hfg,hg];by_cases h : k∈C <;> simp [h]
  have hlocal := short_convolution_energy hwidth hY f g 1 (by norm_num) hband
  rw [hfixed] at hlocal
  have hinj : Set.InjOn (fun n : ℕ=>(n:ZMod J)) (Icc Y (Y+H)) := by
    intro a ha b hb hh
    simpa only [ZMod.val_natCast_of_lt ((mem_Icc.mp ha).2.trans_lt hY),ZMod.val_natCast_of_lt ((mem_Icc.mp hb).2.trans_lt hY)] using congrArg ZMod.val hh
  have hsub : (∑n∈E,‖g n‖^2)≤∑n∈Icc Y (Y+H),‖g (n:ZMod J)‖^2 := by
    rw [←sum_image (f:=fun u : ZMod J=>‖g u‖^2) hinj]
    exact sum_le_sum_of_subset_of_nonneg hE (fun _ _ _=>sq_nonneg _)
  have hcross := Conjectures.QuadraticPrimes.LeventFiniteDftParseval J g U
  have hself := Conjectures.QuadraticPrimes.LeventFiniteDftParseval J g g
  have hpt (k : ZMod J) : ZMod.dft g k*star (ZMod.dft U k)=ZMod.dft g k*star (ZMod.dft g k) := by
    rw [hg];by_cases h : k∈C <;> simp [h]
  rw [sum_congr rfl (fun k _=>hpt k),hself] at hcross
  have hz := mul_left_cancel₀ (by exact_mod_cast (NeZero.ne J) : (J:ℂ)≠0) hcross
  have hstar (k : ZMod J) : g k*star (U k)=(if k∈E then g k else 0) := by by_cases hh : k∈E <;> simp [U,chenMaskOnCircle,hh]
  simp_rw [hstar,RCLike.star_def,Complex.mul_conj'] at hz
  rw [←sum_filter,filter_mem_eq_inter,univ_inter] at hz
  have hsum : A≤∑u∈E,‖g u‖ := by
    have heq : (A:ℂ)=∑u∈E,g u := by dsimp only [A];push_cast;exact hz
    have h := congrArg norm heq
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hA] at h
    exact h.le.trans (norm_sum_le ..)
  have hc := (pow_le_pow_left₀ hA hsum 2).trans sq_sum_le_card_mul_sum_sq
  have hAB : A*(B:ℝ)≤4*E.card := by
    by_cases hp : A=0
    · simp [hp]
    have hAB₀ := mul_pos (lt_of_le_of_ne hA (Ne.symm hp)) hB'
    apply le_of_mul_le_mul_right (a:=A*(B:ℝ)) _ hAB₀
    calc (A*B)*(A*B)=A^2*(B:ℝ)^2 := by ring
         _≤((E.card:ℝ)*(∑u∈E,‖g u‖^2))*(B:ℝ)^2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
         _≤(E.card:ℝ)*((∑n∈Icc Y (Y+H),‖g (n:ZMod J)‖^2)*(B:ℝ)^2) := by rw [mul_assoc];gcongr
         _≤(E.card:ℝ)*(4*1*B*A) := mul_le_mul_of_nonneg_left hlocal (Nat.cast_nonneg _)
         _=_ := by ring
  have ht := cycle_parseval J g
  rw [hg] at ht
  have hc' (k : ZMod J) (_ : k∈univ) : ‖if k∈C then ZMod.dft U k else 0‖^2=(if k∈C then ‖ZMod.dft U k‖^2 else 0) := by split <;> simp
  rw [sum_congr rfl hc',←sum_filter,filter_mem_eq_inter,univ_inter] at ht
  rw [ht,mul_assoc];exact (mul_le_mul_of_nonneg_left hAB hq.le).trans_eq (by ring)

/-- The peaks of an arbitrary target mask of cardinality m are covered by O(H L²/m) padded bins. -/
theorem chen_large_mask_bins {J B Y H : ℕ} [NeZero J] (hB : 0<B) (hBJ : B≤J) (hwidth : 16*H*B≤J)
    (hupper : J≤128*H*B) (hY : Y+H<J) (E : Finset (ZMod J)) (hE₀ : 0<E.card)
    (hE : E⊆(Icc Y (Y+H)).image (fun n : ℕ=>(n:ZMod J))) (L : ℝ) (hL : 0<L) :
    ∃ C : Finset (ZMod J), (C.card:ℝ)*E.card≤512*(H:ℝ)*L^2 ∧
      (∀k : ZMod J,(E.card:ℝ)≤L*‖ZMod.dft (chenMaskOnCircle E) k‖ → ∃a∈C,chenOverlappingBins B k a) := by
  classical
  let K := univ.filter fun k : ZMod J=>(E.card:ℝ)≤L*‖ZMod.dft (chenMaskOnCircle E) k‖
  obtain ⟨C,hCK,hsep,hcover⟩ := chen_disjoint_peak_cover hB K
  refine ⟨C,?_,fun k hk=>hcover k (mem_filter.mpr ⟨mem_univ _,hk⟩)⟩
  have hs := chen_mask_sampling_bound hB hBJ hwidth hY C E hsep hE
  have hpt (k : ZMod J) (hk : k∈C) : (E.card:ℝ)^2≤L^2*‖ZMod.dft (chenMaskOnCircle E) k‖^2 := by
    rw [←mul_pow];exact pow_le_pow_left₀ (Nat.cast_nonneg _) (mem_filter.mp (hCK hk)).2 2
  have hsum := sum_le_sum hpt
  rw [sum_const,nsmul_eq_mul,←mul_sum] at hsum
  have hJ : (J:ℝ)≤128*(H:ℝ)*B := by exact_mod_cast hupper
  have hE' : (0:ℝ)<E.card := by exact_mod_cast hE₀
  have hB' : (0:ℝ)<B := by exact_mod_cast hB
  apply le_of_mul_le_mul_right (a:=(E.card:ℝ)*(B:ℝ)) _ (mul_pos hE' hB')
  calc ((C.card:ℝ)*E.card)*(E.card*B)=(C.card:ℝ)*(E.card:ℝ)^2*B := by ring
       _≤L^2*((∑k∈C,‖ZMod.dft (chenMaskOnCircle E) k‖^2)*B) := by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right hsum hB'.le
       _≤L^2*(4*(J:ℝ)*E.card) := mul_le_mul_of_nonneg_left hs (sq_nonneg _)
       _≤512*(H:ℝ)*L^2*(E.card*B) := by linarith only [mul_le_mul_of_nonneg_right hJ (show 0≤4*L^2*(E.card:ℝ) by positivity)]

open private dyadicCycle dyadicClasses dyadicClasses_card dyadicCycle_exact dyadic_sixth_exact from Conjectures.Goldbach.ChenShortTargetWindow

noncomputable def chenCoveredMaskModes {J : ℕ} [NeZero J] (B : ℕ) (C : Finset (ZMod J)) : Finset (ZMod J) :=
  univ.filter fun k=>∃a∈C,chenOverlappingBins B k a

private theorem chen_mask_fourier_height {J : ℕ} [NeZero J] (E : Finset (ZMod J)) (k : ZMod J) :
    ‖ZMod.dft (chenMaskOnCircle E) k‖≤E.card := by
  classical
  rw [ZMod.dft_apply]
  apply (norm_sum_le ..).trans
  simp [chenMaskOnCircle,smul_eq_mul,norm_mul,ZMod.stdAddChar_apply,apply_ite]

/-- In a masked convolution, the cost of deleting every unselected Fourier bin is at most
the mask threshold times the global Fourier energy of the actual summand. -/
theorem chen_masked_mixed_tail {J B : ℕ} [NeZero J] (E C S : Finset (ZMod J)) (L : ℝ) (hL : 0<L)
    (hC : ∀k : ZMod J,(E.card:ℝ)≤L*‖ZMod.dft (chenMaskOnCircle E) k‖ → ∃a∈C,chenOverlappingBins B k a)
    (f h : ZMod J→ℂ) :
    (J:ℝ)*‖∑u∈E,freqPart S (targetConvolution f h) u‖≤
      (E.card:ℝ)*(∑k∈S∩chenCoveredMaskModes B C,‖ZMod.dft f k‖*‖ZMod.dft h k‖) +
      ((E.card:ℝ)/L)*(∑k,‖ZMod.dft f k‖*‖ZMod.dft h k‖) := by
  classical
  let P := S∩chenCoveredMaskModes B C
  let U := chenMaskOnCircle E
  let g := freqPart S (targetConvolution f h)
  let A (k : ZMod J) := ‖ZMod.dft f k‖*‖ZMod.dft h k‖
  have hDF : ZMod.dft g = (fun k : ZMod J=>if k∈S then ZMod.dft (targetConvolution f h) k else 0) := ZMod.dft.apply_symm_apply _
  have hmask (k : ZMod J) : g k*star (U k)=(if k∈E then g k else 0) := by by_cases h : k∈E <;> simp [U,chenMaskOnCircle,h]
  have ht := Conjectures.QuadraticPrimes.LeventFiniteDftParseval J g U
  simp_rw [hmask] at ht
  rw [←sum_filter,filter_mem_eq_inter,univ_inter] at ht
  have hpt (k : ZMod J) (_ : k∈univ) :
      ‖ZMod.dft g k*star (ZMod.dft U k)‖≤(if k∈P then (E.card:ℝ)*A k else 0)+((E.card:ℝ)/L)*A k := by
    rw [norm_mul,norm_star,hDF]
    dsimp only
    by_cases hs : k∈S
    · rw [if_pos hs,target_dft,norm_mul]
      change A k*‖ZMod.dft U k‖≤_
      by_cases hp : k∈P
      · rw [if_pos hp]
        exact (mul_le_mul_of_nonneg_left (chen_mask_fourier_height E k) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans
          (by rw [mul_comm];exact le_add_of_nonneg_right (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hL.le) (mul_nonneg (norm_nonneg _) (norm_nonneg _))))
      · have hdis : ¬∃a∈C,chenOverlappingBins B k a := fun h=>hp (mem_inter.mpr ⟨hs,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
        have hsmall : ‖ZMod.dft U k‖≤(E.card:ℝ)/L := (le_div_iff₀ hL).mpr (by rw [mul_comm];exact (lt_of_not_ge (fun h=>hdis (hC k h))).le)
        rw [if_neg hp,zero_add,mul_comm]
        exact mul_le_mul_of_nonneg_right hsmall (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    · rw [if_neg hs,norm_zero,zero_mul,if_neg (fun h=>hs (mem_inter.mp h).1),zero_add]
      exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) hL.le) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hh := (norm_sum_le univ (fun k=>ZMod.dft g k*star (ZMod.dft U k))).trans (sum_le_sum hpt)
  rw [ht,norm_mul,Complex.norm_natCast,sum_add_distrib,←sum_filter,filter_mem_eq_inter,univ_inter,←mul_sum,←mul_sum] at hh
  dsimp only [A] at hh
  exact hh

theorem chen_masked_square_tail {J B : ℕ} [NeZero J] (E C S : Finset (ZMod J)) (L : ℝ) (hL : 0<L)
    (hC : ∀k : ZMod J,(E.card:ℝ)≤L*‖ZMod.dft (chenMaskOnCircle E) k‖ → ∃a∈C,chenOverlappingBins B k a)
    (f : ZMod J→ℂ) :
    (J:ℝ)*‖∑u∈E,freqPart S (targetConvolution f f) u‖≤
      (E.card:ℝ)*(∑k∈S∩chenCoveredMaskModes B C,‖ZMod.dft f k‖^2) +
      ((E.card:ℝ)/L)*((J:ℝ)*∑k,‖f k‖^2) := by
  have h := chen_masked_mixed_tail E C S L hL hC f f
  simp_rw [←sq] at h
  rw [cycle_parseval] at h
  exact h

/-- The signed DFT expression for testing a retained frequency set against the indicator of E. -/
noncomputable def chenMaskPairing {J : ℕ} [NeZero J] (E S : Finset (ZMod J)) (f h : ZMod J→ℂ) : ℂ :=
  ∑k∈S,ZMod.dft f k*ZMod.dft h k*star (ZMod.dft (chenMaskOnCircle E) k)

theorem chen_mask_pairing_eq {J : ℕ} [NeZero J] (E S : Finset (ZMod J)) (f h : ZMod J→ℂ) :
    chenMaskPairing E S f h=(J:ℂ)*∑u∈E,freqPart S (targetConvolution f h) u := by
  classical
  let g := freqPart S (targetConvolution f h)
  let U := chenMaskOnCircle E
  have hDF : ZMod.dft g = (fun k : ZMod J=>if k∈S then ZMod.dft (targetConvolution f h) k else 0) := ZMod.dft.apply_symm_apply _
  have hmask (k : ZMod J) : g k*star (U k)=(if k∈E then g k else 0) := by by_cases h : k∈E <;> simp [U,chenMaskOnCircle,h]
  have ht := Conjectures.QuadraticPrimes.LeventFiniteDftParseval J g U
  simp_rw [hmask] at ht
  rw [←sum_filter,filter_mem_eq_inter,univ_inter,hDF] at ht
  simp only [target_dft,ite_mul,zero_mul,←sum_filter,filter_mem_eq_inter,univ_inter] at ht
  exact ht

/-- One retains the sign of a large negative mixed correlation on the selected high bins. -/
theorem chen_masked_negative_modes {J B : ℕ} [NeZero J] (E C S : Finset (ZMod J)) (L : ℝ) (hL : 0<L)
    (hC : ∀k : ZMod J,(E.card:ℝ)≤L*‖ZMod.dft (chenMaskOnCircle E) k‖ → ∃a∈C,chenOverlappingBins B k a)
    (f h : ZMod J→ℂ) :
    (chenMaskPairing E (S∩chenCoveredMaskModes B C) f h).re≤
      (chenMaskPairing E S f h).re+((E.card:ℝ)/L)*∑k,‖ZMod.dft f k‖*‖ZMod.dft h k‖ := by
  classical
  let T := S∩chenCoveredMaskModes B C
  let V := S \ T
  have hsplit : chenMaskPairing E V f h+chenMaskPairing E T f h=chenMaskPairing E S f h :=
    sum_sdiff (show T⊆S from inter_subset_left)
  have he := chen_masked_mixed_tail E C V L hL hC f h
  have hdis : V∩chenCoveredMaskModes B C=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro k hk
    obtain ⟨hv,hk⟩ := mem_inter.mp hk
    exact (mem_sdiff.mp hv).2 (mem_inter.mpr ⟨(mem_sdiff.mp hv).1,hk⟩)
  rw [hdis,sum_empty,mul_zero,zero_add] at he
  have hn : ‖chenMaskPairing E V f h‖≤((E.card:ℝ)/L)*∑k,‖ZMod.dft f k‖*‖ZMod.dft h k‖ := by
    rwa [chen_mask_pairing_eq,norm_mul,Complex.norm_natCast]
  have hreal := congrArg Complex.re hsplit
  rw [Complex.add_re] at hreal
  linarith only [hreal,hn,neg_le_abs (chenMaskPairing E V f h).re,(Complex.abs_re_le_norm (chenMaskPairing E V f h))]

/-- Every nonempty frozen exceptional mask forces off-sixth Fourier energy of the true Chen indicator
inside at most 512 H L² / |E| mask-selected bins. -/
theorem chen_exceptional_mask_forces_chen_bins {J B X H d : ℕ} [NeZero J] (h6 : 6∣J) (hd : 2*d<J)
    (hB : 0<B) (hBJ : B≤J) (hwidth : 16*H*B≤J) (hupper : J≤128*H*B) (hX : X+H<J)
    (E : Finset ℕ) (hE : E⊆exceptions X H) (he : 0<E.card) (L : ℝ) (hL : 0<L) (hcut : (J:ℝ)≤3*L*(roughChenPrimes d).card) :
    let keep := univ.image (fun b : ZMod 6=>((J/6*b.val:ℕ):ZMod J))
    let f := dyadicCycle J d
    ∃ C : Finset (ZMod J),(C.card:ℝ)*E.card≤512*(H:ℝ)*L^2 ∧
      3*((roughChenPrimes d).card:ℝ)^2≤(∑k∈keepᶜ∩chenCoveredMaskModes B C,‖ZMod.dft f k‖^2) ∧
      (chenMaskPairing (E.image fun n : ℕ=>(n:ZMod J)) (keepᶜ∩chenCoveredMaskModes B C) f f).re≤
        -(3*(E.card:ℝ)*((roughChenPrimes d).card:ℝ)^2) := by
  classical
  intro keep f
  let W := E.image (fun n : ℕ=>(n:ZMod J))
  let D := (roughChenPrimes d).card
  have hmem (n : ℕ) (hn : n∈E) : n∈Icc X (X+H) := (mem_filter.mp (hE hn)).1
  have hinj : Set.InjOn (fun n : ℕ=>(n:ZMod J)) E := by
    intro a ha b hb hh
    simpa only [ZMod.val_natCast_of_lt ((mem_Icc.mp (hmem a ha)).2.trans_lt hX),ZMod.val_natCast_of_lt ((mem_Icc.mp (hmem b hb)).2.trans_lt hX)] using congrArg ZMod.val hh
  have hcard : W.card=E.card := card_image_iff.mpr hinj
  have hsub : W⊆(Icc X (X+H)).image (fun n : ℕ=>(n:ZMod J)) := image_subset_image (fun n hn=>hmem n hn)
  obtain ⟨C,hsize,hcover⟩ := chen_large_mask_bins hB hBJ hwidth hupper hX W (hcard ▸ he) hsub L hL
  refine ⟨C,by rwa [hcard] at hsize,?_⟩
  have ht := chen_masked_square_tail W C keepᶜ L hL hcover f
  let T := targetConvolution f f
  have hon (u : ZMod J) (hu : u∈W) : freqPart keepᶜ T u= -(6*(D:ℂ)^2/(J:ℂ)) := by
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hu
    obtain ⟨hnI,hn6,hbad⟩ := mem_filter.mp (hE hn)
    have hp : (dyadicChenPairs d n)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hp,hs⟩ := mem_filter.mp hp
      obtain ⟨ha,hb⟩ := mem_product.mp hp
      exact hbad ⟨p.1,p.2,(mem_roughChenPrimes.mp ha).2.2.1,(mem_roughChenPrimes.mp hb).2.2.1,hs⟩
    have hx := dyadicCycle_exact hd ((mem_Icc.mp hnI).2.trans_lt hX)
    change T (n:ZMod J)=_ at hx
    rw [hp,card_empty,Nat.cast_zero] at hx
    have hmain := dyadic_sixth_exact h6 (by omega : d<J) hn6
    have hsplit := congrFun (freqPart_add_compl keep T) (n:ZMod J)
    change freqPart keep T (n:ZMod J)+freqPart keepᶜ T (n:ZMod J)=T (n:ZMod J) at hsplit
    change freqPart keep T (n:ZMod J)=6*(D:ℂ)^2/(J:ℂ) at hmain
    rw [hmain,hx] at hsplit
    linear_combination hsplit
  have henergy : (∑u,‖f u‖^2)=(D:ℝ) := by
    change (∑u : ZMod J,‖if u∈dyadicClasses J d then (1:ℂ) else 0‖^2)=_
    have hpt (u : ZMod J) (_ : u∈univ) : ‖if u∈dyadicClasses J d then (1:ℂ) else 0‖^2=(if u∈dyadicClasses J d then (1:ℝ) else 0) := by split <;> norm_num
    rw [sum_congr rfl hpt,sum_boole,filter_mem_eq_inter,univ_inter,dyadicClasses_card (by omega : d<J)]
  have hJ : (0:ℝ)<J := by exact_mod_cast NeZero.pos J
  have ha : (J:ℝ)*‖∑u∈W,freqPart keepᶜ T u‖=(W.card:ℝ)*(6*(D:ℝ)^2) := by
    rw [sum_congr rfl hon,sum_const,nsmul_eq_mul,norm_mul,Complex.norm_natCast,norm_neg,norm_div,norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_natCast]
    norm_num
    field_simp
  change (J:ℝ)*‖∑u∈W,freqPart keepᶜ T u‖≤_ at ht
  rw [ha,henergy] at ht
  have hpos : (0:ℝ)<W.card := by exact_mod_cast (hcard ▸ he : 0<W.card)
  have ht' : 6*(D:ℝ)^2≤(∑k∈keepᶜ∩chenCoveredMaskModes B C,‖ZMod.dft f k‖^2)+(J:ℝ)*(D:ℝ)/L := by
    apply le_of_mul_le_mul_left (a:=(W.card:ℝ)) _ hpos
    apply ht.trans_eq
    ring
  have htail : (J:ℝ)*(D:ℝ)/L≤3*(D:ℝ)^2 := (div_le_iff₀ hL).mpr (by
    change (J:ℝ)≤3*L*D at hcut
    linarith only [mul_le_mul_of_nonneg_right hcut (Nat.cast_nonneg D (α:=ℝ))])
  refine ⟨?_,?_⟩
  · change 3*(D:ℝ)^2≤_
    linarith only [ht',htail]
  · have hsum : chenMaskPairing W keepᶜ f f= -((6*(W.card:ℝ)*(D:ℝ)^2:ℝ):ℂ) := by
      rw [chen_mask_pairing_eq,sum_congr rfl hon,sum_const,nsmul_eq_mul]
      push_cast
      field_simp [show (J:ℂ)≠0 from NeZero.ne _]
    have hneg := chen_masked_negative_modes W C keepᶜ L hL hcover f f
    simp_rw [←sq] at hneg
    rw [cycle_parseval,henergy,hsum,Complex.neg_re,Complex.ofReal_re] at hneg
    change (chenMaskPairing W (keepᶜ∩chenCoveredMaskModes B C) f f).re≤ -(3*(E.card:ℝ)*(D:ℝ)^2)
    rw [←hcard]
    have ht' := mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg W.card (α:=ℝ))
    linarith only [hneg,(show (W.card:ℝ)/L*((J:ℝ)*(D:ℝ))=(W.card:ℝ)*((J:ℝ)*(D:ℝ)/L) by ring),ht']

open private short_shape rational_frequency residueMass dyadic_rational_mass dyadicClasses_spec from Conjectures.Goldbach.ChenShortTargetWindow

private theorem chen_exact_rough_second {m z : ℕ} (hm : 1 < m) (hshape : m.primeFactorsList.length≤2) (hz : 0<z)
    (hr : ∀a∈m.primeFactors,z ≤ a) : (Real.log (z:ℝ))^2≤chenExactSecond m := by
  have hfactor {a : ℕ} (ha : a.Prime) (hd : a∣m) : Real.log (z:ℝ)≤Real.log (a:ℝ) :=
    Real.log_le_log (by exact_mod_cast hz) (by exact_mod_cast hr a (Nat.mem_primeFactors.mpr ⟨ha,hd,by omega⟩))
  have hpr {a : ℕ} (ha : a.Prime) : chenExactPrime a=Real.log (a:ℝ) := by simp [chenExactPrime,ha]
  rw [chen_exact_second_apply]
  rcases short_shape hm hshape with hp|⟨a,b,ha,hb,he⟩
  · rw [hpr hp,←sq]
    exact (pow_le_pow_left₀ (Real.log_natCast_nonneg _) (hfactor hp (dvd_refl _)) 2).trans
      (le_add_of_nonneg_right (sum_nonneg (fun d _=>mul_nonneg (chen_exact_prime_le d).1 (chen_exact_prime_le _).1)))
  · have hd : a∈m.divisors := Nat.mem_divisors.mpr ⟨he ▸ dvd_mul_right a b,by omega⟩
    have hq : m/a=b := by rw [←he,Nat.mul_div_right _ ha.pos]
    have hone := single_le_sum (f:=fun d=>chenExactPrime d*chenExactPrime (m/d))
      (fun d _=>mul_nonneg (chen_exact_prime_le d).1 (chen_exact_prime_le _).1) hd
    rw [hq,hpr ha,hpr hb] at hone
    rw [sq]
    exact ((mul_le_mul (hfactor ha (he ▸ dvd_mul_right a b)) (hfactor hb (he ▸ dvd_mul_left b a))
      (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)).trans hone).trans
      (le_add_of_nonneg_left (mul_nonneg (chen_exact_prime_le m).1 (Real.log_natCast_nonneg _)))

private theorem chen_exact_rough_forward {x p : ℕ} (hx : 4≤x) (hp : p∈roughChenPrimes (2*x-2)) :
    (1/512:ℝ)≤chenExactProduct (2*x+2) p := by
  obtain ⟨hpI,_,hc,hr⟩ := mem_roughChenPrimes.mp hp
  let D := 2*x-2
  let N := 2*x+2
  let z := Taske724d7d203de1af512de02c5_z D
  have hxD : x≤D := by dsimp [D];omega
  have hpx : x≤p := by have := (mem_Ioc.mp hpI).1;omega
  have hLD : (0:ℝ)<D := by exact_mod_cast (show 0<D by omega)
  have hroot := Real.log_le_log (Real.rpow_pos_of_pos hLD (1/8:ℝ))
    (show (D:ℝ)^(1/8:ℝ)≤(z:ℝ) from Nat.le_ceil _)
  rw [Real.log_rpow hLD] at hroot
  have hcut : (0:ℝ)<z := (Real.rpow_pos_of_pos hLD (1/8:ℝ)).trans_le (Nat.le_ceil _)
  have hsecond := chen_exact_rough_second (m:=p+2) (by omega) hc.2 (by exact_mod_cast hcut : 0<z) hr
  have hxp : Real.log (x:ℝ)≤Real.log (p:ℝ) := Real.log_le_log (by exact_mod_cast (show 0<x by omega)) (by exact_mod_cast hpx)
  have hxd : Real.log (x:ℝ)≤Real.log (D:ℝ) := Real.log_le_log (by exact_mod_cast (show 0<x by omega)) (by exact_mod_cast hxD)
  have hN₀ : 1<N := by dsimp [N];omega
  have hcmp : (N:ℝ)≤(x:ℝ)^2 := by exact_mod_cast (show N≤x^2 by dsimp [N];nlinarith only [hx,Nat.mul_le_mul_right x hx])
  have hlog := Real.log_le_log (by exact_mod_cast (show 0<N by omega)) hcmp
  rw [Real.log_pow] at hlog
  change Real.log (N:ℝ)≤2*Real.log (x:ℝ) at hlog
  have hP : Real.log (N:ℝ)≤2*Real.log (p:ℝ) := by linarith only [hlog,hxp]
  have hZ : Real.log (N:ℝ)≤16*Real.log (z:ℝ) := by linarith only [hlog,hxd,hroot]
  have hsi := pow_le_pow_left₀ (Real.log_natCast_nonneg N) hZ 2
  have hnorm := mul_le_mul hP hsi (sq_nonneg _) (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _))
  change (1/512:ℝ)≤chenExactProduct N p
  rw [chenExactProduct,show chenExactPrime p=Real.log (p:ℝ) by simp [chenExactPrime,hc.1],le_div_iff₀ (pow_pos (Real.log_pos (by exact_mod_cast hN₀)) 3)]
  linarith only [hnorm,mul_le_mul_of_nonneg_left hsecond (Real.log_natCast_nonneg p)]

private noncomputable def chenLeftReal {J : ℕ} [NeZero J] (x N : ℕ) (k : ZMod J) : ℝ :=
  if x≤k.val ∧ k.val<x+x then chenExactProduct N k.val else 0

private theorem chen_left_real_mass {J x : ℕ} [NeZero J] (hx : 4≤x) (hJ : 2*x≤J) :
    ((roughChenPrimes (2*x-2)).card:ℝ)≤512*residueMass (chenLeftReal (J:=J) x (2*x+2)) (5:ZMod 6) := by
  classical
  let P := roughChenPrimes (2*x-2)
  let w (k : ZMod J) : ℝ := if (k.val:ZMod 6)=5 then chenLeftReal x (2*x+2) k else 0
  have hnn (k : ZMod J) : 0≤w k := by
    dsimp only [w,chenLeftReal];split
    · split
      · exact div_nonneg (mul_nonneg (chen_exact_prime_le _).1 (chen_exact_second_le _).1) (pow_nonneg (Real.log_natCast_nonneg _) _)
      · rfl
    · rfl
  have hpt (p : ℕ) (hp : p∈P) : (1/512:ℝ)≤w (p:ZMod J) := by
    obtain ⟨hpI,hm,_,_⟩ := mem_roughChenPrimes.mp hp
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hpI
    have hpJ : p<J := by omega
    have h5 : (p:ZMod 6)=5 := by apply ZMod.val_injective 6;rw [ZMod.val_natCast];exact hm
    dsimp only [w,chenLeftReal]
    simp only [ZMod.val_natCast_of_lt hpJ,h5,↓reduceIte,ite_eq_left (show x≤p ∧ p<x+x by omega)]
    exact chen_exact_rough_forward hx hp
  have hinj : Set.InjOn (fun n : ℕ=>(n:ZMod J)) P := by
    intro a ha b hb he
    have h₁ := (mem_Ioc.mp (mem_roughChenPrimes.mp ha).1).2
    have h₂ := (mem_Ioc.mp (mem_roughChenPrimes.mp hb).1).2
    simpa only [ZMod.val_natCast_of_lt (show a<J by omega),ZMod.val_natCast_of_lt (show b<J by omega)] using congrArg ZMod.val he
  have hsum := sum_le_sum hpt
  rw [sum_const,nsmul_eq_mul,←sum_image (f:=w) hinj] at hsum
  have h := hsum.trans (sum_le_univ_sum_of_nonneg hnn)
  change (P.card:ℝ)≤512*∑k,w k
  linarith only [h]

private theorem chen_mixed_sixth_projection {J : ℕ} [NeZero J] (h6 : 6∣J) (f g : ZMod J → ℂ) (n : ℕ) :
    let idx := fun b : ZMod 6 => ((J/6*b.val:ℕ):ZMod J)
    freqPart (univ.image idx) (targetConvolution f g) (n:ZMod J) =
      (∑ b : ZMod 6,ZMod.stdAddChar (b*(n:ZMod 6))*(ZMod.dft f (idx b)*ZMod.dft g (idx b)))/(J:ℂ) := by
  classical
  intro idx
  let d := J/6
  have hj : d*6=J := Nat.div_mul_cancel h6
  have hd : 0<d := by have := NeZero.pos J; omega
  have hlt (b : ZMod 6) : d*b.val<J := hj ▸ Nat.mul_lt_mul_of_pos_left b.val_lt hd
  have hinj : Set.InjOn idx ((univ : Finset (ZMod 6)) : Set (ZMod 6)) := by
    intro b _ c _ h
    have he := congrArg ZMod.val h
    change (((d*b.val:ℕ):ZMod J)).val = (((d*c.val:ℕ):ZMod J)).val at he
    rw [ZMod.val_natCast_of_lt (hlt b),ZMod.val_natCast_of_lt (hlt c)] at he
    exact ZMod.val_injective 6 (Nat.eq_of_mul_eq_mul_left hd he)
  have hchar (b : ZMod 6) : ZMod.stdAddChar (idx b*(n:ZMod J)) = ZMod.stdAddChar (b*(n:ZMod 6)) := by
    have h₁ : idx b*(n:ZMod J) = (((d:ℤ)*b.val*n:ℤ):ZMod J) := by
      change ((d*b.val:ℕ):ZMod J)*(n:ZMod J) = _
      push_cast
      ring
    have h₂ : b*(n:ZMod 6) = (((b.val:ℤ)*n:ℤ):ZMod 6) := by push_cast; rw [ZMod.natCast_zmod_val]
    rw [h₁,h₂,ZMod.stdAddChar_coe,ZMod.stdAddChar_coe]
    congr 1
    have he : (d:ℂ)*6=J := by exact_mod_cast hj
    have hj0 : (J:ℂ) ≠ 0 := NeZero.ne _
    push_cast
    field_simp [hj0]
    rw [←he]; ring
  let F := targetConvolution f g
  let A := univ.image idx
  have hsum : (∑ k : ZMod J, ZMod.stdAddChar (k*(n:ZMod J))*
        (if k∈A then ZMod.dft F k else 0)) =
      ∑ b : ZMod 6, ZMod.stdAddChar (b*(n:ZMod 6))*(ZMod.dft f (idx b)*ZMod.dft g (idx b)) := by
    simp only [mul_ite,mul_zero,←sum_filter,filter_mem_eq_inter,univ_inter]
    dsimp only [A]
    rw [sum_image hinj]
    apply sum_congr rfl
    intro b _
    rw [hchar,target_dft]
  change freqPart A F (n:ZMod J) = _
  rw [freqPart,ZMod.invDFT_apply]
  simp only [smul_eq_mul,hsum]
  rw [div_eq_inv_mul]

/-- The six rational frequencies of the actual nonsymmetric Chen convolution have the same
positive value at every admissible target. -/
noncomputable def chenMixedSixth (x N : ℕ) : ℝ :=
  6*(roughChenPrimes x).card*residueMass (chenLeftReal (J:=36*x+6) x N) (5:ZMod 6)/(36*(x:ℝ)+6)

private theorem chen_true_mixed_sixth {x N n : ℕ} (hn : n%6=4) :
    let J := 36*x+6
    let keep := univ.image (fun b : ZMod 6=>((J/6*b.val:ℕ):ZMod J))
    let F := targetConvolution (circleSegment (J:=J) x x (fun p=>(chenExactProduct N p:ℂ))) (chenDyadicPartner x J)
    freqPart keep F (n:ZMod J)=(chenMixedSixth x N:ℂ) := by
  classical
  intro J keep F
  let l := chenLeftReal (J:=J) x N
  let r (k : ZMod J) : ℝ := if k∈dyadicClasses J x then 1 else 0
  let f := circleSegment (J:=J) x x (fun p=>(chenExactProduct N p:ℂ))
  let g := chenDyadicPartner x J
  let A (a : ZMod 6) : ℂ := residueMass l a
  let B (a : ZMod 6) : ℂ := residueMass r a
  have hJ : x<J := by dsimp [J];omega
  have h6 : 6∣J := ⟨6*x+1,by dsimp only [J];ring⟩
  have hl : (fun k=>(l k:ℂ))=f := by
    funext k;dsimp only [f,l,chenLeftReal,circleSegment];split <;> rfl
  have hr : (fun k=>(r k:ℂ))=g := by
    funext k
    by_cases hk : k∈dyadicClasses J x
    · simp [r,g,chenDyadicPartner,hk,(dyadicClasses_spec hJ k).mp hk]
    · have hh : k.val∉roughChenPrimes x := fun h=>hk ((dyadicClasses_spec hJ k).mpr h)
      simp [r,g,chenDyadicPartner,hk,hh]
  have hA (b : ZMod 6) : ZMod.dft f ((J/6*b.val:ℕ):ZMod J)=ZMod.dft A b := by rw [←hl];exact rational_frequency h6 l b
  have hB (b : ZMod 6) : ZMod.dft g ((J/6*b.val:ℕ):ZMod J)=ZMod.dft B b := by rw [←hr];exact rational_frequency h6 r b
  have hB₀ (a : ZMod 6) : B a=if a=5 then ((roughChenPrimes x).card:ℂ) else 0 := by
    dsimp only [B,r];rw [dyadic_rational_mass hJ];split <;> norm_num
  have hval : (n:ZMod 6)=4 := by apply ZMod.val_injective 6;rw [ZMod.val_natCast];exact hn
  have hc : targetConvolution B A (n:ZMod 6)=((roughChenPrimes x).card:ℂ)*A 5 := by
    rw [hval,targetConvolution,sum_eq_single (5:ZMod 6)]
    · rw [show (4:ZMod 6)-5=5 by decide,hB₀];simp
    · intro b _ hb;rw [hB₀,if_neg hb,zero_mul]
    · simp
  have hfg : targetConvolution A B=targetConvolution B A := by apply ZMod.dft.injective;funext k;rw [target_dft,target_dft,mul_comm]
  have hi := congrFun (ZMod.dft.symm_apply_apply (targetConvolution A B)) (n:ZMod 6)
  rw [ZMod.invDFT_apply] at hi
  simp only [smul_eq_mul,target_dft] at hi
  rw [hfg,hc] at hi
  change freqPart keep (targetConvolution f g) (n:ZMod J)=_
  rw [chen_mixed_sixth_projection h6 f g n]
  simp_rw [hA,hB]
  change _=(chenMixedSixth x N:ℂ)
  dsimp only [chenMixedSixth]
  push_cast
  dsimp only [A,l] at hi
  dsimp only [J]
  push_cast
  linear_combination (6:ℂ)/(36*(x:ℂ)+6)*hi

private theorem chen_mixed_sixth_floor : ∃c : ℝ,0<c ∧ ∀ᶠ x : ℕ in atTop,
    c*(x:ℝ)≤chenMixedSixth x (2*x+2)*(Real.log (x:ℝ))^4 := by
  obtain ⟨a,ha,hc⟩ := chen_forward_dyadic_count
  obtain ⟨T,hT⟩ := eventually_atTop.mp hc
  refine ⟨a^2/20000,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (max 10 T)] with x hx
  let D := 2*x-2
  let N := 2*x+2
  let A := residueMass (chenLeftReal (J:=36*x+6) x N) (5:ZMod 6)
  let P := (roughChenPrimes x).card
  let L := Real.log (x:ℝ)
  have hx' : 10≤x := (le_max_left ..).trans hx
  have hr : (0:ℝ)<x := by exact_mod_cast (show 0<x by omega)
  have hxD : x≤D := by dsimp [D];omega
  have hD : (0:ℝ)<D := by exact_mod_cast (show 0<D by omega)
  have hD₂ : (D:ℝ)≤(x:ℝ)^2 := by exact_mod_cast (show D≤x^2 by apply (Nat.sub_le ..).trans;nlinarith only [hx',Nat.mul_le_mul_right x hx'])
  have hlog := Real.log_le_log hD hD₂
  rw [Real.log_pow] at hlog
  change Real.log (D:ℝ)≤2*L at hlog
  have hs := pow_le_pow_left₀ (Real.log_natCast_nonneg D) hlog 2
  have hmass := chen_left_real_mass (J:=36*x+6) (by omega : 4≤x) (by omega)
  change ((roughChenPrimes D).card:ℝ)≤512*A at hmass
  have hA : 0≤A := by linarith only [hmass,Nat.cast_nonneg (α:=ℝ) (roughChenPrimes D).card]
  have hp := hT x ((le_max_right ..).trans hx)
  have hq := hT D (((le_max_right ..).trans hx).trans hxD)
  have h₁ : a*x≤(P:ℝ)*L^2 := hp
  have h₂ : a*x≤2048*A*L^2 := by
    change Real.log (D:ℝ)^2≤(2*L)^2 at hs
    have hh := mul_le_mul hmass hs (sq_nonneg _) (mul_nonneg (by norm_num) hA)
    linarith only [hh,hq,mul_le_mul_of_nonneg_left (by exact_mod_cast hxD : (x:ℝ)≤D) ha.le]
  have hboth := mul_le_mul h₁ h₂ (mul_nonneg ha.le hr.le) (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  have hJ : 36*(x:ℝ)+6≤42*(x:ℝ) := by
    have hh : (1:ℝ)≤x := by exact_mod_cast (show 1≤x by omega)
    linarith only [hh]
  change a^2/20000*x≤(6*(P:ℝ)*A/(36*(x:ℝ)+6))*L^4
  conv_rhs => rw [div_mul_eq_mul_div]
  rw [le_div_iff₀ (by positivity)]
  have h := mul_le_mul_of_nonneg_left hJ (show 0≤a^2/20000*(x:ℝ) by positivity)
  linarith only [h,hboth,sq_nonneg (a*(x:ℝ))]
noncomputable def chenOuterOffSixth (x n : ℕ) : ℂ :=
  let J := 36*x+6
  let keep := univ.image (fun b : ZMod 6=>((J/6*b.val:ℕ):ZMod J))
  let f := circleSegment (J:=J) x x (fun p=>(chenExactProduct (2*x+2) p:ℂ))
  let g := chenDyadicPartner x J
  chenOuterMajorTarget x (2*x+2) n-freqPart keep (targetConvolution f g) (n:ZMod J)

/-- Except for a power-saving set in each square-root target window, every true exception requires
a negative off-sixth contribution from the original outer divisor rows and the remaining major modes. -/
theorem chen_frozen_outer_off_sixth : ∃c : ℝ,0<c ∧ ∀ᶠ X : ℕ in atTop,
    let x := X/2
    let M := chenMixedSixth x (2*x+2)
    c*(x:ℝ)≤M*(Real.log (x:ℝ))^4 ∧
      (((exceptions X X.sqrt).filter fun n=> -(M/2)<(chenOuterOffSixth x n).re).card:ℝ)*(x:ℝ)^(1/576:ℝ)≤
        3*chenTargetMinorConstant*x.sqrt := by
  classical
  obtain ⟨c,hc,hfloor⟩ := chen_mixed_sixth_floor
  have hlog := (isLittleO_log_rpow_rpow_atTop 4 (by norm_num : 0<(1/1152:ℝ))).bound (half_pos hc)
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hfloor.and ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hlog))
  refine ⟨c,hc,?_⟩
  filter_upwards [chen_frozen_outer_major_bad_count,eventually_ge_atTop (2*(max T 10)+2:ℕ)] with X hbad hX
  intro x M
  have hx : max T 10≤x := by dsimp only [x];omega
  have hx' : 10≤x := (le_max_right ..).trans hx
  have hr : (0:ℝ)<x := by exact_mod_cast (show 0<x by omega)
  obtain ⟨hf,hlog⟩ := hT x ((le_max_left ..).trans hx)
  change c*(x:ℝ)≤M*(Real.log (x:ℝ))^4 at hf
  refine ⟨hf,?_⟩
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (Real.log_natCast_nonneg _) _),
    abs_of_nonneg (Real.rpow_nonneg hr.le _),show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hlog
  have hs : (x:ℝ)^(1-1/1152:ℝ)≤M/2 := by
    apply le_of_mul_le_mul_right (a:=(Real.log (x:ℝ))^4) _ (pow_pos (Real.log_pos (by exact_mod_cast (show 1<x by omega))) 4)
    have h := mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hr.le (1-1/1152:ℝ))
    have hpow : (x:ℝ)^(1-1/1152:ℝ)*(x:ℝ)^(1/1152:ℝ)=x := by rw [←Real.rpow_add hr];norm_num
    linarith only [h,hf,congrArg (fun y : ℝ=>c/2*y) hpow]
  have hsub : ((exceptions X X.sqrt).filter fun n=> -(M/2)<(chenOuterOffSixth x n).re)⊆
      ((exceptions X X.sqrt).filter fun n=>(x:ℝ)^(1-1/1152:ℝ)≤‖chenOuterMajorTarget x (2*x+2) n‖) := by
    intro n hn
    obtain ⟨hne,hneg⟩ := mem_filter.mp hn
    have h6 := (mem_filter.mp hne).2.1
    change -(M/2)<(chenOuterMajorTarget x (2*x+2) n-_).re at hneg
    rw [chen_true_mixed_sixth h6,Complex.sub_re,Complex.ofReal_re] at hneg
    change -(M/2)<(chenOuterMajorTarget x (2*x+2) n).re-M at hneg
    exact mem_filter.mpr ⟨hne,hs.trans ((by linarith only [hneg] : M/2≤(chenOuterMajorTarget x (2*x+2) n).re).trans (Complex.re_le_norm _))⟩
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub)) (Real.rpow_nonneg hr.le _)).trans
    (hbad (2*x+2) le_rfl)

end Conjectures.Goldbach.ChenWindow
