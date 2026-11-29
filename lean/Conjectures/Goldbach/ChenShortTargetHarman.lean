import Conjectures.Goldbach.ChenShortTargetWindow
import Batteries.Tactic.OpenPrivate

/-!
# Localized Selberg weights for the Chen short-target window

The left summand belongs to the genuine Chen set. The right summand is tested by
the product of the first and second von Mangoldt weights with a correction for
prime squares. Its divisor expansion uses six terms. The bounds below control
joint periods through `v^71` at scale `v^96`, and give a complementary-divisor
identity for the longer periods.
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

theorem chen_threequarter_joint_period : ∀ᶠ v : ℕ in atTop,∀ q A H M : ℕ,∀ [NeZero q],
    ∀ χ : (ZMod q)ˣ,∀ ξ : ℂ,‖ξ‖=1 → ‖ξ-ZMod.stdAddChar (-(χ:ZMod q))‖≤1/(v:ℝ)^48 →
    v^8≤q → q≤v^32 → 0<M → M≤v^71 → H≤A+1 → v^48≤2*H → H≤v^48 →
    ∀ a c : ℕ→ℂ,(∀ p∈periodPairs M,‖a p.1*c p.2‖≤4) →
    (∑u : Fin (v^96),‖∑i : Fin H,ξ^i.val*periodSum M a c (A+u.val-i.val)‖^2)≤5000000*(v:ℝ)^191 := by
  classical
  filter_upwards [cofactor_short_height,eventually_ge_atTop (2:ℕ)] with v hv hv₂
  intro q A H M _ χ ξ hξ hclose hq hq' hM₀ hM hA hlo hH a c hw
  let T := (v:ℝ)^(1/32:ℝ)
  let s := (v:ℝ)/4
  let b := Nat.log 2 (v^8)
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
  have hQ : Q≤v^8 := Nat.pow_log_le_self 2 (pow_ne_zero _ hv₀.ne')
  have hQ₂ : v^8≤2*Q := by
    have hh := (Nat.lt_pow_succ_log_self (by decide : 1<2) (v^8)).le; rw [pow_succ] at hh; exact hh.trans_eq (Nat.mul_comm ..)
  have hQr : (Q:ℝ)≤(v:ℝ)^8 := by exact_mod_cast hQ
  have hm := hM.trans (hmono 71 100 (by decide))
  have hτ (l : ℕ) (hl : l∈Ioc 0 M) : (l.divisors.card:ℝ)≤T := (hv l ((mem_Ioc.mp hl).2.trans hm)).1
  have hlM : Real.log M≤T := (hv M hm).2
  have hhM : (harmonic M:ℝ)≤2*T := (harmonic_le_one_add_log M).trans (by linarith)
  have hhM₂ : 1+(harmonic (M^2):ℝ)≤4*T := by
    have h := harmonic_le_one_add_log (M^2); rw [Nat.cast_pow,Real.log_pow] at h; norm_num at h; linarith
  have hhQ₂ : (harmonic (Q^2):ℝ)≤2*T := (harmonic_le_one_add_log _).trans (by
    have hh : Q^2≤v^100 := (Nat.pow_le_pow_left hQ 2).trans ((show (v^8)^2=v^16 by ring).le.trans (hmono _ _ (by decide)))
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
    have h : (v:ℝ)^8≤2*(Q:ℝ) := by exact_mod_cast hQ₂
    have hx : (v:ℝ)≤(v:ℝ)^8 := by simpa only [pow_one] using hmon 1 8 (by decide)
    dsimp only [s]; linarith
  have hsq : s^2=(v:ℝ)^2/16 := by dsimp only [s]; ring
  have hH' : (H:ℝ)≤(v:ℝ)^48 := by exact_mod_cast hH
  have hl : (v:ℝ)^48≤2*(H:ℝ) := by exact_mod_cast hlo
  have hqR : (q:ℝ)≤(v:ℝ)^32 := by exact_mod_cast hq'
  have he := chen_twisted_joint_period_mean A (v^96) H M b q χ a c ξ hξ hA 4 T s (by norm_num) hT₀ hs hτ hw
    (hQ.trans hq) (by
      have h₂ : (2:ℝ)^b≤(v:ℝ)^8 := by exact_mod_cast hQ
      calc _ ≤ (v:ℝ)^32*(v:ℝ)^8*(1/(v:ℝ)^48) := by gcongr
           _ ≤ 1 := by rw [mul_one_div,div_le_one (by positivity)]; exact (show (v:ℝ)^32*v^8=(v:ℝ)^40 by ring).le.trans (hmon _ _ (by decide)))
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
    nlinarith only [h₀,hmon 17 96 (by decide)]
  let F := ∑u : Fin (v^96),‖∑i : Fin H,ξ^i.val*periodSum M a c (A+u.val-i.val)‖^2
  change F*s^2≤2*(((v^96:ℕ):ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*Q^2*(C*q)^2*s^2+
      2*(V:ℝ)^2*(4*((v^96:ℕ):ℝ)*(C*(1+(harmonic (M^2):ℝ))*H)^2) at he
  rw [Nat.cast_pow,hsq] at he
  have hn := harmonic_real_nonneg (M^2)
  have hlow : 2*((v:ℝ)^96+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(Q:ℝ)^2*(C*q)^2*((v:ℝ)^2/16)≤
      96*(v:ℝ)^179 := calc
    _ ≤ 2*(3*(v:ℝ)^96)*((v:ℝ)^8)^2*(16*T^2*(v:ℝ)^32)^2*((v:ℝ)^2/16) := by gcongr
    _ = 96*(v:ℝ)^178*T^4 := by ring
    _ ≤ 96*(v:ℝ)^178*(v:ℝ) := by gcongr; exact hTpow 4 (by decide)
    _ = _ := by ring
  have hhi : 2*(V:ℝ)^2*(4*(v:ℝ)^96*(C*(1+(harmonic (M^2):ℝ))*H)^2)≤294912*(v:ℝ)^193 := calc
    _ ≤ 2*(3*T)^2*(4*(v:ℝ)^96*(16*T^2*(4*T)*(v:ℝ)^48)^2) := by gcongr
    _ = 294912*(v:ℝ)^192*T^8 := by ring
    _ ≤ 294912*(v:ℝ)^192*(v:ℝ) := by gcongr; exact hTpow 8 (by decide)
    _ = _ := by ring
  apply le_of_mul_le_mul_right (a:=(v:ℝ)^2/16) _ (by positivity)
  change F*((v:ℝ)^2/16)≤_
  apply he.trans ((add_le_add hlow hhi).trans ?_)
  nlinarith only [hmon 179 193 (by decide),pow_nonneg hrv.le 193]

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

end Conjectures.Goldbach.ChenWindow
