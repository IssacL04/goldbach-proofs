import Conjectures.Goldbach.ChenShortTargetUnbalanced
import Batteries.Tactic.OpenPrivate

/-!
# True Chen primes in shorter logarithmic windows

On the interior of the dyadic window every switched triple belongs to its convolution
box. Trimming the two thin outer strips preserves a fixed fraction of every interval
of length at least a fixed multiple of `x / log(x)^19`.
-/

namespace Conjectures.Goldbach.ChenWindow

open Finset Filter
open scoped BigOperators Classical
open Taske724d7d203de1af512de02c5_chen_triple_switch_aux
open private intervalAlpha intervalAlpha_bounds maskedSeq maskedSeq_bounds maskedSeq_on_interval
  forwardBox_coverage interval_mass switched_raw_interval_refined coreRough coreGood coreShifted
  mediumPrimes forwardTriple chen_weight_on core_triple_bound core_bracket interval_core_balance
  interval_rough_count_twenty interval_medium_count_twenty interval_sieve_scales_twenty coreGood_to_prime
  from Conjectures.Goldbach.ChenShortTargetWindow
open private chenSmallRows chen_smaller_rows_mass chen_smaller_rows_moment chen_support_from_smaller_rows
  from Conjectures.Goldbach.ChenShortTargetUnbalanced

private lemma interval_prime_count_inside (l u : ℕ) {x : ℕ} (hδ : 1 < 1+TSw_delta x)
    (hz : 0 < (Taske724d7d203de1af512de02c5_z x : ℝ)) (hinside : ∀n∈Ioc l u,TSw_core x n) :
    (((Taske724d7d203de1af512de02c5_tripleRaw x).filter (fun n => n∈Ioc l u ∧ (n-2).Prime)).card : ℝ) ≤
      (∑ j ∈ Finset.range (TSw_J x), ∑ n ∈ Finset.Icc 1 (TSw_M x j*TSw_U x j),
        maskedSeq x j (intervalAlpha x j l u) n*(if (n-2).Prime then 1 else 0)) := by
  classical
  let A := (Taske724d7d203de1af512de02c5_tripleRaw x).filter fun n => n∈Ioc l u ∧ (n-2).Prime
  let I (j : ℕ) := Finset.Icc 1 (TSw_M x j*TSw_U x j)
  let J := Finset.range (TSw_J x)
  let f (j n : ℕ) : ℝ := maskedSeq x j (intervalAlpha x j l u) n*(if (n-2).Prime then 1 else 0)
  have hf (j n : ℕ) : 0≤f j n := mul_nonneg (maskedSeq_bounds x j _ (intervalAlpha_bounds x j l u) n).1 (by split <;> norm_num)
  have hpoint (n : ℕ) (hn : n∈A) : 1 ≤ ∑ j ∈ J, (if n∈I j then f j n else 0) := by
    obtain ⟨hraw,hIlu,hp⟩ := Finset.mem_filter.mp hn
    have hc := hinside n hIlu
    obtain ⟨j,hj,hI,hv⟩ := forwardBox_coverage hδ hz hraw hc
    rw [←maskedSeq_on_interval x j l u n (mem_Ioc.mp hIlu).1 (mem_Ioc.mp hIlu).2] at hv
    have hterm : 1 ≤ (if n∈I j then f j n else 0) := by simpa [f,show n∈I j from hI,hp] using hv
    exact hterm.trans (Finset.single_le_sum (f:=fun z => if n∈I z then f z n else 0) (fun j _ => by split <;> first | exact hf j n | rfl) (Finset.mem_range.mpr hj))
  have hB : (A.card:ℝ) ≤ ∑ j ∈ J, ∑ n ∈ I j, f j n := calc
    _ = ∑ _n ∈ A, (1:ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum hpoint
    _ = ∑ j ∈ J, ∑ n ∈ A, (if n∈I j then f j n else 0) := Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      rw [←Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => (Finset.mem_filter.mp hn).2) (fun n _ _ => hf j n)
  exact hB

private theorem interval_switched_inside (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ x : ℕ in atTop, ∀ l u : ℕ, (∀n∈Ioc l u,TSw_core x n) →
      (((Taske724d7d203de1af512de02c5_tripleRaw x).filter (fun n => n∈Ioc l u ∧ (n-2).Prime)).card:ℝ) ≤
        ((Taske724d7d203de1af512de02c5_b3+ε)*Taske724d7d203de1af512de02c5_V (Taske724d7d203de1af512de02c5_w x)) *
          (((Taske724d7d203de1af512de02c5_tripleRaw x).filter fun (n : ℕ) =>
            (l:ℝ)<(n:ℝ)*(1+TSw_delta x) ∧ (n:ℝ)≤(u:ℝ)*(1+TSw_delta x)).card:ℝ) +
          C*x*(Real.log x)^(-(39:ℝ)) := by
  classical
  obtain ⟨C,hC,hs⟩ := chen_masked_switched_upper ε hε
  refine ⟨C,hC,?_⟩
  filter_upwards [hs,eventually_ge_atTop (2:ℕ)] with x hx hx2
  intro l u hinside
  have hp : (1:ℝ)<x := by exact_mod_cast hx2
  have hz : 1≤Taske724d7d203de1af512de02c5_z x := by
    apply Nat.succ_le_iff.mpr
    exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by linarith : (0:ℝ)<x) _)
  have hz' : 0<(Taske724d7d203de1af512de02c5_z x:ℝ) := by exact_mod_cast hz
  have hδ : 1<1+TSw_delta x := lt_add_of_pos_right _ (Real.rpow_pos_of_pos (Real.log_pos hp) _)
  have hB : 0≤(Taske724d7d203de1af512de02c5_b3+ε)*Taske724d7d203de1af512de02c5_V (Taske724d7d203de1af512de02c5_w x) :=
    mul_nonneg (add_nonneg (by unfold Taske724d7d203de1af512de02c5_b3; positivity) hε.le)
      (Taske724d7d203de1af512de02c5_chen_V_bounds_aux_V_pos _).le
  have hrow := hx (fun j => intervalAlpha x j l u) (fun j => intervalAlpha_bounds x j l u)
  have h := (interval_prime_count_inside l u hδ hz' hinside).trans hrow
  have h' := mul_le_mul_of_nonneg_left (interval_mass x l u hδ hz) hB
  linarith only [h,h']

private theorem switched_raw_interval_slack_twenty (η : ℝ) (hη : 0<η) :
    ∃ E : ℝ, 0≤E ∧ ∀ᶠ x : ℕ in atTop, ∀ l u : ℝ, (x:ℝ)/2≤l → l≤u → u≤x →
    (((Taske724d7d203de1af512de02c5_tripleRaw x).filter fun n : ℕ => l<(n:ℝ) ∧ (n:ℝ)≤u).card:ℝ) ≤
      (u-l)*((1+η)*Taske724d7d203de1af512de02c5_C/Real.log x)+(x:ℝ)/(Real.log x)^20*E := by
  obtain ⟨E,hE,h⟩ := switched_raw_interval_refined
  let C := Taske724d7d203de1af512de02c5_C
  have hC : 0<C := Taske724d7d203de1af512de02c5_chen_triple_size_aux_C_pos
  have hg := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (max 1 (E/(η*C)))
  refine ⟨E,hE,?_⟩
  filter_upwards [h,hg] with x h hg
  intro l u hl hu hx
  let L := Real.log (x:ℝ)
  have hL : 1≤L := (le_max_left ..).trans hg
  have hpos := zero_lt_one.trans_le hL
  have hsmall : E≤η*C*L := by
    have hh := (div_le_iff₀ (mul_pos hη hC)).mp ((le_max_right ..).trans hg)
    change E≤L*(η*C) at hh
    simpa only [mul_comm L] using hh
  have he : (u-l)/L^2*E ≤ (u-l)*(η*C/L) := by
    have hmul := mul_le_mul_of_nonneg_left hsmall (sub_nonneg.mpr hu)
    field_simp [hpos.ne']; linarith only [hmul]
  apply (h l u hl hu hx).trans
  change (u-l)*(C/L)+((u-l)/L^2+x/L^20)*E ≤ (u-l)*((1+η)*C/L)+x/L^20*E
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he]

private theorem interval_triple_inside_refined (ε η : ℝ) (hε : 0<ε) (hη : 0<η) :
    ∃ C E : ℝ, 0<C ∧ 0≤E ∧ ∀ᶠ x : ℕ in atTop, ∀ l u : ℕ,
    (x:ℝ)/2≤(l:ℝ) → l≤u → u≤x → (∀n∈Ioc l u,TSw_core x n) →
    (((Taske724d7d203de1af512de02c5_tripleRaw x).filter fun n => n∈Ioc l u ∧ (n-2).Prime).card:ℝ) ≤
      (Taske724d7d203de1af512de02c5_b3+ε)*Taske724d7d203de1af512de02c5_V (Taske724d7d203de1af512de02c5_w x)*
        ((((u:ℝ)-l)+2*x*TSw_delta x)*((1+η)*Taske724d7d203de1af512de02c5_C/Real.log x)+
          (x:ℝ)/(Real.log x)^20*E)+C*x*(Real.log x)^(-(39:ℝ)) := by
  classical
  obtain ⟨C,hC,h⟩ := interval_switched_inside ε hε
  obtain ⟨E,hE,hr⟩ := switched_raw_interval_slack_twenty η hη
  refine ⟨C,E,hC,hE,?_⟩
  filter_upwards [h,hr,eventually_ge_atTop (2:ℕ)] with x hs hr hx
  intro l u hlo hlu hux hinside
  let δ := TSw_delta x
  let L := max ((x:ℝ)/2) ((l:ℝ)/(1+δ))
  let U := min (x:ℝ) ((u:ℝ)*(1+δ))
  have hlog : 0<Real.log (x:ℝ) := Real.log_pos (by exact_mod_cast hx)
  have hd : 0≤δ := (Real.rpow_pos_of_pos hlog _).le
  have hpos : 0<1+δ := by linarith
  have hlu' : (l:ℝ)≤u := by exact_mod_cast hlu
  have hux' : (u:ℝ)≤x := by exact_mod_cast hux
  have hdl : (l:ℝ)/(1+δ)≤l := div_le_self (Nat.cast_nonneg _) (by linarith)
  have hdu : (u:ℝ)≤(u:ℝ)*(1+δ) := le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)
  have hr' := hr L U (le_max_left _ _)
    ((max_le hlo hdl).trans (hlu'.trans (le_min hux' hdu))) (min_le_left _ _)
  let S := (Taske724d7d203de1af512de02c5_tripleRaw x).filter fun n : ℕ =>
    (l:ℝ)<(n:ℝ)*(1+δ) ∧ (n:ℝ)≤(u:ℝ)*(1+δ)
  have hsub : S ⊆ (Taske724d7d203de1af512de02c5_tripleRaw x).filter fun n : ℕ => L<(n:ℝ) ∧ (n:ℝ)≤U := by
    intro n hn
    obtain ⟨hrn,hnl,hnu⟩ := mem_filter.mp hn
    obtain ⟨hn₁,hn₂⟩ := mem_Ioc.mp (mem_filter.mp hrn).1
    have hxr : (x:ℝ)<2*(n:ℝ) := by exact_mod_cast (show x<2*n by omega)
    exact mem_filter.mpr ⟨hrn,max_lt (by linarith) ((div_lt_iff₀ hpos).mpr hnl),
      le_min (by exact_mod_cast hn₂) hnu⟩
  have hb : (u:ℝ)*δ≤x*δ := mul_le_mul_of_nonneg_right hux' hd
  have hc : (l:ℝ)*δ≤x*δ := mul_le_mul_of_nonneg_right (hlu'.trans hux') hd
  have hleft : (l:ℝ)-(x:ℝ)*δ≤(l:ℝ)/(1+δ) := by
    apply (le_div_iff₀ hpos).mpr
    nlinarith only [hc,mul_nonneg (Nat.cast_nonneg x (α:=ℝ)) (sq_nonneg δ)]
  have hwidth : U-L≤((u:ℝ)-l)+2*x*δ := by
    linarith only [min_le_right (x:ℝ) ((u:ℝ)*(1+δ)),le_max_right ((x:ℝ)/2) ((l:ℝ)/(1+δ)),hleft,hb]
  have hB : 0≤(Taske724d7d203de1af512de02c5_b3+ε)*Taske724d7d203de1af512de02c5_V (Taske724d7d203de1af512de02c5_w x) :=
    mul_nonneg (add_nonneg (by unfold Taske724d7d203de1af512de02c5_b3; positivity) hε.le)
      (Taske724d7d203de1af512de02c5_chen_V_bounds_aux_V_pos _).le
  have hraw := ((Nat.cast_le (α:=ℝ)).mpr (card_le_card hsub)).trans hr'
  exact (hs l u hinside).trans (add_le_add (mul_le_mul_of_nonneg_left (hraw.trans
    (add_le_add (mul_le_mul_of_nonneg_right hwidth (div_nonneg
      (mul_nonneg (by linarith) Taske724d7d203de1af512de02c5_chen_triple_size_aux_C_pos.le) hlog.le)) le_rfl)) hB) le_rfl)

private theorem interval_sieve_scales_twentyone : ∀ᶠ x : ℕ in atTop,
    let L := Real.log (x:ℝ)
    1≤L ∧ L^21≤(x:ℝ) ∧ TSw_delta x≤1/L^20 ∧
    (((largeSquares x (Taske724d7d203de1af512de02c5_z x-1)).card:ℝ)≤x/L^21) ∧
    (∀ n : ℕ, 21≤n → ((x+2:ℕ):ℝ)*(Real.log ((x+2:ℕ):ℝ))^(-(n:ℝ))≤2*x/L^21) ∧
    (x:ℝ)*L^(-(39:ℝ))≤x/L^21 := by
  have hl := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (1:ℝ)
  have hr := (isLittleO_log_rpow_rpow_atTop 21 (by norm_num : (0:ℝ)<1/8)).bound (by norm_num : (0:ℝ)<1/2)
  have hpow := ((tendsto_rpow_atTop (by norm_num : 0<(1/8:ℝ))).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (2:ℝ)
  filter_upwards [hl,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hr,hpow,
    Taske724d7d203de1af512de02c5_conv_bv_aux_logpow 1 21 zero_lt_one,eventually_ge_atTop (2:ℕ)] with x hL1 hr hpow h3 hx
  intro L
  change 1≤L at hL1
  have hL : 0<L := zero_lt_one.trans_le hL1
  have hxpos : (0:ℝ)<x := by exact_mod_cast (show 0<x by omega)
  have hp3 : L^21≤(x:ℝ) := by
    rw [show (21:ℝ)=((21:ℕ):ℝ) by norm_num,Real.rpow_natCast,Real.rpow_one] at h3
    exact h3
  change ‖L^(21:ℝ)‖≤1/2*‖(x:ℝ)^(1/8:ℝ)‖ at hr
  rw [show (21:ℝ)=((21:ℕ):ℝ) by norm_num,Real.rpow_natCast,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)] at hr
  change 2≤(x:ℝ)^(1/8:ℝ) at hpow
  let Z := Taske724d7d203de1af512de02c5_z x
  have hz := (Nat.le_ceil ((x:ℝ)^(1/8:ℝ)))
  change (x:ℝ)^(1/8:ℝ)≤(Z:ℝ) at hz
  have hz2 : 2≤Z := by exact_mod_cast hpow.trans hz
  have hZ : L^21≤((Z-1:ℕ):ℝ) := by rw [Nat.cast_sub (by omega),Nat.cast_one]; linarith only [hr,hpow,hz]
  have hdec (n : ℕ) (hn : 21≤n) : L^(-(n:ℝ))≤1/L^21 := by
    rw [Real.rpow_neg hL.le,Real.rpow_natCast,one_div]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hL1 hn)
  refine ⟨hL1,hp3,?_,?_,?_,?_⟩
  · change (Real.log (x:ℝ))^(-(20:ℝ))≤1/L^20
    rw [Real.rpow_neg hL.le, show (20:ℝ)=((20:ℕ):ℝ) by norm_num, Real.rpow_natCast,one_div]
  · have hc := (Nat.cast_le (α:=ℝ)).mpr (largeSquares_card x (Z-1) (by omega))
    exact (hc.trans Nat.cast_div_le).trans (div_le_div_of_nonneg_left hxpos.le (by positivity) hZ)
  · intro n hn
    have hplus := Real.log_le_log hxpos (show (x:ℝ)≤((x+2:ℕ):ℝ) by exact_mod_cast (show x≤x+2 by omega))
    have hpow' := Real.rpow_le_rpow_of_nonpos hL hplus (neg_nonpos.mpr (Nat.cast_nonneg n))
    have hx' : ((x+2:ℕ):ℝ)≤2*x := by exact_mod_cast (show x+2≤2*x by omega)
    exact (mul_le_mul hx' (hpow'.trans (hdec n hn)) (Real.rpow_nonneg (hL.le.trans hplus) _) (by positivity)).trans_eq (by ring)
  · exact (mul_le_mul_of_nonneg_left (hdec 39 (by decide)) hxpos.le).trans_eq (by ring)

private theorem switched_inside_budget {L X W δ v K b c E R : ℝ}
    (hL : 1≤L) (hX : 0≤X) (hδ : δ≤1/L^20) (hv : 0≤v) (hK : 0≤K)
    (hv' : v≤K/L) (hb : 0≤b) (hc : 0≤c) (hE : 0≤E) (hδ0 : 0≤δ) :
    b*v*((W+2*X*δ)*(c/L)+X/L^20*E)+R*(X/L^21) ≤
    b*v*(c*W/L)+(2*b*K*c+b*K*E+5+R)*(X/L^21) := by
  have hLp : 0<L := zero_lt_one.trans_le hL
  have hsmall : X*δ ≤ X/L^20 := (mul_le_mul_of_nonneg_left hδ hX).trans_eq (by ring)
  have h₁ : b*v*(X*δ)*(c/L) ≤ b*K*c*(X/L^21) := calc
    _ ≤ b*(K/L)*(X/L^20)*c := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hv' hb)
      hsmall (mul_nonneg hX hδ0) (by positivity)) (div_le_self hc hL) (by positivity) (by positivity)
    _ = _ := by field_simp [hLp.ne']
  have h₂ : b*v*(X/L^20)*E ≤ b*K*E*(X/L^21) := calc
    _ ≤ b*(K/L)*(X/L^20)*E := by gcongr
    _ = _ := by field_simp [hLp.ne']
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  nlinarith only [h₁,h₂, show 0≤X*(L^21)⁻¹ by positivity]

private theorem interval_core_count_inside : ∃ c K : ℝ, 0<c ∧ 0<K ∧ ∀ᶠ x : ℕ in atTop,
    ∀ l u : ℕ, x/2+5≤l → l≤u → u≤x → (∀n∈Ioc l u,TSw_core x n) →
      c*((u:ℝ)-l)/(Real.log x)^2 ≤ (((Ioc l u)∩coreGood x).card:ℝ)+K*x/(Real.log x)^21 := by
  classical
  let s := Taske724d7d203de1af512de02c5_slack
  let a := Taske724d7d203de1af512de02c5_a1
  let a₂ := Taske724d7d203de1af512de02c5_a2
  let b := Taske724d7d203de1af512de02c5_b3
  let c₃ := Taske724d7d203de1af512de02c5_C
  have hs : 0<s := by norm_num [s,Taske724d7d203de1af512de02c5_slack]
  have hs1 : 0<1-s := by norm_num [s,Taske724d7d203de1af512de02c5_slack]
  have hs2 : 0<1-2*s := by norm_num [s,Taske724d7d203de1af512de02c5_slack]
  have hs' : 1-s≤1 := by linarith only [hs]
  have hspos : 0≤1+s := by linarith only [hs]
  have ha : 0<a := by
    unfold a Taske724d7d203de1af512de02c5_a1 Taske724d7d203de1af512de02c5_slack
    apply div_pos (mul_pos (by positivity) (Real.log_pos (by norm_num))) (by norm_num)
  have ha₂ : 0≤a₂ := by
    unfold a₂ Taske724d7d203de1af512de02c5_a2 Taske724d7d203de1af512de02c5_slack
    exact div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))) (by norm_num)
  have hb : 0<b := by dsimp only [b,Taske724d7d203de1af512de02c5_b3]; positivity
  have hc₃ : 0≤c₃ := Taske724d7d203de1af512de02c5_chen_numeric.1
  obtain ⟨κ,hκ,hV⟩ := Taske724d7d203de1af512de02c5_chen_V_bounds
  obtain ⟨C₁,hC₁,hfirst⟩ := interval_rough_count_twenty (s*a) (mul_pos hs ha)
  obtain ⟨C₂,hC₂,hsecond⟩ := interval_medium_count_twenty
  obtain ⟨C₃,E,hC₃,hE,hthird⟩ := interval_triple_inside_refined (s*b) s (mul_pos hs hb) hs
  let U := (1+s)*κ*3/(1-2*s)
  let B := (1+s)*b
  let D := (1+s)^3*b*c₃*3/(8*(1-s)*(1-2*s))
  let K₃ := 2*B*U*((1+s)*c₃)+B*U*E+5+C₃
  have hU : 0≤U := by dsimp only [U]; positivity
  have hB : 0≤B := mul_nonneg hspos hb.le
  have hK₃ : 0<K₃ := by dsimp only [K₃]; positivity
  have hbr := core_bracket s a a₂ b c₃ hs.le hs1 hs' hs2 hspos ha₂ hb.le hc₃
    Taske724d7d203de1af512de02c5_chen_numeric.2.1 Taske724d7d203de1af512de02c5_chen_numeric.2.2
  refine ⟨κ/100,2*C₁+C₂+K₃/2+1,by positivity,by positivity,?_⟩
  filter_upwards [hV,hfirst,hsecond,hthird,interval_sieve_scales_twentyone,interval_sieve_scales_twenty,eventually_ge_atTop (12:ℕ)] with x hv hfirst hsecond hthird herr herr20 hx
  intro l u hfloor hlu hux hinside
  let L := Real.log (x:ℝ)
  let W := (u:ℝ)-l
  let V := Taske724d7d203de1af512de02c5_V (Taske724d7d203de1af512de02c5_z x)
  let v := Taske724d7d203de1af512de02c5_V (Taske724d7d203de1af512de02c5_w x)
  let I := Ioc l u
  let P : ℝ := (I∩coreRough x).card
  let M := ∑ p ∈ mediumPrimes x, ((I∩coreShifted x p).card:ℝ)
  let T : ℝ := (I∩forwardTriple x).card
  let G : ℝ := (I∩coreGood x).card
  let r := (x:ℝ)/L^21
  obtain ⟨hL1,_,hδ,hQ,_,h39⟩ := herr
  obtain ⟨_,_,_,_,hend,_⟩ := herr20
  have hL : 0<L := zero_lt_one.trans_le hL1
  have hr : 0≤r := by dsimp only [r]; positivity
  have hW : 0≤W := sub_nonneg.mpr (by exact_mod_cast hlu)
  have hV0 : 0≤V := (Taske724d7d203de1af512de02c5_chen_V_bounds_aux_V_pos _).le
  have hv0 : 0≤v := (Taske724d7d203de1af512de02c5_chen_V_bounds_aux_V_pos _).le
  have hscale (n : ℕ) (hn : 20≤n) :
      ((x+2:ℕ):ℝ)*(Real.log ((x+2:ℕ):ℝ))^(-(n:ℝ))≤(2*r)*L := (hend n hn).trans_eq (by dsimp only [r]; field_simp [hL.ne']; ring)
  have hfirst' := hfirst l u hfloor hlu hux
  change (a-s*a)*W*V-C₁*_*_≤P*L at hfirst'
  have hp : (1-s)*a*W*V/L≤P+2*C₁*r := by
    apply (div_le_iff₀ hL).mpr
    have he := mul_le_mul_of_nonneg_left (hscale 20 (by decide)) hC₁.le
    change C₁*(((x+2:ℕ):ℝ)*(Real.log ((x+2:ℕ):ℝ))^(-(20:ℝ)))≤_ at he
    linarith only [hfirst',he]
  have hsecond' := hsecond l u hfloor hlu hux
  change M*L≤(1+s)*a₂*W*V+C₂*_*_ at hsecond'
  have hm : M≤(1+s)*a₂*W*V/L+2*C₂*r := by
    apply le_of_mul_le_mul_right (a:=L) _ hL
    calc M*L ≤ (1+s)*a₂*W*V+(2*C₂*r)*L := by
           have he := mul_le_mul_of_nonneg_left (hscale 20 (by decide)) hC₂.le
           change C₂*(((x+2:ℕ):ℝ)*(Real.log ((x+2:ℕ):ℝ))^(-(20:ℝ)))≤_ at he
           linarith only [hsecond',he]
         _ = ((1+s)*a₂*W*V/L+2*C₂*r)*L := by field_simp [hL.ne']
  have htset : I∩forwardTriple x=(Taske724d7d203de1af512de02c5_tripleRaw x).filter fun n => n∈Ioc l u ∧ (n-2).Prime := by
    ext n; simp only [I,forwardTriple,mem_filter,mem_inter]; tauto
  have hhalf : (x:ℝ)/2≤(l:ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    exact_mod_cast (show x≤l*2 by omega)
  have ht := hthird l u hhalf hlu hux hinside
  rw [←htset,show Taske724d7d203de1af512de02c5_b3+s*b=B by dsimp only [B,b]; ring] at ht
  have hv' : v≤U/L := hv.2.trans_eq (by dsimp only [U,L,s]; rw [div_div])
  have hδ0 : 0≤TSw_delta x := (Real.rpow_pos_of_pos hL _).le
  have hect := switched_inside_budget (W:=W) hL1 (Nat.cast_nonneg (α:=ℝ) x) hδ hv0 hU hv' hB (mul_nonneg hspos hc₃) hE hδ0 (R:=C₃)
  have htail := mul_le_mul_of_nonneg_left h39 hC₃.le
  have ht' : T≤B*v*(((1+s)*c₃)*W/L)+K₃*r := by
    change T≤B*v*((W+2*x*TSw_delta x)*((1+s)*c₃/L)+(x:ℝ)/L^20*E)+C₃*x*L^(-(39:ℝ)) at ht
    apply ht.trans
    apply le_trans _ hect
    linarith only [htail]
  have hmain := core_triple_bound s b c₃ κ L W V v (B*v*(((1+s)*c₃)*W/L)) (((1+s)*c₃)*W/L)
    hs1 hs2 hspos hb.le hc₃ hL hW hV0 hv0 le_rfl le_rfl hv.1 hv.2
  have ht'' : T≤D*W*V/L+K₃*r := ht'.trans (add_le_add (hmain.trans_eq (by dsimp only [D]; ring)) le_rfl)
  have hsq : (((I∩largeSquares x (Taske724d7d203de1af512de02c5_z x-1)).card):ℝ)≤r :=
    ((Nat.cast_le (α:=ℝ)).mpr (card_le_card inter_subset_right)).trans hQ
  have hw := chen_weight_on x (by omega) I
  have hwr : 2*P≤2*G+M+T+2*r := by
    have hn : 2*P≤2*G+M+T+2*(((I∩largeSquares x (Taske724d7d203de1af512de02c5_z x-1)).card):ℝ) := by
      dsimp only [P,G,M,T]; exact_mod_cast hw
    linarith only [hn,hsq]
  have hh := interval_core_balance hs1 hs' hκ hL hW hv.1 hbr hp hm ht'' hwr
  apply hh.trans_eq
  dsimp only [r]; ring


theorem chen_primes_in_log_nineteen_intervals : ∃ c K : ℝ, 0<c ∧ 0<K ∧ ∀ᶠ x : ℕ in atTop,
    ∀ l u : ℕ, x/2+5≤l → l≤u → u+2≤x → K*x≤((u:ℝ)-l)*(Real.log x)^19 →
    c*((u:ℝ)-l) ≤ ((Ioc l u∩roughChenPrimes x).card:ℝ)*(Real.log x)^2 := by
  classical
  obtain ⟨c,D,hc,hD,h⟩ := interval_core_count_inside
  have hzinf : Tendsto Taske724d7d203de1af512de02c5_z atTop atTop :=
    tendsto_nat_ceil_atTop.comp ((tendsto_rpow_atTop (by norm_num : 0<(1/8:ℝ))).comp tendsto_natCast_atTop_atTop)
  let K := max 16 (4*D/c)
  have hK1 : (16:ℝ)≤K := le_max_left ..
  have hK2 : 4*D/c≤K := le_max_right ..
  refine ⟨c/4,K,by positivity,by linarith,?_⟩
  filter_upwards [h,hzinf.eventually_ge_atTop 4,interval_sieve_scales_twenty,eventually_ge_atTop (20:ℕ)] with x hx hz hs hx20
  intro l u hfloor hlu hux hsize
  let L := Real.log (x:ℝ)
  let W := (u:ℝ)-l
  let δ := TSw_delta x
  let m := ⌈(x:ℝ)*δ⌉₊+2
  change 1≤L ∧ L^20≤x ∧ δ≤1/L^20 ∧ _ at hs
  obtain ⟨hL1,hXL,hd,_⟩ := hs
  have hL := zero_lt_one.trans_le hL1
  have hd0 : 0≤δ := (Real.rpow_pos_of_pos hL _).le
  have hX : (0:ℝ)≤x := by positivity
  have hmlo : (x:ℝ)*δ ≤ (m:ℝ) := (Nat.le_ceil _).trans (by dsimp [m];push_cast;linarith)
  have hmhi : (m:ℝ)≤4*((x:ℝ)/L^20) := by
    have hr : 1≤(x:ℝ)/L^20 := (le_div_iff₀ (by positivity)).mpr (by simpa using hXL)
    have hv : (x:ℝ)*δ≤x/L^20 := (mul_le_mul_of_nonneg_left hd hX).trans_eq (by ring)
    have hd' := Nat.ceil_lt_add_one (show 0≤(x:ℝ)*δ from mul_nonneg hX hd0)
    dsimp [m]; push_cast; linarith
  have hp20 : L^19 ≤ L^20 := pow_le_pow_right₀ hL1 (by decide)
  have hw : 16*(x:ℝ)≤W*L^19 := (mul_le_mul_of_nonneg_right hK1 hX).trans hsize
  have hW : 0≤W := sub_nonneg.mpr (by exact_mod_cast hlu)
  have hmwidth : 4*(m:ℝ)≤W := by
    have hh := hw.trans (mul_le_mul_of_nonneg_left hp20 hW)
    have h' : (16*(x:ℝ))/L^20≤W := (div_le_iff₀ (by positivity)).mpr hh
    calc
      4*(m:ℝ) ≤ 4*(4*((x:ℝ)/L^20)) := mul_le_mul_of_nonneg_left hmhi (by norm_num)
      _ = 16*x/L^20 := by ring
      _ ≤ W := h'
  have h4m : l+4*m≤u := by exact_mod_cast (show (l:ℝ)+4*m≤u by dsimp [W] at hmwidth; linarith)
  let a := l+2+m
  let b := u+2-m
  have hab : a≤b := by dsimp [a,b]; omega
  have hbU : b≤x := by dsimp [b]; omega
  have hbr : (b:ℝ)=(u:ℝ)+2-m := by
    dsimp [b]; rw [Nat.cast_sub (by omega)]; push_cast; rfl
  have har : (a:ℝ)=(l:ℝ)+2+m := by dsimp [a];push_cast;ring
  have hinside (n : ℕ) (hn : n∈Ioc a b) : TSw_core x n := by
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hn
    have hl : (x:ℝ)≤2*l := by exact_mod_cast (show x≤2*l by omega)
    have hnlo : (a:ℝ)<n := by exact_mod_cast hlo
    have hnhi : (n:ℝ)≤b := by exact_mod_cast hhi
    have hu : (u:ℝ)+2≤x := by exact_mod_cast hux
    change (x:ℝ)/2*(1+δ)<n ∧ (n:ℝ)≤(x:ℝ)/(1+δ)
    constructor
    · nlinarith only [hnlo,har,hl,hmlo,mul_nonneg hX hd0]
    · apply (le_div_iff₀ (by linarith : 0<1+δ)).mpr
      have hnx : (n:ℝ)≤x := by exact_mod_cast hhi.trans hbU
      nlinarith only [hnhi,hbr,hu,hmlo,mul_le_mul_of_nonneg_right hnx hd0]
  have hmass := hx a b (by dsimp [a];omega) hab hbU hinside
  have hcnt : (Ioc a b∩coreGood x).card≤(Ioc l u∩roughChenPrimes x).card := by
    apply card_le_card_of_injOn (fun n => n-2)
    · intro n hn
      obtain ⟨hi,hg⟩ := mem_inter.mp hn
      obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hi
      change n-2∈Ioc l u∩roughChenPrimes x
      exact mem_inter.mpr ⟨mem_Ioc.mpr ⟨by dsimp [a] at hlo; omega,by dsimp [b] at hhi; omega⟩, coreGood_to_prime hz hx20 hg⟩
    · intro n hn k hk he
      have h₁ := (mem_Ioc.mp (mem_inter.mp hn).1).1
      have h₂ := (mem_Ioc.mp (mem_inter.mp hk).1).1
      dsimp [a] at h₁ h₂; change n-2=k-2 at he; omega
  let G : ℝ := (Ioc l u∩roughChenPrimes x).card
  have hcntR : ((Ioc a b∩coreGood x).card:ℝ) ≤ G := Nat.cast_le.mpr hcnt
  have hhalf : W/2≤(b:ℝ)-a := by dsimp [W] at hmwidth ⊢; linarith
  have hG : c*(W/2)/L^2≤G+D*x/L^21 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhalf hc.le) (sq_nonneg L)).trans
      (hmass.trans (add_le_add hcntR le_rfl))
  have hsize' : (4*D/c)*(x:ℝ)≤W*L^19 := (mul_le_mul_of_nonneg_right hK2 hX).trans hsize
  have hsmall : D*x/L^21≤(c/4)*W/L^2 := by
    have ht := mul_le_mul_of_nonneg_left hsize' hc.le
    rw [show c*(4*D/c*(x:ℝ))=4*D*x by field_simp [hc.ne']] at ht
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg L)]
  change c/4*W≤G*L^2
  apply (div_le_iff₀ (sq_pos_of_pos hL)).mp
  simp only [div_eq_mul_inv] at hG hsmall ⊢
  linarith only [hG,hsmall]

theorem chen_unbalanced_pair_window_nineteen : ∃ a k : ℝ,0<a ∧ 0<k ∧ ∀ᶠ b : ℕ in atTop,
    ∀ X H : ℕ,10*b≤X → X≤H^2 → H≤b/2 →
      Real.log (X:ℝ)≤2*Real.log ((5*b:ℕ):ℝ) →
      k*X≤(b:ℝ)*(Real.log X)^19 → k*((5*b:ℕ):ℝ)≤(H:ℝ)*(Real.log ((5*b:ℕ):ℝ))^19 →
      a*(H:ℝ)≤(((Icc X (X+H)).filter (fun n=>Nat.mod n 6=4 ∧ ∃ p q : ℕ,chen p ∧ chen q ∧ p+q=n)).card:ℝ) := by
  classical
  obtain ⟨c,k,hc,hk,hcount⟩ := chen_primes_in_log_nineteen_intervals
  obtain ⟨C,hC,hsecond⟩ := chen_smaller_rows_moment
  obtain ⟨T,hT⟩ := eventually_atTop.mp hcount
  refine ⟨(c^2/4)^2/(25*C),k,by positivity,hk,?_⟩
  filter_upwards [hsecond,eventually_ge_atTop (max T 20)] with b hsecond hb
  intro X H hX hH hHb hlog hbig hsmall
  let P := Ioc (X-4*b) (X-3*b)∩roughChenPrimes X
  have h₁ : ((X-3*b:ℕ):ℝ)-((X-4*b:ℕ):ℝ)=b := by
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)];push_cast;ring
  have hfirst := hT X (by omega) (X-4*b) (X-3*b) (by omega) (by omega) (by omega) (h₁ ▸ hbig)
  rw [h₁] at hfirst
  have htwo (p : ℕ) (hp : p∈P) : c*H≤(((Ioc (X-p) (X+H-p))∩roughChenPrimes (5*b)).card:ℝ)*(Real.log ((5*b:ℕ):ℝ))^2 := by
    have hi := mem_Ioc.mp (mem_inter.mp hp).1
    have h₂ : ((X+H-p:ℕ):ℝ)-((X-p:ℕ):ℝ)=H := by
      rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)];push_cast;ring
    have h := hT (5*b) (by omega) (X-p) (X+H-p) (by omega) (by omega) (by omega) (h₂ ▸ hsmall)
    rwa [h₂] at h
  have hm := chen_smaller_rows_mass X b H P rfl hX c hc hfirst htwo
  have hHp : 0<H := by
    by_contra! he
    have hh : H=0 := by omega
    rw [hh] at hH
    norm_num at hH
    omega
  exact chen_support_from_smaller_rows X b H c C hc hC (by omega) hHp hlog hm (hsecond X H hX hH (by omega))

private theorem unbalanced_scale_nineteen (k : ℝ) (hk : 1≤k) (T : ℕ) :
    ∀ᶠ X : ℕ in atTop,∃ b : ℕ,T≤b ∧ 10*b≤X ∧
    Real.log (X:ℝ)≤2*Real.log ((5*b:ℕ):ℝ) ∧ k*X≤(b:ℝ)*(Real.log X)^19 ∧
    ∀ H : ℕ, (10*2^19*k^2)*(X:ℝ)≤(H:ℝ)*(Real.log X)^38 →
      k*((5*b:ℕ):ℝ)≤(H:ℝ)*(Real.log ((5*b:ℕ):ℝ))^19 := by
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (20*k)
  filter_upwards [hlog,eventually_ge_atTop ((T+2)^2),
    Taske724d7d203de1af512de02c5_conv_bv_aux_logpow (1/2) 19 (by norm_num)] with X hlog hXT hsmall
  rw [show (19:ℝ)=((19:ℕ):ℝ) by norm_num,Real.rpow_natCast,←Real.sqrt_eq_rpow] at hsmall
  let L := Real.log (X:ℝ)
  let w := k*(X:ℝ)/L^19
  let b := ⌈w⌉₊
  have hXT' : (T+2:ℝ)^2≤(X:ℝ) := by exact_mod_cast hXT
  have hL : 1≤L := by change 20*k≤L at hlog;linarith
  have hLp : 0<L^19 := pow_pos (by linarith) _
  have hx : 0<(X:ℝ) := by nlinarith only [hXT',Nat.cast_nonneg T (α:=ℝ),sq_nonneg (T:ℝ)]
  have hs := Real.sq_sqrt hx.le
  have hsw : Real.sqrt (X:ℝ)≤w := by
    apply (le_div_iff₀ hLp).mpr
    calc _ ≤ Real.sqrt (X:ℝ)*Real.sqrt (X:ℝ) := mul_le_mul_of_nonneg_left hsmall (Real.sqrt_nonneg _)
         _ = (X:ℝ) := by nlinarith only [hs]
         _ ≤ _ := le_mul_of_one_le_left hx.le hk
  have ht : (T+2:ℝ)≤Real.sqrt (X:ℝ) := (Real.le_sqrt (by positivity) hx.le).mpr hXT'
  have hbℓ : w≤(b:ℝ) := Nat.le_ceil _
  have hwb : (b:ℝ)≤2*w := (Nat.ceil_lt_add_one (by linarith : 0≤w)).le.trans (by linarith)
  have hbT : T≤b := by exact_mod_cast (show (T:ℝ)≤b by linarith)
  have hbase : k*(X:ℝ)≤(b:ℝ)*L^19 := (div_le_iff₀ hLp).mp hbℓ
  have hupper : (b:ℝ)*L^19≤2*k*X := by
    have h := mul_le_mul_of_nonneg_right hwb hLp.le
    dsimp only [w] at h
    field_simp [hLp.ne'] at h ⊢
    linarith only [h]
  have hLlarge : 20*k≤L^19 := by
    calc _ ≤ L := hlog
         _ = L*1 := by ring
         _ ≤ L*L^18 := mul_le_mul_of_nonneg_left (one_le_pow₀ hL) (by linarith)
         _ = _ := by ring
  have hbX : 10*b≤X := by
    have h := (mul_le_mul_of_nonneg_left hLlarge (Nat.cast_nonneg b)).trans hupper
    have hr : (10*(b:ℝ))*k≤(X:ℝ)*k := by linarith only [h]
    exact_mod_cast (le_of_mul_le_mul_right hr (by linarith : 0<k))
  have hlogs : L≤2*Real.log ((5*b:ℕ):ℝ) := by
    have hbs : Real.sqrt (X:ℝ)≤((5*b:ℕ):ℝ) := by push_cast;linarith only [hsw,hbℓ,Nat.cast_nonneg b (α:=ℝ)]
    have hl := Real.log_le_log hx ((Real.sqrt_le_iff).mp hbs).2
    rwa [Real.log_pow,Nat.cast_ofNat] at hl
  refine ⟨b,hbT,hbX,hlogs,hbase,?_⟩
  intro H hH
  let S := Real.log ((5*b:ℕ):ℝ)
  have hh := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.log_natCast_nonneg X) hlogs 19) (Nat.cast_nonneg H)
  change (H:ℝ)*L^19≤(H:ℝ)*(2*S)^19 at hh
  have hpow : L^19*L^19=L^38 := by ring
  have h₁ : 10*2^19*k^2*(X:ℝ)≤(H:ℝ)*L^19*L^19 := by rw [mul_assoc (H:ℝ),hpow];exact hH
  have h₃ := mul_le_mul_of_nonneg_left hupper (show 0≤5*2^19*k by positivity)
  rw [mul_pow] at hh
  have h₄ := mul_le_mul_of_nonneg_right hh hLp.le
  have hcompare : (k*(5*(b:ℝ)))*L^19*2^19≤((H:ℝ)*S^19)*L^19*2^19 := by
    linarith only [h₁,h₃,h₄]
  have h' := le_of_mul_le_mul_right hcompare (by positivity : 0<(2:ℝ)^19)
  simpa only [Nat.cast_mul,Nat.cast_ofNat,S] using le_of_mul_le_mul_right h' hLp

theorem chen_positive_in_log_power_thirtyeight_windows : ∃ c K : ℝ,0<c ∧ 0<K ∧ ∀ᶠ X : ℕ in atTop,
    ∀ H : ℕ,X≤H^2 → H≤X → K*(X:ℝ)≤(H:ℝ)*(Real.log X)^38 →
      c*(H:ℝ)≤(((Icc X (X+H)).filter (fun n=>Nat.mod n 6=4 ∧ ∃ p q : ℕ,chen p ∧ chen q ∧ p+q=n)).card:ℝ) := by
  obtain ⟨a,k,ha,hk,hnarrow⟩ := chen_unbalanced_pair_window_nineteen
  obtain ⟨d,J,hd,hJ,hwide⟩ := chen_positive_in_log_power_thirtysix_windows
  obtain ⟨T,hT⟩ := eventually_atTop.mp hnarrow
  let k' := max 1 (max k (2*J))
  have h₁ : 1≤k' := le_max_left ..
  have h₂ : k≤k' := (le_max_left ..).trans (le_max_right ..)
  have h₃ : 2*J≤k' := (le_max_right ..).trans (le_max_right ..)
  have hk' : 0<k' := by linarith
  refine ⟨min a d,10*2^19*k'^2,lt_min ha hd,by positivity,?_⟩
  filter_upwards [unbalanced_scale_nineteen k' h₁ T,hwide, (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1:ℝ)] with X hx hwide hL
  obtain ⟨b,hb,hbX,hl,hbig,hs⟩ := hx
  intro H hH hHX hsize
  by_cases hn : H≤b/2
  · exact (mul_le_mul_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg H)).trans
      (hT b hb X H hbX hH hn hl ((mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg X)).trans hbig)
        ((mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg _)).trans (hs H hsize)))
  · have hbH : (b:ℝ)≤2*H := by exact_mod_cast (show b≤2*H by omega)
    have hJX := (mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg X)).trans hbig
    have h := mul_le_mul_of_nonneg_right hbH (pow_nonneg (Real.log_natCast_nonneg X) 19)
    exact (mul_le_mul_of_nonneg_right (min_le_right ..) (Nat.cast_nonneg H)).trans
      (hwide H hH hHX ((by linarith only [hJX,h] : J*(X:ℝ)≤(H:ℝ)*(Real.log X)^19).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by decide : (19:ℕ)≤36)) (Nat.cast_nonneg _))))

theorem chen_log_power_thirtyeight_window_exceptions : ∃ η K : ℝ, 0<η ∧ 0<K ∧ ∀ᶠ X : ℕ in atTop,
    ∀ H : ℕ, X≤H^2 → H≤X → K*X≤(H:ℝ)*(Real.log X)^38 →
      ((exceptions X H).card:ℝ)≤(1/6-η)*(H:ℝ) := by
  classical
  obtain ⟨c,K,hc,hK,h⟩ := chen_positive_in_log_power_thirtyeight_windows
  obtain ⟨t,ht⟩ := exists_nat_ge (2/c)
  refine ⟨c/2,K,by positivity,hK,?_⟩
  filter_upwards [h,eventually_ge_atTop (t^2)] with X hx htX
  intro H hH hHX hsize
  let P (n : ℕ) := ∃ p q : ℕ, chen p ∧ chen q ∧ p+q=n
  let E := (Icc X (X+H)).filter fun n => Nat.mod n 6=4
  let G := E.filter P
  have hsplit : G.card+(exceptions X H).card=E.card := by
    simpa only [G,E,exceptions,filter_filter] using card_filter_add_card_filter_not (s:=E) P
  have hcap : E.card≤(range (H/6+1)).card := by
    apply card_le_card_of_injOn (fun n => (n-X)/6)
    · intro n hn
      have hi := mem_Icc.mp (mem_filter.mp hn).1
      exact mem_range.mpr (by change (n-X)/6<H/6+1; omega)
    · intro a ha b hb he
      obtain ⟨hai,ha4⟩ := mem_filter.mp ha
      obtain ⟨hbi,hb4⟩ := mem_filter.mp hb
      have haX := (mem_Icc.mp hai).1
      have hbX := (mem_Icc.mp hbi).1
      change Nat.mod a 6=4 at ha4
      change Nat.mod b 6=4 at hb4
      change a%6=4 at ha4; change b%6=4 at hb4
      change (a-X)/6=(b-X)/6 at he
      omega
  rw [card_range] at hcap
  have hcard : 6*(E.card:ℝ)≤(H:ℝ)+6 := by exact_mod_cast (show 6*E.card≤H+6 by omega)
  have hg := hx H hH hHX hsize
  have hmass : c*H≤(G.card:ℝ) := by simpa only [G,E,filter_filter,P] using hg
  have hsplit' : (G.card:ℝ)+(exceptions X H).card=E.card := by exact_mod_cast hsplit
  have htH : t≤H := (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp (htX.trans hH)
  have herr : 2≤(H:ℝ)*c := (div_le_iff₀ hc).mp (ht.trans (by exact_mod_cast htH))
  linarith only [hcard,hmass,hsplit',herr]

end Conjectures.Goldbach.ChenWindow
