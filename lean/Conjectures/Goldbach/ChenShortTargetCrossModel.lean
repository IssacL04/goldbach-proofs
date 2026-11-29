import Conjectures.Goldbach.ChenShortTargetWheelSeries
import Conjectures.Goldbach.ChenCoprimeShiftProducts
import Batteries.Tactic.OpenPrivate

namespace ChenMainSieve.DensityEstimates
open Finset Filter Conjectures.Goldbach.ChenWindow
open scoped Classical
open private mem_roughChenPrimes from Conjectures.Goldbach.ChenShortTargetWindow
open private boxConv boxConv_on_overlap boxTargets boxWeight boxWeight_nonneg cramer cramer_bounds global_cramer_bounds modelLevel modelNorm model_level_bounds no_small_prime_iff norm_positive normalizedChen normalizer_nonneg overlap pairModel paperCutoff paperSeries paperSeries_floor sieveNormalizer singularConstant singularConstant_pos from Conjectures.Goldbach.ChenCoprimeShiftProducts

/-- A dyadic overlap retains a fixed proportion of its length after removing
the endpoints at which the one-sided Chen sieve is unavailable. -/
theorem chen_cross_interior {N m : ℕ} (hN : 128≤ N) (hm : m∈boxTargets N) :
    ∃ l u : ℕ,N/2+5≤ l ∧ l≤ u ∧ u+2≤ N ∧ N≤ 8*(u-l) ∧
      ∀ p∈Ioc l u,p∈overlap N m ∧ 2≤ m-p := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hm
  change (5*N+3)/4≤ m at h₁
  change m≤ 7*N/4 at h₂
  refine ⟨max (N/2+5) (m-N),min (N-2) (m-(N/2+1)),by omega,by omega,by omega,by omega,?_⟩
  intro p hp
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hp
  exact ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩

theorem chen_cross_sifted_weight {N z m l u : ℕ} (hN : 128≤ N)
    (hsub : ∀ p∈Ioc l u,p∈overlap N m ∧ 2≤ m-p) :
    let T := (Ioc l u).filter (fun p=>p∈roughChenPrimes N ∧ z<(m-p).minFac ∧ z<(m-p+2).minFac)
    (T.card:ℝ)*(sieveNormalizer N*(Real.log N/2))*(modelNorm z)^2 ≤
      boxConv N (normalizedChen N) (fun q=>cramer (z+1) q*cramer (z+1) (q+2)) m := by
  classical
  intro T
  let f := fun p=>normalizedChen N p*(cramer (z+1) (m-p)*cramer (z+1) (m-p+2))
  have hnon (p : ℕ) : 0≤ f p := mul_nonneg (mul_nonneg (normalizer_nonneg N) (boxWeight_nonneg N p))
    (mul_nonneg (cramer_bounds _ _).1 (cramer_bounds _ _).1)
  have hexpand (q : ℕ) (hq : 2≤ q) (hz : z<q.minFac) : cramer (z+1) q=modelNorm z := by
    have htest := (no_small_prime_iff (P:=z+1) hq).2 hz
    unfold cramer modelNorm
    rw [if_pos htest,Nat.add_sub_cancel]
  have hrow (p : ℕ) (hp : p∈T) : (sieveNormalizer N*(Real.log N/2))*(modelNorm z)^2≤ f p := by
    obtain ⟨hi,hr,h₁,h₂⟩ := mem_filter.mp hp
    obtain ⟨hop,hq⟩ := hsub p hi
    obtain ⟨hI,_,hchen,hrough⟩ := mem_roughChenPrimes.mp hr
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hI
    have hp₂ : 2≤ p := by omega
    have hpos : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
    have hlog : Real.log (N:ℝ)/2≤ Real.log p := by
      have hle : N≤ p^2 := by nlinarith [show N≤ 2*p by omega,show 2≤ p by omega]
      have h := Real.log_le_log (by exact_mod_cast (show 0<N by omega) : 0<(N:ℝ)) (by exact_mod_cast hle : (N:ℝ)≤ (p:ℝ)^2)
      rw [Real.log_pow] at h
      norm_num at h
      linarith only [h]
    have hcut : paperCutoff N≤ (p+2).minFac := by
      have hmfac : (p+2).minFac∈(p+2).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd _,by omega⟩
      apply le_trans _ (hrough _ hmfac)
      apply Nat.ceil_mono
      apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤ N by omega))
      norm_num
    have hbox : boxWeight N p=Real.log p := by
      unfold boxWeight
      rw [if_pos ⟨by omega,hu,hchen.2,hcut⟩,ArithmeticFunction.vonMangoldt_apply_prime hchen.1]
    dsimp only [f,normalizedChen]
    rw [hbox,hexpand _ hq h₁,hexpand _ (by omega) h₂,←pow_two]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (normalizer_nonneg _)) (sq_nonneg _)
  have hsize := sum_le_sum hrow
  rw [sum_const,nsmul_eq_mul] at hsize
  rw [boxConv_on_overlap]
  change _≤ ∑p∈overlap N m,f p
  rw [mul_assoc (T.card:ℝ)]
  exact hsize.trans (sum_le_sum_of_subset_of_nonneg (fun p hp=>(hsub p (mem_filter.mp hp).1).1) (fun p _ _=>hnon p))

theorem chen_cross_normalizer_logs :
    ∃ C : ℝ,0<C ∧ ∀ᶠ N : ℕ in atTop, C*Real.log N≤ sieveNormalizer N ∧
      ∀ z : ℕ, 2≤ z → z≤ N → modelNorm z≤ (1/C)*Real.log N := by
  obtain ⟨B,hB,hlog⟩ := global_cramer_bounds
  have hb := zero_lt_one.trans_le hB
  let C : ℝ := 1/(20*B)
  have hc : 0<C := by dsimp [C];positivity
  refine ⟨C,hc,?_⟩
  let t : ℝ := 1/10
  have ht : 0<t := by norm_num [t]
  filter_upwards [(model_level_bounds ht).1.eventually_ge_atTop 2,(model_level_bounds ht).2,
    ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (20*Real.log 2)),
    eventually_ge_atTop (2:ℕ)] with N hz hsize hL hN
  let z := modelLevel t N
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hz₀ : 0<(z:ℝ) := by exact_mod_cast (show 0<z by change 2≤ z at hz;omega)
  have hlogN := Real.log_le_log (by positivity : 0<(N:ℝ)^t/2) hsize.1
  rw [Real.log_div (Real.rpow_pos_of_pos hn _).ne' (by norm_num),Real.log_rpow hn] at hlogN
  change 20*Real.log 2≤ Real.log (N:ℝ) at hL
  have hhalf : Real.log N/20≤ Real.log z := by dsimp only [t] at hlogN;linarith only [hlogN,hL]
  constructor
  · change C*Real.log N≤ modelNorm z
    dsimp only [C]
    field_simp [hb.ne']
    nlinarith only [hhalf,(hlog z hz).1]
  · intro y hy hyN
    have he : B≤ 1/C := by dsimp only [C];field_simp [hb.ne'];linarith
    exact (hlog y hy).2.trans (mul_le_mul he (Real.log_le_log (by exact_mod_cast (show 0<y by omega)) (by exact_mod_cast hyN))
      (Real.log_natCast_nonneg _) (one_div_nonneg.mpr hc.le))

private theorem chen_cross_mass_arithmetic (X S σ c C K L B t sn d ρ v : ℝ)
    (hx : 0≤ X) (hσ : 0<σ) (hS : σ≤ S) (hc : 0<c) (hC : 0<C) (hK : 0<K)
    (hL : 0<L) (hB : 0≤ B) (ht : 0≤ t) (hρ : 0≤ ρ)
    (hCL : C*L≤ sn) (hBL : B≤ (1/C)*L) (hd : X≤ 8*d)
    (hr : ρ*(c*d/L^2)≤ t+K*(X/L^13)) (hw : t*(sn*(L/2))*B^2≤ v)
    (hseries : S/4≤ ρ*B^2) (hsmall : 64*K≤ c*C^2*σ*L^9) :
    (c*C/128)*X*S≤ v := by
  let w := C*L^2*B^2/2
  have hw₀ : 0≤ w := by dsimp only [w];positivity
  have hW : t*w≤ v := by
    apply le_trans _ hw
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCL (by positivity : 0≤ L/2)) ht
    simpa only [w] using (show t*(C*L^2*B^2/2)≤ t*(sn*(L/2))*B^2 from by
      nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg B)])
  have hleft : (c*C/16)*X*(ρ*B^2)≤ (ρ*(c*d/L^2))*w := by
    calc _ = (ρ*(c*(X/8)/L^2))*w := by dsimp only [w];field_simp [hL.ne'];ring
         _ ≤ _ := by gcongr;linarith only [hd]
  have herr : K*(X/L^13)*w≤ (c*C*σ/128)*X := by
    have hB' := pow_le_pow_left₀ hB hBL 2
    calc _ ≤ K*(X/L^13)*(C*L^2*((1/C)*L)^2/2) := by dsimp only [w];gcongr
         _ = (K/(2*C*L^9))*X := by field_simp [hC.ne',hL.ne'] <;> ring
         _ ≤ _ := by
           apply mul_le_mul_of_nonneg_right _ hx
           apply (div_le_iff₀ (by positivity)).mpr
           nlinarith only [hsmall]
  have hser := mul_le_mul_of_nonneg_left hseries (show 0≤ (c*C/16)*X by positivity)
  have he := mul_le_mul_of_nonneg_right hr hw₀
  have hfloor := mul_le_mul_of_nonneg_left hS (show 0≤ (c*C/128)*X by positivity)
  dsimp only [w] at *
  nlinarith only [hleft,hW,he,herr,hser,hfloor]

/-- A true Chen weight convolved with the two-shift Cramér model has a
pointwise lower bound on the entire central box. The constant is independent
of the sufficiently small model exponent. -/
theorem chen_cross_model_pointwise :
    ∃ A c : ℝ,0<A ∧ 0<c ∧ ∀ {a : ℝ},0<a → a≤ A → ∀ᶠ N : ℕ in atTop,
    ∀ m∈boxTargets N,m%6=4 →
      c*(m:ℝ)*(paperSeries m+1)≤ boxConv N (normalizedChen N) (pairModel N a) m := by
  classical
  obtain ⟨D,hD,c,K,hc,hK,hcount⟩ := chen_power_wheel_interval_mass
  obtain ⟨C,hC,hnormal⟩ := chen_cross_normalizer_logs
  let σ := singularConstant
  have hσ : 0<σ := singularConstant_pos
  let A : ℝ := min 1 (1/(D:ℝ))
  let c₀ : ℝ := c*C*σ/(256*(σ+1))
  have hD₀ : 0<(D:ℝ) := by exact_mod_cast hD
  refine ⟨A,c₀,lt_min zero_lt_one (by positivity),by dsimp only [c₀];positivity,?_⟩
  intro a ha haA
  let b := a^4
  have hb : 0<b := pow_pos ha 4
  have ha₁ : a≤ 1 := haA.trans (min_le_left ..)
  have hba : b≤ a := by simpa only [pow_one] using pow_le_pow_of_le_one ha.le ha₁ (by decide : 1≤ 4)
  have hbD : b*(D:ℝ)≤ 1 := (le_div_iff₀ hD₀).mp (hba.trans (haA.trans (min_le_right ..)))
  have hnlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hcount,hnormal,chen_power_wheel_series_floor hb,(model_level_bounds hb).1.eventually_ge_atTop 4,
    (model_level_bounds hb).2,hnlog.eventually_ge_atTop (max 1 (64*K/(c*C^2*σ))),eventually_ge_atTop (128:ℕ)]
      with N hcount hnormal hseries hz hsize hlog hN
  intro m hbox hmod
  let z := modelLevel b N
  let L := Real.log (N:ℝ)
  let ρ := chenTargetWheelRatio m z
  have hN₁ : (1:ℝ)≤ N := by exact_mod_cast (show 1≤ N by omega)
  have hx := zero_lt_one.trans_le hN₁
  have hL₁ : 1≤ L := (le_max_left ..).trans hlog
  have hL := zero_lt_one.trans_le hL₁
  have hzN : z≤ N := by
    have hh : (z:ℝ)≤ (N:ℝ) := hsize.2.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN₁ (hba.trans ha₁))
    exact_mod_cast hh
  have hpow : z^D≤ N := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg z) hsize.2 D
    rw [←Real.rpow_mul_natCast hx.le] at h
    have hh : (z:ℝ)^D≤ (N:ℝ) := h.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN₁ hbD)
    exact_mod_cast hh
  obtain ⟨hl,hu⟩ := mem_Icc.mp hbox
  change (5*N+3)/4≤ m at hl
  change m≤ 7*N/4 at hu
  obtain ⟨l,u,h₁,h₂,h₃,h₄,hsub⟩ := chen_cross_interior hN hbox
  let T := (Ioc l u).filter (fun p=>p∈roughChenPrimes N ∧ z<(m-p).minFac ∧ z<(m-p+2).minFac)
  have hraw := hcount z l u m hz hpow (by omega) hmod h₁ h₂ h₃
  have hweight := chen_cross_sifted_weight (z:=z) hN hsub
  have hd : (N:ℝ)≤ 8*((u:ℝ)-l) := by
    have h : (N:ℝ)≤ ((8*(u-l):ℕ):ℝ) := by exact_mod_cast h₄
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub h₂] using h
  have hsmall : 64*K≤ c*C^2*σ*L^9 := by
    have hh : 64*K/(c*C^2*σ)≤ L := (le_max_right ..).trans hlog
    have hLp : L≤ L^9 := by simpa only [pow_one] using pow_le_pow_right₀ hL₁ (by decide : 1≤ 9)
    have hg := (div_le_iff₀ (by positivity : 0<c*C^2*σ)).mp (hh.trans hLp)
    linarith only [hg]
  have hσm := paperSeries_floor hmod
  have hposρ : 0≤ ρ := by unfold ρ chenTargetWheelRatio;positivity
  have hfinal := chen_cross_mass_arithmetic (N:ℝ) (paperSeries m) σ c C K L (modelNorm z)
    (T.card:ℝ) (sieveNormalizer N) ((u:ℝ)-l) ρ _ hx.le hσ hσm hc hC hK hL (norm_positive _).le
    (Nat.cast_nonneg _) hposρ hnormal.1 (hnormal.2 z (by omega) hzN) hd hraw hweight (hseries m hbox hmod) hsmall
  change (c*C/128)*(N:ℝ)*paperSeries m≤ boxConv N (normalizedChen N) (pairModel N a) m at hfinal
  apply le_trans _ hfinal
  have hmN : (m:ℝ)≤ 2*(N:ℝ) := by exact_mod_cast (show m≤ 2*N by omega)
  have hSer : 0≤ paperSeries m+1 := by linarith only [hσ,hσm]
  have hratio : σ*(paperSeries m+1)≤ (σ+1)*paperSeries m := by linarith only [hσm]
  calc _ ≤ c₀*(2*(N:ℝ))*(paperSeries m+1) := by gcongr
       _ = (c*C*(N:ℝ)/(128*(σ+1)))*(σ*(paperSeries m+1)) := by
         dsimp only [c₀];field_simp [show 0<σ+1 by positivity] <;> ring
       _ ≤ (c*C*(N:ℝ)/(128*(σ+1)))*((σ+1)*paperSeries m) :=
         mul_le_mul_of_nonneg_left hratio (by positivity)
       _ = _ := by field_simp [show 0<σ+1 by positivity] <;> ring

/-- The singular series remains in the unweighted count even on logarithmically
short subintervals of the Chen summand. The saving applies separately to every
central target and to every admissible subinterval of the displayed length. -/
theorem chen_cross_rough_interval_count :
    ∃ A c K : ℝ,0<A ∧ 0<c ∧ 0<K ∧ ∀ {b : ℝ},0<b → b≤A → ∀ᶠ N : ℕ in atTop,
    ∀ m∈boxTargets N,m%6=4 → ∀ l u : ℕ,N/2+5≤l → l≤u → u+2≤N →
    K*(N:ℝ)≤((u:ℝ)-l)*(Real.log N)^9 →
    let z := modelLevel b N
    let T := (Ioc l u).filter (fun p=>p∈roughChenPrimes N ∧ z<(m-p).minFac ∧ z<(m-p+2).minFac)
    c*((u:ℝ)-l)*paperSeries m≤(T.card:ℝ)*(Real.log N)^4 := by
  classical
  obtain ⟨D,hD,c,K,hc,hK,hw⟩ := chen_power_wheel_interval_mass
  obtain ⟨C,hC,hlog⟩ := chen_cross_normalizer_logs
  let σ := singularConstant
  have hσ : 0<σ := singularConstant_pos
  have hD' : 0<(D:ℝ) := by exact_mod_cast hD
  refine ⟨min 1 (1/(D:ℝ)),c*C^2/8,8*K/(c*C^2*σ),lt_min zero_lt_one (by positivity),by positivity,by positivity,?_⟩
  intro b hb hbA
  have hDb := (le_div_iff₀ hD').mp (hbA.trans (min_le_right ..))
  filter_upwards [hw,hlog,chen_power_wheel_series_floor hb,(model_level_bounds hb).1.eventually_ge_atTop 4,
    (model_level_bounds hb).2,eventually_ge_atTop (128:ℕ)] with N hw hlog hS hz hsize hN
  intro m hm hmod l u hl hlu hu hlen z T
  let L := Real.log (N:ℝ)
  let d := (u:ℝ)-l
  let ρ := chenTargetWheelRatio m z
  have hn : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hx := zero_lt_one.trans hn
  have hL : 0<L := Real.log_pos hn
  have hd : 0≤d := sub_nonneg.mpr (by exact_mod_cast hlu)
  have hρ : 0≤ρ := by unfold ρ chenTargetWheelRatio;positivity
  have hzN : z≤N := by
    have h := hsize.2.trans (Real.rpow_le_rpow_of_exponent_le hn.le (hbA.trans (min_le_left ..)))
    rw [Real.rpow_one] at h
    exact_mod_cast h
  have hzD : z^D≤N := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg z) hsize.2 D
    rw [←Real.rpow_mul_natCast hx.le] at h
    have he := h.trans (Real.rpow_le_rpow_of_exponent_le hn.le hDb)
    rw [Real.rpow_one] at he
    exact_mod_cast he
  have hlo := (mem_Icc.mp hm).1
  change (5*N+3)/4 ≤ m at hlo
  have hw' := hw z l u m hz hzD (by omega) hmod hl hlu hu
  change ρ*(c*d/L^2)≤(T.card:ℝ)+K*((N:ℝ)/L^13) at hw'
  have hseries := hS m hm hmod
  change paperSeries m/4≤ρ*(modelNorm z)^2 at hseries
  have hB := hlog.2 z (by omega) hzN
  have hB' : C*modelNorm z≤L := by
    calc _≤C*((1/C)*L) := mul_le_mul_of_nonneg_left hB hC.le
         _=L := by field_simp
  have hscale := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hC.le (norm_positive _).le) hB' 2) hρ
  have hh := mul_le_mul_of_nonneg_right hseries (sq_nonneg C)
  have hm₁ : C^2*paperSeries m/4≤ρ*L^2 := by nlinarith only [hh,hscale]
  have hmain := mul_le_mul_of_nonneg_left hm₁ (mul_nonneg hc.le hd)
  have hr := mul_le_mul_of_nonneg_right hw' (pow_nonneg hL.le 4)
  have he : (ρ*(c*d/L^2))*L^4= c*d*(ρ*L^2) := by field_simp [hL.ne'] <;> ring
  have he' : K*((N:ℝ)/L^13)*L^4=K*(N:ℝ)/L^9 := by field_simp [hL.ne'] <;> ring
  rw [he,add_mul,he'] at hr
  have hlen' : 8*K*(N:ℝ)≤d*L^9*(c*C^2*σ) := by
    apply (div_le_iff₀ (by positivity : 0<c*C^2*σ)).mp
    simpa only [div_mul_eq_mul_div] using hlen
  have herr : K*(N:ℝ)/L^9≤c*C^2*σ*d/8 := by
    apply (div_le_iff₀ (pow_pos hL _)).mpr
    nlinarith only [hlen']
  have hfloor := mul_le_mul_of_nonneg_left (paperSeries_floor hmod)
    (mul_nonneg (mul_nonneg hc.le (sq_nonneg C)) hd)
  change c*C^2*d*σ≤c*C^2*d*paperSeries m at hfloor
  change c*C^2/8*d*paperSeries m≤(T.card:ℝ)*L^4
  nlinarith only [hmain,hr,herr,hfloor]

end ChenMainSieve.DensityEstimates
