import Conjectures.Goldbach.ChenCoprimeShiftProducts
import Batteries.Tactic.OpenPrivate

/- The genuine shifted and unshifted Cramér comparisons use one physical
high-pass operator. The remaining analytic problem is the mean square of its
presieved bilinear Fourier peaks on fixed input blocks. -/
namespace ChenMainSieve.DensityEstimates
open Finset Filter
open private densityRegion densityKernel densityIntegral tripleDensity density_integral_eq density_integrable density_region_compact density_coordinates triple_density_normalizer subpower_coefficients physical_kernel_mass small_power_eventually smoothedWeight shortArcKernel farey_indices_card paperCutoff switchedPair boundedSieveRow switched_bounded_divisors triplePenalty tripleLambda cramer rawModelDifference roughModelDifference proper_power_discrepancy_cost fourierOn modelArgument preArgument model_edge_height smoothDenominator smooth_denominator_bounded beta_sieve_height paperPreSieve from Conjectures.Goldbach.ChenCoprimeShiftProducts

open MeasureTheory in
private theorem local_density_ratio (N n m : ℕ) (a : ℝ) (ht : Real.log n ≤ Real.log m)
    (hL : 0 < Real.log (N:ℝ)) (hlo : 9/10*Real.log N ≤ Real.log n) :
    tripleDensity N n a ≤ (1+5*(Real.log m-Real.log n)/Real.log N)*tripleDensity N m a := by
  let L:=Real.log (N:ℝ)
  let s:=Real.log (n:ℝ)
  let t:=Real.log (m:ℝ)
  let G:=5*(t-s)/L
  have hG:0 ≤ G := div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ht)) hL.le
  have f (hi:Bool) : densityIntegral N n a hi ≤ (1+G)*densityIntegral N m a hi := by
    rw [density_integral_eq hi hL hlo,density_integral_eq hi hL (hlo.trans ht),←integral_const_mul]
    apply setIntegral_mono_on (density_integrable hi hL hlo) ((density_integrable hi hL (hlo.trans ht)).const_mul _) (density_region_compact a hi).measurableSet
    intro u hu
    let x:=u 0*u 1
    let b:=(u 0+u 1)*L
    obtain ⟨hx,hy,_,_,hu'⟩:=density_coordinates hu
    have hx₀ : 0 < x := mul_pos hx hy
    have hb : L/5 ≤ s-b := by
      have hb' := mul_le_mul_of_nonneg_right hu' hL.le
      dsimp only [s,b,L] at *; linarith only [hlo,hb',hL]
    have hsg : 0 < s-b := (div_pos hL (by norm_num)).trans_le hb
    have htg : 0 < t-b := hsg.trans_le (sub_le_sub_right ht _)
    have htop : t-b ≤ (1+G)*(s-b) := by
      have hh := mul_le_mul_of_nonneg_left hb hG
      have he : G*(L/5)=t-s := by dsimp only [G]; field_simp [show L≠0 from hL.ne'] <;> ring
      linarith only [hh,he]
    change (x*(s-b))⁻¹ ≤ (1+G)*(x*(t-b))⁻¹
    rw [←div_eq_mul_inv,←one_div,div_le_div_iff₀ (mul_pos hx₀ hsg) (mul_pos hx₀ htg),one_mul]
    exact (mul_le_mul_of_nonneg_left htop hx₀.le).trans_eq (by ring)
  have hf:=f false
  have hg:=f true
  change densityIntegral N n a false/2+densityIntegral N n a true ≤ (1+G)*(densityIntegral N m a false/2+densityIntegral N m a true)
  linarith only [hf,hg]

/-- A Lipschitz bound for the inverse density normalizing the switched three-prime
convolution. The constant is the same one bounding the inverse by K log N. -/
theorem local_triple_density_lipschitz (N : ℕ) (a K : ℝ) (hK:0 ≤ K)
    (hL:0 < Real.log (N:ℝ)) (hlo : ∀n∈Ioc (N/2) N,9/10*Real.log N ≤ Real.log n)
    (hden : ∀n∈Ioc (N/2) N,0 < (tripleDensity N n a)⁻¹ ∧ (tripleDensity N n a)⁻¹ ≤ K*Real.log N)
    (hmono : MonotoneOn (fun n=>(tripleDensity N n a)⁻¹) (Set.Ioc (N/2) N)) :
    ∀ n∈Ioc (N/2) N,∀ m∈Ioc (N/2) N,|(tripleDensity N n a)⁻¹-(tripleDensity N m a)⁻¹| ≤
      (10*K/N)*|(n:ℝ)-m| := by
  have ordered (n m:ℕ) (hn:n∈Ioc (N/2) N) (hm:m∈Ioc (N/2) N) (hle:n ≤ m) :
      |(tripleDensity N n a)⁻¹-(tripleDensity N m a)⁻¹| ≤ (10*K/N)*|(n:ℝ)-m| := by
    have hn₀ : (0:ℝ) < n := by exact_mod_cast (Nat.zero_le _).trans_lt (mem_Ioc.mp hn).1
    have hm₀ := hn₀.trans_le (by exact_mod_cast hle : (n:ℝ) ≤ m)
    have hN₀ := hn₀.trans_le (by exact_mod_cast (mem_Ioc.mp hn).2 : (n:ℝ) ≤ N)
    have hh : (N:ℝ) ≤ 2*n := by exact_mod_cast (show N ≤ 2*n by have := (mem_Ioc.mp hn).1; omega)
    have hlog := Real.log_le_log hn₀ (by exact_mod_cast hle : (n:ℝ) ≤ m)
    have hlog' : Real.log m-Real.log n ≤ 2*((m:ℝ)-n)/N := calc
      _ = Real.log ((m:ℝ)/n) := (Real.log_div hm₀.ne' hn₀.ne').symm
      _  ≤  (m:ℝ)/n-1 := Real.log_le_sub_one_of_pos (div_pos hm₀ hn₀)
      _ = 2*((m:ℝ)-n)/(2*n) := by field_simp <;> ring
      _  ≤  _ := div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (sub_nonneg.mpr (by exact_mod_cast hle))) hN₀ hh
    let L:=Real.log (N:ℝ)
    let Δ:=Real.log (m:ℝ)-Real.log n
    let C:=1+5*Δ/L
    have hw := local_density_ratio N n m a hlog hL (hlo n hn)
    have hd₁ : 0 < tripleDensity N n a := inv_pos.mp (hden n hn).1
    have hd₂ : 0 < tripleDensity N m a := inv_pos.mp (hden m hm).1
    have hc : (tripleDensity N m a)⁻¹ ≤ C*(tripleDensity N n a)⁻¹ := by
      rw [←div_eq_mul_inv,←one_div,div_le_div_iff₀ hd₂ hd₁,one_mul]; exact hw
    have hδ : 0 ≤ Δ := sub_nonneg.mpr hlog
    have hcoef : 0 ≤ 5*Δ/L := div_nonneg (mul_nonneg (by norm_num) hδ) hL.le
    have hm' := hmono (mem_Ioc.mp hn) (mem_Ioc.mp hm) hle
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hm'),abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hle))]
    calc _  ≤  (5*Δ/L)*(tripleDensity N n a)⁻¹ := by dsimp only [C] at hc; linarith only [hc]
         _  ≤  (5*Δ/L)*(K*L) := mul_le_mul_of_nonneg_left (hden _ hn).2 hcoef
         _ = 5*K*Δ := by field_simp [show L≠0 from hL.ne'] <;> ring
         _  ≤  5*K*(2*((m:ℝ)-n)/N) := mul_le_mul_of_nonneg_left hlog' (mul_nonneg (by norm_num) hK)
         _ = _ := by ring
  intro n hn m hm
  rcases le_total n m with h|h
  · exact ordered n m hn hm h
  · rw [abs_sub_comm (tripleDensity N n a)⁻¹,abs_sub_comm (n:ℝ)]; exact ordered m n hm hn h

/-- Commuting a slowly varying weight through a centered, compactly supported finite
smoothing kernel costs its first moment, with the summation domain unchanged. -/
theorem short_smoothing_commutator (T n : ℕ) (S : Finset ℕ) (k f : ℕ→ℂ)
    (w : ℕ→ℝ) (L F : ℝ) (hL:0≤L) (hF:0≤F) (hf : ∀m∈S,‖f m‖≤F)
    (hw : ∀m∈S,|w m-w n|≤L*|(m:ℝ)-n|) :
    ‖(∑m∈S,∑j∈range (2*T+1),if m+j=n+T then ((w m:ℂ)*f m)*k j else 0)-
     (w n:ℂ)*(∑m∈S,∑j∈range (2*T+1),if m+j=n+T then f m*k j else 0)‖≤
      (L*T*F)*∑j∈range (2*T+1),‖k j‖ := by
  classical
  let E (m j:ℕ):ℂ:=if m+j=n+T then ((w m:ℂ)-w n)*f m*k j else 0
  have he : (∑m∈S,∑j∈range (2*T+1),if m+j=n+T then ((w m:ℂ)*f m)*k j else 0)-
     (w n:ℂ)*(∑m∈S,∑j∈range (2*T+1),if m+j=n+T then f m*k j else 0)=
        ∑j∈range (2*T+1),∑m∈S,E m j := by
    rw [mul_sum,←sum_sub_distrib,sum_comm (s:=range (2*T+1))]
    apply sum_congr rfl; intro m _; rw [mul_sum,←sum_sub_distrib]; apply sum_congr rfl; intro j _
    by_cases h:m+j=n+T <;> simp only [E,h,ite_true,ite_false,mul_zero,sub_zero] <;> ring
  have hrow (j:ℕ) (hj:j∈range (2*T+1)): ‖∑m∈S,E m j‖≤(L*T*F)*‖k j‖ := by
    let b:=n+T-j
    have hz (m:ℕ) (hm:m≠b): E m j=0 := by apply ite_eq_right; dsimp only [b] at hm; omega
    by_cases hb:b∈S
    · rw [sum_eq_single_of_mem b hb (fun m _ hm=>hz m hm)]
      by_cases he:b+j=n+T
      · have hj':=mem_range.mp hj
        have hlt : |(b:ℝ)-n|≤T := by
          apply abs_le.mpr; constructor
          · change -((T:ℕ):ℝ)≤(b:ℝ)-n
            have hx : n≤b+T := by omega
            linarith only [(by exact_mod_cast hx : (n:ℝ)≤b+T)]
          · have hx : b≤n+T := by omega
            linarith only [(by exact_mod_cast hx : (b:ℝ)≤n+T)]
        have hu := (hw b hb).trans (mul_le_mul_of_nonneg_left hlt hL)
        dsimp only [E]; rw [ite_eq_left he,norm_mul,norm_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (mul_le_mul hu (hf b hb) (norm_nonneg _) (mul_nonneg hL (Nat.cast_nonneg _))) (norm_nonneg _)
      · rw [show E b j=0 from ite_eq_right he,norm_zero]; positivity
    · rw [sum_eq_zero (fun m hm=>hz m (fun he=>hb (he▸hm))),norm_zero]; positivity
  rw [he,mul_sum]; exact (norm_sum_le ..).trans (sum_le_sum hrow)

open Filter in
set_option maxHeartbeats 1400000 in
/-- The switched normalization commutes, up to a pointwise power saving, with
the very same physical major-arc smoothing used for the von Mangoldt branch. -/
theorem local_switched_density_commutator {δ ρ : ℝ} (hδ : 0<δ) (hδ' : δ<1/30)
    (hρ : 0<ρ) (hρ' : ρ≤1/100) :
    ∀ᶠ N : ℕ in atTop,let R:=⌈(N:ℝ)^ρ⌉₊
      let I:=Ioc (N/2) N
      let w:=fun n=>(tripleDensity N n δ)⁻¹
      ∀ g : ℕ→ℝ,(∀q,|g q|≤1) → ∀ f : ℕ→ℂ,(∀m∈I,‖f m‖≤(N:ℝ)^(ρ/10)) → ∀n∈I,
      ‖smoothedWeight (R^2) (N/R^4) g I (fun m=>(w m:ℂ)*f m) n-
        (w n:ℂ)*smoothedWeight (R^2) (N/R^4) g I f n‖ ≤ (N:ℝ)^(-ρ) := by
  obtain ⟨K,hK,hden⟩:=triple_density_normalizer hδ hδ'
  filter_upwards [hden,subpower_coefficients (show 0<ρ/10 by linarith),small_power_eventually 64 (6*ρ) 1 (by linarith),
    small_power_eventually 2 (9/10) 1 (by norm_num),small_power_eventually (20*K) (-9*ρ/5) (-ρ) (by linarith),
    eventually_ge_atTop (4:ℕ)] with N hn hτ hscale hlog hsave hN
  intro R I w g hg f hf n hn'
  let T:=N/R^4
  let Z:=(N:ℝ)^(ρ/10)
  have hn₁ : (1:ℝ)≤N := by exact_mod_cast (by omega : 1≤N)
  have hnR := zero_lt_one.trans_le hn₁
  have hL := Real.log_pos (by exact_mod_cast (by omega : 1<N) : (1:ℝ)<N)
  have hR : (N:ℝ)^ρ≤R := Nat.le_ceil _
  have hposR : (0:ℝ)<R := (Real.rpow_pos_of_pos hnR _).trans_le hR
  have hr₀ : 0<R := by exact_mod_cast hposR
  have hR' : (R:ℝ)≤2*(N:ℝ)^ρ := by
    have h:=Nat.ceil_lt_add_one (Real.rpow_nonneg hnR.le ρ)
    have h₁:=Real.one_le_rpow hn₁ hρ.le
    change (R:ℝ)<_ at h; linarith
  have hR₆ : R^6≤N := by
    have h:=pow_le_pow_left₀ hposR.le hR' 6
    rw [mul_pow,←Real.rpow_mul_natCast hnR.le] at h; rw [Real.rpow_one] at hscale
    exact_mod_cast (show (R:ℝ)^6≤N by have he : ρ*(6:ℕ)=6*ρ := by push_cast; ring
                                      rw [he] at h; norm_num at h; linarith)
  have hQT : R^2≤T := (Nat.le_div_iff_mul_le (pow_pos hr₀ 4)).mpr (by simpa only [←pow_add] using hR₆)
  have hZ : 0<Z := Real.rpow_pos_of_pos hnR _
  have hker:=physical_kernel_mass hQT g hg hZ.le (fun q hq=>(hτ q ((mem_Icc.mp hq).2.trans (hQT.trans (Nat.div_le_self ..)))).2)
  have low (m:ℕ) (hm:m∈I) : 9/10*Real.log N≤Real.log m := by
    rw [←Real.log_rpow hnR]; apply Real.log_le_log (Real.rpow_pos_of_pos hnR _)
    rw [Real.rpow_one] at hlog
    have h := (mem_Ioc.mp hm).1
    have hh : (N:ℝ)≤2*m := by exact_mod_cast (show N≤2*m by omega)
    linarith
  have hwt:=local_triple_density_lipschitz N δ K hK.le hL low hn.1 hn.2
  have hc:=short_smoothing_commutator T n I (shortArcKernel (R^2) T g) f w (10*K/N) Z
    (by positivity) hZ.le hf (fun m hm=>hwt m hm n hn')
  have hT : (T:ℝ)*(R:ℝ)^4≤N := by exact_mod_cast (Nat.div_mul_le_self N (R^4))
  change _≤_ at hc
  apply hc.trans
  calc _ ≤ (10*K/N*T*Z)*(2*Z*(R^2:ℕ)) := mul_le_mul_of_nonneg_left hker (by positivity)
       _ ≤ (20*K*Z^2)/(R:ℝ)^2 := by
          apply (le_div_iff₀ (sq_pos_of_pos hposR)).mpr
          calc _ = (20*K*Z^2/N)*((T:ℝ)*(R:ℝ)^4) := by push_cast;ring
               _ ≤ (20*K*Z^2/N)*N := mul_le_mul_of_nonneg_left hT (by positivity)
               _ = _ := by field_simp [hnR.ne']
       _ ≤ (20*K*Z^2)/((N:ℝ)^ρ)^2 := div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos (Real.rpow_pos_of_pos hnR _)) (pow_le_pow_left₀ (Real.rpow_nonneg hnR.le _) hR 2)
       _ = (20*K)*(N:ℝ)^(-9*ρ/5) := by
          dsimp only [Z]; rw [←Real.rpow_mul_natCast hnR.le,←Real.rpow_mul_natCast hnR.le,mul_div_assoc,←Real.rpow_sub hnR]; congr 2; push_cast; ring
       _ ≤ _ := hsave

noncomputable def shortIntervalSmooth (T : ℕ) (I : Finset ℕ) (k f : ℕ→ℂ) (n : ℕ) : ℂ :=
  ∑m∈I,∑j∈range (2*T+1),if m+j=n+T then f m*k j else 0

noncomputable def shortIntervalHighpass (T : ℕ) (I : Finset ℕ) (k f : ℕ→ℂ) (n : ℕ) : ℂ :=
  f n-shortIntervalSmooth T I k f n

private theorem local_smooth_sub (T:ℕ) (I:Finset ℕ) (k f b : ℕ→ℂ) (n:ℕ) :
    shortIntervalSmooth T I k (fun n=>f n-b n) n=shortIntervalSmooth T I k f n-shortIntervalSmooth T I k b n := by
  unfold shortIntervalSmooth; rw [←sum_sub_distrib]; apply sum_congr rfl; intro m _
  rw [←sum_sub_distrib]; apply sum_congr rfl; intro j _
  by_cases h:m+j=n+T <;> simp only [h,ite_true,ite_false,sub_zero,sub_mul]

private theorem local_smooth_mass (T n : ℕ) (S : Finset ℕ) (k f : ℕ→ℂ)
    (P : ℝ) (hP:0≤P) (hk:∀j∈range (2*T+1),‖k j‖≤P) :
    ‖shortIntervalSmooth T S k f n‖≤P*∑m∈S,‖f m‖ := by
  classical
  have row (m:ℕ) (hm:m∈S) : ‖∑j∈range (2*T+1),if m+j=n+T then f m*k j else 0‖≤P*‖f m‖ := by
    let b:=n+T-m
    have hz (j:ℕ) (hj:j≠b): (if m+j=n+T then f m*k j else 0)=0 := by apply ite_eq_right; dsimp only [b] at hj; omega
    by_cases hj:b∈range (2*T+1)
    · rw [sum_eq_single_of_mem b hj (fun j _ hne=>hz j hne)]
      split
      · rw [norm_mul,mul_comm]; exact mul_le_mul_of_nonneg_right (hk _ hj) (norm_nonneg _)
      · rw [norm_zero]; positivity
    · rw [sum_eq_zero (fun j hh=>hz j (fun he=>hj (he▸hh))),norm_zero]; positivity
  rw [mul_sum]; exact (norm_sum_le ..).trans (sum_le_sum row)

private theorem local_smooth_difference (T n:ℕ) (I:Finset ℕ) (k f b : ℕ→ℂ) (P : ℝ) (hP:0≤P) (hk:∀j∈range (2*T+1),‖k j‖≤P) :
    ‖shortIntervalSmooth T I k f n-shortIntervalSmooth T I k b n‖≤P*∑m∈I,‖f m-b m‖ := by
  rw [←local_smooth_sub]; exact local_smooth_mass T n I k (fun m=>f m-b m) P hP hk

/-- The number of Farey frequencies is the only input to this pointwise bound. -/
theorem local_kernel_sum_point {ι : Type*} (S : Finset ι) (Q T : ℕ) (A : ι→ℂ)
    (hA : ∀i∈S,‖A i‖≤1) (hS : S.card≤Q^2) :
    ‖(∑i∈S,A i)/(2*(T:ℂ)+1)‖≤(Q:ℝ)^2/(2*T+1) := by
  let d:ℝ:=2*T+1
  have hd:0<d:=by dsimp only [d]; positivity
  rw [norm_div,show 2*(T:ℂ)+1=(d:ℂ) by simp [d],Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
  apply div_le_div_of_nonneg_right _ hd.le
  apply (norm_sum_le ..).trans; apply (sum_le_sum hA).trans
  simpa only [sum_const,nsmul_eq_mul,mul_one] using (by exact_mod_cast hS : (S.card:ℝ)≤(Q:ℝ)^2)

open Filter in
private theorem local_kernel_sparse_cost {ρ:ℝ} (hρ:0<ρ) (hρ':ρ≤1/100) :
    ∀ᶠ N:ℕ in atTop,let R:=⌈(N:ℝ)^ρ⌉₊
      (R:ℝ)^4/(2*(N/R^4:ℕ)+1)*(N:ℝ)^(2/3:ℝ)≤(N:ℝ)^(-ρ) := by
  filter_upwards [small_power_eventually 256 (8*ρ-1/3) (-ρ) (by linarith),eventually_ge_atTop (1:ℕ)] with N hsave hn
  intro R
  let T:=N/R^4
  have hN₁:(1:ℝ)≤N:=by exact_mod_cast hn
  have hN:=zero_lt_one.trans_le hN₁
  have hR:0<R:=Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hN _)
  have he:(R:ℝ)≤2*(N:ℝ)^ρ := by
    have h:=Nat.ceil_lt_add_one (Real.rpow_nonneg hN.le ρ)
    have hh:=Real.one_le_rpow hN₁ hρ.le
    change (R:ℝ)<_ at h;linarith
  have ht:N≤R^4*(2*T+1):=(Nat.lt_mul_div_succ N (pow_pos hR 4)).le.trans (Nat.mul_le_mul_left _ (by dsimp only [T];omega))
  have ht':(N:ℝ)≤(R:ℝ)^4*(2*(T:ℝ)+1):=by exact_mod_cast ht
  have hrec: (R:ℝ)^4/(2*(T:ℝ)+1)≤(R:ℝ)^8/N := by
    rw [div_le_div_iff₀ (by positivity) hN]
    convert mul_le_mul_of_nonneg_left ht' (by positivity : 0≤(R:ℝ)^4) using 1 <;> ring
  have h₈:=pow_le_pow_left₀ (Nat.cast_nonneg R) he 8
  rw [mul_pow,←Real.rpow_mul_natCast hN.le] at h₈
  calc _ ≤ ((R:ℝ)^8/N)*(N:ℝ)^(2/3:ℝ) := mul_le_mul_of_nonneg_right hrec (by positivity)
       _ ≤ ((2:ℝ)^8*(N:ℝ)^(ρ*8)/N)*(N:ℝ)^(2/3:ℝ) := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by simpa using h₈) hN.le) (by positivity)
       _ = 256*(N:ℝ)^(8*ρ-1/3) := by
          rw [show 8*ρ-1/3=ρ*8+(2/3:ℝ)-1 by ring,Real.rpow_sub hN,Real.rpow_add hN,Real.rpow_one];ring
       _ ≤ _ := hsave

open B13BilateralVaughanReductionProof.BombieriVinogradov.LargeSieve Conjectures.Goldbach.AnalyticLargeSieve_aux in
private theorem local_farey_kernel_point (Q T:ℕ) (g:ℕ→ℝ) (hg:∀q,|g q|≤1) (j:ℕ) :
    ‖shortArcKernel Q T g j‖≤(Q:ℝ)^2/(2*T+1) := by
  unfold shortArcKernel
  apply local_kernel_sum_point _ Q T _ _ (farey_indices_card _)
  intro i _; rw [norm_mul,norm_Ex,mul_one,Complex.norm_real,Real.norm_eq_abs];exact hg _

open Filter in
/-- Globally sparse proper powers become pointwise negligible in both smoothed
physical coefficients at once, even before taking the fixed-block Fourier means. -/
theorem local_rough_smoothing_cost {ρ:ℝ} (hρ:0<ρ) (hρ':ρ≤1/100) :
    ∀ᶠ N:ℕ in atTop,let R:=⌈(N:ℝ)^ρ⌉₊
      ∀ I:Finset ℕ,∀ g:ℕ→ℝ,(∀q,|g q|≤1) → ∀ f b:ℕ→ℂ,
      (∑m∈I,‖f m-b m‖)≤(N:ℝ)^(2/3:ℝ) → ∀n:ℕ,
      ‖smoothedWeight (R^2) (N/R^4) g I f n-smoothedWeight (R^2) (N/R^4) g I b n‖≤(N:ℝ)^(-ρ) := by
  filter_upwards [local_kernel_sparse_cost hρ hρ'] with N hN
  intro R I g hg f b hcost n
  let T:=N/R^4
  let P:ℝ:=(R:ℝ)^4/(2*(T:ℝ)+1)
  have hP:0≤P:=by dsimp [P]; positivity
  have hk (j:ℕ) (_:j∈range (2*T+1)) : ‖shortArcKernel (R^2) T g j‖≤P := by
    apply (local_farey_kernel_point _ _ _ hg j).trans_eq
    dsimp only [P];push_cast;ring
  exact (local_smooth_difference T n I _ f b P hP hk).trans ((mul_le_mul_of_nonneg_left hcost hP).trans hN)

private theorem local_highpass_identity (T n : ℕ) (I : Finset ℕ) (hn:n∈I)
    (k w b c f r : ℕ→ℂ) (hraw:∀m∈I,f m=w m*b m-c m) (M E:ℝ)
    (hc:‖shortIntervalSmooth T I k (fun m=>w m*b m) n-w n*shortIntervalSmooth T I k b n‖≤M)
    (he:‖shortIntervalSmooth T I k f n-shortIntervalSmooth T I k r n‖≤E) :
    ‖(f n-shortIntervalSmooth T I k r n)-(w n*shortIntervalHighpass T I k b n-shortIntervalHighpass T I k c n)‖≤E+M := by
  let S:=shortIntervalSmooth T I k
  let B:=fun m=>w m*b m
  have hsf:S f n=S B n-S c n := by
    rw [←local_smooth_sub]; unfold S shortIntervalSmooth; apply sum_congr rfl; intro m hm
    simp only [hraw m hm,B]
  change ‖(f n-S r n)-(w n*(b n-S b n)-(c n-S c n))‖≤_
  have h:(f n-S r n)-(w n*(b n-S b n)-(c n-S c n))=(S f n-S r n)-(S B n-w n*S b n) := by rw [hsf,hraw n hn]; ring
  rw [h]; exact (norm_sub_le ..).trans (add_le_add he hc)

private noncomputable def commonSwitchInput (N : ℕ) (δ : ℝ) (tri:Bool) (n:ℕ) : ℂ :=
  let A:=paperCutoff N
  let B:=⌈(N:ℝ)^(1/3-δ:ℝ)⌉₊
  let a:=boundedSieveRow N (fun m=>(switchedPair A B m:ℂ))
  let b:=boundedSieveRow N (fun r=>if r.Prime then 1 else 0)
  if tri then ∑m∈n.divisors,if m/m.minFac≤n/m then a m*b (n/m) else 0 else (ArithmeticFunction.vonMangoldt n:ℝ)

private noncomputable def commonSwitchWeight (N : ℕ) (δ : ℝ) (tri:Bool) (n:ℕ) : ℝ :=
  if tri then (tripleDensity N n δ)⁻¹ else 1

open Filter in
set_option maxHeartbeats 1000000 in
/-- Both genuine Cramér residuals are pointwise approximated in the dyadic input
by the same high-pass operator. The switched input is the ordered bounded
semiprime/primality bilinear row, with no exceptional prime cubes. -/
theorem local_genuine_joint_highpass {δ ρ : ℝ} (hδ:0<δ) (hδ':δ<1/30) (hρ:0<ρ) (hρ':ρ≤1/100) :
    ∀ᶠ N:ℕ in atTop,let I:=Ioc (N/2) N
      let R:=⌈(N:ℝ)^ρ⌉₊
      let T:=N/R^4
      ∀ P:ℕ,P≤N → ∀ g:ℕ→ℝ,(∀q,|g q|≤1) → ∀tri:Bool,∀n∈I,
      ‖(rawModelDifference N δ P tri n-smoothedWeight (R^2) T g I (roughModelDifference N δ P tri) n)-
       ((commonSwitchWeight N δ tri n:ℂ)*shortIntervalHighpass T I (shortArcKernel (R^2) T g) (commonSwitchInput N δ tri) n-
        shortIntervalHighpass T I (shortArcKernel (R^2) T g) (fun m=>(cramer P m:ℂ)) n)‖ ≤ 2*(N:ℝ)^(-ρ) := by
  filter_upwards [local_switched_density_commutator hδ hδ' hρ hρ',local_rough_smoothing_cost hρ hρ',
    proper_power_discrepancy_cost hδ hδ',small_power_eventually 16 ((1/3-δ)*3) 1 (by linarith),
    small_power_eventually 2 0 (ρ/10) (by linarith),eventually_ge_atTop (2:ℕ)] with N hc he hpowers hcut hh hN
  intro I R T P hP g hg tri n hn
  let A:=paperCutoff N
  let B:=⌈(N:ℝ)^(1/3-δ:ℝ)⌉₊
  have hN₁:(1:ℝ)≤N:=by exact_mod_cast (by omega : 1≤N)
  have hN₀:=zero_lt_one.trans_le hN₁
  have hAB:A≤B:=Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith : (1/10:ℝ)≤1/3-δ))
  have hBB:8*(B-1)^3<N := by
    have hB':((B-1:ℕ):ℝ)≤(N:ℝ)^(1/3-δ) := by
      have hu:=Nat.ceil_lt_add_one (Real.rpow_nonneg hN₀.le (1/3-δ))
      have hb:1≤B:=Nat.one_le_ceil_iff.mpr (Real.rpow_pos_of_pos hN₀ _)
      rw [Nat.cast_sub hb,Nat.cast_one];change (B:ℝ)<_ at hu;linarith
    have h:=pow_le_pow_left₀ (Nat.cast_nonneg _) hB' 3
    rw [←Real.rpow_mul_natCast hN₀.le] at h;rw [Real.rpow_one] at hcut
    exact_mod_cast (show (8:ℝ)*((B-1:ℕ):ℝ)^3<N by norm_num at h; linarith)
  have hswitch (m:ℕ) (hm:m∈I) : (triplePenalty N A B m:ℂ)=commonSwitchInput N δ true m := by
    obtain ⟨hl,hu⟩:=mem_Ioc.mp hm
    exact switched_bounded_divisors hδ' (by omega) hu hBB hAB
  let w:=commonSwitchWeight N δ tri
  let b:=commonSwitchInput N δ tri
  let c:=fun m=>(cramer P m:ℂ)
  let k:=shortArcKernel (R^2) T g
  have hraw (m:ℕ) (hm:m∈I) : rawModelDifference N δ P tri m=(w m:ℂ)*b m-c m := by
    cases tri
    · simp [rawModelDifference,w,b,c,commonSwitchWeight,commonSwitchInput]
    · change ((tripleLambda N δ m-cramer P m:ℝ):ℂ)=((tripleDensity N m δ)⁻¹:ℝ)*commonSwitchInput N δ true m-c m
      rw [←hswitch m hm]; dsimp only [c,tripleLambda,A,B];push_cast;ring
  have hM:‖shortIntervalSmooth T I k (fun m=>(w m:ℂ)*b m) n-(w n:ℂ)*shortIntervalSmooth T I k b n‖≤(N:ℝ)^(-ρ) := by
    cases tri
    · simp [w,commonSwitchWeight,Real.rpow_nonneg]
    · apply hc g hg _ _ n hn
      intro m hm; rw [show b m=commonSwitchInput N δ true m from rfl,←hswitch m hm,Complex.norm_real,Real.norm_eq_abs]
      have hu:|triplePenalty N A B m|≤2 := by unfold triplePenalty;split_ifs <;> norm_num
      simpa only [Real.rpow_zero,mul_one] using hu.trans (by simpa only [Real.rpow_zero,mul_one] using hh)
  have hE:=he I g hg _ _ (hpowers P hP tri I (fun _ h=>h)) n
  apply (local_highpass_identity T n I hn k (fun m=>(w m:ℂ)) b c _ _ hraw _ _ hM hE).trans_eq
  ring

set_option maxHeartbeats 1000000 in
private theorem local_fourier_error_with_edge {N : ℕ} (S : Finset ℕ) (f v : ℕ→ℂ) (θ E Z : ℝ)
    (hE:0≤E) (hZ:0≤Z) (hs:S⊆Ioc (N/2) N)
    (hi:∀m∈S,m≤N-2 → ‖f m-v m‖≤E) (ho:∀m∈S,N-2 < m → ‖f m-v m‖≤E+Z) :
    ‖fourierOn S f θ-fourierOn S v θ‖≤(S.card:ℝ)*E+2*Z := by
  classical
  rw [show fourierOn S f θ-fourierOn S v θ=fourierOn S (fun m=>f m-v m) θ by simp only [fourierOn,sub_mul,sum_sub_distrib]]
  unfold fourierOn;apply (norm_sum_le ..).trans
  let J:=Ioc (N-2) N
  have hle (m:ℕ) (hm:m∈S): ‖(f m-v m)*Conjectures.Goldbach.AnalyticLargeSieve_aux.Ex (θ*m)‖≤E+(if m∈J then Z else 0) := by
    rw [norm_mul,Conjectures.Goldbach.AnalyticLargeSieve_aux.norm_Ex,mul_one]
    by_cases hh:N-2 < m
    · have hJ:m∈J:=mem_Ioc.mpr ⟨hh,(mem_Ioc.mp (hs hm)).2⟩;simpa only [hJ,ite_true] using ho m hm hh
    · have hJ:m∉J:=fun h=>hh (mem_Ioc.mp h).1;simpa only [hJ,ite_false,add_zero] using hi m hm (by omega)
  apply (sum_le_sum hle).trans
  have hsub:S.filter (fun m=> m∈J)⊆J:=fun m hm=>(mem_filter.mp hm).2
  have hcard:(S.filter (fun m=>m∈J)).card≤2:=(card_le_card hsub).trans (by simp only [J,Nat.card_Ioc];omega)
  rw [sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul]
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard : ((S.filter _).card:ℝ)≤2) hZ)

open Filter in
set_option maxHeartbeats 1200000 in
/-- A block of at most `H` input points can replace the two true residuals by
one common high-pass bilinear system, with a uniform error smaller than the
spectral threshold. This includes the two right endpoints of the shifted input. -/
theorem local_genuine_block_transfer {δ ρ : ℝ} (hδ:0<δ) (hδ':δ<1/30) (hρ:0<ρ) (hρ':ρ≤1/100) :
    ∀ᶠ N:ℕ in atTop,let I:=Ioc (N/2) N
      let R:=⌈(N:ℝ)^ρ⌉₊
      let T:=N/R^4
      ∀ P:ℕ,P≤N → ∀ g:ℕ→ℝ,(∀q,|g q|≤1) → ∀tri:Bool,∀ z:ℕ→ℂ,(∀m∈I,‖z m‖≤(N:ℝ)^(ρ/4)) →
      let x:=modelArgument tri
      let f:=rawModelDifference N δ P tri
      let E:=smoothedWeight (R^2) T g I (roughModelDifference N δ P tri)
      let W:=fun m=>(commonSwitchWeight N δ tri m:ℂ)*shortIntervalHighpass T I (shortArcKernel (R^2) T g) (commonSwitchInput N δ tri) m-
        shortIntervalHighpass T I (shortArcKernel (R^2) T g) (fun j=>(cramer P j:ℂ)) m
      ∀H:ℕ,(N:ℝ)^(1/2:ℝ)≤H → ∀S:Finset ℕ,S⊆I → S.card≤H → ∀θ:ℝ,
      ‖fourierOn S (fun m=>(f (x m)-(if x m∈I then E (x m) else 0))*z m) θ-
        fourierOn S (fun m=>(if x m∈I then W (x m) else 0)*z m) θ‖≤4*H*(N:ℝ)^(-ρ/2) := by
  filter_upwards [local_genuine_joint_highpass hδ hδ' hρ hρ',model_edge_height hδ hδ' (show 0<ρ/4 by linarith),
    eventually_ge_atTop (4:ℕ)] with N hj hedge hN
  intro I R T P hP g hg tri z hz x f E W H hH S hs hc θ
  have hn₁:(1:ℝ)≤N:=by exact_mod_cast (by omega : 1≤N)
  have hn:=zero_lt_one.trans_le hn₁
  let U:=(N:ℝ)^(-ρ/2)
  let Z:=(N:ℝ)^(ρ/2)
  have h₀:0<U:=Real.rpow_pos_of_pos hn _
  have h₁:0<Z:=Real.rpow_pos_of_pos hn _
  let F:=fun m=>(f (x m)-(if x m∈I then E (x m) else 0))*z m
  let V:=fun m=>(if x m∈I then W (x m) else 0)*z m
  have harg (m:ℕ) (hm:m∈I): N/2<x m ∧ x m≤N+2 ∧ x m ≤ m+2 := by
    obtain ⟨hl,hu⟩:=mem_Ioc.mp hm;cases tri <;> dsimp [x,modelArgument] <;> omega
  have hi (m:ℕ) (hm:m∈I) (hx:x m∈I):‖F m-V m‖≤2*U:=by
    dsimp only [F,V];simp only [hx,ite_true,←sub_mul,norm_mul]
    have h:=mul_le_mul (hj P hP g hg tri (x m) hx) (hz m hm) (norm_nonneg _) (by positivity)
    apply h.trans;rw [mul_assoc,←Real.rpow_add hn];apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.rpow_le_rpow_of_exponent_le hn₁;linarith
  have ho (m:ℕ) (hm:m∈I) (hx:x m∉I):‖F m-V m‖≤Z:=by
    dsimp only [F,V];simp only [hx,ite_false,sub_zero,zero_mul,norm_mul]
    have hh:=harg m hm
    apply (mul_le_mul (hedge P hP tri (x m) (mem_Ioc.mpr ⟨hh.1,hh.2.1⟩)) (hz m hm) (norm_nonneg _) (by positivity)).trans_eq
    dsimp only [Z];rw [←Real.rpow_add hn];congr 1;ring
  have inner (m:ℕ) (hm:m∈S) (hb:m≤N-2): ‖F m-V m‖≤2*U := by
    have h:=harg m (hs hm)
    exact hi m (hs hm) (mem_Ioc.mpr ⟨h.1,by omega⟩)
  have outer (m:ℕ) (hm:m∈S) (_:N-2 < m): ‖F m-V m‖≤2*U+Z := by
    by_cases ha:x m∈I
    · exact (hi m (hs hm) ha).trans (le_add_of_nonneg_right h₁.le)
    · exact (ho m (hs hm) ha).trans (le_add_of_nonneg_left (by positivity))
  have hh:=local_fourier_error_with_edge S F V θ (2*U) Z (by positivity) h₁.le hs inner outer
  have hZU:Z≤(H:ℝ)*U := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hH h₀.le)
    dsimp only [U,Z];rw [←Real.rpow_add hn];apply Real.rpow_le_rpow_of_exponent_le hn₁;linarith
  apply hh.trans
  have hsize:=mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc : (S.card:ℝ)≤H) h₀.le
  change _≤4*(H:ℝ)*U;linarith only [hsize,hZU]

open Filter in
/-- Fixed blocks for the exact presieve weights and arithmetic shifts used in the
Cramér transfer. Only the high-pass Vaughan / ordered Type II Fourier peaks
remain after a deterministic `4H N^(-a³/2)` error. -/
theorem local_genuine_presieve_fixed_block {a:ℝ} (ha:0<a) (ha':a<1/30) :
    ∀ᶠ N:ℕ in atTop,let ρ:=a^3
      let I:=Ioc (N/2) N
      let R:=⌈(N:ℝ)^ρ⌉₊
      let P:=⌈(N:ℝ)^a⌉₊
      let T:=N/R^4
      let g:=smoothDenominator R
      ∀tri pre:Bool,let x:=modelArgument tri
        let z:=fun m=>(paperPreSieve N a pre (preArgument tri m):ℂ)
        let E:=smoothedWeight (R^2) T g I (roughModelDifference N a P tri)
        let f:=rawModelDifference N a P tri
        let W:=fun m=>(commonSwitchWeight N a tri m:ℂ)*shortIntervalHighpass T I (shortArcKernel (R^2) T g) (commonSwitchInput N a tri) m-
          shortIntervalHighpass T I (shortArcKernel (R^2) T g) (fun j=>(cramer P j:ℂ)) m
        ∀H:ℕ,(N:ℝ)^(1/2:ℝ)≤H → ∀k:ℕ,let S:=I.filter (fun n=>n/H=k)
          ∀θ:ℝ,‖fourierOn S (fun m=>(f (x m)-(if x m∈I then E (x m) else 0))*z m) θ-
            fourierOn S (fun m=>(if x m∈I then W (x m) else 0)*z m) θ‖≤4*H*(N:ℝ)^(-ρ/2) := by
  let ρ:=a^3
  have hρ:0<ρ:=pow_pos ha _
  have hρ':ρ≤1/100 := (pow_le_pow_left₀ ha.le ha'.le 3).trans (by norm_num)
  filter_upwards [local_genuine_block_transfer ha ha' hρ hρ',beta_sieve_height ha (by linarith) (show 0<ρ/4 by linarith),
    eventually_ge_atTop (4:ℕ)] with N hg hβ hN
  intro ρ' I R P T g tri pre x z E f W H hH k S θ
  have hn₁:(1:ℝ)≤N:=by exact_mod_cast (by omega : 1≤N)
  have hn:=zero_lt_one.trans_le hn₁
  have hP:P≤N:=Nat.ceil_le.mpr (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith : a≤1))
  have hH':0<H:=by exact_mod_cast (Real.rpow_pos_of_pos hn (1/2:ℝ)).trans_le hH
  have hz (m:ℕ) (hm:m∈I):‖z m‖≤(N:ℝ)^(ρ/4) := by
    dsimp only [z];rw [Complex.norm_real,Real.norm_eq_abs];apply hβ
    all_goals obtain ⟨hl,hu⟩:=mem_Ioc.mp hm;cases tri <;> dsimp [preArgument] <;> omega
  have hsub:S⊆Ico (k*H) (k*H+H) := by
    intro n hn;obtain ⟨_,he⟩:=mem_filter.mp hn
    have h₁:=Nat.div_mul_le_self n H
    have h₂:n<n/H*H+H:=Nat.lt_div_mul_add hH'
    rw [he] at h₁ h₂;exact mem_Ico.mpr ⟨h₁,h₂⟩
  have hcard:S.card≤H:=(card_le_card hsub).trans (by simp)
  exact hg P hP g (smooth_denominator_bounded R) tri z hz H hH S (filter_subset ..) hcard θ

end ChenMainSieve.DensityEstimates
