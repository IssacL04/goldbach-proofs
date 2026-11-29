import Conjectures.Goldbach.ChenShortTargetWindow
import Batteries.Tactic.OpenPrivate

/-!
# Dispersion estimates for the Chen short-target window

The moving interval has length `v^48`. The estimate `chen_vaughan_actual_rosser_41` treats the balanced choice
`A = B = v^36` and sieve moduli up to `v^41`.
For `v^30 ≤ A ≤ v^31`, `chen_vaughan_actual_full_level_short_factor`
reaches the full Rosser level. Both estimates use the original shifted
divisibility condition and Vaughan coefficients.

`chen_vaughan_actual_boxes_at_scale` allows the sieve to use the actual
input `x`, with `v ≤ x ≤ 2*v^96`. The intervals `[v^96, 2*v^96]` cover
all sufficiently large inputs. In the balanced box, moduli sharing a
divisor of size at least `v^3` with a common `q ≤ v^100` also admit a
full-level estimate for every real phase.
-/

namespace Conjectures.Goldbach.ChenWindow
noncomputable section
open Finset Filter MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped BigOperators Classical
open MathlibNt.SieveTheory.LinearSieve MathlibNt.SieveTheory.SwitchingPrinciple
open Taske724d7d203de1af512de02c5_chen_triple_switch_aux
open Taske724d7d203de1af512de02c5_chen_A2_upper_aux
open Taske724d7d203de1af512de02c5_chen_A2_upper_aux.A2PerP
open OAI.LargePrimeGaps GoldbachRoughFifth OAI.Problem337
open private actual_band actual_rosser_data ceilStart chenActualQ chenBandPrimes chenOddProduct dilateOuter diluted_norm diluted_products dispersionFactor from Conjectures.Goldbach.ChenShortTargetWindow
open private dispersion_lcm_fiber factor_assignment hyperbolaRowError hyperbolaRowError_fourier mediumCut mediumLevel mediumPrimes multiple_lags odd_product_factors from Conjectures.Goldbach.ChenShortTargetWindow
open private quotientWidth quotient_width_bounds rosserChenCoeff rosser_coeff_height rosser_even_vanish roughLevel roughProduct sharedRow shared_energy_eq sieve_box_scale_outer from Conjectures.Goldbach.ChenShortTargetWindow
open private typeII_energy_dilation from Conjectures.Goldbach.ChenShortTargetWindow

theorem chen_actual_rosser_interval_factor : ∀ᶠ x : ℕ in atTop,
    let Z := Taske724d7d203de1af512de02c5_z x
    let R := Taske724d7d203de1af512de02c5_root x
    let D := roughLevel x
    let w := rosserChenCoeff (Z-1) (R+1) D (chenActualQ x) (mediumLevel x)
    ∀ A T r : ℕ, 0<A → (T-1)*(D/A+1+R)<r → w r ≠ 0 →
      ∃ u v : ℕ,u∈Icc T A ∧ v∈Icc 1 (D/A+1+R) ∧ u*v=r := by
  classical
  filter_upwards [actual_rosser_data] with x hx
  intro Z R D w A T r hA hr hw
  let C := D/A+1
  let B := C+R
  have hC : 0<C := Nat.succ_pos _
  have hB : 0<B := hC.trans_le (Nat.le_add_right _ _)
  have hAC : D ≤ A*C := (Nat.lt_mul_div_succ D hA).le
  have hAB : D ≤ A*B := hAC.trans (Nat.mul_le_mul_left A (Nat.le_add_right C R))
  have hz : 0<Z := hx.1
  have hband := actual_band x hz
  have hprod : chenOddProduct (Z-1)=roughProduct x := by
    dsimp only [Z,roughProduct,chenOddProduct]; rw [Nat.sub_add_cancel hz]
  have hZsq : Z^2 ≤ D := by
    have hZ1 : (1:ℝ) ≤ Z := by exact_mod_cast hz
    have hle : (Z:ℝ)^2 ≤ (Z:ℝ)^Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0 := by
      rw [←Real.rpow_natCast,Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0_eq]
      exact Real.rpow_le_rpow_of_exponent_le hZ1 (by norm_num)
    exact_mod_cast hle.trans (Nat.le_ceil _)
  have hlow (p : ℕ) (hp : p∈(chenOddProduct (Z-1)).primeFactors) : p^2 ≤ D := by
    have h := ((odd_product_factors p (Z-1)).mp hp).2.2
    exact (Nat.pow_le_pow_left (h.trans (Nat.sub_le ..)) 2).trans hZsq
  have hmed (s : ℕ) (hs : s∈chenBandPrimes (Z-1) (R+1)) :
      s ≤ B ∧ mediumLevel x s ≤ A*(B/s) ∧ ∀ p∈(chenActualQ x s).primeFactors,p^2 ≤ mediumLevel x s := by
    have hsm : s∈mediumPrimes x := hband ▸ hs
    have hsR : s ≤ R := (mem_Icc.mp (mem_filter.mp hsm).1).2
    have hs0 := (mem_filter.mp hsm).2.pos
    have hmod := Nat.mod_lt B hs0
    have heuc := Nat.mod_add_div B s
    have hround : C ≤ s*(B/s) := by
      dsimp only [B] at hmod heuc ⊢
      omega
    refine ⟨hsR.trans (Nat.le_add_left _ _),?_,?_⟩
    · apply Nat.le_of_mul_le_mul_left _ hs0
      calc s*mediumLevel x s ≤ D := (hx.2.2 s hsm).2.2.2
           _ ≤ A*(s*(B/s)) := hAC.trans (Nat.mul_le_mul_left A hround)
           _ = s*(A*(B/s)) := by ring
    · intro p hp
      rw [show (chenActualQ x s).primeFactors=a2OddPrimes (mediumCut x s) from a2OddProd_factors _] at hp
      have hcut := (a2_mem_oddPrimes hp).2.2
      have hpr : (p:ℝ)<(mediumLevel x s:ℝ)^(1/3:ℝ) := Nat.lt_ceil.mp hcut
      have hV : (1:ℝ) ≤ mediumLevel x s := by exact_mod_cast (hx.2.2 s hsm).2.1.le
      have hpow : (p:ℝ)^2 ≤ (mediumLevel x s:ℝ) := calc
        _ ≤ ((mediumLevel x s:ℝ)^(1/3:ℝ))^2 := pow_le_pow_left₀ (by positivity) hpr.le 2
        _ = (mediumLevel x s:ℝ)^(2/3:ℝ) := by rw [←Real.rpow_mul_natCast (Nat.cast_nonneg _)]; norm_num
        _ ≤ (mediumLevel x s:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hV (by norm_num)
        _ = _ := Real.rpow_one _
      exact_mod_cast hpow
  obtain ⟨u,v,hu,hv,he⟩ := chen_rosser_product_boxes (Z-1) (R+1) D A B hA hB hAB
    (chenActualQ x) (mediumLevel x) (fun s hs => hprod.symm ▸ (hx.2.2 s (hband ▸ hs)).1)
    hlow hmed r (lt_of_le_of_lt (Nat.zero_le _) hr) hw
  refine ⟨u,v,mem_Icc.mpr ⟨?_,(mem_Icc.mp hu).2⟩,hv,he⟩
  by_contra! h
  have hle : u ≤ T-1 := by omega
  exact (not_le.mpr hr) (he ▸ Nat.mul_le_mul hle (mem_Icc.mp hv).2)

theorem chen_actual_rosser_shared_factors_41 : ∀ᶠ v : ℕ in atTop,
    let x := v^96
    let w := rosserChenCoeff (Taske724d7d203de1af512de02c5_z x-1)
      (Taske724d7d203de1af512de02c5_root x+1) (roughLevel x) (chenActualQ x) (mediumLevel x)
    ∀ r : ℕ,0<r → r ≤ v^41 → w r ≠ 0 → ∃ u c : ℕ,
      0<u ∧ 0<c ∧ u*c=r ∧ (u:ℝ) ≤ 2*(v:ℝ)^(57/5:ℝ) ∧
      (c:ℝ) ≤ 4*(v:ℝ)^(4563/125:ℝ) ∧ (r:ℝ)*c ≤ 4*(v:ℝ)^(9688/125:ℝ) := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 chen_actual_rosser_interval_factor
  filter_upwards [eventually_ge_atTop n,eventually_ge_atTop (1:ℕ)] with v hv hv1
  intro x w r hr hrv hw
  have h1 : (1:ℝ) ≤ v := by exact_mod_cast hv1
  have hv0 : (0:ℝ)<v := zero_lt_one.trans_le h1
  have hx : n ≤ x := hv.trans (Nat.le_self_pow (by decide : 96 ≠ 0) v)
  let A := ⌈(v:ℝ)^(57/5:ℝ)⌉₊
  have ha := Real.one_le_rpow h1 (by norm_num : 0 ≤ (57/5:ℝ))
  have hA : 0<A := Nat.ceil_pos.mpr (zero_lt_one.trans_le ha)
  have hupp : (A:ℝ) ≤ 2*(v:ℝ)^(57/5:ℝ) := by
    have h := Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg v) (57/5:ℝ))
    dsimp only [A]; linarith only [ha,h]
  have hpower (e : ℝ) : ((x:ℕ):ℝ)^e=(v:ℝ)^((96:ℝ)*e) := by
    dsimp only [x]; rw [Nat.cast_pow,←Real.rpow_natCast_mul (Nat.cast_nonneg v)]; norm_num
  have hz : Taske724d7d203de1af512de02c5_z x=v^12 := by
    change ⌈(x:ℝ)^(1/8:ℝ)⌉₊=v^12
    rw [hpower,show (96:ℝ)*(1/8:ℝ)=12 by norm_num]
    calc ⌈(v:ℝ)^(12:ℝ)⌉₊ = ⌈((v^12:ℕ):ℝ)⌉₊ :=
           congrArg (fun y : ℝ => ⌈y⌉₊) (by push_cast; norm_num)
         _ = v^12 := Nat.ceil_natCast _
  have hroot : (Taske724d7d203de1af512de02c5_root x:ℝ) ≤ (v:ℝ)^32 := by
    have hf : (Taske724d7d203de1af512de02c5_root x:ℝ) ≤ (x:ℝ)^(1/3:ℝ) := Nat.floor_le (by positivity)
    rw [hpower] at hf
    norm_num at hf
    exact hf
  have hD : (roughLevel x:ℝ) ≤ 2*(v:ℝ)^(5988/125:ℝ) := by
    change (⌈((Taske724d7d203de1af512de02c5_z x:ℕ):ℝ)^Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0⌉₊:ℝ) ≤ _
    rw [hz,Nat.cast_pow,Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0_eq,
      ←Real.rpow_natCast_mul (Nat.cast_nonneg v),show ((12:ℕ):ℝ)*(499/125:ℝ)=5988/125 by norm_num]
    have hc := Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg v) (5988/125:ℝ))
    have hbig := Real.one_le_rpow h1 (by norm_num : 0 ≤ (5988/125:ℝ))
    linarith only [hc,hbig]
  have hquo : ((roughLevel x/A:ℕ):ℝ) ≤ 2*(v:ℝ)^(4563/125:ℝ) := by
    apply le_of_mul_le_mul_left (a:=(v:ℝ)^(57/5:ℝ)) _ (by positivity)
    calc (v:ℝ)^(57/5:ℝ)*((roughLevel x/A:ℕ):ℝ) ≤ (A:ℝ)*((roughLevel x/A:ℕ):ℝ) :=
           mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)
         _ ≤ (roughLevel x:ℝ) := by exact_mod_cast Nat.mul_div_le (roughLevel x) A
         _ ≤ 2*(v:ℝ)^(5988/125:ℝ) := hD
         _ = (v:ℝ)^(57/5:ℝ)*(2*(v:ℝ)^(4563/125:ℝ)) := by
           rw [show (5988/125:ℝ)=57/5+4563/125 by norm_num,Real.rpow_add hv0]; ring
  have hc1 := Real.one_le_rpow h1 (by norm_num : 0 ≤ (4563/125:ℝ))
  have hroot' : (Taske724d7d203de1af512de02c5_root x:ℝ) ≤ (v:ℝ)^(4563/125:ℝ) :=
    hroot.trans (by rw [←Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num))
  obtain ⟨u,c,hu,hc,he⟩ := hn x hx A 1 r hA (by simpa using hr) hw
  have hc' : (c:ℝ) ≤ 4*(v:ℝ)^(4563/125:ℝ) := by
    have hh : (c:ℝ) ≤ ((roughLevel x/A:ℕ):ℝ)+1+(Taske724d7d203de1af512de02c5_root x:ℝ) := by
      exact_mod_cast (mem_Icc.mp hc).2
    linarith only [hh,hquo,hc1,hroot']
  refine ⟨u,c,(mem_Icc.mp hu).1,(mem_Icc.mp hc).1,he,
    (show (u:ℝ) ≤ A by exact_mod_cast (mem_Icc.mp hu).2).trans hupp,hc',?_⟩
  calc (r:ℝ)*c ≤ (v:ℝ)^41*(4*(v:ℝ)^(4563/125:ℝ)) :=
         mul_le_mul (by exact_mod_cast hrv) hc' (Nat.cast_nonneg _) (by positivity)
       _ = 4*(v:ℝ)^(9688/125:ℝ) := by
         rw [show (9688/125:ℝ)=41+4563/125 by norm_num,Real.rpow_add hv0]
         norm_num <;> ring

private abbrev ReciprocalIndex := Σ _ : ℕ, ℕ

private def reciprocalIndices (I : Finset ℕ) : Finset ReciprocalIndex := I.sigma range

private def reciprocalFreq (i : ReciprocalIndex) : ℚ := (i.2:ℚ)/i.1

private theorem reciprocal_den (m k : ℕ) (hm : 0 < m) : ((k:ℚ)/m).den = m/(m.gcd k) := by
  have he : (k:ℚ)/m=Rat.divInt (k:ℤ) (m:ℤ) := by rw [Rat.divInt_eq_div]; push_cast; rfl
  rw [he,Rat.den_divInt]; simp [hm.ne']

private theorem reciprocal_freq_bounds (I : Finset ℕ) (Q : ℕ) (hI : I⊆Ioc 0 Q)
    (u : ReciprocalIndex) (hu : u∈reciprocalIndices I) :
    0≤reciprocalFreq u ∧ reciprocalFreq u<1 ∧ (reciprocalFreq u).den≤Q := by
  obtain ⟨hm,hk⟩ := mem_sigma.mp hu
  obtain ⟨hp,hle⟩ := mem_Ioc.mp (hI hm)
  have hp' : (0:ℚ)<u.1 := by exact_mod_cast hp
  dsimp only [reciprocalFreq]; refine ⟨by positivity,(div_lt_one hp').mpr (by exact_mod_cast mem_range.mp hk),?_⟩
  rw [reciprocal_den _ _ hp]; exact (Nat.div_le_self ..).trans hle

private theorem reciprocal_fiber_card (I : Finset ℕ) (Q : ℕ) (hI : I⊆Ioc 0 Q) (r : ℚ) :
    ((reciprocalIndices I).filter (fun u => reciprocalFreq u=r)).card≤Q/r.den := by
  apply LE.le.trans _ (Nat.Ioc_filter_dvd_card_eq_div Q r.den).le
  apply card_le_card_of_injOn (fun u : ReciprocalIndex => u.1)
  · intro u hu; obtain ⟨hu,he⟩ := mem_filter.mp hu
    obtain ⟨hm,_⟩ := mem_sigma.mp hu; have h := hI hm; have hp := (mem_Ioc.mp h).1
    apply mem_filter.mpr; refine ⟨h,?_⟩
    rw [←he,reciprocalFreq,reciprocal_den _ _ hp]; exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)
  · rintro ⟨m,k⟩ hi ⟨n,l⟩ hj he
    change m=n at he; subst n
    obtain ⟨hi,hr⟩ := mem_filter.mp hi; obtain ⟨hj,hs⟩ := mem_filter.mp hj
    have hm := (mem_Ioc.mp (hI (mem_sigma.mp hi).1)).1
    have hz : (m:ℚ)≠0 := by exact_mod_cast hm.ne'
    have hk : k=l := by exact_mod_cast (div_left_inj' hz).mp (show (k:ℚ)/m=(l:ℚ)/m from hr.trans hs.symm)
    subst l; rfl

private theorem reciprocal_gcd_sum (Q N : ℕ) (hN : 0<N) :
    (∑m∈Ioc 0 Q,m.gcd N)≤N.divisors.card*Q := by
  have h (m : ℕ) : m.gcd N≤∑d∈N.divisors,if d∣m then d else 0 := by
    have hd : m.gcd N∈N.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right ..,hN.ne'⟩
    simpa only [ite_eq_left (Nat.gcd_dvd_left m N)] using (single_le_sum (s:=N.divisors) (f:=fun d => if d∣m then d else 0) (fun d _ => Nat.zero_le _) hd)
  calc
    _ ≤ ∑m∈Ioc 0 Q,∑d∈N.divisors,if d∣m then d else 0 := sum_le_sum (fun m _ => h m)
    _ = ∑d∈N.divisors,∑m∈Ioc 0 Q,if d∣m then d else 0 := sum_comm
    _ ≤ ∑_d∈N.divisors,Q := by
      apply sum_le_sum; intro d _; rw [←sum_filter,sum_const,nsmul_eq_mul,Nat.Ioc_filter_dvd_card_eq_div]; exact Nat.div_mul_le_self _ _
    _ = _ := by simp

private theorem reciprocal_gcd_range (m : ℕ) (hm : 0 < m) :
    (∑ k∈range m,m.gcd k)≤2*m.divisors.card*m := by
  have h₁ : range m⊆insert 0 (Ioc 0 m) := by intro k hk; have h:=mem_range.mp hk; by_cases hz : k=0 <;> simp [hz, *] <;> omega
  have hn : 0∉Ioc 0 m := by simp
  have h₂ := (sum_le_sum_of_subset_of_nonneg (f:=fun k => m.gcd k) h₁ (fun _ _ _ => Nat.zero_le _))
  rw [sum_insert hn,Nat.gcd_zero_right] at h₂
  have h₃ := reciprocal_gcd_sum m m hm
  simp_rw [Nat.gcd_comm _ m] at h₃
  have ht := card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hm.ne'⟩
  have h₄ := Nat.mul_le_mul_right m ht
  rw [mul_assoc]; omega

open OAI.LargePrimeGaps in
private theorem reciprocal_rational_dual (F : Finset ℚ) (Q X : ℕ) (hQ : 0 < Q) (hF : ∀ r∈F,0≤r ∧ r<1 ∧ r.den≤Q)
    (c : ℚ→ℂ) : (∑n:Fin X,‖∑r∈F,c r*bvExp (((n:ℕ):ℝ)*(r:ℝ))‖^2)≤
    ((X:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*∑r∈F,‖c r‖^2 := by
  let v (r : ℚ) := bvExponentialVector X (-(r:ℝ))
  have hr (r : ℚ) (hr : r∈F) : (∑s∈F,‖inner ℂ (v r) (v s)‖)≤(X:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ) := by
    have hh := exponential_kernel_row_bound F (fun r => (r:ℝ)) (pow_pos hQ 2) (fun a ha b hb hab l => rational_frequency_separation ⟨(hF a ha).1,(hF a ha).2.1⟩ ⟨(hF b hb).1,(hF b hb).2.1⟩ hab (hF a ha).2.2 (hF b hb).2.2 l) X hr
    simp only [v,inner_bvExponentialVector,neg_sub_neg,Nat.cast_pow] at *; exact hh
  have hh := (norm_sum_smul_sq_le_gram F v c).trans (sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hr i hi) (sq_nonneg _)))
  rw [←sum_mul,mul_comm] at hh
  simpa only [EuclideanSpace.norm_sq_eq,v,bvExponentialVector,WithLp.ofLp_sum,WithLp.ofLp_smul,Finset.sum_apply,Pi.smul_apply,WithLp.ofLp_toLp,smul_eq_mul,neg_mul_neg] using hh

private theorem reciprocal_multiplicities (I : Finset ℕ) (Q : ℕ) (hI : I⊆Ioc 0 Q) (m : ℕ) (hm : 0 < m) :
    (∑ k∈range m,((reciprocalIndices I).filter (fun u => reciprocalFreq u=(k:ℚ)/m)).card)≤2*Q*m.divisors.card := by
  apply Nat.le_of_mul_le_mul_right _ hm
  rw [sum_mul]; calc
    _ ≤ ∑ k∈range m,Q*(m.gcd k) := by
      apply sum_le_sum; intro k _; let q:=((k:ℚ)/m).den
      have hc := reciprocal_fiber_card I Q hI ((k:ℚ)/m)
      have he : q*(m.gcd k)=m := by dsimp only [q]; rw [reciprocal_den m k hm,Nat.div_mul_cancel (Nat.gcd_dvd_left ..)]
      apply (Nat.mul_le_mul_right m hc).trans
      change Q/q*m≤_; calc _ = (Q/q*q)*(m.gcd k) := by rw [mul_assoc,he]
                            _ ≤ _ := Nat.mul_le_mul_right _ (Nat.div_mul_le_self Q q)
    _ = Q*(∑k∈range m,m.gcd k) := (mul_sum ..).symm
    _ ≤ Q*(2*m.divisors.card*m) := Nat.mul_le_mul_left _ (reciprocal_gcd_range m hm)
    _ = _ := by ring

private theorem reciprocal_glue {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι→ℚ) (c : ι→ℂ) :
    (∑r∈S.image f,‖∑u∈S.filter (fun u => f u=r),c u‖^2)≤
      ∑u∈S,((S.filter (fun j => f j=f u)).card:ℝ)*‖c u‖^2 := by
  classical
  let G (r : ℚ) := S.filter (fun u => f u=r)
  have hi (r : ℚ) : ‖∑u∈G r,c u‖^2≤(G r).card*∑u∈G r,‖c u‖^2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le (G r) c) 2).trans sq_sum_le_card_mul_sum_sq
  apply (sum_le_sum (s:=S.image f) (fun r _ => hi r)).trans_eq
  simp_rw [mul_sum]
  rw [←sum_fiberwise_of_maps_to (t:=S.image f) (g:=f) (fun i hi => mem_image_of_mem _ hi)]
  apply sum_congr rfl; intro r _; apply sum_congr rfl; intro i hi; rw [(mem_filter.mp hi).2]

private def reciprocalMode (m k : ℕ) (d : ℤ) : ℂ :=
  if hm : m=0 then 0 else
    letI : NeZero m := ⟨hm⟩
    (m:ℂ)⁻¹*completeKloosterman m (-(k:ZMod m)) d

private def reciprocalValue (m : ℕ) (d : ℤ) (x : ℕ) : ℂ :=
  if hm : m=0 then 0 else
    letI : NeZero m := ⟨hm⟩
    reciprocalPhase m d (x:ZMod m)

private theorem reciprocalMode_sq (m k : ℕ) (hm : 0 < m) (d : ℤ) :
    ‖reciprocalMode m k d‖^2 ≤ (m.divisors.card:ℝ)^2*(m.gcd d.natAbs:ℕ)/m := by
  letI : NeZero m := ⟨hm.ne'⟩
  have hw := completeKloosterman_weil_zmod m (-(k:ZMod m)) d
  have hd : m.gcd ((-(k:ZMod m)).val.gcd d.natAbs)≤ m.gcd d.natAbs := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm)
    (Nat.dvd_gcd (Nat.gcd_dvd_left ..) ((Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_right ..)))
  have hw' := pow_le_pow_left₀ (norm_nonneg _) hw 2
  rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt (Nat.cast_nonneg _)] at hw'
  simp only [reciprocalMode,dif_neg hm.ne',norm_mul,norm_inv,Complex.norm_natCast,mul_pow]
  apply (mul_le_mul_of_nonneg_left hw' (by positivity)).trans
  have hm' : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
  calc _ = (m.divisors.card:ℝ)^2*(m.gcd ((-(k:ZMod m)).val.gcd d.natAbs):ℕ)/m := by field_simp
       _ ≤ _ := by gcongr

open OAI.LargePrimeGaps in
private theorem reciprocalValue_fourier (m x : ℕ) (hm : 0 < m) (d : ℤ) : reciprocalValue m d x =
    ∑ k∈range m,reciprocalMode m k d*bvExp ((x:ℝ)*(((k:ℚ)/m:ℚ):ℝ)) := by
  letI : NeZero m := ⟨hm.ne'⟩
  have hsum (f : ZMod m→ℂ) : (∑u:ZMod m,f u)=∑k∈range m,f (k:ZMod m) := by
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [←Fin.sum_univ_eq_sum_range]; exact sum_congr rfl (fun i _ => congrArg f (ZMod.natCast_zmod_val i).symm)
  simp only [reciprocalValue,reciprocalMode,dif_neg hm.ne']
  rw [reciprocalPhase_fourier,hsum,mul_sum]; apply sum_congr rfl; intro k _
  have he : ZMod.stdAddChar ((k:ZMod m)*(x:ZMod m))=bvExp ((x:ℝ)*(((k:ℚ)/m:ℚ):ℝ)) := by
    rw [←Nat.cast_mul]; have h := ZMod.stdAddChar_coe (N:=m) ((k*x:ℕ):ℤ)
    rw [Int.cast_natCast] at h; rw [h]; unfold bvExp; push_cast; congr 1; ring
  rw [he]; ring

open OAI.LargePrimeGaps in
private theorem reciprocal_switch_exact (m L : ℕ) (hm : 0 < m) (hL : 0 < L) (d : ℤ) :
    reciprocalValue L d m = reciprocalValue m (-d) L * bvExp ((d:ℝ)/((m:ℝ)*L)) := by
  letI : NeZero m := ⟨hm.ne'⟩
  letI : NeZero L := ⟨hL.ne'⟩
  simp only [reciprocalValue,dif_neg hL.ne',dif_neg hm.ne',reciprocalPhase,ZMod.isUnit_iff_coprime]
  by_cases hc : m.Coprime L
  · try simp only [hc,hc.symm,↓reduceIte]
    let A := Nat.gcdA m L
    let B := Nat.gcdB m L
    have hbez : (m:ℤ)*A+(L:ℤ)*B=1 := by simpa only [hc.gcd_eq_one,Nat.cast_one] using (Nat.gcd_eq_gcd_ab m L).symm
    have hl : (m:ZMod L)⁻¹=(A:ZMod L) := by
      apply ZMod.inv_eq_of_mul_eq_one; have h := congrArg (fun z : ℤ => (z:ZMod L)) hbez; push_cast at h; simpa using h
    have hm' : (L:ZMod m)⁻¹=(B:ZMod m) := by
      apply ZMod.inv_eq_of_mul_eq_one; have h := congrArg (fun z : ℤ => (z:ZMod m)) hbez; push_cast at h; simpa using h
    have hph (Q : ℕ) [NeZero Q] (z : ℤ) : ZMod.stdAddChar (z:ZMod Q)=bvExp ((z:ℝ)/Q) := by rw [ZMod.stdAddChar_coe,bvExp]; congr 1; push_cast; ring
    rw [hl,hm',←Int.cast_mul,←Int.cast_mul,hph L,hph m,if_pos hc,if_pos hc.symm,←bvExp_add]
    congr 1; push_cast
    have hreal : (m:ℝ)*(A:ℝ)+(L:ℝ)*(B:ℝ)=1 := by exact_mod_cast hbez
    have hmR : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
    have hLR : (L:ℝ)≠0 := by exact_mod_cast hL.ne'
    field_simp; linear_combination (d:ℝ)*hreal
  · simp [hc,show ¬L.Coprime m from fun h => hc h.symm]

private theorem reciprocalValue_norm (m x : ℕ) (d : ℤ) : ‖reciprocalValue m d x‖≤1 := by
  by_cases hm : m=0
  · simp [reciprocalValue,hm]
  letI : NeZero m:=⟨hm⟩
  simp only [reciprocalValue,dif_neg hm,reciprocalPhase]; split_ifs <;> simp [stdAddChar_norm]

open OAI.LargePrimeGaps in
private theorem reciprocal_switch_error (B m L : ℕ) (hB : 0<B) (hm : B≤ m) (hL : 0<L) (d : ℤ)
    (hd : d.natAbs≤2*L) : ‖reciprocalValue L d m-reciprocalValue m (-d) L‖≤4*Real.pi/B := by
  have hm' := hB.trans_le hm
  let t := (d:ℝ)/((m:ℝ)*L)
  have he : reciprocalValue L d m-reciprocalValue m (-d) L=reciprocalValue m (-d) L*(bvExp t-1) := by
    rw [reciprocal_switch_exact m L hm' hL d]; dsimp only [t]; ring
  rw [he,norm_mul]; apply (mul_le_of_le_one_left (norm_nonneg _) (reciprocalValue_norm ..)).trans
  dsimp [bvExp]; apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2*Real.pi)]
  have h₁ : |(d:ℝ)|≤2*L := by exact_mod_cast (show (|d|:ℤ)≤2*(L:ℤ) by simpa only [←Int.natCast_natAbs] using (show (d.natAbs:ℤ)≤2*(L:ℤ) by exact_mod_cast hd))
  have h₂ : |t|≤2/(B:ℝ) := by
    rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<(m:ℝ)*L)]
    calc _ ≤ 2*(L:ℝ)/(m*L) := div_le_div_of_nonneg_right h₁ (by positivity)
         _ = 2/(m:ℝ) := by field_simp
         _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hB) (by exact_mod_cast hm)
  exact (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans_eq (by ring)

private theorem reciprocal_crt_fixed_shift (s t d : ℕ) (hs : 0<s) (ht : 0<t)
    (hs' : Nat.Coprime 2 s) (ht' : Nat.Coprime 2 t) (hd : s.gcd t∣d) :
    ∃ b : ℕ,b<s.lcm t ∧ ((s.lcm t)-2).Coprime (s.lcm t) ∧ ∀ m i : ℕ,
      (s∣m*i+2 ∧ t∣m*(i+d)+2) ↔ Nat.ModEq (s.lcm t) (m*(i+b)) ((s.lcm t)-2) := by
  let L := s.lcm t
  have hL : 0<L := Nat.lcm_pos hs ht
  have hc₂ : Nat.Coprime 2 L := (hs'.mul_right ht').coprime_dvd_right (Nat.lcm_dvd_mul s t)
  have hres : Nat.ModEq (s.gcd t) 0 d := (Nat.modEq_zero_iff_dvd.mpr hd).symm
  let b := Nat.chineseRemainder' hres
  have hc : (L-2).Coprime L := by
    by_cases hh : L=1
    · simp [hh]
    · exact (Nat.coprime_self_sub_left (by omega)).mpr hc₂
  refine ⟨b.val,Nat.chineseRemainder'_lt_lcm hres hs.ne' ht.ne',hc,?_⟩
  intro m i
  have hc₀ : Nat.ModEq L ((L-2)+2) 0 := by
    by_cases hh : L=1
    · simpa [hh] using (Nat.modEq_one (a:=2) (b:=0))
    · rw [Nat.sub_add_cancel (by omega)]; exact Nat.modEq_zero_iff_dvd.mpr dvd_rfl
  have h₁ : Nat.ModEq s ((m*(i+b.val))+2) (m*i+2) := by
    simpa using (((b.property.1.add_left i).mul_left m).add_right 2)
  have h₂ : Nat.ModEq t ((m*(i+b.val))+2) (m*(i+d)+2) :=
    ((b.property.2.add_left i).mul_left m).add_right 2
  have hs₁ : (s∣m*i+2) ↔ Nat.ModEq s (m*(i+b.val)+2) 0 :=
    ⟨fun h => h₁.trans (Nat.modEq_zero_iff_dvd.mpr h),fun h => Nat.modEq_zero_iff_dvd.mp (h₁.symm.trans h)⟩
  have ht₁ : (t∣m*(i+d)+2) ↔ Nat.ModEq t (m*(i+b.val)+2) 0 :=
    ⟨fun h => h₂.trans (Nat.modEq_zero_iff_dvd.mpr h),fun h => Nat.modEq_zero_iff_dvd.mp (h₂.symm.trans h)⟩
  rw [hs₁,ht₁,Nat.modEq_and_modEq_iff_modEq_lcm]
  change Nat.ModEq L (m*(i+b.val)+2) 0 ↔ Nat.ModEq L (m*(i+b.val)) (L-2)
  constructor
  · intro h; exact (h.trans hc₀.symm).add_right_cancel' 2
  · intro h; exact (h.add_right 2).trans hc₀

private theorem reciprocalValue_congr (q m : ℕ) (hq : 0<q) (d e : ℤ) (he : (d:ZMod q)=(e:ZMod q)) :
    reciprocalValue q d m=reciprocalValue q e m := by simp [reciprocalValue,hq.ne',reciprocalPhase,he]

private theorem reciprocal_nonzero_modes (q : ℕ) [NeZero q] {R : Type*} [AddCommMonoid R] (f : ZMod q→R) :
    (∑v∈univ.erase (0:ZMod q),f v)=∑k∈Ioo 0 q,f (k:ZMod q) := by
  classical
  apply sum_bij (fun v _=>v.val)
  · intro v hv; refine mem_Ioo.mpr ⟨Nat.pos_of_ne_zero ?_,v.val_lt⟩
    intro he; exact (mem_erase.mp hv).1 ((ZMod.val_eq_zero v).mp he)
  · intro _ _ _ _ h; exact ZMod.val_injective q h
  · intro k hk; obtain ⟨hp,hk⟩:=mem_Ioo.mp hk
    have he : (k:ZMod q).val=k := ZMod.val_natCast_of_lt hk
    exact ⟨(k:ZMod q),mem_erase.mpr ⟨fun hh => by rw [hh,ZMod.val_zero] at he; omega,mem_univ _⟩,he⟩
  · intro k _; rw [ZMod.natCast_zmod_val]

private def reciprocalMoment (I : Finset ℕ) (a : ℕ→ℂ) (q : ℕ) (h : ℤ) : ℝ :=
  ‖∑m∈I,a m*reciprocalValue q h m‖

private def hyperbolaModulusEnvelope (I : Finset ℕ) (a : ℕ→ℂ) (q : ℕ) : ℝ :=
  ∑h∈Ioo 0 q,(h:ℝ)⁻¹*(reciprocalMoment I a q (2*(h:ℤ))+reciprocalMoment I a q (-(2*(h:ℤ))))

set_option maxHeartbeats 500000 in
private theorem reciprocal_hyperbola_envelope (I : Finset ℕ) (a : ℕ→ℂ) (q A J : ℕ) (hq : 0<q)
    (hc : (q-2).Coprime q) : ‖∑m∈I,a m*hyperbolaRowError q (q-2) A J m‖≤hyperbolaModulusEnvelope I a q := by
  classical
  letI : NeZero q := ⟨hq.ne'⟩
  have hres : ((q-2:ℕ):ZMod q)=-(2:ZMod q) := by
    by_cases h : q=1
    · subst q; exact Subsingleton.elim _ _
    rw [Nat.cast_sub (by omega : 2≤q),ZMod.natCast_self,Nat.cast_ofNat,zero_sub]
  have hz (v : ZMod q) (m : ℕ) : reciprocalPhase q (-((v.val:ℤ)*(q-2:ℕ))) (m:ZMod q)=reciprocalValue q (2*(v.val:ℤ)) m := by
    simp only [reciprocalValue,dif_neg hq.ne',reciprocalPhase]
    congr 1; congr 1; push_cast; rw [hres]; ring
  let K (v : ZMod q) := ∑m∈I,a m*reciprocalValue q (2*(v.val:ℤ)) m
  let W (v : ZMod q) := intervalFourier q (A:ℤ) J v
  have he : (∑m∈I,a m*hyperbolaRowError q (q-2) A J m)=(q:ℂ)⁻¹*∑v∈univ.erase (0:ZMod q),W v*K v := by
    simp_rw [hyperbolaRowError_fourier q (q-2) A J _ hc,hz]
    dsimp only [K,W]; simp_rw [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro v _
    apply sum_congr rfl; intro m _; ring
  have hn : ‖∑m∈I,a m*hyperbolaRowError q (q-2) A J m‖≤
      ∑k∈Ioo 0 q,((k:ℝ)⁻¹+((q-k:ℕ):ℝ)⁻¹)*reciprocalMoment I a q (2*(k:ℤ)) := by
    rw [he,norm_mul,norm_inv,Complex.norm_natCast]
    apply (mul_le_mul_of_nonneg_left (norm_sum_le ..) (by positivity : 0≤(q:ℝ)⁻¹)).trans
    rw [reciprocal_nonzero_modes,mul_sum]; apply sum_le_sum; intro k hk
    obtain ⟨h₁,h₂⟩:=mem_Ioo.mp hk
    have hval : ‖K (k:ZMod q)‖=reciprocalMoment I a q (2*(k:ℤ)) := by simp only [K,reciprocalMoment,ZMod.val_natCast_of_lt h₂]
    rw [norm_mul,←mul_assoc,←hval]; apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (mul_le_mul_of_nonneg_left (intervalFourier_norm_le_reciprocals (A:ℤ) J k h₁ h₂) (by positivity : 0≤(q:ℝ)⁻¹)).trans_eq
    have hq' : (q:ℝ)≠0 := by exact_mod_cast hq.ne'
    field_simp
  apply hn.trans_eq
  dsimp only [hyperbolaModulusEnvelope]; simp_rw [add_mul,mul_add,sum_add_distrib]; congr 1
  apply sum_bij (fun k _=>q-k)
  · intro k hk; obtain ⟨h₁,h₂⟩:=mem_Ioo.mp hk; exact mem_Ioo.mpr ⟨by omega,by omega⟩
  · intro i hi j hj h; obtain ⟨_,h₁⟩:=mem_Ioo.mp hi; obtain ⟨_,h₂⟩:=mem_Ioo.mp hj; omega
  · intro k hk; obtain ⟨h₁,h₂⟩:=mem_Ioo.mp hk; exact ⟨q-k,mem_Ioo.mpr ⟨by omega,by omega⟩,by omega⟩
  · intro k hk; have h₁ := (mem_Ioo.mp hk).2.le
    have he : ((2*(k:ℤ):ℤ):ZMod q)=((-(2*((q-k:ℕ):ℤ)):ℤ):ZMod q) := by push_cast; rw [Nat.cast_sub h₁,ZMod.natCast_self]; ring
    dsimp only [reciprocalMoment]; simp_rw [reciprocalValue_congr q _ hq _ _ he]

private def reciprocalEnergyCap (B X : ℕ) (T : ℝ) : ℝ :=
  2*((X:ℝ)+(2*B:ℝ)^2*(harmonic ((2*B)^2):ℝ))*(8*B*T^3*T)+128*Real.pi^2*X

private theorem reciprocal_height : ∀ᶠ t : ℕ in atTop, ∀ m : ℕ, m≤t^100 →
    (m.divisors.card:ℝ)≤(t:ℝ)^(1/256:ℝ) ∧ Real.log m≤(t:ℝ)^(1/256:ℝ) := by
  obtain ⟨C,hC,hτ⟩ := MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.divisors_completion_loss (show (0:ℝ)<1/51200 by norm_num)
  have hg := ((tendsto_rpow_atTop (show (0:ℝ)<1/512 by norm_num)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C
  filter_upwards [hg,eventually_ge_atTop (1:ℕ)] with t ht ht₁
  intro m hm
  have ht₀ : (0:ℝ)<t := by exact_mod_cast (show 0<t by omega)
  by_cases hz : m=0
  · subst m; simp only [Nat.divisors_zero,card_empty,Nat.cast_zero,Real.log_zero,and_self]; positivity
  have hm₀ : 0 < m := Nat.pos_of_ne_zero hz
  have hc : (1:ℝ) ≤ m.divisors.card := by
    exact_mod_cast (card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hz⟩)
  have hlog := Real.log_natCast_nonneg m
  have he : (m.divisors.card:ℝ)*(3+2*Real.log m)≤(t:ℝ)^(1/256:ℝ) := calc
    _ ≤ C*(m:ℝ)^(1/51200:ℝ) := hτ m hm₀
    _ ≤ C*((t:ℝ)^100)^(1/51200:ℝ) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
      (by exact_mod_cast hm) (by norm_num)) hC.le
    _ = C*(t:ℝ)^(1/512:ℝ) := by rw [←Real.rpow_natCast,←Real.rpow_mul ht₀.le]; norm_num
    _ ≤ (t:ℝ)^(1/512:ℝ)*(t:ℝ)^(1/512:ℝ) := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = _ := by rw [←Real.rpow_add ht₀]; norm_num
  constructor
  · exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith only [hlog])).trans he
  · have h := mul_le_mul_of_nonneg_right hc (show 0≤3+2*Real.log m by linarith only [hlog])
    linarith only [h,hlog,he]

private theorem reciprocal_varying_weight_energy (B : ℕ) (hB : 0<B) (I : Finset ℕ) (hI : I⊆Icc B (2*B))
    (n : ℕ) (hn : 0<n) (d : ℕ→ℤ) (hgd : ∀m∈I,m.gcd (d m).natAbs≤ m.gcd n) (a : ℕ→ℂ) (ha : ∀m∈I,‖a m‖≤1) (T : ℝ) (hT₀ : 0≤T) (hT : ∀m∈I,(m.divisors.card:ℝ)≤T) :
    let S := reciprocalIndices I
    (∑r∈S.image reciprocalFreq,‖∑i∈S.filter (fun i => reciprocalFreq i=r),a i.1*reciprocalMode i.1 i.2 (d i.1)‖^2)≤
      8*B*T^3*(n.divisors.card:ℝ) := by
  classical
  let S := reciprocalIndices I
  let f (m k : ℕ) := ((S.filter (fun u => reciprocalFreq u=(k:ℚ)/m)).card:ℝ)
  have hI' : I⊆Ioc 0 (2*B) := by intro m hm; obtain ⟨hl,hr⟩ := mem_Icc.mp (hI hm); exact mem_Ioc.mpr ⟨hB.trans_le hl,hr⟩
  by_cases hI0 : I=∅
  · subst I; simp [reciprocalIndices]; positivity
  have hrow (m : ℕ) (hm : m∈I) : (∑k∈range m,f m k*‖a m*reciprocalMode m k (d m)‖^2) ≤ 4*T^3*(m.gcd n:ℕ) := by
    have hm' := (mem_Ioc.mp (hI' hm)).1
    let C := (m.divisors.card:ℝ)^2*(m.gcd n:ℕ)/m
    have hC : 0≤C := by dsimp [C]; positivity
    have hp (k : ℕ) : ‖a m*reciprocalMode m k (d m)‖^2≤C := by
      rw [norm_mul]; apply (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (ha m hm)) 2).trans ((reciprocalMode_sq m k hm' (d m)).trans (by dsimp only [C]; gcongr; exact_mod_cast hgd m hm))
    have hf : (∑ k∈range m,f m k)≤2*(2*B:ℝ)*m.divisors.card := by dsimp only [f,S]; exact_mod_cast reciprocal_multiplicities I (2*B) hI' m hm'
    apply (sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hp k) (by dsimp [f]; positivity))).trans
    rw [←sum_mul]; apply (mul_le_mul_of_nonneg_right hf hC).trans
    have hBm : (B:ℝ)≤ m := by exact_mod_cast (mem_Icc.mp (hI hm)).1
    have hmR : (0:ℝ)< m := by exact_mod_cast hm'
    calc _ = (B:ℝ)/m * (4*(m.divisors.card:ℝ)^3*(m.gcd n:ℕ)) := by dsimp only [C]; ring
         _ ≤ 4*(m.divisors.card:ℝ)^3*(m.gcd n:ℕ) := mul_le_of_le_one_left (by positivity) ((div_le_one hmR).mpr hBm)
         _ ≤ _ := by gcongr; exact hT m hm
  have hsum := reciprocal_glue S reciprocalFreq (fun i => a i.1*reciprocalMode i.1 i.2 (d i.1))
  apply hsum.trans
  rw [show S=I.sigma range from rfl,sum_sigma]
  apply (sum_le_sum hrow).trans
  rw [←mul_sum]; have hg : (∑m∈I,m.gcd n)≤n.divisors.card*(2*B) :=
    (sum_le_sum_of_subset_of_nonneg hI' (fun _ _ _ => Nat.zero_le _)).trans (reciprocal_gcd_sum _ _ hn)
  apply (mul_le_mul_of_nonneg_left (by exact_mod_cast hg : (∑m∈I,(m.gcd n:ℝ))≤n.divisors.card*(2*B:ℝ)) (by positivity : 0≤4*T^3)).trans_eq; ring

open OAI.LargePrimeGaps in
private theorem reciprocal_varying_mean_square (B X : ℕ) (hB : 0<B) (I : Finset ℕ) (hI : I⊆Icc B (2*B))
    (n : ℕ) (hn : 0<n) (d : ℕ→ℤ) (hgd : ∀m∈I,m.gcd (d m).natAbs≤ m.gcd n) (a : ℕ→ℂ) (ha : ∀m∈I,‖a m‖≤1) (T : ℝ) (hT₀ : 0≤T) (hT : ∀m∈I,(m.divisors.card:ℝ)≤T) :
    (∑x∈range X,‖∑m∈I,a m*reciprocalValue m (d m) x‖^2)≤
      ((X:ℝ)+(2*B:ℝ)^2*(harmonic ((2*B)^2):ℝ))*(8*B*T^3*(n.divisors.card:ℝ)) := by
  classical
  let S := reciprocalIndices I
  let F := S.image reciprocalFreq
  let c (u : ReciprocalIndex) := a u.1*reciprocalMode u.1 u.2 (d u.1)
  let C (r : ℚ) := ∑u∈S.filter (fun u => reciprocalFreq u=r),c u
  have hI' : I⊆Ioc 0 (2*B) := by intro m hm; obtain ⟨hl,hr⟩:=mem_Icc.mp (hI hm); exact mem_Ioc.mpr ⟨hB.trans_le hl,hr⟩
  have he (x : ℕ) : (∑m∈I,a m*reciprocalValue m (d m) x)=∑r∈F,C r*bvExp ((x:ℝ)*(r:ℝ)) := by
    calc
      _ = ∑ u∈S,c u*bvExp ((x:ℝ)*(reciprocalFreq u:ℝ)) := by
        rw [show S=I.sigma range from rfl,sum_sigma]; apply sum_congr rfl; intro m hm
        rw [reciprocalValue_fourier m x (mem_Ioc.mp (hI' hm)).1 (d m),mul_sum]
        apply sum_congr rfl; intro k _; dsimp only [c,reciprocalFreq]; ring
      _ = _ := by
        rw [←sum_fiberwise_of_maps_to (t:=F) (g:=reciprocalFreq) (fun i hi => mem_image_of_mem _ hi)]
        apply sum_congr rfl; intro r _; dsimp only [C]; rw [sum_mul]
        apply sum_congr rfl; intro u hu; rw [(mem_filter.mp hu).2]
  have hF (r : ℚ) (hr : r∈F) : 0≤r ∧ r<1 ∧ r.den≤2*B := by obtain ⟨u,hu,rfl⟩:=mem_image.mp hr; exact reciprocal_freq_bounds I _ hI' u hu
  have hg := reciprocal_rational_dual F (2*B) X (by omega) hF C
  rw [Fin.sum_univ_eq_sum_range (fun x => ‖∑r∈F,C r*bvExp ((x:ℝ)*(r:ℝ))‖^2) X] at hg
  simp_rw [he]; apply hg.trans
  have hH : 0≤(harmonic ((2*B)^2):ℝ) := by exact_mod_cast (harmonic_pos (by positivity : (2*B)^2≠0)).le
  push_cast; exact mul_le_mul_of_nonneg_left (reciprocal_varying_weight_energy B hB I hI n hn d hgd a ha T hT₀ hT) (by positivity)

private def reciprocalProgressionExponent (u m : ℕ) (d : ℤ) : ℤ :=
  if m.Coprime u then d*(((u:ZMod m)⁻¹).val:ℤ) else d

private theorem reciprocalProgression_gcd (u m : ℕ) (hm : 0 < m) (d : ℤ) :
    m.gcd (reciprocalProgressionExponent u m d).natAbs=m.gcd d.natAbs := by
  letI : NeZero m:=⟨hm.ne'⟩
  by_cases h : m.Coprime u
  · have hu : IsUnit (u:ZMod m) := (ZMod.isUnit_iff_coprime ..).mpr h.symm
    have hi : IsUnit (u:ZMod m)⁻¹ := isUnit_of_mul_isUnit_left (y:=(u:ZMod m)) (by rw [ZMod.inv_mul_of_unit _ hu]; exact isUnit_one)
    have hc : ((u:ZMod m)⁻¹).val.Coprime m := (ZMod.isUnit_iff_coprime ..).mp (by simpa only [ZMod.natCast_zmod_val] using hi)
    simp only [reciprocalProgressionExponent,if_pos h,Int.natAbs_mul,Int.natAbs_natCast]; exact hc.gcd_mul_right_cancel_right _
  · simp [reciprocalProgressionExponent,h]

private theorem reciprocalProgression_value (u x m : ℕ) (hm : 0 < m) (d : ℤ) (a : ℂ) :
    a*reciprocalValue m d (u*x)=(if m.Coprime u then a else 0)*reciprocalValue m (reciprocalProgressionExponent u m d) x := by
  letI : NeZero m:=⟨hm.ne'⟩
  simp only [reciprocalValue,dif_neg hm.ne',reciprocalPhase,ZMod.isUnit_iff_coprime,Nat.coprime_mul_iff_left]
  by_cases hu : m.Coprime u
  · have hu' := hu.symm; simp only [hu,hu',true_and,↓reduceIte,reciprocalProgressionExponent]
    by_cases hx : x.Coprime m
    · simp only [hx,if_true,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
      have hi := ZMod.inv_mul_of_unit (u:ZMod m) ((ZMod.isUnit_iff_coprime ..).mpr hu')
      have hj := ZMod.inv_mul_of_unit (x:ZMod m) ((ZMod.isUnit_iff_coprime ..).mpr hx)
      have hp : ((u:ZMod m)*(x:ZMod m))⁻¹=(u:ZMod m)⁻¹*(x:ZMod m)⁻¹ := by
        apply ZMod.inv_eq_of_mul_eq_one
        calc _ = ((u:ZMod m)⁻¹*(u:ZMod m))*((x:ZMod m)⁻¹*(x:ZMod m)) := by ring
             _ = 1 := by rw [hi,hj,one_mul]
      rw [hp,if_pos (show u.Coprime m ∧ x.Coprime m from ⟨hu',hx⟩),if_pos hu,if_pos hx,if_pos hu,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,mul_assoc]
    · simp [hx]
  · simp [hu,show ¬u.Coprime m from fun h => hu h.symm]

theorem chen_reciprocal_progression_mean_square (u B X : ℕ) (hu : 0<u) (hB : 0<B) (I : Finset ℕ) (hI : I⊆Icc B (2*B))
    (d : ℤ) (hd : d≠0) (a : ℕ→ℂ) (ha : ∀m∈I,‖a m‖≤1) (T : ℝ) (hT₀ : 0≤T) (hT : ∀m∈I,(m.divisors.card:ℝ)≤T) :
    (∑x∈(range X).filter (fun x => d.natAbs≤2*(u*x)),‖∑m∈I,a m*reciprocalValue (u*x) d m‖^2)≤
      2*((X:ℝ)+(2*B:ℝ)^2*(harmonic ((2*B)^2):ℝ))*(8*B*T^3*(d.natAbs.divisors.card:ℝ))+128*Real.pi^2*X := by
  classical
  let S := (range X).filter (fun x => d.natAbs≤2*(u*x))
  let f (x : ℕ) := ∑m∈I,a m*reciprocalValue (u*x) d m
  let g (x : ℕ) := ∑m∈I,a m*reciprocalValue m (-d) (u*x)
  let a' (m : ℕ) := if m.Coprime u then a m else 0
  let d' (m : ℕ) := reciprocalProgressionExponent u m (-d)
  have hp (m : ℕ) (hm : m∈I) := hB.trans_le (mem_Icc.mp (hI hm)).1
  have hc : (I.card:ℝ)≤2*(B:ℝ) := by exact_mod_cast (card_le_card hI).trans (by rw [Nat.card_Icc]; omega : (Icc B (2*B)).card≤2*B)
  have hrow (x : ℕ) (hx : x∈S) : ‖f x‖^2≤2*‖g x‖^2+128*Real.pi^2 := by
    have hcut := (mem_filter.mp hx).2
    have hL : 0<u*x := by have := Int.natAbs_pos.mpr hd; omega
    have hb (m : ℕ) (hm : m∈I) : ‖a m*(reciprocalValue (u*x) d m-reciprocalValue m (-d) (u*x))‖≤4*Real.pi/B := by
      rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (ha m hm)).trans (reciprocal_switch_error B m (u*x) hB (mem_Icc.mp (hI hm)).1 hL d hcut)
    have he : f x-g x=∑m∈I,a m*(reciprocalValue (u*x) d m-reciprocalValue m (-d) (u*x)) := by dsimp only [f,g]; simp only [mul_sub,sum_sub_distrib]
    have hh := (norm_sum_le I _).trans (sum_le_sum hb); rw [←he,sum_const,nsmul_eq_mul] at hh
    have htt := (hh.trans (mul_le_mul_of_nonneg_right hc (by positivity))).trans_eq (show 2*(B:ℝ)*(4*Real.pi/B)=8*Real.pi by field_simp <;> norm_num)
    have hfg := (norm_le_insert' (f x) (g x)).trans (add_le_add le_rfl htt)
    nlinarith only [sq_nonneg (‖g x‖-8*Real.pi),pow_le_pow_left₀ (norm_nonneg _) hfg 2]
  have hv := reciprocal_varying_mean_square B X hB I hI d.natAbs (Int.natAbs_pos.mpr hd) d'
    (fun m hm=>by dsimp only [d']; rw [reciprocalProgression_gcd _ _ (hp m hm),Int.natAbs_neg]) a'
    (fun m hm=>by dsimp only [a']; split_ifs <;> simp [ha m hm]) T hT₀ hT
  have he (x : ℕ) : g x=∑m∈I,a' m*reciprocalValue m (d' m) x :=
    sum_congr rfl (fun m hm=>reciprocalProgression_value u x m (hp m hm) (-d) (a m))
  simp_rw [←he] at hv
  have hs := sum_le_sum (s:=S) hrow; rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at hs
  have hsize : (S.card:ℝ)≤X := by exact_mod_cast (card_le_card (show S⊆range X from filter_subset ..)).trans_eq (card_range X)
  have hg := (sum_le_sum_of_subset_of_nonneg (f:=fun x => ‖g x‖^2) (show S⊆range X from filter_subset ..) (fun _ _ _=>sq_nonneg _)).trans hv
  apply hs.trans
  exact (add_le_add (mul_le_mul_of_nonneg_left hg (show (0:ℝ)≤2 by norm_num)) (mul_le_mul_of_nonneg_right hsize (show 0≤128*Real.pi^2 by positivity))).trans_eq (by ring)

private theorem reciprocal_progress_envelope_total (u B X : ℕ) (hu : 0<u) (hB : 0<B) (I : Finset ℕ) (hI : I⊆Icc B (2*B))
    (a : ℕ→ℂ) (ha : ∀m∈I,‖a m‖≤1) (T : ℝ) (hT₀ : 0≤T) (hT : ∀m : ℕ,m≤2*max B (u*X) → (m.divisors.card:ℝ)≤T) :
    (∑L∈range X,hyperbolaModulusEnvelope I a (u*L))≤2*(harmonic (u*X):ℝ)*Real.sqrt ((X:ℝ)*reciprocalEnergyCap B X T) := by
  classical
  let U := Real.sqrt ((X:ℝ)*reciprocalEnergyCap B X T)
  have hT' (m : ℕ) (hm : m∈I) : (m.divisors.card:ℝ)≤T := hT m ((mem_Icc.mp (hI hm)).2.trans (Nat.mul_le_mul_left 2 (le_max_left ..)))
  have hH : 0≤(harmonic ((2*B)^2):ℝ) := by exact_mod_cast (harmonic_pos (by positivity : (2*B)^2≠0)).le
  have hone (h : ℕ) (hh : h∈Icc 1 (u*X)) (d : ℤ) (he : d.natAbs=2*h) :
      (∑L∈(range X).filter (fun L => h<u*L),reciprocalMoment I a (u*L) d)≤U := by
    have hp := mem_Icc.mp hh
    have hd : d≠0 := by intro hz; subst d; simp at he; omega
    have hb := chen_reciprocal_progression_mean_square u B X hu hB I hI d hd a ha T hT₀ hT'
    have hτ := hT d.natAbs (he ▸ Nat.mul_le_mul_left _ (hp.2.trans (le_max_right ..)))
    have hcmp : 2*((X:ℝ)+(2*B:ℝ)^2*(harmonic ((2*B)^2):ℝ))*(8*B*T^3*(d.natAbs.divisors.card:ℝ))+128*Real.pi^2*X≤reciprocalEnergyCap B X T := by
      dsimp only [reciprocalEnergyCap]; gcongr
    let G := (range X).filter (fun L => h<u*L)
    have hs : G⊆(range X).filter (fun L=>d.natAbs≤2*(u*L)) := by intro L hL; obtain ⟨hL,hh⟩ := mem_filter.mp hL; exact mem_filter.mpr ⟨hL,by omega⟩
    have hc : (G.card:ℝ)≤X := by exact_mod_cast (card_le_card (show G⊆range X from filter_subset ..)).trans_eq (card_range X)
    have hsq := (sum_le_sum_of_subset_of_nonneg (f:=fun L => (reciprocalMoment I a (u*L) d)^2) hs (fun i _ _=>sq_nonneg _)).trans (hb.trans hcmp)
    apply Real.le_sqrt_of_sq_le
    exact sq_sum_le_card_mul_sum_sq.trans (mul_le_mul hc hsq (sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg X))
  let w (h L : ℕ) := (h:ℝ)⁻¹*(reciprocalMoment I a (u*L) (2*(h:ℤ))+reciprocalMoment I a (u*L) (-(2*(h:ℤ))))
  have he (L : ℕ) (hL : L∈range X) : hyperbolaModulusEnvelope I a (u*L)=∑h∈Icc 1 (u*X),if h<u*L then w h L else 0 := by
    rw [←sum_filter]; dsimp only [hyperbolaModulusEnvelope,w]; apply sum_congr ?_ (fun _ _=>rfl)
    ext h; simp only [mem_Ioo,mem_filter,mem_Icc]; have := Nat.mul_le_mul_left u (mem_range.mp hL).le; omega
  rw [sum_congr rfl he,sum_comm]
  have hsum (h : ℕ) (hh : h∈Icc 1 (u*X)) : (∑L∈range X,if h<u*L then w h L else 0)≤(h:ℝ)⁻¹*(2*U) := by
    rw [←sum_filter]; dsimp only [w]; rw [←mul_sum,sum_add_distrib]
    exact mul_le_mul_of_nonneg_left ((add_le_add (hone h hh (2*(h:ℤ)) (by rw [Int.natAbs_mul]; rfl)) (hone h hh (-(2*(h:ℤ))) (by rw [Int.natAbs_neg,Int.natAbs_mul]; rfl))).trans_eq (by ring)) (by positivity)
  apply (sum_le_sum hsum).trans_eq; rw [←sum_mul,harmonic_eq_sum_Icc]; push_cast; ring

private theorem reciprocal_progress_modulus_sum {ι : Type*} [DecidableEq ι] (S : Finset ι) (q A J : ι→ℕ)
    (u B X : ℕ) (hu : 0<u) (hB : 0<B) (I : Finset ℕ) (hI : I⊆Icc B (2*B)) (a : ℕ→ℂ) (ha : ∀m∈I,‖a m‖≤1)
    (T F : ℝ) (hT₀ : 0≤T) (hT : ∀m : ℕ,m≤2*max B (u*X) → (m.divisors.card:ℝ)≤T) (hF₀ : 0≤F)
    (hq : ∀i∈S,0<q i ∧ q i<X ∧ (u*q i-2).Coprime (u*q i))
    (hF : ∀L∈range X,((S.filter (fun i=>q i=L)).card:ℝ)≤F) :
    (∑i∈S,‖∑m∈I,a m*hyperbolaRowError (u*q i) (u*q i-2) (A i) (J i) m‖)≤
      F*(2*(harmonic (u*X):ℝ)*Real.sqrt ((X:ℝ)*reciprocalEnergyCap B X T)) := by
  classical
  have h (i : ι) (hi : i∈S) := reciprocal_hyperbola_envelope I a (u*q i) (A i) (J i) (Nat.mul_pos hu (hq i hi).1) (hq i hi).2.2
  apply (sum_le_sum h).trans
  have he (L : ℕ) (hL : L∈range X) : (∑i∈S.filter (fun i => q i=L),hyperbolaModulusEnvelope I a (u*q i))≤F*hyperbolaModulusEnvelope I a (u*L) := by
    rw [sum_congr rfl (fun i hi=>congrArg (fun l=>hyperbolaModulusEnvelope I a (u*l)) (mem_filter.mp hi).2),sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hF L hL) (sum_nonneg (fun k _ => mul_nonneg (by positivity) (add_nonneg (norm_nonneg _) (norm_nonneg _))))
  rw [←sum_fiberwise_of_maps_to (t:=range X) (g:=q) (fun i hi=>mem_range.mpr (hq i hi).2.1)]
  apply (sum_le_sum he).trans; rw [←mul_sum]; exact mul_le_mul_of_nonneg_left (reciprocal_progress_envelope_total u B X hu hB I hI a ha T hT₀ hT) hF₀

open OAI.Problem337 in
set_option maxHeartbeats 700000 in
private theorem reciprocal_shared_lag_box (u B N H d Z X A J : ℕ) (hu : 0<u) (hB : 0<B) (hN : N≤B) (hH : 0<H) (hDX : Z^2<X)
    (S : Finset ℕ) (hS : S⊆Icc 1 Z) (hodd : ∀s∈S,Nat.Coprime 2 (u*s)) (θ : ℝ)
    (T : ℝ) (hT₀ : 0≤T) (hT : ∀m : ℕ,m≤2*max B (u*X) → (m.divisors.card:ℝ)≤T) :
    (∑r∈S,∑t∈S,sharedRow N H u d r t θ A J B (fun _=>1))≤
      H*(T^2*(2*(harmonic (u*X):ℝ)*Real.sqrt ((X:ℝ)*reciprocalEnergyCap B X T))) := by
  classical
  let I := Ico B (B+N)
  have hI : I⊆Icc B (2*B) := by intro m hm; obtain ⟨h₁,h₂⟩:=mem_Ico.mp hm; exact mem_Icc.mpr ⟨h₁,by omega⟩
  let Q (p : ℕ×ℕ) := p.1.lcm p.2
  let E := T^2*(2*(harmonic (u*X):ℝ)*Real.sqrt ((X:ℝ)*reciprocalEnergyCap B X T))
  let h₁ (p : ℕ×ℕ) (hp : p∈S×ˢS) := (mem_Icc.mp (hS (mem_product.mp hp).1)).1
  let h₂ (p : ℕ×ℕ) (hp : p∈S×ˢS) := (mem_Icc.mp (hS (mem_product.mp hp).2)).1
  have hQ (p : ℕ×ℕ) (hp : p∈S×ˢS) : 0<Q p ∧ Q p<X := by
    obtain ⟨hs,ht⟩:=mem_product.mp hp; refine ⟨Nat.lcm_pos (h₁ p hp) (h₂ p hp),?_⟩
    exact ((Nat.lcm_le_mul (h₁ p hp) (h₂ p hp)).trans ((Nat.mul_le_mul (mem_Icc.mp (hS hs)).2 (mem_Icc.mp (hS ht)).2).trans_eq (sq Z).symm)).trans_lt hDX
  let G := (S×ˢS).filter (fun p=>(u*p.1).gcd (u*p.2)∣d)
  let a (m : ℕ) := ((H-m*d:ℕ):ℂ)/(H:ℂ)*(RealPhase.phase θ)^m
  have hα (m : ℕ) (_ : m∈I) : ‖a m‖≤1 := by
    simp only [a,norm_mul,norm_div,Complex.norm_natCast,norm_pow,RealPhase.norm_phase,one_pow,mul_one]
    exact (div_le_one (by exact_mod_cast hH)).mpr (by exact_mod_cast Nat.sub_le H (m*d))
  have ex (p : ℕ×ℕ) (hp : p∈G) : ∃ b : ℕ,b<u*Q p ∧ (u*Q p-2).Coprime (u*Q p) ∧ ∀m i : ℕ,
      (u*p.1∣m*i+2 ∧ u*p.2∣m*(i+d)+2) ↔ Nat.ModEq (u*Q p) (m*(i+b)) (u*Q p-2) := by
    have hh := reciprocal_crt_fixed_shift (u*p.1) (u*p.2) d (Nat.mul_pos hu (h₁ p (mem_filter.mp hp).1)) (Nat.mul_pos hu (h₂ p (mem_filter.mp hp).1))
      (hodd _ (mem_product.mp (mem_filter.mp hp).1).1) (hodd _ (mem_product.mp (mem_filter.mp hp).1).2) (mem_filter.mp hp).2
    simpa only [Nat.lcm_mul_left,Q] using hh
  let b (p : ℕ×ℕ) := if hp : p∈G then (ex p hp).choose else 0
  have hq (p : ℕ×ℕ) (hp : p∈G) : 0<Q p ∧ Q p<X ∧ (u*Q p-2).Coprime (u*Q p) :=
    ⟨(hQ p (mem_filter.mp hp).1).1,(hQ p (mem_filter.mp hp).1).2,(ex p hp).choose_spec.2.1⟩
  have hfiber (L : ℕ) (hL : L∈range X) : ((G.filter (fun p=>Q p=L)).card:ℝ)≤T^2 := by
    by_cases hz : L=0
    · have he : G.filter (fun p=>Q p=L)=∅ := by
        apply eq_empty_iff_forall_notMem.mpr; intro p hp; obtain ⟨hp,he⟩:=mem_filter.mp hp; have := (hq p hp).1; omega
      rw [he,card_empty,Nat.cast_zero]; exact sq_nonneg _
    have hs : G.filter (fun p=>Q p=L)⊆(S×ˢS).filter (fun p=>p.1.lcm p.2=L) := fun p hp=>mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩
    have hh := (card_le_card hs).trans (dispersion_lcm_fiber S L (Nat.pos_of_ne_zero hz))
    have hX : X≤u*X := by simpa using Nat.mul_le_mul_right X hu
    have ht := hT L ((mem_range.mp hL).le.trans (hX.trans ((le_max_right B (u*X)).trans (by omega))))
    exact (by exact_mod_cast hh : ((G.filter (fun p=>Q p=L)).card:ℝ)≤(L.divisors.card:ℝ)^2).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ht 2)
  have hrow (p : ℕ×ℕ) (hp : p∈G) : (∑n∈range N,chenDispersionCenteredRow (u*p.1) (u*p.2) d A J H θ (fun _=>1) (B+n)) =
      (H:ℂ)*∑m∈I,a m*hyperbolaRowError (u*Q p) (u*Q p-2) (A+b p) J m := by
    have he (m j : ℕ) : (u*p.1∣m*(A+j)+2 ∧ u*p.2∣m*(A+j+d)+2) ↔ Nat.ModEq (u*Q p) (m*(A+b p+j)) (u*Q p-2) := by
      have h := (ex p hp).choose_spec.2.2 m (A+j)
      simpa only [b,dif_pos hp,Nat.add_right_comm A j] using h
    dsimp only [I]; rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left,mul_sum]; apply sum_congr rfl; intro n _
    simp only [chenDispersionCenteredRow,hyperbolaRowError,Nat.lcm_mul_left,Q,one_mul,he,←mul_sum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    dsimp only [a]; have hH' : (H:ℂ)≠0 := by exact_mod_cast hH.ne'
    field_simp
  have hb := reciprocal_progress_modulus_sum G Q (fun p=>A+b p) (fun _=>J) u B X hu hB I hI a hα T (T^2) hT₀ hT (sq_nonneg _) hq hfiber
  dsimp only [sharedRow]; rw [←sum_product (f:=fun p : ℕ×ℕ=>if (u*p.1).gcd (u*p.2)∣d then ‖∑n∈range N,chenDispersionCenteredRow (u*p.1) (u*p.2) d A J H θ (fun _=>1) (B+n)‖ else 0),←sum_filter]
  change (∑p∈G,_)≤_; rw [sum_congr rfl (fun p hp=>(congrArg norm (hrow p hp)).trans (norm_mul ..)),←mul_sum,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)

open OAI.Problem337 in
theorem chen_shared_modulus_average (B N H K : ℕ) (hB : 0<B) (hN : N≤B) (hH : 0<H)
    (G : Finset ℕ) (S : ℕ→Finset ℕ) (Z : ℕ→ℕ) (hu : ∀u∈G,0<u) (hS : ∀u∈G,S u⊆Icc 1 (Z u))
    (hodd : ∀u∈G,∀r∈S u,Nat.Coprime 2 (u*r)) (θ : ℕ→ℝ) (A J : ℕ→ℕ)
    (T : ℝ) (hT₀ : 0≤T) (hT : ∀u∈G,∀m : ℕ,m≤2*max B (u*((Z u)^2+1)) → (m.divisors.card:ℝ)≤T) :
    chenSharedCenteredMass N H K G S θ A J (fun _=>B) (fun _ _=>1)≤
      K*H*T^2*∑u∈G,2*(harmonic (u*((Z u)^2+1)):ℝ)*Real.sqrt ((((Z u)^2+1:ℕ):ℝ)*reciprocalEnergyCap B ((Z u)^2+1) T) := by
  classical
  let X (u : ℕ) := (Z u)^2+1
  let E (u : ℕ) := 2*(harmonic (u*X u):ℝ)*Real.sqrt ((X u:ℝ)*reciprocalEnergyCap B (X u) T)
  have hrow (u : ℕ) (hgu : u∈G) :
      (u:ℝ)*(∑d∈Ioc 0 K,∑r∈S u,∑t∈S u,sharedRow N H u d r t (θ d) (A d) (J d) B (fun _=>1)) ≤ K*(H*(T^2*E u)) := by
    let f (d : ℕ) := ∑r∈S u,∑t∈S u,sharedRow N H u d r t (θ d) (A d) (J d) B (fun _=>1)
    have hf (d : ℕ) : f d≤H*(T^2*E u) := reciprocal_shared_lag_box u B N H d (Z u) (X u) (A d) (J d) (hu u hgu) hB hN hH (Nat.lt_succ_self _)
      (S u) (hS u hgu) (hodd u hgu) (θ d) T hT₀ (hT u hgu)
    have hf₀ (d : ℕ) (hd : ¬u∣d) : f d=0 := by
      dsimp only [f]; apply sum_eq_zero; intro r _; apply sum_eq_zero; intro t _; rw [sharedRow,if_neg]
      exact fun h=>hd ((Nat.dvd_gcd (dvd_mul_right _ _) (dvd_mul_right _ _)).trans h)
    have he : (∑d∈Ioc 0 K,f d)=∑k∈Ioc 0 (K/u),f (u*k) := by
      rw [←multiple_lags K u (hu u hgu) f,sum_filter]; apply sum_congr rfl; intro d _; by_cases hd : u∣d <;> simp [hd,hf₀]
    have hs:=sum_le_sum (s:=Ioc 0 (K/u)) (fun k _=>hf (u*k)); rw [sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul] at hs
    change (u:ℝ)*(∑d∈Ioc 0 K,f d)≤_; rw [he]
    apply (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg u)).trans; rw [←mul_assoc]
    have hp : 0<u*X u := Nat.mul_pos (hu u hgu) (Nat.succ_pos _)
    have hh : 0≤(harmonic (u*X u):ℝ) := by exact_mod_cast (harmonic_pos hp.ne').le
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_div_le K u) (by dsimp [E]; positivity)
  apply (sum_le_sum hrow).trans_eq
  dsimp only [E,X]; simp_rw [mul_assoc,←mul_sum]

private theorem reciprocal_shared_size (u B Z : ℕ) (hB : 0<B) (hZ : 0<Z) (T : ℝ) (hT : 1≤T)
    (hh : (harmonic ((2*B)^2):ℝ)≤2*T) (hu : (harmonic (u*(Z^2+1)):ℝ)≤2*T) :
    2*(harmonic (u*(Z^2+1)):ℝ)*Real.sqrt (((Z^2+1:ℕ):ℝ)*reciprocalEnergyCap B (Z^2+1) T)
      ≤512*T^4*((Z:ℝ)^2*Real.sqrt B+Z*B*Real.sqrt B) := by
  let X := Z^2+1
  let b := (B:ℝ)
  let z := (Z:ℝ)
  have hb : 1≤b := by change (1:ℝ)≤B; exact_mod_cast hB
  have hz : 1≤z := by change (1:ℝ)≤Z; exact_mod_cast hZ
  have ht₀ : 0≤T := zero_le_one.trans hT
  have hz₀ : 0≤z := zero_le_one.trans hz
  have hb₀ : 0≤b := zero_le_one.trans hb
  have hx : (X:ℝ)≤2*z^2 := by change ((Z^2+1:ℕ):ℝ)≤2*(Z:ℝ)^2; push_cast; nlinarith only [one_le_pow₀ hz (n:=2)]
  have h₀ : 0≤(harmonic ((2*B)^2):ℝ) := by exact_mod_cast (harmonic_pos (by positivity : (2*B)^2≠0)).le
  have hT₄ : T^4≤T^6 := pow_le_pow_right₀ hT (by decide)
  have hT₅ : T^5≤T^6 := pow_le_pow_right₀ hT (by decide)
  have hc : reciprocalEnergyCap B X T≤(32*z^2*b+128*b^3)*T^6+4096*z^2*(b*T^6) := by
    have hbase : 2*((X:ℝ)+(2*b)^2*(harmonic ((2*B)^2):ℝ))*(8*b*T^3*T)≤(32*z^2*b)*T^4+(128*b^3)*T^5 := by
      apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hx (mul_le_mul_of_nonneg_left hh (sq_nonneg _))) (show (0:ℝ)≤2 by norm_num)) (by positivity : 0≤8*b*T^3*T)).trans_eq; ring
    have hπ : Real.pi^2≤16 := by nlinarith only [mul_self_le_mul_self Real.pi_pos.le Real.pi_lt_four.le]
    have hπX : 128*Real.pi^2*(X:ℝ)≤4096*z^2 := by
      calc _ ≤ 128*16*(2*z^2) := mul_le_mul (mul_le_mul_of_nonneg_left hπ (by norm_num)) hx (Nat.cast_nonneg _) (by norm_num)
           _ = _ := by ring
    have hh₄ := mul_le_mul_of_nonneg_left hT₄ (show 0≤32*z^2*b by positivity)
    have hh₅ := mul_le_mul_of_nonneg_left hT₅ (show 0≤128*b^3 by positivity)
    have hh₁ := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hb (one_le_pow₀ hT (n:=6))) (show 0≤4096*z^2 by positivity)
    change 2*((X:ℝ)+(2*b)^2*(harmonic ((2*B)^2):ℝ))*(8*b*T^3*T)+128*Real.pi^2*X≤_
    linarith only [hbase,hπX,hh₄,hh₅,hh₁]
  have hcap₀ : 0≤reciprocalEnergyCap B X T := by dsimp only [reciprocalEnergyCap]; positivity
  have hs : Real.sqrt ((X:ℝ)*reciprocalEnergyCap B X T)≤128*T^3*(z^2*Real.sqrt b+z*b*Real.sqrt b) := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    apply (mul_le_mul hx hc hcap₀ (by positivity)).trans
    have hq : ((z^2*Real.sqrt b+z*b*Real.sqrt b)^2)≥(z^2)^2*b+(z*b)^2*b := by
      have h₁ : (z^2*Real.sqrt b)^2=(z^2)^2*b := by rw [mul_pow,Real.sq_sqrt hb₀]
      have h₂ : (z*b*Real.sqrt b)^2=(z*b)^2*b := by rw [mul_pow,Real.sq_sqrt hb₀]
      nlinarith only [h₁,h₂,mul_nonneg (show 0≤z^2*Real.sqrt b by positivity) (show 0≤z*b*Real.sqrt b by positivity)]
    apply LE.le.trans _ (mul_le_mul_of_nonneg_left hq (sq_nonneg (128*T^3)) |>.trans_eq (mul_pow _ _ _).symm)
    nlinarith only [show 0≤z^4*b*T^6 by positivity,show 0≤z^2*b^3*T^6 by positivity]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hu (show (0:ℝ)≤2 by norm_num)) hs (Real.sqrt_nonneg _) (by positivity)).trans_eq (by dsimp only [b,z]; ring)

open OAI.Problem337 in
theorem chen_shared_modulus_cost (B N H K C D V : ℕ) (hB : 0<B) (hN : N≤B) (hH : 0<H)
    (G : Finset ℕ) (S : ℕ→Finset ℕ) (Z : ℕ→ℕ) (hG : G⊆Icc 1 V)
    (hZ : ∀u∈G,0<Z u ∧ Z u≤C ∧ u*Z u≤D) (hS : ∀u∈G,S u⊆Icc 1 (Z u))
    (hodd : ∀u∈G,∀r∈S u,Nat.Coprime 2 (u*r)) (θ : ℕ→ℝ) (A J : ℕ→ℕ)
    (T : ℝ) (hT : 1≤T) (hdiv : ∀u∈G,∀m : ℕ,m≤2*max B (u*((Z u)^2+1)) → (m.divisors.card:ℝ)≤T)
    (hh : (harmonic ((2*B)^2):ℝ)≤2*T) (hU : ∀u∈G,(harmonic (u*((Z u)^2+1)):ℝ)≤2*T) :
    chenSharedCenteredMass N H K G S θ A J (fun _=>B) (fun _ _=>1)≤
      512*K*H*T^6*(harmonic V:ℝ)*((D:ℝ)*C*Real.sqrt B+D*B*Real.sqrt B) := by
  have hu (u : ℕ) (h : u∈G) : 0<u := (mem_Icc.mp (hG h)).1
  have ht := zero_le_one.trans hT
  let Y := ((D:ℝ)*C*Real.sqrt B+D*B*Real.sqrt B)
  have hrow (u : ℕ) (hg : u∈G) :
      2*(harmonic (u*((Z u)^2+1)):ℝ)*Real.sqrt ((((Z u)^2+1:ℕ):ℝ)*reciprocalEnergyCap B ((Z u)^2+1) T)≤(u:ℝ)⁻¹*(512*T^4*Y) := by
    obtain ⟨h₁,h₂,h₃⟩:=hZ u hg
    apply (reciprocal_shared_size u B (Z u) hB h₁ T hT hh (hU u hg)).trans
    have hp : (0:ℝ)<u := by exact_mod_cast hu u hg
    have hd : (u:ℝ)*(Z u)≤D := by exact_mod_cast h₃
    have hc : (Z u:ℝ)≤C := by exact_mod_cast h₂
    rw [mul_comm ((u:ℝ)⁻¹),←div_eq_mul_inv,le_div_iff₀ hp]
    calc
      _ = 512*T^4*((u*(Z u:ℝ))*(Z u)*Real.sqrt B+(u*(Z u:ℝ))*B*Real.sqrt B) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul hd hc (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)) (Real.sqrt_nonneg _))) (by positivity)
  have hrec : (∑u∈G,(u:ℝ)⁻¹)≤(harmonic V:ℝ) := by
    apply (sum_le_sum_of_subset_of_nonneg hG (fun _ _ _=>by positivity)).trans_eq; simp [harmonic_eq_sum_Icc]
  have hs := sum_le_sum hrow; rw [←sum_mul] at hs
  have hY : 0≤Y := by dsimp only [Y]; positivity
  have ha := chen_shared_modulus_average B N H K hB hN hH G S Z hu hS hodd θ A J T ht hdiv
  exact (ha.trans (mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_right hrec (by positivity))) (by positivity))).trans_eq (by dsimp only [Y]; ring)

private theorem reciprocal_shared_cost_scales (v A C D V : ℕ) (hv : 1≤v)
    (hA : (A:ℝ)≤(v:ℝ)^(217/6:ℝ)) (hC : (C:ℝ)≤4*(v:ℝ)^(4563/125:ℝ))
    (hD : D≤v^41) (hV : (V:ℝ)≤2*(v:ℝ)^(57/5:ℝ)) :
    let T := (v:ℝ)^(1/256:ℝ)
    let W := (v:ℝ)^(7/20:ℝ)
    T^8*W*((D:ℝ)*C*Real.sqrt A+D*A*Real.sqrt A)≤5*(v:ℝ)^96 ∧
    (A:ℝ)*V*T^4*W≤2*(v:ℝ)^48 ∧ T*W≤(v:ℝ)^7 := by
  intro T W
  have h₁ : (1:ℝ)≤v := by exact_mod_cast hv
  have h₀ : (0:ℝ)<v := zero_lt_one.trans_le h₁
  have hs : Real.sqrt A≤(v:ℝ)^(217/12:ℝ) := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩; rw [←Real.rpow_mul_natCast h₀.le,show (217/12:ℝ)*(2:ℕ)=217/6 by norm_num]; exact hA
  have hd : (D:ℝ)≤(v:ℝ)^(41:ℝ) := by norm_num; exact_mod_cast hD
  have one (n : ℕ) (a : ℝ) (h : a≤n) : (v:ℝ)^a≤(v:ℝ)^n :=
    (Real.rpow_le_rpow_of_exponent_le h₁ h).trans_eq (Real.rpow_natCast ..)
  have hleft : T^8*W*((D:ℝ)*C*Real.sqrt A)≤4*(v:ℝ)^96 := by
    calc _ ≤ T^8*W*((v:ℝ)^(41:ℝ)*(4*(v:ℝ)^(4563/125:ℝ))*(v:ℝ)^(217/12:ℝ)) :=
           mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul hd hC (Nat.cast_nonneg _) (by positivity)) hs (Real.sqrt_nonneg _) (by positivity)) (by dsimp [T,W]; positivity)
         _ = 4*(v:ℝ)^((1/256:ℝ)*8+7/20+41+4563/125+217/12) := by
           dsimp only [T,W]; rw [←Real.rpow_mul_natCast h₀.le]; simp only [Real.rpow_add h₀]; norm_num; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (one 96 _ (by norm_num)) (by norm_num)
  have hright : T^8*W*((D:ℝ)*A*Real.sqrt A)≤(v:ℝ)^96 := by
    calc _ ≤ T^8*W*((v:ℝ)^(41:ℝ)*(v:ℝ)^(217/6:ℝ)*(v:ℝ)^(217/12:ℝ)) :=
           mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul hd hA (Nat.cast_nonneg _) (by positivity)) hs (Real.sqrt_nonneg _) (by positivity)) (by dsimp [T,W]; positivity)
         _ = (v:ℝ)^((1/256:ℝ)*8+7/20+41+217/6+217/12) := by
           dsimp only [T,W]; rw [←Real.rpow_mul_natCast h₀.le]; simp only [Real.rpow_add h₀]; norm_num; ring
         _ ≤ _ := one 96 _ (by norm_num)
  refine ⟨by linarith only [hleft,hright],?_,?_⟩
  · calc _ ≤ ((v:ℝ)^(217/6:ℝ))*(2*(v:ℝ)^(57/5:ℝ))*T^4*W := by
           apply mul_le_mul_of_nonneg_right _ (by dsimp only [W]; positivity); apply mul_le_mul_of_nonneg_right _ (by dsimp only [T]; positivity)
           exact mul_le_mul hA hV (Nat.cast_nonneg _) (by positivity)
         _ = 2*(v:ℝ)^((217/6:ℝ)+57/5+(1/256)*4+7/20) := by
           dsimp only [T,W]; rw [←Real.rpow_mul_natCast h₀.le]; simp only [Real.rpow_add h₀]; norm_num; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (one 48 _ (by norm_num)) (by norm_num)
  · dsimp only [T,W]; rw [←Real.rpow_add h₀]; exact one 7 _ (by norm_num)

open OAI.Problem337 in
set_option maxHeartbeats 700000 in
set_option maxRecDepth 3000 in
private theorem reciprocal_shared_const_box : ∀ᶠ v : ℕ in atTop,∀ A N H M J j K U C V q : ℕ,
    ∀ S : Finset ℕ,∀ a w : ℕ→ℂ,∀ θ : ℝ,∀ c : ℤ,
    0<A → N≤A → (A:ℝ)≤(v:ℝ)^(217/6:ℝ) → 0<C → (C:ℝ)≤4*(v:ℝ)^(4563/125:ℝ) →
    (V:ℝ)≤2*(v:ℝ)^(57/5:ℝ) → V≤v^41 → C^2≤v^100 → (2*A)^2≤v^100 → 2*max A (V*(C^2+1))≤v^100 →
    v^48≤H → K≤v^12 → N*K≤H → H≤A*(K+1) → v^60≤j → N*J≤v^36*(2*j) →
    (∀s∈S,s≤v^41) → (∀s∈S,∃u∈Icc 1 V,∃r∈Icc 1 C,u*r=s) → (∀s∈S,Nat.Coprime 2 s) →
    v^8≤q → q*v^8≤H → 2*H≤v^100 → U+2≤v^100 → IsCoprime c (q:ℤ) → |θ-(c:ℝ)/q|≤1/(q:ℝ)^2 →
    (∀m∈range N,‖a (A+m)‖≤1) → (∀s∈S,‖w s‖≤1) →
    (∀m∈range N,∀i∈Ico M (M+J),H≤(A+m)*i ∧ (A+m)*i≤U) →
    chenSievedBoxEnergy A N H M J U S a (fun _=>1) w θ*(v:ℝ)^(7/20:ℝ)≤22000*(v:ℝ)^36*j*(H:ℝ)^2 := by
  filter_upwards [chen_shared_unit_power,reciprocal_height,eventually_ge_atTop (1:ℕ)] with v hu ht hv
  intro A N H M J j K U C V q S a w θ c hA hN hAv hC hCv hV hVD hC₂ hA₂ hsize hH hK hNK hcut hj hNJ hD hfac hodd hq hqH hH' hU hc hθ ha hw hx
  let T := (v:ℝ)^(1/256:ℝ)
  let W := (v:ℝ)^(7/20:ℝ)
  have hv₁ : (1:ℝ)≤v := by exact_mod_cast hv
  have hT : 1≤T := Real.one_le_rpow hv₁ (by norm_num)
  have hT₀ := zero_le_one.trans hT
  have hW₀ : 0≤W := Real.rpow_nonneg (Nat.cast_nonneg _) _
  obtain ⟨F,hF,hFS,he⟩ := factor_assignment V C S w hfac
  let G := Icc 1 V
  let Z (u : ℕ) := min C (v^41/u)
  have hz (u : ℕ) (hg : u∈G) : 0<Z u ∧ Z u≤C ∧ u*Z u≤v^41 := by
    obtain ⟨hp,hl⟩:=mem_Icc.mp hg
    exact ⟨lt_min hC ((Nat.div_pos (hl.trans hVD) hp)),min_le_left ..,(Nat.mul_le_mul_left u (min_le_right ..)).trans (Nat.mul_div_le ..)⟩
  have hF' (u : ℕ) (hg : u∈G) : F u⊆Icc 1 (Z u) := by
    intro r hr; obtain ⟨h₁,h₂⟩:=mem_Icc.mp (hF u hg hr)
    exact mem_Icc.mpr ⟨h₁,le_min h₂ ((Nat.le_div_iff_mul_le (mem_Icc.mp hg).1).mpr (by simpa only [Nat.mul_comm r u] using hD _ (hFS u hg r hr)))⟩
  have hsmall (u : ℕ) (hg : u∈G) : 2*max A (u*((Z u)^2+1))≤v^100 := by
    apply le_trans _ hsize; gcongr; exact (mem_Icc.mp hg).2; exact (hz u hg).2.1
  have harm (n : ℕ) (hn : n≤v^100) : (harmonic n:ℝ)≤2*T := (harmonic_le_one_add_log _).trans (by linarith only [(ht _ hn).2,hT])
  have hRV := harm V (hVD.trans (Nat.pow_le_pow_right hv (by decide : 41≤100)))
  have ho (u : ℕ) (hg : u∈G) (r : ℕ) (hr : r∈F u) := hodd _ (hFS u hg r hr)
  have hdiv (u : ℕ) (hg : u∈G) (m : ℕ) (hm : m≤2*max A (u*((Z u)^2+1))) := (ht m (hm.trans (hsmall u hg))).1
  have hec := chen_shared_modulus_cost A N H K C (v^41) V hA hN ((pow_pos (by omega :0<v) 48).trans_le hH)
    G F Z (fun _ hg=>hg) hz hF' ho (fun d=>(d:ℝ)*θ) (fun _=>M) (fun d=>J-d) T hT hdiv (harm _ hA₂)
    (fun u hg=>harm _ (by have hh := hsmall u hg; have hl := le_max_right A (u*((Z u)^2+1)); omega))
  let E := chenSharedCenteredMass N H K G F (fun d=>(d:ℝ)*θ) (fun _=>M) (fun d=>J-d) (fun _=>A) (fun _ _=>1)
  let Y := ((v^41:ℕ):ℝ)*C*Real.sqrt A+((v^41:ℕ):ℝ)*A*Real.sqrt A
  let Q := chenSharedUnitMass A N H K G F θ
  let L := (harmonic V:ℝ)
  let R := (v:ℝ)^36*(j:ℝ)*(H:ℝ)^2
  have hQ := hu A N H K C q G F θ c hF hC₂ hNK hK hH hq hqH hH' hc hθ
  change Q*(v:ℝ)^7≤_ at hQ
  have hQ₀ : 0≤Q := by dsimp only [Q,chenSharedUnitMass]; positivity
  have hY₀ : 0≤Y := by dsimp only [Y]; positivity
  have hL₀ : 0≤L := OAI.LargePrimeGaps.harmonic_real_nonneg _
  have hL : L≤2*T := hRV
  have hscale := reciprocal_shared_cost_scales v A C (v^41) V hv hAv hCv le_rfl hV
  change T^8*W*Y≤5*(v:ℝ)^96 ∧ (A:ℝ)*V*T^4*W≤2*(v:ℝ)^48 ∧ T*W≤(v:ℝ)^7 at hscale
  have hNK' : (N:ℝ)*K≤H := by exact_mod_cast hNK
  have hNJ' : (N:ℝ)*J≤2*((v:ℝ)^36*j) := by
    have h : (N:ℝ)*J≤(v:ℝ)^36*(2*j) := by exact_mod_cast hNJ
    linarith only [h]
  have hR : (v:ℝ)^96≤(v:ℝ)^36*j := calc
    _ = (v:ℝ)^36*(v:ℝ)^60 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hj) (by positivity)
  have hd : (N:ℝ)*L*(J*N*H*V*T^3)*W ≤ 8*R := calc
    _ = (N*J:ℝ)*H*((N:ℝ)*V*T^3*L*W) := by ring
    _ ≤ (2*((v:ℝ)^36*j))*H*((A:ℝ)*V*T^3*(2*T)*W) := by gcongr <;> first | exact hNJ' | exact_mod_cast hN | exact hL
    _ = 4*((v:ℝ)^36*j)*H*((A:ℝ)*V*T^4*W) := by ring
    _ ≤ 4*((v:ℝ)^36*j)*H*(2*(v:ℝ)^48) := mul_le_mul_of_nonneg_left hscale.2.1 (by positivity)
    _ ≤ 4*((v:ℝ)^36*j)*H*(2*H) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by exact_mod_cast hH : (v:ℝ)^48≤H) (by norm_num : (0:ℝ)≤2)) (by positivity)
    _ = _ := by dsimp only [R]; ring
  have hg : (N:ℝ)*L*(J*Q)*W ≤ 432*R := calc
    _ ≤ (N:ℝ)*(2*T)*(J*Q)*W := by gcongr
    _ = 2*(N*J:ℝ)*(Q*(T*W)) := by ring
    _ ≤ 2*(2*((v:ℝ)^36*j))*(Q*(v:ℝ)^7) := by gcongr <;> first | exact hNJ' | exact hscale.2.2
    _ ≤ 2*(2*((v:ℝ)^36*j))*(108*(H:ℝ)^2) := by gcongr
    _ = _ := by dsimp only [R]; ring
  change E≤512*K*H*T^6*L*Y at hec
  have hcen : (N:ℝ)*L*E*W ≤ 10240*R := calc
    _ ≤ (N:ℝ)*L*(512*K*H*T^6*L*Y)*W := by gcongr
    _ = 512*(N*K:ℝ)*H*T^6*L^2*(W*Y) := by ring
    _ ≤ 512*(H:ℝ)*H*T^6*(2*T)^2*(W*Y) := by gcongr
    _ = 2048*(H:ℝ)^2*(T^8*W*Y) := by ring
    _ ≤ 2048*(H:ℝ)^2*(5*(v:ℝ)^96) := mul_le_mul_of_nonneg_left hscale.1 (by positivity)
    _ ≤ 2048*(H:ℝ)^2*(5*((v:ℝ)^36*j)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR (by norm_num : (0:ℝ)≤5)) (by positivity)
    _ = _ := by dsimp only [R]; ring
  have hbound := chen_shared_box_centering A N H M J U K V G F a (fun _=>1) (fun u r=>w (u*r)) θ (fun _ hg=>hg) ho ha (by simp)
    (fun u hg r hr=>hw _ (hFS u hg r hr)) hcut hx T (fun m hm i hi=>(ht _ (by have := (hx m hm i hi).2; omega)).1)
  have hlag : chenLagCoefficient (fun _=>1) M=(fun _ _=>1) := by funext d i; simp [chenLagCoefficient]
  rw [hlag] at hbound
  rw [←shared_energy_eq _ _ _ _ _ _ _ F S a (fun _=>1) w θ he]
  apply (mul_le_mul_of_nonneg_right hbound hW₀).trans
  change (N:ℝ)*L*(J*N*H*V*T^3+2*(E+J*Q))*W≤_
  apply LE.le.trans _ (show 22000*R=22000*(v:ℝ)^36*j*(H:ℝ)^2 by dsimp only [R]; ring).le
  linarith only [hd,hg,hcen,show 0≤R by dsimp only [R]; positivity]

open OAI.Problem337 in
private theorem reciprocal_factor_typeII_box : ∀ᶠ v : ℕ in atTop,∀ P H M J U q : ℕ,
    ∀ S : Finset ℕ,∀ a w : ℕ→ℂ,∀ θ : ℝ,∀ c : ℤ,
    P^6≤v → v^48≤H → H≤v^36*v^12 → 2≤M → v^60≤J → (∀s∈S,s≤v^41) →
    (∀s∈S,∃u r : ℕ,0<u ∧ 0<r ∧ u*r=s ∧ (u:ℝ)≤2*(v:ℝ)^(57/5:ℝ) ∧ (r:ℝ)≤4*(v:ℝ)^(4563/125:ℝ)) →
    (∀s∈S,Nat.Coprime 2 s) → v^8≤q → q*v^8≤H → 2*H≤v^100 → U+2≤v^100 →
    IsCoprime c (q:ℤ) → |θ-(c:ℝ)/q|≤1/(q:ℝ)^2 → (∀m∈range (v^36),‖a (v^36+m)‖≤1) → (∀s∈S,‖w s‖≤1) →
    (∀m∈range (v^36),∀i∈Ico M (M+J),H≤(v^36+m)*i ∧ (v^36+m)*i≤U) →
    chenSievedBoxEnergy (v^36) (v^36) H M J U S a (fun i=>(Vaughan.typeIICoefficient P i:ℂ)) w θ*(v:ℝ)^(1/60:ℝ)≤22000*(v:ℝ)^36*J*(H:ℝ)^2 := by
  filter_upwards [reciprocal_shared_const_box,eventually_ge_atTop (4:ℕ)] with v hbox hv
  intro P H M J U q S a w θ c hP hH hHA hM hJ hD hf hodd hq hqH hH' hU hc hθ ha hw hx
  let A := v^36
  let V := ⌊2*(v:ℝ)^(57/5:ℝ)⌋₊
  let C := ⌊4*(v:ℝ)^(4563/125:ℝ)⌋₊
  have hv0 : (0:ℝ)<v := by exact_mod_cast (show 0<v by omega)
  have hv1 : (1:ℝ)≤v := by exact_mod_cast (show 1≤v by omega)
  have hv4 : (4:ℝ)≤v := by exact_mod_cast hv
  have hv2 : 2≤v := by omega
  have hpow (i j : ℕ) (h : i≤j) : v^i≤v^j := Nat.pow_le_pow_right (by omega) h
  have hV : (V:ℝ)≤2*(v:ℝ)^(57/5:ℝ) := Nat.floor_le (by positivity)
  have hC : (C:ℝ)≤4*(v:ℝ)^(4563/125:ℝ) := Nat.floor_le (by positivity)
  have hVr : V≤v^13 := by
    have h₁ : (v:ℝ)^(57/5:ℝ)≤(v:ℝ)^12 := (Real.rpow_le_rpow_of_exponent_le hv1 (by norm_num : (57/5:ℝ)≤12)).trans_eq (by norm_num)
    have he := hV.trans (mul_le_mul (show (2:ℝ)≤v by linarith only [hv4]) h₁ (by positivity) (Nat.cast_nonneg _))
    rw [show (v:ℝ)*(v:ℝ)^12=(v:ℝ)^13 by ring] at he; exact_mod_cast he
  have hCr : C≤v^38 := by
    have h₁ : (v:ℝ)^(4563/125:ℝ)≤(v:ℝ)^37 := (Real.rpow_le_rpow_of_exponent_le hv1 (by norm_num : (4563/125:ℝ)≤37)).trans_eq (by norm_num)
    have he := hC.trans (mul_le_mul hv4 h₁ (by positivity) (Nat.cast_nonneg _))
    rw [show (v:ℝ)*(v:ℝ)^37=(v:ℝ)^38 by ring] at he; exact_mod_cast he
  have hC₀ : 0<C := Nat.floor_pos.mpr (by linarith only [Real.one_le_rpow hv1 (by norm_num : 0≤(4563/125:ℝ))])
  have hfac (s : ℕ) (hs : s∈S) : ∃u∈Icc 1 V,∃r∈Icc 1 C,u*r=s := by
    obtain ⟨u,r,hu,hr,he,h₁,h₂⟩:=hf s hs
    exact ⟨u,mem_Icc.mpr ⟨hu,Nat.le_floor h₁⟩,r,mem_Icc.mpr ⟨hr,Nat.le_floor h₂⟩,he⟩
  have hA : 0<A := pow_pos (by omega) _
  have hPv : P≤v := (Nat.le_self_pow (by decide : 6≠0) P).trans hP
  have hP' : (P:ℝ)≤(v:ℝ)^(1/6:ℝ) := calc
    _ = ((P:ℝ)^6)^(1/6:ℝ) := by rw [←Real.rpow_natCast (P:ℝ) 6,←Real.rpow_mul (Nat.cast_nonneg P)]; norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hP) (by norm_num)
  have hC₂ : C^2≤v^76 := (Nat.pow_le_pow_left hCr 2).trans_eq (by ring)
  have hC₃ : C^2+1≤v^77 := by
    have h := Nat.mul_le_mul_left (v^76) hv2; rw [pow_succ v 76]; have := pow_pos (by omega : 0<v) 76; omega
  have hVC : V*(C^2+1)≤v^90 := (Nat.mul_le_mul hVr hC₃).trans_eq (by ring)
  let E (e : ℕ) := chenSievedBoxEnergy (e*A) (e*(A-1)+1) H (ceilStart M e) (quotientWidth M J e) U S (dilateOuter e a) (fun _=>1) w θ
  have hrow (e : ℕ) (he' : e∈Ioc 0 P) : E e*(v:ℝ)^(7/20:ℝ)≤22000*(v:ℝ)^36*J*(H:ℝ)^2 := by
    obtain ⟨he,hep⟩:=mem_Ioc.mp he'
    let K := H/(e*A)
    have hN : e*(A-1)+1≤e*A := by have h := Nat.mul_sub e A 1; simp only [Nat.mul_one] at h; have := Nat.mul_le_mul_left e hA; omega
    have heA : A≤e*A := by simpa using Nat.mul_le_mul_right A he
    have hK : K≤v^12 := Nat.div_le_of_le_mul (hHA.trans (Nat.mul_le_mul_right _ heA))
    have hNK : (e*(A-1)+1)*K≤H := (Nat.mul_le_mul_right K hN).trans (Nat.mul_div_le H (e*A))
    have hcut : H≤e*A*(K+1) := (Nat.lt_mul_div_succ H (Nat.mul_pos he hA)).le
    have hea : e*A≤v^37 := (Nat.mul_le_mul_right A (hep.trans hPv)).trans_eq (by dsimp only [A]; ring)
    have hAv : ((e*A:ℕ):ℝ)≤(v:ℝ)^(217/6:ℝ) := by
      rw [show (217/6:ℝ)=1/6+36 by norm_num,Real.rpow_add hv0]; push_cast
      apply mul_le_mul ((by exact_mod_cast hep : (e:ℝ)≤P).trans hP') _ (Nat.cast_nonneg _) (by positivity)
      dsimp only [A]; push_cast; norm_num
    have hsize : 2*max (e*A) (V*(C^2+1))≤v^100 := by
      have hn := Nat.mul_le_mul_left 2 (max_le (hea.trans (hpow 37 90 (by decide))) hVC)
      apply hn.trans; apply LE.le.trans _ (hpow 91 100 (by decide)); rw [pow_succ v 90]; nlinarith only [Nat.mul_le_mul_left (v^90) hv2]
    have hA₂ : (2*(e*A))^2≤v^100 := by
      have h₁ : 2*(e*A)≤v^38 := by apply (Nat.mul_le_mul_left 2 hea).trans; rw [pow_succ v 37]; nlinarith only [Nat.mul_le_mul_left (v^37) hv2]
      apply (Nat.pow_le_pow_left h₁ 2).trans; rw [←pow_mul]; exact hpow _ _ (by decide)
    have heJ : e≤J := (hep.trans hPv).trans ((Nat.le_self_pow (by decide : 60≠0) v).trans hJ)
    have hNJ : (e*(A-1)+1)*quotientWidth M J e≤A*(2*J) := calc
      _ ≤ (e*A)*quotientWidth M J e := Nat.mul_le_mul_right _ hN
      _ = A*(e*quotientWidth M J e) := by ring
      _ ≤ _ := Nat.mul_le_mul_left A ((quotient_width_bounds M J e he).2.trans (by omega))
    exact hbox (e*A) (e*(A-1)+1) H (ceilStart M e) (quotientWidth M J e) J K U C V q S (dilateOuter e a) w θ c
      (Nat.mul_pos he hA) hN hAv hC₀ hC hV (hVr.trans (hpow 13 41 (by decide))) (hC₂.trans (hpow 76 100 (by decide))) hA₂ hsize
      hH hK hNK hcut hJ hNJ hD hfac hodd hq hqH hH' hU hc hθ (diluted_norm A A e he hA a ha) hw (diluted_products A A M J e H U he hA hx)
  have h := typeII_energy_dilation P A A H M J U S a w θ hM hA
  change _≤(P:ℝ)*∑e∈Ioc 0 P,E e at h
  have hsum := sum_le_sum hrow
  rw [←sum_mul,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul] at hsum
  have hP₂ : (P:ℝ)^2≤(v:ℝ)^(1/3:ℝ) := (pow_le_pow_left₀ (Nat.cast_nonneg _) hP' 2).trans_eq (by rw [←Real.rpow_mul_natCast hv0.le]; norm_num)
  apply (le_of_mul_le_mul_right (a:=(v:ℝ)^(1/3:ℝ)) _ (Real.rpow_pos_of_pos hv0 _))
  rw [mul_assoc,←Real.rpow_add hv0,show (1/60:ℝ)+1/3=7/20 by norm_num]
  apply (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hv0.le _)).trans
  calc _ = (P:ℝ)*((∑e∈Ioc 0 P,E e)*(v:ℝ)^(7/20:ℝ)) := by ring
       _ ≤ (P:ℝ)*(P*(22000*(v:ℝ)^36*J*(H:ℝ)^2)) := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
       _ = (22000*(v:ℝ)^36*J*(H:ℝ)^2)*(P:ℝ)^2 := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left hP₂ (by positivity)

open OAI.Problem337 in
/-- The two genuine Rosser branches up to the truncated level on the balanced Vaughan box. -/
theorem chen_vaughan_actual_rosser_41 : ∀ᶠ v : ℕ in atTop,
    let x := v^96
    let w := rosserChenCoeff (Taske724d7d203de1af512de02c5_z x-1) (Taske724d7d203de1af512de02c5_root x+1) (roughLevel x) (chenActualQ x) (mediumLevel x)
    ∀ P V M J U q : ℕ,∀ S : Finset ℕ,∀ θ : ℝ,∀ c : ℤ,
    P^6≤v → 2≤M → v^60≤J → S⊆Icc 1 (v^41) → v^8≤q → q*v^8≤v^48 → 2*v^48≤v^100 → U+2≤v^100 →
    IsCoprime c (q:ℤ) → |θ-(c:ℝ)/q|≤1/(q:ℝ)^2 →
    (∀m∈range (v^36),∀i∈Ico M (M+J),v^48≤(v^36+m)*i ∧ (v^36+m)*i≤U) →
    chenSievedBoxEnergy (v^36) (v^36) (v^48) M J U S (fun m=>(Vaughan.longPart V ArithmeticFunction.vonMangoldt m:ℂ))
      (fun i=>(Vaughan.typeIICoefficient P i:ℂ)) (fun s=>(w s:ℂ)) θ*(v:ℝ)^(17/1920:ℝ)≤22000*(v:ℝ)^36*J*((v^48:ℕ):ℝ)^2 := by
  classical
  obtain ⟨n,hn⟩ := eventually_atTop.1 actual_rosser_data
  filter_upwards [reciprocal_factor_typeII_box,chen_actual_rosser_shared_factors_41,reciprocal_height,eventually_ge_atTop n,eventually_ge_atTop (1000:ℕ)] with v hbox hfac hheight hvn hv
  intro x w P V M J U q S θ c hP hM hJ hS hq hqH hH hU hc hθ hx
  let Z := Taske724d7d203de1af512de02c5_z x
  let y := Taske724d7d203de1af512de02c5_root x+1
  have hX := Nat.le_self_pow (by decide : 96≠0) v
  have hdata := hn x (hvn.trans hX)
  have hz : 3≤Z := (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_z_bounds (hv.trans hX)).1
  have hband := actual_band x (by omega : 0<Z)
  have hprod : chenOddProduct (Z-1)=roughProduct x := by dsimp only [Z,roughProduct,chenOddProduct]; rw [Nat.sub_add_cancel (show 1≤_ by omega)]
  have hQ (s : ℕ) (hs : s∈chenBandPrimes (Z-1) y) : chenActualQ x s∣chenOddProduct (Z-1) := hprod.symm ▸ (hdata.2.2 s (hband ▸ hs)).1
  let F := S.filter (fun s=>w s≠0)
  have ho (s : ℕ) (hs : s∈F) : Nat.Coprime 2 s := by
    by_contra h; exact (mem_filter.mp hs).2 (rosser_even_vanish _ _ _ s (by omega : 2≤Z-1) _ _ hQ h)
  have hs (s : ℕ) (hg : s∈F) := mem_Icc.mp (hS (mem_filter.mp hg).1)
  have hf (s : ℕ) (hg : s∈F) : ∃u r : ℕ,0<u ∧ 0<r ∧ u*r=s ∧ (u:ℝ)≤2*(v:ℝ)^(57/5:ℝ) ∧ (r:ℝ)≤4*(v:ℝ)^(4563/125:ℝ) := by
    obtain ⟨u,r,h₁,h₂,h₃,h₄,h₅,_⟩:=hfac s (hs s hg).1 (hs s hg).2 (mem_filter.mp hg).2; exact ⟨u,r,h₁,h₂,h₃,h₄,h₅⟩
  have hw (s : ℕ) (hg : s∈F) : ‖(w s:ℂ)‖≤1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]; exact rosser_coeff_height s _ _ _ (hs s hg).1 _ _ hQ
  let L := (v:ℝ)^(1/256:ℝ)
  let a (m : ℕ) : ℂ := (Vaughan.longPart V ArithmeticFunction.vonMangoldt m:ℂ)/(L:ℂ)
  let b (i : ℕ) : ℂ := Vaughan.typeIICoefficient P i
  have hL : 0<L := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<v by omega)) _
  have ha (m : ℕ) (hm : m∈range (v^36)) : ‖a (v^36+m)‖≤1 := by
    dsimp only [a]; rw [norm_div,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL,div_le_one hL]
    apply (Vaughan.abs_longPart_le V ArithmeticFunction.vonMangoldt _).trans
    rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]; apply ArithmeticFunction.vonMangoldt_le_log.trans
    apply (hheight _ _).2
    have hu := (hx m hm M (mem_Ico.mpr ⟨le_rfl,by have := (pow_pos (by omega :0<v) 60).trans_le hJ; omega⟩)).2
    have hl := Nat.le_mul_of_pos_right (v^36+m) (by omega : 0<M); omega
  have he := hbox P (v^48) M J U q F a (fun s=>(w s:ℂ)) θ c hP le_rfl (by rw [←pow_add]) hM hJ
    (fun s hg=>(hs s hg).2) hf ho hq hqH hH hU hc hθ ha hw hx
  have hscale := sieve_box_scale_outer (v^36) (v^36) (v^48) M J U F a b (fun s=>(w s:ℂ)) θ (L:ℂ)
  have hlc : (L:ℂ)≠0 := by exact_mod_cast hL.ne'
  have hrow (m : ℕ) : (L:ℂ)*a m=(Vaughan.longPart V ArithmeticFunction.vonMangoldt m:ℂ) := by dsimp only [a]; field_simp
  simp only [hrow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL] at hscale
  have hp : L^2*(v:ℝ)^(17/1920:ℝ)=(v:ℝ)^(1/60:ℝ) := by
    dsimp only [L]; rw [←Real.rpow_mul_natCast (Nat.cast_nonneg v),←Real.rpow_add (by exact_mod_cast (show 0<v by omega))]; norm_num
  have heq (m i : ℕ) : dispersionFactor θ b (fun s=>(w s:ℂ)) S m i=dispersionFactor θ b (fun s=>(w s:ℂ)) F m i := by
    dsimp only [dispersionFactor]; congr 1; symm
    apply sum_subset (filter_subset ..); intro s hs hh
    have hh' : w s=0 := by by_contra h; exact hh (mem_filter.mpr ⟨hs,h⟩)
    simp [hh']
  have hfull : chenSievedBoxEnergy (v^36) (v^36) (v^48) M J U S (fun m=>(Vaughan.longPart V ArithmeticFunction.vonMangoldt m:ℂ)) b (fun s=>(w s:ℂ)) θ =
    chenSievedBoxEnergy (v^36) (v^36) (v^48) M J U F (fun m=>(Vaughan.longPart V ArithmeticFunction.vonMangoldt m:ℂ)) b (fun s=>(w s:ℂ)) θ := by simp only [chenSievedBoxEnergy,heq]
  change chenSievedBoxEnergy _ _ _ _ _ _ _ _ b _ _*_≤_
  rw [hfull,hscale,mul_right_comm (L^2),hp,mul_comm ((v:ℝ)^(1/60:ℝ))]; exact he


open private cellBudget cofactor_short_height single_budget_saving from Conjectures.Goldbach.ChenShortTargetWindow

open OAI.Problem337 in
theorem chen_shared_unit_longer_lags : ∀ᶠ v : ℕ in atTop,∀ A B H K Z q : ℕ,∀ G : Finset ℕ,∀ S : ℕ→Finset ℕ,
    ∀ θ : ℝ,∀c : ℤ,(∀u∈G,S u⊆Icc 1 Z) → Z^2≤v^100 → B*K≤H → K≤v^18 → v^48≤H →
    v^4≤q → q*v^4≤H → 2*H≤v^100 → IsCoprime c (q:ℤ) → |θ-(c:ℝ)/q|≤1/(q:ℝ)^2 →
    chenSharedUnitMass A B H K G S θ*(v:ℝ)^3≤108*(H:ℝ)^2 := by
  filter_upwards [cofactor_short_height,eventually_ge_atTop (1:ℕ)] with v ht hv
  intro A B H K Z q G S θ c hS hZ hBK hK hH hq hqH hH' hc hθ
  have hv₀ : 0<v := by omega
  have hv' : (1:ℝ)≤v := by exact_mod_cast hv
  have hx : (0:ℝ)<v := by exact_mod_cast hv₀
  let T := (v:ℝ)^(1/32:ℝ)
  let P := v^100
  let Y := cellBudget H 1 (v^4*K*K) q
  let M := chenSharedUnitMass A B H K G S θ
  have hT : 1≤T := Real.one_le_rpow hv' (by norm_num)
  have hT₀ : 0≤T := zero_le_one.trans hT
  have hTp : T^8≤(v:ℝ) := by
    dsimp only [T]; rw [←Real.rpow_mul_natCast hx.le]; apply (Real.rpow_le_rpow_of_exponent_le hv' (by norm_num : (1/32:ℝ)*(8:ℕ)≤1)).trans_eq (Real.rpow_one _)
  have hR : v^4≤P := Nat.pow_le_pow_right hv (by decide : 4≤100)
  have hK₁ : K≤P := hK.trans (Nat.pow_le_pow_right hv (by decide : 18≤100))
  have hK₂ : v^4*K≤v^22 := (Nat.mul_le_mul_left _ hK).trans_eq (by ring)
  have hK₃ : v^4*K*K≤v^40 := (Nat.mul_le_mul hK₂ hK).trans_eq (by ring)
  have hRKH : v^4*K*K*(v^2)^2≤H := (Nat.mul_le_mul_right _ hK₃).trans ((show v^40*(v^2)^2=v^44 by ring).le.trans ((Nat.pow_le_pow_right hv (by decide : 44≤48)).trans hH))
  have hh : (harmonic P:ℝ)≤2*T := by linarith only [harmonic_le_one_add_log P,(ht P le_rfl).2,hT]
  have hh₀ := OAI.LargePrimeGaps.harmonic_real_nonneg P
  have hlog : 1+Real.log (2*(H:ℝ))≤2*T := by have h := (ht (2*H) hH').2; simp only [Nat.cast_mul,Nat.cast_ofNat] at h; linarith only [h,hT]
  have h := chen_shared_unit_minor_arc A B H K (v^4) P Z q G S θ c hS hZ hBK (pow_pos hv₀ 4) hR hK₁
    (hK₂.trans (Nat.pow_le_pow_right hv (by decide : 22≤100))) (hK₃.trans (Nat.pow_le_pow_right hv (by decide : 40≤100)))
    (hK₃.trans ((Nat.pow_le_pow_right hv (by decide : 40≤48)).trans hH)) ((pow_pos hv₀ 4).trans_le hq)
    ((Nat.le_mul_of_pos_right q (pow_pos hv₀ 4)).trans hqH) hc hθ T hT₀ (fun n hn => (ht n (mem_Ioc.mp hn).2).1)
  change M≤H*T^2*(harmonic P:ℝ)*(T^4*Y+K*T^2*((B:ℝ)/(v^4:ℕ)+1)*(harmonic P:ℝ)) at h
  have hY := single_budget_saving H (v^4*K*K) q (v^2) (pow_pos hv₀ 2) hRKH (by convert hq using 1 <;> ring) (by convert hqH using 1 <;> ring)
  have hY' : Y*(v:ℝ)^4≤50*(H:ℝ)*T := by
    rw [show ((v^2:ℕ):ℝ)^2=(v:ℝ)^4 by push_cast; ring] at hY
    exact hY.trans ((mul_le_mul_of_nonneg_left hlog (by positivity)).trans_eq (by ring))
  have htail : ((K:ℝ)*((B:ℝ)/(v^4:ℕ)+1))*(v:ℝ)^4≤2*H := by
    have he : ((K:ℝ)*((B:ℝ)/(v^4:ℕ)+1))*(v:ℝ)^4 = (K:ℝ)*B+K*(v:ℝ)^4 := by push_cast; field_simp [hx.ne']
    rw [he]
    have h₁ : (K:ℝ)*B≤H := by exact_mod_cast (show K*B≤H by simpa only [Nat.mul_comm K] using hBK)
    have h₂ : (K:ℝ)*(v:ℝ)^4≤H := by exact_mod_cast (show K*v^4≤H by rw [Nat.mul_comm]; exact hK₂.trans ((Nat.pow_le_pow_right hv (by decide : 22≤48)).trans hH))
    linarith only [h₁,h₂]
  have hcost : (T^4*Y+(K:ℝ)*T^2*((B:ℝ)/(v^4:ℕ)+1)*(harmonic P:ℝ))*(v:ℝ)^4≤54*(H:ℝ)*T^5 := by
    have h₁ := mul_le_mul_of_nonneg_left hY' (pow_nonneg hT₀ 4)
    have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul htail hh hh₀ (by positivity)) (sq_nonneg T)
    have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT (by decide : 3≤5)) (Nat.cast_nonneg H (α:=ℝ))
    nlinarith only [h₁,h₂,h₃]
  apply le_of_mul_le_mul_left (a:=(v:ℝ)) _ hx
  calc (v:ℝ)*(M*v^3)=M*v^4 := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right h (pow_nonneg hx.le 4)
       _ = H*T^2*(harmonic P:ℝ)*((T^4*Y+(K:ℝ)*T^2*((B:ℝ)/(v^4:ℕ)+1)*(harmonic P:ℝ))*v^4) := by ring
       _ ≤ (H*T^2*(2*T))*(54*(H:ℝ)*T^5) := (mul_le_mul_of_nonneg_left hcost (mul_nonneg (mul_nonneg (Nat.cast_nonneg H) (sq_nonneg T)) hh₀)).trans
           (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity)) (by positivity))
       _ = T^8*(108*(H:ℝ)^2) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right hTp (by positivity)


private theorem reciprocal_complete_cost_scales (v A C D V : ℕ) (hv : 1≤v)
    (hA : (A:ℝ)≤(v:ℝ)^(187/6:ℝ)) (hC : (C:ℝ)≤4*(v:ℝ)^(32:ℝ))
    (hD : (D:ℝ)≤2*(v:ℝ)^(5988/125:ℝ)) (hV : (V:ℝ)≤2*(v:ℝ)^(16:ℝ)) :
    let T := (v:ℝ)^(1/256:ℝ)
    let W := (v:ℝ)^(7/20:ℝ)
    T^8*W*((D:ℝ)*C*Real.sqrt A+D*A*Real.sqrt A)≤10*(v:ℝ)^96 ∧
    (A:ℝ)*V*T^4*W≤2*(v:ℝ)^48 ∧ T*W≤(v:ℝ)^3 := by
  intro T W
  have h₁ : (1:ℝ)≤v := by exact_mod_cast hv
  have h₀ : (0:ℝ)<v := zero_lt_one.trans_le h₁
  have hs : Real.sqrt A≤(v:ℝ)^(187/12:ℝ) := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩; rw [←Real.rpow_mul_natCast h₀.le,show (187/12:ℝ)*(2:ℕ)=187/6 by norm_num]; exact hA
  have hd := hD
  have one (n : ℕ) (a : ℝ) (h : a≤n) : (v:ℝ)^a≤(v:ℝ)^n :=
    (Real.rpow_le_rpow_of_exponent_le h₁ h).trans_eq (Real.rpow_natCast ..)
  have hleft : T^8*W*((D:ℝ)*C*Real.sqrt A)≤8*(v:ℝ)^96 := by
    calc _ ≤ T^8*W*((2*(v:ℝ)^(5988/125:ℝ))*(4*(v:ℝ)^(32:ℝ))*(v:ℝ)^(187/12:ℝ)) :=
           mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul hd hC (Nat.cast_nonneg _) (by positivity)) hs (Real.sqrt_nonneg _) (by positivity)) (by dsimp [T,W]; positivity)
         _ = 8*(v:ℝ)^((1/256:ℝ)*8+7/20+5988/125+32+187/12) := by
           dsimp only [T,W]; rw [←Real.rpow_mul_natCast h₀.le]; simp only [Real.rpow_add h₀]; norm_num; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (one 96 _ (by norm_num)) (by norm_num)
  have hright : T^8*W*((D:ℝ)*A*Real.sqrt A)≤2*(v:ℝ)^96 := by
    calc _ ≤ T^8*W*((2*(v:ℝ)^(5988/125:ℝ))*(v:ℝ)^(187/6:ℝ)*(v:ℝ)^(187/12:ℝ)) :=
           mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul hd hA (Nat.cast_nonneg _) (by positivity)) hs (Real.sqrt_nonneg _) (by positivity)) (by dsimp [T,W]; positivity)
         _ = 2*(v:ℝ)^((1/256:ℝ)*8+7/20+5988/125+187/6+187/12) := by
           dsimp only [T,W]; rw [←Real.rpow_mul_natCast h₀.le]; simp only [Real.rpow_add h₀]; norm_num; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (one 96 _ (by norm_num)) (by norm_num)
  refine ⟨by linarith only [hleft,hright],?_,?_⟩
  · calc _ ≤ ((v:ℝ)^(187/6:ℝ))*(2*(v:ℝ)^(16:ℝ))*T^4*W := by
           apply mul_le_mul_of_nonneg_right _ (by dsimp only [W]; positivity); apply mul_le_mul_of_nonneg_right _ (by dsimp only [T]; positivity)
           exact mul_le_mul hA hV (Nat.cast_nonneg _) (by positivity)
         _ = 2*(v:ℝ)^((187/6:ℝ)+16+(1/256)*4+7/20) := by
           dsimp only [T,W]; rw [←Real.rpow_mul_natCast h₀.le]; simp only [Real.rpow_add h₀]; norm_num; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (one 48 _ (by norm_num)) (by norm_num)
  · dsimp only [T,W]; rw [←Real.rpow_add h₀]; exact one 3 _ (by norm_num)

open OAI.Problem337 in
set_option maxHeartbeats 700000 in
set_option maxRecDepth 3000 in
private theorem reciprocal_complete_const_box : ∀ᶠ v : ℕ in atTop,∀ A N H M J B j K U C V D q : ℕ,
    ∀ S : Finset ℕ,∀ a w : ℕ→ℂ,∀ θ : ℝ,∀ c : ℤ,
    0<A → N≤A → (A:ℝ)≤(v:ℝ)^(187/6:ℝ) → 0<C → (C:ℝ)≤4*(v:ℝ)^(32:ℝ) →
    (V:ℝ)≤2*(v:ℝ)^(16:ℝ) → V≤D → D≤v^49 → (D:ℝ)≤2*(v:ℝ)^(5988/125:ℝ) → C^2≤v^100 → (2*A)^2≤v^100 → 2*max A (V*(C^2+1))≤v^100 →
    v^48≤H → K≤v^18 → N*K≤H → H≤A*(K+1) → v^96≤B*j → N*J≤B*(2*j) →
    (∀s∈S,s≤D) → (∀s∈S,∃u∈Icc 1 V,∃r∈Icc 1 C,u*r=s) → (∀s∈S,Nat.Coprime 2 s) →
    v^4≤q → q*v^4≤H → 2*H≤v^100 → U+2≤v^100 → IsCoprime c (q:ℤ) → |θ-(c:ℝ)/q|≤1/(q:ℝ)^2 →
    (∀m∈range N,‖a (A+m)‖≤1) → (∀s∈S,‖w s‖≤1) →
    (∀m∈range N,∀i∈Ico M (M+J),H≤(A+m)*i ∧ (A+m)*i≤U) →
    chenSievedBoxEnergy A N H M J U S a (fun _=>1) w θ*(v:ℝ)^(7/20:ℝ)≤44000*(B:ℝ)*j*(H:ℝ)^2 := by
  filter_upwards [chen_shared_unit_longer_lags,reciprocal_height,eventually_ge_atTop (1:ℕ)] with v hu ht hv
  intro A N H M J B j K U C V D q S a w θ c hA hN hAv hC hCv hV hVD hD49 hDpow hC₂ hA₂ hsize hH hK hNK hcut hj hNJ hD hfac hodd hq hqH hH' hU hc hθ ha hw hx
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
  have hscale := reciprocal_complete_cost_scales v A C D V hv hAv hCv hDpow hV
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

open OAI.Problem337 in
private theorem reciprocal_complete_typeII_box : ∀ᶠ v : ℕ in atTop,∀ P A B H M J U q : ℕ,
    ∀ S : Finset ℕ,∀ a w : ℕ→ℂ,∀ θ : ℝ,∀ c : ℤ,
    P^6≤v → 0<B → B≤A → A≤v^31 → v^48≤H → H≤A*v^18 → 2≤M → v≤J → v^96≤B*J → (∀s∈S,(s:ℝ)≤2*(v:ℝ)^(5988/125:ℝ)) →
    (∀s∈S,∃u r : ℕ,0<u ∧ 0<r ∧ u*r=s ∧ (u:ℝ)≤2*(v:ℝ)^(16:ℝ) ∧ (r:ℝ)≤4*(v:ℝ)^(32:ℝ)) →
    (∀s∈S,Nat.Coprime 2 s) → v^4≤q → q*v^4≤H → 2*H≤v^100 → U+2≤v^100 →
    IsCoprime c (q:ℤ) → |θ-(c:ℝ)/q|≤1/(q:ℝ)^2 → (∀m∈range B,‖a (A+m)‖≤1) → (∀s∈S,‖w s‖≤1) →
    (∀m∈range B,∀i∈Ico M (M+J),H≤(A+m)*i ∧ (A+m)*i≤U) →
    chenSievedBoxEnergy A B H M J U S a (fun i=>(Vaughan.typeIICoefficient P i:ℂ)) w θ*(v:ℝ)^(1/60:ℝ)≤44000*(B:ℝ)*J*(H:ℝ)^2 := by
  filter_upwards [reciprocal_complete_const_box,eventually_ge_atTop (4:ℕ)] with v hbox hv
  intro P A B H M J U q S a w θ c hP hB hBA hAh hH hHA hM hJ₁ hJ hD hf hodd hq hqH hH' hU hc hθ ha hw hx
  let D := ⌊2*(v:ℝ)^(5988/125:ℝ)⌋₊
  let V := ⌊2*(v:ℝ)^(16:ℝ)⌋₊
  let C := ⌊4*(v:ℝ)^(32:ℝ)⌋₊
  have hv0 : (0:ℝ)<v := by exact_mod_cast (show 0<v by omega)
  have hv1 : (1:ℝ)≤v := by exact_mod_cast (show 1≤v by omega)
  have hv4 : (4:ℝ)≤v := by exact_mod_cast hv
  have hv2 : 2≤v := by omega
  have hpow (i j : ℕ) (h : i≤j) : v^i≤v^j := Nat.pow_le_pow_right (by omega) h
  have hV : (V:ℝ)≤2*(v:ℝ)^(16:ℝ) := Nat.floor_le (by positivity)
  have hC : (C:ℝ)≤4*(v:ℝ)^(32:ℝ) := Nat.floor_le (by positivity)
  have hVr : V≤v^17 := by
    have he := hV.trans (mul_le_mul_of_nonneg_right (show (2:ℝ)≤v by linarith only [hv4]) (by positivity))
    norm_num at he; rw [show (v:ℝ)*(v:ℝ)^16=(v:ℝ)^17 by ring] at he; exact_mod_cast he
  have hCr : C≤v^33 := by
    have he := hC.trans (mul_le_mul_of_nonneg_right hv4 (by positivity))
    norm_num at he; rw [show (v:ℝ)*(v:ℝ)^32=(v:ℝ)^33 by ring] at he; exact_mod_cast he
  have hDr : (D:ℝ)≤2*(v:ℝ)^(5988/125:ℝ) := Nat.floor_le (by positivity)
  have hD49 : D≤v^49 := by
    have h₁ : (v:ℝ)^(5988/125:ℝ)≤(v:ℝ)^48 := (Real.rpow_le_rpow_of_exponent_le hv1 (by norm_num : (5988/125:ℝ)≤48)).trans_eq (by norm_num)
    have hh := hDr.trans (mul_le_mul (show (2:ℝ)≤v by linarith only [hv4]) h₁ (by positivity) (Nat.cast_nonneg _))
    rw [show (v:ℝ)*(v:ℝ)^48=(v:ℝ)^49 by ring] at hh; exact_mod_cast hh
  have hVD : V≤D := Nat.le_floor (hV.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hv1 (by norm_num : (16:ℝ)≤5988/125)) (by norm_num)))
  have hC₀ : 0<C := Nat.floor_pos.mpr (by linarith only [Real.one_le_rpow hv1 (by norm_num : 0≤(32:ℝ))])
  have hfac (s : ℕ) (hs : s∈S) : ∃u∈Icc 1 V,∃r∈Icc 1 C,u*r=s := by
    obtain ⟨u,r,hu,hr,he,h₁,h₂⟩:=hf s hs
    exact ⟨u,mem_Icc.mpr ⟨hu,Nat.le_floor h₁⟩,r,mem_Icc.mpr ⟨hr,Nat.le_floor h₂⟩,he⟩
  have hA : 0<A := hB.trans_le hBA
  have hPv : P≤v := (Nat.le_self_pow (by decide : 6≠0) P).trans hP
  have hP' : (P:ℝ)≤(v:ℝ)^(1/6:ℝ) := calc
    _ = ((P:ℝ)^6)^(1/6:ℝ) := by rw [←Real.rpow_natCast (P:ℝ) 6,←Real.rpow_mul (Nat.cast_nonneg P)]; norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hP) (by norm_num)
  have hC₂ : C^2≤v^66 := (Nat.pow_le_pow_left hCr 2).trans_eq (by ring)
  have hC₃ : C^2+1≤v^67 := by
    have h := Nat.mul_le_mul_left (v^66) hv2; rw [pow_succ v 66]; have := pow_pos (by omega : 0<v) 66; omega
  have hVC : V*(C^2+1)≤v^84 := (Nat.mul_le_mul hVr hC₃).trans_eq (by ring)
  let E (e : ℕ) := chenSievedBoxEnergy (e*A) (e*(B-1)+1) H (ceilStart M e) (quotientWidth M J e) U S (dilateOuter e a) (fun _=>1) w θ
  have hrow (e : ℕ) (he' : e∈Ioc 0 P) : E e*(v:ℝ)^(7/20:ℝ)≤44000*(B:ℝ)*J*(H:ℝ)^2 := by
    obtain ⟨he,hep⟩:=mem_Ioc.mp he'
    let K := H/(e*A)
    have hNb : e*(B-1)+1≤e*B := by have h := Nat.mul_sub e B 1; simp only [Nat.mul_one] at h; have := Nat.mul_le_mul_left e hB; omega
    have hN := hNb.trans (Nat.mul_le_mul_left e hBA)
    have heA : A≤e*A := by simpa using Nat.mul_le_mul_right A he
    have hK : K≤v^18 := Nat.div_le_of_le_mul (hHA.trans (Nat.mul_le_mul_right _ heA))
    have hNK : (e*(B-1)+1)*K≤H := (Nat.mul_le_mul_right K hN).trans (Nat.mul_div_le H (e*A))
    have hcut : H≤e*A*(K+1) := (Nat.lt_mul_div_succ H (Nat.mul_pos he hA)).le
    have hea : e*A≤v^32 := (Nat.mul_le_mul (hep.trans hPv) hAh).trans_eq (by ring)
    have hAv : ((e*A:ℕ):ℝ)≤(v:ℝ)^(187/6:ℝ) := by
      rw [show (187/6:ℝ)=1/6+31 by norm_num,Real.rpow_add hv0]; push_cast
      apply mul_le_mul ((by exact_mod_cast hep : (e:ℝ)≤P).trans hP') _ (Nat.cast_nonneg _) (by positivity)
      norm_num; exact_mod_cast hAh
    have hsize : 2*max (e*A) (V*(C^2+1))≤v^100 := by
      have hn := Nat.mul_le_mul_left 2 (max_le (hea.trans (hpow 32 84 (by decide))) hVC)
      apply hn.trans; apply LE.le.trans _ (hpow 85 100 (by decide)); rw [pow_succ v 84]; nlinarith only [Nat.mul_le_mul_left (v^84) hv2]
    have hA₂ : (2*(e*A))^2≤v^100 := by
      have h₁ : 2*(e*A)≤v^33 := by apply (Nat.mul_le_mul_left 2 hea).trans; rw [pow_succ v 32]; nlinarith only [Nat.mul_le_mul_left (v^32) hv2]
      apply (Nat.pow_le_pow_left h₁ 2).trans; rw [←pow_mul]; exact hpow _ _ (by decide)
    have heJ : e≤J := (hep.trans hPv).trans hJ₁
    have hNJ : (e*(B-1)+1)*quotientWidth M J e≤B*(2*J) := calc
      _ ≤ (e*B)*quotientWidth M J e := Nat.mul_le_mul_right _ hNb
      _ = B*(e*quotientWidth M J e) := by ring
      _ ≤ _ := Nat.mul_le_mul_left B ((quotient_width_bounds M J e he).2.trans (by omega))
    exact hbox (e*A) (e*(B-1)+1) H (ceilStart M e) (quotientWidth M J e) B J K U C V D q S (dilateOuter e a) w θ c
      (Nat.mul_pos he hA) hN hAv hC₀ hC hV hVD hD49 hDr (hC₂.trans (hpow 66 100 (by decide))) hA₂ hsize
      hH hK hNK hcut hJ hNJ (fun s hs=>Nat.le_floor (hD s hs)) hfac hodd hq hqH hH' hU hc hθ (diluted_norm A B e he hB a ha) hw (diluted_products A B M J e H U he hB hx)
  have h := typeII_energy_dilation P A B H M J U S a w θ hM hB
  change _≤(P:ℝ)*∑e∈Ioc 0 P,E e at h
  have hsum := sum_le_sum hrow
  rw [←sum_mul,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul] at hsum
  have hP₂ : (P:ℝ)^2≤(v:ℝ)^(1/3:ℝ) := (pow_le_pow_left₀ (Nat.cast_nonneg _) hP' 2).trans_eq (by rw [←Real.rpow_mul_natCast hv0.le]; norm_num)
  apply (le_of_mul_le_mul_right (a:=(v:ℝ)^(1/3:ℝ)) _ (Real.rpow_pos_of_pos hv0 _))
  rw [mul_assoc,←Real.rpow_add hv0,show (1/60:ℝ)+1/3=7/20 by norm_num]
  apply (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hv0.le _)).trans
  calc _ = (P:ℝ)*((∑e∈Ioc 0 P,E e)*(v:ℝ)^(7/20:ℝ)) := by ring
       _ ≤ (P:ℝ)*(P*(44000*(B:ℝ)*J*(H:ℝ)^2)) := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
       _ = (44000*(B:ℝ)*J*(H:ℝ)^2)*(P:ℝ)^2 := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left hP₂ (by positivity)

theorem chen_actual_rosser_full_factors : ∀ᶠ v : ℕ in atTop,
    let x := v^96
    let D := roughLevel x
    let w := rosserChenCoeff (Taske724d7d203de1af512de02c5_z x-1)
      (Taske724d7d203de1af512de02c5_root x+1) D (chenActualQ x) (mediumLevel x)
    (D:ℝ)≤2*(v:ℝ)^(5988/125:ℝ) ∧ ∀s : ℕ,0<s → w s≠0 → ∃u r : ℕ,
      0<u ∧ 0<r ∧ u*r=s ∧ (u:ℝ)≤2*(v:ℝ)^(16:ℝ) ∧ (r:ℝ)≤4*(v:ℝ)^(32:ℝ) := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 chen_actual_rosser_interval_factor
  filter_upwards [eventually_ge_atTop n,eventually_ge_atTop (1:ℕ)] with v hv hv1
  intro x D w
  have h1 : (1:ℝ)≤v := by exact_mod_cast hv1
  have hv0 := zero_lt_one.trans_le h1
  have hx : n≤x := hv.trans (Nat.le_self_pow (by decide : 96≠0) v)
  have hpower (e : ℝ) : ((x:ℕ):ℝ)^e=(v:ℝ)^((96:ℝ)*e) := by
    dsimp only [x]; rw [Nat.cast_pow,←Real.rpow_natCast_mul (Nat.cast_nonneg v)]; norm_num
  have hz : Taske724d7d203de1af512de02c5_z x=v^12 := by
    change ⌈(x:ℝ)^(1/8:ℝ)⌉₊=v^12
    rw [hpower,show (96:ℝ)*(1/8:ℝ)=12 by norm_num]
    calc ⌈(v:ℝ)^(12:ℝ)⌉₊ = ⌈((v^12:ℕ):ℝ)⌉₊ :=
           congrArg (fun y : ℝ => ⌈y⌉₊) (by push_cast; norm_num)
         _ = v^12 := Nat.ceil_natCast _
  have hroot : (Taske724d7d203de1af512de02c5_root x:ℝ) ≤ (v:ℝ)^32 := by
    have hf : (Taske724d7d203de1af512de02c5_root x:ℝ) ≤ (x:ℝ)^(1/3:ℝ) := Nat.floor_le (by positivity)
    rw [hpower] at hf
    norm_num at hf
    exact hf
  have hD : (roughLevel x:ℝ) ≤ 2*(v:ℝ)^(5988/125:ℝ) := by
    change (⌈((Taske724d7d203de1af512de02c5_z x:ℕ):ℝ)^Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0⌉₊:ℝ) ≤ _
    rw [hz,Nat.cast_pow,Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0_eq,
      ←Real.rpow_natCast_mul (Nat.cast_nonneg v),show ((12:ℕ):ℝ)*(499/125:ℝ)=5988/125 by norm_num]
    have hc := Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg v) (5988/125:ℝ))
    have hbig := Real.one_le_rpow h1 (by norm_num : 0 ≤ (5988/125:ℝ))
    linarith only [hc,hbig]
  refine ⟨hD,?_⟩; intro s hs hw
  have h48 : roughLevel x≤2*v^48 := by
    have hh := hD.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (5988/125:ℝ)≤48)) (by norm_num : (0:ℝ)≤2))
    norm_num at hh; exact_mod_cast hh
  have hd : roughLevel x/v^16≤2*v^32 := Nat.div_le_of_le_mul (h48.trans_eq (by ring))
  obtain ⟨u,r,hu,hr,he⟩ := hn x hx (v^16) 1 s (pow_pos (by omega) _) (by simpa using hs) hw
  have hlarge : (1:ℝ)≤(v:ℝ)^32 := one_le_pow₀ h1
  have hdc : ((roughLevel x/v^16:ℕ):ℝ)≤2*(v:ℝ)^32 := by exact_mod_cast hd
  have hco : (r:ℝ)≤((roughLevel x/v^16:ℕ):ℝ)+1+(Taske724d7d203de1af512de02c5_root x:ℝ) := by exact_mod_cast (mem_Icc.mp hr).2
  refine ⟨u,r,(mem_Icc.mp hu).1,(mem_Icc.mp hr).1,he,?_,?_⟩
  · norm_num; have h : (u:ℝ)≤(v:ℝ)^16 := by exact_mod_cast (mem_Icc.mp hu).2
    linarith only [h,show 0≤(v:ℝ)^16 by positivity]
  · norm_num; linarith only [hco,hdc,hroot,hlarge]

open OAI.Problem337 in
/-- The full Rosser level on boxes with a shorter outer Vaughan factor. -/
theorem chen_vaughan_actual_full_level_short_factor : ∀ᶠ v : ℕ in atTop,
    let x := v^96
    let w := rosserChenCoeff (Taske724d7d203de1af512de02c5_z x-1) (Taske724d7d203de1af512de02c5_root x+1) (roughLevel x) (chenActualQ x) (mediumLevel x)
    ∀ P V A B M J U q : ℕ,∀ S : Finset ℕ,∀ θ : ℝ,∀ c : ℤ,
    P^6≤v → 0<B → B≤A → v^30≤A → A≤v^31 → 2≤M → v^96≤B*J → S⊆Icc 1 (roughLevel x) → v^4≤q → q*v^4≤v^48 → U+2≤v^100 →
    IsCoprime c (q:ℤ) → |θ-(c:ℝ)/q|≤1/(q:ℝ)^2 →
    (∀m∈range B,∀i∈Ico M (M+J),v^48≤(A+m)*i ∧ (A+m)*i≤U) →
    chenSievedBoxEnergy A B (v^48) M J U S (fun m=>(Vaughan.longPart V ArithmeticFunction.vonMangoldt m:ℂ))
      (fun i=>(Vaughan.typeIICoefficient P i:ℂ)) (fun s=>(w s:ℂ)) θ*(v:ℝ)^(17/1920:ℝ)≤44000*(B:ℝ)*J*((v^48:ℕ):ℝ)^2 := by
  classical
  obtain ⟨n,hn⟩ := eventually_atTop.1 actual_rosser_data
  filter_upwards [reciprocal_complete_typeII_box,chen_actual_rosser_full_factors,reciprocal_height,eventually_ge_atTop n,eventually_ge_atTop (1000:ℕ)] with v hbox hfac hheight hvn hv
  intro x w P V A B M J U q S θ c hP hB hBA hA₀ hA₁ hM hJ hS hq hqH hU hc hθ hx
  have hv₁ : 1≤v := by omega
  have hJ₁ : v≤J := by
    by_contra! hl
    have h₁ := (Nat.mul_le_mul (hBA.trans hA₁) hl.le).trans_eq (show v^31*v=v^32 by ring)
    have h₂ := Nat.pow_lt_pow_right (by omega : 1<v) (by decide : 32<96)
    omega
  have hA18 : v^48≤A*v^18 := (show v^48=v^30*v^18 by ring).le.trans (Nat.mul_le_mul_right _ hA₀)
  have hH : 2*v^48≤v^100 := (Nat.mul_le_mul_right (v^48) (by omega : 2≤v)).trans ((show v*v^48=v^49 by ring).le.trans (Nat.pow_le_pow_right hv₁ (by decide : 49≤100)))
  let Z := Taske724d7d203de1af512de02c5_z x
  let y := Taske724d7d203de1af512de02c5_root x+1
  have hX := Nat.le_self_pow (by decide : 96≠0) v
  have hdata := hn x (hvn.trans hX)
  have hz : 3≤Z := (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_z_bounds (hv.trans hX)).1
  have hband := actual_band x (by omega : 0<Z)
  have hprod : chenOddProduct (Z-1)=roughProduct x := by dsimp only [Z,roughProduct,chenOddProduct]; rw [Nat.sub_add_cancel (show 1≤_ by omega)]
  have hQ (s : ℕ) (hs : s∈chenBandPrimes (Z-1) y) : chenActualQ x s∣chenOddProduct (Z-1) := hprod.symm ▸ (hdata.2.2 s (hband ▸ hs)).1
  let F := S.filter (fun s=>w s≠0)
  have ho (s : ℕ) (hs : s∈F) : Nat.Coprime 2 s := by
    by_contra h; exact (mem_filter.mp hs).2 (rosser_even_vanish _ _ _ s (by omega : 2≤Z-1) _ _ hQ h)
  have hs (s : ℕ) (hg : s∈F) := mem_Icc.mp (hS (mem_filter.mp hg).1)
  have hf (s : ℕ) (hg : s∈F) : ∃u r : ℕ,0<u ∧ 0<r ∧ u*r=s ∧ (u:ℝ)≤2*(v:ℝ)^(16:ℝ) ∧ (r:ℝ)≤4*(v:ℝ)^(32:ℝ) := by
    exact hfac.2 s (hs s hg).1 (mem_filter.mp hg).2
  have hw (s : ℕ) (hg : s∈F) : ‖(w s:ℂ)‖≤1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]; exact rosser_coeff_height s _ _ _ (hs s hg).1 _ _ hQ
  let L := (v:ℝ)^(1/256:ℝ)
  let a (m : ℕ) : ℂ := (Vaughan.longPart V ArithmeticFunction.vonMangoldt m:ℂ)/(L:ℂ)
  let b (i : ℕ) : ℂ := Vaughan.typeIICoefficient P i
  have hL : 0<L := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<v by omega)) _
  have ha (m : ℕ) (hm : m∈range B) : ‖a (A+m)‖≤1 := by
    dsimp only [a]; rw [norm_div,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL,div_le_one hL]
    apply (Vaughan.abs_longPart_le V ArithmeticFunction.vonMangoldt _).trans
    rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]; apply ArithmeticFunction.vonMangoldt_le_log.trans
    apply (hheight _ _).2
    have hu := (hx m hm M (mem_Ico.mpr ⟨le_rfl,by have := (show 0<v by omega).trans_le hJ₁; omega⟩)).2
    have hl := Nat.le_mul_of_pos_right (A+m) (by omega : 0<M); omega
  have he := hbox P A B (v^48) M J U q F a (fun s=>(w s:ℂ)) θ c hP hB hBA hA₁ le_rfl hA18 hM hJ₁ hJ
    (fun s hg=>(by exact_mod_cast (hs s hg).2 : (s:ℝ)≤roughLevel x).trans hfac.1) hf ho hq hqH hH hU hc hθ ha hw hx
  have hscale := sieve_box_scale_outer A B (v^48) M J U F a b (fun s=>(w s:ℂ)) θ (L:ℂ)
  have hlc : (L:ℂ)≠0 := by exact_mod_cast hL.ne'
  have hrow (m : ℕ) : (L:ℂ)*a m=(Vaughan.longPart V ArithmeticFunction.vonMangoldt m:ℂ) := by dsimp only [a]; field_simp
  simp only [hrow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL] at hscale
  have hp : L^2*(v:ℝ)^(17/1920:ℝ)=(v:ℝ)^(1/60:ℝ) := by
    dsimp only [L]; rw [←Real.rpow_mul_natCast (Nat.cast_nonneg v),←Real.rpow_add (by exact_mod_cast (show 0<v by omega))]; norm_num
  have heq (m i : ℕ) : dispersionFactor θ b (fun s=>(w s:ℂ)) S m i=dispersionFactor θ b (fun s=>(w s:ℂ)) F m i := by
    dsimp only [dispersionFactor]; congr 1; symm
    apply sum_subset (filter_subset ..); intro s hs hh
    have hh' : w s=0 := by by_contra h; exact hh (mem_filter.mpr ⟨hs,h⟩)
    simp [hh']
  have hfull : chenSievedBoxEnergy A B (v^48) M J U S (fun m=>(Vaughan.longPart V ArithmeticFunction.vonMangoldt m:ℂ)) b (fun s=>(w s:ℂ)) θ =
    chenSievedBoxEnergy A B (v^48) M J U F (fun m=>(Vaughan.longPart V ArithmeticFunction.vonMangoldt m:ℂ)) b (fun s=>(w s:ℂ)) θ := by simp only [chenSievedBoxEnergy,heq]
  change chenSievedBoxEnergy _ _ _ _ _ _ _ _ b _ _*_≤_
  rw [hfull,hscale,mul_right_comm (L^2),hp,mul_comm ((v:ℝ)^(1/60:ℝ))]; exact he

private theorem dispersion_hits_count (t H g : ℕ) (hg : 0<g) :
    ((Ioc t (t+H)).filter (fun n=>g∣n+2)).card≤H/g+1 := by
  let S := (Ioc t (t+H)).filter (fun n=>g∣n+2)
  let f (n : ℕ) := (n+2)/g
  have hinj : Set.InjOn f (S:Set ℕ) := by
    intro n hn m hm he
    have h₁ := Nat.mul_div_cancel' (mem_filter.mp hn).2
    have h₂ := Nat.mul_div_cancel' (mem_filter.mp hm).2
    change (n+2)/g=(m+2)/g at he; rw [he] at h₁; omega
  have hsub : S.image f⊆Ioc ((t+2)/g) ((t+2+H)/g) := by
    intro k hk; obtain ⟨n,hn,rfl⟩:=mem_image.mp hk
    obtain ⟨hI,hd⟩:=mem_filter.mp hn; obtain ⟨hl,hr⟩:=mem_Ioc.mp hI
    refine mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hg).mpr ?_,Nat.div_le_div_right (by omega)⟩
    rw [Nat.mul_comm,Nat.mul_div_cancel' hd]; omega
  change S.card≤_; rw [←card_image_of_injOn hinj]
  apply (card_le_card hsub).trans; rw [Nat.card_Ioc]
  exact Nat.sub_le_iff_le_add.mpr (by simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Nat.add_div_le_div_add_div_add_one (t+2) H g)

private theorem dispersion_cover_count (t H Y : ℕ) (hY : 0<Y) (G : Finset ℕ)
    (hG : ∀g∈G,Y≤g) :
    ((Ioc t (t+H)).filter (fun n=>∃g∈G,g∣n+2)).card≤G.card*(H/Y+1) := by
  classical
  let F (g : ℕ) := (Ioc t (t+H)).filter (fun n=>g∣n+2)
  have hs : (Ioc t (t+H)).filter (fun n=>∃g∈G,g∣n+2)⊆G.biUnion F := by
    intro n hn; obtain ⟨hn,g,hg,hd⟩:=mem_filter.mp hn; exact mem_biUnion.mpr ⟨g,hg,mem_filter.mpr ⟨hn,hd⟩⟩
  apply ((card_le_card hs).trans card_biUnion_le).trans
  have h (g : ℕ) (hg : g∈G) : (F g).card≤H/Y+1 := (dispersion_hits_count t H g (hY.trans_le (hG g hg))).trans (Nat.add_le_add_right (Nat.div_le_div_left (hG g hg) hY) 1)
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using sum_le_sum h

private theorem dispersion_fiber_count (A B M J n : ℕ) (hn : 0<n) (F : Finset (ℕ×ℕ))
    (hF : F⊆range B×ˢIco M (M+J)) :
    (F.filter (fun p=>(A+p.1)*p.2=n)).card≤n.divisors.card := by
  let S := F.filter (fun p=>(A+p.1)*p.2=n)
  let f (p : ℕ×ℕ) := A+p.1
  have hf (p : ℕ×ℕ) (hp : p∈S) : f p*p.2=n := (mem_filter.mp hp).2
  have hs : S.image f⊆n.divisors := by intro k hk; obtain ⟨p,hp,rfl⟩:=mem_image.mp hk; exact Nat.mem_divisors.mpr ⟨⟨p.2,(hf p hp).symm⟩,hn.ne'⟩
  have hi : Set.InjOn f (S:Set (ℕ×ℕ)) := by
    intro p hp q hq he; have hpos : 0<f p := Nat.pos_of_mul_pos_right ((hf p hp).symm ▸ hn)
    refine Prod.ext (Nat.add_left_cancel he) (Nat.eq_of_mul_eq_mul_left hpos ?_)
    exact (hf p hp).trans ((hf q hq).symm.trans (congrArg (fun k=>k*q.2) he.symm))
  change S.card≤_; rw [←card_image_of_injOn hi]; exact card_le_card hs

private theorem dispersion_sparse_box (A B H M J U Y : ℕ) (hY : 0<Y) (G S : Finset ℕ)
    (hG : ∀g∈G,Y≤g) (hS : ∀s∈S,∃g∈G,g∣s) (a b w : ℕ→ℂ) (θ : ℝ) (T : ℝ) (hT : 0≤T)
    (ha : ∀m∈range B,‖a (A+m)‖≤T) (hb : ∀i∈Ico M (M+J),‖b i‖≤T) (hw : ∀s∈S,‖w s‖≤1)
    (hx : ∀m∈range B,∀i∈Ico M (M+J),(((A+m)*i).divisors.card:ℝ)≤T ∧ (((A+m)*i+2).divisors.card:ℝ)≤T) :
    chenSievedBoxEnergy A B H M J U S a b w θ≤U*(G.card*(H/Y+1:ℕ):ℝ)^2*T^8 := by
  classical
  let N := range B×ˢIco M (M+J)
  let k (p : ℕ×ℕ) := (A+p.1)*p.2
  let W (p : ℕ×ℕ) := a (A+p.1)*dispersionFactor θ b w S (A+p.1) p.2
  have hnorm (p : ℕ×ℕ) (hp : p∈N) : ‖W p‖≤T^3 := by
    let R := S.filter (fun s=>s∣k p+2)
    have hR : R⊆(k p+2).divisors := by intro s hs; exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hs).2,by omega⟩
    have hsum := (norm_sum_le R w).trans (sum_le_sum (s:=R) (fun s hs=>hw s (mem_filter.mp hs).1))
    rw [sum_const,nsmul_eq_mul,mul_one] at hsum
    obtain ⟨hm,hi⟩:=mem_product.mp hp
    have hcard := (show (R.card:ℝ)≤(k p+2).divisors.card by exact_mod_cast card_le_card hR).trans (hx _ hm _ hi).2
    dsimp only [W,dispersionFactor]; rw [←sum_filter]
    simp only [norm_mul,norm_pow,RealPhase.norm_phase,one_pow,mul_one]
    exact (mul_le_mul (ha _ hm) (mul_le_mul (hb _ hi) (hsum.trans hcard) (norm_nonneg _) hT) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hT).trans_eq (by ring)
  have hrs (p : ℕ×ℕ) (hn : ¬∃g∈G,g∣k p+2) : W p=0 := by
    dsimp only [W,dispersionFactor]
    rw [sum_eq_zero (fun s hs=>if_neg (fun hd=>by obtain ⟨g,hg,hgs⟩:=hS s hs; exact hn ⟨g,hg,hgs.trans hd⟩)),mul_zero,mul_zero]
  have hrow (t : ℕ) : ‖∑m∈range B,a (A+m)*∑i∈(Ico M (M+J)).filter (fun i=>t<(A+m)*i ∧ (A+m)*i≤t+H),dispersionFactor θ b w S (A+m) i‖≤(G.card*(H/Y+1:ℕ):ℝ)*T^4 := by
    let E := (Ioc t (t+H)).filter (fun n=>∃g∈G,g∣n+2)
    let F := N.filter (fun p=>k p∈E)
    have he : (∑m∈range B,a (A+m)*∑i∈(Ico M (M+J)).filter (fun i=>t<(A+m)*i ∧ (A+m)*i≤t+H),dispersionFactor θ b w S (A+m) i)=∑p∈F,W p := by
      dsimp only [F,N]; rw [sum_filter,sum_product]; apply sum_congr rfl; intro m hm
      rw [mul_sum,sum_filter]; apply sum_congr rfl; intro i hi
      by_cases hk : t<k (m,i) ∧ k (m,i)≤t+H
      · by_cases hg : ∃g∈G,g∣k (m,i)+2
        · have he : k (m,i)∈E := mem_filter.mpr ⟨mem_Ioc.mpr hk,hg⟩; rw [if_pos he,if_pos hk]
        · have he : k (m,i)∉E := fun hh=>hg (mem_filter.mp hh).2; rw [if_neg he,if_pos hk]; exact hrs (m,i) hg
      · have he : k (m,i)∉E := fun hh=>hk (mem_Ioc.mp (mem_filter.mp hh).1); rw [if_neg he,if_neg hk]
    have hcard : (F.card:ℝ)≤E.card*T := by
      have h (n : ℕ) (hn : n∈E) : ((F.filter (fun p=>k p=n)).card:ℝ)≤T := by
        by_cases hne : (F.filter (fun p=>k p=n)).Nonempty
        · obtain ⟨p,hp⟩:=hne; obtain ⟨hp,he⟩:=mem_filter.mp hp
          obtain ⟨hm,hi⟩:=mem_product.mp (mem_filter.mp hp).1
          have hT' : (n.divisors.card:ℝ)≤T := he ▸ (hx _ hm _ hi).1
          apply LE.le.trans _ hT'; exact_mod_cast dispersion_fiber_count A B M J n ((Nat.zero_le t).trans_lt (mem_Ioc.mp (mem_filter.mp hn).1).1) F (filter_subset ..)
        · rw [not_nonempty_iff_eq_empty.mp hne,card_empty,Nat.cast_zero]; exact hT
      have hsum := sum_le_sum h; rw [sum_const,nsmul_eq_mul] at hsum
      have hid := card_eq_sum_card_fiberwise (t:=E) (f:=k) (s:=F) (fun p hp=>(mem_filter.mp hp).2)
      rw [hid,Nat.cast_sum]; exact hsum
    rw [he]; apply (norm_sum_le ..).trans
    have hsum := sum_le_sum (s:=F) (fun p hp=>hnorm p (mem_filter.mp hp).1)
    rw [sum_const,nsmul_eq_mul] at hsum; apply hsum.trans
    have hE : (E.card:ℝ)≤(G.card*(H/Y+1):ℕ) := by exact_mod_cast dispersion_cover_count t H Y hY G hG
    apply (mul_le_mul_of_nonneg_right (hcard.trans (mul_le_mul_of_nonneg_right hE hT)) (pow_nonneg hT 3)).trans_eq; push_cast; ring
  apply (sum_le_sum (s:=range U) (fun t _=>pow_le_pow_left₀ (norm_nonneg _) (hrow t) 2)).trans_eq
  rw [sum_const,card_range,nsmul_eq_mul]; ring


theorem chen_vaughan_full_level_large_gcd : ∀ᶠ v : ℕ in atTop,
    let x := v^96
    let w := rosserChenCoeff (Taske724d7d203de1af512de02c5_z x-1) (Taske724d7d203de1af512de02c5_root x+1) (roughLevel x) (chenActualQ x) (mediumLevel x)
    ∀ P V A B H M J U q : ℕ,∀ S : Finset ℕ,∀ θ : ℝ,
    0<q → q≤v^100 → v^3≤H → 0<A → 0<M → 0<B → v^96≤B*J → U+2≤v^100 →
    S⊆Icc 1 (roughLevel x) → (∀m∈range B,∀i∈Ico M (M+J),(A+m)*i≤U) →
    chenSievedBoxEnergy A B H M J U (S.filter (fun s=>v^3 ≤ s.gcd q))
      (fun m=>(Vaughan.longPart V ArithmeticFunction.vonMangoldt m:ℂ)) (fun i=>(Vaughan.typeIICoefficient P i:ℂ))
      (fun s=>(w s:ℂ)) θ*(v:ℝ)≤4*(B:ℝ)*J*(H:ℝ)^2 := by
  classical
  obtain ⟨n,hn⟩ := eventually_atTop.1 actual_rosser_data
  filter_upwards [reciprocal_height,eventually_ge_atTop n,eventually_ge_atTop (1:ℕ)] with v ht hvn hv
  intro x w P V A B H M J U q S θ hq hq' hH hA hM hB hBJ hU hS hx
  let T := (v:ℝ)^(1/256:ℝ)
  let Y := v^3
  let G := q.divisors.filter (fun g=>Y≤g)
  let F := S.filter (fun s=>Y ≤ s.gcd q)
  have hX := Nat.le_self_pow (by decide : 96≠0) v
  have hdata := hn x (hvn.trans hX)
  let Z := Taske724d7d203de1af512de02c5_z x
  let y := Taske724d7d203de1af512de02c5_root x+1
  have hz : 1≤Z := hdata.1
  have hband := actual_band x hz
  have hprod : chenOddProduct (Z-1)=roughProduct x := by dsimp only [Z,roughProduct,chenOddProduct]; rw [Nat.sub_add_cancel hz]
  have hQ (p : ℕ) (hp : p∈chenBandPrimes (Z-1) y) : chenActualQ x p∣chenOddProduct (Z-1) := hprod.symm ▸ (hdata.2.2 p (hband ▸ hp)).1
  have hw (s : ℕ) (hs : s∈F) : ‖(w s:ℂ)‖≤1 := by rw [Complex.norm_real,Real.norm_eq_abs]; exact rosser_coeff_height s _ _ _ (mem_Icc.mp (hS (mem_filter.mp hs).1)).1 _ _ hQ
  have hYr : 0<Y := pow_pos (by omega) _
  have hv₁ : (1:ℝ)≤v := by exact_mod_cast hv
  have hv₀ := zero_lt_one.trans_le hv₁
  have hT : 0≤T := Real.rpow_nonneg hv₀.le _
  have hJ : 0<J := Nat.pos_of_mul_pos_left ((pow_pos (by omega : 0<v) 96).trans_le hBJ)
  have hf (s : ℕ) (hs : s∈F) : ∃g∈G,g∣s := ⟨s.gcd q,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right ..,hq.ne'⟩,(mem_filter.mp hs).2⟩,Nat.gcd_dvd_left ..⟩
  have ha (m : ℕ) (hm : m∈range B) : ‖(Vaughan.longPart V ArithmeticFunction.vonMangoldt (A+m):ℂ)‖≤T := by
    rw [Complex.norm_real,Real.norm_eq_abs]; apply (Vaughan.abs_longPart_le V ArithmeticFunction.vonMangoldt _).trans
    rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]; apply ArithmeticFunction.vonMangoldt_le_log.trans
    have hh := hx m hm M (mem_Ico.mpr ⟨le_rfl,by omega⟩)
    exact (ht _ (by have := Nat.le_mul_of_pos_right (A+m) hM; omega)).2
  have hb (i : ℕ) (hi : i∈Ico M (M+J)) : ‖(Vaughan.typeIICoefficient P i:ℂ)‖≤T := by
    rw [Complex.norm_real,Real.norm_eq_abs]; apply (Vaughan.abs_typeIICoefficient_le_divisors_card P i).trans
    have hh := hx 0 (mem_range.mpr hB) i hi
    simp only [Nat.add_zero] at hh
    exact (ht _ ((Nat.le_mul_of_pos_left i hA).trans (hh.trans (by omega)))).1
  have hh := dispersion_sparse_box A B H M J U Y hYr G F (fun _ hg=>(mem_filter.mp hg).2) hf (fun m=>(Vaughan.longPart V ArithmeticFunction.vonMangoldt m:ℂ)) (fun i=>(Vaughan.typeIICoefficient P i:ℂ)) (fun s=>(w s:ℂ)) θ T hT ha hb hw
    (fun m hm i hi=>⟨(ht _ ((hx m hm i hi).trans (by omega))).1,(ht _ (by have := hx m hm i hi; omega)).1⟩)
  have hG : (G.card:ℝ)≤T := (show (G.card:ℝ)≤q.divisors.card by exact_mod_cast card_filter_le ..).trans (ht q hq').1
  have hHY : ((H/Y+1:ℕ):ℝ)*(v:ℝ)^3≤2*H := by
    have h := Nat.div_mul_le_self H Y
    have h' : (H/Y+1)*Y≤2*H := by rw [Nat.add_mul,one_mul]; omega
    exact_mod_cast h'
  have hpow : T^10≤(v:ℝ) := by
    dsimp only [T]; rw [←Real.rpow_mul_natCast hv₀.le]; exact (Real.rpow_le_rpow_of_exponent_le hv₁ (by norm_num : (1/256:ℝ)*(10:ℕ)≤1)).trans_eq (Real.rpow_one _)
  have hUB : (U:ℝ)≤B*J*(v:ℝ)^4 := calc
    _ ≤ (v:ℝ)^100 := by exact_mod_cast (show U≤v^100 by omega)
    _ = (v:ℝ)^96*(v:ℝ)^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hBJ) (by positivity)
  have hcap : (G.card*(H/Y+1:ℕ):ℝ)^2*T^8*(v:ℝ)^6≤4*(H:ℝ)^2*(v:ℝ) := calc
    _ = (G.card:ℝ)^2*(((H/Y+1:ℕ):ℝ)*(v:ℝ)^3)^2*T^8 := by push_cast; ring
    _ ≤ T^2*(2*(H:ℝ))^2*T^8 := by gcongr
    _ = 4*(H:ℝ)^2*T^10 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
  apply le_of_mul_le_mul_right (a:=(v:ℝ)^5) _ (by positivity)
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hv₀.le) (pow_nonneg hv₀.le 5)).trans
  calc _ = (U:ℝ)*((G.card*(H/Y+1:ℕ):ℝ)^2*T^8*(v:ℝ)^6) := by ring
       _ ≤ ((B:ℝ)*J*(v:ℝ)^4)*(4*(H:ℝ)^2*(v:ℝ)) := mul_le_mul hUB hcap (by positivity) (by positivity)
       _ = _ := by ring

private theorem chen_actual_levels_all_inputs : ∀ᶠ v : ℕ in atTop,∀ x : ℕ,x≤2*v^96 →
    (roughLevel x:ℝ)≤2*(v:ℝ)^(5988/125:ℝ) ∧ (roughLevel x:ℝ)≤(v:ℝ)^48 ∧
    (Taske724d7d203de1af512de02c5_root x:ℝ)≤2*(v:ℝ)^32 := by
  have hg := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<12/125)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (2:ℝ)
  filter_upwards [hg,eventually_ge_atTop (2:ℕ)] with v hgap hv
  change (2:ℝ)≤(v:ℝ)^(12/125:ℝ) at hgap
  intro x hx
  let Z := Taske724d7d203de1af512de02c5_z x
  have hv₂ : (2:ℝ)≤v := by exact_mod_cast hv
  have hv₀ : (0:ℝ)<v := by linarith only [hv₂]
  have hv₁ : (1:ℝ)≤v := by linarith only [hv₂]
  have hX : (x:ℝ)≤2*(v:ℝ)^96 := by exact_mod_cast hx
  have h₂ : (2:ℝ)^(1/8:ℝ)≤9/8 := calc
    _ ≤ ((9/8:ℝ)^8)^(1/8:ℝ) := Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    _ = _ := by rw [←Real.rpow_natCast (9/8:ℝ) 8,←Real.rpow_mul (by norm_num)]; norm_num
  have hXz : (x:ℝ)^(1/8:ℝ)≤9/8*(v:ℝ)^12 := calc
    _ ≤ (2*(v:ℝ)^96)^(1/8:ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg _) hX (by norm_num)
    _ = (2:ℝ)^(1/8:ℝ)*(v:ℝ)^12 := by rw [Real.mul_rpow (by norm_num) (by positivity),←Real.rpow_natCast_mul hv₀.le]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right h₂ (by positivity)
  have hZ : (Z:ℝ)≤8/7*(v:ℝ)^12 := by
    have hsmall : 56≤(v:ℝ)^12 := (show (56:ℝ)≤2^12 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hv₂ _)
    have hh := Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg x) (1/8:ℝ)); change (Z:ℝ)<_ at hh
    linarith only [hh,hXz,hsmall]
  have hpow : (Z:ℝ)^(499/125:ℝ)≤7/4*(v:ℝ)^(5988/125:ℝ) := calc
    _ ≤ (8/7*(v:ℝ)^12)^(499/125:ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg _) hZ (by norm_num)
    _ = (8/7:ℝ)^(499/125:ℝ)*(v:ℝ)^(5988/125:ℝ) := by rw [Real.mul_rpow (by norm_num) (by positivity),←Real.rpow_natCast_mul hv₀.le]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤8/7) (by norm_num : (499/125:ℝ)≤4)).trans (by norm_num)) (by positivity)
  have hlarge : 4≤(v:ℝ)^(5988/125:ℝ) := calc
    _ ≤ (v:ℝ)^2 := (show (4:ℝ)=2^2 by norm_num).le.trans (pow_le_pow_left₀ (by norm_num) hv₂ _)
    _ ≤ _ := by rw [←Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hv₁ (by norm_num)
  have hD : (roughLevel x:ℝ)≤2*(v:ℝ)^(5988/125:ℝ) := by
    have hc := Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg Z) (499/125:ℝ))
    change (⌈(Z:ℝ)^Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0⌉₊:ℝ)≤_
    rw [Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0_eq]; linarith only [hc,hpow,hlarge]
  refine ⟨hD,?_,?_⟩
  · calc _ ≤ (v:ℝ)^(12/125:ℝ)*(v:ℝ)^(5988/125:ℝ) := hD.trans (mul_le_mul_of_nonneg_right hgap (by positivity))
         _ = _ := by rw [←Real.rpow_add hv₀]; norm_num
  · apply (Nat.floor_le (by positivity : 0≤(x:ℝ)^(1/3:ℝ))).trans
    apply (Real.rpow_le_rpow (Nat.cast_nonneg _) hX (by norm_num : (0:ℝ)≤1/3)).trans
    rw [Real.mul_rpow (by norm_num) (by positivity),←Real.rpow_natCast_mul hv₀.le]; norm_num
    exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (by norm_num : (1/3:ℝ)≤1)).trans_eq (Real.rpow_one _)) (by positivity)


private theorem chen_actual_factor_all_inputs : ∀ᶠ v : ℕ in atTop,∀ x : ℕ,v≤x → x≤2*v^96 →
    let Z := Taske724d7d203de1af512de02c5_z x
    let w := rosserChenCoeff (Z-1) (Taske724d7d203de1af512de02c5_root x+1) (roughLevel x) (chenActualQ x) (mediumLevel x)
    ∀s : ℕ,0<s → w s≠0 →
    (∃u r : ℕ,0<u ∧ 0<r ∧ u*r=s ∧ (u:ℝ)≤2*(v:ℝ)^(16:ℝ) ∧ (r:ℝ)≤4*(v:ℝ)^(32:ℝ)) ∧
    (∃u r : ℕ,0<u ∧ 0<r ∧ u*r=s ∧ (u:ℝ)≤2*(v:ℝ)^(57/5:ℝ) ∧ (r:ℝ)≤4*(v:ℝ)^(4563/125:ℝ)) := by
  obtain ⟨n,hn⟩:=eventually_atTop.1 chen_actual_rosser_interval_factor
  filter_upwards [chen_actual_levels_all_inputs,eventually_ge_atTop n,eventually_ge_atTop (2:ℕ)] with v hL hvn hv
  intro x hx₀ hx Z w s hs hw
  have hv₁ : (1:ℝ)≤v := by exact_mod_cast (show 1≤v by omega)
  have hv₀ := zero_lt_one.trans_le hv₁
  have hV₀ : 0<v := by omega
  obtain ⟨hD,hD48,hR⟩:=hL x hx
  let R := Taske724d7d203de1af512de02c5_root x
  have hmain (A : ℕ) (hA : 0<A) := hn x (hvn.trans hx₀) A 1 s hA (by simpa using hs) hw
  constructor
  · obtain ⟨u,r,hu,hr,he⟩:=hmain (v^16) (pow_pos hV₀ _)
    have h48 : roughLevel x≤v^48 := by exact_mod_cast hD48
    have hd : roughLevel x/v^16≤v^32 := Nat.div_le_of_le_mul (h48.trans_eq (by ring))
    have hco : (r:ℝ)≤((roughLevel x/v^16:ℕ):ℝ)+1+(R:ℝ) := by exact_mod_cast (mem_Icc.mp hr).2
    have hdc : ((roughLevel x/v^16:ℕ):ℝ)≤(v:ℝ)^32 := by exact_mod_cast hd
    refine ⟨u,r,(mem_Icc.mp hu).1,(mem_Icc.mp hr).1,he,?_,?_⟩
    · norm_num; have h : (u:ℝ)≤(v:ℝ)^16 := by exact_mod_cast (mem_Icc.mp hu).2
      linarith only [h,show 0≤(v:ℝ)^16 by positivity]
    · norm_num; change (R:ℝ)≤_ at hR; linarith only [hco,hdc,hR,one_le_pow₀ hv₁ (n:=32)]
  · let A := ⌈(v:ℝ)^(57/5:ℝ)⌉₊
    have hA : 0<A := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hv₀ _)
    obtain ⟨u,r,hu,hr,he⟩:=hmain A hA
    have hU : (A:ℝ)≤2*(v:ℝ)^(57/5:ℝ) := by
      have hh := Nat.ceil_lt_add_one (Real.rpow_nonneg hv₀.le (57/5:ℝ)); change (A:ℝ)<_ at hh
      linarith only [hh,Real.one_le_rpow hv₁ (by norm_num : (0:ℝ)≤57/5)]
    have hquo : ((roughLevel x/A:ℕ):ℝ)≤2*(v:ℝ)^(4563/125:ℝ) := by
      apply le_of_mul_le_mul_left (a:=(v:ℝ)^(57/5:ℝ)) _ (by positivity)
      calc _ ≤ (A:ℝ)*((roughLevel x/A:ℕ):ℝ) := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)
           _ ≤ (roughLevel x:ℝ) := by exact_mod_cast Nat.mul_div_le (roughLevel x) A
           _ ≤ _ := hD
           _ = _ := by rw [show (5988/125:ℝ)=57/5+4563/125 by norm_num,Real.rpow_add hv₀]; ring
    have hr' : 2*(v:ℝ)^32≤(v:ℝ)^(4563/125:ℝ) := calc
      _ ≤ (v:ℝ)*(v:ℝ)^32 := mul_le_mul_of_nonneg_right (by exact_mod_cast hv) (by positivity)
      _ = (v:ℝ)^(33:ℝ) := by norm_num; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hv₁ (by norm_num)
    have hco : (r:ℝ)≤((roughLevel x/A:ℕ):ℝ)+1+(R:ℝ) := by exact_mod_cast (mem_Icc.mp hr).2
    refine ⟨u,r,(mem_Icc.mp hu).1,(mem_Icc.mp hr).1,he,(by exact_mod_cast (mem_Icc.mp hu).2 : (u:ℝ)≤A).trans hU,?_⟩
    change (R:ℝ)≤_ at hR
    linarith only [hco,hquo,hR.trans hr',Real.one_le_rpow hv₁ (by norm_num : (0:ℝ)≤4563/125)]


theorem chen_vaughan_actual_boxes_at_scale : ∀ᶠ v : ℕ in atTop,∀ x : ℕ,v≤x → x≤2*v^96 →
    let w := rosserChenCoeff (Taske724d7d203de1af512de02c5_z x-1) (Taske724d7d203de1af512de02c5_root x+1) (roughLevel x) (chenActualQ x) (mediumLevel x)
    ∀ P V A B M J U q : ℕ,∀ S : Finset ℕ,∀ θ : ℝ,∀ c : ℤ,
    P^6≤v → 0<B → B≤A → 2≤M → v^96≤B*J → S⊆Icc 1 (roughLevel x) →
    (v^30≤A ∧ A≤v^31 ∨ A=v^36 ∧ B=v^36 ∧ S⊆Icc 1 (v^41)) →
    v^8≤q → q*v^8≤v^48 → U+2≤v^100 → IsCoprime c (q:ℤ) → |θ-(c:ℝ)/q|≤1/(q:ℝ)^2 →
    (∀m∈range B,∀i∈Ico M (M+J),v^48≤(A+m)*i ∧ (A+m)*i≤U) →
    chenSievedBoxEnergy A B (v^48) M J U S (fun m=>(Vaughan.longPart V ArithmeticFunction.vonMangoldt m:ℂ)) (fun i=>(Vaughan.typeIICoefficient P i:ℂ))
      (fun s=>(w s:ℂ)) θ*(v:ℝ)^(17/1920:ℝ)≤44000*(B:ℝ)*J*((v^48:ℕ):ℝ)^2 := by
  classical
  obtain ⟨n,hn⟩ := eventually_atTop.1 actual_rosser_data
  filter_upwards [reciprocal_complete_typeII_box,reciprocal_factor_typeII_box,chen_actual_factor_all_inputs,chen_actual_levels_all_inputs,reciprocal_height,
    eventually_ge_atTop n,eventually_ge_atTop (1000:ℕ)] with v hshort hbal hf hlev ht hvn hv
  intro x hxlo hxhi w P V A B M J U q S θ c hP hB hBA hM hBJ hS hbox hq hqH hU hc hθ hx
  have hv₁ : 1≤v := by omega
  have h₀ : 0<v := by omega
  have hJ : 0<J := Nat.pos_of_mul_pos_left ((pow_pos h₀ 96).trans_le hBJ)
  have hH : 2*v^48≤v^100 := (Nat.mul_le_mul_right (v^48) (by omega : 2≤v)).trans ((show v*v^48=v^49 by ring).le.trans (Nat.pow_le_pow_right hv₁ (by decide : 49≤100)))
  let Z := Taske724d7d203de1af512de02c5_z x
  let y := Taske724d7d203de1af512de02c5_root x+1
  have hdata := hn x (hvn.trans hxlo)
  have hz : 3≤Z := (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_z_bounds (hv.trans hxlo)).1
  have hband := actual_band x (by omega : 0<Z)
  have hprod : chenOddProduct (Z-1)=roughProduct x := by dsimp only [Z,roughProduct,chenOddProduct]; rw [Nat.sub_add_cancel (show 1≤_ by omega)]
  have hQ (s : ℕ) (hs : s∈chenBandPrimes (Z-1) y) : chenActualQ x s∣chenOddProduct (Z-1) := hprod.symm ▸ (hdata.2.2 s (hband ▸ hs)).1
  let F := S.filter (fun s=>w s≠0)
  have ho (s : ℕ) (hs : s∈F) : Nat.Coprime 2 s := by
    by_contra h; exact (mem_filter.mp hs).2 (rosser_even_vanish _ _ _ s (by omega : 2≤Z-1) _ _ hQ h)
  have hs (s : ℕ) (hg : s∈F) := mem_Icc.mp (hS (mem_filter.mp hg).1)
  have hfac (s : ℕ) (hg : s∈F) := hf x hxlo hxhi s (hs s hg).1 (mem_filter.mp hg).2
  have hw (s : ℕ) (hg : s∈F) : ‖(w s:ℂ)‖≤1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]; exact rosser_coeff_height s _ _ _ (hs s hg).1 _ _ hQ
  let L := (v:ℝ)^(1/256:ℝ)
  let a (m : ℕ) : ℂ := (Vaughan.longPart V ArithmeticFunction.vonMangoldt m:ℂ)/(L:ℂ)
  let b (i : ℕ) : ℂ := Vaughan.typeIICoefficient P i
  have hL : 0<L := Real.rpow_pos_of_pos (by exact_mod_cast h₀) _
  have ha (m : ℕ) (hm : m∈range B) : ‖a (A+m)‖≤1 := by
    dsimp only [a]; rw [norm_div,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL,div_le_one hL]
    apply (Vaughan.abs_longPart_le V ArithmeticFunction.vonMangoldt _).trans
    rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]; apply ArithmeticFunction.vonMangoldt_le_log.trans
    apply (ht _ _).2
    have hh := (hx m hm M (mem_Ico.mpr ⟨le_rfl,by omega⟩)).2
    have := Nat.le_mul_of_pos_right (A+m) (by omega : 0<M); omega
  have he : chenSievedBoxEnergy A B (v^48) M J U F a b (fun s=>(w s:ℂ)) θ*(v:ℝ)^(1/60:ℝ)≤44000*(B:ℝ)*J*((v^48:ℕ):ℝ)^2 := by
    rcases hbox with hh | ⟨rfl,rfl,hD⟩
    · have hJ₁ : v≤J := by
        by_contra! hl
        have h₁ := (Nat.mul_le_mul (hBA.trans hh.2) hl.le).trans_eq (show v^31*v=v^32 by ring)
        have h₂ := Nat.pow_lt_pow_right (by omega : 1<v) (by decide : 32<96)
        omega
      have hA18 : v^48≤A*v^18 := (show v^48=v^30*v^18 by ring).le.trans (Nat.mul_le_mul_right _ hh.1)
      have h48 := Nat.pow_le_pow_right hv₁ (by decide : 4≤8)
      exact hshort P A B (v^48) M J U q F a (fun s=>(w s:ℂ)) θ c hP hB hBA hh.2 le_rfl hA18 hM hJ₁ hBJ
        (fun s hg=>(by exact_mod_cast (hs s hg).2 : (s:ℝ)≤roughLevel x).trans (hlev x hxhi).1) (fun s hg=>(hfac s hg).1) ho
        (h48.trans hq) ((Nat.mul_le_mul_left q h48).trans hqH) hH hU hc hθ ha hw hx
    · have hJ' : v^60≤J := Nat.le_of_mul_le_mul_left ((show v^36*v^60=v^96 by ring).le.trans hBJ) (pow_pos h₀ 36)
      apply (hbal P (v^48) M J U q F a (fun s=>(w s:ℂ)) θ c hP le_rfl (by rw [←pow_add]) hM hJ'
        (fun s hg=>(mem_Icc.mp (hD (mem_filter.mp hg).1)).2) (fun s hg=>(hfac s hg).2) ho hq hqH hH hU hc hθ ha hw hx).trans
      push_cast; gcongr <;> norm_num
  have hscale := sieve_box_scale_outer A B (v^48) M J U F a b (fun s=>(w s:ℂ)) θ (L:ℂ)
  have hlc : (L:ℂ)≠0 := by exact_mod_cast hL.ne'
  have hrow (m : ℕ) : (L:ℂ)*a m=(Vaughan.longPart V ArithmeticFunction.vonMangoldt m:ℂ) := by dsimp only [a]; field_simp
  simp only [hrow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL] at hscale
  have hp : L^2*(v:ℝ)^(17/1920:ℝ)=(v:ℝ)^(1/60:ℝ) := by
    dsimp only [L]; rw [←Real.rpow_mul_natCast (Nat.cast_nonneg v),←Real.rpow_add (by exact_mod_cast h₀)]; norm_num
  have heq (m i : ℕ) : dispersionFactor θ b (fun s=>(w s:ℂ)) S m i=dispersionFactor θ b (fun s=>(w s:ℂ)) F m i := by
    dsimp only [dispersionFactor]; congr 1; symm
    apply sum_subset (filter_subset ..); intro s hs hh
    have hh' : w s=0 := by by_contra h; exact hh (mem_filter.mpr ⟨hs,h⟩)
    simp [hh']
  have hfull : chenSievedBoxEnergy A B (v^48) M J U S (fun m=>(Vaughan.longPart V ArithmeticFunction.vonMangoldt m:ℂ)) b (fun s=>(w s:ℂ)) θ =
    chenSievedBoxEnergy A B (v^48) M J U F (fun m=>(Vaughan.longPart V ArithmeticFunction.vonMangoldt m:ℂ)) b (fun s=>(w s:ℂ)) θ := by simp only [chenSievedBoxEnergy,heq]
  change chenSievedBoxEnergy _ _ _ _ _ _ _ _ b _ _*_≤_
  rw [hfull,hscale,mul_right_comm (L^2),hp,mul_comm ((v:ℝ)^(1/60:ℝ))]; exact he


theorem chen_dispersion_blocks_cover (N : ℕ) : ∀ᶠ x : ℕ in atTop,∃v : ℕ,N≤v ∧ v≤x ∧ v^96≤x ∧ x≤2*v^96 := by
  let K := max N 192
  filter_upwards [eventually_ge_atTop (K^96)] with x hx
  let v := Nat.findGreatest (fun t : ℕ=>t^96≤x) x
  have hK : 1≤K := (by decide : 1≤192).trans (le_max_right ..)
  have hKx := (le_self_pow₀ hK (by decide : 96≠0)).trans hx
  have hKv : K≤v := Nat.le_findGreatest (P:=fun t : ℕ=>t^96≤x) hKx hx
  have hvx : v≤x := Nat.findGreatest_le _
  have hvp : v^96≤x := Nat.findGreatest_spec (P:=fun t : ℕ=>t^96≤x) hKx hx
  have hnext : x<(v+1)^96 := by
    by_contra! h
    have hv₁ : v+1≤x := (le_self_pow₀ (by omega : 1≤v+1) (by decide : 96≠0)).trans h
    exact (Nat.findGreatest_is_greatest (P:=fun t : ℕ=>t^96≤x) (by omega : v<v+1) hv₁) h
  refine ⟨v,(le_max_left N 192).trans hKv,hvx,hvp,hnext.le.trans ?_⟩
  have hv' : (192:ℝ)≤v := by exact_mod_cast (le_max_right N 192).trans hKv
  have hb := pow_le_pow_left₀ (show 0≤(v:ℝ)+1 by positivity) (by linarith only [hv'] : (v:ℝ)+1≤(193/192)*(v:ℝ)) 96
  rw [mul_pow] at hb
  have hn : (193/192:ℝ)^96≤2 := by norm_num
  exact_mod_cast hb.trans (mul_le_mul_of_nonneg_right hn (pow_nonneg (Nat.cast_nonneg v (α:=ℝ)) _))

#print axioms chen_vaughan_actual_rosser_41
#print axioms chen_vaughan_actual_full_level_short_factor
#print axioms chen_vaughan_actual_boxes_at_scale
#print axioms chen_dispersion_blocks_cover
#print axioms chen_vaughan_full_level_large_gcd

end
end Conjectures.Goldbach.ChenWindow
