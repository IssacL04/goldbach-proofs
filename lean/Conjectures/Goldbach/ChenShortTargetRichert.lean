-- Reflected Richert sieve.
import Conjectures.Goldbach.ChenShortTargetMixed
import Conjectures.Goldbach.ChenShortTargetWindow
import Conjectures.Cuts.Task8b952a412e1e9fc33f12d8a4
import Batteries.Tactic.OpenPrivate
namespace Conjectures.Goldbach.ChenWindow
noncomputable section
open Filter Finset GoldbachRoughFifth OAI.LargePrimeGaps
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.LinearSieve
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers

open Conjectures.Cuts.Task8b952a412e1e9fc33f12d8a4_aux
open MeasureTheory
open scoped BigOperators Interval Classical
open private natMod_library from Conjectures.Goldbach.ChenShortTargetWindow
open private chen_reflected_sparse_count from Conjectures.Goldbach.ChenShortTargetMixed
/-- A two-level weighted sieve as a finite linear functional on divisor data.
The medium prime and the remaining small divisor are kept separate. -/
noncomputable def chenTwoLevelSieve (L B : Finset ℕ) (Z : ℕ→Finset ℕ)
    (a : ℕ→ℝ) (b : ℕ→ℕ→ℝ) (f : ℕ→ℝ) : ℝ :=
  (∑d∈L,a d*f d) - ∑r∈B,∑d∈Z r,b r d*f (r*d)

/-- Reindexing a medium prime and a small divisor costs only one copy of the
total absolute error. The lower sieve costs one more. -/
theorem chen_two_level_transfer (L B I : Finset ℕ) (Z : ℕ→Finset ℕ)
    (a : ℕ→ℝ) (b : ℕ→ℕ→ℝ) (f g e : ℕ→ℝ) (hL : L⊆I)
    (hab : ∀d∈L,|a d|≤1) (hbb : ∀r∈B,∀d∈Z r,|b r d|≤1)
    (hI : ∀r∈B,∀d∈Z r,r*d∈I)
    (hinj : ∀r∈B,∀d∈Z r,∀t∈B,∀u∈Z t,r*d=t*u → r=t ∧ d=u)
    (hfg : ∀d∈I,|f d-g d|≤e d) :
    |chenTwoLevelSieve L B Z a b f-chenTwoLevelSieve L B Z a b g|≤2*∑d∈I,e d := by
  classical
  let T := B.sigma Z
  let φ (p : (i : ℕ) × ℕ) := p.1*p.2
  have he (d : ℕ) (hd : d∈I) : 0≤e d := (abs_nonneg _).trans (hfg d hd)
  have hi : Set.InjOn φ (T : Set ((i : ℕ) × ℕ)) := by
    rintro ⟨r,d⟩ hr ⟨t,u⟩ ht h
    obtain ⟨hr,hd⟩ := mem_sigma.mp hr
    obtain ⟨ht,hu⟩ := mem_sigma.mp ht
    obtain ⟨rfl,rfl⟩ := hinj r hr d hd t ht u hu h
    rfl
  have hsub : T.image φ⊆I := by
    intro v hv
    obtain ⟨⟨r,d⟩,ht,rfl⟩ := mem_image.mp hv
    exact hI r (mem_sigma.mp ht).1 d (mem_sigma.mp ht).2
  have hbound : (∑r∈B,∑d∈Z r,e (r*d))≤∑d∈I,e d := by
    change (∑r∈B,∑d∈Z r,e (φ ⟨r,d⟩))≤_
    rw [sum_sigma',←sum_image (f:=e) hi]
    exact sum_le_sum_of_subset_of_nonneg hsub (fun d hd _=>he d hd)
  have h₁ : |∑d∈L,a d*(f d-g d)|≤∑d∈I,e d := by
    apply (abs_sum_le_sum_abs ..).trans
    apply (sum_le_sum (g:=e) (fun d hd=>?_)).trans
      (sum_le_sum_of_subset_of_nonneg hL (fun d hd _=>he d hd))
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hab d hd)).trans (hfg d (hL hd))
  have h₂ : |∑r∈B,∑d∈Z r,b r d*(f (r*d)-g (r*d))|≤∑d∈I,e d := by
    apply (abs_sum_le_sum_abs ..).trans (le_trans (sum_le_sum (fun r hr=>?_)) hbound)
    apply (abs_sum_le_sum_abs ..).trans (sum_le_sum (fun d hd=>?_))
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hbb r hr d hd)).trans (hfg _ (hI r hr d hd))
  have hh := (abs_sub _ _).trans (add_le_add h₁ h₂)
  simp_rw [mul_sub,sum_sub_distrib] at hh
  convert hh using 1
  · apply congrArg abs
    unfold chenTwoLevelSieve
    ring
  · ring

/-- Uniqueness of the medium-prime factor in the presence of divisors supported
on smaller primes. -/
theorem chen_medium_factor_injective (B : Finset ℕ) (Z : ℕ→Finset ℕ)
    (hprime : ∀r∈B,r.Prime) (hfree : ∀r∈B,∀d∈Z r,∀t∈B,¬t∣d) :
    ∀r∈B,∀d∈Z r,∀t∈B,∀u∈Z t,r*d=t*u → r=t ∧ d=u := by
  intro r hr d hd t ht u hu he
  have hh : r∣t*u := he ▸ dvd_mul_right r d
  have hr' := hprime _ hr
  have h := (hr'.dvd_mul.mp hh).resolve_right (hfree t ht u hu r hr)
  have eq := (Nat.prime_dvd_prime_iff_eq hr' (hprime _ ht)).mp h
  subst t
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left hr'.pos he⟩
open private chenShortPrimeRow chen_short_row_error chen_short_shift_congruence chen_short_err_nonneg from Conjectures.Goldbach.ChenShortTargetMean

private theorem chen_two_level_add (L B : Finset ℕ) (Z : ℕ→Finset ℕ)
    (a : ℕ→ℝ) (b : ℕ→ℕ→ℝ) (f g : ℕ→ℝ) :
    chenTwoLevelSieve L B Z a b (fun d=>f d+g d)=
      chenTwoLevelSieve L B Z a b f+chenTwoLevelSieve L B Z a b g := by
  simp only [chenTwoLevelSieve,mul_add,sum_add_distrib];ring

private theorem chen_two_level_scale (L B : Finset ℕ) (Z : ℕ→Finset ℕ)
    (a : ℕ→ℝ) (b : ℕ→ℕ→ℝ) (c : ℝ) (f : ℕ→ℝ) :
    chenTwoLevelSieve L B Z a b (fun d=>c*f d)=c*chenTwoLevelSieve L B Z a b f := by
  simp only [chenTwoLevelSieve,mul_sub,mul_sum,mul_left_comm c]

private theorem chen_two_level_weight_sum (L B : Finset ℕ) (Z : ℕ→Finset ℕ)
    (a : ℕ→ℝ) (b : ℕ→ℕ→ℝ) (T : Finset ℕ) (w : ℕ→ℝ) (f : ℕ→ℕ→ℝ) :
    chenTwoLevelSieve L B Z a b (fun d=>∑q∈T,w q*f q d)=
      ∑q∈T,w q*chenTwoLevelSieve L B Z a b (f q) := by
  classical
  induction T using Finset.induction with
  | empty => simp [chenTwoLevelSieve]
  | insert q T hq ih =>
    simp only [sum_insert hq]
    rw [chen_two_level_add,chen_two_level_scale,ih]

private theorem chen_two_level_congr (L B : Finset ℕ) (Z : ℕ→Finset ℕ)
    (a : ℕ→ℝ) (b : ℕ→ℕ→ℝ) (f g : ℕ→ℝ)
    (hl : ∀d∈L,f d=g d) (hb : ∀r∈B,∀d∈Z r,f (r*d)=g (r*d)) :
    chenTwoLevelSieve L B Z a b f=chenTwoLevelSieve L B Z a b g := by
  unfold chenTwoLevelSieve
  congr 1
  · exact sum_congr rfl (fun d hd=>by rw [hl d hd])
  · exact sum_congr rfl (fun r hr=>sum_congr rfl (fun d hd=>by rw [hb r hr d hd]))

def ChenRichertReflectedMean (θ ρ : ℝ) : Prop :=
    ∃ C : ℝ,0<C ∧ ∀ᶠ N : ℕ in atTop,∀ H Q A : ℕ,∀ P : Finset ℕ,
      (N:ℝ)^(θ:ℝ)≤H → H≤N → 0<Q → (Q:ℝ)≤(N:ℝ)^(ρ:ℝ) →
      (∀p∈P,p≤A ∧ A-p∈Ico N (2*N)) →
      (∑p∈P,∑q∈Icc 1 Q,ShortAP.err q H (A-p:ℕ))≤C*(N:ℝ)*H/(Real.log N)^18

/-- Prime data on every reflected window may be tested against two nested levels
of divisor coefficients without a factor proportional to the number of medium primes. -/
theorem chen_reflected_two_level_prime_sieve (θ ρ : ℝ) (h : ChenRichertReflectedMean θ ρ) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ N : ℕ in atTop,∀ H Q A : ℕ,∀ P L B : Finset ℕ,∀ Z : ℕ→Finset ℕ,
      ∀ (a : ℕ→ℝ) (b : ℕ→ℕ→ℝ),
      (N:ℝ)^θ≤H → H≤N → 0<Q → (Q:ℝ)≤(N:ℝ)^ρ →
      (∀p∈P,p≤A ∧ A-p∈Ico N (2*N)) →
      (∀d∈L,d∈Icc 1 Q ∧ Nat.Coprime 2 d ∧ |a d|≤1) →
      (∀r∈B,∀d∈Z r,r*d∈Icc 1 Q ∧ Nat.Coprime 2 (r*d) ∧ |b r d|≤1) →
      (∀r∈B,∀d∈Z r,∀t∈B,∀u∈Z t,r*d=t*u → r=t ∧ d=u) →
      |(∑p∈P,∑q∈Ioc (A-p) (A-p+H),(if q.Prime then Real.log (q:ℝ) else 0)*
          chenTwoLevelSieve L B Z a b (fun d=>if d∣q+2 then 1 else 0))-
        (P.card:ℝ)*H*chenTwoLevelSieve L B Z a b (fun d=>1/(d.totient:ℝ))|≤C*N*H/(Real.log N)^18 := by
  classical
  obtain ⟨C,hC,hmean⟩ := h
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [hmean] with N hn
  intro H Q A P L B Z a b hH hHN hQ hQN hP hL hB hi
  let I := (Icc 1 Q).filter (fun d=>Nat.Coprime 2 d)
  let Op := chenTwoLevelSieve L B Z a b
  let v (q : ℕ) : ℝ := if q.Prime then Real.log (q:ℝ) else 0
  let f (q d : ℕ) : ℝ := if d∣q+2 then 1 else 0
  let g (d : ℕ) : ℝ := 1/d.totient
  let e (p d : ℕ) := ShortAP.err d H (A-p:ℕ)
  let T (p : ℕ) := Ioc (A-p) (A-p+H)
  have hI₁ : L⊆I := fun d hd=>mem_filter.mpr ⟨(hL _ hd).1,(hL _ hd).2.1⟩
  have hI₂ (r : ℕ) (hr : r∈B) (d : ℕ) (hd : d∈Z r) : r*d∈I :=
    mem_filter.mpr ⟨(hB r hr d hd).1,(hB r hr d hd).2.1⟩
  have hrow (p : ℕ) :
      |(∑q∈T p,v q*Op (f q))-(H:ℝ)*Op g|≤2*∑d∈Icc 1 Q,e p d := by
    let F (d : ℕ) := ∑q∈T p,v q*f q d
    have hfg (d : ℕ) (hd : d∈I) : |F d-(H:ℝ)*g d|≤e p d := by
      obtain ⟨hd,hodd⟩ := mem_filter.mp hd
      have hpos := (mem_Icc.mp hd).1
      have hu : (d-2).Coprime d := by
        by_cases he : d=1
        · simp [he]
        · exact (Nat.coprime_self_sub_left (by omega)).mpr hodd
      have hh := chen_short_row_error hpos hu (A-p) H
      have hF : F d=chenShortPrimeRow d (d-2) (A-p) H := by
        unfold F chenShortPrimeRow;rw [sum_filter]
        apply sum_congr rfl
        intro q _
        by_cases hd : d∣q+2
        · simp [f,v,hd,(chen_short_shift_congruence d q hpos).mp hd]
        · have hno : ¬q≡d-2 [MOD d] := fun he=>hd ((chen_short_shift_congruence d q hpos).mpr he)
          simp [f,v,hd,hno]
      rw [hF]
      simpa only [g,mul_one_div,e] using hh
    have hh := chen_two_level_transfer L B I Z a b F (fun d=>(H:ℝ)*g d) (e p) hI₁
      (fun d hd=>(hL d hd).2.2) (fun r hr d hd=>(hB r hr d hd).2.2) hI₂ hi hfg
    rw [chen_two_level_weight_sum,chen_two_level_scale] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset ..)
      (fun d _ _=>chen_short_err_nonneg d _ _)) (by norm_num))
  have hh := (abs_sum_le_sum_abs (fun p=> (∑q∈T p,v q*Op (f q))-(H:ℝ)*Op g) P).trans (sum_le_sum (fun p _=>hrow p))
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,←mul_sum] at hh
  have hm := hn H Q A P hH hHN hQ hQN hP
  calc _ = |(∑p∈P,∑q∈T p,v q*Op (f q))-(P.card:ℝ)*((H:ℝ)*Op g)| := by dsimp only [T,v,Op,f,g];rw [mul_assoc]
       _ ≤ _ := hh
       _ ≤ _ := (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)

-- Density estimates extracted from the accepted upstream cut Task8b952a412e1e9fc33f12d8a4.
-- These estimates concern divisor weights and so can be applied to reflected short intervals.
private theorem chen_richert_lower_euler :
    ∀ᶠ N : ℕ in atTop,∀ H : ℕ,∀ he : Even N,
      ((4 / 15 - 1 / 500 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant)) * sieveV N (zCut N) ≤
        (mainSieve N H he).mainSum (lowerRosserWeight (primorialCut N (zCut N)) (dLvl N)) := by
  obtain ⟨K, hK, hloc⟩ := local_product_bound_of_sievingPrimes
  obtain ⟨D₀, hD₀⟩ := lower_density_s0 hK
  filter_upwards [
    eventually_params,
    eventually_rpow_ratio_ge (404 / 1000 : ℝ) (D₀ : ℝ) (by norm_num)
  ] with N hP hDbig
  obtain ⟨hN100, hd2, hz2, hzy, _, hd_lo, _, _, hz_hi, _, _, _, _⟩ := hP
  intro H he
  have hDge : D₀ ≤ dLvl N := by
    have : (D₀ : ℝ) ≤ (dLvl N : ℝ) := hDbig.trans hd_lo
    exact_mod_cast this
  have hSloc : HasDimensionOneLocalProductBound (mainSieve N H he) K :=
    hloc N (zCut N) he (mainSieve N H he) rfl rfl
  have hcut : ∀ p ∈ (primorialCut N (zCut N)).primeFactors, p < zCut N := by
    intro p hp
    rw [primorialCut_factors] at hp
    exact mem_range.mp (mem_filter.mp hp).1
  have hmain_tab : (mainSieve N H he).mainSum (lowerRosserWeight (primorialCut N (zCut N)) (dLvl N)) =
      lowerRosserSetDensitySum (mainSieve N H he).nu (dLvl N)
        (suzukiSupportedBelow (mainSieve N H he) (zCut N)) := by
    have hcar : suzukiSupportedBelow (mainSieve N H he) (zCut N) = (primorialCut N (zCut N)).primeFactors :=
      Finset.filter_eq_self.mpr hcut
    rw [hcar]
    exact mainSum_lowerRosserWeight_eq_setDensitySum (mainSieve N H he) (dLvl N)
  have hlow := hD₀ (dLvl N) hDge (mainSieve N H he) hSloc hz2
  dsimp only at hlow
  change ((4 / 15 - 1 / 500 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant)) *
      suzukiVProduct (mainSieve N H he) (zCut N : ℝ) ≤
      lowerRosserSetDensitySum (mainSieve N H he).nu (dLvl N)
        (suzukiSupportedBelow (mainSieve N H he) (zCut N)) at hlow
  rw [mainSieve_suzukiVProduct, ← hmain_tab] at hlow
  exact hlow

private theorem chen_richert_upper_euler :
    ∀ᶠ N : ℕ in atTop,∀ H : ℕ,∀ he : Even N,∀ q∈qPrimes N,
      (perQSieve N H q he).mainSum (upperRosserWeight (primorialCut N (ySub N q)) (dSub N q)) ≤
        ((201 / 200 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant)) * sieveV N (zCut N) *
          (Real.log (zCut N : ℝ) / Real.log (dSub N q : ℝ)) := by
  obtain ⟨Kloc, hKloc, hloc⟩ := local_product_bound_of_sievingPrimes
  obtain ⟨Kv, hKv, hVrat⟩ := sieveV_ratio_le
  let εu : ℝ := (1 / 500 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant / 3)
  have hεu : 0 < εu := by dsimp [εu]; positivity
  obtain ⟨D₀, hgen⟩ := Taske724d7d203de1af512de02c5_chen_A2_upper_aux.A2Upper.upper_general hKloc hεu
  have hlogK : ∀ᶠ N : ℕ in atTop, 50000 * Kv ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop _
  filter_upwards [eventually_params, eventually_dSub_large D₀, hlogK] with N hP hDsub hlogbig
  obtain ⟨hN100, hd2, hz2, _, _, _, _, _, _, _, _, _, _⟩ := hP
  intro H he q hq
  obtain ⟨hdD0, hdSub2, hy2, hylt, hlogy_ge⟩ := hDsub q hq
  have hSloc : HasDimensionOneLocalProductBound (perQSieve N H q he) Kloc :=
    hloc N (ySub N q) he (perQSieve N H q he) rfl rfl
  have hcut : ∀ r ∈ (primorialCut N (ySub N q)).primeFactors, r < ySub N q := by
    intro r hr
    rw [primorialCut_factors] at hr
    exact mem_range.mp (mem_filter.mp hr).1
  have hmain := hgen (dSub N q) hdD0 (perQSieve N H q he) hSloc 3 (by norm_num) (by norm_num) hy2 hcut
  change (perQSieve N H q he).mainSum (upperRosserWeight (primorialCut N (ySub N q)) (dSub N q)) ≤
      (2 * Real.exp Real.eulerMascheroniConstant / 3 + εu) * suzukiVProduct (perQSieve N H q he) (ySub N q : ℝ) at hmain
  rw [perQSieve_suzukiVProduct] at hmain
  have hV := hVrat N q he (by omega) hq hy2
  have hlogy_pos : 0 < Real.log (ySub N q : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < ySub N q by omega))
  have hlogd_pos : 0 < Real.log (dSub N q : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < dSub N q by omega))
  have hlogz_pos : 0 < Real.log (zCut N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < zCut N by omega))
  have hlog_cube : (1 / 3 : ℝ) * Real.log (dSub N q : ℝ) ≤ Real.log (ySub N q : ℝ) := by
    have hdpos : (0 : ℝ) < (dSub N q : ℝ) := by exact_mod_cast (show 0 < dSub N q by omega)
    calc
      (1 / 3 : ℝ) * Real.log (dSub N q : ℝ) = Real.log ((dSub N q : ℝ) ^ (1 / 3 : ℝ)) := by
        rw [Real.log_rpow hdpos]
      _ ≤ Real.log (ySub N q : ℝ) :=
        Real.log_le_log (Real.rpow_pos_of_pos hdpos _) (Nat.le_ceil _)
  have hrat1 : Real.log (zCut N : ℝ) / Real.log (ySub N q : ℝ) ≤
      3 * (Real.log (zCut N : ℝ) / Real.log (dSub N q : ℝ)) := by
    calc
      Real.log (zCut N : ℝ) / Real.log (ySub N q : ℝ)
          ≤ Real.log (zCut N : ℝ) / ((1 / 3 : ℝ) * Real.log (dSub N q : ℝ)) :=
            div_le_div_of_nonneg_left hlogz_pos.le (by positivity) hlog_cube
      _ = 3 * (Real.log (zCut N : ℝ) / Real.log (dSub N q : ℝ)) := by ring
  have hKv_err : Kv / Real.log (ySub N q : ℝ) ≤ 1 / 500 := by
    rw [div_le_iff₀ hlogy_pos]
    linarith
  have hV_final : sieveV N (ySub N q) ≤
      sieveV N (zCut N) * (3 * (Real.log (zCut N : ℝ) / Real.log (dSub N q : ℝ))) * (501 / 500 : ℝ) := by
    have h1 : 1 + Kv / Real.log (ySub N q : ℝ) ≤ 501 / 500 := by linarith
    calc
      sieveV N (ySub N q)
          ≤ sieveV N (zCut N) * (Real.log (zCut N : ℝ) / Real.log (ySub N q : ℝ)) *
              (1 + Kv / Real.log (ySub N q : ℝ)) := hV
      _ ≤ sieveV N (zCut N) * (3 * (Real.log (zCut N : ℝ) / Real.log (dSub N q : ℝ))) * (501 / 500 : ℝ) := by
            have hVp : 0 ≤ sieveV N (zCut N) := (sieveV_pos (m := zCut N) he).le
            have h1_nn : 0 ≤ 1 + Kv / Real.log (ySub N q : ℝ) := by positivity
            have h2_nn : 0 ≤ sieveV N (zCut N) * (Real.log (zCut N : ℝ) / Real.log (ySub N q : ℝ)) :=
              mul_nonneg hVp (div_nonneg hlogz_pos.le hlogy_pos.le)
            have h3_le : sieveV N (zCut N) * (Real.log (zCut N : ℝ) / Real.log (ySub N q : ℝ)) ≤
                sieveV N (zCut N) * (3 * (Real.log (zCut N : ℝ) / Real.log (dSub N q : ℝ))) :=
              mul_le_mul_of_nonneg_left hrat1 hVp
            exact mul_le_mul h3_le h1 h1_nn (mul_nonneg hVp (by positivity))
  have hmain_final : (perQSieve N H q he).mainSum (upperRosserWeight (primorialCut N (ySub N q)) (dSub N q)) ≤
      ((201 / 200 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant)) * sieveV N (zCut N) *
        (Real.log (zCut N : ℝ) / Real.log (dSub N q : ℝ)) := by
    have hcoef_eq : 2 * Real.exp Real.eulerMascheroniConstant / 3 + εu =
        (501 / 500 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant / 3) := by
      dsimp [εu]; ring
    rw [hcoef_eq] at hmain
    have hprod_pos : 0 ≤ (501 / 500 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant / 3) := by positivity
    calc
      (perQSieve N H q he).mainSum (upperRosserWeight (primorialCut N (ySub N q)) (dSub N q))
          ≤ (501 / 500 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant / 3) * sieveV N (ySub N q) := hmain
      _ ≤ (501 / 500 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant / 3) *
            (sieveV N (zCut N) * (3 * (Real.log (zCut N : ℝ) / Real.log (dSub N q : ℝ))) * (501 / 500 : ℝ)) :=
            mul_le_mul_of_nonneg_left hV_final hprod_pos
      _ = ((501 / 500 : ℝ) * (501 / 500 : ℝ)) *
            ((2 * Real.exp Real.eulerMascheroniConstant) * sieveV N (zCut N) *
              (Real.log (zCut N : ℝ) / Real.log (dSub N q : ℝ))) := by ring
      _ ≤ (201 / 200 : ℝ) *
            ((2 * Real.exp Real.eulerMascheroniConstant) * sieveV N (zCut N) *
              (Real.log (zCut N : ℝ) / Real.log (dSub N q : ℝ))) := by
            have hnn : 0 ≤ (2 * Real.exp Real.eulerMascheroniConstant) * sieveV N (zCut N) *
                (Real.log (zCut N : ℝ) / Real.log (dSub N q : ℝ)) :=
              mul_nonneg (mul_nonneg (by positivity) (sieveV_pos he).le) (div_nonneg hlogz_pos.le hlogd_pos.le)
            exact mul_le_mul_of_nonneg_right (by norm_num) hnn
      _ = ((201 / 200 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant)) * sieveV N (zCut N) *
            (Real.log (zCut N : ℝ) / Real.log (dSub N q : ℝ)) := by ring
  exact hmain_final


noncomputable def chenRichertEuler (N : ℕ) : ℝ :=
  (∑d∈(primorialCut N (zCut N)).divisors,lowerRosserWeight (primorialCut N (zCut N)) (dLvl N) d/(d.totient:ℝ))-
    ∑q∈qPrimes N,rWeight N q / ((q:ℝ)-1) *
      ∑d∈(primorialCut N (ySub N q)).divisors,upperRosserWeight (primorialCut N (ySub N q)) (dSub N q) d/(d.totient:ℝ)

theorem chen_richert_positive_density : ∃ c : ℝ,0<c ∧ ∀ᶠ N : ℕ in atTop,Even N →
    c/Real.log (N:ℝ)≤chenRichertEuler N := by
  classical
  obtain ⟨c,hc,hV⟩ := sieveV_ge_singD_div_log
  let E := 2*Real.exp Real.eulerMascheroniConstant
  have hE : 0<E := by dsimp only [E];positivity
  refine ⟨E*c/100,by positivity,?_⟩
  filter_upwards [chen_richert_lower_euler,chen_richert_upper_euler,richert_prime_sum_upper,
    hV,eventually_params] with N hlow hu hsum hV hparam
  intro he
  let V := sieveV N (zCut N)
  let R (q : ℕ) := Real.log (zCut N : ℝ) / Real.log (dSub N q : ℝ)
  let M (q : ℕ) := (perQSieve N 0 q he).mainSum (upperRosserWeight (primorialCut N (ySub N q)) (dSub N q))
  have hV0 : 0≤V := (sieveV_pos he).le
  obtain ⟨hN,_,hz,hzy,_⟩ := hparam
  have hpt (q : ℕ) (hq : q∈qPrimes N) :
      rWeight N q / ((q:ℝ)-1)*M q ≤ ((201/200:ℝ)*E*V)*(rWeight N q*R q/((q:ℝ)-1)) := by
    have hqp : (2:ℝ)≤q := by exact_mod_cast (mem_filter.mp hq).2.1.two_le
    have hh := mul_le_mul_of_nonneg_left (hu 0 he q hq)
      (show 0≤rWeight N q/((q:ℝ)-1) from div_nonneg (rWeight_bounds (by omega : 2≤yCut N) hq).1 (by linarith only [hqp]))
    convert hh using 1 <;> dsimp only [M,E,V,R] <;> ring
  have hlarge := sum_le_sum hpt
  rw [←mul_sum] at hlarge
  have htotal := hlarge.trans (mul_le_mul_of_nonneg_left hsum (show 0≤201/200*E*V by positivity))
  have hl := hlow 0 he
  change (4 / 15 - 1 / 500 : ℝ) * E * V≤_ at hl
  let L := (mainSieve N 0 he).mainSum (lowerRosserWeight (primorialCut N (zCut N)) (dLvl N))
  have hd : E*V/100≤L-∑q∈qPrimes N,rWeight N q/((q:ℝ)-1)*M q := by
    change _≤L-_
    change _≤L at hl
    linarith only [hl,htotal,mul_nonneg hE.le hV0]
  have hlog : 0<Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hv : c/Real.log (N:ℝ)≤V := by
    apply le_trans _ (hV he)
    apply div_le_div_of_nonneg_right _ hlog.le
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_singD N) hc.le
  have hmain : E*c/100/Real.log (N:ℝ)≤E*V/100 := by
    have hh := mul_le_mul_of_nonneg_left hv (show 0≤E/100 by positivity)
    convert hh using 1 <;> ring
  apply (hmain.trans hd).trans_eq
  simp only [chenRichertEuler,L,M,BoundingSieve.mainSum,div_eq_mul_inv]
  rfl

private def chenRichertLow (N : ℕ) :=
  (primorialCut N (zCut N)).divisors.filter (fun d=>d<dLvl N)
private def chenRichertUpperSet (N q : ℕ) :=
  (primorialCut N (ySub N q)).divisors.filter (fun d=>d<dSub N q)
private noncomputable def chenRichertUpperWeight (N q d : ℕ) : ℝ :=
  rWeight N q*upperRosserWeight (primorialCut N (ySub N q)) (dSub N q) d
private noncomputable def chenRichertOp (N : ℕ) (f : ℕ→ℝ) : ℝ :=
  chenTwoLevelSieve (chenRichertLow N) (qPrimes N) (chenRichertUpperSet N)
    (lowerRosserWeight (primorialCut N (zCut N)) (dLvl N)) (chenRichertUpperWeight N) f

private theorem chen_richert_small_divisors {N r d t : ℕ} (hD : 1≤dLvl N)
    (hr : r∈qPrimes N) (hd : d∈(primorialCut N (ySub N r)).divisors) (ht : t∈qPrimes N) : ¬t∣d := by
  intro h
  obtain ⟨hi,hpr,_⟩ := mem_filter.mp ht
  have hf := Nat.mem_primeFactors.mpr ⟨hpr,h.trans (Nat.dvd_of_mem_divisors hd),
    (primorialCut_squarefree N (ySub N r)).ne_zero⟩
  rw [primorialCut_factors] at hf
  have hh := mem_range.mp (mem_filter.mp hf).1
  have hy := ySub_le_zCut hD (mem_Ico.mp (mem_filter.mp hr).1).1
  have hz := (mem_Ico.mp hi).1
  omega

private theorem chen_richert_op_data {N : ℕ} (he : Even N) (hD : 1≤dLvl N) (hy : 2≤yCut N) :
    (∀d∈chenRichertLow N,d∈Icc 1 (dLvl N) ∧ Nat.Coprime 2 d ∧
      |lowerRosserWeight (primorialCut N (zCut N)) (dLvl N) d|≤1) ∧
    (∀r∈qPrimes N,∀d∈chenRichertUpperSet N r,r*d∈Icc 1 (dLvl N) ∧ Nat.Coprime 2 (r*d) ∧
      |chenRichertUpperWeight N r d|≤1) ∧
    (∀r∈qPrimes N,∀d∈chenRichertUpperSet N r,∀t∈qPrimes N,∀u∈chenRichertUpperSet N t,
      r*d=t*u → r=t ∧ d=u) := by
  classical
  have hodd (m d : ℕ) (hd : d∈(primorialCut N m).divisors) : Nat.Coprime 2 d :=
    ((primorialCut_coprime_N N m).symm.coprime_dvd_left (even_iff_two_dvd.mp he)).coprime_dvd_right (Nat.dvd_of_mem_divisors hd)
  refine ⟨?_,?_,chen_medium_factor_injective _ _ (fun q h=>(mem_filter.mp h).2.1)
    (fun r hr d hd t ht=>chen_richert_small_divisors hD hr (mem_filter.mp hd).1 ht)⟩
  · intro d hd
    obtain ⟨hd,hl⟩ := mem_filter.mp hd
    exact ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,hl.le⟩,hodd _ _ hd,abs_lowerRosserWeight_le_one ..⟩
  · intro r hr d hd
    obtain ⟨hd,hl⟩ := mem_filter.mp hd
    obtain ⟨_,hpr,hn⟩ := mem_filter.mp hr
    have hodd' : Nat.Coprime 2 r := Nat.prime_two.coprime_iff_not_dvd.mpr (fun h=>by
      have h₂ := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp h
      exact hn (h₂ ▸ (even_iff_two_dvd.mp he)))
    have hprod := (Nat.mul_le_mul_left r hl.le).trans (Nat.mul_div_le _ _)
    refine ⟨mem_Icc.mpr ⟨Nat.mul_pos hpr.pos (Nat.pos_of_mem_divisors hd),hprod⟩,
      Nat.coprime_mul_iff_right.mpr ⟨hodd',hodd _ _ hd⟩,?_⟩
    have hw := rWeight_bounds hy hr
    rw [chenRichertUpperWeight,abs_mul,abs_of_nonneg hw.1]
    exact (mul_le_of_le_one_right hw.1 (abs_upperRosserWeight_le_one ..)).trans (hw.2.trans (by norm_num [lamW]))

private theorem chen_richert_op_model {N : ℕ} (hD : 1≤dLvl N) :
    chenRichertOp N (fun d=>1/(d.totient:ℝ))=chenRichertEuler N := by
  classical
  have hlow : (∑d∈chenRichertLow N,lowerRosserWeight (primorialCut N (zCut N)) (dLvl N) d*(1/(d.totient:ℝ)))=
      ∑d∈(primorialCut N (zCut N)).divisors,lowerRosserWeight (primorialCut N (zCut N)) (dLvl N) d/(d.totient:ℝ) := by
    simp only [mul_one_div]
    apply sum_subset (filter_subset ..)
    intro d hd hn
    have hnot : ¬d<dLvl N := fun h=>hn (mem_filter.mpr ⟨hd,h⟩)
    simp [lowerRosserWeight,hnot]
  have hhigh (q : ℕ) (hq : q∈qPrimes N) :
      (∑d∈chenRichertUpperSet N q,chenRichertUpperWeight N q d*(1/((q*d).totient:ℝ)))=
      rWeight N q / ((q:ℝ)-1) *
        ∑d∈(primorialCut N (ySub N q)).divisors,upperRosserWeight (primorialCut N (ySub N q)) (dSub N q) d/(d.totient:ℝ) := by
    have hr := (mem_filter.mp hq).2.1
    rw [mul_sum]
    calc _ = ∑d∈chenRichertUpperSet N q,(rWeight N q / ((q:ℝ)-1))*(upperRosserWeight (primorialCut N (ySub N q)) (dSub N q) d/(d.totient:ℝ)) := by
           apply sum_congr rfl
           intro d hd
           have hc := hr.coprime_iff_not_dvd.mpr (chen_richert_small_divisors hD hq (mem_filter.mp hd).1 hq)
           rw [Nat.totient_mul hc,Nat.totient_prime hr,Nat.cast_mul,Nat.cast_sub hr.one_le,Nat.cast_one,chenRichertUpperWeight]
           simp only [div_eq_mul_inv,mul_inv_rev];ring
         _ = _ := by
           apply sum_subset (filter_subset ..)
           intro d hd hn
           have hnot : ¬d<dSub N q := fun h=>hn (mem_filter.mpr ⟨hd,h⟩)
           simp [upperRosserWeight,hnot]
  exact congrArg₂ (· - ·) hlow (sum_congr rfl hhigh)

private theorem chen_richert_gcd_filter (P m : ℕ) (hP : 0<P) (hm : 0< m) :
    P.divisors.filter (fun d=>d∣m)=(m.gcd P).divisors := by
  ext d
  rw [mem_filter,Nat.mem_divisors,Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h₁,_⟩,h₂⟩
    exact ⟨Nat.dvd_gcd h₂ h₁,(Nat.gcd_pos_of_pos_left P hm).ne'⟩
  · rintro ⟨h,_⟩
    exact ⟨⟨h.trans (Nat.gcd_dvd_right ..),hP.ne'⟩,h.trans (Nat.gcd_dvd_left ..)⟩

private theorem chen_richert_gcd_layer (P D m : ℕ) (w : ℕ→ℝ) (hP : 0<P) (hm : 0< m)
    (hw : ∀d,D≤d → w d=0) :
    (∑d∈P.divisors.filter (fun d=>d<D),w d*(if d∣m then 1 else 0))=
      ∑d∈(m.gcd P).divisors,w d := by
  classical
  have hu : (∑d∈P.divisors.filter (fun d=>d<D),w d*(if d∣m then 1 else 0))=
      ∑d∈P.divisors,w d*(if d∣m then 1 else 0) := by
    apply sum_subset (filter_subset ..)
    intro d hd hn
    have hle : D≤d := le_of_not_gt (fun h=>hn (mem_filter.mpr ⟨hd,h⟩))
    rw [hw d hle,zero_mul]
  rw [hu]
  simp_rw [mul_ite,mul_one,mul_zero,←sum_filter,chen_richert_gcd_filter P m hP hm]

private theorem chen_richert_pointwise {N m : ℕ} (he : Even N) (hm : 0< m)
    (hz : zCut N≤dLvl N) (hD : 1≤dLvl N) (hy : 2≤yCut N)
    (hsub : ∀r∈qPrimes N,1<dSub N r ∧ ySub N r≤dSub N r) :
    chenRichertOp N (fun d=>if d∣m then 1 else 0) ≤
      if m.Coprime (primorialCut N (zCut N)) then
        1-∑r∈qPrimes N,if r∣m then rWeight N r else 0 else 0 := by
  classical
  let P := primorialCut N (zCut N)
  let D := dLvl N
  let V (r : ℕ) := dSub N r
  let R (r : ℕ) := primorialCut N (ySub N r)
  let F (r : ℕ) := ∑d∈chenRichertUpperSet N r,chenRichertUpperWeight N r d*(if r*d∣m then 1 else 0)
  have hlow := chen_richert_gcd_layer P D m (lowerRosserWeight P D) (primorialCut_pos ..) hm
    (fun d hd=>by simp [lowerRosserWeight,not_lt.mpr hd])
  have hcert := lowerRosserWeight_certificate (primorialCut_squarefree N (zCut N))
    (primorialCut_squarefree N (zCut N)).ne_zero (fun p hp=>by
      rw [primorialCut_factors] at hp;exact (mem_range.mp (mem_filter.mp hp).1).trans_le hz)
  have hlo := lowerRosserWeight_divisor_sum hcert (Nat.gcd_dvd_right m P)
  have hu (r : ℕ) (hr : r∈qPrimes N) (hd : r∣m) :
      rWeight N r*(if (m/r).Coprime (R r) then 1 else 0) ≤ F r := by
    have hrp := (mem_filter.mp hr).2.1
    have hm' := Nat.div_pos (Nat.le_of_dvd hm hd) hrp.pos
    have hh := chen_richert_gcd_layer (R r) (V r) (m/r) (upperRosserWeight (R r) (V r)) (primorialCut_pos ..) hm'
      (fun d hd=>by simp [upperRosserWeight,not_lt.mpr hd])
    have hc := upperRosserWeight_certificate (primorialCut_squarefree N (ySub N r))
      (primorialCut_squarefree N (ySub N r)).ne_zero (hsub r hr).1 (fun p hp=>by
        rw [primorialCut_factors] at hp;exact (mem_range.mp (mem_filter.mp hp).1).trans_le (hsub r hr).2)
    have h := mul_le_mul_of_nonneg_left (upperRosserWeight_divisor_sum hc (Nat.gcd_dvd_right (m/r) (R r))) (rWeight_bounds hy hr).1
    change _≤rWeight N r*_ at h
    apply h.trans_eq
    rw [←hh,mul_sum]
    apply sum_congr rfl
    intro d _
    have heq : (r*d∣m) ↔ d∣m/r := by rw [←Nat.mul_div_cancel' hd, Nat.mul_div_cancel_left _ hrp.pos,Nat.mul_dvd_mul_iff_left hrp.pos]
    by_cases hrd : r*d∣m
    · simp only [if_pos hrd,if_pos (heq.mp hrd),mul_one,chenRichertUpperWeight,R,V]
    · simp only [if_neg hrd,if_neg (fun h=>hrd (heq.mpr h)),mul_zero,zero_mul]
  have hn (r : ℕ) (hd : ¬r∣m) : F r=0 := by
    apply sum_eq_zero
    intro d _
    rw [if_neg (fun h=>hd ((dvd_mul_right r d).trans h)),mul_zero]
  change (∑d∈P.divisors.filter (fun d=>d<D),lowerRosserWeight P D d*(if d∣m then 1 else 0))-
    (∑r∈qPrimes N,F r)≤_
  rw [hlow]
  change (∑d∈(m.gcd P).divisors,lowerRosserWeight P D d)-(∑r∈qPrimes N,F r)≤_
  by_cases hc : m.Coprime P
  · rw [if_pos hc]
    rw [if_pos (show m.gcd P=1 from hc)] at hlo
    apply sub_le_sub hlo (sum_le_sum (fun r hr=>?_))
    by_cases hd : r∣m
    · have hR : R r∣P := primorialCut_dvd_mono (ySub_le_zCut hD (mem_Ico.mp (mem_filter.mp hr).1).1)
      have hg := (hc.coprime_dvd_left (Nat.div_dvd_of_dvd hd)).coprime_dvd_right hR
      simpa only [if_pos hd,if_pos hg,mul_one] using hu r hr hd
    · simp only [if_neg hd,hn r hd,le_refl]
  · rw [if_neg hc]
    rw [if_neg (show m.gcd P≠1 from hc)] at hlo
    have hnon : 0≤∑r∈qPrimes N,F r := by
      apply sum_nonneg;intro r hr
      by_cases hd : r∣m
      · exact (mul_nonneg (rWeight_bounds hy hr).1 (by split <;> norm_num)).trans (hu r hr hd)
      · rw [hn r hd]
    linarith only [hlo,hnon]


private theorem chen_richert_all_factors {N m : ℕ} (hm : 0< m) (hmN : m.Coprime N)
    (hc : m.Coprime (primorialCut N (zCut N))) {r : ℕ} (hr : r∈m.primeFactors) :
    zCut N≤r ∧ ¬r∣N := by
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hr
  have hn : ¬r∣N := fun hh=>hp.not_dvd_one (hmN ▸ Nat.dvd_gcd hd hh)
  refine ⟨?_,hn⟩
  by_contra! h
  have hcut : r∣primorialCut N (zCut N) := Finset.dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_range.mpr h,hp,hn⟩)
  exact hp.not_dvd_one (hc ▸ Nat.dvd_gcd hd hcut)

private theorem chen_richert_weight_nonpos {N m K : ℕ} (hm : 0< m) (hy : 2≤yCut N)
    (hcN : m.Coprime N) (hc : m.Coprime (primorialCut N (zCut N)))
    (hsq : Squarefree m) (hω : K< m.primeFactorsList.length)
    (hscale : Real.log (m:ℝ)≤((K:ℝ)+1-8/7)*Real.log (yCut N : ℝ)) :
    1-∑q∈qPrimes N,(if q∣m then rWeight N q else 0)≤0 := by
  have hlogy : 0<Real.log (yCut N : ℝ) := Real.log_pos (by exact_mod_cast (show 1<yCut N by omega))
  have hsub_eq : (qPrimes N).filter (fun q=>q∣m)=m.primeFactors.filter (fun q=>q<yCut N) := by
    ext q
    constructor
    · intro h
      obtain ⟨hq,hd⟩ := mem_filter.mp h
      obtain ⟨hi,hp,_⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,hm.ne'⟩,(mem_Ico.mp hi).2⟩
    · intro h
      obtain ⟨hf,hly⟩ := mem_filter.mp h
      obtain ⟨hl,hn⟩ := chen_richert_all_factors hm hcN hc hf
      obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hf
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨hl,hly⟩,hp,hn⟩,hd⟩
  have hsum_eq :
      (∑ q ∈ qPrimes N, if q ∣ m then rWeight N q else 0) =
        lamW * ∑ q ∈ m.primeFactors.filter (fun q => q < yCut N),
          (1 - Real.log (q : ℝ) / Real.log (yCut N : ℝ)) := by
    rw [← Finset.sum_filter, hsub_eq, Finset.mul_sum]
    rfl
  have htail :
      (∑ q ∈ m.primeFactors, (1 - Real.log (q : ℝ) / Real.log (yCut N : ℝ))) ≤
        ∑ q ∈ m.primeFactors.filter (fun q => q < yCut N),
          (1 - Real.log (q : ℝ) / Real.log (yCut N : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not m.primeFactors (fun q => q < yCut N)]
    have hnonpos :
        (∑ q ∈ m.primeFactors.filter (fun q => ¬ q < yCut N),
          (1 - Real.log (q : ℝ) / Real.log (yCut N : ℝ))) ≤ 0 := by
      apply Finset.sum_nonpos
      intro q hq
      have hge : yCut N ≤ q := by
        have := (mem_filter.mp hq).2
        omega
      have hlogge : Real.log (yCut N : ℝ) ≤ Real.log (q : ℝ) :=
        Real.log_le_log (by exact_mod_cast (show 0 < yCut N by omega)) (by exact_mod_cast hge)
      have hdivge : 1 ≤ Real.log (q : ℝ) / Real.log (yCut N : ℝ) := (one_le_div hlogy).mpr hlogge
      linarith
    linarith
  have hprod_log :
      (∑ q ∈ m.primeFactors, Real.log (q : ℝ)) = Real.log ((m : ℕ) : ℝ) := by
    rw [← Real.log_prod]
    · congr 1
      rw [← Nat.cast_prod]
      exact_mod_cast Nat.prod_primeFactors_of_squarefree hsq
    · intro q hq
      exact_mod_cast (Nat.mem_primeFactors.mp hq).1.ne_zero

  have hcardK : (K:ℝ)+1≤(m.primeFactors.card:ℝ) := by
    rw [←cardFactors_eq_card_primeFactors_of_squarefree hsq,ArithmeticFunction.cardFactors_apply]
    exact_mod_cast hω
  have hratio_le := (div_le_iff₀ hlogy).mpr hscale
  have hfull : (8 / 7 : ℝ) ≤
      ∑ q ∈ m.primeFactors, (1 - Real.log (q : ℝ) / Real.log (yCut N : ℝ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← Finset.sum_div, hprod_log]
    linarith
  have hge1 : (1 : ℝ) ≤ ∑ q ∈ qPrimes N, if q ∣ m then rWeight N q else 0 := by
    rw [hsum_eq]
    have hlam : (0 : ℝ) ≤ lamW := by unfold lamW; norm_num
    calc
      (1 : ℝ) = lamW * (8 / 7 : ℝ) := by unfold lamW; norm_num
      _ ≤ lamW * ∑ q ∈ m.primeFactors.filter (fun q => q < yCut N),
            (1 - Real.log (q : ℝ) / Real.log (yCut N : ℝ)) :=
        mul_le_mul_of_nonneg_left (hfull.trans htail) hlam
  linarith


private theorem chen_richert_count_or_square {N m M : ℕ} (hm : 2≤ m) (hM : m≤M)
    (hcN : m.Coprime N) (hc : m.Coprime (primorialCut N (zCut N))) (hz : 1≤zCut N)
    (hnot : m∉largeSquares M (zCut N-1)) :
    Squarefree m := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro r hp hr
  have hrd : r∣m := (dvd_mul_left r r).trans hr
  obtain ⟨hl,_⟩ := chen_richert_all_factors (by omega) hcN hc (Nat.mem_primeFactors.mpr ⟨hp,hrd,by omega⟩)
  apply hnot
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hM⟩,r,mem_Icc.mpr ⟨by omega,(Nat.le_of_dvd (by omega) hrd).trans hM⟩,?_⟩
  simpa only [pow_two] using hr

private noncomputable def chenRichertScale (β : ℝ) (N : ℕ) : ℕ :=
  2^(Nat.clog 2 ⌈4*(N:ℝ)^β⌉₊)

private theorem chen_richert_scale_bounds (N : ℕ) (hN : 1≤N) (β : ℝ) (hβ : 0≤β) :
    4*(N:ℝ)^β≤(chenRichertScale β N:ℝ) ∧ (chenRichertScale β N:ℝ)≤16*(N:ℝ)^β ∧
    ∃ k : ℕ,0<k ∧ chenRichertScale β N=2^k := by
  let x := (N:ℝ)^β
  let m := ⌈4*x⌉₊
  let k := Nat.clog 2 m
  have hx : 1≤x := Real.one_le_rpow (by exact_mod_cast hN) hβ
  have hm : 4*x≤(m:ℝ) := Nat.le_ceil _
  have hm' : (m:ℝ)<4*x+1 := Nat.ceil_lt_add_one (by positivity)
  have hm4 : 4≤ m := by exact_mod_cast (show (4:ℝ)≤ m by linarith)
  have hk := Nat.clog_pos (by decide : 1<2) (by omega : 1< m)
  have hml := Nat.le_pow_clog (by decide : 1<2) m
  have hmu : 2^k≤2*m := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show k≠0 from hk.ne')
    have hh := Nat.pow_pred_clog_lt_self 2 (by omega : 1< m)
    change 2^k.pred< m at hh
    rw [hj,Nat.pred_succ] at hh
    rw [hj,pow_succ];omega
  have hmu' : ((2^k:ℕ):ℝ)≤2*(m:ℝ) := by exact_mod_cast hmu
  exact ⟨hm.trans (Nat.cast_le.mpr hml),by change ((2^k:ℕ):ℝ)≤16*x;linarith only [hm',hmu',hx],k,hk,rfl⟩

private theorem chen_richert_scale_grows (β : ℝ) (hβ : 0<β) :
    Tendsto (chenRichertScale β) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  have h := ((tendsto_rpow_atTop hβ).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (b:ℝ)
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with N hh hN
  have hl := (chen_richert_scale_bounds N hN β hβ.le).1
  change (b:ℝ)≤(N:ℝ)^β at hh
  exact_mod_cast (show (b:ℝ)≤(chenRichertScale β N:ℝ) by linarith only [hh,hl,Nat.cast_nonneg (α:=ℝ) b])

private theorem chen_richert_parameters (β ρ : ℝ) (K : ℕ) (hβ : 0<β) (hβ₁ : β≤1)
    (hρ : β*(81/200)<ρ) (hK : 3≤K) (hβK : 1≤β*((7*(K:ℝ)-1)/20)) :
    ∀ᶠ N : ℕ in atTop,
      let S := chenRichertScale β N
      Even S ∧ (∀q : ℕ,q.Prime → 2<q → (q+2).Coprime S) ∧ 0<dLvl S ∧
      (dLvl S:ℝ)≤(N:ℝ)^ρ ∧ 4≤zCut S ∧ zCut S≤dLvl S ∧ 2≤yCut S ∧ 1<S ∧
      Real.log (S:ℝ)≤2*Real.log N ∧ (Real.log (N:ℝ))^20≤((zCut S-1:ℕ):ℝ) ∧
      (N:ℝ)^((4*β/5)/8)≤(zCut S:ℝ) ∧
      (∀r∈qPrimes S,1<dSub S r ∧ ySub S r≤dSub S r) ∧
      Real.log ((3*N+2:ℕ):ℝ)≤((K:ℝ)+1-8/7)*Real.log (yCut S : ℝ) := by
  let g := chenRichertScale β
  let a := (7*(K:ℝ)-1)/20
  have ha : 1≤a := by
    have hh : (3:ℝ)≤K := by exact_mod_cast hK
    dsimp only [a]
    linarith only [hh]
  have hb := chen_richert_scale_grows β hβ
  have hpow (e : ℝ) (he : 0<e) (t : ℝ) :=
    ((tendsto_rpow_atTop he).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop t
  have hlog := Taske724d7d203de1af512de02c5_conv_bv_aux_logpow (β/20) 20 (by positivity)
  filter_upwards [hb.eventually eventually_params,hb.eventually (eventually_dSub_large 2),
    hpow (ρ-β*(81/200)) (by linarith) (16^(81/200:ℝ)),hpow (β/20) (by positivity) 2,
    hlog,eventually_ge_atTop (16:ℕ)] with N hp hd hgap hsmall hlog hN
  let S := g N
  let x : ℝ := N
  have hx : 1≤x := by dsimp only [x];exact_mod_cast (show 1≤N by omega)
  have hx₀ : 0<x := zero_lt_one.trans_le hx
  obtain ⟨hlo,hhi,k,hk,hS⟩ := chen_richert_scale_bounds N (by omega) β hβ.le
  change 4*x^β≤(S:ℝ) at hlo
  change (S:ℝ)≤16*x^β at hhi
  change S=2^k at hS
  obtain ⟨hS₁,hD,hZ,hZY,_,hDlo,hDhi,hZlo,hZhi,hYlo,_,_,_⟩ := hp
  change 2≤dLvl S at hD
  change 2≤zCut S at hZ
  change zCut S<yCut S at hZY
  change 100≤S at hS₁
  have hS₀ : 0<(S:ℝ) := by exact_mod_cast (show 0<S by omega)
  have hSpos : 1≤(S:ℝ) := by exact_mod_cast (show 1≤S by omega)
  have hlarge : x^β≤(S:ℝ) := by linarith only [hlo,Real.rpow_nonneg hx₀.le β]
  have heven : Even S := by rw [hS];exact (even_two.pow_of_ne_zero hk.ne')
  have hcop (q : ℕ) (hq : q.Prime) (hq₂ : 2<q) : (q+2).Coprime S := by
    rw [hS];apply Nat.Coprime.pow_right
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr (fun hh=>by
      have h := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp ((Nat.dvd_add_iff_left (dvd_refl 2)).mpr hh)
      omega)).symm
  have hdR : (dLvl S:ℝ)≤x^ρ := by
    apply hDhi.trans ((Real.rpow_le_rpow hS₀.le hhi (by norm_num : (0:ℝ)≤81/200)).trans _)
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤16) (Real.rpow_nonneg hx₀.le _),←Real.rpow_mul hx₀.le]
    have h := mul_le_mul_of_nonneg_right hgap (Real.rpow_nonneg hx₀.le (β*(81/200)))
    change 16^(81/200:ℝ)*x^(β*(81/200))≤x^(ρ-β*(81/200))*x^(β*(81/200)) at h
    rwa [←Real.rpow_add hx₀,sub_add_cancel] at h
  have hzc : zCut S≤dLvl S := by
    exact Nat.cast_le.mp (hZhi.trans ((Real.rpow_le_rpow_of_exponent_le hSpos (by norm_num : (109/1000:ℝ)≤404/1000)).trans hDlo))
  have hzs : x^(β/10)≤(zCut S:ℝ) := by
    rw [show β/10=β*(1/10) by ring,Real.rpow_mul hx₀.le]
    exact (Real.rpow_le_rpow (Real.rpow_nonneg hx₀.le _) hlarge (by norm_num : (0:ℝ)≤1/10)).trans
      ((Real.rpow_le_rpow_of_exponent_le hSpos (by norm_num : (1/10:ℝ)≤106/1000)).trans hZlo.le)
  have h2 : 2≤x^(β/20) := hsmall
  have hzsq : x^(β/20)*x^(β/20)≤(zCut S:ℝ) := by
    rwa [←Real.rpow_add hx₀,show β/20+β/20=β/10 by ring]
  have hz4 : 4≤zCut S := by
    have hh := (mul_le_mul h2 h2 (by norm_num : (0:ℝ)≤2) (Real.rpow_nonneg hx₀.le _)).trans hzsq
    exact_mod_cast (show (4:ℝ)≤zCut S by linarith only [hh])
  have hzL : (Real.log x)^20≤((zCut S-1:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega),Nat.cast_one]
    rw [show (20:ℝ)=((20:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hlog
    change (Real.log x)^20≤x^(β/20) at hlog
    have hh := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hx₀.le (β/20))
    linarith only [hlog,hzsq,hh,h2]
  have hlogs : Real.log (S:ℝ)≤2*Real.log x := by
    have hx16 : (16:ℝ)≤x := by dsimp only [x];exact_mod_cast hN
    have h1 : x^β≤x := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx hβ₁
    have hh := hhi.trans (mul_le_mul hx16 h1 (Real.rpow_nonneg hx₀.le _) hx₀.le)
    have h := Real.log_le_log hS₀ hh
    rwa [Real.log_mul hx₀.ne' hx₀.ne',←two_mul] at h
  have hylarge : 4*x≤(S:ℝ)^a := by
    have hfour : (4:ℝ)≤4^a := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤4) ha
    have h1 : x≤x^(β*a) := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx hβK
    have hh := Real.rpow_le_rpow (mul_nonneg (by norm_num : (0:ℝ)≤4) (Real.rpow_nonneg hx₀.le _)) hlo (zero_le_one.trans ha)
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤4) (Real.rpow_nonneg hx₀.le _),←Real.rpow_mul hx₀.le] at hh
    exact (mul_le_mul hfour h1 hx₀.le (Real.rpow_nonneg (by norm_num) _)).trans hh
  have hM : ((3*N+2:ℕ):ℝ)≤4*x := by dsimp only [x];exact_mod_cast (show 3*N+2≤4*N by omega)
  have hlogM := Real.log_le_log (show 0<((3*N+2:ℕ):ℝ) by positivity) (hM.trans hylarge)
  rw [Real.log_rpow hS₀] at hlogM
  have hlogY := Real.log_le_log (Real.rpow_pos_of_pos hS₀ (7/20)) hYlo
  rw [Real.log_rpow hS₀] at hlogY
  have hK' : (3:ℝ)≤K := by exact_mod_cast hK
  have hm : Real.log ((3*N+2:ℕ):ℝ)≤((K:ℝ)+1-8/7)*Real.log (yCut S : ℝ) := by
    dsimp only [a] at hlogM
    linarith only [hlogM,mul_le_mul_of_nonneg_left hlogY (show 0≤(K:ℝ)+1-8/7 by linarith only [hK'])]
  exact ⟨heven,hcop,(show 0<dLvl S by omega),hdR,hz4,hzc,(show 2≤yCut S by omega),(show 1<S by omega),
    hlogs,hzL,(by rwa [show (4*β/5)/8=β/10 by ring]),fun r hr=>⟨(hd r hr).2.1,(hd r hr).2.2.2.1.le⟩,hm⟩

private theorem chen_richert_prime_mod6 (q : ℕ) (hq : q.Prime) (hq₄ : 4≤q) (hr : 4≤(q+2).minFac) :
    Nat.mod q 6=5 := by
  rw [natMod_library]
  have h3 : ¬3∣q := fun hd=>by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd;omega
  have h3' : ¬3∣q+2 := fun hd=>by have := Nat.minFac_le_of_dvd (by decide : 2≤3) hd;omega
  have he := Nat.mod_add_div q 6
  have hm := Nat.mod_lt q (by decide : 0<6)
  have ho := (hq.odd_of_ne_two (by omega)).not_two_dvd_nat
  by_contra hne
  interval_cases hv : q%6 <;> first | exact hne hv | exact h3 ⟨2*(q/6),by omega⟩ | exact h3' ⟨2*(q/6)+1,by omega⟩ | exact h3 ⟨2*(q/6)+1,by omega⟩ | exact ho ⟨3*(q/6),by omega⟩ | exact ho ⟨3*(q/6)+1,by omega⟩ | exact ho ⟨3*(q/6)+2,by omega⟩

private theorem chen_richert_prime_square_loss (N S H A K : ℕ) (β : ℝ) (P : Finset ℕ)
    (hN : 4≤N) (hH : H≤N) (hP : ∀p∈P,p≤A ∧ A-p∈Ico N (2*N))
    (he : Even S) (hcop : ∀q : ℕ,q.Prime → 2<q → (q+2).Coprime S)
    (hz : 4≤zCut S) (hzD : zCut S≤dLvl S) (hy : 2≤yCut S)
    (hsub : ∀r∈qPrimes S,1<dSub S r ∧ ySub S r≤dSub S r)
    (hcut : (N:ℝ)^(β/8)≤(zCut S:ℝ))
    (hm : Real.log ((3*N+2:ℕ):ℝ)≤((K:ℝ)+1-8/7)*Real.log (yCut S : ℝ)) :
    (∑p∈P,∑q∈Ioc (A-p) (A-p+H),(if q.Prime then Real.log (q:ℝ) else 0)*
      chenRichertOp S (fun d=>if d∣q+2 then 1 else 0)) ≤
      (∑p∈P,∑q∈chenMixedPartners N H A K p β,Real.log (q:ℝ))+
        ((3*N+2:ℕ):ℝ)/((zCut S-1:ℕ):ℝ)*(H:ℝ)*Real.log ((4*N:ℕ):ℝ) := by
  classical
  let M := 3*N+2
  let Z := zCut S
  let B := largeSquares M (Z-1)
  let E := (Icc 0 (3*N)).filter (fun q=>q+2∈B)
  let L := Real.log ((4*N:ℕ):ℝ)
  let good (q : ℕ) := q.Prime ∧ Nat.mod q 6=5 ∧ (q+2).primeFactorsList.length≤K ∧ (N:ℝ)^(β/8)≤((q+2).minFac:ℝ)
  have hE : E.card≤B.card := by
    apply card_le_card_of_injOn (fun q : ℕ=>q+2)
    · intro q hq;exact (mem_filter.mp hq).2
    · intro p _ q _ he;exact Nat.add_right_cancel he
  have hcard : (E.card:ℝ)≤(M:ℝ)/((Z-1:ℕ):ℝ) :=
    (Nat.cast_le.mpr (hE.trans (largeSquares_card M (Z-1) (by change 4≤Z at hz;omega)))).trans Nat.cast_div_le
  have hl : 0≤L := Real.log_natCast_nonneg _
  have hpt (p : ℕ) (hp : p∈P) (q : ℕ) (hq : q∈Ioc (A-p) (A-p+H)) :
      (if q.Prime then Real.log (q:ℝ) else 0)*chenRichertOp S (fun d=>if d∣q+2 then 1 else 0) ≤
        (if good q then Real.log (q:ℝ) else 0)+(if q∈E then L else 0) := by
    have hi := mem_Ioc.mp hq
    have hpN := mem_Ico.mp (hP p hp).2
    have hqN : q+2≤M := by dsimp only [M];omega
    have hq₄ : 4≤q := by omega
    have hlog := Real.log_natCast_nonneg q
    by_cases hpr : q.Prime
    · rw [if_pos hpr]
      have hu := chen_richert_pointwise (m:=q+2) he (by omega) hzD (by omega) hy hsub
      have hh : 0≤∑r∈qPrimes S,if r∣q+2 then rWeight S r else 0 :=
        sum_nonneg (fun r hr=>by split <;> first | exact (rWeight_bounds hy hr).1 | exact le_rfl)
      by_cases hc : (q+2).Coprime (primorialCut S Z)
      · rw [if_pos hc] at hu
        have hcop' := hcop q hpr (by omega)
        have hfac : (q+2).minFac∈(q+2).primeFactors := Nat.mem_primeFactors.mpr
          ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd _,by omega⟩
        have hmin := (chen_richert_all_factors (by omega : 0<q+2) hcop' hc hfac).1
        have hmin' := hcut.trans (Nat.cast_le.mpr hmin)
        have hmod := chen_richert_prime_mod6 q hpr hq₄ (hz.trans hmin)
        have hmax := (mul_le_mul_of_nonneg_left (hu.trans (sub_le_self _ hh)) hlog).trans_eq (mul_one _)
        by_cases hgood : good q
        · rw [if_pos hgood];apply hmax.trans
          split <;> linarith only [hl]
        · have hlen : K<(q+2).primeFactorsList.length := lt_of_not_ge (fun hk=>hgood ⟨hpr,hmod,hk,hmin'⟩)
          rw [if_neg hgood,zero_add]
          by_cases hbad : q+2∈B
          · have hmem : q∈E := mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,by omega⟩,hbad⟩
            rw [if_pos hmem]
            apply hmax.trans (Real.log_le_log (by exact_mod_cast hpr.pos) _)
            exact_mod_cast (show q≤4*N by omega)
          · have hsq := chen_richert_count_or_square (by omega : 2≤q+2) hqN hcop' hc (by omega) hbad
            have hmg := (Real.log_le_log (show 0<((q+2:ℕ):ℝ) by positivity) (Nat.cast_le.mpr hqN)).trans hm
            have hnon := mul_nonpos_of_nonneg_of_nonpos hlog (hu.trans (chen_richert_weight_nonpos (by omega) hy hcop' hc hsq hlen hmg))
            exact hnon.trans (by split <;> linarith only [hl])
      · rw [if_neg hc] at hu
        apply (mul_nonpos_of_nonneg_of_nonpos hlog hu).trans (add_nonneg _ _)
        · split <;> linarith only [hlog]
        · split <;> linarith only [hl]
    · rw [if_neg hpr,zero_mul,if_neg (show ¬good q from fun hh=>hpr hh.1),zero_add]
      split <;> linarith only [hl]
  have hsum := sum_le_sum (fun p hp=>sum_le_sum (fun q hq=>hpt p hp q hq))
  simp_rw [sum_add_distrib] at hsum
  have hbrow (p : ℕ) : (∑q∈Ioc (A-p) (A-p+H),if q∈E then L else 0)=
      ((E.filter (fun q=>q∈Ioc (A-p) (A-p+H))).card:ℝ)*L := by
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    have he : (Ioc (A-p) (A-p+H)).filter (fun q=>q∈E)=E.filter (fun q=>q∈Ioc (A-p) (A-p+H)) := by ext q;simp [and_comm]
    rw [he]
  simp_rw [hbrow,←sum_filter] at hsum
  rw [←sum_mul] at hsum
  have hc : (∑p∈P,((E.filter (fun q=>q∈Ioc (A-p) (A-p+H))).card:ℝ))≤(E.card:ℝ)*H := by
    exact_mod_cast chen_reflected_sparse_count A H P E (fun p hp=>(hP p hp).1)
  exact hsum.trans (add_le_add_right (mul_le_mul_of_nonneg_right
    (hc.trans (mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg H))) hl) _)

/-- Richert weights applied to actual reflected prime rows, with an independent
dyadic scale for the roughness and factor-count cutoffs. -/
theorem chen_richert_reflected_mass_of_mean (θ ρ β : ℝ) (K : ℕ) (h : ChenRichertReflectedMean θ ρ)
    (hβ : 0<β) (hβ₁ : β≤1)
    (hlevel : β*(81/200)<ρ) (hK : 3≤K) (hβK : 1≤β*((7*(K:ℝ)-1)/20)) :
    ChenReflectedPrimeRows θ (4*β/5) K := by
  classical
  apply chen_reflected_rows_of_weighted_lower
  obtain ⟨c,hc,hden⟩ := chen_richert_positive_density
  obtain ⟨C,hC,hmean⟩ := chen_reflected_two_level_prime_sieve θ ρ h
  have hS := chen_richert_scale_grows β hβ
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1
  refine ⟨c/2,C+12,by positivity,by positivity,?_⟩
  filter_upwards [chen_richert_parameters β ρ K hβ hβ₁ hlevel hK hβK,hS.eventually hden,hmean,
    hlog,eventually_ge_atTop (4:ℕ)] with N hpar hd hm hlog hN
  intro H A P hH hHN hP
  let S := chenRichertScale β N
  let Z := zCut S
  let L := Real.log (N:ℝ)
  let M := 3*N+2
  obtain ⟨he,hcop,hD,hD',hZ,hzD,hy,hS₁,hlogs,hZL,hcut,hsub,hscale⟩ := hpar
  have hL : 1≤L := hlog
  have hL₀ : 0<L := zero_lt_one.trans_le hL
  have hsL := Real.log_pos (show (1:ℝ)<S by exact_mod_cast hS₁)
  have hden' : (c/2)/L≤chenRichertOp S (fun d=>1/(d.totient:ℝ)) := by
    rw [chen_richert_op_model hD]
    apply le_trans _ (hd he)
    have hh := div_le_div_of_nonneg_left hc.le hsL hlogs
    convert hh using 1 <;> ring
  obtain ⟨hlo,hup,hi⟩ := chen_richert_op_data he hD hy
  have hdev := hm H (dLvl S) A P (chenRichertLow S) (qPrimes S) (chenRichertUpperSet S)
    (lowerRosserWeight (primorialCut S (zCut S)) (dLvl S)) (chenRichertUpperWeight S) hH hHN hD hD' hP hlo hup hi
  have hsieve := (abs_le.mp hdev).1
  have hpos := mul_le_mul_of_nonneg_left hden' (show 0≤(P.card:ℝ)*H by positivity)
  have hexc := chen_richert_prime_square_loss N S H A K (4*β/5) P hN hHN hP he hcop hZ hzD hy hsub hcut hscale
  have hl4 : Real.log ((4*N:ℕ):ℝ)≤3*L := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by exact_mod_cast (show N≠0 by omega))]
    have hh : Real.log 4≤L := Real.log_le_log (by norm_num) (Nat.cast_le (α:=ℝ).mpr hN)
    linarith only [hh,hL]
  have hM : (M:ℝ)≤4*N := by exact_mod_cast (show M≤4*N by dsimp only [M];omega)
  have hsmall : (M:ℝ)/((Z-1:ℕ):ℝ)*(H:ℝ)*Real.log ((4*N:ℕ):ℝ)≤12*(N:ℝ)*H/L^18 := by
    have hq := div_le_div₀ (show 0≤4*(N:ℝ) by positivity) hM (pow_pos hL₀ 20) hZL
    have hh := mul_le_mul (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg H)) hl4 (Real.log_natCast_nonneg _) (by positivity)
    apply hh.trans
    apply (le_div_iff₀ (pow_pos hL₀ 18)).mpr
    field_simp [hL₀.ne']
    nlinarith only [mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (α:=ℝ) H)]
  let V := ∑p∈P,∑q∈Ioc (A-p) (A-p+H),(if q.Prime then Real.log (q:ℝ) else 0)*
    chenRichertOp S (fun d=>if d∣q+2 then 1 else 0)
  let U := ∑p∈P,∑q∈chenMixedPartners N H A K p (4*β/5),Real.log (q:ℝ)
  change -(C*(N:ℝ)*H/L^18)≤V-(P.card:ℝ)*H*chenRichertOp S (fun d=>1/(d.totient:ℝ)) at hsieve
  change V≤U+(M:ℝ)/((Z-1:ℕ):ℝ)*(H:ℝ)*Real.log ((4*N:ℕ):ℝ) at hexc
  change (P.card:ℝ)*H*(c/2)/L≤U+(C+12)*(N:ℝ)*H/L^18
  rw [mul_div_assoc ((P.card:ℝ)*H) (c/2)]
  apply hpos.trans
  rw [add_mul,add_mul,add_div]
  linarith only [hsieve,hexc,hsmall]

theorem chen_richert_reflected_mass (h : ChenShortPrimeIntegralBound) (θ ρ β : ℝ) (K : ℕ)
    (hθ : 5/8≤θ) (hρ : 2*ρ+(1-θ)/3+1/16≤θ) (hβ : 0<β) (hβ₁ : β≤1)
    (hlevel : β*(81/200)<ρ) (hK : 3≤K) (hβK : 1≤β*((7*(K:ℝ)-1)/20)) :
    ChenReflectedPrimeRows θ (4*β/5) K :=
  chen_richert_reflected_mass_of_mean θ ρ β K (chen_reflected_short_prime_mean_at_level h θ ρ hθ hρ)
    hβ hβ₁ hlevel hK hβK

theorem chen_richert_four_reflected_ranges (h : ChenShortPrimeIntegralBound) :
    ChenReflectedPrimeRows (5/8) (2/5) 6 ∧
    ChenReflectedPrimeRows (21/32) (8/17) 5 ∧
    ChenReflectedPrimeRows (3/4) (16/27) 4 ∧
    ChenReflectedPrimeRows (181/200) (4/5) 3 := by
  refine ⟨?_,?_,?_,?_⟩
  · convert chen_richert_reflected_mass h (5/8) (21/100) (1/2) 6 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 1 <;> norm_num
  · convert chen_richert_reflected_mass h (21/32) (239/1000) (10/17) 5 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 1 <;> norm_num
  · convert chen_richert_reflected_mass h (3/4) (301/1000) (20/27) 4 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 1 <;> norm_num
  · convert chen_richert_reflected_mass h (181/200) (4051/10000) 1 3 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 1 <;> norm_num


private theorem chen_richert_density_of_rows (θ β : ℝ) (K : ℕ)
    (hθ : 1/2≤θ) (hθ' : θ≤1) (hβ : 1/4≤β) (h : ChenReflectedPrimeRows θ β K) :
    ChenMixedTargetDensity θ β K :=
  chen_mixed_target_density_of_count θ β K hθ hβ
    (chen_mixed_window_pairs_of_reflected θ β K (by linarith) hθ' h)

/-- A positive proportion of distinct targets in each window are sums of a
genuine Chen prime and a prime whose two-shift has at most K prime factors. -/
theorem chen_richert_prime_target_densities :
    ChenMixedTargetDensity (5/8) (2/5) 6 ∧
    ChenMixedTargetDensity (21/32) (8/17) 5 ∧
    ChenMixedTargetDensity (3/4) (16/27) 4 ∧
    ChenMixedTargetDensity (181/200) (4/5) 3 := by
  obtain ⟨h₆,h₅,h₄,h₃⟩ := chen_richert_four_reflected_ranges chen_short_prime_integral_bound
  exact ⟨chen_richert_density_of_rows _ _ _ (by norm_num) (by norm_num) (by norm_num) h₆,
    chen_richert_density_of_rows _ _ _ (by norm_num) (by norm_num) (by norm_num) h₅,
    chen_richert_density_of_rows _ _ _ (by norm_num) (by norm_num) (by norm_num) h₄,
    chen_richert_density_of_rows _ _ _ (by norm_num) (by norm_num) (by norm_num) h₃⟩

/-- A restricted form of Koukoulopoulos, Primes in short arithmetic progressions,
Theorem 1.2, with A=18 and epsilon=1/100. In its notation alpha(t) is at most
1/6 for 1/2 <= t <= 1. Here (2 * 4/25) + 1/6 + 1/100 = 149/300. -/
def ChenSquarePrimeIntegralBound : Prop :=
  ∃ C : ℝ,0<C ∧ ∀ᶠ N : ℕ in atTop,∀ H Q : ℕ,(N:ℝ)^(1/2:ℝ)≤H → H≤N →
    0<Q → (Q:ℝ)≤(N:ℝ)^(4/25:ℝ) →
    (∫y in (N:ℝ)..2*(N:ℝ),∑q∈Icc 1 Q,ShortAP.err q H y)≤C*(N:ℝ)*H/(Real.log N)^18

/-- Each square-root target window has a positive proportion of distinct
Chen-prime plus prime sums, with at most eight prime factors in the second
shift, assuming exactly the indicated lower branch of the prime AP estimate. -/
theorem chen_richert_square_root_eight (h : ChenSquarePrimeIntegralBound) :
    ChenMixedTargetDensity (1/2) (3/10) 8 := by
  obtain ⟨C,hC,hint⟩ := h
  have hmean : ChenRichertReflectedMean (1/2) (4/25) := by
    refine ⟨C,hC,?_⟩
    filter_upwards [hint] with N hn
    intro H Q A P hH hHN hQ hQN hP
    exact (chen_reflected_short_prime_mean_of_integral N H Q A P hP).trans (hn H Q hH hHN hQ hQN)
  apply chen_richert_density_of_rows _ _ _ (by norm_num) (by norm_num) (by norm_num)
  convert chen_richert_reflected_mass_of_mean (1/2) (4/25) (3/8) 8 hmean (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 1 <;> norm_num

end
end Conjectures.Goldbach.ChenWindow
