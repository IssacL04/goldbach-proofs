import Conjectures.Goldbach.ChenCoprimeShiftProducts
import Batteries.Tactic.OpenPrivate

/- The finite divisor expansion is from mistydew's ChenCoprimeShiftProducts.
Keeping the actual pre-sieve depth preserves cancellation on square-root intervals. -/
namespace ChenMainSieve.DensityEstimates
open Filter Finset
open private modelLevel modelNorm model_level_bounds
  fourierOn log_power_eventually
  paperPreSieve betaWidth
  betaDepth middleSum middleMean
  presieved_middle_finite global_cramer_bounds
  norm_positive from Conjectures.Goldbach.ChenCoprimeShiftProducts

theorem chen_presieved_middle_short_fourier {a : ℝ} (ha : 0<a) (ha' : a≤1/40200) :
    ∀ᶠ N : ℕ in atTop,∀ k : ℕ,a*k≤1/10 → ∀ t₁ t₂ : Bool,∀ shift l u H : ℕ,u≤N → u-l≤2*H → (N:ℝ)^(1/2:ℝ)≤H → ∀ θ : ℝ,
    let Y := modelLevel (a^4) N
    let Z := modelLevel a N
    let F := fun n : ℕ => ((paperPreSieve N a t₁ n*paperPreSieve N a t₂ (n+2)*
      (middleSum Y Z k shift n-middleMean Y Z k):ℝ):ℂ)
    ‖fourierOn (Ioc l u) F θ‖≤2*(H:ℝ)*(N:ℝ)^(-a^4/2) := by
  classical
  obtain ⟨C,hC,hmodel⟩ := global_cramer_bounds
  have hCp := zero_lt_one.trans_le hC
  have ha₁ : a≤1 := by linarith
  have hγ : 0<a^4 := by positivity
  have hγ' : a^4≤1/10 := (pow_le_pow_left₀ ha.le ha' 4).trans (by norm_num)
  let γ := a^4
  have he₁ : (9/25:ℝ)<1/2-γ/2 := by dsimp only [γ];linarith only [hγ']
  have he₂ : -γ < -γ/2 := by dsimp only [γ];linarith only [hγ]
  filter_upwards [(model_level_bounds hγ).1.eventually_ge_atTop 6,(model_level_bounds hγ).2,(model_level_bounds ha).2,
    log_power_eventually (72*C^2) 2 (by positivity) he₁,log_power_eventually (108*C^2) 6 (by positivity) he₂,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1,
    eventually_ge_atTop (8:ℕ)] with N hY hY' hZ hs₁ hs₂ hL hN
  intro k hk t₁ t₂ shift l u H hu hlen hroot θ Y Z F
  let A := ⌊Real.exp (betaDepth N a)⌋₊
  let D := (max 1 Z)^k
  let X := (N:ℝ)^(1/10:ℝ)
  let L := Real.log (N:ℝ)
  let M := modelNorm Y
  have hN₁ : (1:ℝ)≤N := by exact_mod_cast (by omega : 1≤N)
  have hNp := zero_lt_one.trans_le hN₁
  change 1≤L at hL
  have hL₀ := zero_le_one.trans hL
  have hx : 1≤X := Real.one_le_rpow hN₁ (by norm_num)
  have hx₀ := zero_le_one.trans hx
  have hxN : X≤N := by simpa [X] using Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num : (1/10:ℝ)≤1)
  have hY₁ : Y≤N := by
    have hpow : (N:ℝ)^(a^4)≤(N:ℝ) := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN₁ (hγ'.trans (by norm_num : (1/10:ℝ)≤1))
    exact_mod_cast (hY'.2.trans hpow : (Y:ℝ)≤(N:ℝ))
  have hM₀ : 0≤M := (norm_positive _).le
  have hM := (hmodel Y (by omega)).2.trans (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by exact_mod_cast (by omega : 0<Y) : (0:ℝ)<Y) (by exact_mod_cast hY₁ : (Y:ℝ)≤(N:ℝ))) hCp.le)
  have hA : (A:ℝ)≤(N:ℝ)^(1/100:ℝ) := by
    apply (Nat.floor_le (Real.exp_pos _).le).trans
    dsimp only [betaDepth,X]; rw [mul_comm (a^3/100),←Real.rpow_def_of_pos hNp]
    apply Real.rpow_le_rpow_of_exponent_le hN₁
    linarith only [pow_le_one₀ ha.le ha₁ (n:=3)]
  have hmax : (max 1 Z:ℕ)≤((N:ℝ)^a) := by
    rw [Nat.cast_max,Nat.cast_one]; exact max_le (Real.one_le_rpow hN₁ ha.le) hZ.2
  have hD : (D:ℝ)≤X := by
    dsimp only [D]; rw [Nat.cast_pow]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hmax k).trans
      (by rw [←Real.rpow_mul_natCast hNp.le]; exact Real.rpow_le_rpow_of_exponent_le hN₁ hk)
  have hD₀ : 0<D := pow_pos (zero_lt_one.trans_le (le_max_left ..)) k
  have hAN := hA.trans ((Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num : (1/100:ℝ)≤1/10)).trans hxN)
  have hDN := hD.trans hxN
  have hsz : 202*betaWidth N a≤betaDepth N a := by
    have hh := mul_le_mul_of_nonneg_right ha' (pow_nonneg ha.le 3)
    dsimp only [betaWidth,betaDepth]; rw [←mul_assoc]; apply mul_le_mul_of_nonneg_right _ hL₀
    nlinarith only [hh,pow_nonneg ha.le 3]
  have hf := presieved_middle_finite (by omega : 1<N) ha hsz (by omega) t₁ t₂ k shift l u θ
  change ‖fourierOn (Ioc l u) F θ‖≤M^2*(2*((6*A*A*D:ℕ):ℝ)^2*((A:ℝ)^2*D)+
    ((u-l:ℕ):ℝ)*(1+Real.log (A+A+1:ℝ))^3*(1+Real.log D)/(Y+1:ℕ)) at hf
  let U := (N:ℝ)^(3/25:ℝ)
  have hscale : (A:ℝ)^2*D≤U := by
    have h := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hA 2) hD (Nat.cast_nonneg _) (by positivity)
    apply h.trans_eq
    dsimp only [X,U]
    rw [←Real.rpow_mul_natCast hNp.le,←Real.rpow_add hNp]
    norm_num
  have hH : ((6*A*A*D:ℕ):ℝ)≤6*U := by push_cast;nlinarith only [hscale]
  have hH' := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hH 2) hscale
    (by positivity : 0≤(A:ℝ)^2*D) (sq_nonneg _)
  have hcube : U^3=(N:ℝ)^(9/25:ℝ) := by dsimp only [U];rw [←Real.rpow_mul_natCast hNp.le];norm_num
  have hfirst : 2*((6*A*A*D:ℕ):ℝ)^2*((A:ℝ)^2*D)≤72*(N:ℝ)^(9/25:ℝ) := by
    rw [←hcube];nlinarith only [hH']
  have haN' : (A:ℝ)+A+1≤(N:ℝ)^2 := by nlinarith only [hAN,show (8:ℝ)≤N by exact_mod_cast hN,sq_nonneg ((N:ℝ)-2)]
  have haL := Real.log_le_log (by positivity : (0:ℝ)<A+A+1) haN'
  rw [Real.log_pow] at haL
  have hl₁ : 1+Real.log (A+A+1:ℝ)≤3*L := by
    have h' : Real.log ((A:ℝ)+A+1)≤2*L := by simpa only [Nat.cast_ofNat,L] using haL
    linarith only [hL,h']
  have hl₂ : 1+Real.log D≤2*L := by
    have hh := Real.log_le_log (by exact_mod_cast hD₀ : (0:ℝ)<D) hDN; dsimp only [L] at *; linarith
  have hpos : 0≤1+Real.log (A+A+1:ℝ) := by
    have h := Real.log_nonneg (show (1:ℝ)≤A+A+1 by linarith [Nat.cast_nonneg (α:=ℝ) A])
    linarith only [h]
  have hnum := mul_le_mul (pow_le_pow_left₀ hpos hl₁ 3) hl₂
    (by linarith [Real.log_natCast_nonneg D]) (pow_nonneg (by positivity) 3)
  have hP : (N:ℝ)^(a^4)≤((Y+1:ℕ):ℝ) := by
    have he : Y+1=⌈(N:ℝ)^(a^4)⌉₊ := Nat.sub_add_cancel (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hNp _))
    rw [he]; exact Nat.le_ceil _
  have hF₁ := mul_le_mul (pow_le_pow_left₀ hM₀ hM 2) hfirst (by positivity) (sq_nonneg _)
  have h₁ : M^2*(2*((6*A*A*D:ℕ):ℝ)^2*((A:ℝ)^2*D))≤(H:ℝ)*(N:ℝ)^(-γ/2) := by
    apply hF₁.trans
    calc (C*L)^2*(72*(N:ℝ)^(9/25:ℝ)) = 72*C^2*L^2*(N:ℝ)^(9/25:ℝ) := by ring
         _ ≤ (N:ℝ)^(1/2-γ/2) := hs₁
         _ = (N:ℝ)^(1/2:ℝ)*(N:ℝ)^(-γ/2) := by rw [←Real.rpow_add hNp];congr 1;ring
         _ ≤ _ := mul_le_mul_of_nonneg_right hroot (Real.rpow_nonneg hNp.le _)
  have hw : ((u-l:ℕ):ℝ)≤2*(H:ℝ) := by exact_mod_cast hlen
  have hlog : 0≤(1+Real.log (A+A+1:ℝ))^3*(1+Real.log D) :=
    mul_nonneg (pow_nonneg hpos _) (by linarith only [Real.log_natCast_nonneg D])
  have hprod := mul_le_mul hw hnum hlog (by positivity)
  have hfrac := div_le_div₀ (by positivity : 0≤(2*(H:ℝ))*((3*L)^3*(2*L))) hprod (Real.rpow_pos_of_pos hNp _) hP
  have hF₂ := mul_le_mul (pow_le_pow_left₀ hM₀ hM 2) hfrac (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog) (Nat.cast_nonneg _)) (sq_nonneg _)
  have h₂ : M^2*(((u-l:ℕ):ℝ)*(1+Real.log (A+A+1:ℝ))^3*(1+Real.log D)/(Y+1:ℕ))≤(H:ℝ)*(N:ℝ)^(-γ/2) := by
    rw [mul_assoc ((u-l:ℕ):ℝ) _ _]
    apply hF₂.trans
    calc (C*L)^2*((2*(H:ℝ))*((3*L)^3*(2*L))/(N:ℝ)^γ) = (H:ℝ)*(108*C^2*L^6*(N:ℝ)^(-γ)) := by
           rw [Real.rpow_neg hNp.le];ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hs₂ (Nat.cast_nonneg _)
  apply hf.trans
  rw [mul_add]
  change _≤2*(H:ℝ)*(N:ℝ)^(-γ/2)
  linarith only [h₁,h₂]

open Finset in
/-- Chebyshev with all factors of the target window length retained. -/
theorem chen_middle_large_values (N H : ℕ) (hN : 0<N) (hH : 0<H) (hHN : H≤2*N)
    (γ : ℝ) (S : Finset ℕ) (v : ℕ→ℂ)
    (he : (∑m∈S,‖v m‖^2)≤((N/H+1:ℕ):ℝ)^2*(H:ℝ)*(2*(H:ℝ)*(N:ℝ)^(-γ/2))^2*((N:ℝ)^(γ/200))^2) :
    (((S.filter (fun m=>(N:ℝ)^(1-γ/100)≤‖v m‖)).card):ℝ)≤36*(H:ℝ)*(N:ℝ)^(-97*γ/100) := by
  classical
  let E := S.filter (fun m=>(N:ℝ)^(1-γ/100)≤‖v m‖)
  let B := (N:ℝ)^(1-γ/100)
  have hx : 0<(N:ℝ) := by exact_mod_cast hN
  have hB : 0<B := Real.rpow_pos_of_pos hx _
  have hm : (E.card:ℝ)*B^2≤∑m∈S,‖v m‖^2 := by
    calc _ = ∑_m∈E,B^2 := by simp
         _ ≤ ∑m∈E,‖v m‖^2 := sum_le_sum (fun m hm=>pow_le_pow_left₀ hB.le (mem_filter.mp hm).2 2)
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _=>sq_nonneg _)
  have hblock : ((N/H+1:ℕ):ℝ)*(H:ℝ)≤3*(N:ℝ) := by
    exact_mod_cast (show (N/H+1)*H≤3*N by rw [Nat.add_mul,one_mul];have := Nat.div_mul_le_self N H;omega)
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hB)
  apply (hm.trans he).trans
  calc ((N/H+1:ℕ):ℝ)^2*(H:ℝ)*(2*(H:ℝ)*(N:ℝ)^(-γ/2))^2*((N:ℝ)^(γ/200))^2 =
       (((N/H+1:ℕ):ℝ)*(H:ℝ))^2*(4*(H:ℝ)*((N:ℝ)^(-γ/2))^2*((N:ℝ)^(γ/200))^2) := by ring
       _ ≤ (3*(N:ℝ))^2*(4*(H:ℝ)*((N:ℝ)^(-γ/2))^2*((N:ℝ)^(γ/200))^2) :=
         mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hblock 2) (by positivity)
       _ = (36*(H:ℝ))*((N:ℝ)^2*(((N:ℝ)^(-γ/2))^2*((N:ℝ)^(γ/200))^2)) := by ring
       _ = (36*(H:ℝ))*((N:ℝ)^(-97*γ/100)*B^2) := by
         congr 1
         dsimp only [B]
         rw [←Real.rpow_mul_natCast hx.le,←Real.rpow_mul_natCast hx.le,←Real.rpow_mul_natCast hx.le,
           ←Real.rpow_natCast (N:ℝ) 2,←Real.rpow_add hx,←Real.rpow_add hx,←Real.rpow_add hx]
         congr 1
         push_cast
         ring
       _ = _ := by ring


/- Local Parseval on closed target windows. -/
open private absolute_box_error bandMask boxConv boxConv_add_left boxConv_mono_left boxConv_on_overlap boxConv_scale boxTargets cramer cramer_band_product cramer_bounds fourierOn frozen_gap_tests frozen_test_subpower gapSlot inWindow midPrimes midScale middleMean middleSum middle_normalization middle_point_bounds middle_unrestricted_mean mixedPair modelLevel modelNorm model_level_bounds norm_positive normalizedChen pairModel paperPreSieve paperSeries paperSeries_floor presieve_model_sandwich sampled_fourier_energy signalGapPair singularConstant_pos stopLoss upperPair windowProduct window_product_fourier window_product_real from Conjectures.Goldbach.ChenCoprimeShiftProducts

open Finset Conjectures.Goldbach.AnalyticLargeSieve_aux
open Conjectures.Goldbach.FiniteMajorPhaseReducedParseval_aux in
private theorem local_full_convolution_energy (N : ℕ) (T : Finset ℕ) (f g : ℕ→ℂ) {U : ℝ}
    (hf : ∀θ, ‖fourierOn (Ioc (N/2) N) f θ‖≤U) :
    (∑m∈T,‖windowProduct N f g m‖^2)≤U^2*∑n∈Ioc (N/2) N,‖g n‖^2 := by
  classical
  let M:=2*N+1
  let I:=Ioc (N/2) N
  let R:=range M
  let c:=windowProduct N f g
  have hM : (0:ℝ)<M := by dsimp only [M]; positivity
  have he (j : ℕ) : (∑m∈R,c m*ph M j m)=fourierOn I f ((j:ℝ)/M)*fourierOn I g ((j:ℝ)/M) := by
    rw [←window_product_fourier]; apply sum_congr rfl; intro m _
    congr 1; unfold ph Ex; rw [show (j:ℝ)/M*m=(j:ℝ)*m/M by ring]
  have hp:=parseval_range M c
  change (∑j∈R,‖∑m∈R,c m*ph M j m‖^2)=(M:ℝ)*∑m∈R,‖c m‖^2 at hp
  simp_rw [he,norm_mul,mul_pow] at hp
  have hzero (m : ℕ) (hm:m∉R) : c m=0 := by
    have hx : 2*N < m := by simp only [R,M,mem_range,not_lt] at hm; omega
    unfold c windowProduct; apply sum_eq_zero; intro p hp; apply sum_eq_zero; intro q hq
    have := (mem_Ioc.mp hp).2; have := (mem_Ioc.mp hq).2
    exact ite_eq_right (by omega)
  have ht : (∑m∈T,‖c m‖^2)≤∑m∈R,‖c m‖^2 := by
    calc _ = ∑m∈T∩R,‖c m‖^2 := by
              symm; apply sum_subset inter_subset_left; intro m hm hnot
              rw [hzero m (fun hx=>hnot (mem_inter.mpr ⟨hm,hx⟩))]; simp
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _=>sq_nonneg _)
  apply ht.trans; apply le_of_mul_le_mul_left (a:=(M:ℝ)) _ hM
  rw [←hp]
  calc _ ≤ ∑j∈R,U^2*‖fourierOn I g ((j:ℝ)/M)‖^2 := sum_le_sum (fun j _=>mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hf _) 2) (sq_nonneg _))
       _ = _ := by rw [←mul_sum,show (∑j∈R,‖fourierOn I g ((j:ℝ)/M)‖^2)=(M:ℝ)*∑n∈I,‖g n‖^2 from sampled_fourier_energy (by dsimp only [M]; omega : N<M) g]; ring

/-- A uniform, short-segment Fourier estimate on one input controls the
convolution energy on every target interval, with a single block loss in L². -/
theorem local_window_product_energy_l2 (N s H : ℕ) (hH:0<H) (f g : ℕ→ℂ) {U : ℝ}
    (hf : ∀l u : ℕ,N/2≤l → l≤u → u≤N → u-l≤2*H → ∀ θ : ℝ, ‖fourierOn (Ioc l u) f θ‖≤U) :
    (∑m∈Icc s (s+H),‖windowProduct N f g m‖^2)≤
      ((N/H+1:ℕ):ℝ)*U^2*∑q∈Ioc (N/2) N,‖g q‖^2 := by
  classical
  let I:=Ioc (N/2) N
  let T:=Icc s (s+H)
  let K:=range (N/H+1)
  let l (k:ℕ):=min N (max (N/2) (s-(k*H+H)))
  let u (k:ℕ):=max (l k) (min N (s+H-k*H))
  let F (k p:ℕ):ℂ:=if p∈Ioc (l k) (u k) then f p else 0
  let G (k q:ℕ):ℂ:=if q/H=k then g q else 0
  let C (k m:ℕ):=windowProduct N (F k) (G k) m
  have hl (k:ℕ): N/2≤l k := le_min (Nat.div_le_self ..) (le_max_left ..)
  have hu (k:ℕ): u k≤N := max_le (min_le_left ..) (min_le_left ..)
  have hlen (k:ℕ) : u k-l k≤2*H := by
    dsimp only [u,l]; omega
  have hfour (k:ℕ) (θ:ℝ) : fourierOn I (F k) θ=fourierOn (Ioc (l k) (u k)) f θ := by
    unfold fourierOn; dsimp only [F]; simp only [ite_mul,zero_mul,←sum_filter]
    have hset : I.filter (fun p=>p∈Ioc (l k) (u k))=Ioc (l k) (u k) := by
      ext p; simp only [mem_filter,and_iff_right_iff_imp]; intro hp
      exact mem_Ioc.mpr ⟨(hl k).trans_lt (mem_Ioc.mp hp).1,(mem_Ioc.mp hp).2.trans (hu k)⟩
    rw [hset]
  have hqK (q:ℕ) (hq:q∈I) : q/H∈K := mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Ioc.mp hq).2))
  have hsupp (p q m:ℕ) (hp:p∈I) (hm:m∈T) (he:p+q=m) : p∈Ioc (l (q/H)) (u (q/H)) := by
    obtain ⟨hp₁,hp₂⟩:=mem_Ioc.mp hp; obtain ⟨hm₁,hm₂⟩:=mem_Icc.mp hm
    have hqlo := Nat.div_mul_le_self q H
    have hqhi := Nat.lt_mul_div_succ q hH
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm H] at hqhi
    apply mem_Ioc.mpr; dsimp only [l,u]; omega
  have hsplit (m:ℕ) (hm:m∈T): windowProduct N f g m=∑k∈K,C k m := by
    dsimp only [C,windowProduct]
    rw [sum_comm (s:=K)]; apply sum_congr rfl; intro p hp
    rw [sum_comm (s:=K)]; apply sum_congr rfl; intro q hq
    rw [sum_eq_single_of_mem (q/H) (hqK q hq) (fun k _ hne=>by simp [G,Ne.symm hne])]
    by_cases he:p+q=m
    · simp only [ite_eq_left he,F,G,ite_eq_left (hsupp p q m hp hm he),ite_eq_left rfl]
    · simp [he]
  have hrow (k:ℕ) : (∑m∈T,‖C k m‖^2)≤U^2*∑q∈I,‖G k q‖^2 :=
    local_full_convolution_energy N T (F k) (G k) (fun θ=>by rw [hfour k θ]; exact hf _ _ (hl k) (le_max_left ..) (hu k) (hlen k) θ)
  have hsumG : (∑k∈K,∑q∈I,‖G k q‖^2)=∑q∈I,‖g q‖^2 := by
    rw [sum_comm]; apply sum_congr rfl; intro q hq
    rw [sum_eq_single_of_mem (q/H) (hqK q hq) (fun k _ hne=>by simp [G,Ne.symm hne])]; simp [G]
  have hcombined := sum_le_sum (s:=K) (fun k _=>hrow k)
  rw [←mul_sum,hsumG] at hcombined
  calc _ ≤ ∑m∈T,(K.card:ℝ)*∑k∈K,‖C k m‖^2 := by
          apply sum_le_sum; intro m hm; rw [hsplit m hm]
          exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans sq_sum_le_card_mul_sum_sq
       _ = (K.card:ℝ)*∑k∈K,∑m∈T,‖C k m‖^2 := by rw [←mul_sum,sum_comm]
       _ ≤ (K.card:ℝ)*(U^2*∑q∈I,‖g q‖^2) := mul_le_mul_of_nonneg_left hcombined (Nat.cast_nonneg _)
       _ = _ := by simp only [K,card_range,I]; ring

theorem local_window_product_energy (N s H : ℕ) (hH:0<H) (f g : ℕ→ℂ) {U V : ℝ}
    (hf : ∀l u : ℕ,N/2≤l → l≤u → u≤N → u-l≤2*H → ∀θ : ℝ, ‖fourierOn (Ioc l u) f θ‖≤U)
    (hg : ∀q∈Ioc (N/2) N, ‖g q‖≤V) :
    (∑m∈Icc s (s+H),‖windowProduct N f g m‖^2)≤
      ((N/H+1:ℕ):ℝ)^2*H*U^2*V^2 := by
  have hrow:=local_window_product_energy_l2 N s H hH f g hf
  have hN : N≤(N/H+1)*H := (Nat.lt_mul_div_succ N hH).le.trans_eq (Nat.mul_comm ..)
  have hq : (∑q∈Ioc (N/2) N,‖g q‖^2)≤(((N/H+1:ℕ):ℝ)*H)*V^2 := calc
    _ ≤ ∑q∈Ioc (N/2) N,V^2 := sum_le_sum (fun q hq=>pow_le_pow_left₀ (norm_nonneg _) (hg q hq) 2)
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul,Nat.card_Ioc]; gcongr; exact_mod_cast (Nat.sub_le N (N/2)).trans hN
  apply hrow.trans
  calc _ ≤ ((N/H+1:ℕ):ℝ)*U^2*((((N/H+1:ℕ):ℝ)*H)*V^2) := mul_le_mul_of_nonneg_left hq (by positivity)
       _ = _ := by ring



open Finset Filter in
/-- Both orientations of the middle Bonferroni sieve now have a local
power-saving exceptional count for every square-root target interval. -/
theorem chen_middle_frozen_short_exceptions {a : ℝ} (ha : 0<a) (ha' : a≤1/40200) (c : ℝ) :
    ∀ᶠ N : ℕ in atTop,∀ k : ℕ,a*k≤1/10 → ∀ t₁ t₂ : Bool,∀ shift : ℕ,∀ h : ℕ→ℝ,
    let Y := modelLevel (a^4) N
    let Z := modelLevel a N
    (∀n,inWindow N n → |h n|≤ max |normalizedChen N n| |c*cramer (Y+1) n*cramer (Y+1) (n+2)|) →
    ∀ s H : ℕ,(N:ℝ)^(1/2:ℝ)≤H → H≤2*N → ∃ E⊆Icc s (s+H),
      (E.card:ℝ)≤36*(H:ℝ)*(N:ℝ)^(-97*a^4/100) ∧ ∀ m∈Icc s (s+H),m∈boxTargets N →
      Nat.mod m 6=4 → m∉E →
      |boxConv N (fun n=>paperPreSieve N a t₁ n*paperPreSieve N a t₂ (n+2)*
        (middleSum Y Z k shift n-middleMean Y Z k)) h m|≤(N:ℝ)^(-a^4/100)*(m:ℝ)*(paperSeries m+1) := by
  classical
  let γ := a^4
  have hγ : 0<γ := pow_pos ha 4
  have hγ' : γ≤1 := pow_le_one₀ ha.le (by linarith)
  filter_upwards [chen_presieved_middle_short_fourier ha ha',frozen_test_subpower hγ hγ' (show 0<γ/200 by positivity) c,
    eventually_ge_atTop (2:ℕ)] with N hf hheight hN
  intro k hk t₁ t₂ shift h Y Z hh s H hroot hHN
  let F := fun n : ℕ=>((paperPreSieve N a t₁ n*paperPreSieve N a t₂ (n+2)*
    (middleSum Y Z k shift n-middleMean Y Z k):ℝ):ℂ)
  let G := fun n : ℕ=>(h n:ℂ)
  let v := windowProduct N F G
  let E := (Icc s (s+H)).filter (fun m=>(N:ℝ)^(1-γ/100)≤‖v m‖)
  have hx : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hH : 0<H := by exact_mod_cast (Real.rpow_pos_of_pos hx (1/2:ℝ)).trans_le hroot
  have henergy := local_window_product_energy N s H hH F G
    (U:=2*(H:ℝ)*(N:ℝ)^(-γ/2)) (V:=(N:ℝ)^(γ/200))
    (fun l u _ _ hu hl θ=>hf k hk t₁ t₂ shift l u H hu hl hroot θ)
    (fun n hn=>by
      obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hn
      have hi : inWindow N n := by unfold inWindow;omega
      simpa only [G,Complex.norm_real,Real.norm_eq_abs] using (hh n hi).trans (hheight n hi))
  refine ⟨E,filter_subset ..,chen_middle_large_values N H (by omega) hH hHN γ _ v henergy,?_⟩
  intro m hm hbox hmod hout
  have hv : ‖v m‖≤(N:ℝ)^(1-γ/100) := (lt_of_not_ge (fun he=>hout (mem_filter.mpr ⟨hm,he⟩))).le
  have hNle : (N:ℝ)≤ m := by
    obtain ⟨hl,_⟩ := mem_Icc.mp hbox
    change (5*N+3)/4≤ m at hl
    exact_mod_cast (show N≤ m by omega)
  have hseries : 1≤paperSeries m+1 := by linarith only [singularConstant_pos.le.trans (paperSeries_floor hmod)]
  have hreal := window_product_real N m F h
  change boxConv N (fun n=>(F n).re) h m=(v m).re at hreal
  change |boxConv N (fun n=>(F n).re) h m|≤(N:ℝ)^(-γ/100)*(m:ℝ)*(paperSeries m+1)
  rw [hreal]
  apply (Complex.abs_re_le_norm _).trans (hv.trans ?_)
  rw [show 1-γ/100=-γ/100+1 by ring,Real.rpow_add hx,Real.rpow_one]
  have h₁ := mul_le_mul_of_nonneg_left hNle (Real.rpow_nonneg hx.le (-γ/100))
  exact h₁.trans (le_mul_of_one_le_right (mul_nonneg (Real.rpow_nonneg hx.le _) (Nat.cast_nonneg _)) hseries)

open Filter Finset in
theorem chen_mixed_pair_short_comparison :
    ∃ C : ℝ,∃ J : ℕ,0 < C ∧ ∀ a : ℝ,0 < a → a ≤ 1/40200 → ∀ᶠ N : ℕ in atTop,
    ∀ K : ℕ,a*(2*K+1:ℕ) ≤ 1/10 → ∀ sw : Bool,∀ h : ℕ → ℝ,
    (∀ n,inWindow N n → 0 ≤ h n ∧ |h n| ≤ max |normalizedChen N n| |pairModel N a n|) →
    let Y := modelLevel (a^4) N
    let Z := modelLevel a N
    let M := midScale (midPrimes Y Z)
    let e := M^3/(2:ℝ)^(2*K)
    e ≤ 1 → ∀ start W : ℕ,(N:ℝ)^(1/2:ℝ)≤W → W≤2*N → ∃ E⊆Icc start (start+W),
      (E.card:ℝ)≤72*(W:ℝ)*(N:ℝ)^(-97*a^4/100) ∧ ∀ m∈Icc start (start+W),m∈boxTargets N →
      Nat.mod m 6=4 → m∉E →
      |boxConv N (mixedPair N a sw) h m-boxConv N (pairModel N a) h m| ≤ e*boxConv N (pairModel N a) h m+
        (M+4)*(C*(1/a)^J*stopLoss a*(N:ℝ)*(paperSeries m+1)+(N:ℝ)^(3/4:ℝ))+
        M*((N:ℝ)^(-(a^4)/100)*m*(paperSeries m+1)) := by
  classical
  obtain ⟨C,J,hC,hstop⟩ := frozen_gap_tests
  refine ⟨2*C,J,by positivity,?_⟩; intro a ha ha'
  have hpow : a^4 ≤ a := by simpa only [pow_one] using pow_le_pow_of_le_one ha.le (by linarith : a ≤ 1) (by decide : 1 ≤ 4)
  have hγ := pow_pos ha 4
  filter_upwards [chen_middle_frozen_short_exceptions ha ha' 1,hstop a ha ha' 1,(model_level_bounds hγ).1.eventually_ge_atTop 3,eventually_ge_atTop (8:ℕ)]
    with N hmid hgap hY hN
  intro K hk sw h hh Y Z M e he start Wlen hroot hWN
  have hYZ : Y ≤ Z := Nat.sub_le_sub_right (Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) hpow)) _
  have hM : 0 ≤ M := by rw [show M=modelNorm Z/modelNorm Y from middle_normalization hYZ]; exact div_nonneg (norm_positive _).le (norm_positive _).le
  have he₀ : 0 ≤ e := div_nonneg (pow_nonneg hM _) (by positivity)
  let sh := if sw then 2 else 0
  let F := upperPair N a
  let G := pairModel N a
  let H := fun n => F n*bandMask Y Z (n+sh)
  let err := fun j : Fin 4 => signalGapPair N a j true true
  have htest (n : ℕ) (hn : inWindow N n) : |h n| ≤ max |normalizedChen N n| |1*cramer (Y+1) n*cramer (Y+1) (n+2)| := by
    simpa only [one_mul,G,pairModel,Y] using (hh n hn).2
  have hk' : a*(2*K:ℕ) ≤ 1/10 := (mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.le_succ (2*K)) : ((2*K:ℕ):ℝ) ≤ (2*K+1:ℕ)) ha.le).trans hk
  obtain ⟨Elo,hElI,hEl,hlo⟩ := hmid (2*K+1) hk true true sh h htest start Wlen hroot hWN
  obtain ⟨Ehi,hEuI,hEu,hhi⟩ := hmid (2*K) hk' true true sh h htest start Wlen hroot hWN
  refine ⟨Elo∪Ehi,union_subset hElI hEuI,?_,?_⟩
  · have hcard : ((Elo∪Ehi).card:ℝ) ≤ (Elo.card:ℝ)+Ehi.card := by exact_mod_cast card_union_le Elo Ehi
    linarith only [hcard,hEl,hEu]
  intro m hwin hm hmod hout
  have hmN : m ≤ 2*N := by have h := (mem_Icc.mp hm).2; change m ≤ 7*N/4 at h; omega
  let W := (N:ℝ)^(-(a^4)/100)*(m:ℝ)*(paperSeries m+1)
  let S := 2*C*(1/a)^J*stopLoss a*(N:ℝ)*(paperSeries m+1)+(N:ℝ)^(3/4:ℝ)
  let V := fun f : ℕ → ℝ => boxConv N f h m
  have hG (j : Fin 4) (hj : j=1 ∨ j=2) : boxConv N (err j) (fun k => |h k|) m ≤ S := by
    have ht := hgap m hmod hmN j hj true true h htest
    dsimp only [err,S]; norm_num only [abs_one,one_add_one_eq_two] at ht; linarith only [ht]
  have hold (n : ℕ) (hn : 0 < n) := presieve_model_sandwich (N:=N) (a:=a) hn hY
  have huv (n : ℕ) (hn : 0 < n) : 0 ≤ paperPreSieve N a true n := (cramer_bounds _ _).1.trans (hold n hn).2
  have hFG (n : ℕ) (hn : inWindow N n) : G n ≤ F n := by
    have h₀ : 0 < n := by have := hn.1; omega
    exact mul_le_mul (hold n h₀).2 (hold (n+2) (by omega)).2 (cramer_bounds _ _).1 (huv n h₀)
  have hF₀ (n : ℕ) (hn : inWindow N n) : 0 ≤ F n :=
    (mul_nonneg (cramer_bounds (Y+1) n).1 (cramer_bounds (Y+1) (n+2)).1).trans (hFG n hn)
  have hc := boxConv_mono_left (m:=m) hFG (fun n hn => (hh n hn).1)
  change V G ≤ V F at hc
  have hVG : 0 ≤ V G := by
    dsimp only [V]; rw [boxConv_on_overlap]; apply sum_nonneg; intro n hn
    obtain ⟨hl,hu⟩ := mem_Icc.mp hn; change max (N/2+1) (m-N) ≤ n at hl; change n ≤ min N (m-(N/2+1)) at hu
    exact mul_nonneg (mul_nonneg (cramer_bounds _ _).1 (cramer_bounds _ _).1) (hh (m-n) (by dsimp [inWindow]; omega)).1
  have hab (n : ℕ) (hn : inWindow N n) : |F n-G n| ≤ (err 1+err 2) n := by
    have h₀ : 0 < n := by have := hn.1; omega
    have h₂ := (hold n h₀).2; have h₃ := (hold (n+2) (by omega)).2
    rw [abs_of_nonneg (sub_nonneg.mpr (hFG n hn))]
    simp only [F,G,upperPair,pairModel,err,signalGapPair,gapSlot,Pi.add_apply]
    norm_num only [Fin.reduceFinMk,Fin.isValue,ite_true,ite_false,reduceCtorEq,Fin.reduceEq]
    rw [abs_of_nonneg (sub_nonneg.mpr h₂),abs_of_nonneg (sub_nonneg.mpr h₃),abs_of_nonneg (huv n h₀),abs_of_nonneg (huv (n+2) (by omega))]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr h₃)]
  have hFu := absolute_box_error N m F G (err 1+err 2) h hab
  rw [boxConv_add_left] at hFu
  have hupper : V F ≤ V G+2*S := by linarith only [hFu,le_abs_self (V F-V G),hG 1 (Or.inl rfl),hG 2 (Or.inr rfl)]
  have hdiff (n : ℕ) (hn : inWindow N n) :
      |mixedPair N a sw n-H n| ≤ M*(err (if sw then 1 else 2) n) := by
    have h₀ : 0 < n := by have := hn.1; omega
    have hmask (u : ℕ) : 0 ≤ bandMask Y Z u ∧ bandMask Y Z u ≤ M := by
      dsimp only [bandMask]; split <;> simp [M,hM]
    have hbase (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
        |cramer (Z+1) p*paperPreSieve N a true q-paperPreSieve N a true p*paperPreSieve N a true q*bandMask Y Z p| ≤
          M*(|paperPreSieve N a true p-cramer (Y+1) p| * |paperPreSieve N a true q|) := by
      rw [cramer_band_product hYZ]
      have heq (r u v w : ℝ) : r*w*v-u*v*w= -((u-r)*v*w) := by ring
      rw [heq,abs_neg,abs_mul,abs_mul,abs_of_nonneg (hmask _).1]
      exact (mul_le_mul_of_nonneg_left (hmask _).2 (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq (mul_comm ..)
    cases sw
    · simpa [mixedPair,H,F,upperPair,sh,err,signalGapPair,gapSlot,Y,Z,mul_comm,mul_left_comm,mul_assoc] using hbase n (n+2) h₀ (by omega)
    · simpa [mixedPair,H,F,upperPair,sh,err,signalGapPair,gapSlot,Y,Z,mul_comm,mul_left_comm,mul_assoc] using hbase (n+2) n (by omega) h₀
  have hDiff := absolute_box_error N m _ H _ h hdiff
  rw [boxConv_scale] at hDiff
  have hge := hG (if sw then 1 else 2) (by cases sw <;> simp)
  have hModel : |V (mixedPair N a sw)-V H| ≤ M*S := hDiff.trans (mul_le_mul_of_nonneg_left hge hM)
  let μ := fun k => middleMean Y Z k
  let Fk := fun k n => F n*middleSum Y Z k sh n
  have hb (n : ℕ) (hn : inWindow N n) := middle_point_bounds Y Z K sh n (by have := hn.1; omega) hYZ
  have hlo' : M*V (Fk (2*K+1)) ≤ V H := by
    rw [show M*V (Fk (2*K+1))=V (fun n => M*Fk (2*K+1) n) from (boxConv_scale ..).symm]
    apply boxConv_mono_left (m:=m) _ (fun n hn => (hh n hn).1); intro n hn
    calc _ = F n*(M*middleSum Y Z (2*K+1) sh n) := by dsimp only [Fk]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (hb n hn).1 (hF₀ n hn)
  have hhi' : V H ≤ M*V (Fk (2*K)) := by
    rw [show M*V (Fk (2*K))=V (fun n => M*Fk (2*K) n) from (boxConv_scale ..).symm]
    apply boxConv_mono_left (m:=m) _ (fun n hn => (hh n hn).1); intro n hn
    exact (mul_le_mul_of_nonneg_left (hb n hn).2 (hF₀ n hn)).trans_eq (by dsimp only [Fk]; ring)
  have hmids (k : ℕ) : boxConv N (fun n => paperPreSieve N a true n*paperPreSieve N a true (n+2)*
      (middleSum Y Z k sh n-middleMean Y Z k)) h m=V (Fk k)-μ k*V F := by
    dsimp only [V]; rw [boxConv_on_overlap,boxConv_on_overlap,boxConv_on_overlap,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl; intro n _; dsimp only [Fk,F,upperPair,μ]; ring
  have hLow := hlo m hwin hm hmod (fun h => hout (mem_union_left _ h))
  have hHigh := hhi m hwin hm hmod (fun h => hout (mem_union_right _ h))
  rw [hmids] at hLow hHigh
  change |V (Fk (2*K+1))-μ (2*K+1)*V F| ≤ W at hLow
  change |V (Fk (2*K))-μ (2*K)*V F| ≤ W at hHigh
  have hmval (k : ℕ) (hk : 2*K ≤ k) : |M*μ k-1| ≤ e := by
    apply (middle_unrestricted_mean Y Z k).trans; change M^3/(2:ℝ)^(k+1) ≤ M^3/(2:ℝ)^(2*K)
    exact div_le_div_of_nonneg_left (pow_nonneg hM 3) (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hloμ := (abs_le.mp (hmval (2*K+1) (by omega))).1
  have hhiμ := (abs_le.mp (hmval (2*K) le_rfl)).2
  have hv₀ : 0 ≤ V F := hVG.trans hc
  have hS₀ : 0 ≤ S := by
    have hee : 0<stopLoss a := Real.rpow_pos_of_pos (by norm_num) _
    have hser : 0≤paperSeries m+1 := by linarith only [singularConstant_pos.le.trans (paperSeries_floor hmod)]
    dsimp only [S]; positivity
  have hl₁ := mul_le_mul_of_nonneg_left (abs_le.mp hLow).1 hM
  have hu₁ := mul_le_mul_of_nonneg_left (abs_le.mp hHigh).2 hM
  have hl₂ := mul_le_mul_of_nonneg_right (show 1-e ≤ M*μ (2*K+1) by linarith only [hloμ]) hv₀
  have hu₂ := mul_le_mul_of_nonneg_right (show M*μ (2*K) ≤ 1+e by linarith only [hhiμ]) hv₀
  have hl₃ := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr he)
  have hu₃ := mul_le_mul_of_nonneg_left hupper (show 0 ≤ 1+e by linarith)
  change |V (mixedPair N a sw)-V G| ≤ e*V G+(M+4)*S+M*W
  apply abs_le.mpr; constructor <;> nlinarith only [(abs_le.mp hModel).1,(abs_le.mp hModel).2,hlo',hhi',hl₁,hu₁,hl₂,hu₂,hl₃,hu₃,hS₀,mul_nonneg hM hS₀,mul_nonneg (sub_nonneg.mpr he) hS₀]


end ChenMainSieve.DensityEstimates
