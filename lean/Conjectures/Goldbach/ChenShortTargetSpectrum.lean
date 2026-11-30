import Conjectures.Goldbach.ChenShortTargetAutocorrelation
import Conjectures.Goldbach.ChenShortTargetBoxTransfer
import Conjectures.Goldbach.ChenShortTargetCommonHighpass
import Conjectures.Goldbach.ChenShortTargetTransfer
import Batteries.Tactic.OpenPrivate

/- Local transfer from averaged fixed-block Fourier bounds. The two spectral
hypotheses below are the remaining analytic inputs. -/
namespace ChenMainSieve.DensityEstimates
open Filter Finset
open Conjectures.Goldbach.ChenShortLag (chenBlockLag chen_block_fourier_middle_lags chen_all_sliding_fourier_middle_lags chen_sliding_fourier_signed_lags)
open Conjectures.Goldbach.AnalyticLargeSieve_aux (Ex)
open private commonSwitchInput commonSwitchWeight from Conjectures.Goldbach.ChenShortTargetCommonHighpass
open private local_full_convolution_energy from Conjectures.Goldbach.ChenShortTargetMiddle
open private absorb_sieve_polynomial auxiliaryMainMean bandRosserWeight beta_sieve_height beta_spectral_correlation boxConv boxConv_mono_left boxConv_on_overlap boxTargets boxWeight_nonneg box_scalar_right box_sub_left chen chenLevel chenPositiveMain chenSwitched chen_main_pointwise cramer cramer_bounds finite_main_heights fourierOn frozen_test_subpower gain_product_bounds inWindow index lowerMainMean mainDefect mainRosserSum main_defect_identity main_level_geometry mass midFactors midPrimes midScale middle_normalization modelArgument modelLevel model_edge_height model_level_bounds multiplier_height norm_positive normalizedChen normalizer_nonneg original_variable_model overlap pairModel paperCutoff paperPreSieve paperSeries paperSeries_floor preArgument presieve_model_sandwich presievedGap primeMultiplier properPowers proper_power_mass_sharp rawModelDifference rawPair rawSurrogate raw_surrogate_height rosser_sum_point_bound roughModelDifference roughPair sampled_fourier_energy scale_polynomial shortArcKernel singularConstant_pos slabLevel slabPrimes small_power_eventually smoothDenominator smoothedWeight spectralSieve spectral_height squareError square_error_amplitude square_error_convolution subpower_coefficients switchedCost switchedMainMean switched_pointwise tripleLambda truncate_frozen_test weakBox windowProduct window_product_fourier window_product_real from Conjectures.Goldbach.ChenCoprimeShiftProducts


/-- Fixed input blocks do not depend on the start of the target interval. -/
def shortFourierBlock (N H k : ℕ) : Finset ℕ := (Ioc (N/2) N).filter (fun p=>p/H=k)

def shortReflectedLeft (N s H k : ℕ) : ℕ := min N (max (N/2) (s-(k*H+H)))

def shortReflectedBlock (N s H k : ℕ) : Finset ℕ :=
  Ioc (shortReflectedLeft N s H k) (max (shortReflectedLeft N s H k) (min N (s+H-k*H)))

/-- A separate height on every complete, fixed Fourier block. Only the L² mass of
the companion in the corresponding reflected interval enters the estimate. -/
theorem local_window_product_energy_fixed_l2 (N s H : ℕ) (hH:0<H) (f g : ℕ→ℂ) (U : ℕ→ℝ)
    (hf : ∀k∈range (N/H+1),∀θ:ℝ,‖fourierOn (shortFourierBlock N H k) f θ‖≤U k) :
    (∑m∈Icc s (s+H),‖windowProduct N f g m‖^2)≤
      ((N/H+1:ℕ):ℝ)*∑k∈range (N/H+1),(U k)^2*∑q∈shortReflectedBlock N s H k,‖g q‖^2 := by
  classical
  let I:=Ioc (N/2) N
  let T:=Icc s (s+H)
  let K:=range (N/H+1)
  let B:=shortReflectedBlock N s H
  let F (k p:ℕ):ℂ:=if p/H=k then f p else 0
  let G (k q:ℕ):ℂ:=if q∈B k then g q else 0
  let C (k m:ℕ):=windowProduct N (F k) (G k) m
  have hsub (k:ℕ) : B k⊆I := by
    intro q hq; obtain ⟨h₁,h₂⟩:=mem_Ioc.mp hq; apply mem_Ioc.mpr
    dsimp only [shortReflectedLeft] at h₁ h₂; omega
  have hfour (k:ℕ) (θ:ℝ) : fourierOn I (F k) θ=fourierOn (shortFourierBlock N H k) f θ := by
    unfold fourierOn shortFourierBlock; simp only [F,ite_mul,zero_mul,sum_filter,I]
  have hmem (p:ℕ) (hp:p∈I) : p/H∈K := mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Ioc.mp hp).2))
  have hsupp (p q m:ℕ) (hq:q∈I) (hm:m∈T) (he:p+q=m) : q∈B (p/H) := by
    obtain ⟨hq₁,hq₂⟩:=mem_Ioc.mp hq; obtain ⟨hm₁,hm₂⟩:=mem_Icc.mp hm
    have hp₁:=Nat.div_mul_le_self p H
    have hp₂:=Nat.lt_mul_div_succ p hH
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm H] at hp₂
    apply mem_Ioc.mpr; dsimp only [shortReflectedLeft]; omega
  have hsplit (m:ℕ) (hm:m∈T) : windowProduct N f g m=∑k∈K,C k m := by
    dsimp only [C,windowProduct]
    rw [sum_comm (s:=K)]; apply sum_congr rfl; intro p hp
    rw [sum_comm (s:=K)]; apply sum_congr rfl; intro q hq
    rw [sum_eq_single_of_mem (p/H) (hmem p hp) (fun k _ hne=>by simp [F,Ne.symm hne])]
    by_cases he:p+q=m
    · simp only [ite_eq_left he,F,G,ite_eq_left (hsupp p q m hq hm he),ite_eq_left rfl]
    · simp [he]
  have hG (k:ℕ) : (∑q∈I,‖G k q‖^2)=∑q∈B k,‖g q‖^2 := by
    have hset:I.filter (fun q=>q∈B k)=B k := by ext q; simp only [mem_filter,and_iff_right_iff_imp]; exact fun h=>hsub k h
    rw [←hset,sum_filter]
    apply sum_congr rfl; intro q _; by_cases hq : q∈B k <;> simp [G,hq]
  have hrow (k:ℕ) (hk:k∈K) : (∑m∈T,‖C k m‖^2)≤(U k)^2*∑q∈B k,‖g q‖^2 := by
    rw [←hG]; apply local_full_convolution_energy; intro θ; rw [hfour]; exact hf k hk θ
  have hcombined := sum_le_sum (s:=K) hrow
  calc _ ≤ ∑m∈T,(K.card:ℝ)*∑k∈K,‖C k m‖^2 := by
          apply sum_le_sum; intro m hm; rw [hsplit m hm]
          exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans sq_sum_le_card_mul_sum_sq
       _ = (K.card:ℝ)*∑k∈K,∑m∈T,‖C k m‖^2 := by rw [←mul_sum,sum_comm]
       _ ≤ (K.card:ℝ)*(∑k∈K,(U k)^2*∑q∈B k,‖g q‖^2) := mul_le_mul_of_nonneg_left hcombined (Nat.cast_nonneg _)
       _ = _ := by simp only [K,card_range,B]

/-- A bound depending only on the mean square of Fourier heights over a fixed
input partition. Every target start uses exactly the same array of heights. -/
theorem local_window_product_energy_fixed (N s H : ℕ) (hH:0<H) (f g : ℕ→ℂ) (U : ℕ→ℝ) {V:ℝ}
    (hf : ∀k∈range (N/H+1),∀θ:ℝ,‖fourierOn (shortFourierBlock N H k) f θ‖≤U k)
    (hg : ∀q∈Ioc (N/2) N,‖g q‖≤V) :
    (∑m∈Icc s (s+H),‖windowProduct N f g m‖^2)≤
      2*((N/H+1:ℕ):ℝ)*H*V^2*∑k∈range (N/H+1),(U k)^2 := by
  have row (k:ℕ) : (∑q∈shortReflectedBlock N s H k,‖g q‖^2)≤(2*(H:ℝ))*V^2 := calc
    _ ≤ ∑q∈shortReflectedBlock N s H k,V^2 := by
      apply sum_le_sum; intro q hq; apply pow_le_pow_left₀ (norm_nonneg _); apply hg
      obtain ⟨hl,hu⟩:=mem_Ioc.mp hq; dsimp only [shortReflectedLeft] at hl hu; apply mem_Ioc.mpr; omega
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,shortReflectedBlock,Nat.card_Ioc]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast (show max (shortReflectedLeft N s H k) (min N (s+H-k*H))-shortReflectedLeft N s H k≤2*H by dsimp only [shortReflectedLeft]; omega)
  apply (local_window_product_energy_fixed_l2 N s H hH f g U hf).trans
  calc _ ≤ ((N/H+1:ℕ):ℝ)*∑k∈range (N/H+1),(U k)^2*(2*(H:ℝ)*V^2) :=
              mul_le_mul_of_nonneg_left (sum_le_sum (fun k _=>mul_le_mul_of_nonneg_left (row k) (sq_nonneg _))) (Nat.cast_nonneg _)
       _ = _ := by rw [←sum_mul]; ring


/- Parseval for a sum of convolutions, with a single shared frequency before
summing the energy in the index variable. -/
open Conjectures.Goldbach.AnalyticLargeSieve_aux Conjectures.Goldbach.FiniteMajorPhaseReducedParseval_aux in
theorem chen_vector_convolution_energy (N : ℕ) (T K : Finset ℕ) (f g : ℕ→ℕ→ℂ) {U : ℝ} (hU : 0≤U)
    (hf : ∀θ : ℝ,(∑k∈K,‖fourierOn (Ioc (N/2) N) (f k) θ‖^2)≤U) :
    (∑m∈T,‖∑k∈K,windowProduct N (f k) (g k) m‖^2)≤U*∑k∈K,∑n∈Ioc (N/2) N,‖g k n‖^2 := by
  classical
  let M := 2*N+1
  let I := Ioc (N/2) N
  let R := range M
  let c := fun m=>∑k∈K,windowProduct N (f k) (g k) m
  have hM : 0<(M:ℝ) := by dsimp only [M];positivity
  have hzero (m : ℕ) (hm : m∉R) : c m=0 := by
    have hx : 2*N < m := by simp only [R,M,mem_range,not_lt] at hm;omega
    apply sum_eq_zero;intro k _
    unfold windowProduct
    apply sum_eq_zero;intro p hp;apply sum_eq_zero;intro q hq
    have := (mem_Ioc.mp hp).2;have := (mem_Ioc.mp hq).2
    exact ite_eq_right (by omega)
  have hsupport : (∑m∈T,‖c m‖^2)≤∑m∈R,‖c m‖^2 := calc
    _ = ∑m∈T∩R,‖c m‖^2 := by
      symm;apply sum_subset inter_subset_left;intro m hm hnot
      rw [hzero m (fun h=>hnot (mem_inter.mpr ⟨hm,h⟩))];simp
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _=>sq_nonneg _)
  have htr (j : ℕ) : (∑m∈R,c m*ph M j m)=
      ∑k∈K,fourierOn I (f k) ((j:ℝ)/M)*fourierOn I (g k) ((j:ℝ)/M) := by
    simp only [c,sum_mul];rw [sum_comm (s:=R)]
    apply sum_congr rfl;intro k _
    rw [←window_product_fourier]
    apply sum_congr rfl;intro m _
    congr 1;unfold ph Ex;rw [show (j:ℝ)/M*m=(j:ℝ)*m/M by ring]
  have hfreq (j : ℕ) : ‖∑m∈R,c m*ph M j m‖^2≤U*∑k∈K,‖fourierOn I (g k) ((j:ℝ)/M)‖^2 := by
    rw [htr]
    let A := fun k=>fourierOn I (f k) ((j:ℝ)/M)
    let B := fun k=>fourierOn I (g k) ((j:ℝ)/M)
    have htri := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le K (fun k=>A k*B k)) 2
    simp only [norm_mul] at htri
    apply (htri.trans (sum_mul_sq_le_sq_mul_sq K (fun k=>‖A k‖) (fun k=>‖B k‖))).trans
    exact mul_le_mul_of_nonneg_right (hf _) (sum_nonneg (fun _ _=>sq_nonneg _))
  have hp := parseval_range M c
  change (∑j∈R,‖∑m∈R,c m*ph M j m‖^2)=(M:ℝ)*∑m∈R,‖c m‖^2 at hp
  apply hsupport.trans
  apply le_of_mul_le_mul_left (a:=(M:ℝ)) _ hM
  rw [←hp]
  apply (sum_le_sum (s:=R) (fun j _=>hfreq j)).trans_eq
  rw [←mul_sum,sum_comm (s:=R)]
  simp_rw [show ∀ k,(∑j∈R,‖fourierOn I (g k) ((j:ℝ)/M)‖^2)=(M:ℝ)*∑n∈I,‖g k n‖^2 from
    fun k=>sampled_fourier_energy (by dsimp only [M];omega : N < M) (g k)]
  rw [←mul_sum];ring

theorem chen_window_common_frequency_l2 (N s H : ℕ) (hH:0<H) (f g : ℕ→ℂ) {U : ℝ} (hU : 0≤U)
    (hf : ∀θ : ℝ,(∑k∈range (N/H+1),‖fourierOn (shortFourierBlock N H k) f θ‖^2)≤U) :
    (∑m∈Icc s (s+H),‖windowProduct N f g m‖^2)≤U*∑k∈range (N/H+1),∑q∈shortReflectedBlock N s H k,‖g q‖^2 := by
  classical
  let I:=Ioc (N/2) N
  let T:=Icc s (s+H)
  let K:=range (N/H+1)
  let B:=shortReflectedBlock N s H
  let F (k p:ℕ):ℂ:=if p/H=k then f p else 0
  let G (k q:ℕ):ℂ:=if q∈B k then g q else 0
  let C (k m:ℕ):=windowProduct N (F k) (G k) m
  have hsub (k:ℕ) : B k⊆I := by
    intro q hq; obtain ⟨h₁,h₂⟩:=mem_Ioc.mp hq; apply mem_Ioc.mpr
    dsimp only [shortReflectedLeft] at h₁ h₂; omega
  have hfour (k:ℕ) (θ:ℝ) : fourierOn I (F k) θ=fourierOn (shortFourierBlock N H k) f θ := by
    unfold fourierOn shortFourierBlock; simp only [F,ite_mul,zero_mul,sum_filter,I]
  have hmem (p:ℕ) (hp:p∈I) : p/H∈K := mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Ioc.mp hp).2))
  have hsupp (p q m:ℕ) (hq:q∈I) (hm:m∈T) (he:p+q=m) : q∈B (p/H) := by
    obtain ⟨hq₁,hq₂⟩:=mem_Ioc.mp hq; obtain ⟨hm₁,hm₂⟩:=mem_Icc.mp hm
    have hp₁:=Nat.div_mul_le_self p H
    have hp₂:=Nat.lt_mul_div_succ p hH
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm H] at hp₂
    apply mem_Ioc.mpr; dsimp only [shortReflectedLeft]; omega
  have hsplit (m:ℕ) (hm:m∈T) : windowProduct N f g m=∑k∈K,C k m := by
    dsimp only [C,windowProduct]
    rw [sum_comm (s:=K)]; apply sum_congr rfl; intro p hp
    rw [sum_comm (s:=K)]; apply sum_congr rfl; intro q hq
    rw [sum_eq_single_of_mem (p/H) (hmem p hp) (fun k _ hne=>by simp [F,Ne.symm hne])]
    by_cases he:p+q=m
    · simp only [ite_eq_left he,F,G,ite_eq_left (hsupp p q m hq hm he),ite_eq_left rfl]
    · simp [he]
  have hG (k:ℕ) : (∑q∈I,‖G k q‖^2)=∑q∈B k,‖g q‖^2 := by
    have hset:I.filter (fun q=>q∈B k)=B k := by ext q; simp only [mem_filter,and_iff_right_iff_imp]; exact fun h=>hsub k h
    rw [←hset,sum_filter]
    apply sum_congr rfl; intro q _; by_cases hq : q∈B k <;> simp [G,hq]
  calc _ = ∑m∈T,‖∑k∈K,C k m‖^2 := sum_congr rfl (fun m hm=>by rw [hsplit m hm])
       _ ≤ U*∑k∈K,∑n∈I,‖G k n‖^2 := chen_vector_convolution_energy N T K F G hU (fun θ=>by
          change (∑k∈K,‖fourierOn I (F k) θ‖^2) ≤ U
          simp_rw [hfour];exact hf θ)
       _ = _ := by simp only [hG,K,B]


theorem chen_window_common_frequency (N s H : ℕ) (hH:0<H) (f g : ℕ→ℂ) {U V : ℝ} (hU : 0≤U)
    (hf : ∀θ : ℝ,(∑k∈range (N/H+1),‖fourierOn (shortFourierBlock N H k) f θ‖^2)≤U)
    (hg : ∀q∈Ioc (N/2) N,‖g q‖≤V) :
    (∑m∈Icc s (s+H),‖windowProduct N f g m‖^2)≤2*((N/H+1:ℕ):ℝ)*H*V^2*U := by
  have row (k:ℕ) : (∑q∈shortReflectedBlock N s H k,‖g q‖^2)≤(2*(H:ℝ))*V^2 := calc
    _ ≤ ∑q∈shortReflectedBlock N s H k,V^2 := by
      apply sum_le_sum; intro q hq; apply pow_le_pow_left₀ (norm_nonneg _); apply hg
      obtain ⟨hl,hu⟩:=mem_Ioc.mp hq; dsimp only [shortReflectedLeft] at hl hu; apply mem_Ioc.mpr; omega
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,shortReflectedBlock,Nat.card_Ioc]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast (show max (shortReflectedLeft N s H k) (min N (s+H-k*H))-shortReflectedLeft N s H k≤2*H by dsimp only [shortReflectedLeft]; omega)
  apply (chen_window_common_frequency_l2 N s H hH f g hU hf).trans
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (s:=range (N/H+1)) (fun k _=>row k)) hU).trans_eq
  rw [sum_const,card_range,nsmul_eq_mul];ring

/-- All length-B input windows, indexed by their inclusive right endpoint. -/
def chenSlidingBlock (N B j : ℕ) : Finset ℕ :=
  (Ioc (N/2) N).filter (fun p=>p≤j ∧ j<p+B)

/-- Sliding the partition through all its shifts removes the need for the block
boundaries to be aligned with any arithmetic progression. -/
theorem chen_sliding_convolution_energy (N s B : ℕ) (hB : 0<B) (f g : ℕ→ℂ) {U V : ℝ} (hU : 0≤U)
    (hf : ∀θ : ℝ,(∑j∈range (N+B),‖fourierOn (chenSlidingBlock N B j) f θ‖^2)≤U)
    (hg : ∀q∈Ioc (N/2) N,‖g q‖≤V) :
    (B:ℝ)^2*(∑m∈Icc s (s+B),‖windowProduct N f g m‖^2)≤
      U*((N+B:ℕ):ℝ)*(2*(B:ℝ)*V^2) := by
  classical
  let I := Ioc (N/2) N
  let J := Icc s (s+B)
  let K := range (N+B)
  let F := fun j p=>if p≤j ∧ j<p+B then f p else 0
  let Q := fun j=>I.filter (fun q=>s≤q+j ∧ q+j<s+2*B)
  let G := fun j q=>if q∈Q j then g q else 0
  have hfour (j : ℕ) (θ : ℝ) : fourierOn I (F j) θ=fourierOn (chenSlidingBlock N B j) f θ := by
    unfold fourierOn chenSlidingBlock;simp only [I,F,ite_mul,zero_mul,sum_filter]
  have hsum (m : ℕ) (hm : m∈J) : (∑j∈K,windowProduct N (F j) (G j) m)=(B:ℂ)*windowProduct N f g m := by
    unfold windowProduct;rw [sum_comm (s:=K),mul_sum];apply sum_congr rfl;intro p hp
    rw [sum_comm (s:=K),mul_sum];apply sum_congr rfl;intro q hq
    by_cases he : p+q=m
    · simp only [he,ite_true]
      have hpN := (mem_Ioc.mp hp).2
      have hm' := mem_Icc.mp hm
      have hset : K.filter (fun j=>p≤j ∧ j<p+B)=Ico p (p+B) := by
        ext j;simp only [K,mem_filter,mem_range,mem_Ico];omega
      calc _ = ∑j∈K,if p≤j ∧ j<p+B then f p*g q else 0 := by
             apply sum_congr rfl;intro j _
             by_cases h : p≤j ∧ j<p+B
             · have hv : q∈Q j := mem_filter.mpr ⟨hq,by omega⟩
               simp [F,G,h,hv]
             · simp [F,h]
           _ = _ := by rw [←sum_filter,hset,sum_const,Nat.card_Ico];simp
    · simp [he]
  have hrow (j : ℕ) : (∑q∈I,‖G j q‖^2)≤2*(B:ℝ)*V^2 := by
    have hsub : Q j⊆Ico (s-j) (s+2*B-j) := by
      intro q hq;have ht := (mem_filter.mp hq).2;exact mem_Ico.mpr ⟨by omega,by omega⟩
    calc _ = ∑q∈Q j,‖g q‖^2 := by
             simp only [Q,sum_filter];apply sum_congr rfl;intro q hq
             by_cases h : s≤q+j ∧ q+j<s+2*B <;> simp [G,Q,hq,h]
         _ ≤ ∑_q∈Q j,V^2 := sum_le_sum (fun q hq=>pow_le_pow_left₀ (norm_nonneg _) (hg q (mem_filter.mp hq).1) 2)
         _ ≤ _ := by
             rw [sum_const,nsmul_eq_mul];apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
             have hc := card_le_card hsub;rw [Nat.card_Ico] at hc
             exact_mod_cast (show (Q j).card≤2*B by omega)
  have hspec (θ : ℝ) : (∑j∈K,‖fourierOn I (F j) θ‖^2)≤U := by simp_rw [hfour];exact hf θ
  have henergy := chen_vector_convolution_energy N J K F G hU hspec
  have hn (m : ℕ) (hm : m∈J) : ‖∑j∈K,windowProduct N (F j) (G j) m‖^2=
      (B:ℝ)^2*‖windowProduct N f g m‖^2 := by rw [hsum m hm,norm_mul,Complex.norm_natCast,mul_pow]
  rw [sum_congr rfl hn,←mul_sum] at henergy
  apply henergy.trans
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (s:=K) (fun j _=>hrow j)) hU).trans_eq
  rw [sum_const,nsmul_eq_mul];simp only [K,card_range];ring


private theorem local_block_raster (N H : ℕ) (hH : 0<H) (a : ℕ→ℝ) :
    (∑t∈range H,∑i∈range (N/H),a (i*H+t))=∑x∈range (N/H*H),a x := by
  rw [sum_comm,←sum_product']
  apply sum_bij (fun p _=>p.1*H+p.2)
  · intro p hp; obtain ⟨hi,ht⟩:=mem_product.mp hp
    have h₁ := Nat.add_lt_add_left (mem_range.mp ht) (p.1*H)
    have h₂ := Nat.mul_le_mul_right H (Nat.succ_le_of_lt (mem_range.mp hi))
    rw [Nat.succ_mul] at h₂; exact mem_range.mpr (h₁.trans_le h₂)
  · intro p hp r hr he
    have ht := mem_range.mp (mem_product.mp hp).2
    have ht' := mem_range.mp (mem_product.mp hr).2
    have h₁ := congrArg (fun n : ℕ=>n/H) he
    change (p.1*H+p.2)/H=(r.1*H+r.2)/H at h₁
    rw [Nat.mul_comm p.1 H,Nat.mul_comm r.1 H] at h₁
    simp only [Nat.mul_add_div hH,Nat.div_eq_of_lt ht,Nat.div_eq_of_lt ht',Nat.add_zero] at h₁
    exact Prod.ext h₁ (by rw [h₁] at he; omega)
  · intro x hx
    refine ⟨(x/H,x%H),mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hH).mpr (mem_range.mp hx)),mem_range.mpr (Nat.mod_lt _ hH)⟩,?_⟩
    rw [Nat.mul_comm,Nat.div_add_mod]
  · intro _ _; rfl

/-- Transfer a maximal short-interval spectral second moment, averaged over ordinary
integer starting points, to every target interval. The averaging is over the
input variable only, and is independent of the target translation. -/
theorem local_window_product_energy_input_mean (N s H : ℕ) (hH:0<H) (hHN:H≤N/2)
    (f g : ℕ→ℂ) (D : ℕ→ℝ) {V:ℝ} (hD₀:∀x,0≤D x)
    (hD : ∀x : ℕ,x≤N → ∀l u : ℕ,N/2≤l → l≤u → u≤N → x≤l → u≤x+2*H →
      ∀θ:ℝ,‖fourierOn (Ioc l u) f θ‖≤D x)
    (hg : ∀q∈Ioc (N/2) N,‖g q‖≤V) :
    (∑m∈Icc s (s+H),‖windowProduct N f g m‖^2)≤
      2*((N/H+1:ℕ):ℝ)*V^2*∑x∈range N,(D x)^2 := by
  classical
  let E:=∑m∈Icc s (s+H),‖windowProduct N f g m‖^2
  let K:=N/H+1
  let C:=2*(K:ℝ)*V^2
  have hC : 0≤C := by dsimp only [C]; positivity
  have row (t:ℕ) (ht:t∈range H) : E≤H*C*(∑i∈range (N/H),(D (i*H+t))^2) := by
    let U (k:ℕ):=if k=0 then 0 else D ((k-1)*H+t)
    have hU (k : ℕ) (hk:k∈range K) (θ:ℝ): ‖fourierOn (shortFourierBlock N H k) f θ‖≤U k := by
      have ht':=mem_range.mp ht
      cases k with
      | zero =>
        have hempty : shortFourierBlock N H 0=∅ := by
          apply eq_empty_iff_forall_notMem.mpr; intro n hn
          obtain ⟨hn,hn'⟩:=mem_filter.mp hn; have := (mem_Ioc.mp hn).1
          exact (Nat.not_le_of_gt (Nat.lt_of_div_eq_zero hH hn')) (by omega)
        simp [U,hempty,fourierOn]
      | succ i =>
        let x:=i*H+t
        let l:=max (N/2) ((i+1)*H-1)
        let u:=max l (min N ((i+2)*H-1))
        have hk' : i+1≤N/H := Nat.le_of_lt_succ (mem_range.mp hk)
        have hb : (i+1)*H≤N := (Nat.le_div_iff_mul_le hH).mp hk'
        have hx : x≤N := by dsimp only [x]; rw [Nat.succ_mul] at hb; omega
        have hl : l≤N := max_le (Nat.div_le_self ..) ((Nat.sub_le _ _).trans hb)
        have hu : u≤N := max_le hl (min_le_left ..)
        have hxl : x≤l := by apply le_trans _ (le_max_right ..); dsimp only [x]; rw [Nat.succ_mul]; omega
        have hset : shortFourierBlock N H (i+1)=Ioc l u := by
          ext q
          simp only [shortFourierBlock,mem_filter,mem_Ioc]
          have hq₁:=Nat.div_mul_le_self q H
          have hq₂:=Nat.lt_mul_div_succ q hH
          rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm H] at hq₂
          dsimp only [l,u]
          constructor
          · rintro ⟨⟨h₁,h₂⟩,he⟩; rw [he] at hq₁ hq₂; simp only [Nat.add_mul,Nat.one_mul] at *; omega
          · intro h
            have hbase : (i+1)*H≤q := by omega
            have hend : q<(i+2)*H := by omega
            exact ⟨⟨by omega,by omega⟩,Nat.div_eq_of_lt_le hbase (by simpa only [Nat.succ_eq_add_one,Nat.add_assoc] using hend)⟩
        by_cases hlen : u≤x+2*H
        · rw [hset]; exact hD x hx l u (le_max_left ..) (le_max_left ..) hu hxl hlen θ
        · have hempty : Ioc l u=∅ := by
            apply Ioc_eq_empty_of_le
            dsimp only [u]; apply max_le le_rfl; dsimp only [u,l,x] at hlen ⊢
            simp only [Nat.add_mul,Nat.one_mul] at hlen ⊢; omega
          rw [hset,hempty]; simp only [fourierOn,sum_empty,norm_zero]
          exact hD₀ x
    have hb := local_window_product_energy_fixed N s H hH f g U hU hg
    have hsum : (∑k∈range K,(U k)^2)=∑i∈range (N/H),(D (i*H+t))^2 := by
      dsimp only [K]; rw [sum_range_succ']; simp [U]
    rw [hsum] at hb
    apply hb.trans_eq; dsimp only [C,K]; ring
  have hr := sum_le_sum (s:=range H) row
  rw [sum_const,card_range,nsmul_eq_mul,←mul_sum,local_block_raster N H hH (fun n=>(D n)^2)] at hr
  have hN : N/H*H≤N := Nat.div_mul_le_self ..  
  have hsum : (∑x∈range (N/H*H),(D x)^2)≤∑x∈range N,(D x)^2 :=
    sum_le_sum_of_subset_of_nonneg (range_mono hN) (fun _ _ _=>sq_nonneg _)
  apply le_of_mul_le_mul_left (a:=(H:ℝ)) _ (by exact_mod_cast hH)
  exact hr.trans ((mul_le_mul_of_nonneg_left hsum (mul_nonneg (Nat.cast_nonneg H) hC)).trans_eq (mul_assoc (H:ℝ) C _))


theorem chen_spectral_large_values (N H : ℕ) (hN : 0<N) (hH : 0<H) (hHN : H≤2*N)
    (γ : ℝ) (S : Finset ℕ) (v : ℕ→ℂ)
    (he : (∑m∈S,‖v m‖^2)≤((N/H+1:ℕ):ℝ)^2*(H:ℝ)*(2*(H:ℝ)*(N:ℝ)^(-γ/20))^2*((N:ℝ)^(γ/200))^2) :
    (((S.filter (fun m=>(N:ℝ)^(1-γ/100)≤‖v m‖)).card):ℝ)≤36*(H:ℝ)*(N:ℝ)^(-7*γ/100) := by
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
  calc ((N/H+1:ℕ):ℝ)^2*(H:ℝ)*(2*(H:ℝ)*(N:ℝ)^(-γ/20))^2*((N:ℝ)^(γ/200))^2 =
       (((N/H+1:ℕ):ℝ)*(H:ℝ))^2*(4*(H:ℝ)*((N:ℝ)^(-γ/20))^2*((N:ℝ)^(γ/200))^2) := by ring
       _ ≤ (3*(N:ℝ))^2*(4*(H:ℝ)*((N:ℝ)^(-γ/20))^2*((N:ℝ)^(γ/200))^2) :=
         mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hblock 2) (by positivity)
       _ = (36*(H:ℝ))*((N:ℝ)^2*(((N:ℝ)^(-γ/20))^2*((N:ℝ)^(γ/200))^2)) := by ring
       _ = (36*(H:ℝ))*((N:ℝ)^(-7*γ/100)*B^2) := by
         congr 1
         dsimp only [B]
         rw [←Real.rpow_mul_natCast hx.le,←Real.rpow_mul_natCast hx.le,←Real.rpow_mul_natCast hx.le,
           ←Real.rpow_natCast (N:ℝ) 2,←Real.rpow_add hx,←Real.rpow_add hx,←Real.rpow_add hx]
         congr 1
         push_cast
         ring
       _ = _ := by ring



/-- The Fourier energy is summed over the fixed input blocks at each single
frequency. The supremum is taken only after summing over all blocks. -/
def ChenFixedSpectrum (N H : ℕ) (ρ : ℝ) (f : ℕ→ℂ) : Prop :=
  ∀ θ : ℝ,(∑k∈range (N/H+1),‖fourierOn (shortFourierBlock N H k) f θ‖^2)≤
    ((N/H+1:ℕ):ℝ)*((H:ℝ)*(N:ℝ)^(-ρ/20))^2


/-- A single certificate controls the target energy at the chosen input width.
Either a fixed-grid spectrum or global shifted correlations can supply it. -/
def ChenWindowEnergy (N B : ℕ) (ρ : ℝ) (f : ℕ→ℂ) : Prop :=
  ∀ (s : ℕ) (g : ℕ→ℂ) {V : ℝ},(∀ q∈Ioc (N/2) N,‖g q‖≤V) →
    (∑m∈Icc s (s+B),‖windowProduct N f g m‖^2)≤
      ((N/B+1:ℕ):ℝ)^2*(B:ℝ)*(2*(B:ℝ)*(N:ℝ)^(-ρ/20))^2*V^2

theorem chen_window_energy_of_fixed_spectrum {N B : ℕ} (hB : 0<B) {ρ : ℝ} {f : ℕ→ℂ}
    (hf : ChenFixedSpectrum N B ρ f) : ChenWindowEnergy N B ρ f := by
  intro s g V hg
  have he := chen_window_common_frequency N s B hB f g (by positivity) hf hg
  apply he.trans
  nlinarith only [mul_nonneg (sq_nonneg ((N/B+1:ℕ):ℝ)) (mul_nonneg (Nat.cast_nonneg (α:=ℝ) B)
    (mul_nonneg (sq_nonneg ((B:ℝ)*(N:ℝ)^(-ρ/20))) (sq_nonneg V)))]

theorem chen_local_energy_exceptions {N H : ℕ} (hN : 0<N) (hH : 0<H) (hHN : H≤2*N)
    {ρ : ℝ} {f : ℕ→ℂ} (hf : ChenWindowEnergy N H ρ f) (h : ℕ→ℝ)
    (hh : ∀ n,inWindow N n → |h n|≤(N:ℝ)^(ρ/200)) (s : ℕ) :
    ∃ E : Finset ℕ,(E.card:ℝ)≤36*(H:ℝ)*(N:ℝ)^(-7*ρ/100) ∧
    ∀ m∈Icc s (s+H),m∈boxTargets N → m%6=4 → m∉E →
    |boxConv N (fun n=>(f n).re) h m|≤(N:ℝ)^(-ρ/100)*(m:ℝ)*(paperSeries m+1) := by
  classical
  let G := fun n : ℕ => (h n:ℂ)
  let v := windowProduct N f G
  let E := (Icc s (s+H)).filter (fun m=>(N:ℝ)^(1-ρ/100)≤‖v m‖)
  have hx : 0<(N:ℝ) := by exact_mod_cast hN
  have htotal := hf s G (V:=(N:ℝ)^(ρ/200)) (fun n hn=>by
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
    simpa only [G,Complex.norm_real,Real.norm_eq_abs] using hh n (by unfold inWindow;omega))
  refine ⟨E,chen_spectral_large_values N H hN hH hHN ρ _ v htotal,?_⟩
  intro m hm hbox hmod hout
  have hv : ‖v m‖≤(N:ℝ)^(1-ρ/100) := (lt_of_not_ge (fun he=>hout (mem_filter.mpr ⟨hm,he⟩))).le
  have hmN : (N:ℝ)≤ m := by
    obtain ⟨hl,_⟩ := mem_Icc.mp hbox
    change (5*N+3)/4≤ m at hl
    exact_mod_cast (show N≤ m by omega)
  have hs : 1≤paperSeries m+1 := by linarith only [singularConstant_pos.le.trans (paperSeries_floor hmod)]
  rw [window_product_real]
  apply (Complex.abs_re_le_norm _).trans (hv.trans ?_)
  rw [show 1-ρ/100=-ρ/100+1 by ring,Real.rpow_add hx,Real.rpow_one]
  exact (mul_le_mul_of_nonneg_left hmN (Real.rpow_nonneg hx.le _)).trans
    (le_mul_of_one_le_right (mul_nonneg (Real.rpow_nonneg hx.le _) (Nat.cast_nonneg _)) hs)


theorem chen_local_fixed_exceptions {N H : ℕ} (hN : 0<N) (hH : 0<H) (hHN : H≤2*N)
    {ρ : ℝ} {f : ℕ→ℂ} (hf : ChenFixedSpectrum N H ρ f) (h : ℕ→ℝ)
    (hh : ∀ n,inWindow N n → |h n|≤(N:ℝ)^(ρ/200)) (s : ℕ) :
    ∃ E : Finset ℕ,(E.card:ℝ)≤36*(H:ℝ)*(N:ℝ)^(-7*ρ/100) ∧
    ∀ m∈Icc s (s+H),m∈boxTargets N → m%6=4 → m∉E →
    |boxConv N (fun n=>(f n).re) h m|≤(N:ℝ)^(-ρ/100)*(m:ℝ)*(paperSeries m+1) := by
  classical
  let G := fun n : ℕ => (h n:ℂ)
  let v := windowProduct N f G
  let E := (Icc s (s+H)).filter (fun m=>(N:ℝ)^(1-ρ/100)≤‖v m‖)
  have hx : 0<(N:ℝ) := by exact_mod_cast hN
  have henergy := chen_window_common_frequency N s H hH f G (by positivity) hf (V:=(N:ℝ)^(ρ/200))
    (fun n hn=>by
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
      simpa only [G,Complex.norm_real,Real.norm_eq_abs] using hh n (by unfold inWindow;omega))
  have htotal : (∑m∈Icc s (s+H),‖v m‖^2)≤
      ((N/H+1:ℕ):ℝ)^2*(H:ℝ)*(2*(H:ℝ)*(N:ℝ)^(-ρ/20))^2*((N:ℝ)^(ρ/200))^2 := by
    apply henergy.trans
    nlinarith only [mul_nonneg (sq_nonneg ((N/H+1:ℕ):ℝ)) (mul_nonneg (Nat.cast_nonneg (α:=ℝ) H)
      (mul_nonneg (sq_nonneg ((H:ℝ)*(N:ℝ)^(-ρ/20))) (sq_nonneg ((N:ℝ)^(ρ/200)))))]
  refine ⟨E,chen_spectral_large_values N H hN hH hHN ρ _ v htotal,?_⟩
  intro m hm hbox hmod hout
  have hv : ‖v m‖≤(N:ℝ)^(1-ρ/100) := (lt_of_not_ge (fun he=>hout (mem_filter.mpr ⟨hm,he⟩))).le
  have hmN : (N:ℝ)≤ m := by
    obtain ⟨hl,_⟩ := mem_Icc.mp hbox
    change (5*N+3)/4≤ m at hl
    exact_mod_cast (show N≤ m by omega)
  have hs : 1≤paperSeries m+1 := by linarith only [singularConstant_pos.le.trans (paperSeries_floor hmod)]
  rw [window_product_real]
  apply (Complex.abs_re_le_norm _).trans (hv.trans ?_)
  rw [show 1-ρ/100=-ρ/100+1 by ring,Real.rpow_add hx,Real.rpow_one]
  exact (mul_le_mul_of_nonneg_left hmN (Real.rpow_nonneg hx.le _)).trans
    (le_mul_of_one_le_right (mul_nonneg (Real.rpow_nonneg hx.le _) (Nat.cast_nonneg _)) hs)

/-- For large N the constant in the large-value count is absorbed uniformly in H. -/
theorem chen_spectral_absorb {ρ : ℝ} (hρ : 0<ρ) :
    ∀ᶠ N : ℕ in atTop,∀ H : ℕ,72*(H:ℝ)*(N:ℝ)^(-7*ρ/100)≤(H:ℝ)*(N:ℝ)^(-(7*ρ/200)) := by
  have he : 0<7*ρ/200 := by linarith
  filter_upwards [((tendsto_rpow_atTop he).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 72,
    eventually_ge_atTop (1:ℕ)] with N h hN
  intro H
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  have hi := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hn.le (-7*ρ/100))
  change 72*(N:ℝ)^(-7*ρ/100)≤(N:ℝ)^(7*ρ/200)*(N:ℝ)^(-7*ρ/100) at hi
  rw [←Real.rpow_add hn,show 7*ρ/200+-7*ρ/100= -(7*ρ/200) by ring] at hi
  calc _ = (H:ℝ)*(72*(N:ℝ)^(-7*ρ/100)) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) H)

theorem chen_cover_short_exception_sets {B W : ℕ} (hB : 0<B) (hBW : B≤W) (s : ℕ)
    (R : ℝ) (hR : 0≤R) (P : ℕ→Prop)
    (hh : ∀t : ℕ,∃E : Finset ℕ,(E.card:ℝ)≤(B:ℝ)*R ∧ ∀m∈Finset.Icc t (t+B),m∉E → P m) :
    ∃E : Finset ℕ,(E.card:ℝ)≤2*(W:ℝ)*R ∧ ∀m∈Finset.Icc s (s+W),m∉E → P m := by
  classical
  choose S hS hP using hh
  let K := W/B+1
  let E := (Finset.range K).biUnion (fun j=>S (s+j*B))
  have hK : K*B≤2*W := by
    dsimp only [K];rw [Nat.add_mul,Nat.one_mul]
    have hb := Nat.div_mul_le_self W B
    omega
  have hcount : (E.card:ℝ)≤∑j∈Finset.range K,((S (s+j*B)).card:ℝ) := by
    rw [←Nat.cast_sum]
    exact Nat.cast_le.mpr (Finset.card_biUnion_le (s:=Finset.range K) (t:=fun j=>S (s+j*B)))
  refine ⟨E,?_,?_⟩
  · have hsum := Finset.sum_le_sum (s:=Finset.range K) (fun j _=>hS (s+j*B))
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,←mul_assoc] at hsum
    exact hcount.trans (hsum.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hK) hR))
  · intro m hm hout
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hm
    let j := (m-s)/B
    have hj : j∈Finset.range K := Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : m-s≤W)))
    have hk := Nat.div_mul_le_self (m-s) B
    have hrem := Nat.mod_lt (m-s) hB
    have hdiv := Nat.mod_add_div (m-s) B
    rw [Nat.mul_comm B ((m-s)/B)] at hdiv
    have hi : m∈Finset.Icc (s+j*B) (s+j*B+B) := by
      dsimp only [j];exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    exact hP (s+j*B) m hi (fun h=>hout (Finset.mem_biUnion.mpr ⟨j,hj,h⟩))

/-- Each dyadic scale uses just one fixed partition of the summands. -/
noncomputable def chenRootBlock (N : ℕ) : ℕ := ⌈(N:ℝ)^(1/2:ℝ)⌉₊

theorem chen_local_sqrt_spectral_exceptions {N W : ℕ} (hN : 0<N) (hroot : (N:ℝ)^(1/2:ℝ)≤ W) (hWN : W≤2*N)
    {ρ : ℝ} {f : ℕ→ℂ} (hf : ChenWindowEnergy N (chenRootBlock N) ρ f) (h : ℕ→ℝ)
    (hh : ∀ n,inWindow N n → |h n|≤(N:ℝ)^(ρ/200)) (s : ℕ) :
    ∃ E : Finset ℕ,(E.card:ℝ)≤72*(W:ℝ)*(N:ℝ)^(-7*ρ/100) ∧
    ∀ m∈Icc s (s+W),m∈boxTargets N → m%6=4 → m∉E →
    |boxConv N (fun n=>(f n).re) h m|≤(N:ℝ)^(-ρ/100)*(m:ℝ)*(paperSeries m+1) := by
  let B := chenRootBlock N
  let R := 36*(N:ℝ)^(-7*ρ/100)
  let P := fun m=>m∈boxTargets N → m%6=4 →
    |boxConv N (fun n=>(f n).re) h m|≤(N:ℝ)^(-ρ/100)*(m:ℝ)*(paperSeries m+1)
  have hB : 0<B := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hN) _)
  have hBW : B≤W := Nat.ceil_le.mpr hroot
  have hR : 0≤R := mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hone (t : ℕ) : ∃ E : Finset ℕ,(E.card:ℝ)≤(B:ℝ)*R ∧ ∀m∈Icc t (t+B),m∉E → P m := by
    obtain ⟨E,hE,hgood⟩ := chen_local_energy_exceptions hN hB (hBW.trans hWN) hf h hh t
    refine ⟨E,?_,fun m hm hout hbox h6=>hgood m hm hbox h6 hout⟩
    dsimp only [R]
    linarith only [hE]
  obtain ⟨E,hE,hgood⟩ := chen_cover_short_exception_sets hB hBW s R hR P hone
  refine ⟨E,?_,fun m hm hbox h6 hout=>hgood m hm hout hbox h6⟩
  dsimp only [R] at hE
  linarith only [hE]


def ChenShortMainSpectrum : Prop :=
  ∀ {a : ℝ},0<a → a≤1/40200 → ∀ᶠ N : ℕ in atTop,
    ChenWindowEnergy N (chenRootBlock N) (a^4/320) (fun n=>(mainDefect N a n:ℂ))

def ChenShortCramerSpectrum : Prop :=
  ∃ A : ℝ,0<A ∧ ∀ {a : ℝ},0<a → a≤A → ∀ᶠ N : ℕ in atTop,
    let ρ := a^3
    let R := ⌈(N:ℝ)^ρ⌉₊
    let P := ⌈(N:ℝ)^a⌉₊
    let I := Ioc (N/2) N
    ∀ tri pre : Bool,(tri=false ∨ pre=true) →
    let f := rawModelDifference N a P tri
    let E₀ := smoothedWeight (R^2) (N/R^4) (smoothDenominator R) I (roughModelDifference N a P tri)
    let E := fun n => if n∈I then E₀ n else 0
    let F := fun n => (f (modelArgument tri n)-E (modelArgument tri n))*(paperPreSieve N a pre (preArgument tri n):ℂ)
    ChenWindowEnergy N (chenRootBlock N) ρ F

theorem chen_multiplier_subpower {a ε : ℝ} (ha : 0 < a) (ha' : a ≤ 1/40200) (hε : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀ n : ℕ,inWindow N n → |primeMultiplier N a n| ≤ (N:ℝ)^ε := by
  classical
  let η : ℝ := ε/10
  have hη : 0 < η := by dsimp only [η];linarith
  have hγ := pow_pos ha 4
  have hle : a^4 ≤ 1/10 := (pow_le_pow_left₀ ha.le ha' 4).trans (by norm_num)
  have hlim : Tendsto (fun N : ℕ => 2*N) atTop atTop := tendsto_atTop_mono (f:=id) (fun n => by change n ≤ 2*n; omega) tendsto_id
  let K := 2/a^4
  have hK : 0 < K := by dsimp only [K]; positivity
  filter_upwards [hlim.eventually (subpower_coefficients hη),beta_sieve_height ha (by linarith) hη,
    scale_polynomial hγ (by norm_num : (0:ℝ) < 1/10) hle,
    small_power_eventually ((4*K)*((2:ℝ)^η)^2) (3*η) ε (by dsimp only [η];linarith),
    eventually_ge_atTop (8:ℕ)] with N ht hβ hM hsave hN
  intro n hn
  let Y := modelLevel (a^4) N; let Z := modelLevel (1/10) N
  let x := n+2; let A := paperCutoff N; let B := ⌈(N:ℝ)^(1/3-a)⌉₊
  let U := ((2*N:ℕ):ℝ)^η; let V := (N:ℝ)^η
  have hnN : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hU : 1 ≤ U := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ 2*N)) hη.le
  have hV := Real.one_le_rpow hnN hη.le
  change 1≤V at hV
  have hY : Y ≤ Z := Nat.sub_le_sub_right (Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hnN hle)) 1
  have hx₀ : 0 < x := by dsimp [x]; omega
  have hxN : x ≤ 2*N := by have := hn.2; dsimp only [x]; omega
  have hτ : (x.divisors.card:ℝ) ≤ U := (ht x hxN).2
  have hM₀ : 0 ≤ midScale (midPrimes Y Z) := by rw [middle_normalization hY]; exact div_nonneg (norm_positive _).le (norm_positive _).le
  have hM' : midScale (midPrimes Y Z) ≤ K := hM.trans (div_le_div_of_nonneg_right (by norm_num) hγ.le)
  have hw (D : ℕ) (t : Bool) : |bandRosserWeight Y Z D t x| ≤ K*U := by
    change |midScale (midPrimes Y Z)*mainRosserSum (midPrimes Y Z) D t x|≤K*U
    rw [abs_mul,abs_of_nonneg hM₀]; exact mul_le_mul hM' ((rosser_sum_point_bound _ _ _ hx₀).trans hτ) (abs_nonneg _) hK.le
  have hm : ((midFactors A B x).card:ℝ) ≤ U := by
    apply le_trans _ hτ; exact_mod_cast card_le_card (show midFactors A B x⊆x.divisors from fun p hp => Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1,hx₀.ne'⟩)
  have haS (d : ℕ → ℕ) : |∑ p∈midFactors A B x,bandRosserWeight Y Z (d p) true x| ≤ U*(K*U) := by
    apply (abs_sum_le_sum_abs ..).trans; apply (sum_le_sum (g:=fun _ => K*U) (fun p _ => hw _ _)).trans
    rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hm (by positivity)
  have hpos : |chenPositiveMain Y Z A B (chenLevel N a) (fun p => slabLevel N a (Nat.log 2 p)) x| ≤ K*U+(1/2)*(U*(K*U)) := by
    unfold chenPositiveMain; apply (abs_sub _ _).trans; rw [abs_mul (1/2:ℝ) _,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    exact add_le_add (hw _ _) (mul_le_mul_of_nonneg_left (haS _) (by norm_num))
  have hβ' (t : Bool) : |paperPreSieve N a t x| ≤ V := hβ t x hx₀ hxN
  have hd := (abs_sub (paperPreSieve N a false x) (paperPreSieve N a true x)).trans (add_le_add (hβ' false) (hβ' true))
  let D' := ⌈(N:ℝ)^(3/10:ℝ)⌉₊
  have hraw := abs_add_le (paperPreSieve N a true x*chenPositiveMain Y Z A B (chenLevel N a) (fun p => slabLevel N a (Nat.log 2 p)) x)
    ((paperPreSieve N a false x-paperPreSieve N a true x)*bandRosserWeight Y Z D' true x)
  rw [abs_mul,abs_mul] at hraw
  have h₁ := mul_le_mul (hβ' true) hpos (abs_nonneg _) (zero_le_one.trans hV)
  have h₂ := mul_le_mul hd (hw D' true) (abs_nonneg _) (by positivity : 0 ≤ V+V)
  have he : U=(2:ℝ)^η*V := by dsimp only [U,V]; push_cast; rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg N)]
  have he₃ : V^3=(N:ℝ)^(3*η) := by dsimp only [V]; rw [←Real.rpow_mul_natCast (Nat.cast_nonneg N)]; congr 1; push_cast; ring
  change |paperPreSieve N a true x*chenPositiveMain Y Z A B (chenLevel N a) (fun p => slabLevel N a (Nat.log 2 p)) x+
    (paperPreSieve N a false x-paperPreSieve N a true x)*bandRosserWeight Y Z D' true x| ≤ _
  apply hraw.trans
  have hh : U ≤ U^2 := by nlinarith only [mul_nonneg (zero_le_one.trans hU) (sub_nonneg.mpr hU)]
  have hj := mul_le_mul_of_nonneg_left hh (mul_nonneg hK.le (zero_le_one.trans hV))
  rw [←he₃] at hsave; rw [he] at h₁ h₂ hj
  have hv₀ : 0≤K*V*((2:ℝ)^η*V)^2 := by positivity
  nlinarith only [h₁,h₂,hj,hsave,hv₀]

theorem chen_surrogate_subpower {a ε : ℝ} (ha : 0 < a) (ha' : a ≤ 1/40200) (hε : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀ n : ℕ,inWindow N n → |rawSurrogate N a n| ≤ (N:ℝ)^ε := by
  let η : ℝ := ε/10
  let C := 50*(1/a)^8
  have hη : 0 < η := by dsimp only [η];linarith
  have hC : 0 < C := by dsimp only [C]; positivity
  filter_upwards [finite_main_heights ha ha',model_edge_height ha (by linarith) hη,
    beta_sieve_height ha (by linarith) hη,subpower_coefficients hη,
    small_power_eventually (8*C) (2*η) ε (by dsimp only [η];linarith),eventually_ge_atTop (8:ℕ)]
    with N hmean htr hβ hlog hs hN
  intro n hn; let Z := (N:ℝ)^η
  have hz : 1 ≤ Z := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) hη.le
  have hZ := zero_le_one.trans hz
  have hn₀ : 0 < n := by have := hn.1; omega
  have hn' : n ≤ N := hn.2
  have hΛ : |ArithmeticFunction.vonMangoldt n| ≤ Z := by
    rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]; exact ArithmeticFunction.vonMangoldt_le_log.trans (hlog n hn').1
  have hE := htr 1 (by omega) true (n+2) (mem_Ioc.mpr ⟨by have := hn.1; omega,by omega⟩)
  have hc : cramer 1 (n+2)=1 := by simp [cramer,FareyBrun.primes]
  change ‖((tripleLambda N a (n+2)-cramer 1 (n+2):ℝ):ℂ)‖ ≤ Z at hE
  rw [hc,Complex.norm_real,Real.norm_eq_abs] at hE
  have hΛ' : |tripleLambda N a (n+2)| ≤ 2*Z := by
    have hh := abs_add_le (tripleLambda N a (n+2)-1) 1; rw [sub_add_cancel,abs_one] at hh; linarith
  have hb (b : Bool) := hβ b (n+2) (by omega) (by omega)
  have hb₀ := hβ true n hn₀ (by omega)
  have hd := (abs_sub (paperPreSieve N a false (n+2)) (paperPreSieve N a true (n+2))).trans (add_le_add (hb false) (hb true))
  let x := lowerMainMean N a*(ArithmeticFunction.vonMangoldt n*paperPreSieve N a true (n+2))
  let y := switchedMainMean N a*(tripleLambda N a (n+2)*paperPreSieve N a true n)
  let z := auxiliaryMainMean N a*(ArithmeticFunction.vonMangoldt n*(paperPreSieve N a false (n+2)-paperPreSieve N a true (n+2)))
  have bound (c f g v w : ℝ) (h : |c| ≤ C) (hf : |f| ≤ v) (hg : |g| ≤ w) : |c*(f*g)| ≤ C*(v*w) := by
    simp only [abs_mul]; exact mul_le_mul h (mul_le_mul hf hg (abs_nonneg _) ((abs_nonneg _).trans hf))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hC.le
  have hx : |x| ≤ C*(Z*Z) := bound _ _ _ _ _ hmean.1 hΛ (hb true)
  have hy : |y| ≤ C*((2*Z)*Z) := bound _ _ _ _ _ hmean.2.1 hΛ' hb₀
  have hz' : |z| ≤ C*(Z*(Z+Z)) := bound _ _ _ _ _ hmean.2.2 hΛ hd
  have he : Z*Z=(N:ℝ)^(2*η) := by dsimp only [Z]; rw [←Real.rpow_add (by exact_mod_cast (by omega : 0 < N) : (0:ℝ) < N)]; congr 1; ring
  rw [←he] at hs; change |x-y+z| ≤ _
  nlinarith only [abs_add_le (x-y) z,abs_sub x y,hx,hy,hz',hs,mul_nonneg hC.le (sq_nonneg Z)]


/-- Subpower height of the actual main-sieve defect, including the reflected
three-prime term and the physical two-unit cutoff. -/
theorem chen_main_defect_subpower {a ε : ℝ} (ha : 0<a) (ha' : a≤1/40200) (hε : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀ n∈Ioc (N/2) N,|mainDefect N a n|≤(N:ℝ)^ε := by
  let η := ε/8
  have hη : 0<η := by dsimp [η];positivity
  have hγ := pow_pos ha 4
  have hγ' : a^4≤1/6 := (pow_le_pow_left₀ ha.le ha' 4).trans (by norm_num)
  let K := 2*(1/6:ℝ)/a^4
  have hK : 0<K := by dsimp [K];positivity
  let C := 2+2*|switchedCost a| *K
  have hC : 0<C := by dsimp [C];positivity
  filter_upwards [chen_multiplier_subpower ha ha' hη,chen_surrogate_subpower ha ha' hη,
    beta_sieve_height ha (by linarith) hη,subpower_coefficients hη,model_edge_height ha (by linarith) hη,
    scale_polynomial hγ (by norm_num : (0:ℝ)<1/6) hγ',
    small_power_eventually C (3*η) ε (by dsimp [η];linarith),eventually_ge_atTop (8:ℕ)]
      with N hmul hraw hpre hdiv htri hscale hlim hN
  intro n hn
  have hN₁ : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hN₀ := zero_lt_one.trans_le hN₁
  have hi := mem_Ioc.mp hn
  have hwin : inWindow N n := ⟨by omega,hi.2⟩
  by_cases hcut : n+2≤N
  · let V := (N:ℝ)^η
    have hV : 1≤V := Real.one_le_rpow hN₁ hη.le
    have hv := zero_le_one.trans hV
    have hn₀ : 0<n := by omega
    have hpower : (N:ℝ)^(1/3-a)≤(N:ℝ)^((1:ℝ)) := Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith)
    rw [Real.rpow_one] at hpower
    have hB : ⌈(N:ℝ)^(1/3-a)⌉₊≤N+1 := (Nat.ceil_le.mpr hpower).trans (Nat.le_succ _)
    have hL : |ArithmeticFunction.vonMangoldt n|≤V := by
      rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact ArithmeticFunction.vonMangoldt_le_log.trans (hdiv n hi.2).1
    have he := htri 1 (by omega) true (n+2) (mem_Ioc.mpr ⟨by omega,by omega⟩)
    have hone : cramer 1 (n+2)=1 := by simp [cramer,FareyBrun.primes]
    change ‖((tripleLambda N a (n+2)-cramer 1 (n+2):ℝ):ℂ)‖≤V at he
    rw [hone,Complex.norm_real,Real.norm_eq_abs] at he
    have ht : |tripleLambda N a (n+2)|≤2*V := by
      have h := abs_add_le (tripleLambda N a (n+2)-1) 1
      rw [sub_add_cancel,abs_one] at h
      linarith only [h,he,hV]
    let Y := modelLevel (a^4) N
    let Z := modelLevel (1/6) N
    let P := midPrimes Y Z
    have hYZ : Y≤Z := Nat.sub_le_sub_right (Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hN₁ hγ')) 1
    have hM : 0 ≤ midScale P := by rw [middle_normalization hYZ];exact div_nonneg (norm_positive _).le (norm_positive _).le
    have hband : |bandRosserWeight Y Z (chenLevel N a) true n|≤K*V := by
      change |midScale P*mainRosserSum P (chenLevel N a) true n|≤K*V
      rw [abs_mul,abs_of_nonneg hM]
      exact mul_le_mul hscale ((rosser_sum_point_bound _ _ _ hn₀).trans (hdiv n hi.2).2) (abs_nonneg _) hK.le
    have hprime := mul_le_mul hL (hmul n hwin) (abs_nonneg _) hv
    have hsp := mul_le_mul_of_nonneg_left (hpre true n hn₀ (by omega)) (abs_nonneg (switchedCost a))
    have hsw := mul_le_mul (mul_le_mul hsp hband (abs_nonneg _) (mul_nonneg (abs_nonneg _) hv)) ht
      (abs_nonneg _) (by positivity)
    have hid := main_defect_identity a n hcut hB
    let x := ArithmeticFunction.vonMangoldt n*primeMultiplier N a n
    let y := switchedCost a*paperPreSieve N a true n*bandRosserWeight Y Z (chenLevel N a) true n*tripleLambda N a (n+2)
    have hmeq : mainDefect N a n=x-y-rawSurrogate N a n := by dsimp only [x,y,Y,Z];linarith only [hid]
    rw [hmeq]
    have hpx : |x|≤V^2 := by simpa only [x,abs_mul,pow_two] using hprime
    have hpy : |y|≤2*|switchedCost a| *K*V^3 := by
      dsimp only [y];simp only [abs_mul]
      exact hsw.trans_eq (by ring)
    have hV₃ : V^3=(N:ℝ)^(3*η) := by dsimp only [V];rw [←Real.rpow_mul_natCast hN₀.le];congr 1;push_cast;ring
    apply le_trans _ hlim
    rw [←hV₃]
    have hv₂ := pow_le_pow_right₀ hV (by decide : 2≤3)
    have hv₁ : V≤V^3 := by simpa only [pow_one] using pow_le_pow_right₀ hV (by decide : 1≤3)
    dsimp only [C]
    nlinarith only [abs_sub (x-y) (rawSurrogate N a n),abs_sub x y,hpx,hpy,hraw n hwin,hv₂,hv₁]
  · simp only [mainDefect,if_neg hcut,abs_zero]
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- Every actual Cramér difference used by the comparison has subpower
pointwise height on its input box, including both shifted endpoints. -/
theorem chen_cramer_defect_subpower :
    ∃ A : ℝ,0<A ∧ ∀ {a ε : ℝ},0<a → a≤A → 0<ε → ∀ᶠ N : ℕ in atTop,
    let ρ := a^3
    let R := ⌈(N:ℝ)^ρ⌉₊
    let P := ⌈(N:ℝ)^a⌉₊
    let I := Ioc (N/2) N
    ∀ t pre : Bool,let f := rawModelDifference N a P t
      let E₀ := smoothedWeight (R^2) (N/R^4) (smoothDenominator R) I (roughModelDifference N a P t)
      let E := fun n=>if n∈I then E₀ n else 0
      let F := fun n=>(f (modelArgument t n)-E (modelArgument t n))*(paperPreSieve N a pre (preArgument t n):ℂ)
      ∀ n∈I,‖F n‖≤(N:ℝ)^ε := by
  obtain ⟨A,C,hA,hC,hmodel⟩ := original_variable_model
  refine ⟨min A (1/60),lt_min hA (by norm_num),?_⟩
  intro a ε ha haA hε
  let η := ε/4
  have hη : 0<η := by dsimp [η];positivity
  have ha' : a<1/30 := (haA.trans (min_le_right ..)).trans_lt (by norm_num)
  have hρ := pow_pos ha 3
  have hρ' : a^3≤1 := pow_le_one₀ ha.le (by linarith)
  let K := C*Real.exp (-1/a)
  have hK : 0<K := by dsimp [K];positivity
  filter_upwards [hmodel a ha (haA.trans (min_le_left ..)),beta_sieve_height ha (by linarith) hη,
    model_edge_height ha ha' hη,spectral_height hη,small_power_eventually (1+K) (2*η) ε (by dsimp [η];linarith),
    eventually_ge_atTop (8:ℕ)] with N hmodel hpre hedge hspec hlim hN
  intro ρ R P I t pre f E₀ E F n hn
  have hN₁ : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hN₀ := zero_lt_one.trans hN₁
  have hr : 2≤R := Nat.lt_ceil.mpr (Real.one_lt_rpow hN₁ hρ)
  have hrN : R≤N := Nat.ceil_le.mpr (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN₁.le hρ')
  have hpN : P≤N := Nat.ceil_le.mpr (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN₁.le (by linarith : a≤1))
  let x := modelArgument t n
  have hi := mem_Ioc.mp hn
  have hx : x∈Ioc (N/2) (N+2) := mem_Ioc.mpr (by cases t <;> dsimp [x,modelArgument] <;> omega)
  have hxN : x≤2*N := by have := (mem_Ioc.mp hx).2;omega
  have hu : 0<preArgument t n ∧ preArgument t n≤2*N := by cases t <;> dsimp [preArgument] <;> omega
  let V := (N:ℝ)^η
  have hv : 0≤V := Real.rpow_nonneg hN₀.le _
  have he := (hmodel t pre).2 x
  have hE : ‖E x‖≤K*V := he.trans (mul_le_mul_of_nonneg_left (hspec R hr hrN x hxN).2 hK.le)
  have hf : ‖f x‖≤V := hedge P hpN t x hx
  have hsub := (norm_sub_le (f x) (E x)).trans (add_le_add hf hE)
  change ‖(f x-E x)*(paperPreSieve N a pre (preArgument t n):ℂ)‖≤_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply (mul_le_mul hsub (hpre pre _ hu.1 hu.2) (abs_nonneg _) (add_nonneg hv (mul_nonneg hK.le hv))).trans
  apply le_trans _ hlim
  rw [show 2*η=η+η by ring,Real.rpow_add hN₀]
  dsimp only [V]
  ring_nf
  exact le_rfl
/-- A common-frequency mean-square estimate survives a uniformly small error in each
input block. The common frequency may be chosen after the partition is fixed. -/
theorem chen_fixed_spectrum_of_uniform_error {N H : ℕ} {ρ : ℝ} {f g : ℕ→ℂ}
    (havg : ∀θ : ℝ,4*(∑k∈range (N/H+1),‖fourierOn (shortFourierBlock N H k) g θ‖^2)≤
      ((N/H+1:ℕ):ℝ)*((H:ℝ)*(N:ℝ)^(-ρ/20))^2)
    (hdiff : ∀k∈range (N/H+1),∀θ : ℝ,
      2*‖fourierOn (shortFourierBlock N H k) f θ-fourierOn (shortFourierBlock N H k) g θ‖≤ (H:ℝ)*(N:ℝ)^(-ρ/20)) :
    ChenFixedSpectrum N H ρ f := by
  intro θ
  let A := (H:ℝ)*(N:ℝ)^(-ρ/20)
  let K := range (N/H+1)
  let F := fun k=>fourierOn (shortFourierBlock N H k) f θ
  let G := fun k=>fourierOn (shortFourierBlock N H k) g θ
  have hrow (k : ℕ) (hk : k∈K) : ‖F k‖^2≤2*‖G k‖^2+A^2/2 := by
    have ht := norm_sub_le (G k) (G k-F k)
    rw [sub_sub_cancel,norm_sub_rev] at ht
    have he := hdiff k hk θ
    change 2*‖F k-G k‖≤A at he
    have hlen : ‖F k‖≤‖G k‖+A/2 := by linarith only [ht,he]
    have hs := pow_le_pow_left₀ (norm_nonneg _) hlen 2
    nlinarith only [hs,sq_nonneg (‖G k‖-A/2)]
  have hsum := sum_le_sum hrow
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at hsum
  have h := havg θ
  change 4*(∑k∈K,‖G k‖^2)≤((N/H+1:ℕ):ℝ)*A^2 at h
  change (∑k∈K,‖F k‖^2)≤((N/H+1:ℕ):ℝ)*A^2
  simp only [K,card_range] at hsum h ⊢
  linarith only [hsum,h]

/-- The actual linear or ordered two-factor input after the common smoothing
projection, including the presieve and the physical shift on the frozen box. -/
noncomputable def chenProjectedCramerInput (N : ℕ) (a : ℝ) (tri pre : Bool) (m : ℕ) : ℂ :=
  let ρ := a^3
  let I := Ioc (N/2) N
  let R := ⌈(N:ℝ)^ρ⌉₊
  let P := ⌈(N:ℝ)^a⌉₊
  let T := N/R^4
  let K := shortArcKernel (R^2) T (smoothDenominator R)
  let x := modelArgument tri m
  let V := (commonSwitchWeight N a tri x:ℂ)*shortIntervalHighpass T I K (commonSwitchInput N a tri) x-
    shortIntervalHighpass T I K (fun j=>(cramer P j:ℂ)) x
  (if x∈I then V else 0)*(paperPreSieve N a pre (preArgument tri m):ℂ)

def ChenShortProjectedSpectrum : Prop :=
  ∃ A : ℝ,0<A ∧ ∀ {a : ℝ},0<a → a≤ A → ∀ᶠ N : ℕ in atTop,
    ∀ tri pre : Bool,(tri=false ∨ pre=true) →
    let H := chenRootBlock N
    ∀θ : ℝ,4*(∑k∈range (N/H+1),‖fourierOn (shortFourierBlock N H k) (chenProjectedCramerInput N a tri pre) θ‖^2)≤
      ((N/H+1:ℕ):ℝ)*((H:ℝ)*(N:ℝ)^(-a^3/20))^2

theorem chen_short_cramer_spectrum_of_projection (hyp : ChenShortProjectedSpectrum) : ChenShortCramerSpectrum := by
  obtain ⟨A,hA,harm⟩ := hyp
  refine ⟨min A (1/60),lt_min hA (by norm_num),?_⟩
  intro a ha haA
  have ha' : a<1/30 := (haA.trans (min_le_right ..)).trans_lt (by norm_num)
  let ρ := a^3
  have hρ : 0<ρ := pow_pos ha 3
  have hex : 0<9*ρ/20 := by positivity
  filter_upwards [harm ha (haA.trans (min_le_left ..)),local_genuine_presieve_fixed_block ha ha',
    ((tendsto_rpow_atTop hex).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 8,
    eventually_ge_atTop (1:ℕ)] with N hU happrox hscale hN
  intro ρ' R P I tri pre hcase f E₀ E F
  let H := chenRootBlock N
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  have hH : 0<H := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hn _)
  apply chen_window_energy_of_fixed_spectrum hH
  apply chen_fixed_spectrum_of_uniform_error (g:=chenProjectedCramerInput N a tri pre) (hU tri pre hcase)
  intro k _ θ
  have hroot : (N:ℝ)^(1/2:ℝ)≤ H := Nat.le_ceil _
  have hh := happrox tri pre H hroot k θ
  change ‖fourierOn (shortFourierBlock N H k) F θ-
    fourierOn (shortFourierBlock N H k) (chenProjectedCramerInput N a tri pre) θ‖≤ 4*H*(N:ℝ)^(-ρ/2) at hh
  have hs := mul_le_mul_of_nonneg_right hscale (Real.rpow_nonneg hn.le (-ρ/2))
  change 8*(N:ℝ)^(-ρ/2)≤ (N:ℝ)^(9*ρ/20)*(N:ℝ)^(-ρ/2) at hs
  rw [←Real.rpow_add hn,show 9*ρ/20+-ρ/2= -ρ/20 by ring] at hs
  linarith only [hh,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) H)]

theorem chen_main_comparison_of_fixed_spectrum (hyp : ChenShortMainSpectrum) :
    ChenShortMainComparison (fun a=>7*a^4/64000) := by
  intro a ha ha'

  classical
  let b := a^4
  let ρ := b/320
  have hb : 0 < b := pow_pos ha _
  have hb' : b ≤ 1 := pow_le_one₀ ha.le (by linarith)
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hsmall : ρ/200 ≤ 1/40 := by dsimp only [ρ]; linarith
  have hγ' : a^4 ≤ 1/10 := (pow_le_pow_left₀ ha.le ha' 4).trans (by norm_num)
  filter_upwards [hyp ha ha',chen_spectral_absorb hρ,main_level_geometry ha ha',chen_main_pointwise ha ha',
    switched_pointwise a a (by linarith) ha,square_error_convolution,square_error_amplitude,
    multiplier_height ha ha',raw_surrogate_height ha ha',proper_power_mass_sharp (by norm_num : (0:ℝ) < 1/10),
    frozen_test_subpower hb hb' (by positivity : 0 < ρ/200) 1,eventually_ge_atTop (32:ℕ)]
    with N hFour hconst hgeom hstart hswitch hsquare hsquare₀ hmult hraw hpp htest hN
  intro h _ P hh start W hroot hWN
  let Y := modelLevel b N
  let Z := modelLevel (1/10) N
  let Z' := modelLevel (1/6) N
  let A := paperCutoff N
  let B := ⌈(N:ℝ)^(1/3-a)⌉₊
  let D := chenLevel N a
  let D' := ⌈(N:ℝ)^(3/10:ℝ)⌉₊
  have hn₁ : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hpN := zero_lt_one.trans_le hn₁
  have hB : B ≤ N+1 := (Nat.ceil_le.mpr (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith : 1/3-a ≤ 1)) : B ≤ N).trans (Nat.le_succ _)
  have hZV : Z ≤ Z' := Nat.sub_le_sub_right (Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num : (1/10:ℝ) ≤ 1/6))) 1
  have hvalid (n : ℕ) (hn : inWindow N n) : |h n| ≤ (N:ℝ)^(ρ/200) := by
    apply (hh n hn).2.trans; simpa only [one_mul] using htest n hn
  have h₄₀ (n : ℕ) (hn : inWindow N n) := (hvalid n hn).trans (Real.rpow_le_rpow_of_exponent_le hn₁ hsmall)
  have h₂₀ (n : ℕ) (hn : inWindow N n) := (h₄₀ n hn).trans (Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num : (1/40:ℝ) ≤ 1/20))
  have hW : 0<W := by exact_mod_cast (Real.rpow_pos_of_pos hpN (1/2:ℝ)).trans_le hroot
  obtain ⟨E,hE,herr⟩ := chen_local_sqrt_spectral_exceptions (by omega : 0<N) hroot hWN hFour h hvalid start
  refine ⟨E,?_,?_⟩
  · simpa only [ρ,b,show 7*(a^4/320)/200=7*a^4/64000 by ring] using hE.trans (hconst W)
  intro m hwin hm h₆ hout
  have hmN : N ≤ m := by have h := (mem_Icc.mp hm).1; change (5*N+3)/4 ≤ m at h; omega
  let L := (N:ℝ)^(-(a^4)/32000)
  let G := (m:ℝ)*(paperSeries m+1)
  have hser : 1 ≤ paperSeries m+1 := by linarith only [singularConstant_pos.le.trans (paperSeries_floor h₆)]
  have hGN : (N:ℝ) ≤ G := (by exact_mod_cast hmN : (N:ℝ) ≤ m).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hser)
  have hG₀ := hpN.le.trans hGN
  have hL : 0 ≤ L := Real.rpow_nonneg hpN.le _
  have hbound {r : ℝ} (hr : r ≤ 1-b/32000) : (N:ℝ)^r ≤ L*G := by
    apply (Real.rpow_le_rpow_of_exponent_le hn₁ hr).trans
    rw [show (1-b/32000)=(-(a^4)/32000)+1 by dsimp only [b]; ring,Real.rpow_add hpN,Real.rpow_one]
    exact mul_le_mul_of_nonneg_left hGN hL
  have hmain := (abs_le.mp (herr m hwin hm h₆ hout)).1
  change -((N:ℝ)^(-ρ/100)*(m:ℝ)*(paperSeries m+1)) ≤ boxConv N (mainDefect N a) h m at hmain
  have heR : -ρ/100= -(a^4)/32000 := by dsimp only [ρ,b]; ring
  rw [heR,mul_assoc] at hmain
  have hsq := (abs_le.mp (hsquare h h₄₀ m hm)).2
  have hsq' : boxConv N (squareError N) h m ≤ L*G := by
    rw [mul_assoc] at hsq
    exact hsq.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn₁ (by dsimp only [b] at hb'; linarith only [hb'] : -(1/100:ℝ) ≤ -(a^4)/32000)) hG₀)
  let bad := fun n : ℕ => if n∈properPowers N then ArithmeticFunction.vonMangoldt n*|primeMultiplier N a n| else 0
  let edge := fun n : ℕ => if N < n+2 then |rawSurrogate N a n| else 0
  have hpos (n : ℕ) (hn : inWindow N n) : rawSurrogate N a n+mainDefect N a n ≤ normalizedChen N n+squareError N n+bad n+edge n := by
    have hn₀ : 0 < n := by have := hn.1; omega
    have hb₀ : 0 ≤ bad n := by
      by_cases h : n∈properPowers N
      · rw [show bad n=ArithmeticFunction.vonMangoldt n*|primeMultiplier N a n| from if_pos h]
        exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (abs_nonneg _)
      · rw [show bad n=0 from if_neg h]
    by_cases hnu : n+2 ≤ N
    · rw [main_defect_identity a n hnu hB]
      let Dp := fun p => max (Z+1) (slabLevel N a (Nat.log 2 p))
      have hcut (p : ℕ) (_ : A ≤ p) (_ : p < B) : Z < Dp p := (Nat.lt_succ_self _).trans_le (le_max_left ..)
      obtain ⟨hzD,hz'D,_,_,_,_,_,_,_,_,hsl⟩ := hgeom
      have hst := hstart D D' D (hZV.trans_lt hzD) hz'D hzD Dp hcut n hn.1 hnu
      have hDp (p : ℕ) (hm : p∈midFactors A B (n+2)) : Dp p=slabLevel N a (Nat.log 2 p) := by
        have hpr := Nat.prime_of_mem_primeFactors (mem_filter.mp hm).1
        have hpN : p ≤ N := by have h := (mem_filter.mp hm).2.2; omega
        have hsp : p∈slabPrimes N a := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.two_le,hpN⟩,hpr⟩,(mem_filter.mp hm).2⟩
        exact max_eq_right (hsl _ (mem_image_of_mem _ hsp)).1
      have hei : chenPositiveMain Y Z A B D Dp (n+2)=chenPositiveMain Y Z A B D (fun p => slabLevel N a (Nat.log 2 p)) (n+2) := by
        unfold chenPositiveMain; rw [sum_congr rfl (fun p hp => by rw [hDp p hp])]
      let w := if n.Prime then ArithmeticFunction.vonMangoldt n else 0
      let v := switchedCost a*paperPreSieve N a true n*bandRosserWeight Y Z' D true n*tripleLambda N a (n+2)
      change w*paperPreSieve N a true (n+2)*chenPositiveMain Y Z A B D Dp (n+2)-v+
        w*(paperPreSieve N a false (n+2)-paperPreSieve N a true (n+2))*bandRosserWeight Y Z D' true (n+2) ≤ _ at hst
      rw [hei] at hst
      have hew : ArithmeticFunction.vonMangoldt n*primeMultiplier N a n ≤ w*primeMultiplier N a n+bad n := by
        by_cases hp : n.Prime
        · dsimp only [w]; rw [if_pos hp]; exact le_add_of_nonneg_right hb₀
        · dsimp only [w]; rw [if_neg hp,zero_mul,zero_add]
          by_cases hpp : IsPrimePow n
          · have hmem : n∈properPowers N := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hn.2),hpp,hp⟩
            rw [show bad n=ArithmeticFunction.vonMangoldt n*|primeMultiplier N a n| from if_pos hmem]
            exact mul_le_mul_of_nonneg_left (le_abs_self _) ArithmeticFunction.vonMangoldt_nonneg
          · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp,zero_mul]; exact hb₀
      have hwstart : w*primeMultiplier N a n-v ≤ chenSwitched N a a n := by
        change w*(paperPreSieve N a true (n+2)*chenPositiveMain Y Z A B D (fun p => slabLevel N a (Nat.log 2 p)) (n+2)+
          (paperPreSieve N a false (n+2)-paperPreSieve N a true (n+2))*bandRosserWeight Y Z D' true (n+2))-v≤_
        linarith only [hst]
      change _-v ≤ _+_+_+_
      rw [show edge n=0 from if_neg (not_lt.mpr hnu),add_zero]
      linarith only [hew,hwstart,hswitch n]
    · have hF := mul_nonneg (normalizer_nonneg N) (boxWeight_nonneg N n)
      simp only [mainDefect,if_neg hnu,add_zero,show edge n=|rawSurrogate N a n| from if_pos (lt_of_not_ge hnu)]
      change 0 ≤ normalizedChen N n at hF; linarith only [hF,(hsquare₀ n).1,hb₀,le_abs_self (rawSurrogate N a n)]
  have htot := boxConv_mono_left (m:=m) hpos (fun n hn => (hh n hn).1)
  have hlin (f g : ℕ → ℝ) : boxConv N (fun n => f n+g n) h m=boxConv N f h m+boxConv N g h m := by
    rw [boxConv_on_overlap,boxConv_on_overlap,boxConv_on_overlap,←sum_add_distrib]
    apply sum_congr rfl; intro n _; ring
  rw [hlin (rawSurrogate N a) (mainDefect N a),
    hlin (fun n=>normalizedChen N n+squareError N n+bad n) edge,
    hlin (fun n=>normalizedChen N n+squareError N n) bad,
    hlin (normalizedChen N) (squareError N)] at htot
  let V := overlap N m
  have hwin (n : ℕ) (hn : n∈V) : inWindow N n ∧ inWindow N (m-n) := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp hn; change max (N/2+1) (m-N) ≤ n at hl; change n ≤ min N (m-(N/2+1)) at hu
    dsimp only [inWindow]; omega
  let Zs := (N:ℝ)^(1/20:ℝ)
  have hZs := Real.rpow_nonneg hpN.le (1/20:ℝ)
  have hbad : boxConv N bad h m ≤ L*G := by
    let T := V.filter (·∈properPowers N)
    have ht : T⊆properPowers N := fun p hp => (mem_filter.mp hp).2
    rw [boxConv_on_overlap]
    have he : (∑ n∈V,bad n*h (m-n))=∑ n∈T,bad n*h (m-n) := by
      symm; apply sum_subset (filter_subset ..); intro p hp hout
      rw [show bad p=0 from if_neg (fun hm => hout (mem_filter.mpr ⟨hp,hm⟩)),zero_mul]
    rw [he]
    have hr (n : ℕ) (hn : n∈T) : bad n*h (m-n) ≤ Real.log N*(Zs*Zs) := by
      have hw := hwin n (mem_filter.mp hn).1
      have hn₀ : 0 < n := by have := hw.1.1; omega
      have hΛ := ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hn₀ : (0:ℝ) < n) (by exact_mod_cast hw.1.2 : (n:ℝ) ≤ N))
      rw [show bad n=ArithmeticFunction.vonMangoldt n*|primeMultiplier N a n| from if_pos (ht hn),mul_assoc]
      exact mul_le_mul hΛ (mul_le_mul (hmult n hw.1) ((le_abs_self _).trans (h₂₀ _ hw.2)) (hh _ hw.2).1 hZs) (mul_nonneg (abs_nonneg _) (hh _ hw.2).1) (Real.log_natCast_nonneg _)
    apply (sum_le_sum hr).trans
    rw [sum_const,nsmul_eq_mul,←mul_assoc]
    have hc := mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card ht : (T.card:ℝ) ≤ (properPowers N).card) (Real.log_natCast_nonneg N)
    apply (mul_le_mul_of_nonneg_right (hc.trans hpp) (mul_nonneg hZs hZs)).trans
    change (N:ℝ)^(1/2+1/10:ℝ)*((N:ℝ)^(1/20:ℝ)*(N:ℝ)^(1/20:ℝ))≤L*G
    rw [←Real.rpow_add hpN,←Real.rpow_add hpN]; exact hbound (by linarith only [hb'])
  have hedge : boxConv N edge h m ≤ 2*(L*G) := by
    rw [boxConv_on_overlap]
    let T := V.filter (fun n => N < n+2)
    have he : (∑ n∈V,edge n*h (m-n))=∑ n∈T,edge n*h (m-n) := by
      symm; apply sum_subset (filter_subset ..); intro n hn hnot
      rw [show edge n=0 from if_neg (fun h => hnot (mem_filter.mpr ⟨hn,h⟩)),zero_mul]
    rw [he]; have hT : T⊆Ioc (N-2) N := by
      intro n hn; have hw := (hwin n (mem_filter.mp hn).1).1.2; have hl := (mem_filter.mp hn).2
      exact mem_Ioc.mpr ⟨by omega,hw⟩
    have hc : T.card ≤ 2 := (card_le_card hT).trans (by rw [Nat.card_Ioc]; omega)
    have hrow (n : ℕ) (hn : n∈T) : edge n*h (m-n) ≤ Zs*Zs := by
      have hw := hwin n (mem_filter.mp hn).1; rw [show edge n=|rawSurrogate N a n| from if_pos (mem_filter.mp hn).2]
      exact mul_le_mul (hraw n hw.1) ((le_abs_self _).trans (h₂₀ _ hw.2)) (hh _ hw.2).1 hZs
    apply (sum_le_sum hrow).trans
    rw [sum_const,nsmul_eq_mul]; apply mul_le_mul (by exact_mod_cast hc) _ (mul_nonneg hZs hZs) (by norm_num)
    change (N:ℝ)^(1/20:ℝ)*(N:ℝ)^(1/20:ℝ)≤L*G
    rw [←Real.rpow_add hpN]; exact hbound (by linarith only [hb'])
  change _ ≤ _+6*L*(m:ℝ)*(paperSeries m+1)
  dsimp only [G] at *; linarith only [htot,hmain,hsq',hbad,hedge,mul_nonneg hL hG₀]


theorem chen_short_presieve_of_fixed_spectrum (hyp : ChenShortCramerSpectrum) :
    ∃ a₀ : ℝ,0<a₀ ∧ ∀ a : ℝ,0<a → a≤a₀ → ∀ᶠ N : ℕ in atTop,∀ tri upper : Bool,(tri=false ∨ upper=true) → ∀ h : ℕ → ℝ,
    (∀ n,inWindow N n → |h n| ≤ paperPreSieve N a true n*paperPreSieve N a true (n+2)) →
    ∀ start W : ℕ,(N:ℝ)^(1/2:ℝ)≤W → W≤2*N → ∃ B : Finset ℕ,(B.card:ℝ)≤(W:ℝ)*(N:ℝ)^(-(7*a^3/200)) ∧ ∀ m∈Icc start (start+W), m∈boxTargets N →m % 6=4 → m∉B →
    |boxConv N (presievedGap N a tri upper) h m|≤2*Real.exp (-1/(2*a))*(m:ℝ)*(paperSeries m+1) := by
  classical
  obtain ⟨A,C,hA,hC,hcore⟩ := original_variable_model
  obtain ⟨D,J,hD,hcorr⟩ := beta_spectral_correlation
  obtain ⟨B₀,hB₀,habs⟩ := absorb_sieve_polynomial (mul_pos hC hD) J
  obtain ⟨A₁,hA₁,hfLocal⟩ := hyp
  let a₀ := min (min A A₁) (min B₀ (1/20200))
  refine ⟨a₀,lt_min (lt_min hA hA₁) (lt_min hB₀ (by norm_num)),?_⟩; intro a ha ha'
  have h₁ : a≤A := ha'.trans ((min_le_left ..).trans (min_le_left ..))
  have h₁' : a≤A₁ := ha'.trans ((min_le_left ..).trans (min_le_right ..))
  have habsA : a≤B₀ := ha'.trans ((min_le_right ..).trans (min_le_left ..))
  have h₃ : a≤1/20200 := ha'.trans ((min_le_right ..).trans (min_le_right ..))
  let ρ := a^3
  have hρ : 0<ρ := by dsimp only [ρ]; positivity
  filter_upwards [hfLocal ha h₁',chen_spectral_absorb hρ,hcore a ha h₁,hcorr a ha h₃,beta_sieve_height ha (by linarith) (show 0<ρ/400 by linarith),
    ((tendsto_rpow_atTop (show 0<ρ/100 by linarith)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (Real.exp (1/(2*a))),
    eventually_ge_atTop (16:ℕ)] with N hlocal hconst hf hsum hheight hsmall hN
  intro tri upper hcase h hh start W hroot hWN
  let I := Ioc (N/2) N
  let P := ⌈(N:ℝ)^a⌉₊
  let R := ⌈(N:ℝ)^ρ⌉₊
  let f := rawModelDifference N a P tri
  let E₀ := smoothedWeight (R^2) (N/R^4) (smoothDenominator R) I (roughModelDifference N a P tri)
  let E := fun n => if n∈I then E₀ n else 0
  let s := fun n => paperPreSieve N a upper (preArgument tri n)
  let F := fun n => (f (modelArgument tri n)-E (modelArgument tri n))*(s n:ℂ)
  let G := fun n => (E (modelArgument tri n)*(s n:ℂ)).re
  let Ω := paperPreSieve N a true
  let Z := fun n => spectralSieve R (modelArgument tri n)
  have hn : 0<N := by omega
  have hr : 2≤R := by
    have h := Real.one_lt_rpow (by exact_mod_cast (by omega : 1<N) : (1:ℝ)<N) hρ
    exact_mod_cast h.trans_le (Nat.le_ceil _)
  have hZ₀ (n : ℕ) : 0≤Z n := mul_nonneg (mul_nonneg (norm_positive _).le (Nat.cast_nonneg _))
    (MeasureTheory.integral_nonneg (fun ξ => mul_nonneg (norm_nonneg _) (gain_product_bounds hr ξ _).1))
  have htest (n : ℕ) (hn' : inWindow N n) : |h n|≤(N:ℝ)^(ρ/200) := by
    obtain ⟨hl,hu⟩ := hn'
    have hp := hheight true n (by omega) (by omega)
    have hq := hheight true (n+2) (by omega) (by omega)
    apply (hh n ⟨hl,hu⟩).trans
    apply (le_abs_self _).trans; rw [abs_mul]
    apply (mul_le_mul hp hq (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg N) _)).trans_eq
    rw [←Real.rpow_add (by exact_mod_cast hn : (0:ℝ)<N)]; congr 1; ring
  obtain ⟨hfour,hE⟩ := hf tri upper
  have hW : 0<W := by exact_mod_cast (Real.rpow_pos_of_pos (by exact_mod_cast hn : 0<(N:ℝ)) (1/2:ℝ)).trans_le hroot
  obtain ⟨B,hB,hB'⟩ := chen_local_sqrt_spectral_exceptions hn hroot hWN (hlocal tri upper hcase) h htest start
  refine ⟨B,hB.trans (hconst W),?_⟩; intro m hwin hm h₆ hnot
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp hm
  change (5*N+3)/4 ≤ m at hlo; change m≤7*N/4 at hhi
  have hNm : N ≤ m := by omega
  have hmN : m≤2*N := by omega
  have hps := singularConstant_pos.le.trans (paperSeries_floor h₆)
  have hpoint (n : ℕ) : |G n|≤C*Real.exp (-1/a)*Z n*|s n| := by
    apply (Complex.abs_re_le_norm ..).trans; rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hE (modelArgument tri n)) (abs_nonneg _)
  let U := ∑ n∈overlap N m,Z n*|s n| * |Ω (m-n)| * |Ω (m-n+2)|
  have hc : U ≤ D*(1/a)^J*(N:ℝ)*(paperSeries m+1) := by
    cases tri
    · exact hsum m h₆ hmN 0 ![true,upper,true,true]
    · exact hsum m h₆ hmN 1 ![true,upper,true,true]
  have hG : |boxConv N G h m|≤C*Real.exp (-1/a)*U := by
    rw [boxConv_on_overlap]; apply (abs_sum_le_sum_abs ..).trans
    dsimp only [U]; rw [mul_sum]; apply sum_le_sum; intro n hn'
    obtain ⟨hl,hu⟩ := mem_Icc.mp hn'
    change max (N/2+1) (m-N)≤n at hl; change n ≤ min N (m-(N/2+1)) at hu
    have hwin : inWindow N (m-n) := by dsimp [inWindow]; omega
    have ha' := (hh (m-n) hwin).trans (le_abs_self _); rw [abs_mul] at ha'
    rw [abs_mul]
    have hg₀ := mul_nonneg (mul_nonneg (mul_nonneg hC.le (Real.exp_pos (-1/a)).le) (hZ₀ n)) (abs_nonneg (s n))
    exact (mul_le_mul (hpoint n) ha' (abs_nonneg _) hg₀).trans_eq (by dsimp only [Ω]; ring)
  have he (n : ℕ) : presievedGap N a tri upper n=(F n).re+G n := by
    change (f (modelArgument tri n)).re*s n=_
    dsimp only [F,G]; rw [←Complex.add_re,←add_mul,sub_add_cancel]; simp
  have hsum' : boxConv N (presievedGap N a tri upper) h m=boxConv N (fun n => (F n).re) h m+boxConv N G h m := by
    simp only [boxConv_on_overlap,he,add_mul,sum_add_distrib]
  have hcore' := hB' m hwin hm h₆ hnot
  have hfreq : (N:ℝ)^(-ρ/100)≤Real.exp (-1/(2*a)) := by
    rw [show -ρ/100=-(ρ/100) by ring,Real.rpow_neg (Nat.cast_nonneg N),show -1/(2*a)=-(1/(2*a)) by ring,Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) hsmall
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfreq (Nat.cast_nonneg (α:=ℝ) m)) (by linarith : 0≤paperSeries m+1)
  have h₂ := hG.trans (mul_le_mul_of_nonneg_left hc (by positivity))
  have he' := (habs a ha habsA)
  have h₃ := mul_le_mul he' (by exact_mod_cast hNm : (N:ℝ) ≤ m) (Nat.cast_nonneg _) (Real.exp_pos _).le
  have h₄ := mul_le_mul_of_nonneg_right h₃ (by linarith : 0≤paperSeries m+1)
  rw [hsum']; apply (abs_add_le ..).trans
  linarith only [hcore',h₁,h₂,h₄]
theorem chen_cramer_comparison_of_fixed_spectrum (hyp : ChenShortCramerSpectrum) :
    ChenShortCramerComparison (fun a=>7*a^4/64000) := by
  classical
  obtain ⟨A,hA,hmodel⟩ := chen_short_presieve_of_fixed_spectrum hyp
  obtain ⟨K,hK,htr⟩ := truncate_frozen_test
  refine ⟨min A (1/40200),2*(1+K),lt_min hA (by norm_num),by positivity,?_⟩
  intro a ha ha'
  have ha₁ := ha'.trans (min_le_right ..)
  have ha₂ : a ≤ 1 := by linarith
  have hpow : 1 ≤ (1/a)^8 := one_le_pow₀ ((one_le_div ha).mpr ha₂)
  let T := 1+K*(1/a)^8
  have hT : 0 < T := by dsimp only [T]; positivity
  have hT' : T ≤ (1+K)*(1/a)^8 := by dsimp only [T]; linarith only [hpow]
  filter_upwards [hmodel a ha (ha'.trans (min_le_left ..)),htr a ha (by linarith) 1,
    beta_sieve_height ha ha₂ (by norm_num : (0:ℝ) < 1/40),model_edge_height ha (by linarith) (by norm_num : (0:ℝ) < 1/40),
    (model_level_bounds (pow_pos ha 4)).1.eventually_ge_atTop 3,eventually_ge_atTop (8:ℕ)]
    with N hmain htr hpre hraw hY hN
  let Y := modelLevel (a^4) N
  let P := ⌈(N:ℝ)^a⌉₊
  have hnN : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hP : P ≤ N := Nat.ceil_le.mpr (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hnN ha₂)
  have hcut : modelLevel a N+1=P := Nat.sub_add_cancel (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (zero_lt_one.trans_le hnN) _))
  intro tri pre hcase h _ hh start W hroot hWN
  let F := presievedGap N a tri pre
  let h₀ := fun n => if n∈properPowers N then 0 else h n
  have hv (n : ℕ) (hn : inWindow N n) : |h n| ≤ max |normalizedChen N n| |1*cramer (Y+1) n*cramer (Y+1) (n+2)| := by
    simpa only [one_mul,Y,pairModel] using hh n hn
  have htr' := htr h hv
  have hsize (n : ℕ) (hn : inWindow N n) : |F n| ≤ (N:ℝ)^(1/20:ℝ) := by
    obtain ⟨hl,hu⟩ := hn
    have hm : modelArgument tri n∈Ioc (N/2) (N+2) := by cases tri <;> dsimp [modelArgument] <;> apply mem_Ioc.mpr <;> omega
    have hp : 0 < preArgument tri n ∧ preArgument tri n ≤ 2*N := by cases tri <;> dsimp [preArgument] <;> omega
    have h₁ := (Complex.abs_re_le_norm _).trans (hraw P hP tri _ hm)
    have h₂ := hpre pre _ hp.1 hp.2
    change |(rawModelDifference N a P tri (modelArgument tri n)).re*paperPreSieve N a pre (preArgument tri n)| ≤ _
    rw [abs_mul]; apply (mul_le_mul h₁ h₂ (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg N) _)).trans_eq
    rw [←Real.rpow_add (by exact_mod_cast (by omega : 0 < N) : (0:ℝ) < N)]; norm_num
  have ht (n : ℕ) (hn : inWindow N n) :
      |h₀ n/T| ≤ paperPreSieve N a true n*paperPreSieve N a true (n+2) := by
    rw [abs_div,abs_of_pos hT,div_le_iff₀ hT]
    have h₀' := htr'.1 n hn
    have hn₀ : 0 < n := by have := hn.1; omega
    have h₁ := (presieve_model_sandwich hn₀ (N:=N) (a:=a) hY).2
    have h₂ := (presieve_model_sandwich (by omega : 0 < n+2) (N:=N) (a:=a) hY).2
    have hprod := mul_le_mul h₁ h₂ (cramer_bounds _ _).1 ((cramer_bounds _ _).1.trans h₁)
    simp only [abs_one] at h₀'
    exact h₀'.trans ((mul_le_mul_of_nonneg_left hprod hT.le).trans_eq (mul_comm ..))
  obtain ⟨E,hE,hclose⟩ := hmain tri pre hcase (fun n => h₀ n/T) ht start W hroot hWN
  have hpow₄ : a^4≤a^3 := pow_le_pow_of_le_one ha.le ha₂ (by decide)
  refine ⟨E,hE.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnN (by linarith only [hpow₄,pow_nonneg ha.le 3])) (Nat.cast_nonneg _)),?_⟩
  intro m hwin hm h6 hnot
  have hbase := hclose m hwin hm h6 hnot
  have hlin : boxConv N F (fun n => h₀ n/T) m=T⁻¹*boxConv N F h₀ m := by
    simpa only [div_eq_inv_mul] using box_scalar_right N m T⁻¹ F h₀
  rw [hlin,abs_mul,abs_of_pos (inv_pos.mpr hT),inv_mul_eq_div,div_le_iff₀ hT] at hbase
  have hrem := htr'.2 F hsize m
  have hid (n : ℕ) : F n=rawPair N a tri pre n-roughPair N a tri pre n := by
    cases tri <;> dsimp only [F,presievedGap,rawModelDifference,rawPair,roughPair,modelArgument,preArgument] <;>
      simp only [hcut,Bool.false_eq_true,ite_false,ite_true,Complex.ofReal_re,P] <;> ring
  have he : boxConv N F h m=boxConv N (rawPair N a tri pre) h m-boxConv N (roughPair N a tri pre) h m := by
    rw [←box_sub_left]; exact congrArg (fun f => boxConv N f h m) (funext hid)
  rw [←he]; have herr := abs_sub_le (boxConv N F h m) (boxConv N F h₀ m) 0
  simp only [sub_zero] at herr
  have hS : 0 ≤ paperSeries m+1 := by linarith only [singularConstant_pos.le.trans (paperSeries_floor h6)]
  have hcmp := mul_le_mul_of_nonneg_left hT' (show 0 ≤ 2*Real.exp (-1/(2*a))*(m:ℝ)*(paperSeries m+1) by positivity)
  linarith only [herr,hrem,hbase,hcmp]


theorem chen_weak_boxes_of_fixed_spectra (hmain : ChenShortMainSpectrum) (hcramer : ChenShortCramerSpectrum) :
    ∃ δ C : ℝ,0<δ ∧ δ<1 ∧ 0<C ∧ ∃ T : ℕ,∀ N≥T,∀ s H : ℕ,(N:ℝ)^(1/2:ℝ)≤H → H≤2*N →
    (((weakBox N)∩Icc s (s+H)).card:ℝ)≤C*(H:ℝ)*(N:ℝ)^(-δ) :=
  chen_short_weak_boxes_of_two_comparisons (fun a=>7*a^4/64000) (fun ha _=>by positivity)
    (chen_main_comparison_of_fixed_spectrum hmain) (chen_cramer_comparison_of_fixed_spectrum hcramer)

/-- Two mean-square estimates at the single block length ⌈√N⌉ suffice for the frozen conclusion. -/
theorem chen_short_target_of_projected_spectra (hmain : ChenShortMainSpectrum)
    (hprime : ChenShortProjectedSpectrum) : by
  classical
  let chen := fun p : ℕ => Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2
  let good := fun n : ℕ => ∃ p q : ℕ, chen p ∧ chen q ∧ p+q=n
  exact ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X → ∀ H : ℕ, X ≤ H^2 → H ≤ X →
    (((Finset.Icc X (X+H)).filter (fun n => n%6=4 ∧ ¬good n)).card:ℝ) ≤ (H:ℝ)^(1-δ) := by
  classical
  obtain ⟨δ,C,hδ,hδ',hC,T,hbox⟩ := chen_weak_boxes_of_fixed_spectra hmain
    (chen_short_cramer_spectrum_of_projection hprime)
  apply Conjectures.Goldbach.ChenBoxTransfer.frozen_short_target_of_weak_boxes hδ hδ' hC.le
  filter_upwards [eventually_ge_atTop T] with N hN
  intro s H hsq hHN
  have hroot : (N:ℝ)^(1/2:ℝ)≤H := by
    rw [←Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _,by exact_mod_cast hsq⟩
  exact hbox N hN s H hroot hHN

theorem chen_short_fourier_blocks_middle_lags (N H D : ℕ) (hH : 0<H) (f : ℕ→ℂ) (θ : ℝ) :
    (∑k∈range (N/H+1),‖fourierOn (shortFourierBlock N H k) f θ‖^2)≤
      (2*(D:ℝ)+1)*(∑k∈range (N/H+1),∑n∈shortFourierBlock N H k,‖f n‖^2)+
      ∑d∈(Ioo (-(H:ℤ)) (H:ℤ)).filter (fun d=>(D:ℤ) < |d|),
        ‖chenBlockLag (range (N/H+1)) (shortFourierBlock N H) f d‖ := by
  apply chen_block_fourier_middle_lags (a:=fun k=>k*H)
  intro k _ n hn
  have hk : n/H=k := (mem_filter.mp hn).2
  have hl := Nat.div_mul_le_self n H
  have hu := Nat.lt_mul_div_succ n hH
  rw [hk] at hl hu
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm H k] at hu
  exact ⟨hl,hu⟩



/-- All shifts up to B*N^(-ρ/4)/8 cost at most half the common-frequency
budget when the input is bounded by N^(ρ/40). -/
theorem chen_short_lag_budget {ρ : ℝ} (hρ : 0<ρ) (hρ' : ρ≤1) :
    ∀ᶠ N : ℕ in atTop,∀ B : ℕ,(N:ℝ)^(1/2:ℝ)≤B →
      let D := ⌊(B:ℝ)*(N:ℝ)^(-ρ/4)/8⌋₊
      2*(2*(D:ℝ)+1)*(B:ℝ)*((N:ℝ)^(ρ/40))^2≤((B:ℝ)*(N:ℝ)^(-ρ/20))^2 := by
  have hex : 0<1/2-ρ/4 := by linarith
  filter_upwards [((tendsto_rpow_atTop hex).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 4,
    eventually_ge_atTop (1:ℕ)] with N hlarge hN
  intro B hB D
  have hn : (1:ℝ)≤N := by exact_mod_cast hN
  have hx := zero_lt_one.trans_le hn
  let T := (B:ℝ)*(N:ℝ)^(-ρ/4)
  have hT₀ : 0≤T := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hx.le _)
  have hT : 4≤T := by
    change 4≤(N:ℝ)^(1/2-ρ/4) at hlarge
    rw [show (1/2-ρ/4:ℝ)=1/2+(-ρ/4) by ring,Real.rpow_add hx] at hlarge
    exact hlarge.trans (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg hx.le _))
  have hD : (D:ℝ)≤T/8 := Nat.floor_le (by positivity)
  have hsize : 2*(2*(D:ℝ)+1)≤T := by linarith only [hT,hD]
  calc _ ≤ T*(B:ℝ)*((N:ℝ)^(ρ/40))^2 := mul_le_mul_of_nonneg_right
             (mul_le_mul_of_nonneg_right hsize (Nat.cast_nonneg _)) (sq_nonneg _)
       _ = (B:ℝ)^2*(N:ℝ)^(-ρ/5) := by
             dsimp only [T]
             rw [←Real.rpow_mul_natCast hx.le,show (-ρ/5:ℝ)= -ρ/4+(ρ/40)*(2:ℕ) by push_cast;ring,Real.rpow_add hx]
             ring
       _ ≤ (B:ℝ)^2*(N:ℝ)^((-ρ/20)*(2:ℕ)) := mul_le_mul_of_nonneg_left
             (Real.rpow_le_rpow_of_exponent_le hn (by push_cast;linarith)) (sq_nonneg _)
       _ = _ := by rw [Real.rpow_mul_natCast hx.le,mul_pow]


noncomputable def chenLagCutoff (N B : ℕ) (ρ : ℝ) : ℕ :=
  ⌊(B:ℝ)*(N:ℝ)^(-ρ/4)/8⌋₊

/-- Only correlations at shifts between the cutoff and one block length remain. -/
def ChenMiddleLagBound (N B : ℕ) (ρ : ℝ) (f : ℕ→ℂ) : Prop :=
  let K := range (N/B+1)
  let D := chenLagCutoff N B ρ
  2*(∑d∈(Ioo (-(B:ℤ)) (B:ℤ)).filter (fun d=>(D:ℤ)< |d|),
    ‖chenBlockLag K (shortFourierBlock N B) f d‖)≤
    ((N/B+1:ℕ):ℝ)*((B:ℝ)*(N:ℝ)^(-ρ/20))^2

theorem chen_fixed_spectrum_from_middle_lags {N B : ℕ} (hB : 0<B) {ρ : ℝ} (f : ℕ→ℂ)
    (hsize : ∀ n∈Ioc (N/2) N,‖f n‖≤(N:ℝ)^(ρ/40))
    (hshort : 2*(2*((chenLagCutoff N B ρ:ℕ):ℝ)+1)*(B:ℝ)*((N:ℝ)^(ρ/40))^2≤((B:ℝ)*(N:ℝ)^(-ρ/20))^2)
    (hlag : ChenMiddleLagBound N B ρ f) : ChenFixedSpectrum N B ρ f := by
  intro θ
  let K := range (N/B+1)
  let D := chenLagCutoff N B ρ
  let V := (N:ℝ)^(ρ/40)
  let A := (B:ℝ)*(N:ℝ)^(-ρ/20)
  let P := ∑d∈(Ioo (-(B:ℤ)) (B:ℤ)).filter (fun d=>(D:ℤ)< |d|),‖chenBlockLag K (shortFourierBlock N B) f d‖
  have row (k : ℕ) : (∑n∈shortFourierBlock N B k,‖f n‖^2)≤(B:ℝ)*V^2 := by
    have hsub : shortFourierBlock N B k⊆Ico (k*B) (k*B+B) := by
      intro n hn
      have he := (mem_filter.mp hn).2
      have h₁ := Nat.div_mul_le_self n B
      have h₂ : n<n/B*B+B := Nat.lt_div_mul_add hB
      rw [he] at h₁ h₂
      exact mem_Ico.mpr ⟨h₁,h₂⟩
    calc _≤∑_n∈shortFourierBlock N B k,V^2 := sum_le_sum (fun n hn=>pow_le_pow_left₀ (norm_nonneg _) (hsize n (mem_filter.mp hn).1) 2)
         _≤_ := by
           rw [sum_const,nsmul_eq_mul]
           apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
           exact_mod_cast (card_le_card hsub).trans (by simp : (Ico (k*B) (k*B+B)).card≤B)
  have hE := sum_le_sum (s:=K) (fun k _=>row k)
  rw [sum_const,nsmul_eq_mul] at hE
  have he := chen_short_fourier_blocks_middle_lags N B D hB f θ
  have hsmall := mul_le_mul_of_nonneg_left hE (show 0≤2*(D:ℝ)+1 by positivity)
  have hBgt := mul_le_mul_of_nonneg_left hshort (Nat.cast_nonneg (α:=ℝ) K.card)
  have hcard : K.card=N/B+1 := card_range _
  rw [hcard] at hsmall hBgt
  change 2*P≤((N/B+1:ℕ):ℝ)*A^2 at hlag
  change (∑k∈K,‖fourierOn (shortFourierBlock N B k) f θ‖^2)≤((N/B+1:ℕ):ℝ)*A^2
  change (∑k∈K,‖fourierOn (shortFourierBlock N B k) f θ‖^2)≤
    (2*(D:ℝ)+1)*(∑k∈K,∑n∈shortFourierBlock N B k,‖f n‖^2)+P at he
  change ((N/B+1:ℕ):ℝ)*(2*(2*(D:ℝ)+1)*(B:ℝ)*V^2)≤((N/B+1:ℕ):ℝ)*A^2 at hBgt
  nlinarith only [he,hsmall,hBgt,hlag]

def ChenShortMainLag : Prop :=
  ∀ {a : ℝ},0<a → a≤1/40200 → ∀ᶠ N : ℕ in atTop,
    ChenMiddleLagBound N (chenRootBlock N) (a^4/320) (fun n=>(mainDefect N a n:ℂ))

noncomputable def chenRawCramerDefect (N : ℕ) (a : ℝ) (tri pre : Bool) (n : ℕ) : ℂ :=
  let R := ⌈(N:ℝ)^(a^3)⌉₊
  let P := ⌈(N:ℝ)^a⌉₊
  let I := Ioc (N/2) N
  let E := smoothedWeight (R^2) (N/R^4) (smoothDenominator R) I (roughModelDifference N a P tri)
  let x := modelArgument tri n
  (rawModelDifference N a P tri x-(if x∈I then E x else 0))*(paperPreSieve N a pre (preArgument tri n):ℂ)

def ChenShortCramerLag : Prop :=
  ∃ A : ℝ,0<A ∧ ∀ {a : ℝ},0<a → a≤A → ∀ᶠ N : ℕ in atTop,∀ tri pre : Bool,
    (tri=false ∨ pre=true) → ChenMiddleLagBound N (chenRootBlock N) (a^3) (chenRawCramerDefect N a tri pre)

theorem chen_short_main_spectrum_of_lags (h : ChenShortMainLag) : ChenShortMainSpectrum := by
  intro a ha ha'
  let ρ := a^4/320
  have hρ : 0<ρ := by dsimp only [ρ];positivity
  have hρ' : ρ≤1 := by
    have hx : a^4≤1 := pow_le_one₀ ha.le (by linarith)
    dsimp only [ρ];linarith only [hx]
  filter_upwards [h ha ha',chen_main_defect_subpower ha ha' (show 0<ρ/40 by positivity),
    chen_short_lag_budget hρ hρ',eventually_ge_atTop (1:ℕ)] with N hlag hsize hbudget hN
  have hroot : (N:ℝ)^(1/2:ℝ)≤chenRootBlock N := Nat.le_ceil _
  have hpos : 0<chenRootBlock N := by exact_mod_cast (Real.rpow_pos_of_pos (by exact_mod_cast hN : 0<(N:ℝ)) _).trans_le hroot
  apply chen_window_energy_of_fixed_spectrum hpos
  apply chen_fixed_spectrum_from_middle_lags hpos _ _ (hbudget _ hroot) hlag
  intro n hn;simpa only [Complex.norm_real,Real.norm_eq_abs] using hsize n hn

theorem chen_short_cramer_spectrum_of_lags (h : ChenShortCramerLag) : ChenShortCramerSpectrum := by
  obtain ⟨A,hA,hcorr⟩ := h
  obtain ⟨C,hC,hsize⟩ := chen_cramer_defect_subpower
  refine ⟨min A (min C 1),lt_min hA (lt_min hC zero_lt_one),?_⟩
  intro a ha ha'
  let ρ := a^3
  have hρ := pow_pos ha 3
  have hρ' : ρ≤1 := pow_le_one₀ ha.le (ha'.trans ((min_le_right ..).trans (min_le_right ..)))
  filter_upwards [hcorr ha (ha'.trans (min_le_left ..)),hsize ha (ha'.trans ((min_le_right ..).trans (min_le_left ..))) (show 0<ρ/40 by positivity),
    chen_short_lag_budget hρ hρ',eventually_ge_atTop (1:ℕ)] with N hlag hamp hbudget hN
  intro ρ' R P I t pre hcase f E₀ E F
  have hroot : (N:ℝ)^(1/2:ℝ)≤chenRootBlock N := Nat.le_ceil _
  have hpos : 0<chenRootBlock N := by exact_mod_cast (Real.rpow_pos_of_pos (by exact_mod_cast hN : 0<(N:ℝ)) _).trans_le hroot
  apply chen_window_energy_of_fixed_spectrum hpos
  exact chen_fixed_spectrum_from_middle_lags hpos F (hamp t pre) (hbudget _ hroot) (hlag t pre hcase)


/-- Two averaged correlation estimates at the single block length ⌈√N⌉ suffice for the frozen conclusion. -/
theorem chen_short_target_of_middle_lags (hmain : ChenShortMainLag)
    (hprime : ChenShortCramerLag) : by
  classical
  let chen := fun p : ℕ => Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2
  let good := fun n : ℕ => ∃ p q : ℕ, chen p ∧ chen q ∧ p+q=n
  exact ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X → ∀ H : ℕ, X ≤ H^2 → H ≤ X →
    (((Finset.Icc X (X+H)).filter (fun n => n%6=4 ∧ ¬good n)).card:ℝ) ≤ (H:ℝ)^(1-δ) := by
  classical
  obtain ⟨δ,C,hδ,hδ',hC,T,hbox⟩ := chen_weak_boxes_of_fixed_spectra (chen_short_main_spectrum_of_lags hmain)
    (chen_short_cramer_spectrum_of_lags hprime)
  apply Conjectures.Goldbach.ChenBoxTransfer.frozen_short_target_of_weak_boxes hδ hδ' hC.le
  filter_upwards [eventually_ge_atTop T] with N hN
  intro s H hsq hHN
  have hroot : (N:ℝ)^(1/2:ℝ)≤H := by
    rw [←Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _,by exact_mod_cast hsq⟩
  exact hbox N hN s H hroot hHN

theorem chen_window_energy_of_sliding_spectrum {N B : ℕ} (hB : 0<B) (hBN : B≤N) {ρ : ℝ} (f : ℕ→ℂ)
    (hf : ∀ θ : ℝ,(∑j∈range (N+B),‖fourierOn (chenSlidingBlock N B j) f θ‖^2)≤
      (B:ℝ)*((N:ℝ)*(B:ℝ)*((N:ℝ)^(-ρ/20))^2)) : ChenWindowEnergy N B ρ f := by
  intro s g V hg
  let L := (N:ℝ)^(-ρ/20)
  have hb : 0<(B:ℝ) := by exact_mod_cast hB
  have hn := Nat.cast_nonneg (α:=ℝ) N
  have he := chen_sliding_convolution_energy N s B hB f g (by positivity) hf hg
  have hnB : (N:ℝ)≤((N/B+1:ℕ):ℝ)*(B:ℝ) := by
    exact_mod_cast (show N≤(N/B+1)*B by have hx:=Nat.lt_div_mul_add (a:=N) hB;rw [Nat.add_mul,one_mul];omega)
  have hsum : ((N+B:ℕ):ℝ)≤2*(N:ℝ) := by exact_mod_cast (show N+B≤2*N by omega)
  have hnn := mul_le_mul hnB hnB hn (by positivity)
  have hr := mul_le_mul_of_nonneg_left hsum (show 0≤(B:ℝ)*((N:ℝ)*(B:ℝ)*L^2) by positivity)
  have herr := he.trans (mul_le_mul_of_nonneg_right hr (show 0≤2*(B:ℝ)*V^2 by positivity))
  apply le_of_mul_le_mul_left (a:=(B:ℝ)^2) _ (sq_pos_of_pos hb)
  apply herr.trans
  have hpow := mul_le_mul_of_nonneg_right hnn (show 0≤4*(B:ℝ)^3*L^2*V^2 by positivity)
  change _≤(B:ℝ)^2*(((N/B+1:ℕ):ℝ)^2*(B:ℝ)*(2*(B:ℝ)*L)^2*V^2)
  nlinarith only [hpow]



/-- The remaining correlations are over the whole input interval. No cell boundary
or target starting point occurs inside the correlation coefficient. -/
def ChenGlobalLagBound (N B : ℕ) (ρ : ℝ) (f : ℕ→ℂ) : Prop :=
  let I := Ioc (N/2) N
  let D := chenLagCutoff N B ρ
  2*(∑d∈(Ioo (-(B:ℤ)) (B:ℤ)).filter (fun d=>(D:ℤ)< |d|),
    ‖chenBlockLag ({0}:Finset ℕ) (fun _=>I) f d‖)≤(N:ℝ)*(B:ℝ)*((N:ℝ)^(-ρ/20))^2

theorem chen_window_energy_of_global_lags {N B : ℕ} (hB : 0<B) (hBN : B≤N) {ρ : ℝ} (f : ℕ→ℂ)
    (hsize : ∀ n∈Ioc (N/2) N,‖f n‖≤(N:ℝ)^(ρ/40))
    (hshort : 2*(2*((chenLagCutoff N B ρ:ℕ):ℝ)+1)*(B:ℝ)*((N:ℝ)^(ρ/40))^2≤((B:ℝ)*(N:ℝ)^(-ρ/20))^2)
    (hlag : ChenGlobalLagBound N B ρ f) : ChenWindowEnergy N B ρ f := by
  apply chen_window_energy_of_sliding_spectrum hB hBN
  let I := Ioc (N/2) N
  let D := chenLagCutoff N B ρ
  let Z := (N:ℝ)^(ρ/40)
  let L := (N:ℝ)^(-ρ/20)
  let P := ∑d∈(Ioo (-(B:ℤ)) (B:ℤ)).filter (fun d=>(D:ℤ)< |d|),‖chenBlockLag ({0}:Finset ℕ) (fun _=>I) f d‖
  have hb : 0<(B:ℝ) := by exact_mod_cast hB
  have hn : 0≤(N:ℝ) := Nat.cast_nonneg _
  have hinput : (∑n∈I,‖f n‖^2)≤(N:ℝ)*Z^2 := calc
    _ ≤ ∑_n∈I,Z^2 := sum_le_sum (fun n hn=>pow_le_pow_left₀ (norm_nonneg _) (hsize n hn) 2)
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul];apply mul_le_mul_of_nonneg_right _ (sq_nonneg _);exact_mod_cast (show I.card≤N by simp [I])
  have hshort' : 2*(2*(D:ℝ)+1)*Z^2≤(B:ℝ)*L^2 := by
    apply le_of_mul_le_mul_left (a:=(B:ℝ)) _ hb
    change 2*(2*(D:ℝ)+1)*(B:ℝ)*Z^2≤((B:ℝ)*L)^2 at hshort
    nlinarith only [hshort]
  have hsmall := mul_le_mul_of_nonneg_left hshort' hn
  have hmass := mul_le_mul_of_nonneg_left hinput (by positivity : 0≤2*(D:ℝ)+1)
  change 2*P≤(N:ℝ)*(B:ℝ)*L^2 at hlag
  have hstat : (2*(D:ℝ)+1)*(∑n∈I,‖f n‖^2)+P≤(N:ℝ)*(B:ℝ)*L^2 := by nlinarith only [hsmall,hmass,hlag]
  have hI : I⊆Icc 0 N := fun n hn=>mem_Icc.mpr ⟨Nat.zero_le _,(mem_Ioc.mp hn).2⟩
  have hf (θ : ℝ) : (∑j∈range (N+B),‖fourierOn (chenSlidingBlock N B j) f θ‖^2)≤(B:ℝ)*((N:ℝ)*(B:ℝ)*L^2) :=
    (chen_all_sliding_fourier_middle_lags N B D I hI f θ).trans (mul_le_mul_of_nonneg_left hstat hb.le)
  exact hf

/-- A one-sided bound after summing all middle displacements with their exact
triangular weights and their common additive character. -/
def ChenSignedGlobalLagBound (N B : ℕ) (ρ : ℝ) (f : ℕ→ℂ) : Prop :=
  let I := Ioc (N/2) N
  let D := chenLagCutoff N B ρ
  ∀ θ : ℝ,2*(∑d∈(Ioo (-(B:ℤ)) (B:ℤ)).filter (fun d=>(D:ℤ) < |d|),
    Ex (θ*d)*(((B-d.natAbs:ℕ):ℂ)*chenBlockLag ({0}:Finset ℕ) (fun _=>I) f d)).re≤
    (B:ℝ)*((N:ℝ)*(B:ℝ)*((N:ℝ)^(-ρ/20))^2)

theorem chen_window_energy_of_signed_lags {N B : ℕ} (hB : 0<B) (hBN : B≤N) {ρ : ℝ} (f : ℕ→ℂ)
    (hsize : ∀ n∈Ioc (N/2) N,‖f n‖≤(N:ℝ)^(ρ/40))
    (hshort : 2*(2*((chenLagCutoff N B ρ:ℕ):ℝ)+1)*(B:ℝ)*((N:ℝ)^(ρ/40))^2≤((B:ℝ)*(N:ℝ)^(-ρ/20))^2)
    (hlag : ChenSignedGlobalLagBound N B ρ f) : ChenWindowEnergy N B ρ f := by
  apply chen_window_energy_of_sliding_spectrum hB hBN
  intro θ
  let I := Ioc (N/2) N
  let D := chenLagCutoff N B ρ
  let Z := (N:ℝ)^(ρ/40)
  let L := (N:ℝ)^(-ρ/20)
  let P := (∑d∈(Ioo (-(B:ℤ)) (B:ℤ)).filter (fun d=>(D:ℤ) < |d|),
    Ex (θ*d)*(((B-d.natAbs:ℕ):ℂ)*chenBlockLag ({0}:Finset ℕ) (fun _=>I) f d)).re
  have hb : 0<(B:ℝ) := by exact_mod_cast hB
  have hn : 0≤(N:ℝ) := Nat.cast_nonneg _
  have hinput : (∑n∈I,‖f n‖^2)≤(N:ℝ)*Z^2 := calc
    _ ≤ ∑_n∈I,Z^2 := sum_le_sum (fun n hn=>pow_le_pow_left₀ (norm_nonneg _) (hsize n hn) 2)
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul];apply mul_le_mul_of_nonneg_right _ (sq_nonneg _);exact_mod_cast (show I.card≤N by simp [I])
  have hshort' : 2*(2*(D:ℝ)+1)*Z^2≤(B:ℝ)*L^2 := by
    apply le_of_mul_le_mul_left (a:=(B:ℝ)) _ hb
    change 2*(2*(D:ℝ)+1)*(B:ℝ)*Z^2≤((B:ℝ)*L)^2 at hshort
    nlinarith only [hshort]
  have hsmall := mul_le_mul_of_nonneg_left hshort' hn
  have hmass := mul_le_mul_of_nonneg_left hinput (by positivity : 0≤2*(D:ℝ)+1)
  have hmid := hlag θ
  change 2*P≤(B:ℝ)*((N:ℝ)*(B:ℝ)*L^2) at hmid
  have hscaled := mul_le_mul_of_nonneg_left (show 2*((2*(D:ℝ)+1)*(∑n∈I,‖f n‖^2))≤(N:ℝ)*(B:ℝ)*L^2 by
    nlinarith only [hsmall,hmass]) hb.le
  have hI : I⊆Icc 0 N := fun n hn=>mem_Icc.mpr ⟨Nat.zero_le _,(mem_Ioc.mp hn).2⟩
  apply (chen_sliding_fourier_signed_lags N B D I hI f θ).trans
  change (B:ℝ)*(2*(D:ℝ)+1)*(∑n∈I,‖f n‖^2)+P≤(B:ℝ)*((N:ℝ)*(B:ℝ)*L^2)
  nlinarith only [hscaled,hmid]


def ChenShortMainLagInput (criterion : ℕ→ℕ→ℝ→(ℕ→ℂ)→Prop) : Prop :=
  ∀ {a : ℝ},0<a → a≤1/40200 → ∀ᶠ N : ℕ in atTop,
    criterion N (chenRootBlock N) (a^4/320) (fun n=>(mainDefect N a n:ℂ))

def ChenShortCramerLagInput (criterion : ℕ→ℕ→ℝ→(ℕ→ℂ)→Prop) : Prop :=
  ∃ A : ℝ,0<A ∧ ∀ {a : ℝ},0<a → a≤A → ∀ᶠ N : ℕ in atTop,∀ tri pre : Bool,
    (tri=false ∨ pre=true) → criterion N (chenRootBlock N) (a^3) (chenRawCramerDefect N a tri pre)

/-- Any correlation criterion giving this local convolution energy may be used. -/
def ChenLagWindowTransfer (criterion : ℕ→ℕ→ℝ→(ℕ→ℂ)→Prop) : Prop :=
  ∀ {N B : ℕ},0<B → B≤N → ∀ {ρ : ℝ} (f : ℕ→ℂ),
    (∀ n∈Ioc (N/2) N,‖f n‖≤(N:ℝ)^(ρ/40)) →
    2*(2*((chenLagCutoff N B ρ:ℕ):ℝ)+1)*(B:ℝ)*((N:ℝ)^(ρ/40))^2≤((B:ℝ)*(N:ℝ)^(-ρ/20))^2 →
    criterion N B ρ f → ChenWindowEnergy N B ρ f

theorem chen_short_main_energy_of_lag_input (criterion : ℕ→ℕ→ℝ→(ℕ→ℂ)→Prop) (transfer : ChenLagWindowTransfer criterion)
    (h : ChenShortMainLagInput criterion) : ChenShortMainSpectrum := by
  intro a ha ha'
  let ρ := a^4/320
  have hρ : 0<ρ := by dsimp only [ρ];positivity
  have hρ' : ρ≤1 := by
    have hx : a^4≤1 := pow_le_one₀ ha.le (by linarith)
    dsimp only [ρ];linarith only [hx]
  filter_upwards [h ha ha',chen_main_defect_subpower ha ha' (show 0<ρ/40 by positivity),
    chen_short_lag_budget hρ hρ',eventually_ge_atTop (1:ℕ)] with N hlag hsize hbudget hN
  have hroot : (N:ℝ)^(1/2:ℝ)≤chenRootBlock N := Nat.le_ceil _
  have hpos : 0<chenRootBlock N := by exact_mod_cast (Real.rpow_pos_of_pos (by exact_mod_cast hN : 0<(N:ℝ)) _).trans_le hroot
  have hpower := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN : (1:ℝ)≤N) (by norm_num : (1/2:ℝ)≤1)
  rw [Real.rpow_one] at hpower
  have hBN : chenRootBlock N≤N := Nat.ceil_le.mpr hpower
  apply transfer hpos hBN _ _ (hbudget _ hroot) hlag
  intro n hn;simpa only [Complex.norm_real,Real.norm_eq_abs] using hsize n hn

theorem chen_short_cramer_energy_of_lag_input (criterion : ℕ→ℕ→ℝ→(ℕ→ℂ)→Prop) (transfer : ChenLagWindowTransfer criterion)
    (h : ChenShortCramerLagInput criterion) : ChenShortCramerSpectrum := by
  obtain ⟨A,hA,hcorr⟩ := h
  obtain ⟨C,hC,hsize⟩ := chen_cramer_defect_subpower
  refine ⟨min A (min C 1),lt_min hA (lt_min hC zero_lt_one),?_⟩
  intro a ha ha'
  let ρ := a^3
  have hρ := pow_pos ha 3
  have hρ' : ρ≤1 := pow_le_one₀ ha.le (ha'.trans ((min_le_right ..).trans (min_le_right ..)))
  filter_upwards [hcorr ha (ha'.trans (min_le_left ..)),hsize ha (ha'.trans ((min_le_right ..).trans (min_le_left ..))) (show 0<ρ/40 by positivity),
    chen_short_lag_budget hρ hρ',eventually_ge_atTop (1:ℕ)] with N hlag hamp hbudget hN
  intro ρ' R P I t pre hcase f E₀ E F
  have hroot : (N:ℝ)^(1/2:ℝ)≤chenRootBlock N := Nat.le_ceil _
  have hpos : 0<chenRootBlock N := by exact_mod_cast (Real.rpow_pos_of_pos (by exact_mod_cast hN : 0<(N:ℝ)) _).trans_le hroot
  have hpower := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN : (1:ℝ)≤N) (by norm_num : (1/2:ℝ)≤1)
  rw [Real.rpow_one] at hpower
  have hBN : chenRootBlock N≤N := Nat.ceil_le.mpr hpower
  exact transfer hpos hBN F (hamp t pre) (hbudget _ hroot) (hlag t pre hcase)


/-- Two global correlation estimates at the single block length ⌈√N⌉ suffice for the frozen conclusion. -/
theorem chen_short_target_of_lag_input (criterion : ℕ→ℕ→ℝ→(ℕ→ℂ)→Prop) (transfer : ChenLagWindowTransfer criterion)
    (hmain : ChenShortMainLagInput criterion) (hprime : ChenShortCramerLagInput criterion) : by
  classical
  let chen := fun p : ℕ => Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2
  let good := fun n : ℕ => ∃ p q : ℕ, chen p ∧ chen q ∧ p+q=n
  exact ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X → ∀ H : ℕ, X ≤ H^2 → H ≤ X →
    (((Finset.Icc X (X+H)).filter (fun n => n%6=4 ∧ ¬good n)).card:ℝ) ≤ (H:ℝ)^(1-δ) := by
  classical
  obtain ⟨δ,C,hδ,hδ',hC,T,hbox⟩ := chen_weak_boxes_of_fixed_spectra (chen_short_main_energy_of_lag_input criterion transfer hmain)
    (chen_short_cramer_energy_of_lag_input criterion transfer hprime)
  apply Conjectures.Goldbach.ChenBoxTransfer.frozen_short_target_of_weak_boxes hδ hδ' hC.le
  filter_upwards [eventually_ge_atTop T] with N hN
  intro s H hsq hHN
  have hroot : (N:ℝ)^(1/2:ℝ)≤H := by
    rw [←Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _,by exact_mod_cast hsq⟩
  exact hbox N hN s H hroot hHN

/-- The stated correlation estimates imply the original frozen theorem. -/
theorem chen_short_target_of_global_lags (hmain : ChenShortMainLagInput ChenGlobalLagBound)
    (hprime : ChenShortCramerLagInput ChenGlobalLagBound) : by
  classical
  let chen := fun p : ℕ => Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2
  let good := fun n : ℕ => ∃ p q : ℕ, chen p ∧ chen q ∧ p+q=n
  exact ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X → ∀ H : ℕ, X ≤ H^2 → H ≤ X →
    (((Finset.Icc X (X+H)).filter (fun n => n%6=4 ∧ ¬good n)).card:ℝ) ≤ (H:ℝ)^(1-δ) :=
  chen_short_target_of_lag_input ChenGlobalLagBound (by
    intro N B hB hBN ρ f hs hb hl
    exact chen_window_energy_of_global_lags hB hBN f hs hb hl) hmain hprime

/-- The stated correlation estimates imply the original frozen theorem. -/
theorem chen_short_target_of_signed_lags (hmain : ChenShortMainLagInput ChenSignedGlobalLagBound)
    (hprime : ChenShortCramerLagInput ChenSignedGlobalLagBound) : by
  classical
  let chen := fun p : ℕ => Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2
  let good := fun n : ℕ => ∃ p q : ℕ, chen p ∧ chen q ∧ p+q=n
  exact ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X → ∀ H : ℕ, X ≤ H^2 → H ≤ X →
    (((Finset.Icc X (X+H)).filter (fun n => n%6=4 ∧ ¬good n)).card:ℝ) ≤ (H:ℝ)^(1-δ) :=
  chen_short_target_of_lag_input ChenSignedGlobalLagBound (by
    intro N B hB hBN ρ f hs hb hl
    exact chen_window_energy_of_signed_lags hB hBN f hs hb hl) hmain hprime

end ChenMainSieve.DensityEstimates
