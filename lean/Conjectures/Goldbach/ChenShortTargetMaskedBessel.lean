import Conjectures.Goldbach.BeaumontOneSidedHoleCluster
import Conjectures.Goldbach.ContinuousParseval
import Conjectures.Goldbach.ChenShortTargetSpectrum
import Batteries.Tactic.OpenPrivate

/-!
Three-zone frequency-space and local Bessel bridge for `L-goldbach-chen-short-target-window`:
1. Represents `windowProduct N f g m` as the sum of masked Fourier integrals over:
   - `chenNarrowArcs R₀ rad` (narrow core major arcs `q ≤ R₀`, `|t - b/q| ≤ rad`),
   - `W_thick \ chenNarrowArcs R₀ rad` (intermediate detuning annulus),
   - `(W_thick ∪ chenNarrowArcs R₀ rad)ᶜ` (deep minor arcs).
2. Proves the uniform `O((log N)^2)` height and `O(N (log N)^4)` `L²` norm of the frozen
   test profiles `normalizedChen N` and `pairModel N a` via `cramer_normalization_limit`.
3. Discharges `chenNarrowArcs` unconditionally for both `mainDefect` (via `whole_main_fourier`)
   and `chenRawCramerDefect` (via `original_variable_model`) with zero exceptions.
4. Applies `GoldbachBeaumontLocalBessel.masked_window_bessel` + cell Cauchy-Schwarz on the
   deep minor arcs, reducing the frozen Chen short-window theorem to:
   - polylogarithmic `L²` saving `N / (log N)^10` on the intermediate annulus, and
   - any positive power saving `N^(1 - 2 * c(a))` (`c(a) > 0`) on length-`1 / ⌈√N⌉` cells
     away from `W_thick ∪ chenNarrowArcs`.
-/

namespace ChenMainSieve.DensityEstimates

open Filter Finset MeasureTheory
open scoped BigOperators ComplexConjugate Topology
open Conjectures.Goldbach.AnalyticLargeSieve_aux (Ex)
open private absorb_sieve_polynomial auxiliaryMainMean bandRosserWeight beta_sieve_height
  beta_spectral_correlation boxConv boxConv_comm boxConv_mono_left boxConv_on_overlap
  boxTargets boxWeight boxWeight_nonneg box_scalar_right box_sub_left chenLevel
  chenPositiveMain chenSwitched chen_main_pointwise choose_sieve_parameters cramer
  cramer_bounds cramer_normalization_limit finite_main_heights finite_main_margin
  fourierOn frozenPairTest frozen_gap_tests frozen_test_subpower gain_product_bounds
  inWindow lowerMainMean mainDefect main_defect_identity main_level_geometry midFactors
  midPrimes midScale middle_normalization mixedPair modelArgument modelLevel modelNorm
  modelNorm_mono model_edge_height model_level_bounds model_lower_on_box multiplier_height
  norm_positive normalizedChen normalized_convolution normalizer_nonneg
  original_variable_model overlap pairModel paperCutoff paperPreSieve paperSeries
  paperSeries_floor preArgument presieve_model_sandwich presievedGap primeMultiplier
  properPowers proper_power_mass_sharp rawModelDifference rawPair rawSurrogate
  raw_surrogate_height realFourier roughModelDifference roughPair rough_auxiliary_error
  scale_polynomial sieveNormalizer signalGapPair signed_model_budget singularConstant
  singularConstant_pos slabLevel slabPrimes small_power_eventually smoothDenominator
  smoothedWeight spectralSieve squareError square_error_amplitude square_error_convolution
  stopLoss switchedCost switchedMainMean switched_pointwise transferBudget tripleLambda
  truncate_frozen_test weakBox whole_main_fourier windowProduct window_product_real
  from Conjectures.Goldbach.ChenCoprimeShiftProducts

noncomputable section

/-- Exact agreement between `fourierOn` and `GoldbachBeaumontSampling.wave` exponential sums. -/
theorem fourierOn_eq_wave_sum (I : Finset ℕ) (f : ℕ → ℂ) (t : ℝ) :
    fourierOn I f t = ∑ n ∈ I, f n * GoldbachBeaumontSampling.wave n t := by
  unfold fourierOn
  refine sum_congr rfl fun n _ => ?_
  congr 1
  rw [GoldbachBeaumontSampling.wave_eq]
  unfold Ex
  congr 2
  ring

theorem fourierOn_continuous (I : Finset ℕ) (f : ℕ → ℂ) :
    Continuous (fourierOn I f) := by
  have heq : fourierOn I f = fun t => ∑ n ∈ I, f n * GoldbachBeaumontSampling.wave n t :=
    funext (fourierOn_eq_wave_sum I f)
  rw [heq]
  apply continuous_finsetSum
  intro n _
  unfold GoldbachBeaumontSampling.wave
  fun_prop

/-- Exact `L²([0, 1])` Parseval identity for real-valued weights supported in `range (N + 1)`. -/
theorem fourierOn_real_L2_eq {N : ℕ} {I : Finset ℕ} (hI : I ⊆ range (N + 1)) (h : ℕ → ℝ) :
    (∫ t in (0 : ℝ)..1, ‖fourierOn I (fun n => (h n : ℂ)) t‖ ^ 2) =
      ∑ n ∈ I, (h n) ^ 2 := by
  classical
  let w : ℕ → ℝ := fun k => if k ∈ I then h k else 0
  have hp := Conjectures.Goldbach.ContinuousParseval N w
  have hS : ∀ t : ℝ,
      (∑ k ∈ range (N + 1), (w k : ℂ) *
        Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I)) =
      fourierOn I (fun n => (h n : ℂ)) t := by
    intro t
    unfold fourierOn Ex w
    have hfilt : (range (N + 1)).filter (· ∈ I) = I := by
      ext k
      simp only [mem_filter, and_iff_right_iff_imp]
      exact fun hk => hI hk
    calc
      (∑ k ∈ range (N + 1), ((if k ∈ I then h k else 0 : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I))
        = ∑ k ∈ (range (N + 1)).filter (· ∈ I), (h k : ℂ) *
            Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by
          rw [sum_filter]
          refine sum_congr rfl fun k _ => ?_
          by_cases hk : k ∈ I <;> simp [hk]
      _ = ∑ n ∈ I, (h n : ℂ) *
            Complex.exp (((2 * Real.pi * (t * (n : ℝ)) : ℝ) : ℂ) * Complex.I) := by
          rw [hfilt]
          refine sum_congr rfl fun n _ => ?_
          rw [mul_comm (n : ℝ) t]
  have hrhs : (∑ k ∈ range (N + 1), (w k) ^ 2) = ∑ n ∈ I, (h n) ^ 2 := by
    have hfilt : (range (N + 1)).filter (· ∈ I) = I := by
      ext k
      simp only [mem_filter, and_iff_right_iff_imp]
      exact fun hk => hI hk
    calc
      (∑ k ∈ range (N + 1), (w k) ^ 2)
        = ∑ k ∈ (range (N + 1)).filter (· ∈ I), (h k) ^ 2 := by
          rw [sum_filter]
          refine sum_congr rfl fun k _ => ?_
          by_cases hk : k ∈ I <;> simp [w, hk]
      _ = ∑ n ∈ I, (h n) ^ 2 := by rw [hfilt]
  simpa only [hS, hrhs] using hp

/-- Complex `L²([0, 1])` energy bound via real and imaginary decomposition. -/
theorem fourierOn_complex_L2_le {N : ℕ} {I : Finset ℕ} (hI : I ⊆ range (N + 1)) (f : ℕ → ℂ) :
    (∫ t in (0 : ℝ)..1, ‖fourierOn I f t‖ ^ 2) ≤ 2 * ∑ n ∈ I, ‖f n‖ ^ 2 := by
  let u : ℕ → ℝ := fun n => (f n).re
  let v : ℕ → ℝ := fun n => (f n).im
  have hsplit : ∀ t : ℝ, fourierOn I f t =
      fourierOn I (fun n => (u n : ℂ)) t + Complex.I * fourierOn I (fun n => (v n : ℂ)) t := by
    intro t
    unfold fourierOn u v
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    have hfn : ((f n).re : ℂ) + ((f n).im : ℂ) * Complex.I = f n := Complex.re_add_im (f n)
    calc
      f n * Ex (t * (n : ℝ))
        = (((f n).re : ℂ) + ((f n).im : ℂ) * Complex.I) * Ex (t * (n : ℝ)) := by rw [hfn]
      _ = ((f n).re : ℂ) * Ex (t * (n : ℝ)) +
            Complex.I * (((f n).im : ℂ) * Ex (t * (n : ℝ))) := by ring
  have hpt : ∀ t : ℝ, ‖fourierOn I f t‖ ^ 2 ≤
      2 * ‖fourierOn I (fun n => (u n : ℂ)) t‖ ^ 2 +
        2 * ‖fourierOn I (fun n => (v n : ℂ)) t‖ ^ 2 := by
    intro t
    rw [hsplit t]
    let A := fourierOn I (fun n => (u n : ℂ)) t
    let B := fourierOn I (fun n => (v n : ℂ)) t
    have htri : ‖A + Complex.I * B‖ ≤ ‖A‖ + ‖B‖ := by
      have h1 := norm_add_le A (Complex.I * B)
      rw [norm_mul, Complex.norm_I, one_mul] at h1
      exact h1
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [hsq, sq_nonneg (‖A‖ - ‖B‖)]
  have hcF : Continuous (fun t => ‖fourierOn I f t‖ ^ 2) :=
    ((fourierOn_continuous I f).norm).pow 2
  have hcU : Continuous (fun t => ‖fourierOn I (fun n => (u n : ℂ)) t‖ ^ 2) :=
    ((fourierOn_continuous I (fun n => (u n : ℂ))).norm).pow 2
  have hcV : Continuous (fun t => ‖fourierOn I (fun n => (v n : ℂ)) t‖ ^ 2) :=
    ((fourierOn_continuous I (fun n => (v n : ℂ))).norm).pow 2
  have hRHS : Continuous (fun t =>
      2 * ‖fourierOn I (fun n => (u n : ℂ)) t‖ ^ 2 +
        2 * ‖fourierOn I (fun n => (v n : ℂ)) t‖ ^ 2) :=
    (continuous_const.mul hcU).add (continuous_const.mul hcV)
  have hiU : IntervalIntegrable (fun t => 2 * ‖fourierOn I (fun n => (u n : ℂ)) t‖ ^ 2) volume 0 1 :=
    (continuous_const.mul hcU).intervalIntegrable (μ := volume) 0 1
  have hiV : IntervalIntegrable (fun t => 2 * ‖fourierOn I (fun n => (v n : ℂ)) t‖ ^ 2) volume 0 1 :=
    (continuous_const.mul hcV).intervalIntegrable (μ := volume) 0 1
  calc
    (∫ t in (0 : ℝ)..1, ‖fourierOn I f t‖ ^ 2)
      ≤ ∫ t in (0 : ℝ)..1,
          (2 * ‖fourierOn I (fun n => (u n : ℂ)) t‖ ^ 2 +
            2 * ‖fourierOn I (fun n => (v n : ℂ)) t‖ ^ 2) :=
        intervalIntegral.integral_mono_on (by norm_num)
          (hcF.intervalIntegrable (μ := volume) 0 1) (hRHS.intervalIntegrable (μ := volume) 0 1) (fun t _ => hpt t)
    _ = 2 * (∫ t in (0 : ℝ)..1, ‖fourierOn I (fun n => (u n : ℂ)) t‖ ^ 2) +
          2 * (∫ t in (0 : ℝ)..1, ‖fourierOn I (fun n => (v n : ℂ)) t‖ ^ 2) := by
        rw [intervalIntegral.integral_add hiU hiV,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ = 2 * (∑ n ∈ I, (u n) ^ 2) + 2 * (∑ n ∈ I, (v n) ^ 2) := by
        rw [fourierOn_real_L2_eq hI u, fourierOn_real_L2_eq hI v]
    _ = 2 * ∑ n ∈ I, ‖f n‖ ^ 2 := by
        rw [← mul_add, ← sum_add_distrib]
        congr 1
        refine sum_congr rfl fun n _ => ?_
        dsimp [u, v]
        rw [Complex.sq_norm, Complex.normSq_apply]
        ring

/-- Orthogonality integral for `wave p t * wave q t * conj (wave m t)` on `[0, 1]`. -/
private theorem integral_wave_triple (p q m : ℕ) :
    (∫ t in (0 : ℝ)..1,
      GoldbachBeaumontSampling.wave p t * GoldbachBeaumontSampling.wave q t *
        conj (GoldbachBeaumontSampling.wave m t)) =
      if p + q = m then 1 else 0 := by
  let k : ℤ := (p : ℤ) + (q : ℤ) - (m : ℤ)
  have hpt : ∀ t : ℝ,
      GoldbachBeaumontSampling.wave p t * GoldbachBeaumontSampling.wave q t *
        conj (GoldbachBeaumontSampling.wave m t) =
      Complex.exp ((((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) * (t : ℂ)) := by
    intro t
    rw [← GoldbachBeaumontLocalBessel.wave_add, GoldbachBeaumontSampling.wave_eq,
      GoldbachBeaumontLocalBessel.conj_wave, ← Complex.exp_add]
    congr 1
    dsimp [k]
    push_cast
    ring
  rw [intervalIntegral.integral_congr (fun t _ => hpt t)]
  by_cases hpqm : p + q = m
  · have hk0 : k = 0 := by dsimp [k]; omega
    simp [hpqm, hk0]
  · have hk0 : k ≠ 0 := by dsimp [k]; omega
    have hkr : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
    have h1 : (2 * Real.pi * (k : ℝ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hkr
    have hc : (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (by simpa [Complex.ofReal_eq_zero] using h1) Complex.I_ne_zero
    have hexp1 : Complex.exp ((((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) * ((1 : ℝ) : ℂ)) = 1 := by
      have heq : (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) * ((1 : ℝ) : ℂ) =
          (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast
        ring
      rw [heq, Complex.exp_int_mul_two_pi_mul_I]
    have hexp0 : Complex.exp ((((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) * ((0 : ℝ) : ℂ)) = 1 := by simp
    rw [integral_exp_mul_complex hc, hexp1, hexp0, sub_self, zero_div, ite_eq_right hpqm]

/-- Exact representation of `windowProduct N f g m` as the unmasked Fourier integral on `[0, 1]`. -/
theorem windowProduct_eq_masked_univ (N : ℕ) (f g : ℕ → ℂ) (m : ℕ) :
    windowProduct N f g m =
      GoldbachBeaumontLocalBessel.maskedCoeff Set.univ
        (fun t => fourierOn (Ioc (N / 2) N) f t * fourierOn (Ioc (N / 2) N) g t) m := by
  classical
  let I := Ioc (N / 2) N
  unfold GoldbachBeaumontLocalBessel.maskedCoeff
  simp only [Set.indicator_univ]
  have hexpand : ∀ t : ℝ,
      fourierOn I f t * fourierOn I g t * conj (GoldbachBeaumontSampling.wave m t) =
      ∑ p ∈ I, ∑ q ∈ I,
        (f p * g q) * (GoldbachBeaumontSampling.wave p t * GoldbachBeaumontSampling.wave q t *
          conj (GoldbachBeaumontSampling.wave m t)) := by
    intro t
    rw [fourierOn_eq_wave_sum, fourierOn_eq_wave_sum, sum_mul_sum, sum_mul]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun q _ => by ring
  rw [intervalIntegral.integral_congr (fun t _ => hexpand t)]
  have hcont_pq : ∀ p q : ℕ, Continuous (fun t : ℝ =>
      (f p * g q) * (GoldbachBeaumontSampling.wave p t * GoldbachBeaumontSampling.wave q t *
        conj (GoldbachBeaumontSampling.wave m t))) := by
    intro p q
    unfold GoldbachBeaumontSampling.wave
    fun_prop
  rw [intervalIntegral.integral_finsetSum (fun p _ =>
    (continuous_finsetSum I (fun q _ => hcont_pq p q)).intervalIntegrable 0 1)]
  symm
  unfold windowProduct
  refine sum_congr rfl fun p _ => ?_
  rw [intervalIntegral.integral_finsetSum (fun q _ => (hcont_pq p q).intervalIntegrable 0 1)]
  refine sum_congr rfl fun q _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_wave_triple]
  by_cases he : p + q = m <;> simp [he]

/-- Three-zone partition of `windowProduct N f g m` across `M_narrow`, `W_thick \ M_narrow`,
and `(W_thick ∪ M_narrow)ᶜ`. -/
theorem windowProduct_partition3 (N : ℕ) (f g : ℕ → ℂ) (m : ℕ)
    (M_narrow W_thick : Set ℝ) (hM : MeasurableSet M_narrow) (hW : MeasurableSet W_thick) :
    let I := Ioc (N / 2) N
    let P := fun t => fourierOn I f t * fourierOn I g t
    windowProduct N f g m =
      GoldbachBeaumontLocalBessel.maskedCoeff M_narrow P m +
      GoldbachBeaumontLocalBessel.maskedCoeff (W_thick \ M_narrow) P m +
      GoldbachBeaumontLocalBessel.maskedCoeff (W_thick ∪ M_narrow)ᶜ P m := by
  intro I P
  rw [windowProduct_eq_masked_univ N f g m]
  let Z₁ := M_narrow
  let Z₂ := W_thick \ M_narrow
  let Z₃ := (W_thick ∪ M_narrow)ᶜ
  have hZ₁ : MeasurableSet Z₁ := hM
  have hZ₂ : MeasurableSet Z₂ := hW.diff hM
  have hZ₃ : MeasurableSet Z₃ := (hW.union hM).compl
  have hP : Continuous P := (fourierOn_continuous I f).mul (fourierOn_continuous I g)
  let ψ : ℝ → ℂ := fun u => P u * conj (GoldbachBeaumontSampling.wave m u)
  have hψ_cont : Continuous ψ := by
    unfold ψ GoldbachBeaumontSampling.wave
    exact hP.mul (by fun_prop)
  have hi (S : Set ℝ) (hS : MeasurableSet S) : IntervalIntegrable (S.indicator ψ) volume 0 1 := by
    have h0 := hψ_cont.intervalIntegrable (μ := volume) 0 1
    exact ⟨h0.1.indicator hS, h0.2.indicator hS⟩
  have hpt : ∀ t : ℝ, Set.univ.indicator ψ t =
      Z₁.indicator ψ t + Z₂.indicator ψ t + Z₃.indicator ψ t := by
    intro t
    by_cases h1 : t ∈ M_narrow <;> by_cases h2 : t ∈ W_thick <;>
      simp [Z₁, Z₂, Z₃, h1, h2]
  unfold GoldbachBeaumontLocalBessel.maskedCoeff
  change (∫ t in (0 : ℝ)..1, Set.univ.indicator ψ t) =
    (∫ t in (0 : ℝ)..1, Z₁.indicator ψ t) +
    (∫ t in (0 : ℝ)..1, Z₂.indicator ψ t) +
    (∫ t in (0 : ℝ)..1, Z₃.indicator ψ t)
  rw [intervalIntegral.integral_congr (fun t _ => hpt t),
      intervalIntegral.integral_add ((hi Z₁ hZ₁).add (hi Z₂ hZ₂)) (hi Z₃ hZ₃),
      intervalIntegral.integral_add (hi Z₁ hZ₁) (hi Z₂ hZ₂)]

/-- Elementary Cauchy-Schwarz inequality for nonnegative interval-integrable real functions. -/
theorem interval_cauchy_schwarz {a b : ℝ} (hab : a ≤ b) (u v : ℝ → ℝ)
    (hu0 : ∀ t, 0 ≤ u t) (hv0 : ∀ t, 0 ≤ v t)
    (hu2 : IntervalIntegrable (fun t => (u t) ^ 2) volume a b)
    (hv2 : IntervalIntegrable (fun t => (v t) ^ 2) volume a b)
    (huv : IntervalIntegrable (fun t => u t * v t) volume a b) :
    (∫ t in a..b, u t * v t) ≤
      Real.sqrt (∫ t in a..b, (u t) ^ 2) * Real.sqrt (∫ t in a..b, (v t) ^ 2) := by
  let Iu := ∫ t in a..b, (u t) ^ 2
  let Iv := ∫ t in a..b, (v t) ^ 2
  let J := ∫ t in a..b, u t * v t
  have hIu0 : 0 ≤ Iu := intervalIntegral.integral_nonneg hab (fun t _ => sq_nonneg (u t))
  have hIv0 : 0 ≤ Iv := intervalIntegral.integral_nonneg hab (fun t _ => sq_nonneg (v t))
  have hJ0 : 0 ≤ J := intervalIntegral.integral_nonneg hab (fun t _ => mul_nonneg (hu0 t) (hv0 t))
  have hquad : ∀ x y : ℝ, 0 ≤ x ^ 2 * Iu - 2 * x * y * J + y ^ 2 * Iv := by
    intro x y
    have hpt : ∀ t : ℝ, 0 ≤ x ^ 2 * (u t) ^ 2 - (2 * x * y) * (u t * v t) + y ^ 2 * (v t) ^ 2 := by
      intro t
      have hsq : 0 ≤ (x * u t - y * v t) ^ 2 := sq_nonneg _
      linarith [show (x * u t - y * v t) ^ 2 =
        x ^ 2 * (u t) ^ 2 - (2 * x * y) * (u t * v t) + y ^ 2 * (v t) ^ 2 by ring]
    have hi1 := hu2.const_mul (x ^ 2)
    have hi2 := huv.const_mul (2 * x * y)
    have hi3 := hv2.const_mul (y ^ 2)
    have hint := intervalIntegral.integral_nonneg (μ := volume) hab (fun t _ => hpt t)
    rw [intervalIntegral.integral_add (hi1.sub hi2) hi3,
        intervalIntegral.integral_sub hi1 hi2,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at hint
    dsimp [Iu, Iv, J]
    linarith [hint]
  have hJsq : J ^ 2 ≤ Iu * Iv := by
    by_cases hIu_pos : 0 < Iu
    · have hq := hquad J Iu
      have hfac : J ^ 2 * Iu - 2 * J * Iu * J + Iu ^ 2 * Iv = Iu * (Iu * Iv - J ^ 2) := by ring
      rw [hfac] at hq
      have hsub : 0 ≤ Iu * Iv - J ^ 2 := nonneg_of_mul_nonneg_right hq hIu_pos
      linarith
    · have hIu_eq : Iu = 0 := le_antisymm (le_of_not_gt hIu_pos) hIu0
      have hJ_le0 : J ≤ 0 := by
        by_contra hJpos
        have hJp : 0 < J := lt_of_not_ge hJpos
        have hq := hquad ((Iv + 1) / (2 * J)) 1
        rw [hIu_eq] at hq
        have hsimp : ((Iv + 1) / (2 * J)) ^ 2 * 0 - 2 * ((Iv + 1) / (2 * J)) * 1 * J + 1 ^ 2 * Iv = -1 := by
          field_simp [hJp.ne']
          ring
        linarith [hq, hsimp]
      have hJ_eq : J = 0 := le_antisymm hJ_le0 hJ0
      rw [hJ_eq, hIu_eq]
      norm_num
  calc
    J = Real.sqrt (J ^ 2) := (Real.sqrt_sq hJ0).symm
    _ ≤ Real.sqrt (Iu * Iv) := Real.sqrt_le_sqrt hJsq
    _ = Real.sqrt Iu * Real.sqrt Iv := Real.sqrt_mul hIu0 Iv

/-- Indicator Cauchy-Schwarz on any interval `[a, b]` (`a ≤ b`). -/
theorem indicator_mul_cauchy_schwarz {a b : ℝ} (hab : a ≤ b) (W : Set ℝ) (hW : MeasurableSet W)
    (F G : ℝ → ℂ) (hF : Continuous F) (hG : Continuous G) :
    (∫ t in a..b, W.indicator (fun x => ‖F x * G x‖) t) ≤
      Real.sqrt (∫ t in a..b, W.indicator (fun x => ‖F x‖ ^ 2) t) *
        Real.sqrt (∫ t in a..b, ‖G t‖ ^ 2) := by
  let u : ℝ → ℝ := W.indicator (fun x => ‖F x‖)
  let v : ℝ → ℝ := fun x => ‖G x‖
  have hu0 : ∀ t, 0 ≤ u t := fun t => by
    dsimp [u]; by_cases ht : t ∈ W <;> simp [ht]
  have hv0 : ∀ t, 0 ≤ v t := fun t => norm_nonneg (G t)
  have hu2_eq : (fun t => (u t) ^ 2) = W.indicator (fun x => ‖F x‖ ^ 2) := by
    funext t; dsimp [u]; by_cases ht : t ∈ W <;> simp [ht]
  have huv_eq : (fun t => u t * v t) = W.indicator (fun x => ‖F x * G x‖) := by
    funext t; dsimp [u, v]; by_cases ht : t ∈ W <;> simp [ht]
  have hu2 : IntervalIntegrable (fun t => (u t) ^ 2) volume a b := by
    rw [hu2_eq]
    have hi := ((hF.norm).pow 2).intervalIntegrable (μ := volume) a b
    exact ⟨hi.1.indicator hW, hi.2.indicator hW⟩
  have hv2 : IntervalIntegrable (fun t => (v t) ^ 2) volume a b :=
    ((hG.norm).pow 2).intervalIntegrable (μ := volume) a b
  have huv : IntervalIntegrable (fun t => u t * v t) volume a b := by
    rw [huv_eq]
    have hi := ((hF.mul hG).norm).intervalIntegrable (μ := volume) a b
    exact ⟨hi.1.indicator hW, hi.2.indicator hW⟩
  have hcs := interval_cauchy_schwarz hab u v hu0 hv0 hu2 hv2 huv
  simpa only [hu2_eq, huv_eq] using hcs

/-- Uniform pointwise Cauchy-Schwarz bound on a masked Fourier coefficient. -/
theorem norm_maskedCoeff_le (W : Set ℝ) (hW : MeasurableSet W)
    (F G : ℝ → ℂ) (hF : Continuous F) (hG : Continuous G) (m : ℕ) :
    ‖GoldbachBeaumontLocalBessel.maskedCoeff W (fun t => F t * G t) m‖ ≤
      Real.sqrt (∫ t in (0 : ℝ)..1, W.indicator (fun x => ‖F x‖ ^ 2) t) *
        Real.sqrt (∫ t in (0 : ℝ)..1, ‖G t‖ ^ 2) := by
  unfold GoldbachBeaumontLocalBessel.maskedCoeff
  have hnorm_pt : ∀ t : ℝ,
      ‖W.indicator (fun u => (F u * G u) * conj (GoldbachBeaumontSampling.wave m u)) t‖ =
      W.indicator (fun x => ‖F x * G x‖) t := by
    intro t
    by_cases ht : t ∈ W
    · simp [ht, GoldbachBeaumontLocalBessel.wave_norm]
    · simp [ht]
  calc
    ‖∫ t in (0 : ℝ)..1,
        W.indicator (fun u => (F u * G u) * conj (GoldbachBeaumontSampling.wave m u)) t‖
      ≤ ∫ t in (0 : ℝ)..1,
          ‖W.indicator (fun u => (F u * G u) * conj (GoldbachBeaumontSampling.wave m u)) t‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by norm_num : (0 : ℝ) ≤ 1)
    _ = ∫ t in (0 : ℝ)..1, W.indicator (fun x => ‖F x * G x‖) t :=
        intervalIntegral.integral_congr (fun t _ => hnorm_pt t)
    _ ≤ _ := indicator_mul_cauchy_schwarz (by norm_num) W hW F G hF hG

/-- Short-window local Bessel bound for a masked product `F * G`, combining
`GoldbachBeaumontLocalBessel.masked_window_bessel` with cell Cauchy-Schwarz. -/
theorem masked_product_window_bessel {B : ℕ} (s : ℕ) (hB : 0 < B)
    (W : Set ℝ) (hW : MeasurableSet W) (F G : ℝ → ℂ) (hF : Continuous F) (hG : Continuous G)
    {E_F U_F U_G : ℝ} (hEF_pos : 0 < E_F) (_hUF_nn : 0 ≤ U_F) (hUG_pos : 0 < U_G)
    (hloc : ∀ j < B, (∫ t in ((j : ℝ) / B)..(((j : ℝ) + 1) / B),
      W.indicator (fun x => ‖F x‖ ^ 2) t) ≤ E_F)
    (hglobF : (∫ t in (0 : ℝ)..1, W.indicator (fun x => ‖F x‖ ^ 2) t) ≤ U_F)
    (hglobG : (∫ t in (0 : ℝ)..1, ‖G t‖ ^ 2) ≤ U_G) :
    (∑ m ∈ Icc s (s + B),
      ‖GoldbachBeaumontLocalBessel.maskedCoeff W (fun t => F t * G t) m‖ ^ 2) ≤
      2 * (1 + 4 * Real.pi) * (B : ℝ) * Real.sqrt E_F * Real.sqrt U_F * U_G := by
  let E := Real.sqrt E_F * Real.sqrt U_G
  have hE_pos : 0 < E := mul_pos (Real.sqrt_pos.mpr hEF_pos) (Real.sqrt_pos.mpr hUG_pos)
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hG2_cont : Continuous (fun t => ‖G t‖ ^ 2) := (hG.norm).pow 2
  have hcell : ∀ j < B,
      (∫ t in ((j : ℝ) / B)..(((j : ℝ) + 1) / B), W.indicator (fun u => ‖F u * G u‖) t) ≤ E := by
    intro j hj
    let a := (j : ℝ) / B
    let b := ((j : ℝ) + 1) / B
    have ha0 : 0 ≤ a := by dsimp [a]; positivity
    have hab : a ≤ b := by dsimp [a, b]; exact div_le_div_of_nonneg_right (by linarith) hBr.le
    have hb1 : b ≤ 1 := by
      dsimp [b]
      exact (div_le_one hBr).mpr (by exact_mod_cast (Nat.succ_le_of_lt hj))
    have hG_cell : (∫ t in a..b, ‖G t‖ ^ 2) ≤ U_G := by
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
        (hG2_cont.intervalIntegrable (μ := volume) 0 a) (hG2_cont.intervalIntegrable (μ := volume) a b)
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
        (hG2_cont.intervalIntegrable (μ := volume) 0 b) (hG2_cont.intervalIntegrable (μ := volume) b 1)
      have h1 : 0 ≤ ∫ t in (0 : ℝ)..a, ‖G t‖ ^ 2 :=
        intervalIntegral.integral_nonneg ha0 (fun t _ => sq_nonneg _)
      have h2 : 0 ≤ ∫ t in b..1, ‖G t‖ ^ 2 :=
        intervalIntegral.integral_nonneg hb1 (fun t _ => sq_nonneg _)
      linarith [hsplit1, hsplit2, h1, h2, hglobG]
    calc
      (∫ t in a..b, W.indicator (fun u => ‖F u * G u‖) t)
        ≤ Real.sqrt (∫ t in a..b, W.indicator (fun x => ‖F x‖ ^ 2) t) *
            Real.sqrt (∫ t in a..b, ‖G t‖ ^ 2) :=
          indicator_mul_cauchy_schwarz hab W hW F G hF hG
      _ ≤ Real.sqrt E_F * Real.sqrt U_G :=
          mul_le_mul (Real.sqrt_le_sqrt (hloc j hj)) (Real.sqrt_le_sqrt hG_cell)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hglob_prod : (∫ t in (0 : ℝ)..1, W.indicator (fun u => ‖F u * G u‖) t) ≤
      Real.sqrt U_F * Real.sqrt U_G := by
    calc
      _ ≤ Real.sqrt (∫ t in (0 : ℝ)..1, W.indicator (fun x => ‖F x‖ ^ 2) t) *
            Real.sqrt (∫ t in (0 : ℝ)..1, ‖G t‖ ^ 2) :=
          indicator_mul_cauchy_schwarz (by norm_num) W hW F G hF hG
      _ ≤ Real.sqrt U_F * Real.sqrt U_G :=
          mul_le_mul (Real.sqrt_le_sqrt hglobF) (Real.sqrt_le_sqrt hglobG)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hbessel := GoldbachBeaumontLocalBessel.masked_window_bessel
    B s hB W hW (fun t => F t * G t) (hF.mul hG) E hE_pos hcell
  calc
    (∑ m ∈ Icc s (s + B), ‖GoldbachBeaumontLocalBessel.maskedCoeff W (fun t => F t * G t) m‖ ^ 2)
      ≤ (2 * (1 + 4 * Real.pi) * (B : ℝ) * E) *
          (∫ t in (0 : ℝ)..1, W.indicator (fun u => ‖F u * G u‖) t) := hbessel
    _ ≤ (2 * (1 + 4 * Real.pi) * (B : ℝ) * E) * (Real.sqrt U_F * Real.sqrt U_G) :=
          mul_le_mul_of_nonneg_left hglob_prod (by positivity)
    _ = 2 * (1 + 4 * Real.pi) * (B : ℝ) * Real.sqrt E_F * Real.sqrt U_F * U_G := by
          dsimp [E]
          have hsq : Real.sqrt U_G * Real.sqrt U_G = U_G := Real.mul_self_sqrt hUG_pos.le
          calc
            (2 * (1 + 4 * Real.pi) * (B : ℝ) * (Real.sqrt E_F * Real.sqrt U_G)) *
                (Real.sqrt U_F * Real.sqrt U_G)
              = 2 * (1 + 4 * Real.pi) * (B : ℝ) * Real.sqrt E_F * Real.sqrt U_F *
                  (Real.sqrt U_G * Real.sqrt U_G) := by ring
            _ = 2 * (1 + 4 * Real.pi) * (B : ℝ) * Real.sqrt E_F * Real.sqrt U_F * U_G := by
                  rw [hsq]

/-- Narrow major-arc core around rationals `b / q` with `1 ≤ q ≤ R₀`, `0 ≤ b ≤ q`, width `rad`. -/
def chenNarrowArcs (R₀ : ℕ) (rad : ℝ) : Set ℝ :=
  ⋃ q ∈ Icc 1 R₀, ⋃ b ∈ Icc 0 q,
    Set.Icc ((b : ℝ) / (q : ℝ) - rad) ((b : ℝ) / (q : ℝ) + rad)

theorem chenNarrowArcs_measurable (R₀ : ℕ) (rad : ℝ) :
    MeasurableSet (chenNarrowArcs R₀ rad) := by
  unfold chenNarrowArcs
  exact Finset.measurableSet_biUnion _ fun _ _ =>
    Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Icc

/-- Every `t ∈ [0, 1]` outside `chenNarrowArcs R₀ rad` (when `R₀ * rad < 1`) has distance
strictly greater than `rad` from every rational `b / q` with `1 ≤ q ≤ R₀` and `b : ℤ`. -/
theorem notMem_chenNarrowArcs_dist_gt {R₀ : ℕ} {rad t : ℝ} (h0 : 0 ≤ rad)
    (hsmall : (R₀ : ℝ) * rad < 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hout : t ∉ chenNarrowArcs R₀ rad) {q : ℕ} (hq1 : 1 ≤ q) (hqR : q ≤ R₀) (b : ℤ) :
    rad < |t - (b : ℝ) / (q : ℝ)| := by
  have hqr : (0 : ℝ) < q := by positivity
  have hqrad : (q : ℝ) * rad < 1 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hqR) h0).trans_lt hsmall
  have hrad_inv : rad < 1 / (q : ℝ) := (lt_div_iff₀ hqr).mpr (by linarith)
  by_contra hle
  have habs := abs_le.mp (le_of_not_gt hle)
  have hb_nonneg : 0 ≤ b := by
    by_contra hb_neg
    have hb_le : (b : ℝ) ≤ -1 := by exact_mod_cast (show b ≤ -1 by omega)
    have hdiv : (b : ℝ) / (q : ℝ) ≤ -(1 / (q : ℝ)) := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right hb_le hqr.le
    linarith
  have hb_le_q : b ≤ (q : ℤ) := by
    by_contra hb_gt
    have hb_ge : ((q : ℤ) + 1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show (q : ℤ) + 1 ≤ b by omega)
    have hdiv : 1 + 1 / (q : ℝ) ≤ (b : ℝ) / (q : ℝ) := by
      have h1 : (1 : ℝ) + 1 / (q : ℝ) = ((q : ℝ) + 1) / (q : ℝ) := by field_simp [hqr.ne']
      rw [h1]
      exact div_le_div_of_nonneg_right (by push_cast at hb_ge; exact hb_ge) hqr.le
    linarith
  let bn : ℕ := b.toNat
  have hbn_eq : (bn : ℝ) = (b : ℝ) := by
    dsimp [bn]
    exact_mod_cast Int.toNat_of_nonneg hb_nonneg
  have hbn_mem : bn ∈ Icc 0 q := by
    dsimp [bn]
    refine mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩
    omega
  apply hout
  unfold chenNarrowArcs
  refine Set.mem_iUnion₂.mpr ⟨q, mem_Icc.mpr ⟨hq1, hqR⟩, Set.mem_iUnion₂.mpr ⟨bn, hbn_mem, ?_⟩⟩
  rw [hbn_eq]
  exact ⟨by linarith, by linarith⟩

/-- Smooth Cauchy-kernel majorization gives a clean `4 * π * R₀^2 * rad * M` integral bound
over `chenNarrowArcs R₀ rad` on any interval `[u, v]` (`u ≤ v`). -/
theorem chenNarrowArcs_integral_le {R₀ : ℕ} (hR₀ : 1 ≤ R₀) {rad u v M : ℝ}
    (hrad : 0 < rad) (huv : u ≤ v) (hM : 0 ≤ M) (F : ℝ → ℝ) (hFcont : Continuous F)
    (_hF0 : ∀ x, 0 ≤ F x) (hFM : ∀ x, F x ≤ M) :
    (∫ x in u..v, (chenNarrowArcs R₀ rad).indicator F x) ≤
      4 * Real.pi * (R₀ : ℝ) ^ 2 * rad * M := by
  let A : ℝ := 1 / rad
  have hA : 0 < A := by dsimp [A]; positivity
  let K : ℝ → ℝ := fun x =>
    ∑ q ∈ Icc 1 R₀, ∑ b ∈ Icc 0 q,
      (2 * M * rad ^ 2) * (A ^ 2 / (1 + (A * (x - (b : ℝ) / (q : ℝ))) ^ 2))
  have hK_cont : Continuous K := by
    dsimp [K]
    apply continuous_finsetSum
    intro q _
    apply continuous_finsetSum
    intro b _
    have hden : ∀ x : ℝ, (1 + (A * (x - (b : ℝ) / (q : ℝ))) ^ 2) ≠ 0 := fun _ => by positivity
    fun_prop
  have hK0 : ∀ x : ℝ, 0 ≤ K x := fun x =>
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
  have hpt : ∀ x : ℝ, (chenNarrowArcs R₀ rad).indicator F x ≤ K x := by
    intro x
    by_cases hx : x ∈ chenNarrowArcs R₀ rad
    · rw [Set.indicator_of_mem hx]
      unfold chenNarrowArcs at hx
      rcases Set.mem_iUnion₂.mp hx with ⟨q, hq, hx1⟩
      rcases Set.mem_iUnion₂.mp hx1 with ⟨b, hb, hx2⟩
      have habs : |x - (b : ℝ) / (q : ℝ)| ≤ rad := abs_le.mpr ⟨by linarith [hx2.1], by linarith [hx2.2]⟩
      have hprod : |A * (x - (b : ℝ) / (q : ℝ))| ≤ 1 := by
        rw [abs_mul, abs_of_pos hA]
        dsimp [A]
        rw [one_div, inv_mul_le_iff₀ hrad]
        linarith
      have hsq : (A * (x - (b : ℝ) / (q : ℝ))) ^ 2 ≤ 1 := by
        rw [← sq_abs]
        nlinarith [hprod, abs_nonneg (A * (x - (b : ℝ) / (q : ℝ)))]
      have hden_pos : 0 < 1 + (A * (x - (b : ℝ) / (q : ℝ))) ^ 2 := by positivity
      have hterm_ge1 : 1 ≤ 2 * rad ^ 2 * (A ^ 2 / (1 + (A * (x - (b : ℝ) / (q : ℝ))) ^ 2)) := by
        have hArad : rad ^ 2 * A ^ 2 = 1 := by dsimp [A]; field_simp [hrad.ne']
        rw [show 2 * rad ^ 2 * (A ^ 2 / (1 + (A * (x - (b : ℝ) / (q : ℝ))) ^ 2)) =
          (2 * (rad ^ 2 * A ^ 2)) / (1 + (A * (x - (b : ℝ) / (q : ℝ))) ^ 2) by ring, hArad]
        exact (one_le_div hden_pos).mpr (by linarith)
      have hsingle : F x ≤ (2 * M * rad ^ 2) * (A ^ 2 / (1 + (A * (x - (b : ℝ) / (q : ℝ))) ^ 2)) := by
        calc
          F x ≤ M * 1 := by linarith [hFM x]
          _ ≤ M * (2 * rad ^ 2 * (A ^ 2 / (1 + (A * (x - (b : ℝ) / (q : ℝ))) ^ 2))) :=
              mul_le_mul_of_nonneg_left hterm_ge1 hM
          _ = _ := by ring
      have h1 := single_le_sum (fun b' (_ : b' ∈ Icc 0 q) =>
        (by positivity : 0 ≤ (2 * M * rad ^ 2) * (A ^ 2 / (1 + (A * (x - (b' : ℝ) / (q : ℝ))) ^ 2)))) hb
      have h2 := single_le_sum (fun q' (_ : q' ∈ Icc 1 R₀) =>
        sum_nonneg (fun b' (_ : b' ∈ Icc 0 q') =>
          (by positivity : 0 ≤ (2 * M * rad ^ 2) * (A ^ 2 / (1 + (A * (x - (b' : ℝ) / (q' : ℝ))) ^ 2))))) hq
      exact hsingle.trans (h1.trans h2)
    · rw [Set.indicator_of_notMem hx]
      exact hK0 x
  have hi_ind : IntervalIntegrable ((chenNarrowArcs R₀ rad).indicator F) volume u v := by
    have hi := hFcont.intervalIntegrable (μ := volume) u v
    exact ⟨hi.1.indicator (chenNarrowArcs_measurable R₀ rad),
           hi.2.indicator (chenNarrowArcs_measurable R₀ rad)⟩
  calc
    (∫ x in u..v, (chenNarrowArcs R₀ rad).indicator F x)
      ≤ ∫ x in u..v, K x :=
        intervalIntegral.integral_mono_on huv hi_ind (hK_cont.intervalIntegrable u v) (fun x _ => hpt x)
    _ = ∑ q ∈ Icc 1 R₀, ∑ b ∈ Icc 0 q,
          (2 * M * rad ^ 2) * (∫ x in u..v, A ^ 2 / (1 + (A * (x - (b : ℝ) / (q : ℝ))) ^ 2)) := by
        dsimp [K]
        rw [intervalIntegral.integral_finsetSum]
        · refine sum_congr rfl fun q _ => ?_
          rw [intervalIntegral.integral_finsetSum]
          · refine sum_congr rfl fun b _ => intervalIntegral.integral_const_mul _ _
          · intro b _
            have hden : ∀ x : ℝ, (1 + (A * (x - (b : ℝ) / (q : ℝ))) ^ 2) ≠ 0 := fun _ => by positivity
            exact (Continuous.intervalIntegrable (by fun_prop) u v)
        · intro q _
          apply Continuous.intervalIntegrable _ u v
          apply continuous_finsetSum
          intro b _
          have hden : ∀ x : ℝ, (1 + (A * (x - (b : ℝ) / (q : ℝ))) ^ 2) ≠ 0 := fun _ => by positivity
          fun_prop
    _ ≤ ∑ q ∈ Icc 1 R₀, ∑ _b ∈ Icc 0 q, 2 * Real.pi * rad * M := by
        refine sum_le_sum fun q _ => sum_le_sum fun b _ => ?_
        have hcauchy := GoldbachBeaumontSmooth.cauchy_kernel_integral hA ((b : ℝ) / (q : ℝ)) u v
        have hmul := mul_le_mul_of_nonneg_left hcauchy (by positivity : 0 ≤ 2 * M * rad ^ 2)
        have hsimp : (2 * M * rad ^ 2) * (Real.pi * A) = 2 * Real.pi * rad * M := by
          dsimp [A]
          field_simp [hrad.ne']
        linarith [hmul, hsimp]
    _ ≤ ∑ _q ∈ Icc 1 R₀, (2 * (R₀ : ℝ)) * (2 * Real.pi * rad * M) := by
        refine sum_le_sum fun q hq => ?_
        rw [sum_const, Nat.card_Icc, Nat.sub_zero, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hqR := (mem_Icc.mp hq).2
        exact_mod_cast (by omega : q + 1 ≤ 2 * R₀)
    _ = 4 * Real.pi * (R₀ : ℝ) ^ 2 * rad * M := by
        rw [sum_const, Nat.card_Icc, show R₀ + 1 - 1 = R₀ by omega, nsmul_eq_mul]
        ring

/-- Uniform `O((log N)^2)` pointwise bound on the two frozen test profiles
`normalizedChen N` and `pairModel N a` on `Ioc (N / 2) N`. -/
theorem frozen_test_polylog_bound :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ᶠ N : ℕ in atTop, ∀ a : ℝ, 0 < a → a ≤ 1 →
      ∀ n ∈ Ioc (N / 2) N,
        |normalizedChen N n| ≤ C₀ * (Real.log (N : ℝ)) ^ 2 ∧
        |pairModel N a n| ≤ C₀ * (Real.log (N : ℝ)) ^ 2 := by
  let K₀ := (Real.exp (-Real.eulerMascheroniConstant))⁻¹
  have hK₀ : 0 < K₀ := inv_pos.mpr (Real.exp_pos _)
  let C₀ := max 1 ((K₀ + 1) ^ 2)
  have hC₀_ge1 : 1 ≤ C₀ := le_max_left _ _
  have hK1_ge1 : 1 ≤ K₀ + 1 := by linarith
  have hK1_le_sq : K₀ + 1 ≤ (K₀ + 1) ^ 2 := by nlinarith
  have hK1_le_C₀ : K₀ + 1 ≤ C₀ := hK1_le_sq.trans (le_max_right _ _)
  have hsq_le_C₀ : (K₀ + 1) ^ 2 ≤ C₀ := le_max_right _ _
  have hlim := cramer_normalization_limit.eventually (gt_mem_nhds (show K₀ < K₀ + 1 by linarith))
  refine ⟨C₀, hC₀_ge1, ?_⟩
  filter_upwards [hlim, eventually_ge_atTop (4 : ℕ)] with N hnorm hN
  intro a ha ha1 n hn
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hmN : modelNorm N ≤ (K₀ + 1) * Real.log (N : ℝ) :=
    (div_le_iff₀ hlog_pos).mp (le_of_lt hnorm)
  obtain ⟨hn_lo, hn_hi⟩ := mem_Ioc.mp hn
  have hn_pos : 0 < n := by omega
  constructor
  · have hcut_le : paperCutoff N - 1 ≤ N := by
      have hp : (N : ℝ) ^ (1 / 10 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num)
      rw [Real.rpow_one] at hp
      have hc : paperCutoff N ≤ N := Nat.ceil_le.mpr hp
      omega
    have hsn : sieveNormalizer N ≤ (K₀ + 1) * Real.log (N : ℝ) := by
      have hmono : modelNorm (paperCutoff N - 1) ≤ modelNorm N := modelNorm_mono hcut_le
      exact hmono.trans hmN
    have hbw : boxWeight N n ≤ Real.log (N : ℝ) := by
      unfold boxWeight
      split_ifs
      · exact ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (by exact_mod_cast hn_pos) (by exact_mod_cast hn_hi))
      · exact hlog_pos.le
    have hnn : 0 ≤ normalizedChen N n := mul_nonneg (normalizer_nonneg N) (boxWeight_nonneg N n)
    rw [abs_of_nonneg hnn]
    unfold normalizedChen
    calc
      sieveNormalizer N * boxWeight N n
        ≤ ((K₀ + 1) * Real.log (N : ℝ)) * Real.log (N : ℝ) :=
          mul_le_mul hsn hbw (boxWeight_nonneg N n) (by positivity)
      _ = (K₀ + 1) * (Real.log (N : ℝ)) ^ 2 := by ring
      _ ≤ C₀ * (Real.log (N : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right hK1_le_C₀ (sq_nonneg _)
  · let Y := modelLevel (a ^ 4) N
    have ha4_pos : 0 < a ^ 4 := pow_pos ha 4
    have ha4_le1 : a ^ 4 ≤ 1 := pow_le_one₀ ha.le ha1
    have hY_le : Y ≤ N := by
      have hp : (N : ℝ) ^ (a ^ 4) ≤ (N : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN1.le ha4_le1
      rw [Real.rpow_one] at hp
      have hc : ⌈(N : ℝ) ^ (a ^ 4)⌉₊ ≤ N := Nat.ceil_le.mpr hp
      dsimp [Y, modelLevel]
      omega
    have hmY : modelNorm Y ≤ (K₀ + 1) * Real.log (N : ℝ) := (modelNorm_mono hY_le).trans hmN
    have hc1 := cramer_bounds (Y + 1) n
    have hc2 := cramer_bounds (Y + 1) (n + 2)
    simp only [Nat.add_sub_cancel] at hc1 hc2
    have hpm_nn : 0 ≤ pairModel N a n := mul_nonneg hc1.1 hc2.1
    rw [abs_of_nonneg hpm_nn]
    unfold pairModel
    calc
      cramer (Y + 1) n * cramer (Y + 1) (n + 2)
        ≤ ((K₀ + 1) * Real.log (N : ℝ)) * ((K₀ + 1) * Real.log (N : ℝ)) :=
          mul_le_mul (hc1.2.trans hmY) (hc2.2.trans hmY) hc2.1 (by positivity)
      _ = (K₀ + 1) ^ 2 * (Real.log (N : ℝ)) ^ 2 := by ring
      _ ≤ C₀ * (Real.log (N : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right hsq_le_C₀ (sq_nonneg _)

/-- Three-zone frequency bound for an input sequence `f` on `Ioc (N / 2) N`:
polylogarithmic global `L²` saving `N / (log N)^10` on the intermediate annulus
`W_thick \ chenNarrowArcs R₀ rad`, and power saving `N^(1 - 2 * c)` on length-`1 / ⌈√N⌉`
cells in the deep minor arcs `(W_thick ∪ chenNarrowArcs R₀ rad)ᶜ`. -/
def ChenThreeZoneBound (N : ℕ) (κ c : ℝ) (f : ℕ → ℂ) : Prop :=
  let R₀ := ⌈(N : ℝ) ^ κ⌉₊
  let rad := (N : ℝ) ^ (-1 + κ)
  let B := chenRootBlock N
  let I := Ioc (N / 2) N
  ∃ W_thick : Set ℝ, MeasurableSet W_thick ∧
    (∫ t in (0 : ℝ)..1, (W_thick \ chenNarrowArcs R₀ rad).indicator
      (fun x => ‖fourierOn I f x‖ ^ 2) t) ≤
      (N : ℝ) / (Real.log (N : ℝ)) ^ 10 ∧
    ∀ j < B, (∫ t in ((j : ℝ) / B)..(((j : ℝ) + 1) / B),
      (W_thick ∪ chenNarrowArcs R₀ rad)ᶜ.indicator
        (fun x => ‖fourierOn I f x‖ ^ 2) t) ≤
      (N : ℝ) ^ (1 - 2 * c)

def ChenShortMainThreeZone (saving : ℝ → ℝ) : Prop :=
  ∀ {a : ℝ}, 0 < a → a ≤ 1 / 40200 → ∀ᶠ N : ℕ in atTop,
    ChenThreeZoneBound N (a ^ 4 / 32000) (saving a) (fun n => (mainDefect N a n : ℂ))

def ChenShortCramerThreeZone (saving : ℝ → ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ {a : ℝ}, 0 < a → a ≤ A → ∀ᶠ N : ℕ in atTop,
    ∀ tri pre : Bool, (tri = false ∨ pre = true) →
      ChenThreeZoneBound N (a ^ 3 / 100) (saving a) (chenRawCramerDefect N a tri pre)

/-- Master short-window exceptional-set lemma from a narrow-core `L^∞` bound
(`‖fourierOn I f t‖ ≤ N^(1 - 5*κ)`) and `ChenThreeZoneBound N κ c f`. -/
theorem chen_three_zone_exceptions {κ c μ C₀ : ℝ} (hκ : 0 < κ) (hc : 0 < c)
    (hμ : 0 < μ) (hC₀ : 1 ≤ C₀) :
    ∀ᶠ N : ℕ in atTop, ∀ (f : ℕ → ℂ),
      (∀ n ∈ Ioc (N / 2) N, ‖f n‖ ≤ (N : ℝ) ^ (c / 4)) →
      (∀ θ : ℝ, ‖fourierOn (Ioc (N / 2) N) f θ‖ ≤ (N : ℝ) ^ (1 - 5 * κ)) →
      ChenThreeZoneBound N κ c f →
      ∀ (h : ℕ → ℝ),
        (∀ n ∈ Ioc (N / 2) N, |h n| ≤ C₀ * (Real.log (N : ℝ)) ^ 2) →
        ∀ start W : ℕ, (N : ℝ) ^ (1 / 2 : ℝ) ≤ W →
          ∃ E : Finset ℕ, (E.card : ℝ) ≤ (W : ℝ) * (N : ℝ) ^ (-(c / 8)) ∧
            ∀ m ∈ Icc start (start + W), m ∈ boxTargets N → Nat.mod m 6 = 4 → m ∉ E →
              |boxConv N (fun n => (f n).re) h m| ≤
                min ((Real.log (N : ℝ))⁻¹) μ * (m : ℝ) * (paperSeries m + 1) := by
  classical
  have ho_narrow := ((isLittleO_log_rpow_rpow_atTop 3 (show 0 < 7 * κ / 2 by positivity)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (gt_mem_nhds (show 0 < 1 / (12 * Real.sqrt Real.pi * C₀) by positivity))
  have ho_deep_log := ((isLittleO_log_rpow_rpow_atTop 1 (show 0 < c / 4 by positivity)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / 3 by positivity))
  have ho_bessel := ((isLittleO_log_rpow_rpow_atTop 4 (show 0 < c / 8 by positivity)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (gt_mem_nhds (show 0 < 1 / (4 * Real.sqrt 2 * (1 + 4 * Real.pi) * C₀ ^ 2) by positivity))
  have hlog_top := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ho_narrow, ho_deep_log, ho_bessel,
    hlog_top.eventually_ge_atTop (max (3 * C₀ + 1) ((3 * C₀) / μ + 1)),
    ((tendsto_rpow_atTop (show 0 < κ by positivity)).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1,
    ((tendsto_rpow_atTop (show 0 < c / 4 by positivity)).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (3 / μ + 1),
    eventually_ge_atTop (16 : ℕ)]
    with N hnar hdeep_log hbess hlog_big hNκ hNc hN
  intro f hf_amp hf_sup hzone h hh start W hroot
  change max (3 * C₀ + 1) ((3 * C₀) / μ + 1) ≤ Real.log (N : ℝ) at hlog_big
  change (1 : ℝ) ≤ (N : ℝ) ^ κ at hNκ
  change 3 / μ + 1 ≤ (N : ℝ) ^ (c / 4) at hNc
  obtain ⟨W_thick, hW_meas, hann_L2, hdeep_cell⟩ := hzone
  let R₀ := ⌈(N : ℝ) ^ κ⌉₊
  let rad := (N : ℝ) ^ (-1 + κ)
  let B := chenRootBlock N
  let I := Ioc (N / 2) N
  let G : ℕ → ℂ := fun n => (h n : ℂ)
  let Fhat := fourierOn I f
  let Ghat := fourierOn I G
  let P : ℝ → ℂ := fun t => Fhat t * Ghat t
  let Z₁ := chenNarrowArcs R₀ rad
  let Z₂ := W_thick \ Z₁
  let Z₃ := (W_thick ∪ Z₁)ᶜ
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hlog1 : 1 ≤ Real.log (N : ℝ) := by
    have := (le_max_left (3 * C₀ + 1) ((3 * C₀) / μ + 1)).trans hlog_big
    linarith
  have hB_pos : 0 < B := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hN_pos _)
  have hBW : B ≤ W := Nat.ceil_le.mpr hroot
  have hI_sub : I ⊆ range (N + 1) := fun n hn => mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hn).2)
  let U_G : ℝ := C₀ ^ 2 * (N : ℝ) * (Real.log (N : ℝ)) ^ 4
  have hUG_pos : 0 < U_G := by dsimp [U_G]; positivity
  have hG_L2 : (∫ t in (0 : ℝ)..1, ‖Ghat t‖ ^ 2) ≤ U_G := by
    dsimp [Ghat, G]
    rw [fourierOn_real_L2_eq hI_sub h]
    calc
      (∑ n ∈ I, (h n) ^ 2)
        ≤ ∑ _n ∈ I, (C₀ * (Real.log (N : ℝ)) ^ 2) ^ 2 := by
          refine sum_le_sum fun n hn => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hh n hn) 2
      _ ≤ (N : ℝ) * (C₀ * (Real.log (N : ℝ)) ^ 2) ^ 2 := by
          rw [sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          exact_mod_cast (show I.card ≤ N by simp [I])
      _ = U_G := by dsimp [U_G]; ring
  let θ_target := min ((Real.log (N : ℝ))⁻¹) μ
  have hθ_pos : 0 < θ_target := lt_min (inv_pos.mpr hlog_pos) hμ
  -- 1. Narrow core Z₁ pointwise bound
  have hR₀_ge1 : 1 ≤ R₀ := Nat.one_le_ceil_iff.mpr (Real.rpow_pos_of_pos hN_pos κ)
  have hR₀_le : (R₀ : ℝ) ≤ 2 * (N : ℝ) ^ κ := by
    have hlt := (Nat.ceil_lt_add_one (Real.rpow_nonneg hN_pos.le κ)).le
    linarith [hNκ]
  have hrad_pos : 0 < rad := Real.rpow_pos_of_pos hN_pos _
  have hZ₁_L2 : (∫ t in (0 : ℝ)..1, Z₁.indicator (fun x => ‖Fhat x‖ ^ 2) t) ≤
      16 * Real.pi * (N : ℝ) ^ (1 - 7 * κ) := by
    have hsup2 : ∀ x : ℝ, ‖Fhat x‖ ^ 2 ≤ ((N : ℝ) ^ (1 - 5 * κ)) ^ 2 :=
      fun x => pow_le_pow_left₀ (norm_nonneg _) (hf_sup x) 2
    have hint := chenNarrowArcs_integral_le hR₀_ge1 hrad_pos (by norm_num : (0 : ℝ) ≤ 1)
      (sq_nonneg _) (fun x => ‖Fhat x‖ ^ 2) (((fourierOn_continuous I f).norm).pow 2)
      (fun _ => sq_nonneg _) hsup2
    apply hint.trans
    have hR2 : (R₀ : ℝ) ^ 2 ≤ 4 * ((N : ℝ) ^ κ) ^ 2 := by
      nlinarith [hR₀_le, (Nat.cast_nonneg R₀ : (0 : ℝ) ≤ R₀)]
    calc
      4 * Real.pi * (R₀ : ℝ) ^ 2 * rad * ((N : ℝ) ^ (1 - 5 * κ)) ^ 2
        ≤ 4 * Real.pi * (4 * ((N : ℝ) ^ κ) ^ 2) * rad * ((N : ℝ) ^ (1 - 5 * κ)) ^ 2 := by
          gcongr
      _ = 16 * Real.pi * (((N : ℝ) ^ κ) ^ 2 * (N : ℝ) ^ (-1 + κ) * ((N : ℝ) ^ (1 - 5 * κ)) ^ 2) := by
          dsimp [rad]; ring
      _ = 16 * Real.pi * (N : ℝ) ^ (1 - 7 * κ) := by
          congr 1
          rw [← Real.rpow_mul_natCast hN_pos.le, ← Real.rpow_mul_natCast hN_pos.le,
              ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
          congr 1
          push_cast
          ring
  have hZ₁_pt : ∀ m : ℕ, ‖GoldbachBeaumontLocalBessel.maskedCoeff Z₁ P m‖ ≤
      (θ_target / 3) * (N : ℝ) := by
    intro m
    have hcs := norm_maskedCoeff_le Z₁ (chenNarrowArcs_measurable R₀ rad) Fhat Ghat
      (fourierOn_continuous I f) (fourierOn_continuous I G) m
    have hprod_le : (∫ t in (0 : ℝ)..1, Z₁.indicator (fun x => ‖Fhat x‖ ^ 2) t) *
        (∫ t in (0 : ℝ)..1, ‖Ghat t‖ ^ 2) ≤
        (16 * Real.pi * C₀ ^ 2) * (Real.log (N : ℝ)) ^ 4 * (N : ℝ) ^ (2 - 7 * κ) := by
      calc
        _ ≤ (16 * Real.pi * (N : ℝ) ^ (1 - 7 * κ)) * U_G :=
            mul_le_mul hZ₁_L2 hG_L2 (intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _)
              (by positivity)
        _ = (16 * Real.pi * C₀ ^ 2) * (Real.log (N : ℝ)) ^ 4 * ((N : ℝ) ^ (1 - 7 * κ) * (N : ℝ)) := by
            dsimp [U_G]; ring
        _ = _ := by
            congr 1
            rw [show (2 - 7 * κ : ℝ) = (1 - 7 * κ) + 1 by ring, Real.rpow_add hN_pos, Real.rpow_one]
    have hsqrt_le : Real.sqrt ((16 * Real.pi * C₀ ^ 2) * (Real.log (N : ℝ)) ^ 4 * (N : ℝ) ^ (2 - 7 * κ)) =
        4 * Real.sqrt Real.pi * C₀ * (Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (1 - 7 * κ / 2) := by
      have h1 : (16 * Real.pi * C₀ ^ 2) * (Real.log (N : ℝ)) ^ 4 * (N : ℝ) ^ (2 - 7 * κ) =
          (4 * Real.sqrt Real.pi * C₀ * (Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (1 - 7 * κ / 2)) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le,
            ← Real.rpow_mul_natCast hN_pos.le]
        ring_nf
      rw [h1, Real.sqrt_sq (by positivity)]
    have hcs' : ‖GoldbachBeaumontLocalBessel.maskedCoeff Z₁ P m‖ ≤
        4 * Real.sqrt Real.pi * C₀ * (Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (1 - 7 * κ / 2) := by
      calc
        _ ≤ Real.sqrt ((∫ t in (0 : ℝ)..1, Z₁.indicator (fun x => ‖Fhat x‖ ^ 2) t) *
              (∫ t in (0 : ℝ)..1, ‖Ghat t‖ ^ 2)) := by
            rw [Real.sqrt_mul (intervalIntegral.integral_nonneg (by norm_num) fun t _ => by
              by_cases ht : t ∈ Z₁ <;> simp [ht])]
            exact hcs
        _ ≤ Real.sqrt ((16 * Real.pi * C₀ ^ 2) * (Real.log (N : ℝ)) ^ 4 * (N : ℝ) ^ (2 - 7 * κ)) :=
            Real.sqrt_le_sqrt hprod_le
        _ = _ := hsqrt_le
    refine hcs'.trans ?_
    -- Show 4 * √π * C₀ * (log N)^2 * N^(1 - 7*κ/2) ≤ (θ_target / 3) * N
    have hnar' : (Real.log (N : ℝ)) ^ 3 / (N : ℝ) ^ (7 * κ / 2) < 1 / (12 * Real.sqrt Real.pi * C₀) := by
      simpa only [Function.comp_apply, Real.rpow_ofNat] using hnar
    have hpow_pos := Real.rpow_pos_of_pos hN_pos (7 * κ / 2)
    have h12_pos : 0 < 12 * Real.sqrt Real.pi * C₀ := by positivity
    have hstep1 : 12 * Real.sqrt Real.pi * C₀ * (Real.log (N : ℝ)) ^ 3 ≤ (N : ℝ) ^ (7 * κ / 2) := by
      have h1 := (div_lt_iff₀ hpow_pos).mp hnar'
      have h2 := mul_lt_mul_of_pos_left h1 h12_pos
      have h3 : (12 * Real.sqrt Real.pi * C₀) * (1 / (12 * Real.sqrt Real.pi * C₀) * (N : ℝ) ^ (7 * κ / 2)) =
          (N : ℝ) ^ (7 * κ / 2) := by field_simp [h12_pos.ne']
      have h4 : (12 * Real.sqrt Real.pi * C₀) * ((Real.log (N : ℝ)) ^ 3) =
          12 * Real.sqrt Real.pi * C₀ * (Real.log (N : ℝ)) ^ 3 := by ring
      linarith [h2, h3, h4]
    have hbound_log : 4 * Real.sqrt Real.pi * C₀ * (Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (-(7 * κ / 2)) ≤
        (Real.log (N : ℝ))⁻¹ / 3 := by
      rw [Real.rpow_neg hN_pos.le, ← div_eq_mul_inv, div_le_iff₀ hpow_pos]
      have hinv : ((Real.log (N : ℝ))⁻¹ / 3) * (N : ℝ) ^ (7 * κ / 2) ≥
          ((Real.log (N : ℝ))⁻¹ / 3) * (12 * Real.sqrt Real.pi * C₀ * (Real.log (N : ℝ)) ^ 3) :=
        mul_le_mul_of_nonneg_left hstep1 (by positivity)
      have hcancel : ((Real.log (N : ℝ))⁻¹ / 3) * (12 * Real.sqrt Real.pi * C₀ * (Real.log (N : ℝ)) ^ 3) =
          4 * Real.sqrt Real.pi * C₀ * (Real.log (N : ℝ)) ^ 2 := by
        field_simp [hlog_pos.ne']
        ring
      linarith [hinv, hcancel]
    have hlog_le_θ : (Real.log (N : ℝ))⁻¹ ≤ θ_target := by
      dsimp [θ_target]
      apply le_min le_rfl
      have hbig2 := ((le_max_right (3 * C₀ + 1) ((3 * C₀) / μ + 1)).trans hlog_big)
      have hμ_ge : 1 / μ ≤ Real.log (N : ℝ) := by
        have h3C : 1 / μ ≤ (3 * C₀) / μ := div_le_div_of_nonneg_right (by linarith) hμ.le
        linarith
      exact (inv_le_iff_one_le_mul₀ hlog_pos).mpr ((div_le_iff₀ hμ).mp hμ_ge |>.trans_eq (mul_comm ..))
    have hrpow_split : (N : ℝ) ^ (1 - 7 * κ / 2) = (N : ℝ) ^ (-(7 * κ / 2)) * (N : ℝ) := by
      rw [show (1 - 7 * κ / 2 : ℝ) = -(7 * κ / 2) + 1 by ring, Real.rpow_add hN_pos, Real.rpow_one]
    rw [hrpow_split]
    calc
      4 * Real.sqrt Real.pi * C₀ * (Real.log (N : ℝ)) ^ 2 * ((N : ℝ) ^ (-(7 * κ / 2)) * (N : ℝ))
        = (4 * Real.sqrt Real.pi * C₀ * (Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (-(7 * κ / 2))) * (N : ℝ) := by ring
      _ ≤ ((Real.log (N : ℝ))⁻¹ / 3) * (N : ℝ) := mul_le_mul_of_nonneg_right hbound_log hN_pos.le
      _ ≤ (θ_target / 3) * (N : ℝ) := by gcongr
  -- 2. Annulus Z₂ pointwise bound
  have hZ₂_pt : ∀ m : ℕ, ‖GoldbachBeaumontLocalBessel.maskedCoeff Z₂ P m‖ ≤
      (θ_target / 3) * (N : ℝ) := by
    intro m
    have hcs := norm_maskedCoeff_le Z₂ (hW_meas.diff (chenNarrowArcs_measurable R₀ rad)) Fhat Ghat
      (fourierOn_continuous I f) (fourierOn_continuous I G) m
    have hprod_le : (∫ t in (0 : ℝ)..1, Z₂.indicator (fun x => ‖Fhat x‖ ^ 2) t) *
        (∫ t in (0 : ℝ)..1, ‖Ghat t‖ ^ 2) ≤ (C₀ * (N : ℝ) / (Real.log (N : ℝ)) ^ 3) ^ 2 := by
      calc
        _ ≤ ((N : ℝ) / (Real.log (N : ℝ)) ^ 10) * U_G :=
            mul_le_mul hann_L2 hG_L2 (intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _)
              (by positivity)
        _ = (C₀ * (N : ℝ) / (Real.log (N : ℝ)) ^ 3) ^ 2 := by
            dsimp [U_G]
            field_simp [hlog_pos.ne']
    have hcs' : ‖GoldbachBeaumontLocalBessel.maskedCoeff Z₂ P m‖ ≤
        C₀ * (N : ℝ) / (Real.log (N : ℝ)) ^ 3 := by
      calc
        _ ≤ Real.sqrt ((∫ t in (0 : ℝ)..1, Z₂.indicator (fun x => ‖Fhat x‖ ^ 2) t) *
              (∫ t in (0 : ℝ)..1, ‖Ghat t‖ ^ 2)) := by
            rw [Real.sqrt_mul (intervalIntegral.integral_nonneg (by norm_num) fun t _ => by
              by_cases ht : t ∈ Z₂ <;> simp [ht])]
            exact hcs
        _ ≤ Real.sqrt ((C₀ * (N : ℝ) / (Real.log (N : ℝ)) ^ 3) ^ 2) := Real.sqrt_le_sqrt hprod_le
        _ = _ := Real.sqrt_sq (by positivity)
    refine hcs'.trans ?_
    have hθ_ge : C₀ / (Real.log (N : ℝ)) ^ 3 ≤ θ_target / 3 := by
      dsimp [θ_target]
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3), le_min_iff]
      constructor
      · have hbig1 : 3 * C₀ ≤ Real.log (N : ℝ) := by
          have := (le_max_left (3 * C₀ + 1) ((3 * C₀) / μ + 1)).trans hlog_big
          linarith
        have hsq : 3 * C₀ ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith [hbig1, hlog1]
        rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hlog_pos 3)]
        have hrhs : (Real.log (N : ℝ))⁻¹ * (Real.log (N : ℝ)) ^ 3 = (Real.log (N : ℝ)) ^ 2 := by
          field_simp [hlog_pos.ne']
        linarith [hsq, hrhs]
      · have hbig2 : (3 * C₀) / μ ≤ Real.log (N : ℝ) := by
          have := (le_max_right (3 * C₀ + 1) ((3 * C₀) / μ + 1)).trans hlog_big
          linarith
        have hcube : (3 * C₀) / μ ≤ (Real.log (N : ℝ)) ^ 3 := by
          have hp2 : 1 ≤ (Real.log (N : ℝ)) ^ 2 := one_le_pow₀ hlog1
          have hp3 : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ 3 := by nlinarith [hp2, hlog1]
          linarith
        rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hlog_pos 3)]
        have := (div_le_iff₀ hμ).mp hcube
        linarith [mul_comm ((Real.log (N : ℝ)) ^ 3) μ]
    calc
      C₀ * (N : ℝ) / (Real.log (N : ℝ)) ^ 3 = (C₀ / (Real.log (N : ℝ)) ^ 3) * (N : ℝ) := by ring
      _ ≤ (θ_target / 3) * (N : ℝ) := mul_le_mul_of_nonneg_right hθ_ge hN_pos.le
  -- 3. Deep minor-arc zone Z₃ short-window Bessel bound
  let E_F := (N : ℝ) ^ (1 - 2 * c)
  let U_F := 2 * (N : ℝ) ^ (1 + c / 2)
  have hEF_pos : 0 < E_F := Real.rpow_pos_of_pos hN_pos _
  have hUF_pos : 0 < U_F := by dsimp [U_F]; positivity
  have hZ₃_meas : MeasurableSet Z₃ := (hW_meas.union (chenNarrowArcs_measurable R₀ rad)).compl
  have hZ₃_glob : (∫ t in (0 : ℝ)..1, Z₃.indicator (fun x => ‖Fhat x‖ ^ 2) t) ≤ U_F := by
    have hpt : ∀ t : ℝ, Z₃.indicator (fun x => ‖Fhat x‖ ^ 2) t ≤ ‖Fhat t‖ ^ 2 := by
      intro t; by_cases ht : t ∈ Z₃ <;> simp [ht]
    have hi_ind : IntervalIntegrable (Z₃.indicator (fun x => ‖Fhat x‖ ^ 2)) volume 0 1 := by
      have hi := (((fourierOn_continuous I f).norm).pow 2).intervalIntegrable (μ := volume) 0 1
      exact ⟨hi.1.indicator hZ₃_meas, hi.2.indicator hZ₃_meas⟩
    calc
      _ ≤ ∫ t in (0 : ℝ)..1, ‖Fhat t‖ ^ 2 :=
          intervalIntegral.integral_mono_on (by norm_num) hi_ind
            ((((fourierOn_continuous I f).norm).pow 2).intervalIntegrable 0 1) (fun t _ => hpt t)
      _ ≤ 2 * ∑ n ∈ I, ‖f n‖ ^ 2 := fourierOn_complex_L2_le hI_sub f
      _ ≤ 2 * ∑ _n ∈ I, ((N : ℝ) ^ (c / 4)) ^ 2 := by
          gcongr with n hn
          exact hf_amp n hn
      _ ≤ 2 * ((N : ℝ) * ((N : ℝ) ^ (c / 4)) ^ 2) := by
          rw [sum_const, nsmul_eq_mul]
          gcongr
          exact_mod_cast (show I.card ≤ N by simp [I])
      _ = U_F := by
          dsimp [U_F]
          congr 1
          rw [← Real.rpow_mul_natCast hN_pos.le,
              show (1 + c / 2 : ℝ) = 1 + (c / 4) * (2 : ℕ) by push_cast; ring,
              Real.rpow_add hN_pos, Real.rpow_one]
  let T_deep := (N : ℝ) ^ (1 - c / 4)
  have hT_deep_pos : 0 < T_deep := Real.rpow_pos_of_pos hN_pos _
  have hT_deep_le : T_deep ≤ (θ_target / 3) * (N : ℝ) := by
    have hsplit : T_deep = (N : ℝ) ^ (-(c / 4)) * (N : ℝ) := by
      dsimp [T_deep]
      rw [show (1 - c / 4 : ℝ) = -(c / 4) + 1 by ring, Real.rpow_add hN_pos, Real.rpow_one]
    rw [hsplit]
    apply mul_le_mul_of_nonneg_right _ hN_pos.le
    dsimp [θ_target]
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3), le_min_iff]
    have hpow_pos := Real.rpow_pos_of_pos hN_pos (c / 4)
    constructor
    · have hd' : Real.log (N : ℝ) / (N : ℝ) ^ (c / 4) < 1 / 3 := by
        simpa only [Function.comp_apply, Real.rpow_one] using hdeep_log
      have h1 := (div_lt_iff₀ hpow_pos).mp hd'
      rw [Real.rpow_neg hN_pos.le, inv_mul_le_iff₀ hpow_pos]
      have h2 : (Real.log (N : ℝ))⁻¹ * (3 * Real.log (N : ℝ)) = 3 := by
        field_simp [hlog_pos.ne']
      have h3 := mul_le_mul_of_nonneg_left (show 3 * Real.log (N : ℝ) ≤ (N : ℝ) ^ (c / 4) by linarith)
        (inv_nonneg.mpr hlog_pos.le)
      linarith [h2, h3]
    · rw [Real.rpow_neg hN_pos.le, inv_mul_le_iff₀ hpow_pos]
      have h1 : 3 / μ ≤ (N : ℝ) ^ (c / 4) := by linarith [hNc]
      have h2 := (div_le_iff₀ hμ).mp h1
      linarith [mul_comm ((N : ℝ) ^ (c / 4)) μ]
  have hone_block : ∀ s : ℕ, ∃ E_s : Finset ℕ,
      (E_s.card : ℝ) ≤ (B : ℝ) * ((1 / 2 : ℝ) * (N : ℝ) ^ (-(c / 8))) ∧
      ∀ m ∈ Icc s (s + B), m ∉ E_s →
        ‖GoldbachBeaumontLocalBessel.maskedCoeff Z₃ P m‖ ≤ T_deep := by
    intro s
    let E_s := (Icc s (s + B)).filter
      (fun m => T_deep ≤ ‖GoldbachBeaumontLocalBessel.maskedCoeff Z₃ P m‖)
    refine ⟨E_s, ?_, ?_⟩
    · have hbess_s := masked_product_window_bessel s hB_pos Z₃ hZ₃_meas Fhat Ghat
        (fourierOn_continuous I f) (fourierOn_continuous I G) hEF_pos hUF_pos.le hUG_pos
        hdeep_cell hZ₃_glob hG_L2
      have hcheb : (E_s.card : ℝ) * T_deep ^ 2 ≤
          ∑ m ∈ Icc s (s + B), ‖GoldbachBeaumontLocalBessel.maskedCoeff Z₃ P m‖ ^ 2 := by
        calc
          (E_s.card : ℝ) * T_deep ^ 2 = ∑ _m ∈ E_s, T_deep ^ 2 := by simp
          _ ≤ ∑ m ∈ E_s, ‖GoldbachBeaumontLocalBessel.maskedCoeff Z₃ P m‖ ^ 2 :=
              sum_le_sum fun m hm => pow_le_pow_left₀ hT_deep_pos.le (mem_filter.mp hm).2 2
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => sq_nonneg _
      apply le_of_mul_le_mul_right _ (sq_pos_of_pos hT_deep_pos)
      apply (hcheb.trans hbess_s).trans
      -- Simplify √E_F * √U_F = √2 * N^(1 - 3*c/4)
      have hsqrt_EF_UF : Real.sqrt E_F * Real.sqrt U_F = Real.sqrt 2 * (N : ℝ) ^ (1 - 3 * c / 4) := by
        rw [← Real.sqrt_mul hEF_pos.le]
        have heq : E_F * U_F = (Real.sqrt 2 * (N : ℝ) ^ (1 - 3 * c / 4)) ^ 2 := by
          dsimp [E_F, U_F]
          rw [mul_pow, Real.sq_sqrt (by norm_num), ← Real.rpow_mul_natCast hN_pos.le]
          rw [show (N : ℝ) ^ (1 - 2 * c) * (2 * (N : ℝ) ^ (1 + c / 2)) =
            2 * ((N : ℝ) ^ (1 - 2 * c) * (N : ℝ) ^ (1 + c / 2)) by ring, ← Real.rpow_add hN_pos]
          congr 2
          push_cast
          ring
        rw [heq, Real.sqrt_sq (by positivity)]
      rw [show 2 * (1 + 4 * Real.pi) * (B : ℝ) * Real.sqrt E_F * Real.sqrt U_F * U_G =
            2 * (1 + 4 * Real.pi) * (B : ℝ) * (Real.sqrt E_F * Real.sqrt U_F) * U_G by ring,
          hsqrt_EF_UF]
      have hbess' : (Real.log (N : ℝ)) ^ 4 / (N : ℝ) ^ (c / 8) <
          1 / (4 * Real.sqrt 2 * (1 + 4 * Real.pi) * C₀ ^ 2) := by
        simpa only [Function.comp_apply, Real.rpow_ofNat] using hbess
      have hc8_pos := Real.rpow_pos_of_pos hN_pos (c / 8)
      have hK_pos : 0 < 4 * Real.sqrt 2 * (1 + 4 * Real.pi) * C₀ ^ 2 := by positivity
      have hcoef : 2 * (1 + 4 * Real.pi) * Real.sqrt 2 * C₀ ^ 2 * (Real.log (N : ℝ)) ^ 4 ≤
          (1 / 2 : ℝ) * (N : ℝ) ^ (c / 8) := by
        have h1 := (div_lt_iff₀ hc8_pos).mp hbess'
        have h2 := mul_lt_mul_of_pos_left h1 hK_pos
        have h3 : (4 * Real.sqrt 2 * (1 + 4 * Real.pi) * C₀ ^ 2) *
            (1 / (4 * Real.sqrt 2 * (1 + 4 * Real.pi) * C₀ ^ 2) * (N : ℝ) ^ (c / 8)) =
            (N : ℝ) ^ (c / 8) := by field_simp [hK_pos.ne']
        have h4 : (4 * Real.sqrt 2 * (1 + 4 * Real.pi) * C₀ ^ 2) * ((Real.log (N : ℝ)) ^ 4) =
            2 * (2 * (1 + 4 * Real.pi) * Real.sqrt 2 * C₀ ^ 2 * (Real.log (N : ℝ)) ^ 4) := by ring
        linarith [h2, h3, h4]
      calc
        2 * (1 + 4 * Real.pi) * (B : ℝ) * (Real.sqrt 2 * (N : ℝ) ^ (1 - 3 * c / 4)) * U_G
          = (B : ℝ) * (2 * (1 + 4 * Real.pi) * Real.sqrt 2 * C₀ ^ 2 * (Real.log (N : ℝ)) ^ 4) *
              ((N : ℝ) ^ (1 - 3 * c / 4) * (N : ℝ)) := by dsimp [U_G]; ring
        _ ≤ (B : ℝ) * ((1 / 2 : ℝ) * (N : ℝ) ^ (c / 8)) *
              ((N : ℝ) ^ (1 - 3 * c / 4) * (N : ℝ)) := by
            gcongr
        _ = (B : ℝ) * ((1 / 2 : ℝ) * (N : ℝ) ^ (-(c / 8))) * T_deep ^ 2 := by
            dsimp [T_deep]
            have hexp : (N : ℝ) ^ (c / 8) * ((N : ℝ) ^ (1 - 3 * c / 4) * (N : ℝ)) =
                (N : ℝ) ^ (-(c / 8)) * ((N : ℝ) ^ (1 - c / 4)) ^ 2 := by
              have h1 : (N : ℝ) ^ (c / 8) * ((N : ℝ) ^ (1 - 3 * c / 4) * (N : ℝ)) =
                  ((N : ℝ) ^ (c / 8) * (N : ℝ) ^ (1 - 3 * c / 4)) * (N : ℝ) := by ring
              have h2 : (N : ℝ) ^ (-(c / 8)) * ((N : ℝ) ^ (1 - c / 4)) ^ 2 =
                  ((N : ℝ) ^ (c / 8) * (N : ℝ) ^ (1 - 3 * c / 4)) * (N : ℝ) := by
                rw [← Real.rpow_mul_natCast hN_pos.le, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
                have hexp_eq : -(c / 8) + (1 - c / 4) * (2 : ℕ) = (c / 8 + (1 - 3 * c / 4)) + 1 := by
                  push_cast; ring
                rw [hexp_eq, Real.rpow_add hN_pos, Real.rpow_one]
              rw [h1, h2]
            calc
              (B : ℝ) * ((1 / 2 : ℝ) * (N : ℝ) ^ (c / 8)) * ((N : ℝ) ^ (1 - 3 * c / 4) * (N : ℝ))
                = (1 / 2 : ℝ) * (B : ℝ) * ((N : ℝ) ^ (c / 8) * ((N : ℝ) ^ (1 - 3 * c / 4) * (N : ℝ))) := by ring
              _ = (1 / 2 : ℝ) * (B : ℝ) * ((N : ℝ) ^ (-(c / 8)) * ((N : ℝ) ^ (1 - c / 4)) ^ 2) := by rw [hexp]
              _ = _ := by ring
    · intro m hm hout
      exact (lt_of_not_ge fun hge => hout (mem_filter.mpr ⟨hm, hge⟩)).le
  obtain ⟨E, hE_card, hE_good⟩ := chen_cover_short_exception_sets hB_pos hBW start
    ((1 / 2 : ℝ) * (N : ℝ) ^ (-(c / 8))) (by positivity)
    (fun m => ‖GoldbachBeaumontLocalBessel.maskedCoeff Z₃ P m‖ ≤ T_deep) hone_block
  refine ⟨E, ?_, ?_⟩
  · linarith [hE_card]
  · intro m hwin hm h6 hout
    have hmN : (N : ℝ) ≤ m := by
      obtain ⟨hl, _⟩ := mem_Icc.mp hm
      change (5 * N + 3) / 4 ≤ m at hl
      exact_mod_cast (show N ≤ m by omega)
    have hser : 1 ≤ paperSeries m + 1 := by
      linarith only [singularConstant_pos.le.trans (paperSeries_floor h6)]
    have hpart := windowProduct_partition3 N f G m Z₁ W_thick
      (chenNarrowArcs_measurable R₀ rad) hW_meas
    have h1 := hZ₁_pt m
    have h2 := hZ₂_pt m
    have h3 := (hE_good m hwin hout).trans hT_deep_le
    have htot : ‖windowProduct N f G m‖ ≤ θ_target * (N : ℝ) := by
      rw [hpart]
      have htri1 := norm_add_le
        (GoldbachBeaumontLocalBessel.maskedCoeff Z₁ P m + GoldbachBeaumontLocalBessel.maskedCoeff Z₂ P m)
        (GoldbachBeaumontLocalBessel.maskedCoeff Z₃ P m)
      have htri2 := norm_add_le
        (GoldbachBeaumontLocalBessel.maskedCoeff Z₁ P m)
        (GoldbachBeaumontLocalBessel.maskedCoeff Z₂ P m)
      linarith [htri1, htri2, h1, h2, h3]
    rw [window_product_real]
    apply (Complex.abs_re_le_norm _).trans (htot.trans ?_)
    calc
      θ_target * (N : ℝ) ≤ θ_target * (m : ℝ) := mul_le_mul_of_nonneg_left hmN hθ_pos.le
      _ ≤ θ_target * (m : ℝ) * (paperSeries m + 1) :=
          le_mul_of_one_le_right (mul_nonneg hθ_pos.le (Nat.cast_nonneg _)) hser

/-- Logarithmic-budget local main comparison, weakening `(N : ℝ)^(-(a^4)/32000)` to `(log N)⁻¹`. -/
def ChenShortMainComparisonLog (saving : ℝ → ℝ) : Prop :=
  ∀ {a : ℝ}, 0 < a → a ≤ 1 / 40200 →
    ∀ᶠ N : ℕ in atTop, ∀ h : ℕ → ℝ, (h = normalizedChen N ∨ h = pairModel N a) →
      let P := modelLevel (a ^ 4) N + 1
      (∀ n, inWindow N n → 0 ≤ h n ∧ |h n| ≤ max |normalizedChen N n| |cramer P n * cramer P (n + 2)|) →
      ∀ start W : ℕ, (N : ℝ) ^ (1 / 2 : ℝ) ≤ W → W ≤ 2 * N →
        ∃ E : Finset ℕ, (E.card : ℝ) ≤ (W : ℝ) * (N : ℝ) ^ (-(saving a)) ∧
          ∀ m ∈ Icc start (start + W), m ∈ boxTargets N → Nat.mod m 6 = 4 → m ∉ E →
            boxConv N (rawSurrogate N a) h m ≤ boxConv N (normalizedChen N) h m +
              6 * (Real.log (N : ℝ))⁻¹ * (m : ℝ) * (paperSeries m + 1)

/-- Deriving `ChenShortMainComparisonLog (fun a => saving a / 8)` from `ChenShortMainThreeZone saving`. -/
theorem chen_main_comparison_log_of_three_zone {saving : ℝ → ℝ}
    (hsave : ∀ {a : ℝ}, 0 < a → a ≤ 1 / 40200 → 0 < saving a)
    (hyp : ChenShortMainThreeZone saving) :
    ChenShortMainComparisonLog (fun a => saving a / 8) := by
  intro a ha ha'
  classical
  let b := a ^ 4
  let κ := b / 32000
  let c := saving a
  have hb : 0 < b := pow_pos ha 4
  have hb1 : b ≤ 1 := pow_le_one₀ ha.le (by linarith)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hc : 0 < c := hsave ha ha'
  obtain ⟨C₀, hC₀, hpoly⟩ := frozen_test_polylog_bound
  have hlog_o := ((isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0 : ℝ) < 1 / 100)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hyp ha ha', whole_main_fourier ha ha',
    chen_main_defect_subpower ha ha' (show 0 < c / 4 by positivity),
    chen_three_zone_exceptions hκ hc zero_lt_one hC₀, hpoly, hlog_o,
    main_level_geometry ha ha', chen_main_pointwise ha ha',
    switched_pointwise a a (by linarith) ha, square_error_convolution, square_error_amplitude,
    multiplier_height ha ha', raw_surrogate_height ha ha',
    proper_power_mass_sharp (by norm_num : (0 : ℝ) < 1 / 10),
    frozen_test_subpower hb hb1 (by norm_num : (0 : ℝ) < 1 / 40) 1,
    eventually_ge_atTop (32 : ℕ)]
    with N hzone hwhole hamp hexcep hpolyN hlogo hgeom hstart hswitch hsquare hsquare₀
      hmult hraw hpp htest hN
  intro h hprof P hh start W hroot hWN
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hpN : (0 : ℝ) < N := zero_lt_one.trans hN1
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hf_amp : ∀ n ∈ Ioc (N / 2) N, ‖(mainDefect N a n : ℂ)‖ ≤ (N : ℝ) ^ (c / 4) := by
    intro n hn
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hamp n hn
  have hf_sup : ∀ θ : ℝ, ‖fourierOn (Ioc (N / 2) N) (fun n => (mainDefect N a n : ℂ)) θ‖ ≤
      (N : ℝ) ^ (1 - 5 * κ) := by
    intro θ
    have hw := hwhole θ
    change ‖fourierOn (Ioc (N / 2) N) (fun n => (mainDefect N a n : ℂ)) θ‖ ≤ (N : ℝ) ^ (1 - a ^ 4 / 6400) at hw
    have hexp : 1 - a ^ 4 / 6400 = 1 - 5 * κ := by dsimp [κ, b]; ring
    rwa [hexp] at hw
  have hh_poly : ∀ n ∈ Ioc (N / 2) N, |h n| ≤ C₀ * (Real.log (N : ℝ)) ^ 2 := by
    intro n hn
    have hbounds := hpolyN a ha (by linarith) n hn
    rcases hprof with rfl | rfl
    · exact hbounds.1
    · exact hbounds.2
  obtain ⟨E, hE, herr⟩ := hexcep (fun n => (mainDefect N a n : ℂ)) hf_amp hf_sup hzone h hh_poly start W hroot
  refine ⟨E, hE, ?_⟩
  intro m hwin hm h₆ hout
  have hmN : N ≤ m := by have hm' := (mem_Icc.mp hm).1; change (5 * N + 3) / 4 ≤ m at hm'; omega
  let L := (Real.log (N : ℝ))⁻¹
  let G := (m : ℝ) * (paperSeries m + 1)
  have hser : 1 ≤ paperSeries m + 1 := by linarith only [singularConstant_pos.le.trans (paperSeries_floor h₆)]
  have hGN : (N : ℝ) ≤ G := (by exact_mod_cast hmN : (N : ℝ) ≤ m).trans
    (le_mul_of_one_le_right (Nat.cast_nonneg _) hser)
  have hG₀ : 0 ≤ G := hpN.le.trans hGN
  have hL : 0 ≤ L := inv_nonneg.mpr hlog_pos.le
  have hpow_le_L : (N : ℝ) ^ (-(1 / 100 : ℝ)) ≤ L := by
    have ho' : Real.log (N : ℝ) / (N : ℝ) ^ (1 / 100 : ℝ) < 1 := by
      simpa only [Function.comp_apply, Real.rpow_one] using hlogo
    have hp100 := Real.rpow_pos_of_pos hpN (1 / 100 : ℝ)
    have hlt := (div_lt_iff₀ hp100).mp ho'
    rw [one_mul] at hlt
    rw [Real.rpow_neg hpN.le]
    exact inv_anti₀ hlog_pos hlt.le
  have hbound {r : ℝ} (hr : r ≤ 99 / 100) : (N : ℝ) ^ r ≤ L * G := by
    calc
      (N : ℝ) ^ r ≤ (N : ℝ) ^ (99 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1.le hr
      _ = (N : ℝ) ^ (-(1 / 100 : ℝ)) * (N : ℝ) := by
          rw [show (99 / 100 : ℝ) = -(1 / 100) + 1 by norm_num, Real.rpow_add hpN, Real.rpow_one]
      _ ≤ L * G := mul_le_mul hpow_le_L hGN hpN.le hL
  have hmain_raw := herr m hwin hm h₆ hout
  have hmin_le : min L 1 ≤ L := min_le_left _ _
  have hmain : -(L * G) ≤ boxConv N (mainDefect N a) h m := by
    have h1 := (abs_le.mp hmain_raw).1
    simp only [Complex.ofReal_re] at h1
    have h2 : min L 1 * (m : ℝ) * (paperSeries m + 1) ≤ L * G := by
      dsimp [G]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hmin_le hG₀
    linarith [h1, h2]
  have h₄₀ (n : ℕ) (hn : inWindow N n) : |h n| ≤ (N : ℝ) ^ (1 / 40 : ℝ) := by
    apply (hh n hn).2.trans
    simpa only [one_mul] using htest n hn
  have h₂₀ (n : ℕ) (hn : inWindow N n) :=
    (h₄₀ n hn).trans (Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num : (1 / 40 : ℝ) ≤ 1 / 20))
  have hsq := (abs_le.mp (hsquare h h₄₀ m hm)).2
  have hsq' : boxConv N (squareError N) h m ≤ L * G := by
    rw [mul_assoc] at hsq
    exact hsq.trans (mul_le_mul_of_nonneg_right hpow_le_L hG₀)
  let Y := modelLevel b N
  let Z := modelLevel (1 / 10) N
  let Z' := modelLevel (1 / 6) N
  let A := paperCutoff N
  let B_cut := ⌈(N : ℝ) ^ (1 / 3 - a)⌉₊
  let D := chenLevel N a
  let D' := ⌈(N : ℝ) ^ (3 / 10 : ℝ)⌉₊
  have hB_cut : B_cut ≤ N + 1 := (Nat.ceil_le.mpr (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith : 1 / 3 - a ≤ 1)) :
    B_cut ≤ N).trans (Nat.le_succ _)
  have hZV : Z ≤ Z' := Nat.sub_le_sub_right (Nat.ceil_mono
    (Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num : (1 / 10 : ℝ) ≤ 1 / 6))) 1
  let bad := fun n : ℕ => if n ∈ properPowers N then ArithmeticFunction.vonMangoldt n * |primeMultiplier N a n| else 0
  let edge := fun n : ℕ => if N < n + 2 then |rawSurrogate N a n| else 0
  have hpos (n : ℕ) (hn : inWindow N n) :
      rawSurrogate N a n + mainDefect N a n ≤ normalizedChen N n + squareError N n + bad n + edge n := by
    have hb₀ : 0 ≤ bad n := by
      by_cases hmem : n ∈ properPowers N
      · rw [show bad n = ArithmeticFunction.vonMangoldt n * |primeMultiplier N a n| from ite_eq_left hmem]
        exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (abs_nonneg _)
      · rw [show bad n = 0 from ite_eq_right hmem]
    by_cases hnu : n + 2 ≤ N
    · rw [main_defect_identity a n hnu hB_cut]
      let Dp := fun p => max (Z + 1) (slabLevel N a (Nat.log 2 p))
      have hcut (p : ℕ) (_ : A ≤ p) (_ : p < B_cut) : Z < Dp p := (Nat.lt_succ_self _).trans_le (le_max_left ..)
      obtain ⟨hzD, hz'D, _, _, _, _, _, _, _, _, hsl⟩ := hgeom
      have hst := hstart D D' D (hZV.trans_lt hzD) hz'D hzD Dp hcut n hn.1 hnu
      have hDp (p : ℕ) (hm_p : p ∈ midFactors A B_cut (n + 2)) : Dp p = slabLevel N a (Nat.log 2 p) := by
        have hpr := Nat.prime_of_mem_primeFactors (mem_filter.mp hm_p).1
        have hpN_le : p ≤ N := by have hlt := (mem_filter.mp hm_p).2.2; omega
        have hsp : p ∈ slabPrimes N a :=
          mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.two_le, hpN_le⟩, hpr⟩, (mem_filter.mp hm_p).2⟩
        exact max_eq_right (hsl _ (mem_image_of_mem _ hsp)).1
      have hei : chenPositiveMain Y Z A B_cut D Dp (n + 2) =
          chenPositiveMain Y Z A B_cut D (fun p => slabLevel N a (Nat.log 2 p)) (n + 2) := by
        unfold chenPositiveMain; rw [sum_congr rfl fun p hp => by rw [hDp p hp]]
      let w := if n.Prime then ArithmeticFunction.vonMangoldt n else 0
      let v := switchedCost a * paperPreSieve N a true n * bandRosserWeight Y Z' D true n * tripleLambda N a (n + 2)
      change w * paperPreSieve N a true (n + 2) * chenPositiveMain Y Z A B_cut D Dp (n + 2) - v +
        w * (paperPreSieve N a false (n + 2) - paperPreSieve N a true (n + 2)) *
          bandRosserWeight Y Z D' true (n + 2) ≤ _ at hst
      rw [hei] at hst
      have hew : ArithmeticFunction.vonMangoldt n * primeMultiplier N a n ≤ w * primeMultiplier N a n + bad n := by
        by_cases hp : n.Prime
        · dsimp only [w]; rw [ite_eq_left hp]; exact le_add_of_nonneg_right hb₀
        · dsimp only [w]; rw [ite_eq_right hp, zero_mul, zero_add]
          by_cases hpp_n : IsPrimePow n
          · have hmem : n ∈ properPowers N :=
              mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hn.2), hpp_n, hp⟩
            rw [show bad n = ArithmeticFunction.vonMangoldt n * |primeMultiplier N a n| from ite_eq_left hmem]
            exact mul_le_mul_of_nonneg_left (le_abs_self _) ArithmeticFunction.vonMangoldt_nonneg
          · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp_n, zero_mul]; exact hb₀
      have hwstart : w * primeMultiplier N a n - v ≤ chenSwitched N a a n := by
        change w * (paperPreSieve N a true (n + 2) *
          chenPositiveMain Y Z A B_cut D (fun p => slabLevel N a (Nat.log 2 p)) (n + 2) +
          (paperPreSieve N a false (n + 2) - paperPreSieve N a true (n + 2)) *
            bandRosserWeight Y Z D' true (n + 2)) - v ≤ _
        linarith only [hst]
      change _ - v ≤ _ + _ + _ + _
      rw [show edge n = 0 from ite_eq_right (not_lt.mpr hnu), add_zero]
      linarith only [hew, hwstart, hswitch n]
    · have hF := mul_nonneg (normalizer_nonneg N) (boxWeight_nonneg N n)
      simp only [mainDefect, ite_eq_right hnu, add_zero,
        show edge n = |rawSurrogate N a n| from ite_eq_left (lt_of_not_ge hnu)]
      change 0 ≤ normalizedChen N n at hF
      linarith only [hF, (hsquare₀ n).1, hb₀, le_abs_self (rawSurrogate N a n)]
  have htot := boxConv_mono_left (m := m) hpos (fun n hn => (hh n hn).1)
  have hlin (f₁ g₁ : ℕ → ℝ) : boxConv N (fun n => f₁ n + g₁ n) h m = boxConv N f₁ h m + boxConv N g₁ h m := by
    rw [boxConv_on_overlap, boxConv_on_overlap, boxConv_on_overlap, ← sum_add_distrib]
    apply sum_congr rfl; intro n _; ring
  rw [hlin (rawSurrogate N a) (mainDefect N a),
      hlin (fun n => normalizedChen N n + squareError N n + bad n) edge,
      hlin (fun n => normalizedChen N n + squareError N n) bad,
      hlin (normalizedChen N) (squareError N)] at htot
  let V := overlap N m
  have hwin_ov (n : ℕ) (hn : n ∈ V) : inWindow N n ∧ inWindow N (m - n) := by
    obtain ⟨hl, hu⟩ := mem_Icc.mp hn
    change max (N / 2 + 1) (m - N) ≤ n at hl; change n ≤ min N (m - (N / 2 + 1)) at hu
    dsimp only [inWindow]; omega
  let Zs := (N : ℝ) ^ (1 / 20 : ℝ)
  have hZs := Real.rpow_nonneg hpN.le (1 / 20 : ℝ)
  have hbad : boxConv N bad h m ≤ L * G := by
    let T := V.filter (· ∈ properPowers N)
    have ht : T ⊆ properPowers N := fun p hp => (mem_filter.mp hp).2
    rw [boxConv_on_overlap]
    have he : (∑ n ∈ V, bad n * h (m - n)) = ∑ n ∈ T, bad n * h (m - n) := by
      symm; apply sum_subset (filter_subset ..); intro p hp hout'
      rw [show bad p = 0 from ite_eq_right (fun hm_p => hout' (mem_filter.mpr ⟨hp, hm_p⟩)), zero_mul]
    rw [he]
    have hr (n : ℕ) (hn : n ∈ T) : bad n * h (m - n) ≤ Real.log (N : ℝ) * (Zs * Zs) := by
      have hw := hwin_ov n (mem_filter.mp hn).1
      have hn₀ : 0 < n := by have := hw.1.1; omega
      have hΛ := ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast hn₀ : (0 : ℝ) < n) (by exact_mod_cast hw.1.2 : (n : ℝ) ≤ N))
      rw [show bad n = ArithmeticFunction.vonMangoldt n * |primeMultiplier N a n| from ite_eq_left (ht hn), mul_assoc]
      exact mul_le_mul hΛ
        (mul_le_mul (hmult n hw.1) ((le_abs_self _).trans (h₂₀ _ hw.2)) (hh _ hw.2).1 hZs)
        (mul_nonneg (abs_nonneg _) (hh _ hw.2).1) (Real.log_natCast_nonneg _)
    apply (sum_le_sum hr).trans
    rw [sum_const, nsmul_eq_mul, ← mul_assoc]
    have hc_card := mul_le_mul_of_nonneg_right
      (by exact_mod_cast card_le_card ht : (T.card : ℝ) ≤ (properPowers N).card) (Real.log_natCast_nonneg N)
    apply (mul_le_mul_of_nonneg_right (hc_card.trans hpp) (mul_nonneg hZs hZs)).trans
    change (N : ℝ) ^ (1 / 2 + 1 / 10 : ℝ) * ((N : ℝ) ^ (1 / 20 : ℝ) * (N : ℝ) ^ (1 / 20 : ℝ)) ≤ L * G
    rw [← Real.rpow_add hpN, ← Real.rpow_add hpN]
    exact hbound (by norm_num)
  have hedge : boxConv N edge h m ≤ 2 * (L * G) := by
    rw [boxConv_on_overlap]
    let T := V.filter (fun n => N < n + 2)
    have he : (∑ n ∈ V, edge n * h (m - n)) = ∑ n ∈ T, edge n * h (m - n) := by
      symm; apply sum_subset (filter_subset ..); intro n hn hnot
      rw [show edge n = 0 from ite_eq_right (fun hlt => hnot (mem_filter.mpr ⟨hn, hlt⟩)), zero_mul]
    rw [he]
    have hT : T ⊆ Ioc (N - 2) N := by
      intro n hn; have hw := (hwin_ov n (mem_filter.mp hn).1).1.2; have hl := (mem_filter.mp hn).2
      exact mem_Ioc.mpr ⟨by omega, hw⟩
    have hc_card : T.card ≤ 2 := (card_le_card hT).trans (by rw [Nat.card_Ioc]; omega)
    have hrow (n : ℕ) (hn : n ∈ T) : edge n * h (m - n) ≤ Zs * Zs := by
      have hw := hwin_ov n (mem_filter.mp hn).1
      rw [show edge n = |rawSurrogate N a n| from ite_eq_left (mem_filter.mp hn).2]
      exact mul_le_mul (hraw n hw.1) ((le_abs_self _).trans (h₂₀ _ hw.2)) (hh _ hw.2).1 hZs
    apply (sum_le_sum hrow).trans
    rw [sum_const, nsmul_eq_mul]
    apply mul_le_mul (by exact_mod_cast hc_card) _ (mul_nonneg hZs hZs) (by norm_num)
    change (N : ℝ) ^ (1 / 20 : ℝ) * (N : ℝ) ^ (1 / 20 : ℝ) ≤ L * G
    rw [← Real.rpow_add hpN]
    exact hbound (by norm_num)
  change _ ≤ _ + 6 * L * (m : ℝ) * (paperSeries m + 1)
  dsimp only [G] at *
  linarith only [htot, hmain, hsq', hbad, hedge, mul_nonneg hL hG₀]

/-- Deriving `ChenShortCramerComparison (fun a => saving a / 8)` from `ChenShortCramerThreeZone saving`. -/
theorem chen_cramer_comparison_of_three_zone {saving : ℝ → ℝ}
    (hsave : ∀ {a : ℝ}, 0 < a → a ≤ 1 / 40200 → 0 < saving a)
    (hyp : ChenShortCramerThreeZone saving) :
    ChenShortCramerComparison (fun a => saving a / 8) := by
  classical
  obtain ⟨A₁, hA₁, hzone_all⟩ := hyp
  obtain ⟨A₀, C_mod, hA₀, hC_mod, hcore⟩ := original_variable_model
  obtain ⟨D_corr, J_corr, hD_corr, hcorr⟩ := beta_spectral_correlation
  obtain ⟨B₀, hB₀, habs⟩ := absorb_sieve_polynomial (mul_pos hC_mod hD_corr) J_corr
  obtain ⟨A_amp, hA_amp, hamp_all⟩ := chen_cramer_defect_subpower
  obtain ⟨K_tr, hK_tr, htr⟩ := truncate_frozen_test
  obtain ⟨C₀, hC₀, hpoly⟩ := frozen_test_polylog_bound
  let A_top := min (min A₁ A₀) (min (min B₀ A_amp) (1 / 40200))
  have hA_top : 0 < A_top := lt_min (lt_min hA₁ hA₀) (lt_min (lt_min hB₀ hA_amp) (by norm_num))
  refine ⟨A_top, 2 * (1 + K_tr), hA_top, by positivity, ?_⟩
  intro a ha ha'
  have ha_A₁ : a ≤ A₁ := ha'.trans ((min_le_left ..).trans (min_le_left ..))
  have ha_A₀ : a ≤ A₀ := ha'.trans ((min_le_left ..).trans (min_le_right ..))
  have ha_B₀ : a ≤ B₀ := ha'.trans ((min_le_right ..).trans ((min_le_left ..).trans (min_le_left ..)))
  have ha_amp : a ≤ A_amp := ha'.trans ((min_le_right ..).trans ((min_le_left ..).trans (min_le_right ..)))
  have ha_402 : a ≤ 1 / 40200 := ha'.trans ((min_le_right ..).trans (min_le_right ..))
  have ha_le1 : a ≤ 1 := by linarith
  let κ := a ^ 3 / 100
  let c := saving a
  let μ := Real.exp (-1 / (2 * a))
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hc : 0 < c := hsave ha ha_402
  have hμ : 0 < μ := Real.exp_pos _
  have hpow8 : 1 ≤ (1 / a) ^ 8 := one_le_pow₀ ((one_le_div ha).mpr ha_le1)
  let T := 1 + K_tr * (1 / a) ^ 8
  have hT_ge1 : 1 ≤ T := by
    dsimp [T]
    have hnn : 0 ≤ K_tr * (1 / a) ^ 8 := by positivity
    linarith
  have hT_pos : 0 < T := zero_lt_one.trans_le hT_ge1
  have hT_le : T ≤ (1 + K_tr) * (1 / a) ^ 8 := by dsimp [T]; linarith only [hpow8]
  filter_upwards [hzone_all ha ha_A₁, hcore a ha ha_A₀, hcorr a ha (by linarith : a ≤ 1 / 20200),
    hamp_all ha ha_amp (show 0 < c / 4 by positivity),
    chen_three_zone_exceptions hκ hc hμ hC₀, hpoly,
    htr a ha (by linarith) 1,
    beta_sieve_height ha ha_le1 (by norm_num : (0 : ℝ) < 1 / 40),
    model_edge_height ha (by linarith) (by norm_num : (0 : ℝ) < 1 / 40),
    (model_level_bounds (pow_pos ha 4)).1.eventually_ge_atTop 3,
    eventually_ge_atTop (16 : ℕ)]
    with N hzoneN hcoreN hcorrN hampN hexcep hpolyN htrN hpre hraw hY hN
  let Y := modelLevel (a ^ 4) N
  let P := ⌈(N : ℝ) ^ a⌉₊
  let R := ⌈(N : ℝ) ^ (a ^ 3)⌉₊
  let I := Ioc (N / 2) N
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN_gt1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hP : P ≤ N := Nat.ceil_le.mpr (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1 ha_le1)
  have hcut : modelLevel a N + 1 = P :=
    Nat.sub_add_cancel (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (zero_lt_one.trans hN_gt1) _))
  have hr : 2 ≤ R := by
    have h1 := Real.one_lt_rpow hN_gt1 (pow_pos ha 3)
    exact_mod_cast h1.trans_le (Nat.le_ceil _)
  intro tri pre hcase h hprof hh start W hroot hWN
  let F_gap := presievedGap N a tri pre
  let h₀ := fun n => if n ∈ properPowers N then 0 else h n
  let h' := fun n => h₀ n / T
  have hv (n : ℕ) (hn : inWindow N n) : |h n| ≤ max |normalizedChen N n| |1 * cramer (Y + 1) n * cramer (Y + 1) (n + 2)| := by
    simpa only [one_mul, Y, pairModel] using hh n hn
  have htr' := htrN h hv
  have ht_pre (n : ℕ) (hn : inWindow N n) :
      |h' n| ≤ paperPreSieve N a true n * paperPreSieve N a true (n + 2) := by
    dsimp [h']
    rw [abs_div, abs_of_pos hT_pos, div_le_iff₀ hT_pos]
    have h₀' := htr'.1 n hn
    have hn₀ : 0 < n := by have := hn.1; omega
    have h₁ := (presieve_model_sandwich hn₀ (N := N) (a := a) hY).2
    have h₂ := (presieve_model_sandwich (by omega : 0 < n + 2) (N := N) (a := a) hY).2
    have hprod := mul_le_mul h₁ h₂ (cramer_bounds _ _).1 ((cramer_bounds _ _).1.trans h₁)
    simp only [abs_one] at h₀'
    exact h₀'.trans ((mul_le_mul_of_nonneg_left hprod hT_pos.le).trans_eq (mul_comm ..))
  have hh'_poly : ∀ n ∈ I, |h' n| ≤ C₀ * (Real.log (N : ℝ)) ^ 2 := by
    intro n hn
    have hbounds := hpolyN a ha ha_le1 n hn
    have hh_le : |h n| ≤ C₀ * (Real.log (N : ℝ)) ^ 2 := by
      rcases hprof with rfl | rfl
      · exact hbounds.1
      · exact hbounds.2
    have hh₀_le : |h₀ n| ≤ |h n| := by
      dsimp [h₀]; split_ifs <;> simp
    dsimp [h']
    rw [abs_div, abs_of_pos hT_pos]
    exact (div_le_self (abs_nonneg _) hT_ge1).trans (hh₀_le.trans hh_le)
  let F_def := chenRawCramerDefect N a tri pre
  obtain ⟨hfour, hE_smooth⟩ := hcoreN tri pre
  have hf_sup : ∀ θ : ℝ, ‖fourierOn I F_def θ‖ ≤ (N : ℝ) ^ (1 - 5 * κ) := by
    intro θ
    have hw := hfour θ
    change ‖fourierOn I F_def θ‖ ≤ (N : ℝ) ^ (1 - a ^ 3 / 20) at hw
    have hexp : 1 - a ^ 3 / 20 = 1 - 5 * κ := by dsimp [κ]; ring
    rwa [hexp] at hw
  have hf_amp : ∀ n ∈ I, ‖F_def n‖ ≤ (N : ℝ) ^ (c / 4) := hampN tri pre
  obtain ⟨E, hE, herr⟩ := hexcep F_def hf_amp hf_sup (hzoneN tri pre hcase) h' hh'_poly start W hroot
  refine ⟨E, hE, ?_⟩
  intro m hwin hm h6 hout
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp hm
  change (5 * N + 3) / 4 ≤ m at hlo; change m ≤ 7 * N / 4 at hhi
  have hNm : N ≤ m := by omega
  have hmN : m ≤ 2 * N := by omega
  let f_raw := rawModelDifference N a P tri
  let E₀ := smoothedWeight (R ^ 2) (N / R ^ 4) (smoothDenominator R) I (roughModelDifference N a P tri)
  let E_sm := fun n => if n ∈ I then E₀ n else 0
  let s_pre := fun n => paperPreSieve N a pre (preArgument tri n)
  let G_sm := fun n => (E_sm (modelArgument tri n) * (s_pre n : ℂ)).re
  let Ω := paperPreSieve N a true
  let Z_sp := fun n => spectralSieve R (modelArgument tri n)
  have hZ₀ (n : ℕ) : 0 ≤ Z_sp n := mul_nonneg (mul_nonneg (norm_positive _).le (Nat.cast_nonneg _))
    (MeasureTheory.integral_nonneg fun ξ => mul_nonneg (norm_nonneg _) (gain_product_bounds hr ξ _).1)
  have hpoint (n : ℕ) : |G_sm n| ≤ C_mod * Real.exp (-1 / a) * Z_sp n * |s_pre n| := by
    apply (Complex.abs_re_le_norm ..).trans; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hE_smooth (modelArgument tri n)) (abs_nonneg _)
  let U := ∑ n ∈ overlap N m, Z_sp n * |s_pre n| * |Ω (m - n)| * |Ω (m - n + 2)|
  have hc_U : U ≤ D_corr * (1 / a) ^ J_corr * (N : ℝ) * (paperSeries m + 1) := by
    cases tri
    · exact hcorrN m h6 hmN 0 ![true, pre, true, true]
    · exact hcorrN m h6 hmN 1 ![true, pre, true, true]
  have hG_bound : |boxConv N G_sm h' m| ≤ C_mod * Real.exp (-1 / a) * U := by
    rw [boxConv_on_overlap]; apply (abs_sum_le_sum_abs ..).trans
    dsimp only [U]; rw [mul_sum]; apply sum_le_sum; intro n hn'
    obtain ⟨hl, hu⟩ := mem_Icc.mp hn'
    change max (N / 2 + 1) (m - N) ≤ n at hl; change n ≤ min N (m - (N / 2 + 1)) at hu
    have hwin_mn : inWindow N (m - n) := by dsimp [inWindow]; omega
    have ha_mn := (ht_pre (m - n) hwin_mn).trans (le_abs_self _); rw [abs_mul] at ha_mn
    rw [abs_mul]
    have hg₀ := mul_nonneg (mul_nonneg (mul_nonneg hC_mod.le (Real.exp_pos (-1 / a)).le) (hZ₀ n)) (abs_nonneg (s_pre n))
    exact (mul_le_mul (hpoint n) ha_mn (abs_nonneg _) hg₀).trans_eq (by dsimp only [Ω]; ring)
  have he_gap (n : ℕ) : F_gap n = (F_def n).re + G_sm n := by
    change (f_raw (modelArgument tri n)).re * s_pre n = _
    dsimp only [F_def, chenRawCramerDefect, f_raw, E₀, E_sm, s_pre, G_sm, R, P, I]
    rw [← Complex.add_re, ← add_mul, sub_add_cancel]; simp
  have hsum_gap : boxConv N F_gap h' m = boxConv N (fun n => (F_def n).re) h' m + boxConv N G_sm h' m := by
    simp only [boxConv_on_overlap, he_gap, add_mul, sum_add_distrib]
  have hcore' := herr m hwin hm h6 hout
  have hS_pos : 0 ≤ paperSeries m + 1 := by linarith only [singularConstant_pos.le.trans (paperSeries_floor h6)]
  have hcore_μ : |boxConv N (fun n => (F_def n).re) h' m| ≤ μ * (m : ℝ) * (paperSeries m + 1) := by
    apply hcore'.trans
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (mul_nonneg (Nat.cast_nonneg _) hS_pos)
  have h₂ := hG_bound.trans (mul_le_mul_of_nonneg_left hc_U (by positivity))
  have he' := habs a ha ha_B₀
  have h₃ := mul_le_mul he' (by exact_mod_cast hNm : (N : ℝ) ≤ m) (Nat.cast_nonneg _) (Real.exp_pos _).le
  have h₄ := mul_le_mul_of_nonneg_right h₃ hS_pos
  have hbase : |boxConv N F_gap h' m| ≤ 2 * μ * (m : ℝ) * (paperSeries m + 1) := by
    rw [hsum_gap]; apply (abs_add_le ..).trans
    dsimp [μ] at hcore_μ ⊢
    linarith only [hcore_μ, h₂, h₄]
  have hlin : boxConv N F_gap h' m = T⁻¹ * boxConv N F_gap h₀ m := by
    simpa only [h', div_eq_inv_mul] using box_scalar_right N m T⁻¹ F_gap h₀
  rw [hlin, abs_mul, abs_of_pos (inv_pos.mpr hT_pos), inv_mul_eq_div, div_le_iff₀ hT_pos] at hbase
  have hsize (n : ℕ) (hn : inWindow N n) : |F_gap n| ≤ (N : ℝ) ^ (1 / 20 : ℝ) := by
    obtain ⟨hl, hu⟩ := hn
    have hm_arg : modelArgument tri n ∈ Ioc (N / 2) (N + 2) := by
      cases tri <;> dsimp [modelArgument] <;> apply mem_Ioc.mpr <;> omega
    have hp_arg : 0 < preArgument tri n ∧ preArgument tri n ≤ 2 * N := by
      cases tri <;> dsimp [preArgument] <;> omega
    have h₁ := (Complex.abs_re_le_norm _).trans (hraw P hP tri _ hm_arg)
    have h₂' := hpre pre _ hp_arg.1 hp_arg.2
    change |(rawModelDifference N a P tri (modelArgument tri n)).re * paperPreSieve N a pre (preArgument tri n)| ≤ _
    rw [abs_mul]
    apply (mul_le_mul h₁ h₂' (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg N) _)).trans_eq
    rw [← Real.rpow_add (by exact_mod_cast (by omega : 0 < N) : (0 : ℝ) < N)]; norm_num
  have hrem := htr'.2 F_gap hsize m
  have hid (n : ℕ) : F_gap n = rawPair N a tri pre n - roughPair N a tri pre n := by
    cases tri <;> dsimp only [F_gap, presievedGap, rawModelDifference, rawPair, roughPair, modelArgument, preArgument] <;>
      simp only [hcut, Bool.false_eq_true, ite_false, ite_true, Complex.ofReal_re, P] <;> ring
  have he_box : boxConv N F_gap h m = boxConv N (rawPair N a tri pre) h m - boxConv N (roughPair N a tri pre) h m := by
    rw [← box_sub_left]; exact congrArg (fun f => boxConv N f h m) (funext hid)
  rw [← he_box]
  have herr_tr := abs_sub_le (boxConv N F_gap h m) (boxConv N F_gap h₀ m) 0
  simp only [sub_zero] at herr_tr
  have hcmp := mul_le_mul_of_nonneg_left hT_le (show 0 ≤ 2 * μ * (m : ℝ) * (paperSeries m + 1) by positivity)
  dsimp [μ] at hbase hcmp
  linarith only [herr_tr, hrem, hbase, hcmp]

set_option maxHeartbeats 1100000 in
/-- Local equation (8.1) under `ChenShortMainComparisonLog` and `ChenShortCramerComparison`. -/
theorem chen_short_equation_eight_one_log (saving : ℝ → ℝ)
    (hmainLocal : ChenShortMainComparisonLog saving)
    (hcramerLocal : ChenShortCramerComparison saving) {η : ℝ} (hη : 0 < η) :
    ∃ k : ℕ, let a := 1 / (k : ℝ) ^ 2
      let ε := (1 / 2 : ℝ) ^ k
      0 < a ∧ a ≤ 1 / 40200 ∧ 0 < ε ∧ ε ≤ η ∧ ∀ᶠ N : ℕ in atTop,
        ∀ h : ℕ → ℝ, (h = normalizedChen N ∨ h = pairModel N a) → frozenPairTest N a h →
        ∀ start W : ℕ, (N : ℝ) ^ (1 / 2 : ℝ) ≤ W → W ≤ 2 * N →
          ∃ E : Finset ℕ, (E.card : ℝ) ≤ 148 * (W : ℝ) * (N : ℝ) ^ (-min (saving a) (97 * a ^ 4 / 100)) ∧
            ∀ m ∈ Icc start (start + W), m ∈ boxTargets N → Nat.mod m 6 = 4 → m ∉ E →
              (1 / 1000) * boxConv N (pairModel N a) h m - ε * (m : ℝ) * (paperSeries m + 1) ≤
                boxConv N (normalizedChen N) h m := by
  classical
  obtain ⟨A, C₁, hA, hC₁, hprime⟩ := hcramerLocal
  obtain ⟨C₂, J₂, hC₂, hmix⟩ := chen_mixed_pair_short_comparison
  obtain ⟨C₃, J₃, hC₃, hgap⟩ := frozen_gap_tests
  obtain ⟨L, hL, hmargin⟩ := finite_main_margin
  let C := C₁ + C₂ + 2 * C₃ + 8
  let J := max 8 (max J₂ J₃)
  obtain ⟨k, ha, ha₁, haC, hε, hε₁, hεη, hk, hRel, hExp, hStop⟩ := choose_sieve_parameters
    (lt_min (lt_min hA hL) zero_lt_one) (show 0 < C by dsimp only [C]; linarith) hη J
  let a := 1 / (k : ℝ) ^ 2
  let ε := (1 / 2 : ℝ) ^ k
  let x := 1 / a
  let d := transferBudget a ε
  let b := a ^ 4
  have hx : 1 ≤ x := (one_le_div ha).mpr (by linarith)
  have hx₀ := zero_lt_one.trans_le hx
  have hγ : 0 < b := pow_pos ha 4
  have hd : 0 < d := div_pos hε (mul_pos (by norm_num) (pow_pos hx₀ 12))
  have hrel : d ≤ 1 := by
    dsimp only [d, transferBudget]
    apply (div_le_one (by positivity)).mpr; nlinarith only [hε₁, one_le_pow₀ (n := 12) hx]
  have hA' : a ≤ A := ha₁.trans ((min_le_left ..).trans (min_le_left ..))
  have hL' : a ≤ L := ha₁.trans ((min_le_left ..).trans (min_le_right ..))
  have hax : a ^ 4 ≤ a := by simpa only [pow_one] using pow_le_pow_of_le_one ha.le (by linarith : a ≤ 1) (by decide : 1 ≤ 4)
  have hP₀ (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ C) (j : ℕ) (hj : j ≤ J) {f : ℝ} (hf : 0 ≤ f)
      (H : C * x ^ J * f ≤ d / 2) : c * x ^ j * f ≤ d / 2 := (mul_le_mul_of_nonneg_right
    (mul_le_mul hc' (pow_le_pow_right₀ hx hj) (pow_nonneg hx₀.le _) (hc.trans hc')) hf).trans H
  have hCram := hP₀ C₁ hC₁.le (by dsimp only [C]; linarith) 8 (le_max_left ..) (Real.exp_pos _).le hExp
  have hSt : 0 ≤ stopLoss a := (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 101 / 100) _).le
  have hMixed := hP₀ C₂ hC₂.le (by dsimp only [C]; linarith) J₂ ((le_max_left ..).trans (le_max_right ..)) hSt hStop
  have hGap := hP₀ (2 * C₃) (by positivity) (by dsimp only [C]; linarith) J₃ ((le_max_right ..).trans (le_max_right ..)) hSt hStop
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  refine ⟨k, ha, haC, hε, hεη, ?_⟩
  filter_upwards [hmainLocal ha haC, hprime a ha hA', hmix a ha haC, hgap a ha haC 1,
    hmargin a ha hL', finite_main_heights ha haC, scale_polynomial hγ ha hax,
    (Real.tendsto_log_atTop.comp hnat).eventually_ge_atTop (2 / d),
    ((tendsto_rpow_atTop (show 0 < b / 100 by positivity)).comp hnat).eventually_ge_atTop (2 / d),
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hnat).eventually_ge_atTop (2 / d),
    (model_level_bounds hγ).1.eventually_ge_atTop 3, eventually_ge_atTop (8 : ℕ)]
    with N hraw hprime hmix hgap hmass hheight hscale hlog_d hmid_d hquarter hY hN
  intro h hprofile hh start W hroot hWN
  let Y := modelLevel b N
  let Z := modelLevel a N
  let M := midScale (midPrimes Y Z)
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hpN := zero_lt_one.trans_le hn
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hYZ : Y ≤ Z := Nat.sub_le_sub_right (Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hn hax)) _
  have hM : 0 ≤ M := by rw [show M = modelNorm Z / modelNorm Y from middle_normalization hYZ]; exact div_nonneg (norm_positive _).le (norm_positive _).le
  change M ≤ 2 * a / a ^ 4 at hscale
  have hM' : M ≤ 2 * x ^ 3 := hscale.trans_eq (by dsimp only [x]; field_simp [ha.ne'])
  have he : M ^ 3 / (2 : ℝ) ^ (2 * k) ≤ d := (div_le_div_of_nonneg_right (pow_le_pow_left₀ hM hM' 3) (by positivity)).trans
    (by dsimp only [x]; simpa only [mul_pow, ← pow_mul, show (3 : ℕ) * 3 = 9 by decide, show (2 : ℝ) ^ 3 = 8 by norm_num] using hRel)
  have hF (n : ℕ) (hn : inWindow N n) := (hh n hn).2
  have htest (n : ℕ) (hn : inWindow N n) : |h n| ≤ max |normalizedChen N n| |1 * cramer (Y + 1) n * cramer (Y + 1) (n + 2)| := by
    simpa only [one_mul, Y, b, pairModel] using hF n hn
  obtain ⟨E₀, hE₀, hg₀⟩ := hraw h hprofile (fun n hn => by simpa only [pairModel, Y, b] using hh n hn) start W hroot hWN
  obtain ⟨E₁, hE₁, hg₁⟩ := hprime false true (Or.inl rfl) h hprofile hF start W hroot hWN
  obtain ⟨E₂, hE₂, hg₂⟩ := hprime true true (Or.inr rfl) h hprofile hF start W hroot hWN
  obtain ⟨E₃, hE₃, hg₃⟩ := hprime false false (Or.inl rfl) h hprofile hF start W hroot hWN
  obtain ⟨E₄, _, hE₄, hg₄⟩ := hmix k hk false h (fun n hn => hh n hn) (he.trans hrel) start W hroot hWN
  obtain ⟨E₅, _, hE₅, hg₅⟩ := hmix k hk true h (fun n hn => hh n hn) (he.trans hrel) start W hroot hWN
  let E := E₀ ∪ E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅
  have hcard (S T : Finset ℕ) : ((S ∪ T).card : ℝ) ≤ (S.card : ℝ) + T.card := by exact_mod_cast card_union_le S T
  let z := min (saving a) (97 * a ^ 4 / 100)
  have h₀ : (W : ℝ) * (N : ℝ) ^ (-(saving a)) ≤ (W : ℝ) * (N : ℝ) ^ (-z) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg (min_le_left ..))) (Nat.cast_nonneg _)
  have h₄ : (N : ℝ) ^ (-97 * a ^ 4 / 100) ≤ (N : ℝ) ^ (-z) := by
    apply Real.rpow_le_rpow_of_exponent_le hn
    rw [show -97 * a ^ 4 / 100 = -(97 * a ^ 4 / 100) by ring]
    exact neg_le_neg (min_le_right ..)
  have h₅ := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ 72 * (W : ℝ) by positivity)
  refine ⟨E, ?_, ?_⟩
  · change (E.card : ℝ) ≤ 148 * (W : ℝ) * (N : ℝ) ^ (-z)
    dsimp only [E]
    linarith only [hcard (E₀ ∪ E₁ ∪ E₂ ∪ E₃ ∪ E₄) E₅, hcard (E₀ ∪ E₁ ∪ E₂ ∪ E₃) E₄, hcard (E₀ ∪ E₁ ∪ E₂) E₃,
      hcard (E₀ ∪ E₁) E₂, hcard E₀ E₁, hE₀.trans h₀, hE₁.trans h₀, hE₂.trans h₀, hE₃.trans h₀, hE₄.trans h₅, hE₅.trans h₅]
  intro m hwin hm h₆ hout
  have hout' : m ∉ E₀ ∧ m ∉ E₁ ∧ m ∉ E₂ ∧ m ∉ E₃ ∧ m ∉ E₄ ∧ m ∉ E₅ := by simpa [E, not_or, and_assoc] using hout
  obtain ⟨e₀, e₁, e₂, e₃, e₄, e₅⟩ := hout'
  let V := fun f : ℕ → ℝ => boxConv N f h m
  let G := V (pairModel N a)
  let S := (m : ℝ) * (paperSeries m + 1)
  have hmN : N ≤ m ∧ m ≤ 2 * N := by obtain ⟨l, u⟩ := mem_Icc.mp hm; change (5 * N + 3) / 4 ≤ m at l; change m ≤ 7 * N / 4 at u; omega
  have hser : 1 ≤ paperSeries m + 1 := by linarith only [singularConstant_pos.le.trans (paperSeries_floor h₆)]
  have hNS : (N : ℝ) ≤ S := (by exact_mod_cast hmN.1 : (N : ℝ) ≤ m).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hser)
  have hnS : (N : ℝ) * (paperSeries m + 1) ≤ S := mul_le_mul_of_nonneg_right (by exact_mod_cast hmN.1) (zero_le_one.trans hser)
  have hS := hpN.le.trans hNS
  have hG : 0 ≤ G := by
    dsimp only [G, V]; rw [boxConv_on_overlap]; apply sum_nonneg; intro n hn'
    obtain ⟨hl, hu⟩ := mem_Icc.mp hn'; change max (N / 2 + 1) (m - N) ≤ n at hl; change n ≤ min N (m - (N / 2 + 1)) at hu
    exact mul_nonneg (mul_nonneg (cramer_bounds _ _).1 (cramer_bounds _ _).1) (hh _ (by dsimp [inWindow]; omega)).1
  have hlog_le_d : (Real.log (N : ℝ))⁻¹ ≤ d := by
    rw [inv_le_iff_one_le_mul₀ hlog_pos]
    change 2 / d ≤ Real.log (N : ℝ) at hlog_d
    nlinarith only [(div_le_iff₀ hd).mp hlog_d]
  have hmidf : (N : ℝ) ^ (-(a ^ 4) / 100) ≤ d := by
    rw [show -(a ^ 4) / 100 = -(b / 100) by dsimp only [b]; ring, Real.rpow_neg hpN.le,
        inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hpN _)]
    change 2 / d ≤ (N : ℝ) ^ (b / 100) at hmid_d
    nlinarith only [(div_le_iff₀ hd).mp hmid_d]
  have hq : (N : ℝ) ^ (3 / 4 : ℝ) ≤ (d / 2) * S := by
    change 2 / d ≤ (N : ℝ) ^ (1 / 4 : ℝ) at hquarter
    have hh_q := mul_le_mul_of_nonneg_left ((div_le_iff₀ hd).mp hquarter) (Real.rpow_nonneg hpN.le (3 / 4 : ℝ))
    have he_q : (N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) = N := by rw [← Real.rpow_add hpN]; norm_num
    rw [← mul_assoc, he_q] at hh_q
    nlinarith only [hh_q, mul_le_mul_of_nonneg_left hNS hd.le]
  have hstop' {c : ℝ} {j : ℕ} (hc₀ : 0 ≤ c) (hc : c * x ^ j * stopLoss a ≤ d / 2) :
      c * x ^ j * stopLoss a * (N : ℝ) * (paperSeries m + 1) + (N : ℝ) ^ (3 / 4 : ℝ) ≤ d * S := by
    have hp := mul_nonneg (mul_nonneg hc₀ (pow_nonneg hx₀.le j)) hSt
    nlinarith only [hq, mul_le_mul_of_nonneg_right hc hS, mul_le_mul_of_nonneg_left hnS hp]
  have hcr : C₁ * x ^ 8 * Real.exp (-1 / (2 * a)) * (m : ℝ) * (paperSeries m + 1) + (N : ℝ) ^ (3 / 4 : ℝ) ≤ d * S := by
    dsimp only [S] at *; nlinarith only [hq, mul_le_mul_of_nonneg_right hCram hS]
  have h_m := hg₀ m hwin hm h₆ e₀
  have hmain' : V (rawSurrogate N a) ≤ V (normalizedChen N) + 6 * d * S := by
    dsimp only [V, S]; exact h_m.trans (by nlinarith only [mul_le_mul_of_nonneg_right hlog_le_d hS])
  have hcmp (sw : Bool) (hc : |V (mixedPair N a sw) - G| ≤ M ^ 3 / (2 : ℝ) ^ (2 * k) * G +
      (M + 4) * (C₂ * x ^ J₂ * stopLoss a * (N : ℝ) * (paperSeries m + 1) + (N : ℝ) ^ (3 / 4 : ℝ)) +
      M * ((N : ℝ) ^ (-(a ^ 4) / 100) * (m : ℝ) * (paperSeries m + 1))) :
      |V (mixedPair N a sw) - G| ≤ d * G + (2 * M + 4) * d * S := by
    apply hc.trans; nlinarith only [mul_le_mul_of_nonneg_right he hG,
      mul_le_mul_of_nonneg_left (hstop' hC₂.le hMixed) (by linarith only [hM] : 0 ≤ M + 4),
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmidf hS) hM]
  have hm₁ := hcmp false (hg₄ m hwin hm h₆ e₄)
  have hm₂ := hcmp true (hg₅ m hwin hm h₆ e₅)
  have hraw₁ := (hg₁ m hwin hm h₆ e₁).trans hcr
  have hraw₂ := (hg₂ m hwin hm h₆ e₂).trans hcr
  have hraw₃ := (hg₃ m hwin hm h₆ e₃).trans hcr
  have hr₁ : roughPair N a false true = mixedPair N a false := rfl
  have hr₂ : roughPair N a true true = mixedPair N a true := by
    funext n; dsimp [roughPair, mixedPair, modelArgument, preArgument]; ring
  have hpos : |V (rawPair N a false true) - G| ≤ d * G + (2 * M + 5) * d * S :=
    (abs_sub_le _ (V (mixedPair N a false)) _).trans (by rw [hr₁] at hraw₁; linarith only [hraw₁, hm₁])
  have hneg : |V (rawPair N a true true) - G| ≤ d * G + (2 * M + 5) * d * S :=
    (abs_sub_le _ (V (mixedPair N a true)) _).trans (by rw [hr₂] at hraw₂; linarith only [hraw₂, hm₂])
  have hgap' (t : Bool) : boxConv N (signalGapPair N a 1 t true) (fun n => |h n|) m ≤ d * S := by
    have h_g := hgap m h₆ hmN.2 1 (Or.inl rfl) t true h htest
    norm_num only [abs_one, one_add_one_eq_two] at h_g
    apply h_g.trans; have hh' := hstop' (show 0 ≤ 2 * C₃ by positivity) hGap; linarith only [hh']
  have haux := rough_auxiliary_error hY hYZ h m
  have haux' : |V (rawPair N a false false) - V (rawPair N a false true)| ≤ d * G + (2 * M + 5) * d * S := by
    have h₁ := abs_sub_le (V (rawPair N a false false)) (V (roughPair N a false false)) (V (rawPair N a false true))
    have h₂ := abs_sub_le (V (roughPair N a false false)) (V (roughPair N a false true)) (V (rawPair N a false true))
    have h₃ := mul_le_mul_of_nonneg_left (add_le_add (hgap' false) (hgap' true)) hM
    rw [abs_sub_comm (V (roughPair N a false true))] at h₂
    nlinarith only [h₁, h₂, hraw₃, hraw₁, haux, h₃, mul_nonneg hd.le hG, mul_nonneg hd.le hS]
  have hlin : V (rawSurrogate N a) = lowerMainMean N a * V (rawPair N a false true) -
      switchedMainMean N a * V (rawPair N a true true) +
      auxiliaryMainMean N a * (V (rawPair N a false false) - V (rawPair N a false true)) := by
    dsimp only [V]; simp only [boxConv_on_overlap, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl; intro n _; simp [rawSurrogate, rawPair, preArgument]; ring
  have h_fin := signed_model_budget hx hε hε₁ (show d = ε / (100000 * x ^ 12) from rfl) hG hS hM hM' hmass
    hheight.1 hheight.2.1 hheight.2.2 hmain' hlin hpos hneg haux'
  dsimp only [S] at h_fin
  linarith only [h_fin]

/-- Weak-box short-window estimate from `ChenShortMainComparisonLog` and `ChenShortCramerComparison`. -/
theorem chen_short_weak_boxes_of_log_comparisons (saving : ℝ → ℝ)
    (hsave : ∀ {a : ℝ}, 0 < a → a ≤ 1 / 40200 → 0 < saving a)
    (hmain : ChenShortMainComparisonLog saving)
    (hcramer : ChenShortCramerComparison saving) :
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∃ T : ℕ, ∀ N ≥ T, ∀ start W : ℕ,
      (N : ℝ) ^ (1 / 2 : ℝ) ≤ W → W ≤ 2 * N →
        (((weakBox N) ∩ Icc start (start + W)).card : ℝ) ≤ C * (W : ℝ) * (N : ℝ) ^ (-δ) := by
  classical
  let c : ℝ := 1 / 1000
  let σ := singularConstant
  let η := c ^ 2 * σ / (256 * (σ + 1))
  have hσ : 0 < σ := singularConstant_pos
  have hc : 0 < c := by norm_num [c]
  have hη : 0 < η := by dsimp only [η]; positivity
  obtain ⟨k, ha, ha', hε, hεη, h⟩ := chen_short_equation_eight_one_log saving hmain hcramer hη
  let a := 1 / (k : ℝ) ^ 2
  let ε := (1 / 2 : ℝ) ^ k
  let δ := min (saving a) (97 * a ^ 4 / 100)
  have hδ : 0 < δ := lt_min (hsave ha ha') (by positivity)
  have hγ : a ^ 4 ≤ 1 := pow_le_one₀ ha.le (by linarith : a ≤ 1)
  have hδ' : δ < 1 := (min_le_right ..).trans_lt (by linarith only [hγ])
  refine ⟨δ, 296, hδ, hδ', by norm_num, ?_⟩
  apply eventually_atTop.mp
  filter_upwards [h, model_lower_on_box ha ha',
    small_power_eventually (128 / (c ^ 2 * σ)) (49 / 50) 1 (by norm_num),
    eventually_ge_atTop (32 : ℕ)] with N hcomp hmodel hscale hN
  let F := normalizedChen N
  let G := pairModel N a
  have hF : frozenPairTest N a F := fun n _ => ⟨mul_nonneg (normalizer_nonneg N) (boxWeight_nonneg N n), le_max_left ..⟩
  have hG : frozenPairTest N a G := fun n _ => ⟨mul_nonneg (cramer_bounds _ _).1 (cramer_bounds _ _).1, le_max_right ..⟩
  intro start W hroot hWN
  obtain ⟨S, hS, hs⟩ := hcomp F (Or.inl rfl) hF start W hroot hWN
  obtain ⟨T, hT, ht⟩ := hcomp G (Or.inr rfl) hG start W hroot hWN
  have hsub : weakBox N ∩ Icc start (start + W) ⊆ S ∪ T := by
    intro m hm
    obtain ⟨hm, hwin⟩ := mem_inter.mp hm
    obtain ⟨hb, h₆, hweak⟩ := mem_filter.mp hm
    by_contra hout
    have hs' := hs m hwin hb h₆ (fun h_in => hout (mem_union_left _ h_in))
    have ht' := ht m hwin hb h₆ (fun h_in => hout (mem_union_right _ h_in))
    change c * boxConv N G F m - ε * (m : ℝ) * (paperSeries m + 1) ≤ boxConv N F F m at hs'
    change c * boxConv N G G m - ε * (m : ℝ) * (paperSeries m + 1) ≤ boxConv N F G m at ht'
    rw [boxConv_comm N m G F] at hs'
    rw [← normalized_convolution] at hweak
    have hsg : σ ≤ paperSeries m := paperSeries_floor h₆
    have hmN : (N : ℝ) ≤ m := by have hm' := (mem_Icc.mp hb).1; change (5 * N + 3) / 4 ≤ m at hm'; exact_mod_cast (by omega : N ≤ m)
    have hpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have heS : ε * (paperSeries m + 1) ≤ (c ^ 2 / 256) * paperSeries m := by
      apply (mul_le_mul_of_nonneg_right hεη (by linarith only [hsg, hσ] : 0 ≤ paperSeries m + 1)).trans
      dsimp only [η]; field_simp [show 0 < σ + 1 by positivity]
      nlinarith only [hsg]
    have hbig : (N : ℝ) ^ (49 / 50 : ℝ) ≤ c ^ 2 * σ * N / 128 := by
      rw [Real.rpow_one] at hscale
      have hh := mul_le_mul_of_nonneg_left hscale (mul_pos (sq_pos_of_pos hc) hσ).le
      field_simp [hc.ne', hσ.ne'] at hh ⊢; linarith only [hh]
    have hfloor := hmodel m hb h₆
    have hratio := mul_le_mul hmN hsg hσ.le (Nat.cast_nonneg (α := ℝ) m)
    have hδS := mul_le_mul_of_nonneg_left heS (Nat.cast_nonneg (α := ℝ) m)
    have hδS' := mul_le_mul_of_nonneg_left hδS hc.le
    have hscaleG := mul_le_mul_of_nonneg_left hfloor (sq_nonneg c)
    have hratio' := mul_le_mul_of_nonneg_left hratio (sq_nonneg c)
    have hNZ := mul_pos (mul_pos (sq_pos_of_pos hc) hσ) hpos
    dsimp only [c] at hs' ht' hbig hscaleG hδS hδS' hratio' hNZ ⊢
    change boxConv N F F m ≤ (N : ℝ) ^ (49 / 50 : ℝ) at hweak
    change (m : ℝ) * paperSeries m / 32 ≤ boxConv N G G m at hfloor
    have hmul := mul_le_mul_of_nonneg_left ht' (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    nlinarith only [hs', hmul, hweak, hbig, hscaleG, hδS, hδS', hratio', hNZ]
  have hcard : ((weakBox N ∩ Icc start (start + W)).card : ℝ) ≤ (S.card : ℝ) + T.card := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le S T)
  linarith only [hcard, hS, hT]

/-- Final reduction of the frozen `L-goldbach-chen-short-target-window` statement to
`ChenShortMainThreeZone` and `ChenShortCramerThreeZone`, for any positive saving profile `saving`. -/
theorem chen_short_target_of_three_zones (saving : ℝ → ℝ)
    (hsave : ∀ {a : ℝ}, 0 < a → a ≤ 1 / 40200 → 0 < saving a)
    (hmain : ChenShortMainThreeZone saving)
    (hcramer : ChenShortCramerThreeZone saving) : by
  classical
  let chen := fun p : ℕ => Nat.Prime p ∧ (p + 2).primeFactorsList.length ≤ 2
  let good := fun n : ℕ => ∃ p q : ℕ, chen p ∧ chen q ∧ p + q = n
  exact ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X → ∀ H : ℕ, X ≤ H ^ 2 → H ≤ X →
    (((Finset.Icc X (X + H)).filter (fun n => Nat.mod n 6 = 4 ∧ ¬good n)).card : ℝ) ≤ (H : ℝ) ^ (1 - δ) := by
  classical
  obtain ⟨δ, C, hδ, hδ', hC, T, hbox⟩ := chen_short_weak_boxes_of_log_comparisons
    (fun a => saving a / 8)
    (fun ha ha' => by have := hsave ha ha'; positivity)
    (chen_main_comparison_log_of_three_zone hsave hmain)
    (chen_cramer_comparison_of_three_zone hsave hcramer)
  apply Conjectures.Goldbach.ChenBoxTransfer.frozen_short_target_of_weak_boxes hδ hδ' hC.le
  filter_upwards [eventually_ge_atTop T] with N hN
  intro s H hsq hHN
  have hroot : (N : ℝ) ^ (1 / 2 : ℝ) ≤ H := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, by exact_mod_cast hsq⟩
  exact hbox N hN s H hroot hHN

end

end ChenMainSieve.DensityEstimates
