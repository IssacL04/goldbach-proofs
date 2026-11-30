import Conjectures.Goldbach.ChenShortTargetMaskedBessel
import Conjectures.Goldbach.ChenShortTargetSmoothedFarey
import Batteries.Tactic.OpenPrivate

/-!
Presieve-stripping and Farey-smoothing deep-cell bridge for `chenRawCramerDefect`:
1. Defines `chenThickArcs L Q A` and proves that every cell `[u, v] ⊆ [0, 1]` of width
   `≤ 1 / B ≤ 1 / (2 * Q * A)` not contained in `chenThickArcs L Q A` satisfies
   `Outside L Q (2 * A)` pointwise throughout `[u, v]`.
2. Expands `paperPreSieve N a pre` via `beta_pre_weight_identity`, `presieve_back_shift`,
   `presieve_expand`, and `divisor_fourier`, and bounds the cell `L²` integral of the
   presieved Fourier sum by `(4 * D * modelNorm z)^2` times the maximum shifted cell `L²`
   integral of the unpresieved defect `rawModelDifference - E₀`.
3. Chooses `Q = ⌈N^(15 * a^3)⌉₊` and `A = ⌊N^(1/2 - 25 * a^3)⌋₊` (`2 * Q * A ≤ ⌈√N⌉`) so that:
   - the `D^2 ≤ N^(a^3 / 50)` presieve expansion cost is strictly dominated by unpresieved
     deep-minor-arc saving `N^(-a^3 / 20)`, and
   - `Q ≥ R^2` (`R = ⌈N^(a^3)⌉₊`), allowing `chen_short_smoothed_nonresonant_bound` to strip
     the Farey-smoothed term `E₀` unconditionally on every deep cell, leaving purely
     `rawModelDifference N a P tri` (`vonMangoldt - cramer P` and `tripleLambda - cramer P`).
-/

namespace ChenMainSieve.DensityEstimates

open Filter Finset MeasureTheory
open scoped BigOperators
open B13BilateralVaughanReductionProof.BombieriVinogradov.LargeSieve
  (fareyIndices fareyValue unitFraction)
open Conjectures.Goldbach.AnalyticLargeSieve_aux (Ex norm_Ex)
open private betaDepth betaDivisor betaWidth beta_divisor_bound beta_pre_weight_identity
  beta_sieve_height cramer_normalization_limit difference_height divisor_fourier fourierOn
  gain_product_bounds modelArgument modelLevel modelNorm modelNorm_mono model_edge_height
  norm_positive original_variable_model paperPreSieve preArgument preSmallPrimes
  preWeight presieve_back_shift presieve_expand properPowers rank_log_ratios rawModelDifference
  roughModelDifference shiftIndicator shift_two_fourier shortArcKernel smoothDenominator
  smooth_denominator_bounded smoothedWeight spectralSieve spectral_height
  from Conjectures.Goldbach.ChenCoprimeShiftProducts

noncomputable section

/-- High-denominator minor-arc predicate retaining denominator bounds under `1 / d` shifts (`d ≤ L`). -/
def Outside (L Q A : ℕ) (α : ℝ) : Prop :=
  ∀ r : ℕ, 0 < r → r ≤ L * Q → ∀ b : ℤ,
    min (1 : ℝ) ((L : ℝ) / (r : ℝ)) / (A : ℝ) < |α - (b : ℝ) / (r : ℝ)|

/-- Every rational shift `j / d` (`1 ≤ d ≤ L`) of an `Outside L Q A` frequency forces `Q < q`
in any rational approximation `|(α + j / d) - b / q| ≤ 1 / (q * A)`. -/
theorem translate_high {L Q A d q : ℕ} {α : ℝ} (h : Outside L Q A α)
    (hd : 0 < d) (hdL : d ≤ L) (hq : 0 < q) (hA : 0 < A) (j b : ℤ)
    (ha : |α + (j : ℝ) / (d : ℝ) - (b : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (A : ℝ))) :
    Q < q := by
  by_contra hlow_not
  have hlow : q ≤ Q := le_of_not_gt hlow_not
  have hD : (0 : ℝ) < d := by exact_mod_cast hd
  have hQ : (0 : ℝ) < q := by exact_mod_cast hq
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hx := h (d * q) (Nat.mul_pos hd hq) (Nat.mul_le_mul hdL hlow) (b * (d : ℤ) - j * (q : ℤ))
  have he : α + (j : ℝ) / (d : ℝ) - (b : ℝ) / (q : ℝ) =
      α - (((b * (d : ℤ) - j * (q : ℤ) : ℤ) : ℝ) / ((d * q : ℕ) : ℝ)) := by
    push_cast; field_simp; ring
  rw [he] at ha
  apply (not_lt_of_ge ha) (lt_of_le_of_lt _ hx)
  rw [← div_div]
  apply div_le_div_of_nonneg_right _ hA'.le
  apply le_min
  · exact (div_le_iff₀ hQ).mpr (by simpa using hq₁)
  · push_cast
    rw [div_le_div_iff₀ hQ (mul_pos hD hQ)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdL : (d : ℝ) ≤ L) hQ.le

/-- Local cell `L²` energy of a finite linear combination of continuous functions. -/
theorem combination_energy {ι : Type*} (s : Finset ι) (c : ι → ℂ) (f : ι → ℝ → ℂ)
    (l u E : ℝ) (hlu : l ≤ u) (hf : ∀ i ∈ s, Continuous (f i))
    (he : ∀ i ∈ s, (∫ x in l..u, ‖f i x‖ ^ 2) ≤ E) :
    (∫ x in l..u, ‖∑ i ∈ s, c i * f i x‖ ^ 2) ≤ (∑ i ∈ s, ‖c i‖) ^ 2 * E := by
  classical
  let A := ∑ i ∈ s, ‖c i‖
  have hA : 0 ≤ A := sum_nonneg fun _ _ => norm_nonneg _
  have hF : Continuous (fun x => ∑ i ∈ s, c i * f i x) :=
    continuous_finsetSum _ fun i hi => continuous_const.mul (hf i hi)
  have hZ (i : ι) (hi : i ∈ s) : Continuous (fun x => ‖c i‖ * ‖f i x‖ ^ 2) :=
    continuous_const.mul ((hf i hi).norm.pow 2)
  have hB : Continuous (fun x => A * ∑ i ∈ s, ‖c i‖ * ‖f i x‖ ^ 2) :=
    continuous_const.mul (continuous_finsetSum _ hZ)
  have point (x : ℝ) : ‖∑ i ∈ s, c i * f i x‖ ^ 2 ≤ A * ∑ i ∈ s, ‖c i‖ * ‖f i x‖ ^ 2 := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans
    simp only [norm_mul]
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun i _ => norm_nonneg (c i))
      (fun i _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))
    intro i _; exact le_of_eq (by ring)
  apply (intervalIntegral.integral_mono_on hlu
    ((hF.norm.pow 2).intervalIntegrable (μ := volume) l u)
    (hB.intervalIntegrable (μ := volume) l u) (fun x _ => point x)).trans
  rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum (fun i hi => (hZ i hi).intervalIntegrable (μ := volume) l u)]
  simp_rw [intervalIntegral.integral_const_mul]
  calc
    A * (∑ i ∈ s, ‖c i‖ * (∫ x in l..u, ‖f i x‖ ^ 2))
      ≤ A * (∑ i ∈ s, ‖c i‖ * E) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (he i hi) (norm_nonneg _)) hA
    _ = _ := by rw [← sum_mul]; dsimp [A]; ring

/-- Thick major-arc complement of `Outside L Q A` on `[0, 1]`. -/
def chenThickArcs (L Q A : ℕ) : Set ℝ :=
  ⋃ r ∈ Icc 1 (L * Q), ⋃ b ∈ Icc (-(r : ℤ)) (2 * (r : ℤ)),
    Set.Icc ((b : ℝ) / (r : ℝ) - min 1 ((L : ℝ) / (r : ℝ)) / (A : ℝ))
            ((b : ℝ) / (r : ℝ) + min 1 ((L : ℝ) / (r : ℝ)) / (A : ℝ))

theorem chenThickArcs_measurable (L Q A : ℕ) :
    MeasurableSet (chenThickArcs L Q A) := by
  unfold chenThickArcs
  exact Finset.measurableSet_biUnion _ fun _ _ =>
    Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Icc

/-- Every `t ∈ [0, 1]` outside `chenThickArcs L Q A` (`1 ≤ A`) satisfies `Outside L Q A t`. -/
theorem notMem_chenThickArcs_outside {L Q A : ℕ} (hA : 1 ≤ A) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hout : t ∉ chenThickArcs L Q A) :
    Outside L Q A t := by
  intro r hrpos hrLQ b
  have hrr : (0 : ℝ) < r := by exact_mod_cast hrpos
  have hAr : (1 : ℝ) ≤ A := by exact_mod_cast hA
  let rad := min (1 : ℝ) ((L : ℝ) / (r : ℝ)) / (A : ℝ)
  have hrad_le1 : rad ≤ 1 := by
    dsimp [rad]
    exact (div_le_one (zero_lt_one.trans_le hAr)).mpr ((min_le_left _ _).trans hAr)
  by_contra hle
  have habs := abs_le.mp (le_of_not_gt hle)
  change -rad ≤ t - (b : ℝ) / (r : ℝ) ∧ t - (b : ℝ) / (r : ℝ) ≤ rad at habs
  have hb_lo : -(r : ℤ) ≤ b := by
    have h1 : -(1 : ℝ) ≤ (b : ℝ) / (r : ℝ) := by linarith
    have h2 : -(r : ℝ) ≤ (b : ℝ) := by
      have := (le_div_iff₀ hrr).mp h1
      linarith
    exact_mod_cast h2
  have hb_hi : b ≤ 2 * (r : ℤ) := by
    have h1 : (b : ℝ) / (r : ℝ) ≤ 2 := by linarith
    have h2 : (b : ℝ) ≤ 2 * (r : ℝ) := (div_le_iff₀ hrr).mp h1
    exact_mod_cast h2
  apply hout
  unfold chenThickArcs
  refine Set.mem_iUnion₂.mpr ⟨r, mem_Icc.mpr ⟨hrpos, hrLQ⟩,
    Set.mem_iUnion₂.mpr ⟨b, mem_Icc.mpr ⟨hb_lo, hb_hi⟩, ?_⟩⟩
  exact ⟨by linarith, by linarith⟩

/-- If `2 * Q * A ≤ B` and a cell `[u, v] ⊆ [0, 1]` of width `≤ 1 / B` is not wholly
contained in `chenThickArcs L Q A`, then every `t ∈ [u, v]` satisfies `Outside L Q (2 * A) t`. -/
theorem cell_outside_of_not_subset_thick {L Q A B : ℕ}
    (hL : 1 ≤ L) (hQ : 1 ≤ Q) (hA : 1 ≤ A) (hQAB : 2 * Q * A ≤ B)
    {u v : ℝ} (hu0 : 0 ≤ u) (_huv : u ≤ v) (hv1 : v ≤ 1)
    (hw : v - u ≤ 1 / (B : ℝ))
    (hnot_sub : ¬ Set.Icc u v ⊆ chenThickArcs L Q A) :
    ∀ t ∈ Set.Icc u v, Outside L Q (2 * A) t := by
  have hB_pos : 0 < B := (Nat.mul_pos (Nat.mul_pos (by decide) hQ) hA).trans_le hQAB
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB_pos
  have hQr : (0 : ℝ) < Q := by positivity
  have hAr : (0 : ℝ) < A := by positivity
  obtain ⟨t₀, ht₀_mem, ht₀_out⟩ : ∃ t₀ ∈ Set.Icc u v, t₀ ∉ chenThickArcs L Q A := by
    by_contra hall
    apply hnot_sub
    intro x hx
    by_contra hx_out
    exact hall ⟨x, hx, hx_out⟩
  have hout₀ : Outside L Q A t₀ :=
    notMem_chenThickArcs_outside hA (hu0.trans ht₀_mem.1) (ht₀_mem.2.trans hv1) ht₀_out
  intro t ht r hrpos hrLQ b
  have hrr : (0 : ℝ) < r := by exact_mod_cast hrpos
  have hdist₀ := hout₀ r hrpos hrLQ b
  have htt₀ : |t - t₀| ≤ 1 / (B : ℝ) :=
    (abs_le.mpr ⟨by linarith [ht.1, ht₀_mem.2], by linarith [ht.2, ht₀_mem.1]⟩).trans hw
  have h1B_le : 1 / (B : ℝ) ≤ min (1 : ℝ) ((L : ℝ) / (r : ℝ)) / ((2 * A : ℕ) : ℝ) := by
    have hmin_ge : 1 / (Q : ℝ) ≤ min (1 : ℝ) ((L : ℝ) / (r : ℝ)) := by
      apply le_min
      · exact (div_le_one hQr).mpr (by exact_mod_cast hQ)
      · rw [div_le_div_iff₀ hQr hrr]
        have hr_le : (r : ℝ) ≤ (L : ℝ) * (Q : ℝ) := by exact_mod_cast hrLQ
        linarith [hr_le, mul_comm (L : ℝ) (Q : ℝ)]
    calc
      1 / (B : ℝ) ≤ 1 / (2 * (Q : ℝ) * (A : ℝ)) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast hQAB
      _ = (1 / (Q : ℝ)) / ((2 * A : ℕ) : ℝ) := by push_cast; ring
      _ ≤ min (1 : ℝ) ((L : ℝ) / (r : ℝ)) / ((2 * A : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hmin_ge (by positivity)
  have htri : |t₀ - (b : ℝ) / (r : ℝ)| ≤ |t - (b : ℝ) / (r : ℝ)| + |t - t₀| := by
    have h := abs_sub_le t₀ t ((b : ℝ) / (r : ℝ))
    rw [abs_sub_comm t₀ t] at h
    linarith
  have hhalf : min (1 : ℝ) ((L : ℝ) / (r : ℝ)) / (A : ℝ) -
      min (1 : ℝ) ((L : ℝ) / (r : ℝ)) / ((2 * A : ℕ) : ℝ) =
      min (1 : ℝ) ((L : ℝ) / (r : ℝ)) / ((2 * A : ℕ) : ℝ) := by
    push_cast
    field_simp [hAr.ne']
    ring
  linarith [hdist₀, htt₀, h1B_le, htri, hhalf]

/-- Cell `L²` bound for a presieved Fourier sum in terms of shifted unpresieved cell `L²` bounds. -/
theorem presieve_fourier_cell_le {z D h : ℕ} (I : Finset ℕ) (w f : ℕ → ℂ)
    (hw : ∀ d, ‖w d‖ ≤ 1) {u v E_unpre : ℝ} (huv : u ≤ v) (hE0 : 0 ≤ E_unpre)
    (hshift : ∀ l : ℕ, 0 < l → l ≤ 6 * D → ∀ j : ℕ, j < l →
      (∫ t in u..v, ‖fourierOn I f (t + (j : ℝ) / (l : ℝ))‖ ^ 2) ≤ E_unpre) :
    (∫ t in u..v, ‖fourierOn I (fun n => f n * preWeight z D w (n + h)) t‖ ^ 2) ≤
      (4 * (D : ℝ) * modelNorm z) ^ 2 * E_unpre := by
  classical
  by_cases hD0 : D = 0
  · subst hD0
    have hzero : ∀ t : ℝ, fourierOn I (fun n => f n * preWeight z 0 w (n + h)) t = 0 := by
      intro t
      unfold fourierOn preWeight
      apply sum_eq_zero; intro n _
      simp
    simp [hzero]
  have hDpos : 0 < D := Nat.pos_of_ne_zero hD0
  let μ : ℕ → ℂ := fun e => ((ArithmeticFunction.moebius e : ℤ) : ℂ)
  -- Index triples `(d, e, j)` as a sigma finset
  let DE : Finset (ℕ × ℕ) := (Icc 1 D).product (6 : ℕ).divisors
  let Idx : Finset (Σ p : ℕ × ℕ, ℕ) := DE.sigma (fun p => range (p.1.lcm p.2))
  let coeff : (Σ _p : ℕ × ℕ, ℕ) → ℂ := fun idx =>
    let d := idx.1.1
    let e := idx.1.2
    let j := idx.2
    let l := d.lcm e
    (modelNorm z : ℂ) * (w d * μ e * Ex ((h : ℝ) * (j : ℝ) / (l : ℝ))) / (l : ℂ)
  let wave_shift : (Σ _p : ℕ × ℕ, ℕ) → ℝ → ℂ := fun idx t =>
    let l := idx.1.1.lcm idx.1.2
    fourierOn I f (t + (idx.2 : ℝ) / (l : ℝ))
  have hexp : ∀ t : ℝ, fourierOn I (fun n => f n * preWeight z D w (n + h)) t =
      ∑ idx ∈ Idx, coeff idx * wave_shift idx t := by
    intro t
    have h1 : fourierOn I (fun n => f n * preWeight z D w (n + h)) t =
        (modelNorm z : ℂ) * ∑ d ∈ Icc 1 D, ∑ e ∈ (6 : ℕ).divisors,
          (w d * μ e) * fourierOn I (fun n => if d.lcm e ∣ n + h then f n else 0) t := by
      unfold fourierOn
      simp_rw [presieve_expand]
      simp only [mul_sum, sum_mul]
      simp_rw [sum_comm (s := (6 : ℕ).divisors) (t := I)]
      rw [sum_comm (s := Icc 1 D) (t := I)]
      refine sum_congr rfl fun n _ => sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
      unfold shiftIndicator
      split_ifs <;> dsimp [μ] <;> ring
    rw [h1, sum_sigma, ← sum_product', mul_sum]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨hd, he⟩ := mem_product.mp hp
    let d := p.1
    let e := p.2
    let l := d.lcm e
    have hd_pos : 0 < d := (mem_Icc.mp hd).1
    have he_pos : 0 < e := Nat.pos_of_mem_divisors he
    have hl_pos : 0 < l := Nat.lcm_pos hd_pos he_pos
    have : NeZero l := ⟨hl_pos.ne'⟩
    have hdiv := @divisor_fourier l ⟨hl_pos.ne'⟩ hl_pos I f h t
    change (modelNorm z : ℂ) * ((w d * μ e) * fourierOn I (fun n => if l ∣ n + h then f n else 0) t) =
      ∑ j ∈ range l, coeff ⟨p, j⟩ * wave_shift ⟨p, j⟩ t
    rw [hdiv]
    have hsum_zmod : (∑ j : ZMod l, Ex ((h : ℝ) * (j.val : ℝ) / (l : ℝ)) * fourierOn I f (t + (j.val : ℝ) / (l : ℝ))) =
        ∑ j ∈ range l, Ex ((h : ℝ) * (j : ℝ) / (l : ℝ)) * fourierOn I f (t + (j : ℝ) / (l : ℝ)) := by
      refine sum_bij (fun (j : ZMod l) _ => j.val) ?_ ?_ ?_ ?_
      · intro j _; exact mem_range.mpr (ZMod.val_lt j)
      · intro j₁ _ j₂ _ heq; exact ZMod.val_injective l heq
      · intro k hk
        refine ⟨(k : ZMod l), mem_univ _, ?_⟩
        exact ZMod.val_natCast_of_lt (mem_range.mp hk)
      · intro _ _; rfl
    rw [hsum_zmod, div_eq_mul_inv, mul_comm _ (l : ℂ)⁻¹, mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    dsimp [coeff, wave_shift, l, d, e]
    ring
  have hcont_idx : ∀ idx ∈ Idx, Continuous (wave_shift idx) := by
    intro idx _
    dsimp [wave_shift]
    exact (fourierOn_continuous I f).comp (by fun_prop)
  have hcell_idx : ∀ idx ∈ Idx, (∫ t in u..v, ‖wave_shift idx t‖ ^ 2) ≤ E_unpre := by
    intro idx hidx
    obtain ⟨hp, hj⟩ := mem_sigma.mp hidx
    obtain ⟨hd, he⟩ := mem_product.mp hp
    have hd_pos : 0 < idx.1.1 := (mem_Icc.mp hd).1
    have hd_le : idx.1.1 ≤ D := (mem_Icc.mp hd).2
    have he_pos : 0 < idx.1.2 := Nat.pos_of_mem_divisors he
    have he_le : idx.1.2 ≤ 6 := Nat.le_of_dvd (by decide) (Nat.dvd_of_mem_divisors he)
    have hl_pos : 0 < idx.1.1.lcm idx.1.2 := Nat.lcm_pos hd_pos he_pos
    have hl_le : idx.1.1.lcm idx.1.2 ≤ 6 * D :=
      (Nat.lcm_le_mul hd_pos he_pos).trans (by nlinarith)
    exact hshift (idx.1.1.lcm idx.1.2) hl_pos hl_le idx.2 (mem_range.mp hj)
  have hcomb := combination_energy Idx coeff wave_shift u v E_unpre huv hcont_idx hcell_idx
  have hEq : (∫ t in u..v, ‖fourierOn I (fun n => f n * preWeight z D w (n + h)) t‖ ^ 2) =
      ∫ t in u..v, ‖∑ idx ∈ Idx, coeff idx * wave_shift idx t‖ ^ 2 :=
    intervalIntegral.integral_congr fun t _ => by rw [hexp t]
  rw [hEq]
  refine hcomb.trans ?_
  have hmn_nn : 0 ≤ modelNorm z := (norm_positive z).le
  have hl1 : (∑ idx ∈ Idx, ‖coeff idx‖) ≤ 4 * (D : ℝ) * modelNorm z := by
    dsimp only [Idx, DE]
    rw [sum_sigma, Finset.product_eq_sprod, sum_product]
    calc
      (∑ d ∈ Icc 1 D, ∑ e ∈ (6 : ℕ).divisors, ∑ j ∈ range (d.lcm e), ‖coeff ⟨(d, e), j⟩‖)
        ≤ ∑ d ∈ Icc 1 D, ∑ _e ∈ (6 : ℕ).divisors, modelNorm z := by
          refine sum_le_sum fun d hd => sum_le_sum fun e he => ?_
          have hd_pos : 0 < d := (mem_Icc.mp hd).1
          have he_pos : 0 < e := Nat.pos_of_mem_divisors he
          have hl_pos : (0 : ℝ) < (d.lcm e : ℕ) := by exact_mod_cast Nat.lcm_pos hd_pos he_pos
          have hterm : ∀ j ∈ range (d.lcm e), ‖coeff ⟨(d, e), j⟩‖ ≤ modelNorm z / ((d.lcm e : ℕ) : ℝ) := by
            intro j _
            dsimp [coeff]
            rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg hmn_nn, norm_Ex, mul_one, Complex.norm_natCast]
            apply div_le_div_of_nonneg_right _ hl_pos.le
            have hμ1 : ‖μ e‖ ≤ 1 := by
              dsimp [μ]
              rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
              exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := e)
            have hwμ : ‖w d‖ * ‖μ e‖ ≤ 1 :=
              (mul_le_of_le_one_left (norm_nonneg _) (hw d)).trans hμ1
            nlinarith [hwμ, hmn_nn]
          calc
            (∑ j ∈ range (d.lcm e), ‖coeff ⟨(d, e), j⟩‖)
              ≤ ∑ _j ∈ range (d.lcm e), modelNorm z / ((d.lcm e : ℕ) : ℝ) := sum_le_sum hterm
            _ = modelNorm z := by
              rw [sum_const, card_range, nsmul_eq_mul]
              field_simp [hl_pos.ne']
      _ = 4 * (D : ℝ) * modelNorm z := by
          simp only [sum_const, nsmul_eq_mul, Nat.card_Icc,
            show (6 : ℕ).divisors.card = 4 by decide, show D + 1 - 1 = D by omega]
          push_cast
          ring
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) hl1 2) hE0

/-- Unpresieved deep-minor-arc cell `L²` hypothesis for `rawModelDifference - E₀`
at high denominators `Q < q ≤ 2 * A` (`Q = ⌈N^(15 * a^3)⌉₊`, `A = ⌊N^(1/2 - 25 * a^3)⌋₊`). -/
def UnpresievedCramerDeepCellBound (N : ℕ) (a : ℝ) (tri : Bool) : Prop :=
  let ρ := a ^ 3
  let R := ⌈(N : ℝ) ^ ρ⌉₊
  let P := ⌈(N : ℝ) ^ a⌉₊
  let Q := ⌈(N : ℝ) ^ (15 * ρ)⌉₊
  let A := ⌊(N : ℝ) ^ (1 / 2 - 25 * ρ)⌋₊
  let B := chenRootBlock N
  let I := Ioc (N / 2) N
  let E₀ := smoothedWeight (R ^ 2) (N / R ^ 4) (smoothDenominator R) I (roughModelDifference N a P tri)
  let g₀ : ℕ → ℂ := fun n => rawModelDifference N a P tri n - E₀ n
  ∀ u : ℝ,
    (∀ θ ∈ Set.Icc u (u + 1 / (B : ℝ)), ∀ q ∈ Icc 1 Q, ∀ b : ℤ,
      1 / ((q : ℝ) * ((2 * A : ℕ) : ℝ)) < |θ - (b : ℝ) / (q : ℝ)|) →
    (∫ θ in u..(u + 1 / (B : ℝ)), ‖fourierOn I g₀ θ‖ ^ 2) ≤ (N : ℝ) ^ (1 - ρ / 20)

/-- Pure arithmetic deep-minor-arc cell `L²` hypothesis for `rawModelDifference N a P tri`
(`vonMangoldt - cramer P` and `tripleLambda - cramer P`, with both presieve and Farey
smoothing stripped) at high denominators `Q < q ≤ 2 * A`
(`Q = ⌈N^(15 * a^3)⌉₊`, `A = ⌊N^(1/2 - 25 * a^3)⌋₊`). -/
def RawModelDeepCellBound (N : ℕ) (a : ℝ) (tri : Bool) : Prop :=
  let ρ := a ^ 3
  let P := ⌈(N : ℝ) ^ a⌉₊
  let Q := ⌈(N : ℝ) ^ (15 * ρ)⌉₊
  let A := ⌊(N : ℝ) ^ (1 / 2 - 25 * ρ)⌋₊
  let B := chenRootBlock N
  let I := Ioc (N / 2) N
  ∀ u : ℝ,
    (∀ θ ∈ Set.Icc u (u + 1 / (B : ℝ)), ∀ q ∈ Icc 1 Q, ∀ b : ℤ,
      1 / ((q : ℝ) * ((2 * A : ℕ) : ℝ)) < |θ - (b : ℝ) / (q : ℝ)|) →
    (∫ θ in u..(u + 1 / (B : ℝ)), ‖fourierOn I (rawModelDifference N a P tri) θ‖ ^ 2) ≤
      (1 / 4 : ℝ) * (N : ℝ) ^ (1 - ρ / 20)

/-- Unconditional deep-cell `L²` bound for the Farey-smoothed model `E₀`:
because `Q = ⌈N^(15 * a^3)⌉₊ ≥ R^2` (`R = ⌈N^(a^3)⌉₊`), every frequency separated from
`1 ≤ q ≤ Q` by `1 / (2 * q * A)` is nonresonant for all Farey modes up to `R^2`, and
`chen_short_smoothed_nonresonant_bound` bounds the cell `L²` energy of `E₀` by
`(1 / 4) * N^(1 - a^3 / 20)`. -/
theorem smoothedWeight_deep_cell_le {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 40200) :
    ∀ᶠ N : ℕ in atTop, ∀ tri : Bool,
      let ρ := a ^ 3
      let R := ⌈(N : ℝ) ^ ρ⌉₊
      let P := ⌈(N : ℝ) ^ a⌉₊
      let Q := ⌈(N : ℝ) ^ (15 * ρ)⌉₊
      let A := ⌊(N : ℝ) ^ (1 / 2 - 25 * ρ)⌋₊
      let B := chenRootBlock N
      let I := Ioc (N / 2) N
      let E₀ := smoothedWeight (R ^ 2) (N / R ^ 4) (smoothDenominator R) I (roughModelDifference N a P tri)
      ∀ u : ℝ,
        (∀ θ ∈ Set.Icc u (u + 1 / (B : ℝ)), ∀ q ∈ Icc 1 Q, ∀ b : ℤ,
          1 / ((q : ℝ) * ((2 * A : ℕ) : ℝ)) < |θ - (b : ℝ) / (q : ℝ)|) →
        (∫ θ in u..(u + 1 / (B : ℝ)), ‖fourierOn I E₀ θ‖ ^ 2) ≤
          (1 / 4 : ℝ) * (N : ℝ) ^ (1 - ρ / 20) := by
  let ρ := a ^ 3
  have hρ : 0 < ρ := pow_pos ha 3
  have hρ_small : ρ ≤ 1 / 1000 := (pow_le_pow_left₀ ha.le ha' 3).trans (by norm_num)
  have ha_lt30 : a < 1 / 30 := by linarith
  filter_upwards [difference_height ha ha_lt30 (show (0 : ℝ) < 1 / 32 by norm_num),
    ((tendsto_rpow_atTop hρ).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 4,
    ((tendsto_rpow_atTop (show 0 < 1 / 2 - 25 * ρ by linarith)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 4,
    ((tendsto_rpow_atTop (show 0 < 1 / 32 - 4 * ρ by linarith)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 17,
    ((tendsto_rpow_atTop (show 0 < 1 / 2 - 8 * ρ by linarith)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 256,
    ((tendsto_rpow_atTop (show 0 < 3 / 8 - ρ / 20 by linarith)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 100,
    eventually_ge_atTop (16 : ℕ)]
    with N hdiff_h hNρ hNA hNL hNR8 hN_fin hN
  intro tri
  dsimp only
  change (4 : ℝ) ≤ (N : ℝ) ^ ρ at hNρ
  change (4 : ℝ) ≤ (N : ℝ) ^ (1 / 2 - 25 * ρ) at hNA
  change (17 : ℝ) ≤ (N : ℝ) ^ (1 / 32 - 4 * ρ) at hNL
  change (256 : ℝ) ≤ (N : ℝ) ^ (1 / 2 - 8 * ρ) at hNR8
  change (100 : ℝ) ≤ (N : ℝ) ^ (3 / 8 - ρ / 20) at hN_fin
  let R := ⌈(N : ℝ) ^ ρ⌉₊
  let P := ⌈(N : ℝ) ^ a⌉₊
  let Q := ⌈(N : ℝ) ^ (15 * ρ)⌉₊
  let A := ⌊(N : ℝ) ^ (1 / 2 - 25 * ρ)⌋₊
  let B := chenRootBlock N
  let I := Ioc (N / 2) N
  let E₀ := smoothedWeight (R ^ 2) (N / R ^ 4) (smoothDenominator R) I (roughModelDifference N a P tri)
  intro u hcell
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hB_pos : 0 < B := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hN_pos _)
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB_pos
  have hB_ge_root : (N : ℝ) ^ (1 / 2 : ℝ) ≤ B := Nat.le_ceil _
  have hR_ge1 : 1 ≤ R := Nat.one_le_ceil_iff.mpr (Real.rpow_pos_of_pos hN_pos ρ)
  have hR_pos : 0 < R := hR_ge1
  have hRr_pos : (0 : ℝ) < R := by exact_mod_cast hR_pos
  have hR_le : (R : ℝ) ≤ 2 * (N : ℝ) ^ ρ := by
    have hlt := (Nat.ceil_lt_add_one (Real.rpow_nonneg hN_pos.le ρ)).le
    linarith [hNρ]
  have hR2_ge1 : 1 ≤ R ^ 2 := Nat.one_le_pow 2 R hR_ge1
  have hR2_pos : (0 : ℝ) < (R ^ 2 : ℕ) := by exact_mod_cast hR2_ge1
  have hR2_real_le : ((R ^ 2 : ℕ) : ℝ) ≤ 4 * (N : ℝ) ^ (2 * ρ) := by
    push_cast
    have hsq := pow_le_pow_left₀ hRr_pos.le hR_le 2
    have hexp : ((N : ℝ) ^ ρ) ^ 2 = (N : ℝ) ^ (2 * ρ) := by
      rw [← Real.rpow_mul_natCast hN_pos.le]; congr 1; push_cast; ring
    nlinarith [hsq, hexp]
  have hR2_le_Q : R ^ 2 ≤ Q := by
    have hle : ((R ^ 2 : ℕ) : ℝ) ≤ (Q : ℝ) := by
      calc
        ((R ^ 2 : ℕ) : ℝ) ≤ 4 * (N : ℝ) ^ (2 * ρ) := hR2_real_le
        _ ≤ (N : ℝ) ^ ρ * (N : ℝ) ^ (2 * ρ) := by gcongr
        _ = (N : ℝ) ^ (3 * ρ) := by rw [← Real.rpow_add hN_pos]; congr 1; ring
        _ ≤ (N : ℝ) ^ (15 * ρ) := Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith)
        _ ≤ (Q : ℝ) := Nat.le_ceil _
    exact_mod_cast hle
  have hA_ge1 : 1 ≤ A := (Nat.one_le_floor_iff _).mpr (by linarith [hNA])
  have hAr_pos : (0 : ℝ) < A := by exact_mod_cast hA_ge1
  have hA_le : (A : ℝ) ≤ (N : ℝ) ^ (1 / 2 - 25 * ρ) :=
    Nat.floor_le (Real.rpow_nonneg hN_pos.le _)
  have hP_le : P ≤ N := Nat.ceil_le.mpr
    (by simpa using Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith : a ≤ 1))
  let U : ℝ := (N : ℝ) ^ (1 / 32 : ℝ)
  have hU_nn : 0 ≤ U := by dsimp [U]; positivity
  have hu_bound : ∀ m ∈ I, ‖roughModelDifference N a P tri m‖ ≤ U := by
    intro m hm
    unfold roughModelDifference
    split_ifs
    · simp only [norm_zero]; exact hU_nn
    · exact hdiff_h P hP_le tri m hm
  let δ : ℝ := 1 / (2 * ((R ^ 2 : ℕ) : ℝ) * (A : ℝ))
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  let T_sm : ℕ := N / R ^ 4
  let L_sm : ℝ := (2 * (T_sm : ℝ) + (N : ℝ)) / (2 * (T_sm : ℝ) + 1)
  have hL_le : L_sm ≤ (N : ℝ) ^ (1 / 32 : ℝ) := by
    have hdiv := Nat.lt_mul_div_succ N (pow_pos hR_pos 4)
    have hdiv_r : (N : ℝ) < (R : ℝ) ^ 4 * ((T_sm : ℝ) + 1) := by exact_mod_cast hdiv
    have hden_pos : (0 : ℝ) < 2 * (T_sm : ℝ) + 1 := by positivity
    have hN_le_R4 : (N : ℝ) ≤ (R : ℝ) ^ 4 * (2 * (T_sm : ℝ) + 1) := by
      have hT_nn : (0 : ℝ) ≤ T_sm := Nat.cast_nonneg _
      have hR4_nn : (0 : ℝ) ≤ (R : ℝ) ^ 4 := by positivity
      nlinarith
    have hL1 : L_sm ≤ 1 + (R : ℝ) ^ 4 := by
      dsimp [L_sm]
      rw [div_le_iff₀ hden_pos]
      linarith
    have hR4_le : (R : ℝ) ^ 4 ≤ 16 * (N : ℝ) ^ (4 * ρ) := by
      have hp4 := pow_le_pow_left₀ hRr_pos.le hR_le 4
      have hexp4 : ((N : ℝ) ^ ρ) ^ 4 = (N : ℝ) ^ (4 * ρ) := by
        rw [← Real.rpow_mul_natCast hN_pos.le]; congr 1; push_cast; ring
      nlinarith [hp4, hexp4]
    have h1_le : (1 : ℝ) ≤ (N : ℝ) ^ (4 * ρ) := Real.one_le_rpow hN1.le (by positivity)
    calc
      L_sm ≤ 1 + (R : ℝ) ^ 4 := hL1
      _ ≤ 17 * (N : ℝ) ^ (4 * ρ) := by linarith
      _ ≤ (N : ℝ) ^ (1 / 32 - 4 * ρ) * (N : ℝ) ^ (4 * ρ) := by gcongr
      _ = (N : ℝ) ^ (1 / 32 : ℝ) := by rw [← Real.rpow_add hN_pos]; congr 1; ring
  have htail_le : 1 / (2 * δ) + ((R ^ 2 : ℕ) : ℝ) ^ 2 * (1 + Real.log (((R ^ 2 : ℕ) : ℝ) ^ 2)) ≤
      5 * (N : ℝ) ^ (1 / 2 : ℝ) := by
    have hinv_δ : 1 / (2 * δ) = ((R ^ 2 : ℕ) : ℝ) * (A : ℝ) := by
      dsimp [δ]
      field_simp [hR2_pos.ne', hAr_pos.ne']
    have hterm1 : ((R ^ 2 : ℕ) : ℝ) * (A : ℝ) ≤ 4 * (N : ℝ) ^ (1 / 2 : ℝ) := by
      have hA_le2 : (A : ℝ) ≤ (N : ℝ) ^ (1 / 2 - 2 * ρ) :=
        hA_le.trans (Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith))
      calc
        ((R ^ 2 : ℕ) : ℝ) * (A : ℝ)
          ≤ (4 * (N : ℝ) ^ (2 * ρ)) * (N : ℝ) ^ (1 / 2 - 2 * ρ) := by gcongr
        _ = 4 * ((N : ℝ) ^ (2 * ρ) * (N : ℝ) ^ (1 / 2 - 2 * ρ)) := by ring
        _ = 4 * (N : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hN_pos]; congr 2; ring
    let X_R : ℝ := ((R ^ 2 : ℕ) : ℝ) ^ 2
    have hXR_pos : 0 < X_R := by dsimp [X_R]; positivity
    have hlog_XR : 1 + Real.log X_R ≤ X_R := by linarith [Real.log_le_sub_one_of_pos hXR_pos]
    have hXR2_le : X_R ^ 2 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      have hXR_eq : X_R ^ 2 = (R : ℝ) ^ 8 := by dsimp [X_R]; push_cast; ring
      have hp8 := pow_le_pow_left₀ hRr_pos.le hR_le 8
      have hexp8 : ((N : ℝ) ^ ρ) ^ 8 = (N : ℝ) ^ (8 * ρ) := by
        rw [← Real.rpow_mul_natCast hN_pos.le]; congr 1; push_cast; ring
      have hR8 : (R : ℝ) ^ 8 ≤ 256 * (N : ℝ) ^ (8 * ρ) := by
        calc
          (R : ℝ) ^ 8 ≤ (2 * (N : ℝ) ^ ρ) ^ 8 := hp8
          _ = 256 * ((N : ℝ) ^ ρ) ^ 8 := by ring
          _ = 256 * (N : ℝ) ^ (8 * ρ) := by rw [hexp8]
      calc
        X_R ^ 2 = (R : ℝ) ^ 8 := hXR_eq
        _ ≤ 256 * (N : ℝ) ^ (8 * ρ) := hR8
        _ ≤ (N : ℝ) ^ (1 / 2 - 8 * ρ) * (N : ℝ) ^ (8 * ρ) := by gcongr
        _ = (N : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hN_pos]; congr 1; ring
    have hterm2 : X_R * (1 + Real.log X_R) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      calc
        X_R * (1 + Real.log X_R) ≤ X_R * X_R := mul_le_mul_of_nonneg_left hlog_XR hXR_pos.le
        _ = X_R ^ 2 := by ring
        _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) := hXR2_le
    rw [hinv_δ]
    dsimp [X_R] at hterm2
    linarith [hterm1, hterm2]
  have hI_eq : I = Icc (N / 2 + 1) N := by
    ext n; simp only [I, mem_Ioc, mem_Icc]; omega
  have hcard_I : (Icc (N / 2 + 1) N).card ≤ N := by simp only [Nat.card_Icc]; omega
  have hE_eq : ∀ n : ℕ, E₀ n = Conjectures.Goldbach.ChenSmoothedFarey.chenShortSmoothed
      (R ^ 2) T_sm (smoothDenominator R) I (roughModelDifference N a P tri) n := by
    intro n
    unfold E₀ T_sm smoothedWeight shortArcKernel
      Conjectures.Goldbach.ChenSmoothedFarey.chenShortSmoothed
      Conjectures.Goldbach.ChenSmoothedFarey.chenShortArcKernel
    rfl
  have hpt : ∀ θ ∈ Set.Icc u (u + 1 / (B : ℝ)),
      ‖fourierOn I E₀ θ‖ ^ 2 ≤ 25 * (N : ℝ) ^ (9 / 8 : ℝ) := by
    intro θ hθ
    have hsep : ∀ i ∈ fareyIndices (R ^ 2),
        δ ≤ OAI.Problem337.RealPhase.integerDistance (θ - (fareyValue i : ℝ)) := by
      intro i _
      let q := i.1.1
      have hq_mem : q ∈ Icc 1 (R ^ 2) := i.1.2
      have hq_pos : 0 < q := (mem_Icc.mp hq_mem).1
      have hq_le_R2 : q ≤ R ^ 2 := (mem_Icc.mp hq_mem).2
      have hq_Q : q ∈ Icc 1 Q := mem_Icc.mpr ⟨hq_pos, hq_le_R2.trans hR2_le_Q⟩
      let k : ℤ := round (θ - (fareyValue i : ℝ))
      let b : ℤ := (i.2.val.val : ℤ) + k * (q : ℤ)
      have hfv : (fareyValue i : ℝ) = (i.2.val.val : ℝ) / (q : ℝ) := by
        unfold fareyValue unitFraction
        dsimp [q]
        rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
      have hdist_eq : OAI.Problem337.RealPhase.integerDistance (θ - (fareyValue i : ℝ)) =
          |θ - (b : ℝ) / (q : ℝ)| := by
        unfold OAI.Problem337.RealPhase.integerDistance
        change |θ - (fareyValue i : ℝ) - (k : ℝ)| = |θ - (b : ℝ) / (q : ℝ)|
        congr 1
        have hqr : (0 : ℝ) < q := by exact_mod_cast hq_pos
        rw [hfv]
        dsimp [b]
        push_cast
        field_simp [hqr.ne']
        ring
      rw [hdist_eq]
      have hcell_i := (hcell θ hθ q hq_Q b).le
      refine le_trans ?_ hcell_i
      have hq_cast : (q : ℝ) ≤ ((R ^ 2 : ℕ) : ℝ) := by exact_mod_cast hq_le_R2
      dsimp [δ, A, ρ] at hq_cast hAr_pos ⊢
      apply one_div_le_one_div_of_le (by positivity)
      push_cast at hq_cast hAr_pos ⊢
      nlinarith [hq_cast, hAr_pos]
    have hf_eq : fourierOn I E₀ θ = ∑ n ∈ Icc (N / 2 + 1) N,
        Conjectures.Goldbach.ChenSmoothedFarey.chenShortSmoothed
          (R ^ 2) T_sm (smoothDenominator R) I (roughModelDifference N a P tri) n *
          Ex (θ * (n : ℝ)) := by
      conv_lhs => unfold fourierOn; rw [hI_eq]
      exact sum_congr rfl fun n _ => by rw [hE_eq n]
    have hnonres : ‖∑ n ∈ Icc (N / 2 + 1) N,
        Conjectures.Goldbach.ChenSmoothedFarey.chenShortSmoothed
          (R ^ 2) T_sm (smoothDenominator R) I (roughModelDifference N a P tri) n *
          Ex (θ * (n : ℝ))‖ ≤
        L_sm * U * (1 / (2 * δ) + ((R ^ 2 : ℕ) : ℝ) ^ 2 * (1 + Real.log (((R ^ 2 : ℕ) : ℝ) ^ 2))) :=
      Conjectures.Goldbach.ChenSmoothedFarey.chen_short_smoothed_nonresonant_bound
        hR2_ge1 T_sm (N / 2 + 1) N N hcard_I (smoothDenominator R) (smooth_denominator_bounded R)
        I (roughModelDifference N a P tri) hU_nn hδ_pos hu_bound θ hsep
    rw [← hf_eq] at hnonres
    have hL_nn : 0 ≤ L_sm := by dsimp [L_sm]; positivity
    have htail_nn : 0 ≤ 1 / (2 * δ) + ((R ^ 2 : ℕ) : ℝ) ^ 2 * (1 + Real.log (((R ^ 2 : ℕ) : ℝ) ^ 2)) := by
      have h1_le : (1 : ℝ) ≤ ((R ^ 2 : ℕ) : ℝ) ^ 2 := by
        exact_mod_cast Nat.one_le_pow 2 (R ^ 2) hR2_ge1
      have hlog_nn : 0 ≤ 1 + Real.log (((R ^ 2 : ℕ) : ℝ) ^ 2) := by
        linarith [Real.log_nonneg h1_le]
      exact add_nonneg (by positivity) (mul_nonneg (by positivity) hlog_nn)
    have hnorm_le : ‖fourierOn I E₀ θ‖ ≤ 5 * (N : ℝ) ^ (9 / 16 : ℝ) := by
      calc
        ‖fourierOn I E₀ θ‖
          ≤ L_sm * U * (1 / (2 * δ) + ((R ^ 2 : ℕ) : ℝ) ^ 2 * (1 + Real.log (((R ^ 2 : ℕ) : ℝ) ^ 2))) := hnonres
        _ ≤ ((N : ℝ) ^ (1 / 32 : ℝ) * U) * (5 * (N : ℝ) ^ (1 / 2 : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hL_le hU_nn) htail_le
              htail_nn (by positivity)
        _ = 5 * ((N : ℝ) ^ (1 / 32 : ℝ) * (N : ℝ) ^ (1 / 32 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) := by
            dsimp [U]; ring
        _ = 5 * (N : ℝ) ^ (9 / 16 : ℝ) := by
            rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; congr 2; norm_num
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    refine hsq.trans_eq ?_
    rw [mul_pow, ← Real.rpow_mul_natCast hN_pos.le]
    norm_num
  have huv : u ≤ u + 1 / (B : ℝ) := by linarith [one_div_pos.mpr hBr]
  have hcE : Continuous (fun θ => ‖fourierOn I E₀ θ‖ ^ 2) :=
    ((fourierOn_continuous I E₀).norm).pow 2
  have h1B : 1 / (B : ℝ) ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hN_pos.le, one_div]
    exact inv_anti₀ (Real.rpow_pos_of_pos hN_pos _) hB_ge_root
  calc
    (∫ θ in u..(u + 1 / (B : ℝ)), ‖fourierOn I E₀ θ‖ ^ 2)
      ≤ ∫ _θ in u..(u + 1 / (B : ℝ)), (25 * (N : ℝ) ^ (9 / 8 : ℝ)) :=
        intervalIntegral.integral_mono_on huv
          (hcE.intervalIntegrable (μ := volume) _ _)
          (continuous_const.intervalIntegrable (μ := volume) _ _)
          hpt
    _ = 25 * (N : ℝ) ^ (9 / 8 : ℝ) * (1 / (B : ℝ)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    _ ≤ 25 * (N : ℝ) ^ (9 / 8 : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by gcongr
    _ = 25 * (N : ℝ) ^ (5 / 8 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hN_pos]; congr 2; norm_num
    _ ≤ ((1 / 4 : ℝ) * (N : ℝ) ^ (3 / 8 - ρ / 20)) * (N : ℝ) ^ (5 / 8 : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hN_pos.le _)
        linarith [hN_fin]
    _ = (1 / 4 : ℝ) * (N : ℝ) ^ (1 - ρ / 20) := by
        rw [mul_assoc, ← Real.rpow_add hN_pos]; congr 2; ring

/-- Reduces `UnpresievedCramerDeepCellBound N a tri` unconditionally to `RawModelDeepCellBound N a tri`
by stripping the Farey-smoothed model `E₀` via `smoothedWeight_deep_cell_le`. -/
theorem unpresieved_cramer_deep_of_raw_model {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 40200) :
    ∀ᶠ N : ℕ in atTop, ∀ tri : Bool,
      RawModelDeepCellBound N a tri → UnpresievedCramerDeepCellBound N a tri := by
  filter_upwards [smoothedWeight_deep_cell_le ha ha', eventually_ge_atTop (4 : ℕ)] with N hE_cell hN
  intro tri hraw u hcell
  let ρ := a ^ 3
  let R := ⌈(N : ℝ) ^ ρ⌉₊
  let P := ⌈(N : ℝ) ^ a⌉₊
  let B := chenRootBlock N
  let I := Ioc (N / 2) N
  let f_raw := rawModelDifference N a P tri
  let E₀ := smoothedWeight (R ^ 2) (N / R ^ 4) (smoothDenominator R) I (roughModelDifference N a P tri)
  let g₀ : ℕ → ℂ := fun n => f_raw n - E₀ n
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hBr : (0 : ℝ) < B := by
    exact_mod_cast (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hN_pos _) : 0 < B)
  have huv : u ≤ u + 1 / (B : ℝ) := by linarith [one_div_pos.mpr hBr]
  have hpt : ∀ θ : ℝ, ‖fourierOn I g₀ θ‖ ^ 2 ≤
      2 * ‖fourierOn I f_raw θ‖ ^ 2 + 2 * ‖fourierOn I E₀ θ‖ ^ 2 := by
    intro θ
    have hsub : fourierOn I g₀ θ = fourierOn I f_raw θ - fourierOn I E₀ θ := by
      unfold fourierOn g₀
      simp only [sub_mul, sum_sub_distrib]
    rw [hsub]
    have h1 := norm_sub_le (fourierOn I f_raw θ) (fourierOn I E₀ θ)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [h2, sq_nonneg (‖fourierOn I f_raw θ‖ - ‖fourierOn I E₀ θ‖)]
  have hc_g : Continuous (fun θ => ‖fourierOn I g₀ θ‖ ^ 2) :=
    ((fourierOn_continuous I g₀).norm).pow 2
  have hc_f : Continuous (fun θ => 2 * ‖fourierOn I f_raw θ‖ ^ 2) :=
    continuous_const.mul (((fourierOn_continuous I f_raw).norm).pow 2)
  have hc_E : Continuous (fun θ => 2 * ‖fourierOn I E₀ θ‖ ^ 2) :=
    continuous_const.mul (((fourierOn_continuous I E₀).norm).pow 2)
  have hraw_u := hraw u hcell
  have hE_u := hE_cell tri u hcell
  calc
    (∫ θ in u..(u + 1 / (B : ℝ)), ‖fourierOn I g₀ θ‖ ^ 2)
      ≤ ∫ θ in u..(u + 1 / (B : ℝ)), (2 * ‖fourierOn I f_raw θ‖ ^ 2 + 2 * ‖fourierOn I E₀ θ‖ ^ 2) :=
        intervalIntegral.integral_mono_on huv
          (hc_g.intervalIntegrable (μ := volume) _ _)
          ((hc_f.add hc_E).intervalIntegrable (μ := volume) _ _)
          (fun θ _ => hpt θ)
    _ = 2 * (∫ θ in u..(u + 1 / (B : ℝ)), ‖fourierOn I f_raw θ‖ ^ 2) +
        2 * (∫ θ in u..(u + 1 / (B : ℝ)), ‖fourierOn I E₀ θ‖ ^ 2) := by
        rw [intervalIntegral.integral_add (hc_f.intervalIntegrable (μ := volume) _ _)
              (hc_E.intervalIntegrable (μ := volume) _ _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ ≤ 2 * ((1 / 4 : ℝ) * (N : ℝ) ^ (1 - ρ / 20)) + 2 * ((1 / 4 : ℝ) * (N : ℝ) ^ (1 - ρ / 20)) :=
        add_le_add (mul_le_mul_of_nonneg_left hraw_u (by norm_num))
          (mul_le_mul_of_nonneg_left hE_u (by norm_num))
    _ = (N : ℝ) ^ (1 - ρ / 20) := by ring

set_option maxHeartbeats 800000 in
/-- Strips `paperPreSieve` and physical shifts on deep-minor-arc cells:
`UnpresievedCramerDeepCellBound N a tri` implies the `N^(1 - a^3 / 40)` deep-cell `L²` bound
for `chenRawCramerDefect N a tri pre` outside `chenThickArcs (6 * D) Q A`. -/
theorem chen_cramer_deep_cells_of_unpresieved :
    ∃ A_pre : ℝ, 0 < A_pre ∧ ∀ {a : ℝ}, 0 < a → a ≤ A_pre →
      ∀ᶠ N : ℕ in atTop, ∀ tri pre : Bool,
        UnpresievedCramerDeepCellBound N a tri →
        let ρ := a ^ 3
        let D := ⌊Real.exp (betaDepth N a)⌋₊
        let Q := ⌈(N : ℝ) ^ (15 * ρ)⌉₊
        let A := ⌊(N : ℝ) ^ (1 / 2 - 25 * ρ)⌋₊
        let R₀ := ⌈(N : ℝ) ^ (ρ / 100)⌉₊
        let rad := (N : ℝ) ^ (-1 + ρ / 100)
        let W_thick := chenThickArcs (6 * D) Q A
        let B := chenRootBlock N
        let I := Ioc (N / 2) N
        ∀ j < B, (∫ t in ((j : ℝ) / B)..(((j : ℝ) + 1) / B),
          (W_thick ∪ chenNarrowArcs R₀ rad)ᶜ.indicator
            (fun x => ‖fourierOn I (chenRawCramerDefect N a tri pre) x‖ ^ 2) t) ≤
          (N : ℝ) ^ (1 - ρ / 40) := by
  obtain ⟨A₀, C_mod, hA₀, hC_mod, horig⟩ := original_variable_model
  refine ⟨min A₀ (1 / 40200), lt_min hA₀ (by norm_num), ?_⟩
  intro a ha ha_top
  have ha_A₀ : a ≤ A₀ := ha_top.trans (min_le_left _ _)
  have ha' : a ≤ 1 / 40200 := ha_top.trans (min_le_right _ _)
  let ρ := a ^ 3
  have hρ : 0 < ρ := pow_pos ha 3
  have ha_lt30 : a < 1 / 30 := by linarith
  let K₀ := (Real.exp (-Real.eulerMascheroniConstant))⁻¹ + 1
  have hK₀_pos : 0 < K₀ := by
    dsimp [K₀]; have := Real.exp_pos (-Real.eulerMascheroniConstant); positivity
  have hlim_norm := cramer_normalization_limit.eventually
    (gt_mem_nhds (show (Real.exp (-Real.eulerMascheroniConstant))⁻¹ < K₀ by dsimp [K₀]; linarith))
  have ho_presieve := ((isLittleO_log_rpow_rpow_atTop 2 (show 0 < ρ / 200 by positivity)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (gt_mem_nhds (show 0 < 1 / (64 * K₀ ^ 2) by positivity))
  filter_upwards [horig a ha ha_A₀, hlim_norm, ho_presieve,
    rank_log_ratios.choose_spec.2 a ha (by linarith),
    model_edge_height ha ha_lt30 (show (0 : ℝ) < 1 / 32 by norm_num),
    beta_sieve_height ha (by linarith) (show (0 : ℝ) < 1 / 32 by norm_num),
    spectral_height (show (0 : ℝ) < 1 / 32 by norm_num),
    ((tendsto_rpow_atTop hρ).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 4,
    ((tendsto_rpow_atTop (show 0 < 1 / 2 - 25 * ρ by
      dsimp [ρ]; have : a ^ 3 ≤ 1 / 1000 := (pow_le_pow_left₀ ha.le ha' 3).trans (by norm_num); linarith)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 4,
    ((tendsto_rpow_atTop (show 0 < 1 - ρ / 40 + 3 / 8 by
      dsimp [ρ]; have : a ^ 3 ≤ 1 := pow_le_one₀ ha.le (by linarith); linarith)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (64 * (1 + C_mod) ^ 2 + 1),
    eventually_ge_atTop (32 : ℕ)]
    with N horigN hnorm ho_pre hR_rat hF_edge hW_pre hspec_h hNρ hNA hN_bdry hN
  intro tri pre hunpre
  dsimp only
  change (4 : ℝ) ≤ (N : ℝ) ^ ρ at hNρ
  change (4 : ℝ) ≤ (N : ℝ) ^ (1 / 2 - 25 * ρ) at hNA
  change 64 * (1 + C_mod) ^ 2 + 1 ≤ (N : ℝ) ^ (1 - ρ / 40 + 3 / 8) at hN_bdry
  let D := ⌊Real.exp (betaDepth N a)⌋₊
  let Q := ⌈(N : ℝ) ^ (15 * ρ)⌉₊
  let A := ⌊(N : ℝ) ^ (1 / 2 - 25 * ρ)⌋₊
  let R₀ := ⌈(N : ℝ) ^ (ρ / 100)⌉₊
  let rad := (N : ℝ) ^ (-1 + ρ / 100)
  let W_thick := chenThickArcs (6 * D) Q A
  let B := chenRootBlock N
  let I := Ioc (N / 2) N
  let R := ⌈(N : ℝ) ^ ρ⌉₊
  let P := ⌈(N : ℝ) ^ a⌉₊
  let z := modelLevel (a ^ 4) N
  let E₀ := smoothedWeight (R ^ 2) (N / R ^ 4) (smoothDenominator R) I (roughModelDifference N a P tri)
  let E_sm := fun n => if n ∈ I then E₀ n else 0
  let g₀ : ℕ → ℂ := fun n => rawModelDifference N a P tri n - E₀ n
  let c_arg := fun n : ℕ => if tri then n - 2 else n + 2
  let g_pre : ℕ → ℂ := fun n => (rawModelDifference N a P tri n - E_sm n) * (paperPreSieve N a pre (c_arg n) : ℂ)
  intro j hj
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hB_pos : 0 < B := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hN_pos _)
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB_pos
  have hB_ge_root : (N : ℝ) ^ (1 / 2 : ℝ) ≤ B := Nat.le_ceil _
  let u := (j : ℝ) / B
  let v := ((j : ℝ) + 1) / B
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have huv : u ≤ v := by dsimp [u, v]; exact div_le_div_of_nonneg_right (by linarith) hBr.le
  have hv1 : v ≤ 1 := by dsimp [v]; exact (div_le_one hBr).mpr (by exact_mod_cast (Nat.succ_le_of_lt hj))
  have hv_eq : v = u + 1 / (B : ℝ) := by dsimp [u, v]; ring
  by_cases hsub_thick : Set.Icc u v ⊆ W_thick
  · have hzero_on : ∀ t ∈ Set.uIcc u v,
        (W_thick ∪ chenNarrowArcs R₀ rad)ᶜ.indicator
          (fun x => ‖fourierOn I (chenRawCramerDefect N a tri pre) x‖ ^ 2) t = 0 := by
      intro t ht
      rw [Set.uIcc_of_le huv] at ht
      have ht_in : t ∈ W_thick ∪ chenNarrowArcs R₀ rad := Or.inl (hsub_thick ht)
      exact Set.indicator_of_notMem (not_not.mpr ht_in) _
    rw [intervalIntegral.integral_congr hzero_on, intervalIntegral.integral_zero]
    positivity
  have hD_ge1 : 1 ≤ D := by
    dsimp [D]
    apply (Nat.one_le_floor_iff _).mpr
    have hbd_nn : 0 ≤ betaDepth N a := by dsimp [betaDepth]; positivity
    exact Real.one_le_exp hbd_nn
  have hD_le : (D : ℝ) ≤ (N : ℝ) ^ (ρ / 100) := by
    dsimp [D, betaDepth, ρ]
    rw [Real.rpow_def_of_pos hN_pos]
    apply (Nat.floor_le (Real.exp_pos _).le).trans_eq
    rw [mul_comm (a ^ 3 / 100)]
  have hL_ge1 : 1 ≤ 6 * D := by omega
  have hQ_ge1 : 1 ≤ Q := Nat.one_le_ceil_iff.mpr (Real.rpow_pos_of_pos hN_pos _)
  have hQ_le : (Q : ℝ) ≤ 2 * (N : ℝ) ^ (15 * ρ) := by
    have hlt := (Nat.ceil_lt_add_one (Real.rpow_nonneg hN_pos.le (15 * ρ))).le
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (15 * ρ) :=
      Real.one_le_rpow hN1.le (by positivity)
    linarith
  have hA_ge1 : 1 ≤ A := (Nat.one_le_floor_iff _).mpr (by linarith [hNA])
  have hA_le : (A : ℝ) ≤ (N : ℝ) ^ (1 / 2 - 25 * ρ) :=
    Nat.floor_le (Real.rpow_nonneg hN_pos.le _)
  have hQAB : 2 * Q * A ≤ B := by
    have hQA_real : 2 * (Q : ℝ) * (A : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      calc
        2 * (Q : ℝ) * (A : ℝ)
          ≤ 2 * (2 * (N : ℝ) ^ (15 * ρ)) * (N : ℝ) ^ (1 / 2 - 25 * ρ) := by gcongr
        _ = 4 * ((N : ℝ) ^ (15 * ρ) * (N : ℝ) ^ (1 / 2 - 25 * ρ)) := by ring
        _ = 4 * (N : ℝ) ^ (-10 * ρ + 1 / 2) := by
            rw [← Real.rpow_add hN_pos]; congr 2; ring
        _ ≤ (N : ℝ) ^ ρ * (N : ℝ) ^ (-10 * ρ + 1 / 2) := by gcongr
        _ = (N : ℝ) ^ (-9 * ρ + 1 / 2) := by rw [← Real.rpow_add hN_pos]; congr 1; ring
        _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith)
    exact_mod_cast hQA_real.trans hB_ge_root
  have hout_cell : ∀ t ∈ Set.Icc u v, Outside (6 * D) Q (2 * A) t :=
    cell_outside_of_not_subset_thick hL_ge1 hQ_ge1 hA_ge1 hQAB hu0 huv hv1
      (by linarith [hv_eq]) hsub_thick
  have hmeas_compl : MeasurableSet (W_thick ∪ chenNarrowArcs R₀ rad)ᶜ :=
    ((chenThickArcs_measurable (6 * D) Q A).union (chenNarrowArcs_measurable R₀ rad)).compl
  have hf_cont := fourierOn_continuous I (chenRawCramerDefect N a tri pre)
  have hf2_cont : Continuous (fun x => ‖fourierOn I (chenRawCramerDefect N a tri pre) x‖ ^ 2) :=
    ((hf_cont.norm).pow 2)
  have hi_ind : IntervalIntegrable
      ((W_thick ∪ chenNarrowArcs R₀ rad)ᶜ.indicator
        (fun x => ‖fourierOn I (chenRawCramerDefect N a tri pre) x‖ ^ 2)) volume u v := by
    have hi := hf2_cont.intervalIntegrable (μ := volume) u v
    exact ⟨hi.1.indicator hmeas_compl, hi.2.indicator hmeas_compl⟩
  apply (intervalIntegral.integral_mono_on huv hi_ind
    (hf2_cont.intervalIntegrable (μ := volume) u v)
    (fun t _ => by
      by_cases ht : t ∈ (W_thick ∪ chenNarrowArcs R₀ rad)ᶜ
      · rw [Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht]; exact sq_nonneg _)).trans
  let w : ℕ → ℂ := fun d => (betaDivisor (betaDepth N a) pre (preSmallPrimes N a) d : ℂ)
  have hw_le1 : ∀ d, ‖w d‖ ≤ 1 := by
    intro d; dsimp [w]; rw [Complex.norm_real, Real.norm_eq_abs]; exact beta_divisor_bound ..
  let shift_h : ℕ := if tri then 6 * D.factorial - 2 else 2
  have hsize_bw : 202 * betaWidth N a ≤ betaDepth N a := by
    dsimp [betaWidth, betaDepth]
    have h1 := mul_le_mul_of_nonneg_right ha' (pow_nonneg ha.le 3)
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hlog_pos.le
    linarith
  have hg_pre_eq : ∀ t : ℝ, fourierOn I g_pre t =
      fourierOn I (fun n => g₀ n * preWeight z D w (n + shift_h)) t := by
    intro t
    refine sum_congr rfl fun n hn => ?_
    have hn_lo := (mem_Ioc.mp hn).1
    have hc_pos : 0 < c_arg n := by dsimp [c_arg]; split <;> omega
    have hpre_id := beta_pre_weight_identity (by omega : 1 < N) hc_pos ha hsize_bw pre
    dsimp only [g_pre, E_sm, g₀]
    rw [ite_eq_left hn, ← hpre_id]
    congr 2
    cases tri
    · rfl
    · exact presieve_back_shift (by omega : 2 ≤ n) z D w
  have hshift_cells : ∀ l : ℕ, 0 < l → l ≤ 6 * D → ∀ k : ℕ, k < l →
      (∫ t in u..v, ‖fourierOn I g₀ (t + (k : ℝ) / (l : ℝ))‖ ^ 2) ≤ (N : ℝ) ^ (1 - ρ / 20) := by
    intro l hl_pos hl_le k _
    let α₀ := (k : ℝ) / (l : ℝ)
    have hchg := intervalIntegral.integral_comp_add_right
      (fun θ => ‖fourierOn I g₀ θ‖ ^ 2) α₀ (a := u) (b := v)
    have hchg' : (∫ t in u..v, ‖fourierOn I g₀ (t + α₀)‖ ^ 2) =
        ∫ θ in (u + α₀)..((u + α₀) + 1 / (B : ℝ)), ‖fourierOn I g₀ θ‖ ^ 2 := by
      have hv_add : v + α₀ = (u + α₀) + 1 / (B : ℝ) := by rw [hv_eq]; ring
      rw [← hv_add]
      exact hchg
    rw [hchg']
    apply hunpre (u + α₀)
    intro θ hθ q hq b
    have ht_mem : θ - α₀ ∈ Set.Icc u v := by
      rw [hv_eq]
      exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hout_t := hout_cell (θ - α₀) ht_mem
    by_contra hle
    have hq_gt : Q < q := translate_high hout_t hl_pos hl_le (mem_Icc.mp hq).1
      (by omega : 0 < 2 * A) (k : ℤ) b
      (by
        have heq : (θ - α₀) + ((k : ℤ) : ℝ) / (l : ℝ) - (b : ℝ) / (q : ℝ) = θ - (b : ℝ) / (q : ℝ) := by
          dsimp [α₀]; push_cast; ring
        rw [heq]
        exact le_of_not_gt hle)
    exact absurd hq_gt (not_lt_of_ge (mem_Icc.mp hq).2)
  have hg_pre_cell : (∫ t in u..v, ‖fourierOn I g_pre t‖ ^ 2) ≤
      (4 * (D : ℝ) * modelNorm z) ^ 2 * (N : ℝ) ^ (1 - ρ / 20) := by
    rw [intervalIntegral.integral_congr (fun t _ => by rw [hg_pre_eq t])]
    exact presieve_fourier_cell_le I w g₀ hw_le1 huv (by positivity) hshift_cells
  have hz_le : z ≤ N := by
    have hc : ⌈(N : ℝ) ^ (a ^ 4)⌉₊ ≤ N := Nat.ceil_le.mpr
      (by simpa using Real.rpow_le_rpow_of_exponent_le hN1.le (pow_le_one₀ ha.le (by linarith) : a ^ 4 ≤ 1))
    dsimp [z, modelLevel]; omega
  have hm_z : modelNorm z ≤ K₀ * Real.log (N : ℝ) :=
    (modelNorm_mono hz_le).trans ((div_lt_iff₀ hlog_pos).mp hnorm).le
  have hg_pre_half : 2 * (∫ t in u..v, ‖fourierOn I g_pre t‖ ^ 2) ≤
      (1 / 2 : ℝ) * (N : ℝ) ^ (1 - ρ / 40) := by
    have hfac : 2 * (4 * (D : ℝ) * modelNorm z) ^ 2 ≤
        32 * K₀ ^ 2 * (Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (ρ / 50) := by
      have hmn_nn : 0 ≤ modelNorm z := (norm_positive z).le
      have hprod : (D : ℝ) * modelNorm z ≤ (N : ℝ) ^ (ρ / 100) * (K₀ * Real.log (N : ℝ)) :=
        mul_le_mul hD_le hm_z hmn_nn (by positivity)
      have hsq := pow_le_pow_left₀ (by positivity) hprod 2
      have hexp2 : ((N : ℝ) ^ (ρ / 100)) ^ 2 = (N : ℝ) ^ (ρ / 50) := by
        rw [← Real.rpow_mul_natCast hN_pos.le]; congr 1; push_cast; ring
      calc
        2 * (4 * (D : ℝ) * modelNorm z) ^ 2 = 32 * ((D : ℝ) * modelNorm z) ^ 2 := by ring
        _ ≤ 32 * ((N : ℝ) ^ (ρ / 100) * (K₀ * Real.log (N : ℝ))) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by norm_num)
        _ = 32 * K₀ ^ 2 * (Real.log (N : ℝ)) ^ 2 * ((N : ℝ) ^ (ρ / 100)) ^ 2 := by ring
        _ = _ := by rw [hexp2]
    have ho' : (Real.log (N : ℝ)) ^ 2 / (N : ℝ) ^ (ρ / 200) < 1 / (64 * K₀ ^ 2) := by
      simpa only [Function.comp_apply, Real.rpow_ofNat] using ho_pre
    have hp200 := Real.rpow_pos_of_pos hN_pos (ρ / 200)
    have h64_pos : 0 < 64 * K₀ ^ 2 := by positivity
    have hlog_le : 32 * K₀ ^ 2 * (Real.log (N : ℝ)) ^ 2 ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (ρ / 200) := by
      have h1 := (div_lt_iff₀ hp200).mp ho'
      have h2 := mul_lt_mul_of_pos_left h1 h64_pos
      have h3 : (64 * K₀ ^ 2) * (1 / (64 * K₀ ^ 2) * (N : ℝ) ^ (ρ / 200)) = (N : ℝ) ^ (ρ / 200) := by
        field_simp [h64_pos.ne']
      have h4 : (64 * K₀ ^ 2) * ((Real.log (N : ℝ)) ^ 2) =
          2 * (32 * K₀ ^ 2 * (Real.log (N : ℝ)) ^ 2) := by ring
      linarith [h2, h3, h4]
    calc
      2 * (∫ t in u..v, ‖fourierOn I g_pre t‖ ^ 2)
        ≤ 2 * ((4 * (D : ℝ) * modelNorm z) ^ 2 * (N : ℝ) ^ (1 - ρ / 20)) :=
            mul_le_mul_of_nonneg_left hg_pre_cell (by norm_num)
      _ = (2 * (4 * (D : ℝ) * modelNorm z) ^ 2) * (N : ℝ) ^ (1 - ρ / 20) := by ring
      _ ≤ (32 * K₀ ^ 2 * (Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (ρ / 50)) * (N : ℝ) ^ (1 - ρ / 20) :=
            mul_le_mul_of_nonneg_right hfac (by positivity)
      _ = (32 * K₀ ^ 2 * (Real.log (N : ℝ)) ^ 2) * ((N : ℝ) ^ (ρ / 50) * (N : ℝ) ^ (1 - ρ / 20)) := by ring
      _ ≤ ((1 / 2 : ℝ) * (N : ℝ) ^ (ρ / 200)) * ((N : ℝ) ^ (ρ / 50) * (N : ℝ) ^ (1 - ρ / 20)) :=
            mul_le_mul_of_nonneg_right hlog_le (by positivity)
      _ = (1 / 2 : ℝ) * (N : ℝ) ^ (1 - 5 * ρ / 200) := by
            rw [mul_assoc, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
            congr 2; ring
      _ = (1 / 2 : ℝ) * (N : ℝ) ^ (1 - ρ / 40) := by congr 2; ring
  cases tri
  · have hid : chenRawCramerDefect N a false pre = g_pre := rfl
    rw [hid]
    have hnn : 0 ≤ ∫ t in u..v, ‖fourierOn I g_pre t‖ ^ 2 :=
      intervalIntegral.integral_nonneg (μ := volume) huv fun t _ => sq_nonneg ‖fourierOn I g_pre t‖
    dsimp only [ρ] at hg_pre_half
    linarith [hg_pre_half, hnn]
  · have hid : chenRawCramerDefect N a true pre = fun n => g_pre (n + 2) := by
      funext n
      dsimp [chenRawCramerDefect, g_pre, E_sm, E₀, c_arg, modelArgument, preArgument, R, P, I, ρ]
      simp
    have hP_le : P ≤ N := Nat.ceil_le.mpr
      (by simpa using Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith : a ≤ 1))
    have hr2 : 2 ≤ R := hR_rat.1
    have hRN : R ≤ N := hR_rat.2.1
    obtain ⟨_, hE_smooth⟩ := horigN true pre
    let M_bdry := (1 + C_mod) * (N : ℝ) ^ (1 / 16 : ℝ)
    have hg_bdry : ∀ n ∈ Ioc (N / 2) (N + 2), ‖g_pre n‖ ≤ M_bdry := by
      intro n hnI
      let Y32 := (N : ℝ) ^ (1 / 32 : ℝ)
      obtain ⟨hlo, hup⟩ := mem_Ioc.mp hnI
      have hcn : 0 < c_arg n ∧ c_arg n ≤ 2 * N := by dsimp [c_arg]; omega
      have he₁ : C_mod * Real.exp (-1 / a) ≤ C_mod :=
        mul_le_of_le_one_right hC_mod.le (Real.exp_le_one_iff.mpr (by
          have := one_div_pos.mpr ha; linarith [show -1 / a = -(1 / a) by ring]))
      have he₂ := hspec_h R hr2 hRN n (by omega)
      have he_sm_le : ‖E_sm n‖ ≤ C_mod * Y32 :=
        (hE_smooth n).trans (mul_le_mul he₁ he₂.2 he₂.1 hC_mod.le)
      have hdiff := (norm_sub_le (rawModelDifference N a P true n) (E_sm n)).trans
        (add_le_add (hF_edge P hP_le true n hnI) he_sm_le)
      have hs_pre := hW_pre pre (c_arg n) hcn.1 hcn.2
      dsimp only [g_pre]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      apply (mul_le_mul hdiff hs_pre (abs_nonneg _) (by positivity)).trans_eq
      dsimp [M_bdry, Y32]
      rw [show (1 / 16 : ℝ) = 1 / 32 + 1 / 32 by norm_num, Real.rpow_add hN_pos]
      ring
    have hpt_shift : ∀ t : ℝ, ‖fourierOn I (chenRawCramerDefect N a true pre) t‖ ^ 2 ≤
        2 * ‖fourierOn I g_pre t‖ ^ 2 + 32 * M_bdry ^ 2 := by
      intro t
      rw [hid]
      have hsh := shift_two_fourier (by omega : N / 2 + 2 ≤ N) g_pre t
        (by dsimp [M_bdry]; positivity) hg_bdry
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hsh 2
      nlinarith [hsq, sq_nonneg (‖fourierOn I g_pre t‖ - 4 * M_bdry)]
    have hc1 : Continuous (fun t => ‖fourierOn I (chenRawCramerDefect N a true pre) t‖ ^ 2) :=
      ((fourierOn_continuous I (chenRawCramerDefect N a true pre)).norm).pow 2
    have hc2 : Continuous (fun t => 2 * ‖fourierOn I g_pre t‖ ^ 2) :=
      continuous_const.mul (((fourierOn_continuous I g_pre).norm).pow 2)
    have hbdry_int : 32 * M_bdry ^ 2 * (1 / (B : ℝ)) ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (1 - ρ / 40) := by
      have h1B : 1 / (B : ℝ) ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg hN_pos.le, one_div]
        exact inv_anti₀ (Real.rpow_pos_of_pos hN_pos _) hB_ge_root
      have hM2 : M_bdry ^ 2 = (1 + C_mod) ^ 2 * (N : ℝ) ^ (1 / 8 : ℝ) := by
        dsimp [M_bdry]
        rw [mul_pow, ← Real.rpow_mul_natCast hN_pos.le]
        congr 2; push_cast; ring
      calc
        32 * M_bdry ^ 2 * (1 / (B : ℝ))
          ≤ 32 * ((1 + C_mod) ^ 2 * (N : ℝ) ^ (1 / 8 : ℝ)) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [hM2]; gcongr
        _ = 32 * (1 + C_mod) ^ 2 * (N : ℝ) ^ (-(3 / 8 : ℝ)) := by
            rw [show 32 * ((1 + C_mod) ^ 2 * (N : ℝ) ^ (1 / 8 : ℝ)) * (N : ℝ) ^ (-(1 / 2 : ℝ)) =
              32 * (1 + C_mod) ^ 2 * ((N : ℝ) ^ (1 / 8 : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ))) by ring,
              ← Real.rpow_add hN_pos]
            congr 2; norm_num
        _ ≤ ((1 / 2 : ℝ) * (N : ℝ) ^ (1 - ρ / 40 + 3 / 8)) * (N : ℝ) ^ (-(3 / 8 : ℝ)) := by
            apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hN_pos.le _)
            linarith [hN_bdry]
        _ = (1 / 2 : ℝ) * (N : ℝ) ^ (1 - ρ / 40) := by
            rw [mul_assoc, ← Real.rpow_add hN_pos]; congr 2; ring
    calc
      (∫ t in u..v, ‖fourierOn I (chenRawCramerDefect N a true pre) t‖ ^ 2)
        ≤ ∫ t in u..v, (2 * ‖fourierOn I g_pre t‖ ^ 2 + 32 * M_bdry ^ 2) :=
          intervalIntegral.integral_mono_on huv
            (hc1.intervalIntegrable (μ := volume) u v)
            ((hc2.add continuous_const).intervalIntegrable (μ := volume) u v)
            (fun t _ => hpt_shift t)
      _ = 2 * (∫ t in u..v, ‖fourierOn I g_pre t‖ ^ 2) + 32 * M_bdry ^ 2 * (v - u) := by
          rw [intervalIntegral.integral_add (hc2.intervalIntegrable (μ := volume) u v)
                (continuous_const.intervalIntegrable (μ := volume) u v),
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
          ring
      _ = 2 * (∫ t in u..v, ‖fourierOn I g_pre t‖ ^ 2) + 32 * M_bdry ^ 2 * (1 / (B : ℝ)) := by
          rw [hv_eq]; ring
      _ ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (1 - ρ / 40) + (1 / 2 : ℝ) * (N : ℝ) ^ (1 - ρ / 40) :=
          add_le_add hg_pre_half hbdry_int
      _ = (N : ℝ) ^ (1 - ρ / 40) := by ring

/-- End-to-end deep-cell bridge stripping BOTH `paperPreSieve` AND `smoothedWeight` (`E₀`):
`RawModelDeepCellBound N a tri` directly implies the `N^(1 - a^3 / 40)` deep-cell `L²` bound
for `chenRawCramerDefect N a tri pre` outside `chenThickArcs (6 * D) Q A`. -/
theorem chen_cramer_deep_cells_of_raw_model :
    ∃ A_pre : ℝ, 0 < A_pre ∧ ∀ {a : ℝ}, 0 < a → a ≤ A_pre →
      ∀ᶠ N : ℕ in atTop, ∀ tri pre : Bool,
        RawModelDeepCellBound N a tri →
        let ρ := a ^ 3
        let D := ⌊Real.exp (betaDepth N a)⌋₊
        let Q := ⌈(N : ℝ) ^ (15 * ρ)⌉₊
        let A := ⌊(N : ℝ) ^ (1 / 2 - 25 * ρ)⌋₊
        let R₀ := ⌈(N : ℝ) ^ (ρ / 100)⌉₊
        let rad := (N : ℝ) ^ (-1 + ρ / 100)
        let W_thick := chenThickArcs (6 * D) Q A
        let B := chenRootBlock N
        let I := Ioc (N / 2) N
        ∀ j < B, (∫ t in ((j : ℝ) / B)..(((j : ℝ) + 1) / B),
          (W_thick ∪ chenNarrowArcs R₀ rad)ᶜ.indicator
            (fun x => ‖fourierOn I (chenRawCramerDefect N a tri pre) x‖ ^ 2) t) ≤
          (N : ℝ) ^ (1 - ρ / 40) := by
  obtain ⟨A_pre, hA_pre, hdeep⟩ := chen_cramer_deep_cells_of_unpresieved
  refine ⟨min A_pre (1 / 40200), lt_min hA_pre (by norm_num), ?_⟩
  intro a ha ha_top
  filter_upwards [hdeep ha (ha_top.trans (min_le_left _ _)),
    unpresieved_cramer_deep_of_raw_model ha (ha_top.trans (min_le_right _ _))]
    with N hdeepN hunpreN
  intro tri pre hraw
  exact hdeepN tri pre (hunpreN tri hraw)

end

end ChenMainSieve.DensityEstimates
