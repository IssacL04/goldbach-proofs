import Conjectures.Goldbach.ChenShortTargetPresieveCells
import Conjectures.Goldbach.ChenShortTargetMangoldtCells
import Batteries.Tactic.OpenPrivate

/-!
Unconditional deep-minor-arc cell `L²` bounds for `vonMangoldt`, `tripleLambda`, and
asymmetric bilinear convolutions, reducing both `tri = false` and `tri = true` branches
of `chenRawCramerDefect` to the single rough model `cramer P` (and its balanced
`(N^(1/2 - 2*a^3), N^(1/2 + 2*a^3)]` convolution core):

1. `fourierOn_real_cell_L2_le`: 1-periodic Parseval cell `L²` bound valid on any `[u, u + 1 / B]`.
2. `increasing_weight_cell_L2_le`: monotone Abel-summation cell `L²` bound via `combination_energy`.
3. `vonMangoldt_deep_cell_of_presieve_sep`: unconditional `(1 / 16) * N^(1 - a^3 / 20)` deep-cell
   `L²` bound for `vonMangoldt` on `Ioc (N / 2) N` under the `(Q, A)` presieve separation.
4. `bilinear_band_deep_cell_le`: unconditional `16 * N / g^38` deep-cell `L²` bound on any
   subinterval `Ioc x N` for restricted Dirichlet convolutions `convBand U_lo U_hi f h_fn`
   with `N^(2 * a^3) ≤ U_lo` and `U_hi ≤ N^(1/2 - 2 * a^3)`.
5. `tripleLambda_deep_cell_le`: unconditional `(1 / 16) * N^(1 - a^3 / 20)` deep-cell `L²` bound
   for `tripleLambda N a` on `Ioc (N / 2) N`!
6. `chen_cramer_deep_cells_of_cramer_only`: unifies both `tri = false` and `tri = true`
   deep-minor-arc bounds for `chenRawCramerDefect` under `CramerDeepCellBound N a` alone.
7. `rough_conv_split_balanced` & `asymmetric_rough_conv_deep_cell_le`: decomposes
   `roughMangle N P * roughTail P` (`cramer P`'s logarithmic convolution) into two unconditional
   `convBand` pieces plus the balanced `(N^(1/2 - 2*a^3), N^(1/2 + 2*a^3)]` core `balancedRoughConv`.
-/

namespace ChenMainSieve.DensityEstimates

open Filter Finset MeasureTheory
open scoped BigOperators
open Conjectures.Goldbach.AnalyticLargeSieve_aux (Ex Ex_add Ex_int norm_Ex)
open private betaDepth cramer cramer_bounds fourierOn large_pair_support largePair modelLevel
  model_level_bounds paperCutoff rawModelDifference rough_coeff_bounds rough_squares_count
  roughMangle roughSquares roughTail small_power_eventually triple_convolution_error
  triple_density_normalizer tripleDensity tripleLambda triplePenalty tripleSingleton
  from Conjectures.Goldbach.ChenCoprimeShiftProducts

noncomputable section

private lemma E_eq_Ex_raw (x : ℝ) : GoldbachBeaumontBilinear.E x = Ex x := by
  unfold GoldbachBeaumontBilinear.E Ex
  congr 1

private lemma fourierOn_sub_int (I : Finset ℕ) (f : ℕ → ℂ) (θ : ℝ) (k : ℤ) :
    fourierOn I f (θ - (k : ℝ)) = fourierOn I f θ := by
  unfold fourierOn
  refine sum_congr rfl fun n _ => ?_
  congr 1
  have hsplit : θ * (n : ℝ) = (θ - (k : ℝ)) * (n : ℝ) + ((k * (n : ℤ) : ℤ) : ℝ) := by
    push_cast; ring
  rw [hsplit, Ex_add, Ex_int, mul_one]

private lemma fourierOn_Ioc_eq_prefixPoly_sub {x N : ℕ} (hxN : x ≤ N) (c : ℕ → ℂ) (t : ℝ) :
    fourierOn (Ioc x N) c t =
      GoldbachBeaumontHigh.prefixPoly N c t - GoldbachBeaumontHigh.prefixPoly x c t := by
  have hdisj : Disjoint (range (x + 1)) (Ioc x N) := by
    refine Finset.disjoint_left.mpr fun n hn1 hn2 => ?_
    have h1 := mem_range.mp hn1
    have h2 := (mem_Ioc.mp hn2).1
    omega
  have hunion : range (x + 1) ∪ Ioc x N = range (N + 1) := by
    ext n
    simp only [mem_union, mem_range, mem_Ioc]
    omega
  unfold GoldbachBeaumontHigh.prefixPoly fourierOn
  rw [← hunion, sum_union hdisj, add_sub_cancel_left]
  refine sum_congr rfl fun n _ => ?_
  rw [E_eq_Ex_raw]

private lemma log2_nat_add_one_le_four_log {N : ℕ} (hN : 4 ≤ N) :
    ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ 4 * Real.log (N : ℝ) := by
  have hN_pos : 0 < N := by omega
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog2_lo : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [one_div, Real.log_inv] at h
    linarith
  have hpow_r : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) :=
    by exact_mod_cast (Nat.pow_log_le_self 2 hN_pos.ne')
  have hlog_pow := Real.log_le_log (by positivity) hpow_r
  rw [Real.log_pow] at hlog_pow
  have hk_le : (Nat.log 2 N : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have hnn : (0 : ℝ) ≤ Nat.log 2 N := Nat.cast_nonneg _
    nlinarith [hlog2_lo, hlog_pow]
  have h1_le : (1 : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
    have hl4 : Real.log 4 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) hN4
    rw [← h4, Real.log_pow] at hl4
    push_cast at hl4
    linarith [hlog2_lo, hl4]
  push_cast
  linarith [hk_le, h1_le]

/-- Global-to-local Parseval bound on any cell `[u, u + 1 / B]` (`1 ≤ B`) for a real-valued
sequence supported in `range (N + 1)`, using 1-periodicity of `fourierOn`. -/
theorem fourierOn_real_cell_L2_le {N B : ℕ} (hB : 1 ≤ B) {I : Finset ℕ}
    (hI : I ⊆ range (N + 1)) (h : ℕ → ℝ) (u : ℝ) :
    (∫ θ in u..(u + 1 / (B : ℝ)), ‖fourierOn I (fun n => (h n : ℂ)) θ‖ ^ 2) ≤
      2 * ∑ n ∈ I, (h n) ^ 2 := by
  let F : ℝ → ℝ := fun θ => ‖fourierOn I (fun n => (h n : ℂ)) θ‖ ^ 2
  have hF_cont : Continuous F := ((fourierOn_continuous I _).norm).pow 2
  have hF_per : ∀ (θ : ℝ) (m : ℤ), F (θ - (m : ℝ)) = F θ := fun θ m => by
    dsimp only [F]
    rw [fourierOn_sub_int]
  let k : ℤ := ⌊u⌋
  let α : ℝ := u - (k : ℝ)
  have hBr : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have h1B_pos : 0 ≤ 1 / (B : ℝ) := by positivity
  have h1B_le1 : 1 / (B : ℝ) ≤ 1 := (div_le_one (zero_lt_one.trans_le hBr)).mpr hBr
  have hα0 : 0 ≤ α := sub_nonneg.mpr (Int.floor_le u)
  have hα1 : α < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one u)
  have hchg : (∫ θ in u..(u + 1 / (B : ℝ)), F θ) = ∫ t in α..(α + 1 / (B : ℝ)), F t := by
    calc
      (∫ θ in u..(u + 1 / (B : ℝ)), F θ)
        = ∫ θ in u..(u + 1 / (B : ℝ)), F (θ - (k : ℝ)) :=
          intervalIntegral.integral_congr fun θ _ => (hF_per θ k).symm
      _ = ∫ t in (u - (k : ℝ))..(u + 1 / (B : ℝ) - (k : ℝ)), F t :=
          intervalIntegral.integral_comp_sub_right F (k : ℝ)
      _ = ∫ t in α..(α + 1 / (B : ℝ)), F t := by
          dsimp only [α]; rw [show u + 1 / (B : ℝ) - (k : ℝ) = u - (k : ℝ) + 1 / (B : ℝ) by ring]
  have hmono : (∫ t in α..(α + 1 / (B : ℝ)), F t) ≤ ∫ t in (0 : ℝ)..2, F t :=
    intervalIntegral.integral_mono_interval hα0 (by linarith) (by linarith)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (hF_cont.intervalIntegrable (μ := volume) 0 2)
  have hsplit02 : (∫ t in (0 : ℝ)..2, F t) =
      (∫ t in (0 : ℝ)..1, F t) + (∫ t in (1 : ℝ)..2, F t) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hF_cont.intervalIntegrable (μ := volume) 0 1)
      (hF_cont.intervalIntegrable (μ := volume) 1 2)).symm
  have h12 : (∫ t in (1 : ℝ)..2, F t) = ∫ t in (0 : ℝ)..1, F t := by
    calc
      (∫ t in (1 : ℝ)..2, F t)
        = ∫ t in (1 : ℝ)..2, F (t - ((1 : ℤ) : ℝ)) :=
          intervalIntegral.integral_congr fun t _ => (hF_per t 1).symm
      _ = ∫ s in ((1 : ℝ) - ((1 : ℤ) : ℝ))..((2 : ℝ) - ((1 : ℤ) : ℝ)), F s :=
          intervalIntegral.integral_comp_sub_right F ((1 : ℤ) : ℝ)
      _ = ∫ s in (0 : ℝ)..1, F s := by norm_num
  have h01 : (∫ t in (0 : ℝ)..1, F t) = ∑ n ∈ I, (h n) ^ 2 :=
    fourierOn_real_L2_eq hI h
  change (∫ θ in u..(u + 1 / (B : ℝ)), F θ) ≤ 2 * ∑ n ∈ I, (h n) ^ 2
  linarith [hchg, hmono, hsplit02, h12, h01]

/-- Cell `L²` Abel-summation bound for a nonnegative monotone-increasing weight `w` on `Ioc a y`. -/
theorem increasing_weight_cell_L2_le {a y : ℕ} (hay : a < y) (w : ℕ → ℝ) (g : ℕ → ℂ)
    (hw : ∀ n ∈ Set.Ioc a y, 0 ≤ w n) (hm : MonotoneOn w (Set.Ioc a y))
    {u v E : ℝ} (huv : u ≤ v)
    (hg : ∀ i, a ≤ i → i ≤ y → (∫ θ in u..v, ‖fourierOn (Ioc i y) g θ‖ ^ 2) ≤ E) :
    (∫ θ in u..v, ‖fourierOn (Ioc a y) (fun n => (w n : ℂ) * g n) θ‖ ^ 2) ≤
      (w y) ^ 2 * E := by
  classical
  let v_wt := fun n => if a < n then w n else 0
  let Δ := fun i => v_wt (i + 1) - v_wt i
  let S := Ico a y
  let I := Ioc a y
  have ht {n : ℕ} (hn : a < n) : ∑ i ∈ Ico a n, Δ i = w n := by
    rw [sum_Ico_eq_sub _ hn.le]
    dsimp only [Δ]
    rw [sum_range_sub, sum_range_sub]
    simp [v_wt, hn]
  have hp {i : ℕ} (hi : i ∈ S) : 0 ≤ Δ i := by
    obtain ⟨h₁, h₂⟩ := mem_Ico.mp hi
    have hinc : i + 1 ∈ Set.Ioc a y := ⟨by omega, by omega⟩
    dsimp [Δ, v_wt]
    rw [ite_eq_left hinc.1]
    split
    · rename_i hh; exact sub_nonneg.mpr (hm ⟨hh, h₂.le⟩ hinc (by omega))
    · simpa using hw _ hinc
  have htail {i : ℕ} (hi : i ∈ S) : I.filter (i < ·) = Ioc i y := by
    have := (mem_Ico.mp hi).1
    ext n; simp only [I, mem_filter, mem_Ioc]; omega
  have hstart {n : ℕ} (hn : n ∈ I) : S.filter (· < n) = Ico a n := by
    have := (mem_Ioc.mp hn).2
    ext i; simp only [S, mem_filter, mem_Ico]; omega
  have hid : ∀ θ : ℝ, fourierOn I (fun n => (w n : ℂ) * g n) θ =
      ∑ i ∈ S, (Δ i : ℂ) * fourierOn (Ioc i y) g θ := by
    intro θ
    unfold fourierOn
    calc
      (∑ n ∈ I, (w n : ℂ) * g n * Ex (θ * (n : ℝ)))
        = ∑ n ∈ I, ∑ i ∈ S, if i < n then (Δ i : ℂ) * (g n * Ex (θ * (n : ℝ))) else 0 := by
          refine sum_congr rfl fun n hn => ?_
          rw [← sum_filter, hstart hn, ← sum_mul, ← Complex.ofReal_sum,
              ht (mem_Ioc.mp hn).1, mul_assoc]
      _ = ∑ i ∈ S, (Δ i : ℂ) * ∑ n ∈ Ioc i y, g n * Ex (θ * (n : ℝ)) := by
          rw [sum_comm]
          refine sum_congr rfl fun i hi => ?_
          rw [← sum_filter, htail hi, mul_sum]
  have hcomb := combination_energy S (fun i => (Δ i : ℂ))
    (fun i θ => fourierOn (Ioc i y) g θ) u v E huv
    (fun i _ => fourierOn_continuous (Ioc i y) g)
    (fun i hi => hg i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2.le)
  have hsum_norm : (∑ i ∈ S, ‖(Δ i : ℂ)‖) = w y := by
    calc
      (∑ i ∈ S, ‖(Δ i : ℂ)‖) = ∑ i ∈ S, Δ i := by
        refine sum_congr rfl fun i hi => ?_
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp hi)]
      _ = w y := ht hay
  rw [intervalIntegral.integral_congr (fun θ _ => by rw [hid θ]), ← hsum_norm]
  exact hcomb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
/-- Unconditional `(1 / 16) * N^(1 - a^3 / 20)` deep-cell `L²` bound for `vonMangoldt`
on `Ioc (N / 2) N` under the `(Q, A)` presieve separation (`Q = ⌈N^(15 * a^3)⌉₊`,
`A = ⌊N^(1/2 - 25 * a^3)⌋₊`), proved by instantiating `vonMangoldt_power_deep_cell_le`
at `δ₀ = a^3 / 100`. -/
theorem vonMangoldt_deep_cell_of_presieve_sep {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 40200) :
    ∀ᶠ N : ℕ in atTop,
      let ρ := a ^ 3
      let Q := ⌈(N : ℝ) ^ (15 * ρ)⌉₊
      let A := ⌊(N : ℝ) ^ (1 / 2 - 25 * ρ)⌋₊
      let B := chenRootBlock N
      let I := Ioc (N / 2) N
      ∀ u : ℝ,
        (∀ θ ∈ Set.Icc u (u + 1 / (B : ℝ)), ∀ q ∈ Icc 1 Q, ∀ b : ℤ,
          1 / ((q : ℝ) * ((2 * A : ℕ) : ℝ)) < |θ - (b : ℝ) / (q : ℝ)|) →
        (∫ θ in u..(u + 1 / (B : ℝ)),
          ‖fourierOn I (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) θ‖ ^ 2) ≤
          (1 / 16 : ℝ) * (N : ℝ) ^ (1 - ρ / 20) := by
  let ρ := a ^ 3
  let δ₀ := ρ / 100
  have hρ : 0 < ρ := pow_pos ha 3
  have hρ_le : ρ ≤ 1 / 1000000 := (pow_le_pow_left₀ ha.le ha' 3).trans (by norm_num)
  have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; positivity
  have hδ₀_hi : 5000 * δ₀ ≤ 1 / 8 := by dsimp [δ₀]; linarith only [hρ_le]
  filter_upwards [
    Conjectures.Goldbach.ChenMangoldtCells.vonMangoldt_power_deep_cell_le hδ₀ hδ₀_hi,
    ((tendsto_rpow_atTop hδ₀).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 4,
    ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 16,
    ((tendsto_rpow_atTop (show 0 < 5 * ρ by positivity)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 16,
    ((tendsto_rpow_atTop (show 0 < 1 / 2 - 25 * ρ by linarith only [hρ_le])).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 4,
    ((tendsto_rpow_atTop (show 0 < ρ / 20 by positivity)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 65536,
    eventually_ge_atTop (16 : ℕ)]
    with N hvm hg4 hN12 hN5ρ hNA hN_fin hN
  dsimp only
  change (4 : ℝ) ≤ (N : ℝ) ^ δ₀ at hg4
  change (16 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) at hN12
  change (16 : ℝ) ≤ (N : ℝ) ^ (5 * ρ) at hN5ρ
  change (4 : ℝ) ≤ (N : ℝ) ^ (1 / 2 - 25 * ρ) at hNA
  change (65536 : ℝ) ≤ (N : ℝ) ^ (ρ / 20) at hN_fin
  obtain ⟨g, hg_def⟩ : ∃ x : ℕ, x = ⌊(N : ℝ) ^ δ₀⌋₊ := ⟨_, rfl⟩
  obtain ⟨Q_g, hQg_def⟩ : ∃ x : ℕ, x = g ^ 1000 := ⟨_, rfl⟩
  obtain ⟨H, hH_def⟩ : ∃ x : ℕ, x = Nat.sqrt N := ⟨_, rfl⟩
  obtain ⟨R_g, hRg_def⟩ : ∃ x : ℕ, x = H / g ^ 2000 := ⟨_, rfl⟩
  obtain ⟨Q, hQ_def⟩ : ∃ x : ℕ, x = ⌈(N : ℝ) ^ (15 * ρ)⌉₊ := ⟨_, rfl⟩
  obtain ⟨A, hA_def⟩ : ∃ x : ℕ, x = ⌊(N : ℝ) ^ (1 / 2 - 25 * ρ)⌋₊ := ⟨_, rfl⟩
  obtain ⟨B, hB_def⟩ : ∃ x : ℕ, x = chenRootBlock N := ⟨_, rfl⟩
  rw [← hQ_def, ← hA_def, ← hB_def]
  have hB_def' : B = ⌈(N : ℝ) ^ (1 / 2 : ℝ)⌉₊ := hB_def
  dsimp only at hvm
  rw [← hg_def, ← hQg_def, ← hH_def, ← hRg_def, ← hB_def'] at hvm
  intro u hcell
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hg_ge1 : 1 ≤ g := by
    rw [hg_def]
    exact (Nat.one_le_floor_iff _).mpr (by linarith only [hg4])
  have hg_pos : 0 < g := hg_ge1
  have hgr_pos : (0 : ℝ) < g := by exact_mod_cast hg_pos
  have hg_le : (g : ℝ) ≤ (N : ℝ) ^ δ₀ := by
    rw [hg_def]; exact Nat.floor_le (Real.rpow_nonneg hN_pos.le δ₀)
  have hg_lo : (1 / 2 : ℝ) * (N : ℝ) ^ δ₀ ≤ (g : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((N : ℝ) ^ δ₀)
    rw [← hg_def] at hlt
    linarith only [hlt, hg4]
  have hQg_le_Q : Q_g ≤ Q := by
    have hr : (Q_g : ℝ) ≤ (Q : ℝ) := by
      calc
        (Q_g : ℝ) = (g : ℝ) ^ 1000 := by rw [hQg_def]; push_cast; rfl
        _ ≤ ((N : ℝ) ^ δ₀) ^ 1000 := pow_le_pow_left₀ hgr_pos.le hg_le 1000
        _ = (N : ℝ) ^ (10 * ρ) := by
            rw [← Real.rpow_mul_natCast hN_pos.le]; congr 1; dsimp [δ₀]; ring
        _ ≤ (N : ℝ) ^ (15 * ρ) := Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith only [hρ])
        _ ≤ (Q : ℝ) := by rw [hQ_def]; exact Nat.le_ceil _
    exact_mod_cast hr
  have hA_ge1 : 1 ≤ A := by
    rw [hA_def]; exact (Nat.one_le_floor_iff _).mpr (by linarith only [hNA])
  have hA_le : (A : ℝ) ≤ (N : ℝ) ^ (1 / 2 - 25 * ρ) := by
    rw [hA_def]; exact Nat.floor_le (Real.rpow_nonneg hN_pos.le _)
  have hH_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) ≤ (H : ℝ) := by
    have hlt_r : (N : ℝ) < ((H : ℝ) + 1) ^ 2 := by
      rw [hH_def]; exact_mod_cast Nat.lt_succ_sqrt' N
    have hs := Real.sqrt_lt_sqrt hN_pos.le hlt_r
    rw [Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (H : ℝ) + 1)] at hs
    linarith only [hN12, hs]
  have hg2000_le : (g : ℝ) ^ 2000 ≤ (N : ℝ) ^ (20 * ρ) := by
    refine (pow_le_pow_left₀ hgr_pos.le hg_le 2000).trans_eq ?_
    rw [← Real.rpow_mul_natCast hN_pos.le]; congr 1; dsimp [δ₀]; ring
  have hRg_div_lt : (H : ℝ) < (g : ℝ) ^ 2000 * ((R_g : ℝ) + 1) := by
    have h := Nat.lt_mul_div_succ H (pow_pos hg_pos 2000)
    rw [← hRg_def] at h
    exact_mod_cast h
  have h2A_le_Rg : 2 * A ≤ R_g := by
    have hmul : (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (20 * ρ) * ((R_g : ℝ) + 1) :=
      hH_lo.trans (hRg_div_lt.le.trans (mul_le_mul_of_nonneg_right hg2000_le (by positivity)))
    have hsplit : (N : ℝ) ^ (1 / 2 : ℝ) =
        (N : ℝ) ^ (20 * ρ) * ((N : ℝ) ^ (5 * ρ) * (N : ℝ) ^ (1 / 2 - 25 * ρ)) := by
      rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; congr 1; ring
    rw [hsplit] at hmul
    have hp20 := Real.rpow_pos_of_pos hN_pos (20 * ρ)
    have hmul' : (N : ℝ) ^ (20 * ρ) * ((1 / 2 : ℝ) * ((N : ℝ) ^ (5 * ρ) * (N : ℝ) ^ (1 / 2 - 25 * ρ))) ≤
        (N : ℝ) ^ (20 * ρ) * ((R_g : ℝ) + 1) := by
      calc
        (N : ℝ) ^ (20 * ρ) * ((1 / 2 : ℝ) * ((N : ℝ) ^ (5 * ρ) * (N : ℝ) ^ (1 / 2 - 25 * ρ)))
          = (1 / 2 : ℝ) * ((N : ℝ) ^ (20 * ρ) * ((N : ℝ) ^ (5 * ρ) * (N : ℝ) ^ (1 / 2 - 25 * ρ))) := by ring
        _ ≤ (N : ℝ) ^ (20 * ρ) * ((R_g : ℝ) + 1) := hmul
    have hRg1_lo := le_of_mul_le_mul_left hmul' hp20
    have h8 : 8 * (N : ℝ) ^ (1 / 2 - 25 * ρ) ≤ (R_g : ℝ) + 1 := by
      have hm5 : 16 * (N : ℝ) ^ (1 / 2 - 25 * ρ) ≤ (N : ℝ) ^ (5 * ρ) * (N : ℝ) ^ (1 / 2 - 25 * ρ) :=
        mul_le_mul_of_nonneg_right hN5ρ (Real.rpow_nonneg hN_pos.le _)
      linarith only [hRg1_lo, hm5]
    have hr : ((2 * A : ℕ) : ℝ) ≤ (R_g : ℝ) := by
      push_cast
      linarith only [hA_le, hNA, h8]
    exact_mod_cast hr
  have hB_pos : 0 < B := by rw [hB_def']; exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hN_pos _)
  have hBr_pos : (0 : ℝ) < B := by exact_mod_cast hB_pos
  have hu_mem : u ∈ Set.Icc u (u + 1 / (B : ℝ)) := ⟨le_rfl, by linarith only [one_div_pos.mpr hBr_pos]⟩
  have hsep_u : ∀ q ∈ Icc 1 Q_g, ∀ b : ℤ, 1 / ((q : ℝ) * (R_g : ℝ)) < |u - (b : ℝ) / (q : ℝ)| := by
    intro q hq b
    obtain ⟨hq1, hq_hi⟩ := mem_Icc.mp hq
    have hq_Q : q ∈ Icc 1 Q := mem_Icc.mpr ⟨hq1, hq_hi.trans hQg_le_Q⟩
    have h1 := hcell u hu_mem q hq_Q b
    refine lt_of_le_of_lt ?_ h1
    have hqr_pos : (0 : ℝ) < q := by exact_mod_cast hq1
    have h2Ar_pos : (0 : ℝ) < (2 * A : ℕ) := by exact_mod_cast (by omega : 0 < 2 * A)
    have hle_prod : (q : ℝ) * ((2 * A : ℕ) : ℝ) ≤ (q : ℝ) * (R_g : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast h2A_le_Rg) hqr_pos.le
    exact one_div_le_one_div_of_le (mul_pos hqr_pos h2Ar_pos) hle_prod
  have hbound_u := hvm u hsep_u
  change (∫ θ in u..(u + 1 / (B : ℝ)),
    ‖∑ n ∈ Ioc (N / 2) N, (ArithmeticFunction.vonMangoldt n : ℂ) * Ex (θ * (n : ℝ))‖ ^ 2) ≤
    (1 / 16 : ℝ) * (N : ℝ) ^ (1 - ρ / 20)
  refine hbound_u.trans ?_
  have hg10_lo : (1 / 1024 : ℝ) * (N : ℝ) ^ (ρ / 10) ≤ (g : ℝ) ^ 10 := by
    have hp10 := pow_le_pow_left₀ (by positivity) hg_lo 10
    refine le_trans ?_ hp10
    rw [mul_pow, ← Real.rpow_mul_natCast hN_pos.le]
    have h1024 : ((1 / 2 : ℝ) ^ 10) = 1 / 1024 := by norm_num
    rw [h1024]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply le_of_eq; congr 1; dsimp [δ₀]; ring
  have hg10_pos : (0 : ℝ) < (g : ℝ) ^ 10 := pow_pos hgr_pos 10
  rw [div_le_iff₀ hg10_pos]
  calc
    4 * (N : ℝ) = (1 / 16 : ℝ) * (65536 * (N : ℝ)) * (1 / 1024 : ℝ) := by ring
    _ = (1 / 16 : ℝ) * (65536 * ((N : ℝ) ^ (1 - ρ / 10) * (N : ℝ) ^ (ρ / 10))) * (1 / 1024 : ℝ) := by
        rw [← Real.rpow_add hN_pos, sub_add_cancel, Real.rpow_one]
    _ ≤ (1 / 16 : ℝ) * ((N : ℝ) ^ (ρ / 20) * ((N : ℝ) ^ (1 - ρ / 10) * (N : ℝ) ^ (ρ / 10))) * (1 / 1024 : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (by norm_num)
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_right hN_fin (by positivity)
    _ = (1 / 16 : ℝ) * ((N : ℝ) ^ (ρ / 20) * (N : ℝ) ^ (1 - ρ / 10)) * ((1 / 1024 : ℝ) * (N : ℝ) ^ (ρ / 10)) := by ring
    _ = (1 / 16 : ℝ) * (N : ℝ) ^ (1 - ρ / 20) * ((1 / 1024 : ℝ) * (N : ℝ) ^ (ρ / 10)) := by
        congr 2; rw [← Real.rpow_add hN_pos]; congr 1; ring
    _ ≤ (1 / 16 : ℝ) * (N : ℝ) ^ (1 - ρ / 20) * (g : ℝ) ^ 10 :=
        mul_le_mul_of_nonneg_left hg10_lo (by positivity)

/-- Band-restricted Dirichlet convolution `∑_{d * k = n, U_lo ≤ d ≤ U_hi} f(d) * h_fn(k)`. -/
def convBand (U_lo U_hi : ℕ) (f h_fn : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ n.divisorsAntidiagonal, if U_lo ≤ p.1 ∧ p.1 ≤ U_hi then f p.1 * h_fn p.2 else 0

private lemma convBand_eq_sum_bilinear {N U_lo U_hi : ℕ} (hU_lo : 1 ≤ U_lo) (_hU : U_lo ≤ U_hi)
    (f h_fn : ℕ → ℝ) {n : ℕ} (hnN : n ≤ N) :
    (convBand U_lo U_hi f h_fn n : ℂ) =
      ∑ r ∈ Icc (Nat.log 2 U_lo) (Nat.log 2 U_hi),
        GoldbachBeaumontBilinear.bilinearCoefficient
          (Ico (2 ^ r) (2 ^ r + 2 ^ r)) (Icc 1 (N / 2 ^ r))
          (fun m => if U_lo ≤ m ∧ m ≤ U_hi then (f m : ℂ) else 0)
          (fun k => (h_fn k : ℂ)) n := by
  classical
  let c_fn : ℕ → ℂ := fun m => if U_lo ≤ m ∧ m ≤ U_hi then (f m : ℂ) else 0
  let b_fn : ℕ → ℂ := fun k => (h_fn k : ℂ)
  let S_r := Icc (Nat.log 2 U_lo) (Nat.log 2 U_hi)
  by_cases hn0 : n = 0
  · subst hn0
    have hlhs : convBand U_lo U_hi f h_fn 0 = 0 := by simp [convBand]
    rw [hlhs, Complex.ofReal_zero]
    symm
    apply sum_eq_zero; intro r _
    unfold GoldbachBeaumontBilinear.bilinearCoefficient
    apply sum_eq_zero; intro m hm
    apply sum_eq_zero; intro k hk
    have hm1 : 1 ≤ m := (Nat.one_le_pow r 2 (by decide)).trans (mem_Ico.mp hm).1
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    have hmk : m * k ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    simp [hmk]
  have hbil_slice : ∀ r : ℕ,
      GoldbachBeaumontBilinear.bilinearCoefficient
        (Ico (2 ^ r) (2 ^ r + 2 ^ r)) (Icc 1 (N / 2 ^ r)) c_fn b_fn n =
      ∑ p ∈ n.divisorsAntidiagonal,
        if p.1 ∈ Ico (2 ^ r) (2 ^ r + 2 ^ r) then c_fn p.1 * b_fn p.2 else 0 := by
    intro r
    let M := 2 ^ r
    have hM_pos : 0 < M := pow_pos (by decide) r
    have hrhs_div : (∑ p ∈ n.divisorsAntidiagonal,
        if p.1 ∈ Ico M (M + M) then c_fn p.1 * b_fn p.2 else 0) =
        ∑ m ∈ n.divisors, if m ∈ Ico M (M + M) then c_fn m * b_fn (n / m) else 0 :=
      Nat.sum_divisorsAntidiagonal (fun m k => if m ∈ Ico M (M + M) then c_fn m * b_fn k else 0)
    rw [hrhs_div]
    unfold GoldbachBeaumontBilinear.bilinearCoefficient
    calc
      (∑ m ∈ Ico M (M + M), ∑ k ∈ Icc 1 (N / M), if m * k = n then c_fn m * b_fn k else 0)
        = ∑ m ∈ Ico M (M + M), if m ∣ n then c_fn m * b_fn (n / m) else 0 := by
          refine sum_congr rfl fun m hm => ?_
          have hm_ge : M ≤ m := (mem_Ico.mp hm).1
          have hm_pos : 0 < m := hM_pos.trans_le hm_ge
          by_cases hdvd : m ∣ n
          · rw [ite_eq_left hdvd]
            have hmk0 : m * (n / m) = n := Nat.mul_div_cancel' hdvd
            have hk0_pos : 1 ≤ n / m := by
              rcases Nat.eq_zero_or_pos (n / m) with hz | hp
              · rw [hz, mul_zero] at hmk0; exact absurd hmk0.symm hn0
              · exact hp
            have hk0_hi : n / m ≤ N / M := by
              apply (Nat.le_div_iff_mul_le hM_pos).mpr
              calc
                n / m * M = M * (n / m) := mul_comm _ _
                _ ≤ m * (n / m) := Nat.mul_le_mul_right _ hm_ge
                _ = n := hmk0
                _ ≤ N := hnN
            have hk0_mem : n / m ∈ Icc 1 (N / M) := mem_Icc.mpr ⟨hk0_pos, hk0_hi⟩
            rw [sum_eq_single (n / m)]
            · rw [ite_eq_left hmk0]
            · intro k _ hk_ne
              have hne : m * k ≠ n := fun he => hk_ne (Nat.eq_of_mul_eq_mul_left hm_pos (he.trans hmk0.symm))
              simp [hne]
            · intro hnot; exact absurd hk0_mem hnot
          · rw [ite_eq_right hdvd]
            apply sum_eq_zero; intro k _
            have hne : m * k ≠ n := fun he => hdvd ⟨k, he.symm⟩
            simp [hne]
      _ = ∑ m ∈ (Ico M (M + M)).filter (· ∣ n), c_fn m * b_fn (n / m) := (sum_filter ..).symm
      _ = ∑ m ∈ n.divisors.filter (· ∈ Ico M (M + M)), c_fn m * b_fn (n / m) := by
          refine sum_congr ?_ fun _ _ => rfl
          ext m
          simp only [mem_filter, Nat.mem_divisors]
          exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h2, hn0⟩, h1⟩, fun ⟨⟨h2, _⟩, h1⟩ => ⟨h1, h2⟩⟩
      _ = ∑ m ∈ n.divisors, if m ∈ Ico M (M + M) then c_fn m * b_fn (n / m) else 0 := sum_filter ..
  change (convBand U_lo U_hi f h_fn n : ℂ) =
    ∑ r ∈ S_r, GoldbachBeaumontBilinear.bilinearCoefficient
      (Ico (2 ^ r) (2 ^ r + 2 ^ r)) (Icc 1 (N / 2 ^ r)) c_fn b_fn n
  simp_rw [hbil_slice]
  rw [sum_comm]
  unfold convBand
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun p hp => ?_
  by_cases hband : U_lo ≤ p.1 ∧ p.1 ≤ U_hi
  · rw [ite_eq_left hband, Complex.ofReal_mul]
    have hp1_pos : 0 < p.1 := hU_lo.trans hband.1
    let r₀ := Nat.log 2 p.1
    have hr₀_mem : r₀ ∈ S_r :=
      mem_Icc.mpr ⟨Nat.log_mono_right hband.1, Nat.log_mono_right hband.2⟩
    have hp1_in : p.1 ∈ Ico (2 ^ r₀) (2 ^ r₀ + 2 ^ r₀) := by
      refine mem_Ico.mpr ⟨Nat.pow_log_le_self 2 hp1_pos.ne', ?_⟩
      have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) p.1
      rw [Nat.succ_eq_add_one, pow_add, pow_one, mul_two] at hlt
      exact hlt
    rw [sum_eq_single r₀]
    · rw [ite_eq_left hp1_in]
      dsimp [c_fn, b_fn]
      rw [ite_eq_left hband]
    · intro r _ hr_ne
      have hnot : p.1 ∉ Ico (2 ^ r) (2 ^ r + 2 ^ r) := by
        intro hin
        obtain ⟨hlo_r, hhi_r⟩ := mem_Ico.mp hin
        obtain ⟨hlo_0, hhi_0⟩ := mem_Ico.mp hp1_in
        rcases lt_trichotomy r r₀ with hlt | rfl | hgt
        · have hle_pow : 2 ^ (r + 1) ≤ 2 ^ r₀ := Nat.pow_le_pow_right (by decide) hlt
          rw [pow_add, pow_one, mul_two] at hle_pow
          omega
        · exact hr_ne rfl
        · have hle_pow : 2 ^ (r₀ + 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hgt
          rw [pow_add, pow_one, mul_two] at hle_pow
          omega
      simp [hnot]
    · intro hnot; exact absurd hr₀_mem hnot
  · rw [ite_eq_right hband, Complex.ofReal_zero]
    symm
    apply sum_eq_zero; intro r _
    dsimp [c_fn]
    rw [ite_eq_right hband, zero_mul, ite_self]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
/-- Unconditional Type II deep-cell `L²` bound on any subinterval `Ioc x N` (`x ≤ N`) for
restricted Dirichlet convolutions `convBand U_lo U_hi f h_fn` with `N^(2 * a^3) ≤ U_lo` and
`U_hi ≤ N^(1/2 - 2 * a^3)`. -/
theorem bilinear_band_deep_cell_le {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 40200) :
    ∀ᶠ N : ℕ in atTop,
      let ρ := a ^ 3
      let g := ⌊(N : ℝ) ^ (ρ / 100)⌋₊
      let Q := ⌈(N : ℝ) ^ (15 * ρ)⌉₊
      let A := ⌊(N : ℝ) ^ (1 / 2 - 25 * ρ)⌋₊
      let B := chenRootBlock N
      ∀ (U_lo U_hi : ℕ),
        (N : ℝ) ^ (2 * ρ) ≤ (U_lo : ℝ) →
        (U_hi : ℝ) ≤ (N : ℝ) ^ (1 / 2 - 2 * ρ) →
        ∀ (f h_fn : ℕ → ℝ),
          (∀ m, |f m| ≤ 1) →
          (∀ k, |h_fn k| ≤ 1) →
          ∀ x ≤ N, ∀ u : ℝ,
            (∀ θ ∈ Set.Icc u (u + 1 / (B : ℝ)), ∀ q ∈ Icc 1 Q, ∀ b : ℤ,
              1 / ((q : ℝ) * ((2 * A : ℕ) : ℝ)) < |θ - (b : ℝ) / (q : ℝ)|) →
            (∫ θ in u..(u + 1 / (B : ℝ)),
              ‖fourierOn (Ioc x N) (fun n => (convBand U_lo U_hi f h_fn n : ℂ)) θ‖ ^ 2) ≤
              16 * (N : ℝ) / (g : ℝ) ^ 38 := by
  let ρ := a ^ 3
  let δ₀ := ρ / 100
  have hρ : 0 < ρ := pow_pos ha 3
  have hρ_le : ρ ≤ 1 / 1000000 := (pow_le_pow_left₀ ha.le ha' 3).trans (by norm_num)
  have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; positivity
  have ho_log := ((isLittleO_log_rpow_rpow_atTop 1 hδ₀).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))
  filter_upwards [ho_log,
    ((tendsto_rpow_atTop hδ₀).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (max 1000000 (16 * (1 + Real.log 64))),
    ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 256,
    ((tendsto_rpow_atTop (show 0 < 5 * ρ by positivity)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 16,
    ((tendsto_rpow_atTop (show 0 < 1 / 2 - 25 * ρ by linarith only [hρ_le])).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 4,
    eventually_ge_atTop (64 : ℕ)]
    with N ho_logN hg_big hN12 hN5ρ hNA hN
  dsimp only
  change (max 1000000 (16 * (1 + Real.log 64)) : ℝ) ≤ (N : ℝ) ^ δ₀ at hg_big
  change (256 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) at hN12
  change (16 : ℝ) ≤ (N : ℝ) ^ (5 * ρ) at hN5ρ
  change (4 : ℝ) ≤ (N : ℝ) ^ (1 / 2 - 25 * ρ) at hNA
  obtain ⟨g, hg_def⟩ : ∃ y : ℕ, y = ⌊(N : ℝ) ^ δ₀⌋₊ := ⟨_, rfl⟩
  obtain ⟨Q_g, hQg_def⟩ : ∃ y : ℕ, y = g ^ 1000 := ⟨_, rfl⟩
  obtain ⟨H, hH_def⟩ : ∃ y : ℕ, y = Nat.sqrt N := ⟨_, rfl⟩
  obtain ⟨R_g, hRg_def⟩ : ∃ y : ℕ, y = H / g ^ 2000 := ⟨_, rfl⟩
  obtain ⟨h_phys, hh_def⟩ : ∃ y : ℕ, y = H / 24 := ⟨_, rfl⟩
  obtain ⟨Q, hQ_def⟩ : ∃ y : ℕ, y = ⌈(N : ℝ) ^ (15 * ρ)⌉₊ := ⟨_, rfl⟩
  obtain ⟨A, hA_def⟩ : ∃ y : ℕ, y = ⌊(N : ℝ) ^ (1 / 2 - 25 * ρ)⌋₊ := ⟨_, rfl⟩
  obtain ⟨B, hB_def⟩ : ∃ y : ℕ, y = chenRootBlock N := ⟨_, rfl⟩
  rw [← hg_def, ← hQ_def, ← hA_def, ← hB_def]
  intro U_lo U_hi hUlo_r hUhi_r f h_fn hf_le1 hh_le1 x hxN u hcell
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hg_1M_r : (1000000 : ℝ) ≤ (N : ℝ) ^ δ₀ := (le_max_left _ _).trans hg_big
  have hg_log64_r : 16 * (1 + Real.log 64) ≤ (N : ℝ) ^ δ₀ := (le_max_right _ _).trans hg_big
  have hg_ge : 1000000 ≤ g := by
    rw [hg_def]; exact (Nat.le_floor_iff (Real.rpow_nonneg hN_pos.le δ₀)).mpr hg_1M_r
  have hg1 : 1 ≤ g := (by norm_num : 1 ≤ 1000000).trans hg_ge
  have hg_pos : 0 < g := hg1
  have hgr_pos : (0 : ℝ) < g := by exact_mod_cast hg_pos
  have hg_le : (g : ℝ) ≤ (N : ℝ) ^ δ₀ := by
    rw [hg_def]; exact Nat.floor_le (Real.rpow_nonneg hN_pos.le δ₀)
  have hg_lo : (1 / 2 : ℝ) * (N : ℝ) ^ δ₀ ≤ (g : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((N : ℝ) ^ δ₀)
    rw [← hg_def] at hlt
    linarith only [hlt, hg_1M_r]
  by_cases hU_ord : U_lo ≤ U_hi
  · have hNρ_ge : (1000000 : ℝ) ≤ (N : ℝ) ^ ρ :=
      hg_1M_r.trans (Real.rpow_le_rpow_of_exponent_le hN1.le (by dsimp [δ₀]; linarith only [hρ]))
    have hUlo_ge1 : 1 ≤ U_lo := by
      have h1 : (1 : ℝ) ≤ (U_lo : ℝ) :=
        (Real.one_le_rpow hN1.le (by positivity)).trans hUlo_r
      exact_mod_cast h1
    have hUhi_ne0 : U_hi ≠ 0 := by omega
    have hUhi_le_N : U_hi ≤ N := by
      have hr : (U_hi : ℝ) ≤ (N : ℝ) :=
        hUhi_r.trans ((Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith only [hρ])).trans_eq (Real.rpow_one _))
      exact_mod_cast hr
    -- Logarithmic bounds controlled by `g`
    have ho' : Real.log (N : ℝ) / (N : ℝ) ^ δ₀ < 1 / 16 := by
      simpa only [Function.comp_apply, Real.rpow_one] using ho_logN
    have hlogN_le : Real.log (N : ℝ) ≤ (1 / 16 : ℝ) * (N : ℝ) ^ δ₀ := by
      have h := (div_lt_iff₀ (Real.rpow_pos_of_pos hN_pos δ₀)).mp ho'
      linarith only [h]
    have hlog64N : 1 + Real.log (64 * (N : ℝ)) ≤ (g : ℝ) := by
      have hl_split : Real.log (64 * (N : ℝ)) = Real.log 64 + Real.log (N : ℝ) :=
        Real.log_mul (by norm_num) hN_pos.ne'
      linarith only [hl_split, hlogN_le, hg_log64_r, hg_lo]
    have hlog2_count : ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ 2 * (g : ℝ) := by
      have hl2 := log2_nat_add_one_le_four_log (by omega : 4 ≤ N)
      linarith only [hl2, hlogN_le, hg_lo]
    -- Window scales `H`, `B`, `h_phys`, `Q_g`, `R_g`
    have hH1 : 1 ≤ H := by rw [hH_def]; exact Nat.le_sqrt'.mpr (by omega)
    have hHr_pos : (0 : ℝ) < H := by exact_mod_cast hH1
    have hH_le_N : H ≤ N := by rw [hH_def]; exact Nat.sqrt_le_self N
    have hH_lo_root : (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) ≤ (H : ℝ) := by
      have hlt_r : (N : ℝ) < ((H : ℝ) + 1) ^ 2 := by
        rw [hH_def]; exact_mod_cast Nat.lt_succ_sqrt' N
      have hs := Real.sqrt_lt_sqrt hN_pos.le hlt_r
      rw [Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (H : ℝ) + 1)] at hs
      linarith only [hN12, hs]
    have hH_le_B : (H : ℝ) ≤ (B : ℝ) := by
      have hsq : (H : ℝ) ^ 2 ≤ (N : ℝ) := by rw [hH_def]; exact_mod_cast Nat.sqrt_le' N
      have h1 : (H : ℝ) ≤ Real.sqrt (N : ℝ) := by
        rw [← Real.sqrt_sq hHr_pos.le]; exact Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_eq_rpow] at h1
      rw [hB_def]; exact h1.trans (Nat.le_ceil _)
    have hB_pos : 0 < B := by
      rw [hB_def]; exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hN_pos _)
    have hBr_pos : (0 : ℝ) < B := by exact_mod_cast hB_pos
    have h1B_le_1H : 1 / (B : ℝ) ≤ 1 / (H : ℝ) :=
      one_div_le_one_div_of_le hHr_pos hH_le_B
    have hH_ge24 : 24 ≤ H := by
      have h1 : (128 : ℝ) ≤ (H : ℝ) := by linarith only [hH_lo_root, hN12]
      exact_mod_cast (show (24 : ℝ) ≤ (H : ℝ) by linarith only [h1])
    have hh_pos : 0 < h_phys := by rw [hh_def]; exact Nat.div_pos hH_ge24 (by decide)
    have hh_lo : (1 / 64 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) ≤ (h_phys : ℝ) := by
      have hh_div : (H : ℝ) < 24 * ((h_phys : ℝ) + 1) := by
        have h := Nat.lt_mul_div_succ H (by decide : 0 < 24)
        rw [← hh_def] at h
        exact_mod_cast h
      linarith only [hH_lo_root, hh_div, hN12]
    have hwidth : 6 * (h_phys : ℝ) * (1 / (H : ℝ)) ≤ 1 := by
      have h24 : 24 * (h_phys : ℝ) ≤ (H : ℝ) := by
        rw [hh_def]; exact_mod_cast Nat.mul_div_le H 24
      rw [mul_one_div, div_le_one hHr_pos]
      have hh_nn : (0 : ℝ) ≤ h_phys := Nat.cast_nonneg _
      linarith only [h24, hh_nn]
    have hg100_le : (g : ℝ) ^ 100 ≤ (N : ℝ) ^ ρ := by
      refine (pow_le_pow_left₀ hgr_pos.le hg_le 100).trans_eq ?_
      rw [← Real.rpow_mul_natCast hN_pos.le]; congr 1; dsimp [δ₀]; ring
    have hg2000_le : (g : ℝ) ^ 2000 ≤ (N : ℝ) ^ (20 * ρ) := by
      refine (pow_le_pow_left₀ hgr_pos.le hg_le 2000).trans_eq ?_
      rw [← Real.rpow_mul_natCast hN_pos.le]; congr 1; dsimp [δ₀]; ring
    have hQg_le_Q : Q_g ≤ Q := by
      have hr : (Q_g : ℝ) ≤ (Q : ℝ) := by
        calc
          (Q_g : ℝ) = (g : ℝ) ^ 1000 := by rw [hQg_def]; push_cast; rfl
          _ ≤ ((N : ℝ) ^ δ₀) ^ 1000 := pow_le_pow_left₀ hgr_pos.le hg_le 1000
          _ = (N : ℝ) ^ (10 * ρ) := by
              rw [← Real.rpow_mul_natCast hN_pos.le]; congr 1; dsimp [δ₀]; ring
          _ ≤ (N : ℝ) ^ (15 * ρ) := Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith only [hρ])
          _ ≤ (Q : ℝ) := by rw [hQ_def]; exact Nat.le_ceil _
      exact_mod_cast hr
    have hA_ge1 : 1 ≤ A := by
      rw [hA_def]; exact (Nat.one_le_floor_iff _).mpr (by linarith only [hNA])
    have hA_le : (A : ℝ) ≤ (N : ℝ) ^ (1 / 2 - 25 * ρ) := by
      rw [hA_def]; exact Nat.floor_le (Real.rpow_nonneg hN_pos.le _)
    have hRg_div_lt : (H : ℝ) < (g : ℝ) ^ 2000 * ((R_g : ℝ) + 1) := by
      have h := Nat.lt_mul_div_succ H (pow_pos hg_pos 2000)
      rw [← hRg_def] at h
      exact_mod_cast h
    have h2A_le_Rg : 2 * A ≤ R_g := by
      have hmul : (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (20 * ρ) * ((R_g : ℝ) + 1) :=
        hH_lo_root.trans (hRg_div_lt.le.trans (mul_le_mul_of_nonneg_right hg2000_le (by positivity)))
      have hsplit : (N : ℝ) ^ (1 / 2 : ℝ) =
          (N : ℝ) ^ (20 * ρ) * ((N : ℝ) ^ (5 * ρ) * (N : ℝ) ^ (1 / 2 - 25 * ρ)) := by
        rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; congr 1; ring
      rw [hsplit] at hmul
      have hp20 := Real.rpow_pos_of_pos hN_pos (20 * ρ)
      have hmul' : (N : ℝ) ^ (20 * ρ) * ((1 / 2 : ℝ) * ((N : ℝ) ^ (5 * ρ) * (N : ℝ) ^ (1 / 2 - 25 * ρ))) ≤
          (N : ℝ) ^ (20 * ρ) * ((R_g : ℝ) + 1) := by
        calc
          (N : ℝ) ^ (20 * ρ) * ((1 / 2 : ℝ) * ((N : ℝ) ^ (5 * ρ) * (N : ℝ) ^ (1 / 2 - 25 * ρ)))
            = (1 / 2 : ℝ) * ((N : ℝ) ^ (20 * ρ) * ((N : ℝ) ^ (5 * ρ) * (N : ℝ) ^ (1 / 2 - 25 * ρ))) := by ring
          _ ≤ (N : ℝ) ^ (20 * ρ) * ((R_g : ℝ) + 1) := hmul
      have hRg1_lo := le_of_mul_le_mul_left hmul' hp20
      have hm5 : 16 * (N : ℝ) ^ (1 / 2 - 25 * ρ) ≤ (N : ℝ) ^ (5 * ρ) * (N : ℝ) ^ (1 / 2 - 25 * ρ) :=
        mul_le_mul_of_nonneg_right hN5ρ (Real.rpow_nonneg hN_pos.le _)
      have hr : ((2 * A : ℕ) : ℝ) ≤ (R_g : ℝ) := by
        push_cast
        linarith only [hA_le, hNA, hRg1_lo, hm5]
      exact_mod_cast hr
    have hRg_pos : 0 < R_g := (by omega : 0 < 2 * A).trans_le h2A_le_Rg
    have hRg_le_N : R_g ≤ N :=
      (show R_g ≤ H by rw [hRg_def]; exact Nat.div_le_self H (g ^ 2000)).trans hH_le_N
    have hRg_g100_le_h : (R_g : ℝ) * (g : ℝ) ^ 100 ≤ (h_phys : ℝ) := by
      have hpow24 : 24 * g ^ 100 ≤ g ^ 2000 := by
        calc
          24 * g ^ 100 ≤ g * g ^ 100 := Nat.mul_le_mul_right _ ((by omega : 24 ≤ 1000000).trans hg_ge)
          _ = g ^ 101 := (pow_succ' g 100).symm
          _ ≤ g ^ 2000 := pow_le_pow_right₀ hg1 (by omega : 101 ≤ 2000)
      have hprod_nat : R_g * g ^ 100 ≤ h_phys := by
        rw [hh_def]
        apply (Nat.le_div_iff_mul_le (by decide : 0 < 24)).mpr
        calc
          R_g * g ^ 100 * 24 = (24 * g ^ 100) * R_g := by ring
          _ ≤ g ^ 2000 * R_g := Nat.mul_le_mul_right R_g hpow24
          _ ≤ H := by rw [hRg_def]; exact Nat.mul_div_le H (g ^ 2000)
      exact_mod_cast hprod_nat
    -- Dirichlet approximation at `α = u - ⌊u⌋`
    let k_int : ℤ := ⌊u⌋
    let α : ℝ := u - (k_int : ℝ)
    have hα_mem : α ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le u), (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one u)).le⟩
    obtain ⟨q, a_num, hq_pos, hq_le_R, _, hcop, happ⟩ :=
      GoldbachBeaumontHigh.endpoint_approximant R_g hRg_pos α hα_mem
    have hQq : Q_g < q := by
      by_contra hq_le
      have hq_in : q ∈ Icc 1 Q :=
        mem_Icc.mpr ⟨hq_pos, (Nat.le_of_not_lt hq_le).trans hQg_le_Q⟩
      have hu_mem : u ∈ Set.Icc u (u + 1 / (B : ℝ)) := ⟨le_rfl, by linarith only [one_div_pos.mpr hBr_pos]⟩
      have h1 := hcell u hu_mem q hq_in ((a_num : ℤ) + k_int * (q : ℤ))
      have hqr_pos : (0 : ℝ) < q := by exact_mod_cast hq_pos
      have h2Ar_pos : (0 : ℝ) < (2 * A : ℕ) := by exact_mod_cast (by omega : 0 < 2 * A)
      have heq_dist : |u - (((a_num : ℤ) + k_int * (q : ℤ) : ℤ) : ℝ) / (q : ℝ)| =
          |α - (a_num : ℝ) / (q : ℝ)| := by
        congr 1; dsimp [α]; push_cast; field_simp [hqr_pos.ne']; ring
      rw [heq_dist] at h1
      have hle_app : |α - (a_num : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * ((2 * A : ℕ) : ℝ)) :=
        happ.trans (one_div_le_one_div_of_le (mul_pos hqr_pos h2Ar_pos)
          (mul_le_mul_of_nonneg_left (by exact_mod_cast h2A_le_Rg) hqr_pos.le))
      linarith only [h1, hle_app]
    have hcop_int : IsCoprime (a_num : ℤ) (q : ℤ) := hcop.isCoprime
    have hqr_pos : (0 : ℝ) < q := by exact_mod_cast hq_pos
    have happ_sq : |α - ((a_num : ℤ) : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 := by
      rw [Int.cast_natCast]
      refine happ.trans (one_div_le_one_div_of_le (by positivity) ?_)
      have hqR : (q : ℝ) ≤ (R_g : ℝ) := by exact_mod_cast hq_le_R
      calc
        (q : ℝ) ^ 2 = (q : ℝ) * (q : ℝ) := sq (q : ℝ)
        _ ≤ (q : ℝ) * (R_g : ℝ) := mul_le_mul_of_nonneg_left hqR hqr_pos.le
    have hg100_le_q : (g : ℝ) ^ 100 ≤ (q : ℝ) := by
      have hnat : g ^ 100 ≤ q :=
        (pow_le_pow_right₀ hg1 (by norm_num : 100 ≤ 1000)).trans (by rw [← hQg_def]; omega)
      exact_mod_cast hnat
    have hq_g100_le_h : (q : ℝ) * (g : ℝ) ^ 100 ≤ (h_phys : ℝ) :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hq_le_R) (by positivity)).trans hRg_g100_le_h
    have hlog2q : 1 + Real.log (2 * (q : ℝ)) ≤ (g : ℝ) := by
      have hqN : (q : ℝ) ≤ (N : ℝ) := by exact_mod_cast (hq_le_R.trans hRg_le_N)
      have hl : Real.log (2 * (q : ℝ)) ≤ Real.log (64 * (N : ℝ)) :=
        Real.log_le_log (by positivity) (by linarith only [hqN, hN_pos])
      linarith only [hl, hlog64N]
    -- Prefix polynomial bound on any `C ≤ N`
    let c_fn : ℕ → ℂ := fun m => if U_lo ≤ m ∧ m ≤ U_hi then (f m : ℂ) else 0
    let b_fn : ℕ → ℂ := fun k => (h_fn k : ℂ)
    let S_r := Icc (Nat.log 2 U_lo) (Nat.log 2 U_hi)
    have hprefix : ∀ C ≤ N,
        (∫ t in α..(α + 1 / (H : ℝ)),
          ‖GoldbachBeaumontHigh.prefixPoly C (fun n => (convBand U_lo U_hi f h_fn n : ℂ)) t‖ ^ 2) ≤
          4 * (N : ℝ) / (g : ℝ) ^ 38 := by
      intro C hCN
      have hid_C : ∀ t : ℝ,
          GoldbachBeaumontHigh.prefixPoly C (fun n => (convBand U_lo U_hi f h_fn n : ℂ)) t =
          ∑ r ∈ S_r, (1 : ℂ) * GoldbachBeaumontHigh.prefixPoly C
            (GoldbachBeaumontBilinear.bilinearCoefficient
              (Ico (2 ^ r) (2 ^ r + 2 ^ r)) (Icc 1 (N / 2 ^ r)) c_fn b_fn) t := by
        intro t
        unfold GoldbachBeaumontHigh.prefixPoly
        simp_rw [one_mul]
        rw [← sum_comm]
        refine sum_congr rfl fun n hn => ?_
        have hnC : n ≤ C := Nat.lt_succ_iff.mp (mem_range.mp hn)
        rw [convBand_eq_sum_bilinear hUlo_ge1 hU_ord f h_fn (hnC.trans hCN), sum_mul]
      have hslice_r : ∀ r ∈ S_r,
          (∫ t in α..(α + 1 / (H : ℝ)),
            ‖GoldbachBeaumontHigh.prefixPoly C
              (GoldbachBeaumontBilinear.bilinearCoefficient
                (Ico (2 ^ r) (2 ^ r + 2 ^ r)) (Icc 1 (N / 2 ^ r)) c_fn b_fn) t‖ ^ 2) ≤
            (N : ℝ) / (g : ℝ) ^ 40 := by
        intro r hr
        obtain ⟨hr_lo, hr_hi⟩ := mem_Icc.mp hr
        let M := 2 ^ r
        have hM_pos : 0 < M := pow_pos (by decide) r
        have hg100_M : (g : ℝ) ^ 100 ≤ (M : ℝ) := by
          have hU_lt : U_lo < 2 * M := by
            calc
              U_lo < 2 ^ (Nat.log 2 U_lo + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) U_lo
              _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hr_lo 1)
              _ = 2 * M := pow_succ' 2 r
          have hU_r : (U_lo : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hU_lt.le
          have h2g : 2 * (g : ℝ) ^ 100 ≤ (N : ℝ) ^ (2 * ρ) := by
            calc
              2 * (g : ℝ) ^ 100 ≤ (N : ℝ) ^ ρ * (N : ℝ) ^ ρ :=
                mul_le_mul (by linarith only [hNρ_ge]) hg100_le (by positivity) (by positivity)
              _ = (N : ℝ) ^ (2 * ρ) := by rw [← Real.rpow_add hN_pos]; congr 1; ring
          linarith only [h2g, hUlo_r, hU_r]
        have hM_g100_h : (M : ℝ) * (g : ℝ) ^ 100 ≤ (h_phys : ℝ) := by
          have hM_le_Uhi : M ≤ U_hi :=
            (Nat.pow_le_pow_right (by decide) hr_hi).trans (Nat.pow_log_le_self 2 hUhi_ne0)
          have hM_r : (M : ℝ) ≤ (N : ℝ) ^ (1 / 2 - 2 * ρ) :=
            (by exact_mod_cast hM_le_Uhi : (M : ℝ) ≤ U_hi).trans hUhi_r
          have h64_mul : 64 * ((M : ℝ) * (g : ℝ) ^ 100) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
            calc
              64 * ((M : ℝ) * (g : ℝ) ^ 100)
                ≤ (N : ℝ) ^ ρ * ((N : ℝ) ^ (1 / 2 - 2 * ρ) * (N : ℝ) ^ ρ) := by
                  apply mul_le_mul (by linarith only [hNρ_ge])
                    (mul_le_mul hM_r hg100_le (by positivity) (by positivity))
                    (by positivity) (by positivity)
              _ = (N : ℝ) ^ (1 / 2 : ℝ) := by
                  rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; congr 1; ring
          linarith only [h64_mul, hh_lo]
        have hcoeff : (∑ m ∈ Ico M (M + M), ‖c_fn m‖ ^ 2) *
            (∑ k ∈ Icc 1 (N / M), ‖b_fn k‖ ^ 2) ≤ (N : ℝ) * (g : ℝ) ^ 50 := by
          have hc_le : (∑ m ∈ Ico M (M + M), ‖c_fn m‖ ^ 2) ≤ (M : ℝ) := by
            calc
              (∑ m ∈ Ico M (M + M), ‖c_fn m‖ ^ 2) ≤ ∑ _m ∈ Ico M (M + M), (1 : ℝ) := by
                refine sum_le_sum fun m _ => ?_
                have h1 : ‖c_fn m‖ ≤ 1 := by
                  dsimp [c_fn]; split_ifs
                  · rw [Complex.norm_real, Real.norm_eq_abs]; exact hf_le1 m
                  · simp
                nlinarith only [h1, norm_nonneg (c_fn m)]
              _ = (M : ℝ) := by simp [sum_const, Nat.card_Ico]
          have hb_le : (∑ k ∈ Icc 1 (N / M), ‖b_fn k‖ ^ 2) ≤ ((N / M : ℕ) : ℝ) := by
            calc
              (∑ k ∈ Icc 1 (N / M), ‖b_fn k‖ ^ 2) ≤ ∑ _k ∈ Icc 1 (N / M), (1 : ℝ) := by
                refine sum_le_sum fun k _ => ?_
                have h1 : ‖b_fn k‖ ≤ 1 := by
                  dsimp [b_fn]; rw [Complex.norm_real, Real.norm_eq_abs]; exact hh_le1 k
                nlinarith only [h1, norm_nonneg (b_fn k)]
              _ = ((N / M : ℕ) : ℝ) := by simp [sum_const, Nat.card_Icc]
          have hMN : (M : ℝ) * ((N / M : ℕ) : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast Nat.mul_div_le N M
          have hg50_ge1 : (1 : ℝ) ≤ (g : ℝ) ^ 50 :=
            one_le_pow₀ (by exact_mod_cast hg1 : (1 : ℝ) ≤ g)
          calc
            (∑ m ∈ Ico M (M + M), ‖c_fn m‖ ^ 2) * (∑ k ∈ Icc 1 (N / M), ‖b_fn k‖ ^ 2)
              ≤ (M : ℝ) * ((N / M : ℕ) : ℝ) :=
                mul_le_mul hc_le hb_le (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
            _ ≤ (N : ℝ) := hMN
            _ ≤ (N : ℝ) * (g : ℝ) ^ 50 := le_mul_of_one_le_right hN_pos.le hg50_ge1
        exact GoldbachBeaumontHigh.bilinear_cell_log_saving
          (Icc 1 (N / M)) c_fn b_fn C M M h_phys q α (1 / (H : ℝ)) (g : ℝ) (N : ℝ)
          hM_pos hh_pos hq_pos (by positivity) hwidth (a_num : ℤ) hcop_int happ_sq
          (by exact_mod_cast ((by norm_num : 16 ≤ 1000000).trans hg_ge))
          hN_pos.le hg100_M hg100_le_q
          (by have hM_nn : (0 : ℝ) ≤ M := Nat.cast_nonneg _; linarith only [hM_nn])
          hM_g100_h hq_g100_le_h hlog2q hcoeff
      have hcomb := combination_energy S_r (fun _ => (1 : ℂ))
        (fun r t => GoldbachBeaumontHigh.prefixPoly C
          (GoldbachBeaumontBilinear.bilinearCoefficient
            (Ico (2 ^ r) (2 ^ r + 2 ^ r)) (Icc 1 (N / 2 ^ r)) c_fn b_fn) t)
        α (α + 1 / (H : ℝ)) ((N : ℝ) / (g : ℝ) ^ 40)
        (by linarith only [one_div_pos.mpr hHr_pos])
        (fun r _ => GoldbachBeaumontHigh.prefixPoly_cont C _)
        hslice_r
      rw [intervalIntegral.integral_congr (fun t _ => by rw [hid_C t])]
      refine hcomb.trans ?_
      have hcard_S : (S_r.card : ℝ) ≤ 2 * (g : ℝ) := by
        have hsub : S_r ⊆ range (Nat.log 2 N + 1) := by
          intro r hr
          exact mem_range.mpr (Nat.lt_succ_of_le ((mem_Icc.mp hr).2.trans (Nat.log_mono_right hUhi_le_N)))
        have hc : (S_r.card : ℝ) ≤ ((Nat.log 2 N + 1 : ℕ) : ℝ) := by
          simpa only [card_range] using (Nat.cast_le.mpr (card_le_card hsub) : (S_r.card : ℝ) ≤ _)
        linarith only [hc, hlog2_count]
      have hsum1 : (∑ _r ∈ S_r, ‖(1 : ℂ)‖) = (S_r.card : ℝ) := by simp [sum_const]
      rw [hsum1]
      have hsq_S : (S_r.card : ℝ) ^ 2 ≤ 4 * (g : ℝ) ^ 2 := by
        have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_S 2
        calc
          (S_r.card : ℝ) ^ 2 ≤ (2 * (g : ℝ)) ^ 2 := hsq
          _ = 4 * (g : ℝ) ^ 2 := by ring
      calc
        (S_r.card : ℝ) ^ 2 * ((N : ℝ) / (g : ℝ) ^ 40)
          ≤ (4 * (g : ℝ) ^ 2) * ((N : ℝ) / (g : ℝ) ^ 40) :=
            mul_le_mul_of_nonneg_right hsq_S (by positivity)
        _ = 4 * (N : ℝ) / (g : ℝ) ^ 38 := by
            have hg_ne : (g : ℝ) ≠ 0 := hgr_pos.ne'
            field_simp [hg_ne]
    -- Pass from `prefixPoly N - prefixPoly x` to `fourierOn (Ioc x N)` on `[u, u + 1 / B]`
    let F_band : ℕ → ℂ := fun n => (convBand U_lo U_hi f h_fn n : ℂ)
    have hchg : (∫ θ in u..(u + 1 / (B : ℝ)), ‖fourierOn (Ioc x N) F_band θ‖ ^ 2) =
        ∫ t in α..(α + 1 / (B : ℝ)),
          ‖GoldbachBeaumontHigh.prefixPoly N F_band t - GoldbachBeaumontHigh.prefixPoly x F_band t‖ ^ 2 := by
      have hid_θ : ∀ θ : ℝ, fourierOn (Ioc x N) F_band θ =
          GoldbachBeaumontHigh.prefixPoly N F_band (θ - (k_int : ℝ)) -
          GoldbachBeaumontHigh.prefixPoly x F_band (θ - (k_int : ℝ)) := fun θ => by
        rw [← fourierOn_sub_int (Ioc x N) F_band θ k_int, fourierOn_Ioc_eq_prefixPoly_sub hxN]
      calc
        (∫ θ in u..(u + 1 / (B : ℝ)), ‖fourierOn (Ioc x N) F_band θ‖ ^ 2)
          = ∫ θ in u..(u + 1 / (B : ℝ)),
              ‖GoldbachBeaumontHigh.prefixPoly N F_band (θ - (k_int : ℝ)) -
               GoldbachBeaumontHigh.prefixPoly x F_band (θ - (k_int : ℝ))‖ ^ 2 :=
            intervalIntegral.integral_congr fun θ _ => by rw [hid_θ θ]
        _ = ∫ t in (u - (k_int : ℝ))..(u + 1 / (B : ℝ) - (k_int : ℝ)),
              ‖GoldbachBeaumontHigh.prefixPoly N F_band t - GoldbachBeaumontHigh.prefixPoly x F_band t‖ ^ 2 :=
            intervalIntegral.integral_comp_sub_right
              (fun t => ‖GoldbachBeaumontHigh.prefixPoly N F_band t - GoldbachBeaumontHigh.prefixPoly x F_band t‖ ^ 2)
              (k_int : ℝ)
        _ = _ := by
            dsimp only [α]
            rw [show u + 1 / (B : ℝ) - (k_int : ℝ) = u - (k_int : ℝ) + 1 / (B : ℝ) by ring]
    rw [hchg]
    have hcN : Continuous (GoldbachBeaumontHigh.prefixPoly N F_band) :=
      GoldbachBeaumontHigh.prefixPoly_cont N F_band
    have hcx : Continuous (GoldbachBeaumontHigh.prefixPoly x F_band) :=
      GoldbachBeaumontHigh.prefixPoly_cont x F_band
    have hc_diff : Continuous (fun t =>
        ‖GoldbachBeaumontHigh.prefixPoly N F_band t - GoldbachBeaumontHigh.prefixPoly x F_band t‖ ^ 2) :=
      ((hcN.sub hcx).norm).pow 2
    have hc2N : Continuous (fun t => 2 * ‖GoldbachBeaumontHigh.prefixPoly N F_band t‖ ^ 2) :=
      continuous_const.mul ((hcN.norm).pow 2)
    have hc2x : Continuous (fun t => 2 * ‖GoldbachBeaumontHigh.prefixPoly x F_band t‖ ^ 2) :=
      continuous_const.mul ((hcx.norm).pow 2)
    have hmono_BH :
        (∫ t in α..(α + 1 / (B : ℝ)),
          ‖GoldbachBeaumontHigh.prefixPoly N F_band t - GoldbachBeaumontHigh.prefixPoly x F_band t‖ ^ 2) ≤
        ∫ t in α..(α + 1 / (H : ℝ)),
          ‖GoldbachBeaumontHigh.prefixPoly N F_band t - GoldbachBeaumontHigh.prefixPoly x F_band t‖ ^ 2 :=
      intervalIntegral.integral_mono_interval le_rfl
        (by linarith only [one_div_pos.mpr hBr_pos])
        (by linarith only [h1B_le_1H])
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (hc_diff.intervalIntegrable (μ := volume) _ _)
    refine hmono_BH.trans ?_
    have hpt_sq : ∀ t : ℝ,
        ‖GoldbachBeaumontHigh.prefixPoly N F_band t - GoldbachBeaumontHigh.prefixPoly x F_band t‖ ^ 2 ≤
        2 * ‖GoldbachBeaumontHigh.prefixPoly N F_band t‖ ^ 2 +
        2 * ‖GoldbachBeaumontHigh.prefixPoly x F_band t‖ ^ 2 := by
      intro t
      have h1 := norm_sub_le (GoldbachBeaumontHigh.prefixPoly N F_band t)
        (GoldbachBeaumontHigh.prefixPoly x F_band t)
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hsq0 := sq_nonneg (‖GoldbachBeaumontHigh.prefixPoly N F_band t‖ -
        ‖GoldbachBeaumontHigh.prefixPoly x F_band t‖)
      have hid1 : (‖GoldbachBeaumontHigh.prefixPoly N F_band t‖ +
          ‖GoldbachBeaumontHigh.prefixPoly x F_band t‖) ^ 2 +
          (‖GoldbachBeaumontHigh.prefixPoly N F_band t‖ -
          ‖GoldbachBeaumontHigh.prefixPoly x F_band t‖) ^ 2 =
          2 * ‖GoldbachBeaumontHigh.prefixPoly N F_band t‖ ^ 2 +
          2 * ‖GoldbachBeaumontHigh.prefixPoly x F_band t‖ ^ 2 := by ring
      linarith only [h2, hsq0, hid1]
    have hpN := hprefix N le_rfl
    have hpx := hprefix x hxN
    calc
      (∫ t in α..(α + 1 / (H : ℝ)),
          ‖GoldbachBeaumontHigh.prefixPoly N F_band t - GoldbachBeaumontHigh.prefixPoly x F_band t‖ ^ 2)
        ≤ ∫ t in α..(α + 1 / (H : ℝ)),
            (2 * ‖GoldbachBeaumontHigh.prefixPoly N F_band t‖ ^ 2 +
             2 * ‖GoldbachBeaumontHigh.prefixPoly x F_band t‖ ^ 2) :=
          intervalIntegral.integral_mono_on (by linarith only [one_div_pos.mpr hHr_pos])
            (hc_diff.intervalIntegrable (μ := volume) _ _)
            ((hc2N.add hc2x).intervalIntegrable (μ := volume) _ _)
            (fun t _ => hpt_sq t)
      _ = 2 * (∫ t in α..(α + 1 / (H : ℝ)), ‖GoldbachBeaumontHigh.prefixPoly N F_band t‖ ^ 2) +
          2 * (∫ t in α..(α + 1 / (H : ℝ)), ‖GoldbachBeaumontHigh.prefixPoly x F_band t‖ ^ 2) := by
          rw [intervalIntegral.integral_add
                (hc2N.intervalIntegrable (μ := volume) _ _)
                (hc2x.intervalIntegrable (μ := volume) _ _),
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      _ ≤ 2 * (4 * (N : ℝ) / (g : ℝ) ^ 38) + 2 * (4 * (N : ℝ) / (g : ℝ) ^ 38) := by gcongr
      _ = 16 * (N : ℝ) / (g : ℝ) ^ 38 := by ring
  · have hzero : ∀ θ : ℝ, fourierOn (Ioc x N) (fun n => (convBand U_lo U_hi f h_fn n : ℂ)) θ = 0 := by
      intro θ
      unfold fourierOn convBand
      apply sum_eq_zero; intro n _
      have hz : (∑ p ∈ n.divisorsAntidiagonal, if U_lo ≤ p.1 ∧ p.1 ≤ U_hi then f p.1 * h_fn p.2 else 0) = 0 := by
        apply sum_eq_zero; intro p _
        have hnot : ¬ (U_lo ≤ p.1 ∧ p.1 ≤ U_hi) := fun h => hU_ord (h.1.trans h.2)
        simp [hnot]
      simp [hz]
    simp_rw [hzero, norm_zero, zero_pow (by decide : 2 ≠ 0), intervalIntegral.integral_zero]
    positivity

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
/-- Unconditional `(1 / 16) * N^(1 - a^3 / 20)` deep-cell `L²` bound for `tripleLambda N a`
on `Ioc (N / 2) N` under the `(Q, A)` presieve separation! -/
theorem tripleLambda_deep_cell_le {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 40200) :
    ∀ᶠ N : ℕ in atTop,
      let ρ := a ^ 3
      let Q := ⌈(N : ℝ) ^ (15 * ρ)⌉₊
      let A := ⌊(N : ℝ) ^ (1 / 2 - 25 * ρ)⌋₊
      let B := chenRootBlock N
      let I := Ioc (N / 2) N
      ∀ u : ℝ,
        (∀ θ ∈ Set.Icc u (u + 1 / (B : ℝ)), ∀ q ∈ Icc 1 Q, ∀ b : ℤ,
          1 / ((q : ℝ) * ((2 * A : ℕ) : ℝ)) < |θ - (b : ℝ) / (q : ℝ)|) →
        (∫ θ in u..(u + 1 / (B : ℝ)),
          ‖fourierOn I (fun n => (tripleLambda N a n : ℂ)) θ‖ ^ 2) ≤
          (1 / 16 : ℝ) * (N : ℝ) ^ (1 - ρ / 20) := by
  let ρ := a ^ 3
  let δ₀ := ρ / 100
  have hρ : 0 < ρ := pow_pos ha 3
  have hρ_le : ρ ≤ 1 / 1000000 := (pow_le_pow_left₀ ha.le ha' 3).trans (by norm_num)
  have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; positivity
  have ha_lt30 : a < 1 / 30 := by linarith only [ha']
  obtain ⟨K, hK_pos, hden⟩ := triple_density_normalizer ha ha_lt30
  obtain ⟨hz10, hb10⟩ := model_level_bounds (by norm_num : (0 : ℝ) < 1 / 10)
  have hb_cut := (model_level_bounds (show 0 < 1 / 3 - a by linarith only [ha'])).2
  have ho_log_g := ((isLittleO_log_rpow_rpow_atTop 1 hδ₀).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (gt_mem_nhds (show 0 < 1 / (2 * K) by positivity))
  have ho_err := ((isLittleO_log_rpow_rpow_atTop 2 (show 0 < 1 / 10 - ρ / 20 by linarith only [hρ_le])).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (gt_mem_nhds (show 0 < 1 / (4096 * K ^ 2) by positivity))
  filter_upwards [
    bilinear_band_deep_cell_le ha ha',
    hden, hb10, hz10.eventually_ge_atTop 2, hb_cut,
    small_power_eventually 16 ((1 / 3 - a) * 3) 1 (by linarith only [ha]),
    ho_log_g, ho_err,
    ((tendsto_rpow_atTop hδ₀).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 4,
    ((tendsto_rpow_atTop (show 0 < 36 * δ₀ - ρ / 20 by dsimp [δ₀]; linarith only [hρ])).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop ((1024 : ℝ) * (2 : ℝ) ^ 36),
    eventually_ge_atTop (16 : ℕ)]
    with N hband hdenN hb10N hz2 hb_cutN hcut ho_gN ho_errN hg4 hN_save hN
  dsimp only
  change (4 : ℝ) ≤ (N : ℝ) ^ δ₀ at hg4
  change (1024 : ℝ) * (2 : ℝ) ^ 36 ≤ (N : ℝ) ^ (36 * δ₀ - ρ / 20) at hN_save
  obtain ⟨g, hg_def⟩ : ∃ y : ℕ, y = ⌊(N : ℝ) ^ δ₀⌋₊ := ⟨_, rfl⟩
  obtain ⟨Q, hQ_def⟩ : ∃ y : ℕ, y = ⌈(N : ℝ) ^ (15 * ρ)⌉₊ := ⟨_, rfl⟩
  obtain ⟨A, hA_def⟩ : ∃ y : ℕ, y = ⌊(N : ℝ) ^ (1 / 2 - 25 * ρ)⌋₊ := ⟨_, rfl⟩
  obtain ⟨B, hB_def⟩ : ∃ y : ℕ, y = chenRootBlock N := ⟨_, rfl⟩
  obtain ⟨A₁, hA1_def⟩ : ∃ y : ℕ, y = paperCutoff N := ⟨_, rfl⟩
  obtain ⟨B₁, hB1_def⟩ : ∃ y : ℕ, y = ⌈(N : ℝ) ^ (1 / 3 - a)⌉₊ := ⟨_, rfl⟩
  rw [← hQ_def, ← hA_def, ← hB_def]
  dsimp only at hband
  rw [← hg_def, ← hQ_def, ← hA_def, ← hB_def] at hband
  intro u hcell
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hg_ge1 : 1 ≤ g := by
    rw [hg_def]; exact (Nat.one_le_floor_iff _).mpr (by linarith only [hg4])
  have hgr_pos : (0 : ℝ) < g := by exact_mod_cast hg_ge1
  have hg_lo : (1 / 2 : ℝ) * (N : ℝ) ^ δ₀ ≤ (g : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((N : ℝ) ^ δ₀)
    rw [← hg_def] at hlt
    linarith only [hlt, hg4]
  have hB_ge1 : 1 ≤ B := by
    rw [hB_def]; exact Nat.one_le_ceil_iff.mpr (Real.rpow_pos_of_pos hN_pos _)
  have hBr_pos : (0 : ℝ) < B := by exact_mod_cast hB_ge1
  have huv : u ≤ u + 1 / (B : ℝ) := by linarith only [one_div_pos.mpr hBr_pos]
  -- 1. Identify `tripleSingleton A₁ B₁ * largePair B₁` on `[0, N]` with `convBand A₁ (N / B₁^2)`
  let f_ts := tripleSingleton A₁ B₁
  let h_lp := largePair B₁
  let U_hi := N / B₁ ^ 2
  have hB1_ge1 : 1 ≤ B₁ := by
    rw [hB1_def]; exact Nat.one_le_ceil_iff.mpr (Real.rpow_pos_of_pos hN_pos _)
  have hB1_sq_pos : 0 < B₁ ^ 2 := pow_pos hB1_ge1 2
  have hconv_eq : ∀ n ≤ N,
      (f_ts * h_lp) n = convBand A₁ U_hi f_ts h_lp n := by
    intro n hnN
    rw [ArithmeticFunction.mul_apply]
    unfold convBand
    refine sum_congr rfl fun p hp => ?_
    by_cases hnz : f_ts p.1 * h_lp p.2 = 0
    · rw [hnz]; split_ifs <;> rfl
    · obtain ⟨hfnz, hhnz⟩ := mul_ne_zero_iff.mp hnz
      have hp1_A1 : A₁ ≤ p.1 := by
        by_contra hlt
        exact hfnz (by simp [f_ts, tripleSingleton, hlt])
      obtain ⟨q₁, r₁, _, _, hp2_eq, hB1_q, hB1_r⟩ := large_pair_support hhnz
      have hB1_p2 : B₁ ^ 2 ≤ p.2 := by
        calc
          B₁ ^ 2 = B₁ * B₁ := sq B₁
          _ ≤ q₁ * r₁ := Nat.mul_le_mul hB1_q hB1_r
          _ = p.2 := hp2_eq.symm
      have hp1_Uhi : p.1 ≤ U_hi := by
        dsimp [U_hi]
        apply (Nat.le_div_iff_mul_le hB1_sq_pos).mpr
        calc
          p.1 * B₁ ^ 2 ≤ p.1 * p.2 := Nat.mul_le_mul_left p.1 hB1_p2
          _ = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
          _ ≤ N := hnN
      rw [ite_eq_left ⟨hp1_A1, hp1_Uhi⟩]
  have hA1_lo : (N : ℝ) ^ (2 * ρ) ≤ (A₁ : ℝ) := by
    calc
      (N : ℝ) ^ (2 * ρ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith only [hρ_le])
      _ ≤ (A₁ : ℝ) := by rw [hA1_def]; exact Nat.le_ceil _
  have hUhi_hi : (U_hi : ℝ) ≤ (N : ℝ) ^ (1 / 2 - 2 * ρ) := by
    have hB1_lo : (N : ℝ) ^ (1 / 3 - a) ≤ (B₁ : ℝ) := by rw [hB1_def]; exact Nat.le_ceil _
    have hB1_sq_lo : (N : ℝ) ^ (2 / 3 - 2 * a) ≤ ((B₁ ^ 2 : ℕ) : ℝ) := by
      push_cast
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hB1_lo 2)
      apply le_of_eq
      rw [← Real.rpow_mul_natCast hN_pos.le]; congr 1; ring
    have hdiv_le : (U_hi : ℝ) ≤ (N : ℝ) / ((B₁ ^ 2 : ℕ) : ℝ) := by
      dsimp [U_hi]
      rw [le_div_iff₀ (by exact_mod_cast hB1_sq_pos)]
      exact_mod_cast Nat.div_mul_le_self N (B₁ ^ 2)
    refine hdiv_le.trans ?_
    calc
      (N : ℝ) / ((B₁ ^ 2 : ℕ) : ℝ)
        ≤ (N : ℝ) / (N : ℝ) ^ (2 / 3 - 2 * a) :=
          div_le_div_of_nonneg_left hN_pos.le (by positivity) hB1_sq_lo
      _ = (N : ℝ) ^ (1 / 3 + 2 * a) := by
          rw [div_eq_iff (by positivity), ← Real.rpow_add hN_pos]
          symm
          refine (congrArg ((N : ℝ) ^ ·) (by ring)).trans (Real.rpow_one (N : ℝ))
      _ ≤ (N : ℝ) ^ (1 / 2 - 2 * ρ) :=
          Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith only [ha', hρ_le])
  have hf_le1 : ∀ m, |f_ts m| ≤ 1 := by
    intro m; simp only [f_ts, tripleSingleton, ArithmeticFunction.coe_mk]; split_ifs <;> norm_num
  have hh_le1 : ∀ k, |h_lp k| ≤ 1 := by
    intro k; simp only [h_lp, largePair, ArithmeticFunction.coe_mk]; split_ifs <;> norm_num
  have hfg_i : ∀ i, N / 2 ≤ i → i ≤ N →
      (∫ θ in u..(u + 1 / (B : ℝ)),
        ‖fourierOn (Ioc i N) (fun n => (((f_ts * h_lp) n : ℝ) : ℂ)) θ‖ ^ 2) ≤
        16 * (N : ℝ) / (g : ℝ) ^ 38 := by
    intro i _ hiN
    have hid_i : ∀ θ : ℝ,
        fourierOn (Ioc i N) (fun n => (((f_ts * h_lp) n : ℝ) : ℂ)) θ =
        fourierOn (Ioc i N) (fun n => (convBand A₁ U_hi f_ts h_lp n : ℂ)) θ := by
      intro θ; unfold fourierOn
      refine sum_congr rfl fun n hn => ?_
      dsimp only
      rw [hconv_eq n (mem_Ioc.mp hn).2]
    rw [intervalIntegral.integral_congr (fun θ _ => by rw [hid_i θ])]
    exact hband A₁ U_hi hA1_lo hUhi_hi f_ts h_lp hf_le1 hh_le1 i hiN u hcell
  -- 2. Strip monotone density weight `w n = (tripleDensity N n a)⁻¹` via Abel summation
  let w_den : ℕ → ℝ := fun n => (tripleDensity N n a)⁻¹
  let I := Ioc (N / 2) N
  have hw_pos_le := hdenN.1
  have hw_mono := hdenN.2
  have hN_in_I : N ∈ I := mem_Ioc.mpr ⟨by omega, le_rfl⟩
  have hwN_nn : 0 ≤ w_den N := (hw_pos_le N hN_in_I).1.le
  have hwN_le : w_den N ≤ K * Real.log (N : ℝ) := (hw_pos_le N hN_in_I).2
  have hKlog_le_g : K * Real.log (N : ℝ) ≤ (g : ℝ) := by
    have ho' : Real.log (N : ℝ) / (N : ℝ) ^ δ₀ < 1 / (2 * K) := by
      simpa only [Function.comp_apply, Real.rpow_one] using ho_gN
    have h1 := (div_lt_iff₀ (Real.rpow_pos_of_pos hN_pos δ₀)).mp ho'
    have h2 := mul_lt_mul_of_pos_left h1 (show 0 < 2 * K by positivity)
    have h3 : (2 * K) * (1 / (2 * K) * (N : ℝ) ^ δ₀) = (N : ℝ) ^ δ₀ := by field_simp [hK_pos.ne']
    have h4 : (2 * K) * Real.log (N : ℝ) = 2 * (K * Real.log (N : ℝ)) := by ring
    linarith only [h2, h3, h4, hg_lo]
  have hwN_le_g : w_den N ≤ (g : ℝ) := hwN_le.trans hKlog_le_g
  have hmain_w :
      (∫ θ in u..(u + 1 / (B : ℝ)),
        ‖fourierOn I (fun n => (w_den n : ℂ) * (((f_ts * h_lp) n : ℝ) : ℂ)) θ‖ ^ 2) ≤
      16 * (N : ℝ) / (g : ℝ) ^ 36 := by
    have hab := increasing_weight_cell_L2_le (by omega : N / 2 < N) w_den
      (fun n => (((f_ts * h_lp) n : ℝ) : ℂ))
      (fun n hn => (hw_pos_le n (mem_Ioc.mpr hn)).1.le) hw_mono huv hfg_i
    refine hab.trans ?_
    have hsq : (w_den N) ^ 2 ≤ (g : ℝ) ^ 2 := pow_le_pow_left₀ hwN_nn hwN_le_g 2
    calc
      (w_den N) ^ 2 * (16 * (N : ℝ) / (g : ℝ) ^ 38)
        ≤ (g : ℝ) ^ 2 * (16 * (N : ℝ) / (g : ℝ) ^ 38) :=
          mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = 16 * (N : ℝ) / (g : ℝ) ^ 36 := by
          have hg_ne : (g : ℝ) ≠ 0 := hgr_pos.ne'
          field_simp [hg_ne]
  -- 3. Bound the squarefree error `err_w` via global Parseval (`fourierOn_real_cell_L2_le`)
  let err_w : ℕ → ℝ := fun n => (triplePenalty N A₁ B₁ n - (f_ts * h_lp) n) * w_den n
  have hAB1 : A₁ ≤ B₁ := by
    rw [hA1_def, hB1_def]
    exact Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith only [ha'] : (1 / 10 : ℝ) ≤ 1 / 3 - a))
  have hsize_B1 : 8 * (B₁ - 1) ^ 3 < N := by
    have hb_hi : ((B₁ - 1 : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 3 - a) := by
      rw [hB1_def]; exact hb_cutN.2
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg (B₁ - 1)) hb_hi 3
    rw [← Real.rpow_mul_natCast hN_pos.le] at hh
    rw [Real.rpow_one] at hcut
    have hh' : ((B₁ - 1 : ℕ) : ℝ) ^ 3 ≤ (N : ℝ) ^ ((1 / 3 - a) * 3) := hh
    have hp_cut := Real.rpow_pos_of_pos hN_pos ((1 / 3 - a) * 3)
    exact_mod_cast (show (8 : ℝ) * ((B₁ - 1 : ℕ) : ℝ) ^ 3 < N by linarith only [hh', hcut, hp_cut])
  let T₁ := modelLevel (1 / 10) N
  have hT1_eq : T₁ = A₁ - 1 := by rw [hA1_def]; rfl
  let V_sq := roughSquares N (A₁ - 1)
  have hV_card : (V_sq.card : ℝ) ≤ 2 * (N : ℝ) ^ (9 / 10 : ℝ) := by
    dsimp only [V_sq]
    rw [← hT1_eq]
    refine (rough_squares_count (M := N) (D := T₁) (by omega)).trans ?_
    calc
      (N : ℝ) / (T₁ : ℝ) ≤ (N : ℝ) / ((N : ℝ) ^ (1 / 10 : ℝ) / 2) :=
        div_le_div_of_nonneg_left hN_pos.le (by positivity) hb10N.1
      _ = 2 * (N : ℝ) ^ (9 / 10 : ℝ) := by
        rw [show (9 / 10 : ℝ) = 1 - 1 / 10 by norm_num, Real.rpow_sub hN_pos, Real.rpow_one]; ring
  have herr_cell :
      (∫ θ in u..(u + 1 / (B : ℝ)), ‖fourierOn I (fun n => (err_w n : ℂ)) θ‖ ^ 2) ≤
      64 * K ^ 2 * (Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (9 / 10 : ℝ) := by
    have hI_sub : I ⊆ range (N + 1) := fun n hn => mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hn).2)
    refine (fourierOn_real_cell_L2_le hB_ge1 hI_sub err_w u).trans ?_
    have hsum_err : (∑ n ∈ I, (err_w n) ^ 2) ≤
        (V_sq.card : ℝ) * (16 * K ^ 2 * (Real.log (N : ℝ)) ^ 2) := by
      calc
        (∑ n ∈ I, (err_w n) ^ 2)
          ≤ ∑ n ∈ I, if n ∈ V_sq then 16 * K ^ 2 * (Real.log (N : ℝ)) ^ 2 else 0 := by
            refine sum_le_sum fun n hn => ?_
            obtain ⟨hn_lo, hn_hi⟩ := mem_Ioc.mp hn
            have hce := triple_convolution_error (by omega : N < 2 * n) hn_hi hsize_B1 hAB1
            have hwn := hw_pos_le n hn
            by_cases hmem : n ∈ V_sq
            · rw [ite_eq_left hmem] at hce ⊢
              have habs : |err_w n| ≤ 4 * (K * Real.log (N : ℝ)) := by
                dsimp [err_w]
                rw [abs_mul, abs_of_pos hwn.1]
                exact mul_le_mul hce hwn.2 hwn.1.le (by norm_num)
              have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
              rw [sq_abs] at hsq
              refine hsq.trans_eq (by ring)
            · rw [ite_eq_right hmem] at hce ⊢
              have hz : triplePenalty N A₁ B₁ n - (f_ts * h_lp) n = 0 :=
                abs_nonpos_iff.mp hce
              dsimp only [err_w]
              rw [hz, zero_mul, sq, zero_mul]
        _ = ∑ _n ∈ I.filter (· ∈ V_sq), (16 * K ^ 2 * (Real.log (N : ℝ)) ^ 2) :=
            (sum_filter ..).symm
        _ ≤ (V_sq.card : ℝ) * (16 * K ^ 2 * (Real.log (N : ℝ)) ^ 2) := by
            rw [sum_const, nsmul_eq_mul]
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast (card_le_card (fun n hn => (mem_filter.mp hn).2))
    calc
      2 * (∑ n ∈ I, (err_w n) ^ 2)
        ≤ 2 * ((V_sq.card : ℝ) * (16 * K ^ 2 * (Real.log (N : ℝ)) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_err (by norm_num)
      _ ≤ 2 * ((2 * (N : ℝ) ^ (9 / 10 : ℝ)) * (16 * K ^ 2 * (Real.log (N : ℝ)) ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_right hV_card (by positivity)
      _ = 64 * K ^ 2 * (Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (9 / 10 : ℝ) := by ring
  -- 4. Combine `(f_ts * h_lp) * w_den` and `err_w` into `tripleLambda N a`
  have h1_half : 2 * (16 * (N : ℝ) / (g : ℝ) ^ 36) ≤ (1 / 32 : ℝ) * (N : ℝ) ^ (1 - ρ / 20) := by
    have hg36_lo : ((1 / 2 : ℝ) ^ 36) * (N : ℝ) ^ (36 * δ₀) ≤ (g : ℝ) ^ 36 := by
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hg_lo 36)
      rw [mul_pow, ← Real.rpow_mul_natCast hN_pos.le]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply le_of_eq; congr 1; ring
    have hg36_pos : (0 : ℝ) < (g : ℝ) ^ 36 := pow_pos hgr_pos 36
    rw [show 2 * (16 * (N : ℝ) / (g : ℝ) ^ 36) = 32 * (N : ℝ) / (g : ℝ) ^ 36 by ring,
        div_le_iff₀ hg36_pos]
    calc
      32 * (N : ℝ)
        = (1 / 32 : ℝ) * (((1024 : ℝ) * (2 : ℝ) ^ 36) * ((N : ℝ) ^ (1 - 36 * δ₀) * (N : ℝ) ^ (36 * δ₀))) *
            ((1 / 2 : ℝ) ^ 36) := by
          rw [← Real.rpow_add hN_pos, sub_add_cancel, Real.rpow_one]; ring
      _ ≤ (1 / 32 : ℝ) * ((N : ℝ) ^ (36 * δ₀ - ρ / 20) * ((N : ℝ) ^ (1 - 36 * δ₀) * (N : ℝ) ^ (36 * δ₀))) *
            ((1 / 2 : ℝ) ^ 36) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_right hN_save (by positivity)
      _ = (1 / 32 : ℝ) * ((N : ℝ) ^ (36 * δ₀ - ρ / 20) * (N : ℝ) ^ (1 - 36 * δ₀)) *
            (((1 / 2 : ℝ) ^ 36) * (N : ℝ) ^ (36 * δ₀)) := by ring
      _ = (1 / 32 : ℝ) * (N : ℝ) ^ (1 - ρ / 20) * (((1 / 2 : ℝ) ^ 36) * (N : ℝ) ^ (36 * δ₀)) := by
          congr 2; rw [← Real.rpow_add hN_pos]; congr 1; ring
      _ ≤ (1 / 32 : ℝ) * (N : ℝ) ^ (1 - ρ / 20) * (g : ℝ) ^ 36 :=
          mul_le_mul_of_nonneg_left hg36_lo (by positivity)
  have h2_half : 2 * (64 * K ^ 2 * (Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (9 / 10 : ℝ)) ≤
      (1 / 32 : ℝ) * (N : ℝ) ^ (1 - ρ / 20) := by
    have ho' : (Real.log (N : ℝ)) ^ 2 / (N : ℝ) ^ (1 / 10 - ρ / 20) < 1 / (4096 * K ^ 2) := by
      simpa only [Function.comp_apply, Real.rpow_ofNat] using ho_errN
    have hp_gap := Real.rpow_pos_of_pos hN_pos (1 / 10 - ρ / 20)
    have h4096_pos : 0 < 4096 * K ^ 2 := by positivity
    have hlog_le : 128 * K ^ 2 * (Real.log (N : ℝ)) ^ 2 ≤ (1 / 32 : ℝ) * (N : ℝ) ^ (1 / 10 - ρ / 20) := by
      have h1 := (div_lt_iff₀ hp_gap).mp ho'
      have h2 := mul_lt_mul_of_pos_left h1 h4096_pos
      have h3 : (4096 * K ^ 2) * (1 / (4096 * K ^ 2) * (N : ℝ) ^ (1 / 10 - ρ / 20)) =
          (N : ℝ) ^ (1 / 10 - ρ / 20) := by field_simp [h4096_pos.ne']
      have h4 : (4096 * K ^ 2) * (Real.log (N : ℝ)) ^ 2 =
          32 * (128 * K ^ 2 * (Real.log (N : ℝ)) ^ 2) := by ring
      linarith only [h2, h3, h4]
    calc
      2 * (64 * K ^ 2 * (Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (9 / 10 : ℝ))
        = (128 * K ^ 2 * (Real.log (N : ℝ)) ^ 2) * (N : ℝ) ^ (9 / 10 : ℝ) := by ring
      _ ≤ ((1 / 32 : ℝ) * (N : ℝ) ^ (1 / 10 - ρ / 20)) * (N : ℝ) ^ (9 / 10 : ℝ) :=
          mul_le_mul_of_nonneg_right hlog_le (by positivity)
      _ = (1 / 32 : ℝ) * (N : ℝ) ^ (1 - ρ / 20) := by
          rw [mul_assoc, ← Real.rpow_add hN_pos]; congr 2; ring
  let g_main : ℕ → ℂ := fun n => (w_den n : ℂ) * (((f_ts * h_lp) n : ℝ) : ℂ)
  let g_err : ℕ → ℂ := fun n => (err_w n : ℂ)
  have hpt : ∀ θ : ℝ,
      ‖fourierOn I (fun n => (tripleLambda N a n : ℂ)) θ‖ ^ 2 ≤
      2 * ‖fourierOn I g_main θ‖ ^ 2 + 2 * ‖fourierOn I g_err θ‖ ^ 2 := by
    intro θ
    have hsplit_θ : fourierOn I (fun n => (tripleLambda N a n : ℂ)) θ =
        fourierOn I g_main θ + fourierOn I g_err θ := by
      unfold fourierOn
      rw [← sum_add_distrib]
      refine sum_congr rfl fun n _ => ?_
      dsimp only [tripleLambda, g_main, g_err, err_w, w_den]
      rw [← hA1_def, ← hB1_def, div_eq_mul_inv]
      push_cast; ring
    rw [hsplit_θ]
    have h1 := norm_add_le (fourierOn I g_main θ) (fourierOn I g_err θ)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hsq0 := sq_nonneg (‖fourierOn I g_main θ‖ - ‖fourierOn I g_err θ‖)
    have hid1 : (‖fourierOn I g_main θ‖ + ‖fourierOn I g_err θ‖) ^ 2 +
        (‖fourierOn I g_main θ‖ - ‖fourierOn I g_err θ‖) ^ 2 =
        2 * ‖fourierOn I g_main θ‖ ^ 2 + 2 * ‖fourierOn I g_err θ‖ ^ 2 := by ring
    linarith only [h2, hsq0, hid1]
  have hc_tl : Continuous (fun θ => ‖fourierOn I (fun n => (tripleLambda N a n : ℂ)) θ‖ ^ 2) :=
    ((fourierOn_continuous I _).norm).pow 2
  have hc_m : Continuous (fun θ => 2 * ‖fourierOn I g_main θ‖ ^ 2) :=
    continuous_const.mul (((fourierOn_continuous I g_main).norm).pow 2)
  have hc_e : Continuous (fun θ => 2 * ‖fourierOn I g_err θ‖ ^ 2) :=
    continuous_const.mul (((fourierOn_continuous I g_err).norm).pow 2)
  calc
    (∫ θ in u..(u + 1 / (B : ℝ)), ‖fourierOn I (fun n => (tripleLambda N a n : ℂ)) θ‖ ^ 2)
      ≤ ∫ θ in u..(u + 1 / (B : ℝ)), (2 * ‖fourierOn I g_main θ‖ ^ 2 + 2 * ‖fourierOn I g_err θ‖ ^ 2) :=
        intervalIntegral.integral_mono_on huv
          (hc_tl.intervalIntegrable (μ := volume) _ _)
          ((hc_m.add hc_e).intervalIntegrable (μ := volume) _ _)
          (fun θ _ => hpt θ)
    _ = 2 * (∫ θ in u..(u + 1 / (B : ℝ)), ‖fourierOn I g_main θ‖ ^ 2) +
        2 * (∫ θ in u..(u + 1 / (B : ℝ)), ‖fourierOn I g_err θ‖ ^ 2) := by
        rw [intervalIntegral.integral_add
              (hc_m.intervalIntegrable (μ := volume) _ _)
              (hc_e.intervalIntegrable (μ := volume) _ _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ ≤ (1 / 32 : ℝ) * (N : ℝ) ^ (1 - ρ / 20) + (1 / 32 : ℝ) * (N : ℝ) ^ (1 - ρ / 20) :=
        add_le_add
          ((mul_le_mul_of_nonneg_left hmain_w (by norm_num)).trans h1_half)
          ((mul_le_mul_of_nonneg_left herr_cell (by norm_num)).trans h2_half)
    _ = (1 / 16 : ℝ) * (N : ℝ) ^ (1 - ρ / 20) := by ring

/-- Pure `cramer P` deep-minor-arc cell `L²` hypothesis: because both `vonMangoldt` (`tri = false`)
and `tripleLambda` (`tri = true`) satisfy unconditional deep-cell bounds, this single predicate
controls BOTH branches of `chenRawCramerDefect`! -/
def CramerDeepCellBound (N : ℕ) (a : ℝ) : Prop :=
  let ρ := a ^ 3
  let P := ⌈(N : ℝ) ^ a⌉₊
  let Q := ⌈(N : ℝ) ^ (15 * ρ)⌉₊
  let A := ⌊(N : ℝ) ^ (1 / 2 - 25 * ρ)⌋₊
  let B := chenRootBlock N
  let I := Ioc (N / 2) N
  ∀ u : ℝ,
    (∀ θ ∈ Set.Icc u (u + 1 / (B : ℝ)), ∀ q ∈ Icc 1 Q, ∀ b : ℤ,
      1 / ((q : ℝ) * ((2 * A : ℕ) : ℝ)) < |θ - (b : ℝ) / (q : ℝ)|) →
    (∫ θ in u..(u + 1 / (B : ℝ)), ‖fourierOn I (fun n => (cramer P n : ℂ)) θ‖ ^ 2) ≤
      (1 / 16 : ℝ) * (N : ℝ) ^ (1 - ρ / 20)

/-- Reduces `RawModelDeepCellBound N a tri` for BOTH `tri = false` and `tri = true`
unconditionally to `CramerDeepCellBound N a`. -/
theorem raw_model_deep_of_cramer_only {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 40200) :
    ∀ᶠ N : ℕ in atTop,
      CramerDeepCellBound N a → ∀ tri : Bool, RawModelDeepCellBound N a tri := by
  filter_upwards [
    vonMangoldt_deep_cell_of_presieve_sep ha ha',
    tripleLambda_deep_cell_le ha ha',
    eventually_ge_atTop (4 : ℕ)]
    with N hvm htl hN
  intro hcram tri u hcell
  let ρ := a ^ 3
  let P := ⌈(N : ℝ) ^ a⌉₊
  let B := chenRootBlock N
  let I := Ioc (N / 2) N
  let f_lead : ℕ → ℂ := fun n =>
    if tri then (tripleLambda N a n : ℂ) else (ArithmeticFunction.vonMangoldt n : ℂ)
  let f_cram : ℕ → ℂ := fun n => (cramer P n : ℂ)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hBr_pos : (0 : ℝ) < B :=
    by exact_mod_cast (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hN_pos _) : 0 < B)
  have huv : u ≤ u + 1 / (B : ℝ) := by linarith only [one_div_pos.mpr hBr_pos]
  have hlead_u : (∫ θ in u..(u + 1 / (B : ℝ)), ‖fourierOn I f_lead θ‖ ^ 2) ≤
      (1 / 16 : ℝ) * (N : ℝ) ^ (1 - ρ / 20) := by
    cases tri
    · exact hvm u hcell
    · exact htl u hcell
  have hcram_u := hcram u hcell
  have hpt : ∀ θ : ℝ, ‖fourierOn I (rawModelDifference N a P tri) θ‖ ^ 2 ≤
      2 * ‖fourierOn I f_lead θ‖ ^ 2 + 2 * ‖fourierOn I f_cram θ‖ ^ 2 := by
    intro θ
    have hsub : fourierOn I (rawModelDifference N a P tri) θ =
        fourierOn I f_lead θ - fourierOn I f_cram θ := by
      unfold fourierOn rawModelDifference
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun n _ => ?_
      dsimp only [f_lead, f_cram]
      cases tri <;> simp <;> ring
    rw [hsub]
    have h1 := norm_sub_le (fourierOn I f_lead θ) (fourierOn I f_cram θ)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [h2, sq_nonneg (‖fourierOn I f_lead θ‖ - ‖fourierOn I f_cram θ‖)]
  have hc_raw : Continuous (fun θ => ‖fourierOn I (rawModelDifference N a P tri) θ‖ ^ 2) :=
    ((fourierOn_continuous I _).norm).pow 2
  have hc_l : Continuous (fun θ => 2 * ‖fourierOn I f_lead θ‖ ^ 2) :=
    continuous_const.mul (((fourierOn_continuous I f_lead).norm).pow 2)
  have hc_c : Continuous (fun θ => 2 * ‖fourierOn I f_cram θ‖ ^ 2) :=
    continuous_const.mul (((fourierOn_continuous I f_cram).norm).pow 2)
  calc
    (∫ θ in u..(u + 1 / (B : ℝ)), ‖fourierOn I (rawModelDifference N a P tri) θ‖ ^ 2)
      ≤ ∫ θ in u..(u + 1 / (B : ℝ)),
          (2 * ‖fourierOn I f_lead θ‖ ^ 2 + 2 * ‖fourierOn I f_cram θ‖ ^ 2) :=
        intervalIntegral.integral_mono_on huv
          (hc_raw.intervalIntegrable (μ := volume) _ _)
          ((hc_l.add hc_c).intervalIntegrable (μ := volume) _ _)
          (fun θ _ => hpt θ)
    _ = 2 * (∫ θ in u..(u + 1 / (B : ℝ)), ‖fourierOn I f_lead θ‖ ^ 2) +
        2 * (∫ θ in u..(u + 1 / (B : ℝ)), ‖fourierOn I f_cram θ‖ ^ 2) := by
        rw [intervalIntegral.integral_add
              (hc_l.intervalIntegrable (μ := volume) _ _)
              (hc_c.intervalIntegrable (μ := volume) _ _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ ≤ 2 * ((1 / 16 : ℝ) * (N : ℝ) ^ (1 - ρ / 20)) +
        2 * ((1 / 16 : ℝ) * (N : ℝ) ^ (1 - ρ / 20)) := by gcongr
    _ ≤ (1 / 4 : ℝ) * (N : ℝ) ^ (1 - ρ / 20) := by
        have hp : 0 ≤ (N : ℝ) ^ (1 - ρ / 20) := Real.rpow_nonneg hN_pos.le _
        linarith only [hp]

set_option maxHeartbeats 800000 in
/-- Master unified deep-cell bridge for `chenRawCramerDefect`:
strips `paperPreSieve`, Farey smoothing `E₀`, `vonMangoldt`, AND `tripleLambda`, reducing
the deep-minor-arc cell `L²` bound for BOTH `tri = false` and `tri = true` purely to
`CramerDeepCellBound N a`. -/
theorem chen_cramer_deep_cells_of_cramer_only :
    ∃ A_pre : ℝ, 0 < A_pre ∧ ∀ {a : ℝ}, 0 < a → a ≤ A_pre →
      ∀ᶠ N : ℕ in atTop,
        CramerDeepCellBound N a →
        ∀ tri pre : Bool,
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
  obtain ⟨A_raw, hA_raw, hdeep⟩ := chen_cramer_deep_cells_of_raw_model
  refine ⟨min A_raw (1 / 40200), lt_min hA_raw (by norm_num), ?_⟩
  intro a ha ha_top
  filter_upwards [
    hdeep ha (ha_top.trans (min_le_left _ _)),
    raw_model_deep_of_cramer_only ha (ha_top.trans (min_le_right _ _))]
    with N hdeepN hrawN
  intro hcram tri pre
  exact hdeepN tri pre (hrawN hcram tri)

/-- Balanced shell core of `roughMangle N P * roughTail P` where BOTH multiplicative factors
exceed `U_bal` (e.g. `U_bal = ⌊N^(1/2 - 2 * a^3)⌋₊`, restricting both factors to
`(N^(1/2 - 2 * a^3), N^(1/2 + 2 * a^3)]`). -/
def balancedRoughConv (N P U_bal : ℕ) (n : ℕ) : ℝ :=
  ∑ p ∈ n.divisorsAntidiagonal,
    if U_bal < p.1 ∧ U_bal < p.2 then roughMangle N P p.1 * roughTail P p.2 else 0

/-- Exact 3-way split of `roughMangle N P * roughTail P` into two asymmetric `convBand` pieces
plus `balancedRoughConv N P U_bal`. -/
theorem rough_conv_split_balanced {N P U_bal : ℕ} (hN : 1 < N) (hP : 1 ≤ P) (n : ℕ) :
    (roughMangle N P * roughTail P) n =
      convBand P U_bal (roughMangle N P) (roughTail P) n +
      convBand P U_bal (roughTail P) (fun d => if U_bal < d then roughMangle N P d else 0) n +
      balancedRoughConv N P U_bal n := by
  obtain ⟨hM_zero, hT_zero, _, _⟩ := rough_coeff_bounds (N := N) (P := P) (T := P - 1) hN (by omega)
  have hswap_mem : ∀ {p : ℕ × ℕ}, p ∈ n.divisorsAntidiagonal → p.swap ∈ n.divisorsAntidiagonal := by
    intro p hp
    obtain ⟨hmk, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    exact Nat.mem_divisorsAntidiagonal.mpr ⟨by dsimp [Prod.swap]; rw [mul_comm]; exact hmk, hn0⟩
  have hswap : convBand P U_bal (roughTail P) (fun d => if U_bal < d then roughMangle N P d else 0) n =
      ∑ p ∈ n.divisorsAntidiagonal,
        if U_bal < p.1 ∧ P ≤ p.2 ∧ p.2 ≤ U_bal then roughMangle N P p.1 * roughTail P p.2 else 0 := by
    unfold convBand
    refine sum_bij (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · intro p hp; exact hswap_mem hp
    · intro p₁ _ p₂ _ heq; exact Prod.swap_injective heq
    · intro p hp; exact ⟨p.swap, hswap_mem hp, Prod.swap_swap p⟩
    · intro p _
      dsimp only [Prod.swap]
      by_cases h1 : P ≤ p.1 ∧ p.1 ≤ U_bal <;> by_cases h2 : U_bal < p.2
      · simp [h1, h2, mul_comm]
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
  rw [ArithmeticFunction.mul_apply, hswap]
  unfold convBand balancedRoughConv
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  by_cases hdP : P ≤ p.1
  · by_cases hkP : P ≤ p.2
    · by_cases hdU : p.1 ≤ U_bal
      · have hnot1 : ¬ U_bal < p.1 := not_lt_of_ge hdU
        simp [hdP, hdU, hnot1]
      · have hgt1 : U_bal < p.1 := lt_of_not_ge hdU
        by_cases hkU : p.2 ≤ U_bal
        · have hnot2 : ¬ U_bal < p.2 := not_lt_of_ge hkU
          simp [hdU, hgt1, hkP, hkU, hnot2]
        · have hgt2 : U_bal < p.2 := lt_of_not_ge hkU
          simp [hdU, hgt1, hkU, hgt2]
    · have hk0 : roughTail P p.2 = 0 := hT_zero p.2 (by omega)
      simp [hk0]
  · have hd0 : roughMangle N P p.1 = 0 := hM_zero p.1 (by omega)
    simp [hd0]

/-- Unconditional deep-cell `L²` bound on every subinterval `Ioc x N` (`x ≤ N`) for the entire
asymmetric part `(roughMangle N P * roughTail P) - balancedRoughConv N P ⌊N^(1/2 - 2 * a^3)⌋₊`
of `cramer P`'s logarithmic convolution. -/
theorem asymmetric_rough_conv_deep_cell_le {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 40200) :
    ∀ᶠ N : ℕ in atTop,
      let ρ := a ^ 3
      let g := ⌊(N : ℝ) ^ (ρ / 100)⌋₊
      let P := ⌈(N : ℝ) ^ a⌉₊
      let U_bal := ⌊(N : ℝ) ^ (1 / 2 - 2 * ρ)⌋₊
      let Q := ⌈(N : ℝ) ^ (15 * ρ)⌉₊
      let A := ⌊(N : ℝ) ^ (1 / 2 - 25 * ρ)⌋₊
      let B := chenRootBlock N
      ∀ x ≤ N, ∀ u : ℝ,
        (∀ θ ∈ Set.Icc u (u + 1 / (B : ℝ)), ∀ q ∈ Icc 1 Q, ∀ b : ℤ,
          1 / ((q : ℝ) * ((2 * A : ℕ) : ℝ)) < |θ - (b : ℝ) / (q : ℝ)|) →
        (∫ θ in u..(u + 1 / (B : ℝ)),
          ‖fourierOn (Ioc x N)
            (fun n => (((roughMangle N P * roughTail P) n - balancedRoughConv N P U_bal n : ℝ) : ℂ)) θ‖ ^ 2) ≤
          64 * (N : ℝ) / (g : ℝ) ^ 38 := by
  filter_upwards [bilinear_band_deep_cell_le ha ha', eventually_ge_atTop (16 : ℕ)] with N hband hN
  dsimp only
  let ρ := a ^ 3
  let g := ⌊(N : ℝ) ^ (ρ / 100)⌋₊
  let P := ⌈(N : ℝ) ^ a⌉₊
  let U_bal := ⌊(N : ℝ) ^ (1 / 2 - 2 * ρ)⌋₊
  let Q := ⌈(N : ℝ) ^ (15 * ρ)⌉₊
  let A := ⌊(N : ℝ) ^ (1 / 2 - 25 * ρ)⌋₊
  let B := chenRootBlock N
  intro x hxN u hcell
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hBr_pos : (0 : ℝ) < B :=
    by exact_mod_cast (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hN_pos _) : 0 < B)
  have huv : u ≤ u + 1 / (B : ℝ) := by linarith only [one_div_pos.mpr hBr_pos]
  have hP_ge1 : 1 ≤ P := Nat.one_le_ceil_iff.mpr (Real.rpow_pos_of_pos hN_pos a)
  have hP_lo : (N : ℝ) ^ (2 * ρ) ≤ (P : ℝ) := by
    have h2ρ_le_a : 2 * ρ ≤ a := by
      have ha2 : a ^ 2 ≤ 1 / 4 := (pow_le_pow_left₀ ha.le ha' 2).trans (by norm_num)
      have hmul := mul_le_mul_of_nonneg_right ha2 ha.le
      dsimp [ρ]; linarith only [hmul, ha]
    exact (Real.rpow_le_rpow_of_exponent_le hN1.le h2ρ_le_a).trans (Nat.le_ceil _)
  have hU_hi : (U_bal : ℝ) ≤ (N : ℝ) ^ (1 / 2 - 2 * ρ) :=
    Nat.floor_le (Real.rpow_nonneg hN_pos.le _)
  obtain ⟨_, _, hM_le1, hT_le1⟩ := rough_coeff_bounds (N := N) (P := P) (T := P - 1) (by omega) (by omega)
  let h_trunc : ℕ → ℝ := fun d => if U_bal < d then roughMangle N P d else 0
  have hh_trunc_le1 : ∀ d, |h_trunc d| ≤ 1 := by
    intro d; dsimp [h_trunc]; split_ifs
    · exact hM_le1 d
    · norm_num
  let F₁ : ℕ → ℂ := fun n => (convBand P U_bal (roughMangle N P) (roughTail P) n : ℂ)
  let F₂ : ℕ → ℂ := fun n => (convBand P U_bal (roughTail P) h_trunc n : ℂ)
  let F_asym : ℕ → ℂ := fun n =>
    (((roughMangle N P * roughTail P) n - balancedRoughConv N P U_bal n : ℝ) : ℂ)
  have hb1 := hband P U_bal hP_lo hU_hi (roughMangle N P) (roughTail P) hM_le1 hT_le1 x hxN u hcell
  have hb2 := hband P U_bal hP_lo hU_hi (roughTail P) h_trunc hT_le1 hh_trunc_le1 x hxN u hcell
  have hpt : ∀ θ : ℝ, ‖fourierOn (Ioc x N) F_asym θ‖ ^ 2 ≤
      2 * ‖fourierOn (Ioc x N) F₁ θ‖ ^ 2 + 2 * ‖fourierOn (Ioc x N) F₂ θ‖ ^ 2 := by
    intro θ
    have hsplit : fourierOn (Ioc x N) F_asym θ =
        fourierOn (Ioc x N) F₁ θ + fourierOn (Ioc x N) F₂ θ := by
      unfold fourierOn
      rw [← sum_add_distrib]
      refine sum_congr rfl fun n _ => ?_
      have hsp := rough_conv_split_balanced (N := N) (P := P) (U_bal := U_bal) (by omega) hP_ge1 n
      dsimp only [F_asym, F₁, F₂, h_trunc]
      rw [hsp]; push_cast; ring
    rw [hsplit]
    have h1 := norm_add_le (fourierOn (Ioc x N) F₁ θ) (fourierOn (Ioc x N) F₂ θ)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [h2, sq_nonneg (‖fourierOn (Ioc x N) F₁ θ‖ - ‖fourierOn (Ioc x N) F₂ θ‖)]
  have hc_a : Continuous (fun θ => ‖fourierOn (Ioc x N) F_asym θ‖ ^ 2) :=
    ((fourierOn_continuous _ _).norm).pow 2
  have hc1 : Continuous (fun θ => 2 * ‖fourierOn (Ioc x N) F₁ θ‖ ^ 2) :=
    continuous_const.mul (((fourierOn_continuous _ F₁).norm).pow 2)
  have hc2 : Continuous (fun θ => 2 * ‖fourierOn (Ioc x N) F₂ θ‖ ^ 2) :=
    continuous_const.mul (((fourierOn_continuous _ F₂).norm).pow 2)
  calc
    (∫ θ in u..(u + 1 / (B : ℝ)), ‖fourierOn (Ioc x N) F_asym θ‖ ^ 2)
      ≤ ∫ θ in u..(u + 1 / (B : ℝ)),
          (2 * ‖fourierOn (Ioc x N) F₁ θ‖ ^ 2 + 2 * ‖fourierOn (Ioc x N) F₂ θ‖ ^ 2) :=
        intervalIntegral.integral_mono_on huv
          (hc_a.intervalIntegrable (μ := volume) _ _)
          ((hc1.add hc2).intervalIntegrable (μ := volume) _ _)
          (fun θ _ => hpt θ)
    _ = 2 * (∫ θ in u..(u + 1 / (B : ℝ)), ‖fourierOn (Ioc x N) F₁ θ‖ ^ 2) +
        2 * (∫ θ in u..(u + 1 / (B : ℝ)), ‖fourierOn (Ioc x N) F₂ θ‖ ^ 2) := by
        rw [intervalIntegral.integral_add
              (hc1.intervalIntegrable (μ := volume) _ _)
              (hc2.intervalIntegrable (μ := volume) _ _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ ≤ 2 * (16 * (N : ℝ) / (g : ℝ) ^ 38) + 2 * (16 * (N : ℝ) / (g : ℝ) ^ 38) := by gcongr
    _ = 64 * (N : ℝ) / (g : ℝ) ^ 38 := by ring

end

end ChenMainSieve.DensityEstimates
