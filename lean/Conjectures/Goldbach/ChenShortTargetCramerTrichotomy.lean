import Conjectures.Goldbach.ChenShortTargetRawDeepCells
import Conjectures.Goldbach.ChenShortTargetBalancedCells
import Batteries.Tactic.OpenPrivate

/-!
Unconditional deep-minor-arc cell `L²` bounds for the prime part and the medium-`minFac`
composite part (`P ≤ n.minFac ≤ ⌊N^(2/5)⌋₊`) of `cramer P`, reducing `CramerDeepCellBound N a`
(and hence BOTH `tri = false` and `tri = true` branches of `chenRawCramerDefect`) purely to
the balanced prime-pair prefix cell estimate `BalancedPrimePairDeepCellBound N a`
(`docs/chen-short-target-balanced-rough-cells.md`, Equation (1)):

1. `cramer_eq_trichotomy_sum`: on `Ioc (N / 2) N`, decomposes `cramer P n` via `no_small_prime_iff`
   into `modelNorm (P - 1) * (indPrime n + indMed P U n + indBal U n)`.
2. `indPrime_deep_cell_le`: unconditional `64 * N / g^10` deep-cell `L²` bound for `indPrime`
   via `vonMangoldt_and_primeWeight_interval_deep_cell_le` and `increasing_weight_cell_L2_le`.
3. `indMed_deep_cell_le`: unconditional `160 * N / g^11` deep-cell `L²` bound for `indMed P U`
   (`U = ⌊N^(2/5)⌋₊`) by subdividing each dyadic shell `[2^r, 2^(r+1))` into `G = g^12` fine
   sub-blocks, bounding off-diagonal factorizations with `bilinear_cell_log_saving` and diagonal
   collisions (`≤ 8 * N / g^11` integers) with `fourierOn_real_cell_L2_le`.
4. `cramer_deep_cell_of_balanced_prime_pairs` & `chen_cramer_deep_cells_of_balanced_prime_pairs`:
   reduces `CramerDeepCellBound N a` and the full presieved `chenRawCramerDefect` deep-cell
   bound unconditionally to `BalancedPrimePairDeepCellBound N a`.
-/

namespace ChenMainSieve.DensityEstimates

open Filter Finset MeasureTheory
open scoped BigOperators Classical
open Conjectures.Goldbach.AnalyticLargeSieve_aux (Ex Ex_add Ex_int)
open GoldbachBeaumontCompletion (reducedRational reducedRational_cast)
open private betaDepth cramer cramer_bounds cramer_normalization_limit fourierOn modelNorm
  modelNorm_mono no_small_prime_iff
  from Conjectures.Goldbach.ChenCoprimeShiftProducts

noncomputable section

/-- Prime indicator on `ℕ`. -/
def indPrime (n : ℕ) : ℝ := if n.Prime then 1 else 0

/-- Composite medium-`minFac` indicator `¬ n.Prime ∧ P ≤ n.minFac ∧ n.minFac ≤ U`. -/
def indMed (P U n : ℕ) : ℝ := if ¬ n.Prime ∧ P ≤ n.minFac ∧ n.minFac ≤ U then 1 else 0

/-- Balanced semiprime indicator `IsBalancedRough U n` (`2 ≤ n ∧ ¬ n.Prime ∧ U < n.minFac`). -/
def indBal (U n : ℕ) : ℝ :=
  if Conjectures.Goldbach.ChenBalancedCells.IsBalancedRough U n then 1 else 0

/-- Prefix deep-cell `L²` hypothesis for the balanced semiprime indicator `indBal U`
(`U = ⌊N^(2 / 5)⌋₊`, `g = ⌊N^(a^3 / 100)⌋₊`), matching Equation (1) of
`docs/chen-short-target-balanced-rough-cells.md`. -/
def BalancedPrimePairDeepCellBound (N : ℕ) (a : ℝ) : Prop :=
  let ρ := a ^ 3
  let g := ⌊(N : ℝ) ^ (ρ / 100)⌋₊
  let H := Nat.sqrt N
  let R_g := H / g ^ 2000
  let U := ⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊
  ∀ C ≤ N, ∀ (α : ℝ) (r_rat : ℚ),
    g ^ 1000 < r_rat.den →
    r_rat.den ≤ R_g →
    |α - (r_rat : ℝ)| ≤ 1 / ((r_rat.den : ℝ) * (R_g : ℝ)) →
    (∫ t in α..(α + 1 / (H : ℝ)),
      ‖∑ n ∈ Ioc 0 C, (indBal U n : ℂ) * Ex (t * (n : ℝ))‖ ^ 2) ≤
      (N : ℝ) / (g : ℝ) ^ 10

/-- Exact pointwise trichotomy of `cramer P n` for `n ≥ max 2 P` (`P ≤ U`). -/
theorem cramer_eq_trichotomy_sum {P U n : ℕ} (hn2 : 2 ≤ n) (hnP : P ≤ n) (hPU : P ≤ U) :
    cramer P n = modelNorm (P - 1) * (indPrime n + indMed P U n + indBal U n) := by
  have hcram : cramer P n = modelNorm (P - 1) * (if P ≤ n.minFac then 1 else 0) := by
    classical
    by_cases hok : ∀ p ∈ FareyBrun.primes (P - 1), ¬ p ∣ n
    · have hmin : P ≤ n.minFac := (no_small_prime_iff hn2).mp hok
      rw [cramer, ite_eq_left hok, ite_eq_left hmin]
      simp [modelNorm]
    · have hmin : ¬ P ≤ n.minFac := fun h => hok ((no_small_prime_iff hn2).mpr h)
      rw [cramer, ite_eq_right hok, ite_eq_right hmin]
      simp [modelNorm]
  rw [hcram]
  congr 1
  unfold indPrime indMed indBal Conjectures.Goldbach.ChenBalancedCells.IsBalancedRough
  by_cases hpr : n.Prime
  · simp [hpr, hnP]
  · by_cases hmin : P ≤ n.minFac
    · by_cases hmU : n.minFac ≤ U
      · have hnot_gt : ¬ U < n.minFac := not_lt_of_ge hmU
        simp [hpr, hmin, hmU, hnot_gt]
      · have hgt : U < n.minFac := lt_of_not_ge hmU
        simp [hpr, hn2, hmin, hmU, hgt]
    · have hnot_gt : ¬ U < n.minFac := fun hgt => hmin (hPU.trans hgt.le)
      simp [hpr, hmin, hnot_gt]

private lemma E_eq_Ex_tri (x : ℝ) : GoldbachBeaumontBilinear.E x = Ex x := by
  unfold GoldbachBeaumontBilinear.E Ex
  congr 1

private lemma fourierOn_sub_int_tri (I : Finset ℕ) (f : ℕ → ℂ) (θ : ℝ) (k : ℤ) :
    fourierOn I f (θ - (k : ℝ)) = fourierOn I f θ := by
  unfold fourierOn
  refine sum_congr rfl fun n _ => ?_
  congr 1
  have hsplit : θ * (n : ℝ) = (θ - (k : ℝ)) * (n : ℝ) + ((k * (n : ℤ) : ℤ) : ℝ) := by
    push_cast; ring
  rw [hsplit, Ex_add, Ex_int, mul_one]

private lemma fourierOn_Ioc_eq_prefixPoly_sub_tri {x N : ℕ} (hxN : x ≤ N) (c : ℕ → ℂ) (t : ℝ) :
    fourierOn (Ioc x N) c t =
      GoldbachBeaumontHigh.prefixPoly N c t - GoldbachBeaumontHigh.prefixPoly x c t := by
  have hdisj : Disjoint (range (x + 1)) (Ioc x N) := by
    refine Finset.disjoint_left.mpr fun n hn1 hn2 => ?_
    have h1 := mem_range.mp hn1
    have h2 := (mem_Ioc.mp hn2).1
    omega
  have hunion : range (x + 1) ∪ Ioc x N = range (N + 1) := by
    ext n; simp only [mem_union, mem_range, mem_Ioc]; omega
  unfold GoldbachBeaumontHigh.prefixPoly fourierOn
  rw [← hunion, sum_union hdisj, add_sub_cancel_left]
  refine sum_congr rfl fun n _ => ?_
  rw [E_eq_Ex_tri]

private lemma log2_nat_add_one_le_four_log_tri {N : ℕ} (hN : 4 ≤ N) :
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
/-- Unconditional `64 * N / g^10` deep-cell `L²` bound for the unweighted prime indicator
`indPrime` on `Ioc (N / 2) N` under the `(Q, A)` presieve separation. -/
theorem indPrime_deep_cell_le {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 40200) :
    ∀ᶠ N : ℕ in atTop,
      let ρ := a ^ 3
      let g := ⌊(N : ℝ) ^ (ρ / 100)⌋₊
      let Q := ⌈(N : ℝ) ^ (15 * ρ)⌉₊
      let A := ⌊(N : ℝ) ^ (1 / 2 - 25 * ρ)⌋₊
      let B := chenRootBlock N
      let I := Ioc (N / 2) N
      ∀ u : ℝ,
        (∀ θ ∈ Set.Icc u (u + 1 / (B : ℝ)), ∀ q ∈ Icc 1 Q, ∀ b : ℤ,
          1 / ((q : ℝ) * ((2 * A : ℕ) : ℝ)) < |θ - (b : ℝ) / (q : ℝ)|) →
        (∫ θ in u..(u + 1 / (B : ℝ)), ‖fourierOn I (fun n => (indPrime n : ℂ)) θ‖ ^ 2) ≤
          64 * (N : ℝ) / (g : ℝ) ^ 10 := by
  let ρ := a ^ 3
  let δ₀ := ρ / 100
  have hρ : 0 < ρ := pow_pos ha 3
  have hρ_le : ρ ≤ 1 / 1000000 := (pow_le_pow_left₀ ha.le ha' 3).trans (by norm_num)
  have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; positivity
  have hδ₀_hi : 5000 * δ₀ ≤ 1 / 8 := by dsimp [δ₀]; linarith only [hρ_le]
  filter_upwards [
    Conjectures.Goldbach.ChenMangoldtCells.vonMangoldt_and_primeWeight_interval_deep_cell_le hδ₀ hδ₀_hi,
    ((tendsto_rpow_atTop hδ₀).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 4,
    ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 16,
    ((tendsto_rpow_atTop (show 0 < 5 * ρ by positivity)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 16,
    ((tendsto_rpow_atTop (show 0 < 1 / 2 - 25 * ρ by linarith only [hρ_le])).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 4,
    eventually_ge_atTop (16 : ℕ)]
    with N hvp hg4 hN12 hN5ρ hNA hN
  dsimp only
  change (4 : ℝ) ≤ (N : ℝ) ^ δ₀ at hg4
  change (16 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) at hN12
  change (16 : ℝ) ≤ (N : ℝ) ^ (5 * ρ) at hN5ρ
  change (4 : ℝ) ≤ (N : ℝ) ^ (1 / 2 - 25 * ρ) at hNA
  obtain ⟨g, hg_def⟩ : ∃ y : ℕ, y = ⌊(N : ℝ) ^ δ₀⌋₊ := ⟨_, rfl⟩
  obtain ⟨Q_g, hQg_def⟩ : ∃ y : ℕ, y = g ^ 1000 := ⟨_, rfl⟩
  obtain ⟨H, hH_def⟩ : ∃ y : ℕ, y = Nat.sqrt N := ⟨_, rfl⟩
  obtain ⟨R_g, hRg_def⟩ : ∃ y : ℕ, y = H / g ^ 2000 := ⟨_, rfl⟩
  obtain ⟨Q, hQ_def⟩ : ∃ y : ℕ, y = ⌈(N : ℝ) ^ (15 * ρ)⌉₊ := ⟨_, rfl⟩
  obtain ⟨A, hA_def⟩ : ∃ y : ℕ, y = ⌊(N : ℝ) ^ (1 / 2 - 25 * ρ)⌋₊ := ⟨_, rfl⟩
  obtain ⟨B, hB_def⟩ : ∃ y : ℕ, y = chenRootBlock N := ⟨_, rfl⟩
  rw [← hg_def, ← hQ_def, ← hA_def, ← hB_def]
  have hB_def' : B = ⌈(N : ℝ) ^ (1 / 2 : ℝ)⌉₊ := hB_def
  dsimp only at hvp
  rw [← hg_def, ← hQg_def, ← hH_def, ← hRg_def, ← hB_def'] at hvp
  intro u hcell
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hg_ge1 : 1 ≤ g := by
    rw [hg_def]; exact (Nat.one_le_floor_iff _).mpr (by linarith only [hg4])
  have hg_pos : 0 < g := hg_ge1
  have hgr_pos : (0 : ℝ) < g := by exact_mod_cast hg_pos
  have hg_le : (g : ℝ) ≤ (N : ℝ) ^ δ₀ := by
    rw [hg_def]; exact Nat.floor_le (Real.rpow_nonneg hN_pos.le δ₀)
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
    have hm5 : 16 * (N : ℝ) ^ (1 / 2 - 25 * ρ) ≤ (N : ℝ) ^ (5 * ρ) * (N : ℝ) ^ (1 / 2 - 25 * ρ) :=
      mul_le_mul_of_nonneg_right hN5ρ (Real.rpow_nonneg hN_pos.le _)
    have hr : ((2 * A : ℕ) : ℝ) ≤ (R_g : ℝ) := by
      push_cast; linarith only [hA_le, hNA, hRg1_lo, hm5]
    exact_mod_cast hr
  have hB_pos : 0 < B := by rw [hB_def']; exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hN_pos _)
  have hBr_pos : (0 : ℝ) < B := by exact_mod_cast hB_pos
  have huv : u ≤ u + 1 / (B : ℝ) := by linarith only [one_div_pos.mpr hBr_pos]
  have hu_mem : u ∈ Set.Icc u (u + 1 / (B : ℝ)) := ⟨le_rfl, huv⟩
  have hsep_u : ∀ q ∈ Icc 1 Q_g, ∀ b : ℤ, 1 / ((q : ℝ) * (R_g : ℝ)) < |u - (b : ℝ) / (q : ℝ)| := by
    intro q hq b
    obtain ⟨hq1, hq_hi⟩ := mem_Icc.mp hq
    have h1 := hcell u hu_mem q (mem_Icc.mpr ⟨hq1, hq_hi.trans hQg_le_Q⟩) b
    refine lt_of_le_of_lt ?_ h1
    have hqr_pos : (0 : ℝ) < q := by exact_mod_cast hq1
    have h2Ar_pos : (0 : ℝ) < (2 * A : ℕ) := by exact_mod_cast (by omega : 0 < 2 * A)
    exact one_div_le_one_div_of_le (mul_pos hqr_pos h2Ar_pos)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast h2A_le_Rg) hqr_pos.le)
  -- Remove `log n` from `primeWeight n` on `I = Ioc (N / 2) N` via `w_log n = 1 - (log n)⁻¹`
  let pw : ℕ → ℂ := fun n => (Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeWeight n : ℂ)
  let w_log : ℕ → ℝ := fun n => 1 - (Real.log (n : ℝ))⁻¹
  let I := Ioc (N / 2) N
  have hpw_cell : ∀ x ≤ N,
      (∫ θ in u..(u + 1 / (B : ℝ)), ‖fourierOn (Ioc x N) pw θ‖ ^ 2) ≤
      16 * (N : ℝ) / (g : ℝ) ^ 10 := fun x hxN => (hvp u hsep_u x hxN).2
  have hlogn_ge1 : ∀ n : ℕ, N / 2 < n → 1 ≤ Real.log (n : ℝ) := by
    intro n hn_gt
    have hn3 : 3 ≤ n := by omega
    apply Real.exp_le_exp.mp
    rw [Real.exp_log (by exact_mod_cast (by omega : 0 < n))]
    exact Real.exp_one_lt_three.le.trans (by exact_mod_cast hn3)
  have hw_nn : ∀ n ∈ Set.Ioc (N / 2) N, 0 ≤ w_log n := fun n hn =>
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (hlogn_ge1 n hn.1))
  have hw_mono : MonotoneOn w_log (Set.Ioc (N / 2) N) := by
    intro n hn m _ hnm
    apply sub_le_sub_left
    have hl1 := hlogn_ge1 n hn.1
    exact inv_anti₀ (zero_lt_one.trans_le hl1)
      (Real.log_le_log (by exact_mod_cast (by have := hn.1; omega : 0 < n)) (by exact_mod_cast hnm))
  have hwN_le1 : w_log N ≤ 1 :=
    sub_le_self 1 (inv_nonneg.mpr (zero_le_one.trans (hlogn_ge1 N (by omega))))
  have hwN_nn : 0 ≤ w_log N := hw_nn N ⟨by omega, le_rfl⟩
  have hw_cell :
      (∫ θ in u..(u + 1 / (B : ℝ)), ‖fourierOn I (fun n => (w_log n : ℂ) * pw n) θ‖ ^ 2) ≤
      16 * (N : ℝ) / (g : ℝ) ^ 10 := by
    have hab := increasing_weight_cell_L2_le (by omega : N / 2 < N) w_log pw
      hw_nn hw_mono huv (fun i _ hiN => hpw_cell i hiN)
    refine hab.trans ?_
    have hsq : (w_log N) ^ 2 ≤ 1 := by nlinarith only [hwN_nn, hwN_le1]
    calc
      (w_log N) ^ 2 * (16 * (N : ℝ) / (g : ℝ) ^ 10)
        ≤ 1 * (16 * (N : ℝ) / (g : ℝ) ^ 10) := mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = 16 * (N : ℝ) / (g : ℝ) ^ 10 := one_mul _
  have hpt : ∀ θ : ℝ, ‖fourierOn I (fun n => (indPrime n : ℂ)) θ‖ ^ 2 ≤
      2 * ‖fourierOn I pw θ‖ ^ 2 + 2 * ‖fourierOn I (fun n => (w_log n : ℂ) * pw n) θ‖ ^ 2 := by
    intro θ
    have hsub : fourierOn I (fun n => (indPrime n : ℂ)) θ =
        fourierOn I pw θ - fourierOn I (fun n => (w_log n : ℂ) * pw n) θ := by
      unfold fourierOn
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun n hn => ?_
      have hln_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans_le (hlogn_ge1 n (mem_Ioc.mp hn).1)
      have hln_c : (Real.log (n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hln_pos.ne'
      dsimp only [indPrime, pw, w_log, Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeWeight]
      by_cases hpr : n.Prime
      · simp only [hpr, ite_true, Complex.ofReal_one, Complex.ofReal_sub, Complex.ofReal_inv]
        field_simp [hln_c]; ring
      · simp [hpr]
    rw [hsub]
    have h1 := norm_sub_le (fourierOn I pw θ) (fourierOn I (fun n => (w_log n : ℂ) * pw n) θ)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hsq0 := sq_nonneg (‖fourierOn I pw θ‖ - ‖fourierOn I (fun n => (w_log n : ℂ) * pw n) θ‖)
    have hid : (‖fourierOn I pw θ‖ + ‖fourierOn I (fun n => (w_log n : ℂ) * pw n) θ‖) ^ 2 +
        (‖fourierOn I pw θ‖ - ‖fourierOn I (fun n => (w_log n : ℂ) * pw n) θ‖) ^ 2 =
        2 * ‖fourierOn I pw θ‖ ^ 2 + 2 * ‖fourierOn I (fun n => (w_log n : ℂ) * pw n) θ‖ ^ 2 := by ring
    linarith only [h2, hsq0, hid]
  have hc_ind : Continuous (fun θ => ‖fourierOn I (fun n => (indPrime n : ℂ)) θ‖ ^ 2) :=
    ((fourierOn_continuous I _).norm).pow 2
  have hc1 : Continuous (fun θ => 2 * ‖fourierOn I pw θ‖ ^ 2) :=
    continuous_const.mul (((fourierOn_continuous I pw).norm).pow 2)
  have hc2 : Continuous (fun θ => 2 * ‖fourierOn I (fun n => (w_log n : ℂ) * pw n) θ‖ ^ 2) :=
    continuous_const.mul (((fourierOn_continuous I _).norm).pow 2)
  have hpw_I := hpw_cell (N / 2) (Nat.div_le_self N 2)
  calc
    (∫ θ in u..(u + 1 / (B : ℝ)), ‖fourierOn I (fun n => (indPrime n : ℂ)) θ‖ ^ 2)
      ≤ ∫ θ in u..(u + 1 / (B : ℝ)),
          (2 * ‖fourierOn I pw θ‖ ^ 2 + 2 * ‖fourierOn I (fun n => (w_log n : ℂ) * pw n) θ‖ ^ 2) :=
        intervalIntegral.integral_mono_on huv
          (hc_ind.intervalIntegrable (μ := volume) _ _)
          ((hc1.add hc2).intervalIntegrable (μ := volume) _ _)
          (fun θ _ => hpt θ)
    _ = 2 * (∫ θ in u..(u + 1 / (B : ℝ)), ‖fourierOn I pw θ‖ ^ 2) +
        2 * (∫ θ in u..(u + 1 / (B : ℝ)), ‖fourierOn I (fun n => (w_log n : ℂ) * pw n) θ‖ ^ 2) := by
        rw [intervalIntegral.integral_add
              (hc1.intervalIntegrable (μ := volume) _ _)
              (hc2.intervalIntegrable (μ := volume) _ _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ ≤ 2 * (16 * (N : ℝ) / (g : ℝ) ^ 10) + 2 * (16 * (N : ℝ) / (g : ℝ) ^ 10) := by gcongr
    _ = 64 * (N : ℝ) / (g : ℝ) ^ 10 := by ring

/-- Fine sub-block left endpoint inside `[2^r, 2^(r+1))`. -/
private def medLo (G r s : ℕ) : ℕ := 2 ^ r + s * (2 ^ r / G + 1)

/-- Fine sub-block width inside `[2^r, 2^(r+1))`. -/
private def medWid (G r s : ℕ) : ℕ :=
  min (2 ^ r + 2 ^ r) (2 ^ r + (s + 1) * (2 ^ r / G + 1)) - medLo G r s

/-- Fine sub-block `Ico (medLo G r s) (medLo G r s + medWid G r s) ⊆ [2^r, 2^(r+1))`. -/
private def medBlock (G r s : ℕ) : Finset ℕ :=
  Ico (medLo G r s) (medLo G r s + medWid G r s)

private lemma medBlock_partition {G r m : ℕ} (hG : 0 < G) (hm : m ∈ Ico (2 ^ r) (2 ^ r + 2 ^ r)) :
    let s₀ := (m - 2 ^ r) / (2 ^ r / G + 1)
    s₀ ∈ range G ∧ m ∈ medBlock G r s₀ ∧
      ∀ s, s ≠ s₀ → m ∉ medBlock G r s := by
  obtain ⟨hm_lo, hm_hi⟩ := mem_Ico.mp hm
  let M := 2 ^ r
  let L := M / G + 1
  have hL_pos : 0 < L := Nat.succ_pos _
  let s₀ := (m - M) / L
  have hM_lt_GL : M < G * L := Nat.lt_mul_div_succ M hG
  have hs₀_lt : s₀ < G := (Nat.div_lt_iff_lt_mul hL_pos).mpr (by omega)
  have hdiv_lo : s₀ * L ≤ m - M := by
    rw [mul_comm]; exact Nat.mul_div_le (m - M) L
  have hdiv_hi : m - M < (s₀ + 1) * L := by
    have h := Nat.lt_mul_div_succ (m - M) hL_pos
    rwa [mul_comm] at h
  have hm_in : m ∈ medBlock G r s₀ := by
    unfold medBlock medLo medWid
    change m ∈ Ico (M + s₀ * L) ((M + s₀ * L) + (min (M + M) (M + (s₀ + 1) * L) - (M + s₀ * L)))
    refine mem_Ico.mpr ⟨by omega, ?_⟩
    have hle_min : M + s₀ * L ≤ min (M + M) (M + (s₀ + 1) * L) := le_min (by omega) (by omega)
    rw [Nat.add_sub_of_le hle_min]
    exact lt_min hm_hi (by omega)
  refine ⟨mem_range.mpr hs₀_lt, hm_in, ?_⟩
  intro s hs_ne hin
  unfold medBlock medLo medWid at hin
  obtain ⟨h1, h2⟩ := mem_Ico.mp hin
  change M + s * L ≤ m at h1
  change m < (M + s * L) + (min (M + M) (M + (s + 1) * L) - (M + s * L)) at h2
  have hle_min_s : M + s * L ≤ min (M + M) (M + (s + 1) * L) := by omega
  rw [Nat.add_sub_of_le hle_min_s] at h2
  have hs_hi : m < M + (s + 1) * L := lt_of_lt_of_le h2 (min_le_right _ _)
  rcases lt_trichotomy s s₀ with hlt | rfl | hgt
  · have hstep : (s + 1) * L ≤ s₀ * L := Nat.mul_le_mul_right L hlt
    omega
  · exact hs_ne rfl
  · have hstep : (s₀ + 1) * L ≤ s * L := Nat.mul_le_mul_right L hgt
    omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1200000 in
/-- Unconditional `160 * N / g^11` deep-cell `L²` bound for the medium-`minFac` composite
indicator `indMed P U` (`P = ⌈N^a⌉₊`, `U = ⌊N^(2/5)⌋₊`, `g = ⌊N^(a^3 / 100)⌋₊`) on `Ioc (N / 2) N`. -/
theorem indMed_deep_cell_le {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 40200) :
    ∀ᶠ N : ℕ in atTop,
      let ρ := a ^ 3
      let g := ⌊(N : ℝ) ^ (ρ / 100)⌋₊
      let P := ⌈(N : ℝ) ^ a⌉₊
      let U := ⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊
      let Q := ⌈(N : ℝ) ^ (15 * ρ)⌉₊
      let A := ⌊(N : ℝ) ^ (1 / 2 - 25 * ρ)⌋₊
      let B := chenRootBlock N
      let I := Ioc (N / 2) N
      ∀ u : ℝ,
        (∀ θ ∈ Set.Icc u (u + 1 / (B : ℝ)), ∀ q ∈ Icc 1 Q, ∀ b : ℤ,
          1 / ((q : ℝ) * ((2 * A : ℕ) : ℝ)) < |θ - (b : ℝ) / (q : ℝ)|) →
        (∫ θ in u..(u + 1 / (B : ℝ)), ‖fourierOn I (fun n => (indMed P U n : ℂ)) θ‖ ^ 2) ≤
          160 * (N : ℝ) / (g : ℝ) ^ 11 := by
  let ρ := a ^ 3
  let δ₀ := ρ / 100
  have hρ : 0 < ρ := pow_pos ha 3
  have hρ_le : ρ ≤ 1 / 1000000 := (pow_le_pow_left₀ ha.le ha' 3).trans (by norm_num)
  have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; positivity
  have ha_gt_ρ : ρ < a := by
    have ha2 : a ^ 2 < 1 := by nlinarith only [ha, ha']
    have hm := mul_lt_mul_of_pos_right ha2 ha
    dsimp [ρ]; linarith only [hm]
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
    ((tendsto_rpow_atTop (show 0 < a - ρ by linarith only [ha_gt_ρ])).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 4,
    ((tendsto_rpow_atTop (show 0 < 1 / 10 - ρ by linarith only [hρ_le])).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 128,
    ((tendsto_rpow_atTop (show (0 : ℝ) < 3 / 5 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 4,
    eventually_ge_atTop (64 : ℕ)]
    with N ho_logN hg_big hN12 hN5ρ hNA hNa_gap hN10_gap hN35 hN
  dsimp only
  change (max 1000000 (16 * (1 + Real.log 64)) : ℝ) ≤ (N : ℝ) ^ δ₀ at hg_big
  change (256 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) at hN12
  change (16 : ℝ) ≤ (N : ℝ) ^ (5 * ρ) at hN5ρ
  change (4 : ℝ) ≤ (N : ℝ) ^ (1 / 2 - 25 * ρ) at hNA
  change (4 : ℝ) ≤ (N : ℝ) ^ (a - ρ) at hNa_gap
  change (128 : ℝ) ≤ (N : ℝ) ^ (1 / 10 - ρ) at hN10_gap
  change (4 : ℝ) ≤ (N : ℝ) ^ (3 / 5 : ℝ) at hN35
  obtain ⟨g, hg_def⟩ : ∃ y : ℕ, y = ⌊(N : ℝ) ^ δ₀⌋₊ := ⟨_, rfl⟩
  obtain ⟨G, hG_def⟩ : ∃ y : ℕ, y = g ^ 12 := ⟨_, rfl⟩
  obtain ⟨Q_g, hQg_def⟩ : ∃ y : ℕ, y = g ^ 1000 := ⟨_, rfl⟩
  obtain ⟨H, hH_def⟩ : ∃ y : ℕ, y = Nat.sqrt N := ⟨_, rfl⟩
  obtain ⟨R_g, hRg_def⟩ : ∃ y : ℕ, y = H / g ^ 2000 := ⟨_, rfl⟩
  obtain ⟨h_phys, hh_def⟩ : ∃ y : ℕ, y = H / 24 := ⟨_, rfl⟩
  obtain ⟨P, hP_def⟩ : ∃ y : ℕ, y = ⌈(N : ℝ) ^ a⌉₊ := ⟨_, rfl⟩
  obtain ⟨U, hU_def⟩ : ∃ y : ℕ, y = ⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊ := ⟨_, rfl⟩
  obtain ⟨Q, hQ_def⟩ : ∃ y : ℕ, y = ⌈(N : ℝ) ^ (15 * ρ)⌉₊ := ⟨_, rfl⟩
  obtain ⟨A, hA_def⟩ : ∃ y : ℕ, y = ⌊(N : ℝ) ^ (1 / 2 - 25 * ρ)⌋₊ := ⟨_, rfl⟩
  obtain ⟨B, hB_def⟩ : ∃ y : ℕ, y = chenRootBlock N := ⟨_, rfl⟩
  rw [← hg_def, ← hP_def, ← hU_def, ← hQ_def, ← hA_def, ← hB_def]
  intro u hcell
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
  have hG_pos : 0 < G := by rw [hG_def]; exact pow_pos hg_pos 12
  have hGr_pos : (0 : ℝ) < G := by exact_mod_cast hG_pos
  have hG_r : (G : ℝ) = (g : ℝ) ^ 12 := by rw [hG_def]; push_cast; rfl
  -- Basic bounds on `P`, `U`, `g`, `H`, `B`, `h_phys`, `R_g`
  have hP_lo_r : (N : ℝ) ^ a ≤ (P : ℝ) := by rw [hP_def]; exact Nat.le_ceil _
  have hP_ge2 : 2 ≤ P := by
    have hr : (4 : ℝ) ≤ (P : ℝ) := by
      calc
        (4 : ℝ) ≤ (N : ℝ) ^ (a - ρ) * 1 := by linarith only [hNa_gap]
        _ ≤ (N : ℝ) ^ (a - ρ) * (N : ℝ) ^ ρ :=
            mul_le_mul_of_nonneg_left (Real.one_le_rpow hN1.le hρ.le) (by positivity)
        _ = (N : ℝ) ^ a := by rw [← Real.rpow_add hN_pos]; congr 1; ring
        _ ≤ (P : ℝ) := hP_lo_r
    exact_mod_cast (show (2 : ℝ) ≤ P by linarith only [hr])
  have hU_le_r : (U : ℝ) ≤ (N : ℝ) ^ (2 / 5 : ℝ) := by
    rw [hU_def]; exact Nat.floor_le (Real.rpow_nonneg hN_pos.le _)
  have hPU : P ≤ U := by
    have hP_hi : (P : ℝ) < (N : ℝ) ^ a + 1 := by
      rw [hP_def]; exact Nat.ceil_lt_add_one (Real.rpow_nonneg hN_pos.le _)
    have hU_hi : (N : ℝ) ^ (2 / 5 : ℝ) - 1 < (U : ℝ) := by
      have h := Nat.lt_floor_add_one ((N : ℝ) ^ (2 / 5 : ℝ))
      rw [← hU_def] at h; linarith only [h]
    have hgap25 : (N : ℝ) ^ a + 2 ≤ (N : ℝ) ^ (2 / 5 : ℝ) := by
      have h1 : 4 * (N : ℝ) ^ a ≤ (N : ℝ) ^ (2 / 5 : ℝ) := by
        calc
          4 * (N : ℝ) ^ a ≤ (N : ℝ) ^ (1 / 10 - ρ) * (N : ℝ) ^ a :=
            mul_le_mul_of_nonneg_right (by linarith only [hN10_gap]) (by positivity)
          _ = (N : ℝ) ^ (1 / 10 - ρ + a) := (Real.rpow_add hN_pos _ _).symm
          _ ≤ (N : ℝ) ^ (2 / 5 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith only [ha', hρ])
      have h2 : (1 : ℝ) ≤ (N : ℝ) ^ a := Real.one_le_rpow hN1.le ha.le
      linarith only [h1, h2]
    exact_mod_cast (show (P : ℝ) ≤ U by linarith only [hP_hi, hU_hi, hgap25])
  have hU_ne0 : U ≠ 0 := by omega
  have hU_le_N2 : U ≤ N / 2 := by
    have hr : 2 * (U : ℝ) ≤ (N : ℝ) := by
      calc
        2 * (U : ℝ) ≤ (N : ℝ) ^ (3 / 5 : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ) :=
          mul_le_mul (by linarith only [hN35]) hU_le_r (Nat.cast_nonneg _) (by positivity)
        _ = (N : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
    have hnat : 2 * U ≤ N := by exact_mod_cast hr
    omega
  have hU_le_N : U ≤ N := hU_le_N2.trans (Nat.div_le_self N 2)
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
    have hl2 := log2_nat_add_one_le_four_log_tri (by omega : 4 ≤ N)
    linarith only [hl2, hlogN_le, hg_lo]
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
  have hB_ge1 : 1 ≤ B := by
    rw [hB_def]; exact Nat.one_le_ceil_iff.mpr (Real.rpow_pos_of_pos hN_pos _)
  have hBr_pos : (0 : ℝ) < B := by exact_mod_cast hB_ge1
  have huv : u ≤ u + 1 / (B : ℝ) := by linarith only [one_div_pos.mpr hBr_pos]
  have h1B_le_1H : 1 / (B : ℝ) ≤ 1 / (H : ℝ) := one_div_le_one_div_of_le hHr_pos hH_le_B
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
      push_cast; linarith only [hA_le, hNA, hRg1_lo, hm5]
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
  -- Dirichlet approximant at `α = u - ⌊u⌋`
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
    have h1 := hcell u ⟨le_rfl, huv⟩ q hq_in ((a_num : ℤ) + k_int * (q : ℤ))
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
  -- Fine dyadic-grid decomposition of `indMed P U` into `offMed` + `diagMed`
  let S_r := Icc (Nat.log 2 P) (Nat.log 2 U)
  let RS := S_r ×ˢ range G
  let c_prime : ℕ → ℝ := fun m => if m.Prime ∧ P ≤ m ∧ m ≤ U then 1 else 0
  let b_off : ℕ × ℕ → ℕ → ℝ := fun rs k =>
    if 2 ≤ k ∧ medLo G rs.1 rs.2 + medWid G rs.1 rs.2 ≤ k.minFac then 1 else 0
  let off_rs : ℕ × ℕ → ℕ → ℂ := fun rs =>
    GoldbachBeaumontBilinear.bilinearCoefficient
      (medBlock G rs.1 rs.2) (Icc 1 (N / medLo G rs.1 rs.2))
      (fun m => (c_prime m : ℂ)) (fun k => (b_off rs k : ℂ))
  let offMed_r : ℕ → ℝ := fun n =>
    ∑ rs ∈ RS, ∑ m ∈ medBlock G rs.1 rs.2, ∑ k ∈ Icc 1 (N / medLo G rs.1 rs.2),
      if m * k = n then c_prime m * b_off rs k else 0
  have hoff_eq : ∀ n : ℕ, (offMed_r n : ℂ) = ∑ rs ∈ RS, off_rs rs n := by
    intro n
    dsimp only [offMed_r, off_rs, GoldbachBeaumontBilinear.bilinearCoefficient]
    push_cast
    refine sum_congr rfl fun rs _ => sum_congr rfl fun m _ => sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  -- Key scale bounds for `r ∈ S_r`
  have hr_scales : ∀ r ∈ S_r,
      G ≤ 2 ^ r ∧ (g : ℝ) ^ 100 ≤ ((2 ^ r : ℕ) : ℝ) ∧ ((2 ^ r : ℕ) : ℝ) ≤ (U : ℝ) := by
    intro r hr
    obtain ⟨hr_lo, hr_hi⟩ := mem_Icc.mp hr
    have hP_lt_2Mr : P < 2 * 2 ^ r := by
      calc
        P < 2 ^ (Nat.log 2 P + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) P
        _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hr_lo 1)
        _ = 2 * 2 ^ r := pow_succ' 2 r
    have hP_le_2Mr : (P : ℝ) ≤ 2 * ((2 ^ r : ℕ) : ℝ) := by exact_mod_cast hP_lt_2Mr.le
    have h2g100_P : 2 * (g : ℝ) ^ 100 ≤ (P : ℝ) := by
      calc
        2 * (g : ℝ) ^ 100 ≤ (N : ℝ) ^ (a - ρ) * (N : ℝ) ^ ρ :=
          mul_le_mul (by linarith only [hNa_gap]) hg100_le (by positivity) (by positivity)
        _ = (N : ℝ) ^ a := by rw [← Real.rpow_add hN_pos]; congr 1; ring
        _ ≤ (P : ℝ) := hP_lo_r
    have hg100_Mr : (g : ℝ) ^ 100 ≤ ((2 ^ r : ℕ) : ℝ) := by linarith only [h2g100_P, hP_le_2Mr]
    have hG_le_Mr : G ≤ 2 ^ r := by
      have hG_g100 : G ≤ g ^ 100 := by
        rw [hG_def]; exact pow_le_pow_right₀ hg1 (by norm_num : 12 ≤ 100)
      have hr_cast : (G : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) :=
        (by exact_mod_cast hG_g100 : (G : ℝ) ≤ (g : ℝ) ^ 100).trans hg100_Mr
      exact_mod_cast hr_cast
    have hMr_le_U : 2 ^ r ≤ U :=
      (Nat.pow_le_pow_right (by decide) hr_hi).trans (Nat.pow_log_le_self 2 hU_ne0)
    exact ⟨hG_le_Mr, hg100_Mr, by exact_mod_cast hMr_le_U⟩
  -- 1. Off-diagonal bound via `bilinear_cell_log_saving` + `combination_energy`
  have hoff_prefix : ∀ C ≤ N,
      (∫ t in α..(α + 1 / (H : ℝ)),
        ‖GoldbachBeaumontHigh.prefixPoly C (fun n => (offMed_r n : ℂ)) t‖ ^ 2) ≤
      16 * (N : ℝ) / (g : ℝ) ^ 26 := by
    intro C hCN
    have hid_C : ∀ t : ℝ,
        GoldbachBeaumontHigh.prefixPoly C (fun n => (offMed_r n : ℂ)) t =
        ∑ rs ∈ RS, (1 : ℂ) * GoldbachBeaumontHigh.prefixPoly C (off_rs rs) t := by
      intro t
      unfold GoldbachBeaumontHigh.prefixPoly
      simp_rw [one_mul]
      rw [← sum_comm]
      refine sum_congr rfl fun n _ => ?_
      rw [hoff_eq n, sum_mul]
    have hslice_rs : ∀ rs ∈ RS,
        (∫ t in α..(α + 1 / (H : ℝ)),
          ‖GoldbachBeaumontHigh.prefixPoly C (off_rs rs) t‖ ^ 2) ≤
        4 * (N : ℝ) / (g : ℝ) ^ 52 := by
      intro rs hrs
      obtain ⟨hr, _⟩ := mem_product.mp hrs
      obtain ⟨hG_Mr, hg100_Mr, hMr_U⟩ := hr_scales rs.1 hr
      let M_r := 2 ^ rs.1
      let lo := medLo G rs.1 rs.2
      let wid := medWid G rs.1 rs.2
      by_cases hwid0 : wid = 0
      · have hzero_rs : ∀ t : ℝ, GoldbachBeaumontHigh.prefixPoly C (off_rs rs) t = 0 := by
          intro t
          unfold GoldbachBeaumontHigh.prefixPoly
          apply sum_eq_zero; intro n _
          dsimp only [off_rs, medBlock]
          change GoldbachBeaumontBilinear.bilinearCoefficient (Ico lo (lo + wid)) _ _ _ n * _ = 0
          rw [hwid0, add_zero, Ico_self]
          simp [GoldbachBeaumontBilinear.bilinearCoefficient]
        simp_rw [hzero_rs, norm_zero, zero_pow (by decide : 2 ≠ 0), intervalIntegral.integral_zero]
        positivity
      have hwid_pos : 0 < wid := Nat.pos_of_ne_zero hwid0
      have hMr_le_lo : M_r ≤ lo := Nat.le_add_right _ _
      have hlo_pos : 0 < lo := (pow_pos (by decide) rs.1).trans_le hMr_le_lo
      have hlo_lt_2Mr : lo < M_r + M_r := by
        dsimp [wid, medWid] at hwid_pos
        have h1 : lo < min (M_r + M_r) (M_r + (rs.2 + 1) * (M_r / G + 1)) :=
          Nat.lt_of_sub_pos hwid_pos
        exact lt_of_lt_of_le h1 (min_le_left _ _)
      have hwid_le_L : wid ≤ M_r / G + 1 := by
        dsimp [wid, medWid, lo, medLo]
        exact Nat.sub_le_of_le_add ((min_le_right _ _).trans_eq (by ring))
      have hL_real : ((M_r / G + 1 : ℕ) : ℝ) ≤ 2 * (M_r : ℝ) / (G : ℝ) := by
        have hd : ((M_r / G : ℕ) : ℝ) ≤ (M_r : ℝ) / (G : ℝ) := by
          rw [le_div_iff₀ hGr_pos]; exact_mod_cast Nat.div_mul_le_self M_r G
        have h1_le : (1 : ℝ) ≤ (M_r : ℝ) / (G : ℝ) :=
          (one_le_div hGr_pos).mpr (by exact_mod_cast hG_Mr)
        have h2eq : 2 * (M_r : ℝ) / (G : ℝ) = (M_r : ℝ) / (G : ℝ) + (M_r : ℝ) / (G : ℝ) := by ring
        push_cast; linarith only [hd, h1_le, h2eq]
      have hg100_lo : (g : ℝ) ^ 100 ≤ (lo : ℝ) :=
        hg100_Mr.trans (by exact_mod_cast hMr_le_lo)
      have hwid_64lo : (wid : ℝ) ≤ 64 * (lo : ℝ) := by
        have hw_nat : wid ≤ 2 * lo := by
          have hdiv_le : M_r / G ≤ M_r := Nat.div_le_self M_r G
          have hMr1 : 1 ≤ M_r := Nat.one_le_pow rs.1 2 (by decide)
          omega
        have hlo_nn : (0 : ℝ) ≤ lo := Nat.cast_nonneg _
        have hw_r : (wid : ℝ) ≤ 2 * (lo : ℝ) := by exact_mod_cast hw_nat
        linarith only [hw_r, hlo_nn]
      have hlo_g100_h : (lo : ℝ) * (g : ℝ) ^ 100 ≤ (h_phys : ℝ) := by
        have hlo_2U : (lo : ℝ) ≤ 2 * (N : ℝ) ^ (2 / 5 : ℝ) := by
          have h1 : (lo : ℝ) ≤ 2 * (M_r : ℝ) := by exact_mod_cast (by omega : lo ≤ 2 * M_r)
          linarith only [h1, hMr_U, hU_le_r]
        have h128 : 128 * ((N : ℝ) ^ (2 / 5 : ℝ) * (N : ℝ) ^ ρ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
          calc
            128 * ((N : ℝ) ^ (2 / 5 : ℝ) * (N : ℝ) ^ ρ)
              ≤ (N : ℝ) ^ (1 / 10 - ρ) * ((N : ℝ) ^ (2 / 5 : ℝ) * (N : ℝ) ^ ρ) :=
                mul_le_mul_of_nonneg_right hN10_gap (by positivity)
            _ = (N : ℝ) ^ (1 / 2 : ℝ) := by
                rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; congr 1; ring
        have hprod_le : (lo : ℝ) * (g : ℝ) ^ 100 ≤ 2 * ((N : ℝ) ^ (2 / 5 : ℝ) * (N : ℝ) ^ ρ) := by
          have hm := mul_le_mul hlo_2U hg100_le (by positivity) (by positivity)
          linarith only [hm]
        linarith only [hprod_le, h128, hh_lo]
      let Z_rs : ℝ := 4 * (N : ℝ) / (G : ℝ)
      have hcoeff_rs :
          (∑ m ∈ Ico lo (lo + wid), ‖(c_prime m : ℂ)‖ ^ 2) *
          (∑ k ∈ Icc 1 (N / lo), ‖(b_off rs k : ℂ)‖ ^ 2) ≤ Z_rs * (g : ℝ) ^ 50 := by
        have hc_le : (∑ m ∈ Ico lo (lo + wid), ‖(c_prime m : ℂ)‖ ^ 2) ≤ 2 * (M_r : ℝ) / (G : ℝ) := by
          calc
            (∑ m ∈ Ico lo (lo + wid), ‖(c_prime m : ℂ)‖ ^ 2)
              ≤ ∑ _m ∈ Ico lo (lo + wid), (1 : ℝ) := by
                refine sum_le_sum fun m _ => ?_
                dsimp [c_prime]; split_ifs <;> simp
            _ = (wid : ℝ) := by simp [sum_const, Nat.card_Ico]
            _ ≤ ((M_r / G + 1 : ℕ) : ℝ) := by exact_mod_cast hwid_le_L
            _ ≤ 2 * (M_r : ℝ) / (G : ℝ) := hL_real
        have hb_le : (∑ k ∈ Icc 1 (N / lo), ‖(b_off rs k : ℂ)‖ ^ 2) ≤ (N : ℝ) / (M_r : ℝ) := by
          have hMr_pos_r : (0 : ℝ) < M_r := by exact_mod_cast (pow_pos (by decide : 0 < 2) rs.1)
          have hdiv_Mr : ((N / lo : ℕ) : ℝ) ≤ (N : ℝ) / (M_r : ℝ) := by
            rw [le_div_iff₀ hMr_pos_r]
            calc
              ((N / lo : ℕ) : ℝ) * (M_r : ℝ) ≤ ((N / lo : ℕ) : ℝ) * (lo : ℝ) :=
                mul_le_mul_of_nonneg_left (by exact_mod_cast hMr_le_lo) (Nat.cast_nonneg _)
              _ ≤ (N : ℝ) := by exact_mod_cast Nat.div_mul_le_self N lo
          calc
            (∑ k ∈ Icc 1 (N / lo), ‖(b_off rs k : ℂ)‖ ^ 2)
              ≤ ∑ _k ∈ Icc 1 (N / lo), (1 : ℝ) := by
                refine sum_le_sum fun k _ => ?_
                dsimp [b_off]; split_ifs <;> simp
            _ = ((N / lo : ℕ) : ℝ) := by simp [sum_const, Nat.card_Icc]
            _ ≤ (N : ℝ) / (M_r : ℝ) := hdiv_Mr
        have hMr_ne : (M_r : ℝ) ≠ 0 := by positivity
        have hg50_ge1 : (1 : ℝ) ≤ (g : ℝ) ^ 50 :=
          one_le_pow₀ (by exact_mod_cast hg1 : (1 : ℝ) ≤ g)
        calc
          (∑ m ∈ Ico lo (lo + wid), ‖(c_prime m : ℂ)‖ ^ 2) *
              (∑ k ∈ Icc 1 (N / lo), ‖(b_off rs k : ℂ)‖ ^ 2)
            ≤ (2 * (M_r : ℝ) / (G : ℝ)) * ((N : ℝ) / (M_r : ℝ)) :=
              mul_le_mul hc_le hb_le (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
          _ = 2 * (N : ℝ) / (G : ℝ) := by field_simp [hMr_ne, hGr_pos.ne']
          _ ≤ Z_rs := by
              dsimp [Z_rs]
              have h4eq : 4 * (N : ℝ) / (G : ℝ) = 2 * (N : ℝ) / (G : ℝ) + 2 * ((N : ℝ) / (G : ℝ)) := by ring
              linarith only [div_pos hN_pos hGr_pos, h4eq]
          _ ≤ Z_rs * (g : ℝ) ^ 50 := le_mul_of_one_le_right (by dsimp [Z_rs]; positivity) hg50_ge1
      have hbil := GoldbachBeaumontHigh.bilinear_cell_log_saving
        (Icc 1 (N / lo)) (fun m => (c_prime m : ℂ)) (fun k => (b_off rs k : ℂ))
        C lo wid h_phys q α (1 / (H : ℝ)) (g : ℝ) Z_rs
        hlo_pos hh_pos hq_pos (by positivity) hwidth (a_num : ℤ) hcop_int happ_sq
        (by exact_mod_cast ((by norm_num : 16 ≤ 1000000).trans hg_ge))
        (by dsimp [Z_rs]; positivity) hg100_lo hg100_le_q hwid_64lo
        hlo_g100_h hq_g100_le_h hlog2q hcoeff_rs
      refine hbil.trans_eq ?_
      dsimp only [Z_rs]
      rw [hG_r]
      have hg_ne : (g : ℝ) ≠ 0 := hgr_pos.ne'
      field_simp [hg_ne]
    have hcomb := combination_energy RS (fun _ => (1 : ℂ))
      (fun rs t => GoldbachBeaumontHigh.prefixPoly C (off_rs rs) t)
      α (α + 1 / (H : ℝ)) (4 * (N : ℝ) / (g : ℝ) ^ 52)
      (by linarith only [one_div_pos.mpr hHr_pos])
      (fun rs _ => GoldbachBeaumontHigh.prefixPoly_cont C _)
      hslice_rs
    rw [intervalIntegral.integral_congr (fun t _ => by rw [hid_C t])]
    refine hcomb.trans ?_
    have hcard_Sr : (S_r.card : ℝ) ≤ 2 * (g : ℝ) := by
      have hsub : S_r ⊆ range (Nat.log 2 N + 1) := fun r hr =>
        mem_range.mpr (Nat.lt_succ_of_le ((mem_Icc.mp hr).2.trans (Nat.log_mono_right hU_le_N)))
      have hc : (S_r.card : ℝ) ≤ ((Nat.log 2 N + 1 : ℕ) : ℝ) := by
        simpa only [card_range] using (Nat.cast_le.mpr (card_le_card hsub) : (S_r.card : ℝ) ≤ _)
      linarith only [hc, hlog2_count]
    have hcard_RS : (RS.card : ℝ) ≤ 2 * (g : ℝ) ^ 13 := by
      have hc : (RS.card : ℝ) = (S_r.card : ℝ) * (G : ℝ) := by
        dsimp [RS]; rw [card_product, card_range]; push_cast; rfl
      rw [hc, hG_r]
      calc
        (S_r.card : ℝ) * (g : ℝ) ^ 12 ≤ (2 * (g : ℝ)) * (g : ℝ) ^ 12 :=
          mul_le_mul_of_nonneg_right hcard_Sr (by positivity)
        _ = 2 * (g : ℝ) ^ 13 := by ring
    have hsum1 : (∑ _rs ∈ RS, ‖(1 : ℂ)‖) = (RS.card : ℝ) := by simp [sum_const]
    rw [hsum1]
    have hsq_RS : (RS.card : ℝ) ^ 2 ≤ 4 * (g : ℝ) ^ 26 := by
      refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_RS 2).trans_eq (by ring)
    calc
      (RS.card : ℝ) ^ 2 * (4 * (N : ℝ) / (g : ℝ) ^ 52)
        ≤ (4 * (g : ℝ) ^ 26) * (4 * (N : ℝ) / (g : ℝ) ^ 52) :=
          mul_le_mul_of_nonneg_right hsq_RS (by positivity)
      _ = 16 * (N : ℝ) / (g : ℝ) ^ 26 := by
          have hg_ne : (g : ℝ) ≠ 0 := hgr_pos.ne'
          field_simp [hg_ne]; norm_num
  let I := Ioc (N / 2) N
  let F_off : ℕ → ℂ := fun n => (offMed_r n : ℂ)
  have hoff_cell :
      (∫ θ in u..(u + 1 / (B : ℝ)), ‖fourierOn I F_off θ‖ ^ 2) ≤
      64 * (N : ℝ) / (g : ℝ) ^ 26 := by
    have hchg : (∫ θ in u..(u + 1 / (B : ℝ)), ‖fourierOn I F_off θ‖ ^ 2) =
        ∫ t in α..(α + 1 / (B : ℝ)),
          ‖GoldbachBeaumontHigh.prefixPoly N F_off t - GoldbachBeaumontHigh.prefixPoly (N / 2) F_off t‖ ^ 2 := by
      have hid_θ : ∀ θ : ℝ, fourierOn I F_off θ =
          GoldbachBeaumontHigh.prefixPoly N F_off (θ - (k_int : ℝ)) -
          GoldbachBeaumontHigh.prefixPoly (N / 2) F_off (θ - (k_int : ℝ)) := fun θ => by
        rw [← fourierOn_sub_int_tri I F_off θ k_int,
            fourierOn_Ioc_eq_prefixPoly_sub_tri (Nat.div_le_self N 2)]
      calc
        (∫ θ in u..(u + 1 / (B : ℝ)), ‖fourierOn I F_off θ‖ ^ 2)
          = ∫ θ in u..(u + 1 / (B : ℝ)),
              ‖GoldbachBeaumontHigh.prefixPoly N F_off (θ - (k_int : ℝ)) -
               GoldbachBeaumontHigh.prefixPoly (N / 2) F_off (θ - (k_int : ℝ))‖ ^ 2 :=
            intervalIntegral.integral_congr fun θ _ => by rw [hid_θ θ]
        _ = ∫ t in (u - (k_int : ℝ))..(u + 1 / (B : ℝ) - (k_int : ℝ)),
              ‖GoldbachBeaumontHigh.prefixPoly N F_off t - GoldbachBeaumontHigh.prefixPoly (N / 2) F_off t‖ ^ 2 :=
            intervalIntegral.integral_comp_sub_right
              (fun t => ‖GoldbachBeaumontHigh.prefixPoly N F_off t - GoldbachBeaumontHigh.prefixPoly (N / 2) F_off t‖ ^ 2)
              (k_int : ℝ)
        _ = _ := by
            dsimp only [α]
            rw [show u + 1 / (B : ℝ) - (k_int : ℝ) = u - (k_int : ℝ) + 1 / (B : ℝ) by ring]
    rw [hchg]
    have hcN : Continuous (GoldbachBeaumontHigh.prefixPoly N F_off) :=
      GoldbachBeaumontHigh.prefixPoly_cont N F_off
    have hcN2 : Continuous (GoldbachBeaumontHigh.prefixPoly (N / 2) F_off) :=
      GoldbachBeaumontHigh.prefixPoly_cont (N / 2) F_off
    have hc_diff : Continuous (fun t =>
        ‖GoldbachBeaumontHigh.prefixPoly N F_off t - GoldbachBeaumontHigh.prefixPoly (N / 2) F_off t‖ ^ 2) :=
      ((hcN.sub hcN2).norm).pow 2
    have hc2N : Continuous (fun t => 2 * ‖GoldbachBeaumontHigh.prefixPoly N F_off t‖ ^ 2) :=
      continuous_const.mul ((hcN.norm).pow 2)
    have hc2N2 : Continuous (fun t => 2 * ‖GoldbachBeaumontHigh.prefixPoly (N / 2) F_off t‖ ^ 2) :=
      continuous_const.mul ((hcN2.norm).pow 2)
    have hmono :
        (∫ t in α..(α + 1 / (B : ℝ)),
          ‖GoldbachBeaumontHigh.prefixPoly N F_off t - GoldbachBeaumontHigh.prefixPoly (N / 2) F_off t‖ ^ 2) ≤
        ∫ t in α..(α + 1 / (H : ℝ)),
          ‖GoldbachBeaumontHigh.prefixPoly N F_off t - GoldbachBeaumontHigh.prefixPoly (N / 2) F_off t‖ ^ 2 :=
      intervalIntegral.integral_mono_interval le_rfl (by linarith only [one_div_pos.mpr hBr_pos])
        (by linarith only [h1B_le_1H])
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (hc_diff.intervalIntegrable (μ := volume) _ _)
    refine hmono.trans ?_
    have hpt_sq : ∀ t : ℝ,
        ‖GoldbachBeaumontHigh.prefixPoly N F_off t - GoldbachBeaumontHigh.prefixPoly (N / 2) F_off t‖ ^ 2 ≤
        2 * ‖GoldbachBeaumontHigh.prefixPoly N F_off t‖ ^ 2 +
        2 * ‖GoldbachBeaumontHigh.prefixPoly (N / 2) F_off t‖ ^ 2 := by
      intro t
      have h1 := norm_sub_le (GoldbachBeaumontHigh.prefixPoly N F_off t)
        (GoldbachBeaumontHigh.prefixPoly (N / 2) F_off t)
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hsq0 := sq_nonneg (‖GoldbachBeaumontHigh.prefixPoly N F_off t‖ -
        ‖GoldbachBeaumontHigh.prefixPoly (N / 2) F_off t‖)
      have hid1 : (‖GoldbachBeaumontHigh.prefixPoly N F_off t‖ +
          ‖GoldbachBeaumontHigh.prefixPoly (N / 2) F_off t‖) ^ 2 +
          (‖GoldbachBeaumontHigh.prefixPoly N F_off t‖ -
          ‖GoldbachBeaumontHigh.prefixPoly (N / 2) F_off t‖) ^ 2 =
          2 * ‖GoldbachBeaumontHigh.prefixPoly N F_off t‖ ^ 2 +
          2 * ‖GoldbachBeaumontHigh.prefixPoly (N / 2) F_off t‖ ^ 2 := by ring
      linarith only [h2, hsq0, hid1]
    have hpN := hoff_prefix N le_rfl
    have hpN2 := hoff_prefix (N / 2) (Nat.div_le_self N 2)
    calc
      (∫ t in α..(α + 1 / (H : ℝ)),
          ‖GoldbachBeaumontHigh.prefixPoly N F_off t - GoldbachBeaumontHigh.prefixPoly (N / 2) F_off t‖ ^ 2)
        ≤ ∫ t in α..(α + 1 / (H : ℝ)),
            (2 * ‖GoldbachBeaumontHigh.prefixPoly N F_off t‖ ^ 2 +
             2 * ‖GoldbachBeaumontHigh.prefixPoly (N / 2) F_off t‖ ^ 2) :=
          intervalIntegral.integral_mono_on (by linarith only [one_div_pos.mpr hHr_pos])
            (hc_diff.intervalIntegrable (μ := volume) _ _)
            ((hc2N.add hc2N2).intervalIntegrable (μ := volume) _ _)
            (fun t _ => hpt_sq t)
      _ = 2 * (∫ t in α..(α + 1 / (H : ℝ)), ‖GoldbachBeaumontHigh.prefixPoly N F_off t‖ ^ 2) +
          2 * (∫ t in α..(α + 1 / (H : ℝ)), ‖GoldbachBeaumontHigh.prefixPoly (N / 2) F_off t‖ ^ 2) := by
          rw [intervalIntegral.integral_add
                (hc2N.intervalIntegrable (μ := volume) _ _)
                (hc2N2.intervalIntegrable (μ := volume) _ _),
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      _ ≤ 2 * (16 * (N : ℝ) / (g : ℝ) ^ 26) + 2 * (16 * (N : ℝ) / (g : ℝ) ^ 26) := by gcongr
      _ = 64 * (N : ℝ) / (g : ℝ) ^ 26 := by ring
  -- 2. Diagonal residual `diagMed n = indMed P U n - offMed_r n` supported on `DiagSet`
  let diagMed : ℕ → ℝ := fun n => indMed P U n - offMed_r n
  let diagBlock : ℕ × ℕ → Finset ℕ := fun rs =>
    ((medBlock G rs.1 rs.2 ×ˢ medBlock G rs.1 rs.2) ×ˢ
      Icc 1 (N / (2 ^ rs.1 * 2 ^ rs.1))).image (fun pqm => pqm.1.1 * pqm.1.2 * pqm.2)
  let DiagSet : Finset ℕ := RS.biUnion diagBlock
  have hdiag_spec : ∀ n ∈ I,
      (diagMed n = 0) ∨ (diagMed n = 1 ∧ n ∈ DiagSet) := by
    intro n hn
    obtain ⟨hn_lo, hn_hi⟩ := mem_Ioc.mp hn
    have hn2 : 2 ≤ n := by omega
    -- Whenever an `(rs, m, k)` tuple in `offMed_r n` is nonzero, `m = n.minFac`, `k = n / m`,
    -- `rs.1 = Nat.log 2 m`, and `rs.2 = (m - 2^rs.1) / (2^rs.1 / G + 1)`.
    have huniq_term : ∀ rs ∈ RS, ∀ m ∈ medBlock G rs.1 rs.2,
        ∀ k ∈ Icc 1 (N / medLo G rs.1 rs.2),
        m * k = n → c_prime m * b_off rs k ≠ 0 →
        (¬ n.Prime ∧ P ≤ n.minFac ∧ n.minFac ≤ U) ∧
          m = n.minFac ∧ k = n / n.minFac ∧
          rs = (Nat.log 2 n.minFac, (n.minFac - 2 ^ (Nat.log 2 n.minFac)) / (2 ^ (Nat.log 2 n.minFac) / G + 1)) := by
      intro rs hrs m hm_blk k _ hmk hnz
      have hc_nz : c_prime m ≠ 0 := left_ne_zero_of_mul hnz
      have hb_nz : b_off rs k ≠ 0 := right_ne_zero_of_mul hnz
      have hm_pr_PU : m.Prime ∧ P ≤ m ∧ m ≤ U := by
        by_contra hnot; exact hc_nz (by simp [c_prime, hnot])
      have hk_cond : 2 ≤ k ∧ medLo G rs.1 rs.2 + medWid G rs.1 rs.2 ≤ k.minFac := by
        by_contra hnot; exact hb_nz (by simp [b_off, hnot])
      have hm_lt_end : m < medLo G rs.1 rs.2 + medWid G rs.1 rs.2 := (mem_Ico.mp hm_blk).2
      have hm_le_kmin : m ≤ k.minFac := hm_lt_end.le.trans hk_cond.2
      have hn_not_pr : ¬ n.Prime := by
        intro hpr_n
        rcases (Nat.dvd_prime hpr_n).mp ⟨k, hmk.symm⟩ with h1 | heq
        · exact hm_pr_PU.1.ne_one h1
        · subst heq
          have hm_pos := hm_pr_PU.1.pos
          have hk1 : k = 1 := Nat.eq_of_mul_eq_mul_left hm_pos (hmk.trans (mul_one m).symm)
          omega
      have hn_min_eq : n.minFac = m := by
        apply le_antisymm
        · exact Nat.minFac_le_of_dvd hm_pr_PU.1.two_le ⟨k, hmk.symm⟩
        · have hm_n_pr : n.minFac.Prime := Nat.minFac_prime (by omega)
          have hdvd_mk : n.minFac ∣ m * k := by rw [hmk]; exact Nat.minFac_dvd n
          rcases hm_n_pr.dvd_mul.mp hdvd_mk with hdm | hdk
          · exact ((Nat.prime_dvd_prime_iff_eq hm_n_pr hm_pr_PU.1).mp hdm).ge
          · exact hm_le_kmin.trans (Nat.minFac_le_of_dvd hm_n_pr.two_le hdk)
      have hk_eq : k = n / n.minFac := by
        rw [hn_min_eq, ← hmk, Nat.mul_div_cancel_left _ hm_pr_PU.1.pos]
      have hm_in_dyad : m ∈ Ico (2 ^ rs.1) (2 ^ rs.1 + 2 ^ rs.1) := by
        obtain ⟨hlo_m, hhi_m⟩ := mem_Ico.mp hm_blk
        have hlo_ge : 2 ^ rs.1 ≤ medLo G rs.1 rs.2 := Nat.le_add_right _ _
        have hwid_pos_m : 0 < medWid G rs.1 rs.2 := by omega
        have hhi_le : medLo G rs.1 rs.2 + medWid G rs.1 rs.2 ≤ 2 ^ rs.1 + 2 ^ rs.1 := by
          dsimp [medWid] at hwid_pos_m ⊢
          have hle_min : medLo G rs.1 rs.2 ≤
              min (2 ^ rs.1 + 2 ^ rs.1) (2 ^ rs.1 + (rs.2 + 1) * (2 ^ rs.1 / G + 1)) :=
            (Nat.lt_of_sub_pos hwid_pos_m).le
          rw [Nat.add_sub_of_le hle_min]
          exact min_le_left _ _
        exact mem_Ico.mpr ⟨hlo_ge.trans hlo_m, hhi_m.trans_le hhi_le⟩
      have hrs1_eq : rs.1 = Nat.log 2 m := by
        obtain ⟨hlo_d, hhi_d⟩ := mem_Ico.mp hm_in_dyad
        rw [← mul_two, ← pow_succ] at hhi_d
        exact (Nat.log_eq_of_pow_le_of_lt_pow hlo_d hhi_d).symm
      have hrs2_eq : rs.2 = (m - 2 ^ rs.1) / (2 ^ rs.1 / G + 1) := by
        by_contra hne2
        exact (medBlock_partition hG_pos hm_in_dyad).2.2 rs.2 hne2 hm_blk
      refine ⟨⟨hn_not_pr, hn_min_eq ▸ hm_pr_PU.2.1, hn_min_eq ▸ hm_pr_PU.2.2⟩,
        hn_min_eq.symm, hk_eq, ?_⟩
      ext <;> simp [hrs1_eq, hrs2_eq, hn_min_eq]
    by_cases hmed : ¬ n.Prime ∧ P ≤ n.minFac ∧ n.minFac ≤ U
    · obtain ⟨hn_npr, hP_min, hmin_U⟩ := hmed
      let p := n.minFac
      let k := n / p
      have hp_pr : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      have hpk : p * k = n := Nat.mul_div_cancel' hp_dvd
      have hk2 : 2 ≤ k := by
        by_contra hlt2
        rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
        · rw [hk0, mul_zero] at hpk; omega
        · have hk1 : k = 1 := by omega
          rw [hk1, mul_one] at hpk; exact hn_npr (hpk ▸ hp_pr)
      have hp_le_kmin : p ≤ k.minFac := by
        have hk_pr : k.minFac.Prime := Nat.minFac_prime (by omega)
        exact Nat.minFac_le_of_dvd hk_pr.two_le (dvd_trans (Nat.minFac_dvd k) ⟨p, by rw [mul_comm, hpk]⟩)
      let r₀ := Nat.log 2 p
      let s₀ := (p - 2 ^ r₀) / (2 ^ r₀ / G + 1)
      have hp_dyad : p ∈ Ico (2 ^ r₀) (2 ^ r₀ + 2 ^ r₀) := by
        refine mem_Ico.mpr ⟨Nat.pow_log_le_self 2 hp_pr.ne_zero, ?_⟩
        have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
        rwa [Nat.succ_eq_add_one, pow_add, pow_one, mul_two] at hlt
      obtain ⟨hs₀_mem, hp_blk, _⟩ := medBlock_partition hG_pos hp_dyad
      have hr₀_mem : r₀ ∈ S_r :=
        mem_Icc.mpr ⟨Nat.log_mono_right hP_min, Nat.log_mono_right hmin_U⟩
      have hrs₀_mem : (r₀, s₀) ∈ RS := mem_product.mpr ⟨hr₀_mem, hs₀_mem⟩
      have hk_in : k ∈ Icc 1 (N / medLo G r₀ s₀) := by
        have hlo_pos : 0 < medLo G r₀ s₀ :=
          (pow_pos (by decide) r₀).trans_le (Nat.le_add_right _ _)
        refine mem_Icc.mpr ⟨by omega, (Nat.le_div_iff_mul_le hlo_pos).mpr ?_⟩
        calc
          k * medLo G r₀ s₀ = medLo G r₀ s₀ * k := mul_comm _ _
          _ ≤ p * k := Nat.mul_le_mul_right k (mem_Ico.mp hp_blk).1
          _ = n := hpk
          _ ≤ N := hn_hi
      have hind1 : indMed P U n = 1 := by simp [indMed, hn_npr, hP_min, hmin_U]
      by_cases hk_off : medLo G r₀ s₀ + medWid G r₀ s₀ ≤ k.minFac
      · left
        have hoff1 : offMed_r n = 1 := by
          dsimp only [offMed_r]
          rw [sum_eq_single (r₀, s₀)]
          · rw [sum_eq_single p]
            · rw [sum_eq_single k]
              · rw [ite_eq_left hpk]
                have hc1 : c_prime p = 1 := by simp only [c_prime]; rw [ite_eq_left ⟨hp_pr, hP_min, hmin_U⟩]
                have hb1 : b_off (r₀, s₀) k = 1 := by simp [b_off, hk2, hk_off]
                rw [hc1, hb1, mul_one]
              · intro k' _ hk_ne
                have hne : p * k' ≠ n := fun he =>
                  hk_ne (Nat.eq_of_mul_eq_mul_left hp_pr.pos (he.trans hpk.symm))
                simp [hne]
              · intro hnot; exact absurd hk_in hnot
            · intro m' hm'_blk hm'_ne
              apply sum_eq_zero; intro k' hk'
              by_cases hmk' : m' * k' = n
              · rw [ite_eq_left hmk']
                by_contra hnz
                have hu := huniq_term (r₀, s₀) hrs₀_mem m' hm'_blk k' hk' hmk' hnz
                exact hm'_ne hu.2.1
              · simp [hmk']
            · intro hnot; exact absurd hp_blk hnot
          · intro rs hrs hrs_ne
            apply sum_eq_zero; intro m' hm'_blk
            apply sum_eq_zero; intro k' hk'
            by_cases hmk' : m' * k' = n
            · rw [ite_eq_left hmk']
              by_contra hnz
              have hu := huniq_term rs hrs m' hm'_blk k' hk' hmk' hnz
              exact hrs_ne hu.2.2.2
            · simp [hmk']
          · intro hnot; exact absurd hrs₀_mem hnot
        dsimp [diagMed]; rw [hind1, hoff1, sub_self]
      · right
        have hoff0 : offMed_r n = 0 := by
          dsimp only [offMed_r]
          apply sum_eq_zero; intro rs hrs
          apply sum_eq_zero; intro m' hm'_blk
          apply sum_eq_zero; intro k' hk'
          by_cases hmk' : m' * k' = n
          · rw [ite_eq_left hmk']
            by_contra hnz
            obtain ⟨_, rfl, rfl, hrs_eq⟩ := huniq_term rs hrs m' hm'_blk k' hk' hmk' hnz
            rw [hrs_eq] at hnz
            have hb_nz : b_off (r₀, s₀) k ≠ 0 := right_ne_zero_of_mul hnz
            exact hb_nz (by simp [b_off, hk_off])
          · simp [hmk']
        refine ⟨by dsimp [diagMed]; rw [hind1, hoff0, sub_zero], ?_⟩
        -- Exhibit `(p, q₀, m₀)` placing `n ∈ diagBlock (r₀, s₀) ⊆ DiagSet`
        let q₀ := k.minFac
        let m₀ := k / q₀
        have hq₀_dvd : q₀ ∣ k := Nat.minFac_dvd k
        have hq₀m₀ : q₀ * m₀ = k := Nat.mul_div_cancel' hq₀_dvd
        have hq₀_blk : q₀ ∈ medBlock G r₀ s₀ :=
          mem_Ico.mpr ⟨(mem_Ico.mp hp_blk).1.trans hp_le_kmin, lt_of_not_ge hk_off⟩
        have hm₀_pos : 1 ≤ m₀ := by
          rcases Nat.eq_zero_or_pos m₀ with hm0 | hp_m
          · rw [hm0, mul_zero] at hq₀m₀; omega
          · exact hp_m
        have hm₀_hi : m₀ ≤ N / (2 ^ r₀ * 2 ^ r₀) := by
          have h2r_pos : 0 < 2 ^ r₀ * 2 ^ r₀ := Nat.mul_pos (pow_pos (by decide) r₀) (pow_pos (by decide) r₀)
          apply (Nat.le_div_iff_mul_le h2r_pos).mpr
          have hp_ge_2r : 2 ^ r₀ ≤ p := (mem_Ico.mp hp_dyad).1
          have hq_ge_2r : 2 ^ r₀ ≤ q₀ := hp_ge_2r.trans hp_le_kmin
          calc
            m₀ * (2 ^ r₀ * 2 ^ r₀) = (2 ^ r₀ * 2 ^ r₀) * m₀ := mul_comm _ _
            _ ≤ (p * q₀) * m₀ := Nat.mul_le_mul_right m₀ (Nat.mul_le_mul hp_ge_2r hq_ge_2r)
            _ = p * (q₀ * m₀) := mul_assoc p q₀ m₀
            _ = n := by rw [hq₀m₀, hpk]
            _ ≤ N := hn_hi
        refine mem_biUnion.mpr ⟨(r₀, s₀), hrs₀_mem, mem_image.mpr ?_⟩
        refine ⟨((p, q₀), m₀), mem_product.mpr ⟨mem_product.mpr ⟨hp_blk, hq₀_blk⟩, mem_Icc.mpr ⟨hm₀_pos, hm₀_hi⟩⟩, ?_⟩
        dsimp only
        rw [mul_assoc, hq₀m₀, hpk]
    · left
      have hind0 : indMed P U n = 0 := by simp [indMed, hmed]
      have hoff0 : offMed_r n = 0 := by
        dsimp only [offMed_r]
        apply sum_eq_zero; intro rs hrs
        apply sum_eq_zero; intro m' hm'_blk
        apply sum_eq_zero; intro k' hk'
        by_cases hmk' : m' * k' = n
        · rw [ite_eq_left hmk']
          by_contra hnz
          exact hmed (huniq_term rs hrs m' hm'_blk k' hk' hmk' hnz).1
        · simp [hmk']
      dsimp [diagMed]; rw [hind0, hoff0, sub_self]
  -- Bound `DiagSet.card ≤ 8 * N / g^11` and apply `fourierOn_real_cell_L2_le`
  have hDiag_card : (DiagSet.card : ℝ) ≤ 8 * (N : ℝ) / (g : ℝ) ^ 11 := by
    have hblock_card : ∀ rs ∈ RS, ((diagBlock rs).card : ℝ) ≤ 4 * (N : ℝ) / (G : ℝ) ^ 2 := by
      intro rs hrs
      obtain ⟨hr, _⟩ := mem_product.mp hrs
      obtain ⟨hG_Mr, _, _⟩ := hr_scales rs.1 hr
      let M_r := 2 ^ rs.1
      have hMr_pos_r : (0 : ℝ) < M_r := by exact_mod_cast (pow_pos (by decide : 0 < 2) rs.1)
      have hwid_le_L : medWid G rs.1 rs.2 ≤ M_r / G + 1 := by
        dsimp [medWid, medLo]
        exact Nat.sub_le_of_le_add ((min_le_right _ _).trans_eq (by ring))
      have hmb_card : ((medBlock G rs.1 rs.2).card : ℝ) ≤ 2 * (M_r : ℝ) / (G : ℝ) := by
        have hd : ((M_r / G : ℕ) : ℝ) ≤ (M_r : ℝ) / (G : ℝ) := by
          rw [le_div_iff₀ hGr_pos]; exact_mod_cast Nat.div_mul_le_self M_r G
        have h1_le : (1 : ℝ) ≤ (M_r : ℝ) / (G : ℝ) :=
          (one_le_div hGr_pos).mpr (by exact_mod_cast hG_Mr)
        have hwc : ((medBlock G rs.1 rs.2).card : ℝ) ≤ ((M_r / G + 1 : ℕ) : ℝ) := by
          unfold medBlock; rw [Nat.card_Ico, Nat.add_sub_cancel_left]; exact_mod_cast hwid_le_L
        have h2eq : 2 * (M_r : ℝ) / (G : ℝ) = (M_r : ℝ) / (G : ℝ) + (M_r : ℝ) / (G : ℝ) := by ring
        push_cast at hwc; linarith only [hwc, hd, h1_le, h2eq]
      have hm_card : (((Icc 1 (N / (M_r * M_r))).card : ℕ) : ℝ) ≤ (N : ℝ) / (M_r : ℝ) ^ 2 := by
        rw [Nat.card_Icc, Nat.add_sub_cancel, le_div_iff₀ (pow_pos hMr_pos_r 2), sq]
        exact_mod_cast Nat.div_mul_le_self N (M_r * M_r)
      have himg : (diagBlock rs).card ≤
          (medBlock G rs.1 rs.2).card * (medBlock G rs.1 rs.2).card * (Icc 1 (N / (M_r * M_r))).card := by
        dsimp [diagBlock, M_r]
        exact card_image_le.trans (by rw [card_product, card_product])
      calc
        ((diagBlock rs).card : ℝ)
          ≤ ((medBlock G rs.1 rs.2).card : ℝ) * ((medBlock G rs.1 rs.2).card : ℝ) *
              ((Icc 1 (N / (M_r * M_r))).card : ℝ) := by exact_mod_cast himg
        _ ≤ (2 * (M_r : ℝ) / (G : ℝ)) * (2 * (M_r : ℝ) / (G : ℝ)) * ((N : ℝ) / (M_r : ℝ) ^ 2) := by
            apply mul_le_mul
            · exact mul_le_mul hmb_card hmb_card (Nat.cast_nonneg _) (by positivity)
            · exact hm_card
            · exact Nat.cast_nonneg _
            · positivity
        _ = 4 * (N : ℝ) / (G : ℝ) ^ 2 := by
            have hMr_ne : (M_r : ℝ) ≠ 0 := hMr_pos_r.ne'
            field_simp [hMr_ne, hGr_pos.ne']; norm_num
    have hbiu : (DiagSet.card : ℝ) ≤ ∑ rs ∈ RS, ((diagBlock rs).card : ℝ) := by
      exact_mod_cast card_biUnion_le
    have hcard_Sr : (S_r.card : ℝ) ≤ 2 * (g : ℝ) := by
      have hsub : S_r ⊆ range (Nat.log 2 N + 1) := fun r hr =>
        mem_range.mpr (Nat.lt_succ_of_le ((mem_Icc.mp hr).2.trans (Nat.log_mono_right hU_le_N)))
      have hc : (S_r.card : ℝ) ≤ ((Nat.log 2 N + 1 : ℕ) : ℝ) := by
        simpa only [card_range] using (Nat.cast_le.mpr (card_le_card hsub) : (S_r.card : ℝ) ≤ _)
      linarith only [hc, hlog2_count]
    have hcard_RS : (RS.card : ℝ) ≤ 2 * (g : ℝ) * (G : ℝ) := by
      have hc : (RS.card : ℝ) = (S_r.card : ℝ) * (G : ℝ) := by
        dsimp [RS]; rw [card_product, card_range]; push_cast; rfl
      rw [hc]; exact mul_le_mul_of_nonneg_right hcard_Sr hGr_pos.le
    calc
      (DiagSet.card : ℝ) ≤ ∑ rs ∈ RS, ((diagBlock rs).card : ℝ) := hbiu
      _ ≤ ∑ _rs ∈ RS, (4 * (N : ℝ) / (G : ℝ) ^ 2) := sum_le_sum hblock_card
      _ = (RS.card : ℝ) * (4 * (N : ℝ) / (G : ℝ) ^ 2) := by simp [sum_const, nsmul_eq_mul]
      _ ≤ (2 * (g : ℝ) * (G : ℝ)) * (4 * (N : ℝ) / (G : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hcard_RS (by positivity)
      _ = 8 * (N : ℝ) / (g : ℝ) ^ 11 := by
          rw [hG_r]
          have hg_ne : (g : ℝ) ≠ 0 := hgr_pos.ne'
          field_simp [hg_ne]; norm_num
  have hdiag_cell :
      (∫ θ in u..(u + 1 / (B : ℝ)), ‖fourierOn I (fun n => (diagMed n : ℂ)) θ‖ ^ 2) ≤
      16 * (N : ℝ) / (g : ℝ) ^ 11 := by
    have hI_sub : I ⊆ range (N + 1) := fun n hn => mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hn).2)
    refine (fourierOn_real_cell_L2_le hB_ge1 hI_sub diagMed u).trans ?_
    have hsum_diag : (∑ n ∈ I, (diagMed n) ^ 2) ≤ (DiagSet.card : ℝ) := by
      calc
        (∑ n ∈ I, (diagMed n) ^ 2)
          ≤ ∑ n ∈ I, if n ∈ DiagSet then (1 : ℝ) else 0 := by
            refine sum_le_sum fun n hn => ?_
            rcases hdiag_spec n hn with hz | ⟨h1, hmem⟩
            · rw [hz]; split_ifs <;> norm_num
            · rw [h1, ite_eq_left hmem]; norm_num
        _ = ((I.filter (· ∈ DiagSet)).card : ℝ) := by
            rw [← sum_filter]; simp [sum_const]
        _ ≤ (DiagSet.card : ℝ) := by
            exact_mod_cast card_le_card (fun n hn => (mem_filter.mp hn).2)
    calc
      2 * (∑ n ∈ I, (diagMed n) ^ 2) ≤ 2 * (DiagSet.card : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_diag (by norm_num)
      _ ≤ 2 * (8 * (N : ℝ) / (g : ℝ) ^ 11) :=
        mul_le_mul_of_nonneg_left hDiag_card (by norm_num)
      _ = 16 * (N : ℝ) / (g : ℝ) ^ 11 := by ring
  -- 3. Combine `offMed_r` (`64 * N / g^26`) and `diagMed` (`16 * N / g^11`)
  have hpt_med : ∀ θ : ℝ, ‖fourierOn I (fun n => (indMed P U n : ℂ)) θ‖ ^ 2 ≤
      2 * ‖fourierOn I F_off θ‖ ^ 2 + 2 * ‖fourierOn I (fun n => (diagMed n : ℂ)) θ‖ ^ 2 := by
    intro θ
    have hadd : fourierOn I (fun n => (indMed P U n : ℂ)) θ =
        fourierOn I F_off θ + fourierOn I (fun n => (diagMed n : ℂ)) θ := by
      unfold fourierOn
      rw [← sum_add_distrib]
      refine sum_congr rfl fun n _ => ?_
      dsimp only [F_off, diagMed]; push_cast; ring
    rw [hadd]
    have h1 := norm_add_le (fourierOn I F_off θ) (fourierOn I (fun n => (diagMed n : ℂ)) θ)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hsq0 := sq_nonneg (‖fourierOn I F_off θ‖ - ‖fourierOn I (fun n => (diagMed n : ℂ)) θ‖)
    have hid : (‖fourierOn I F_off θ‖ + ‖fourierOn I (fun n => (diagMed n : ℂ)) θ‖) ^ 2 +
        (‖fourierOn I F_off θ‖ - ‖fourierOn I (fun n => (diagMed n : ℂ)) θ‖) ^ 2 =
        2 * ‖fourierOn I F_off θ‖ ^ 2 + 2 * ‖fourierOn I (fun n => (diagMed n : ℂ)) θ‖ ^ 2 := by ring
    linarith only [h2, hsq0, hid]
  have hc_med : Continuous (fun θ => ‖fourierOn I (fun n => (indMed P U n : ℂ)) θ‖ ^ 2) :=
    ((fourierOn_continuous I _).norm).pow 2
  have hc_o : Continuous (fun θ => 2 * ‖fourierOn I F_off θ‖ ^ 2) :=
    continuous_const.mul (((fourierOn_continuous I F_off).norm).pow 2)
  have hc_d : Continuous (fun θ => 2 * ‖fourierOn I (fun n => (diagMed n : ℂ)) θ‖ ^ 2) :=
    continuous_const.mul (((fourierOn_continuous I _).norm).pow 2)
  have hg26_ge_g11 : (g : ℝ) ^ 11 ≤ (g : ℝ) ^ 26 :=
    pow_le_pow_right₀ (by exact_mod_cast hg1 : (1 : ℝ) ≤ g) (by norm_num : 11 ≤ 26)
  have hoff_g11 : 64 * (N : ℝ) / (g : ℝ) ^ 26 ≤ 64 * (N : ℝ) / (g : ℝ) ^ 11 :=
    div_le_div_of_nonneg_left (by positivity) (pow_pos hgr_pos 11) hg26_ge_g11
  calc
    (∫ θ in u..(u + 1 / (B : ℝ)), ‖fourierOn I (fun n => (indMed P U n : ℂ)) θ‖ ^ 2)
      ≤ ∫ θ in u..(u + 1 / (B : ℝ)),
          (2 * ‖fourierOn I F_off θ‖ ^ 2 + 2 * ‖fourierOn I (fun n => (diagMed n : ℂ)) θ‖ ^ 2) :=
        intervalIntegral.integral_mono_on huv
          (hc_med.intervalIntegrable (μ := volume) _ _)
          ((hc_o.add hc_d).intervalIntegrable (μ := volume) _ _)
          (fun θ _ => hpt_med θ)
    _ = 2 * (∫ θ in u..(u + 1 / (B : ℝ)), ‖fourierOn I F_off θ‖ ^ 2) +
        2 * (∫ θ in u..(u + 1 / (B : ℝ)), ‖fourierOn I (fun n => (diagMed n : ℂ)) θ‖ ^ 2) := by
        rw [intervalIntegral.integral_add
              (hc_o.intervalIntegrable (μ := volume) _ _)
              (hc_d.intervalIntegrable (μ := volume) _ _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ ≤ 2 * (64 * (N : ℝ) / (g : ℝ) ^ 11) + 2 * (16 * (N : ℝ) / (g : ℝ) ^ 11) :=
        add_le_add (mul_le_mul_of_nonneg_left (hoff_cell.trans hoff_g11) (by norm_num))
          (mul_le_mul_of_nonneg_left hdiag_cell (by norm_num))
    _ = 160 * (N : ℝ) / (g : ℝ) ^ 11 := by ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
/-- Reduces `CramerDeepCellBound N a` unconditionally to `BalancedPrimePairDeepCellBound N a`
by combining `cramer_eq_trichotomy_sum`, `indPrime_deep_cell_le`, and `indMed_deep_cell_le`. -/
theorem cramer_deep_cell_of_balanced_prime_pairs {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 40200) :
    ∀ᶠ N : ℕ in atTop,
      BalancedPrimePairDeepCellBound N a → CramerDeepCellBound N a := by
  let ρ := a ^ 3
  let δ₀ := ρ / 100
  have hρ : 0 < ρ := pow_pos ha 3
  have hρ_le : ρ ≤ 1 / 1000000 := (pow_le_pow_left₀ ha.le ha' 3).trans (by norm_num)
  have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; positivity
  let M_norm := (Real.exp (-Real.eulerMascheroniConstant))⁻¹ + 1
  have hM_norm_pos : 0 < M_norm := by dsimp [M_norm]; positivity
  have hnorm_lim := cramer_normalization_limit.eventually_lt_const
    (show (Real.exp (-Real.eulerMascheroniConstant))⁻¹ < M_norm by dsimp [M_norm]; linarith)
  have ho_norm_g := ((isLittleO_log_rpow_rpow_atTop 1 hδ₀).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (gt_mem_nhds (show 0 < 1 / (2 * M_norm) by positivity))
  filter_upwards [
    indPrime_deep_cell_le ha ha',
    indMed_deep_cell_le ha ha',
    hnorm_lim, ho_norm_g,
    ((tendsto_rpow_atTop hδ₀).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 4,
    ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 16,
    ((tendsto_rpow_atTop (show 0 < 5 * ρ by positivity)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 16,
    ((tendsto_rpow_atTop (show 0 < 1 / 2 - 25 * ρ by linarith only [hρ_le])).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 4,
    ((tendsto_rpow_atTop (show 0 < 1 / 10 - a by linarith only [ha'])).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 4,
    ((tendsto_rpow_atTop (show (0 : ℝ) < 3 / 5 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 4,
    ((tendsto_rpow_atTop (show 0 < 8 * δ₀ - ρ / 20 by dsimp [δ₀]; linarith only [hρ])).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop ((16 : ℝ) * 684 * 256),
    eventually_ge_atTop (16 : ℕ)]
    with N hp_cell hm_cell hnormN ho_gN hg4 hN12 hN5ρ hNA hNa10 hN35 hN_save hN
  intro hbal
  dsimp only [CramerDeepCellBound]
  obtain ⟨g, hg_def⟩ : ∃ y : ℕ, y = ⌊(N : ℝ) ^ δ₀⌋₊ := ⟨_, rfl⟩
  obtain ⟨H, hH_def⟩ : ∃ y : ℕ, y = Nat.sqrt N := ⟨_, rfl⟩
  obtain ⟨R_g, hRg_def⟩ : ∃ y : ℕ, y = H / g ^ 2000 := ⟨_, rfl⟩
  obtain ⟨P, hP_def⟩ : ∃ y : ℕ, y = ⌈(N : ℝ) ^ a⌉₊ := ⟨_, rfl⟩
  obtain ⟨U, hU_def⟩ : ∃ y : ℕ, y = ⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊ := ⟨_, rfl⟩
  obtain ⟨Q, hQ_def⟩ : ∃ y : ℕ, y = ⌈(N : ℝ) ^ (15 * ρ)⌉₊ := ⟨_, rfl⟩
  obtain ⟨A, hA_def⟩ : ∃ y : ℕ, y = ⌊(N : ℝ) ^ (1 / 2 - 25 * ρ)⌋₊ := ⟨_, rfl⟩
  obtain ⟨B, hB_def⟩ : ∃ y : ℕ, y = chenRootBlock N := ⟨_, rfl⟩
  change (4 : ℝ) ≤ (N : ℝ) ^ δ₀ at hg4
  change (16 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) at hN12
  change (16 : ℝ) ≤ (N : ℝ) ^ (5 * ρ) at hN5ρ
  change (4 : ℝ) ≤ (N : ℝ) ^ (1 / 2 - 25 * ρ) at hNA
  change (4 : ℝ) ≤ (N : ℝ) ^ (1 / 10 - a) at hNa10
  change (4 : ℝ) ≤ (N : ℝ) ^ (3 / 5 : ℝ) at hN35
  change (16 : ℝ) * 684 * 256 ≤ (N : ℝ) ^ (8 * δ₀ - ρ / 20) at hN_save
  rw [← hP_def, ← hQ_def, ← hA_def, ← hB_def]
  intro u hcell
  dsimp only at hp_cell hm_cell
  rw [← hg_def, ← hQ_def, ← hA_def, ← hB_def] at hp_cell
  rw [← hg_def, ← hP_def, ← hU_def, ← hQ_def, ← hA_def, ← hB_def] at hm_cell
  dsimp only [BalancedPrimePairDeepCellBound] at hbal
  rw [← hg_def, ← hH_def, ← hRg_def, ← hU_def] at hbal
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hg_ge1 : 1 ≤ g := by
    rw [hg_def]; exact (Nat.one_le_floor_iff _).mpr (by linarith only [hg4])
  have hg_pos : 0 < g := hg_ge1
  have hgr_pos : (0 : ℝ) < g := by exact_mod_cast hg_pos
  have hg_le : (g : ℝ) ≤ (N : ℝ) ^ δ₀ := by
    rw [hg_def]; exact Nat.floor_le (Real.rpow_nonneg hN_pos.le δ₀)
  have hg_lo : (1 / 2 : ℝ) * (N : ℝ) ^ δ₀ ≤ (g : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((N : ℝ) ^ δ₀)
    rw [← hg_def] at hlt
    linarith only [hlt, hg4]
  have hB_pos : 0 < B := by rw [hB_def]; exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hN_pos _)
  have hBr_pos : (0 : ℝ) < B := by exact_mod_cast hB_pos
  have huv : u ≤ u + 1 / (B : ℝ) := by linarith only [one_div_pos.mpr hBr_pos]
  -- Extract `indBal U` on `I = Ioc (N / 2) N` from `BalancedPrimePairDeepCellBound`
  have hH1 : 1 ≤ H := by rw [hH_def]; exact Nat.le_sqrt'.mpr (by omega)
  have hHr_pos : (0 : ℝ) < H := by exact_mod_cast hH1
  have hH_le_B : (H : ℝ) ≤ (B : ℝ) := by
    have hsq : (H : ℝ) ^ 2 ≤ (N : ℝ) := by rw [hH_def]; exact_mod_cast Nat.sqrt_le' N
    have h1 : (H : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [← Real.sqrt_sq hHr_pos.le]; exact Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_eq_rpow] at h1
    rw [hB_def]; exact h1.trans (Nat.le_ceil _)
  have h1B_le_1H : 1 / (B : ℝ) ≤ 1 / (H : ℝ) := one_div_le_one_div_of_le hHr_pos hH_le_B
  have hH_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) ≤ (H : ℝ) := by
    have hlt_r : (N : ℝ) < ((H : ℝ) + 1) ^ 2 := by
      rw [hH_def]; exact_mod_cast Nat.lt_succ_sqrt' N
    have hs := Real.sqrt_lt_sqrt hN_pos.le hlt_r
    rw [Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (H : ℝ) + 1)] at hs
    linarith only [hN12, hs]
  have hg1000_Q : g ^ 1000 ≤ Q := by
    have hr : ((g ^ 1000 : ℕ) : ℝ) ≤ (Q : ℝ) := by
      push_cast
      calc
        (g : ℝ) ^ 1000 ≤ ((N : ℝ) ^ δ₀) ^ 1000 := pow_le_pow_left₀ hgr_pos.le hg_le 1000
        _ = (N : ℝ) ^ (10 * ρ) := by
            rw [← Real.rpow_mul_natCast hN_pos.le]; congr 1; dsimp [δ₀]; ring
        _ ≤ (N : ℝ) ^ (15 * ρ) := Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith only [hρ])
        _ ≤ (Q : ℝ) := by rw [hQ_def]; exact Nat.le_ceil _
    exact_mod_cast hr
  have hA_ge1 : 1 ≤ A := by
    rw [hA_def]; exact (Nat.one_le_floor_iff _).mpr (by linarith only [hNA])
  have hA_le : (A : ℝ) ≤ (N : ℝ) ^ (1 / 2 - 25 * ρ) := by
    rw [hA_def]; exact Nat.floor_le (Real.rpow_nonneg hN_pos.le _)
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
    have hm5 : 16 * (N : ℝ) ^ (1 / 2 - 25 * ρ) ≤ (N : ℝ) ^ (5 * ρ) * (N : ℝ) ^ (1 / 2 - 25 * ρ) :=
      mul_le_mul_of_nonneg_right hN5ρ (Real.rpow_nonneg hN_pos.le _)
    have hr : ((2 * A : ℕ) : ℝ) ≤ (R_g : ℝ) := by
      push_cast; linarith only [hA_le, hNA, hRg1_lo, hm5]
    exact_mod_cast hr
  have hRg_pos : 0 < R_g := (by omega : 0 < 2 * A).trans_le h2A_le_Rg
  let k_int : ℤ := ⌊u⌋
  let α : ℝ := u - (k_int : ℝ)
  have hα_mem : α ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le u), (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one u)).le⟩
  obtain ⟨q, a_num, hq_pos, hq_le_R, _, hcop, happ⟩ :=
    GoldbachBeaumontHigh.endpoint_approximant R_g hRg_pos α hα_mem
  have hQq : g ^ 1000 < q := by
    by_contra hq_le
    have hq_in : q ∈ Icc 1 Q :=
      mem_Icc.mpr ⟨hq_pos, (Nat.le_of_not_lt hq_le).trans hg1000_Q⟩
    have h1 := hcell u ⟨le_rfl, huv⟩ q hq_in ((a_num : ℤ) + k_int * (q : ℤ))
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
  let r_rat := reducedRational a_num q hq_pos hcop
  have hrden : r_rat.den = q := rfl
  have hrcast : (r_rat : ℝ) = (a_num : ℝ) / (q : ℝ) := reducedRational_cast a_num q hq_pos hcop
  let I := Ioc (N / 2) N
  have hbal_I :
      (∫ θ in u..(u + 1 / (B : ℝ)), ‖fourierOn I (fun n => (indBal U n : ℂ)) θ‖ ^ 2) ≤
      4 * (N : ℝ) / (g : ℝ) ^ 10 := by
    have hbN := hbal N le_rfl α r_rat (by rwa [hrden]) (by rwa [hrden])
      (by simpa only [hrden, hrcast] using happ)
    have hbN2 := hbal (N / 2) (Nat.div_le_self N 2) α r_rat (by rwa [hrden]) (by rwa [hrden])
      (by simpa only [hrden, hrcast] using happ)
    have hchg : (∫ θ in u..(u + 1 / (B : ℝ)), ‖fourierOn I (fun n => (indBal U n : ℂ)) θ‖ ^ 2) =
        ∫ t in α..(α + 1 / (B : ℝ)),
          ‖fourierOn (Ioc 0 N) (fun n => (indBal U n : ℂ)) t -
           fourierOn (Ioc 0 (N / 2)) (fun n => (indBal U n : ℂ)) t‖ ^ 2 := by
      have hid_θ : ∀ θ : ℝ, fourierOn I (fun n => (indBal U n : ℂ)) θ =
          fourierOn (Ioc 0 N) (fun n => (indBal U n : ℂ)) (θ - (k_int : ℝ)) -
          fourierOn (Ioc 0 (N / 2)) (fun n => (indBal U n : ℂ)) (θ - (k_int : ℝ)) := by
        intro θ
        rw [← fourierOn_sub_int_tri I (fun n => (indBal U n : ℂ)) θ k_int]
        unfold fourierOn
        have hsub_Ioc : Ioc 0 (N / 2) ⊆ Ioc 0 N := Ioc_subset_Ioc le_rfl (Nat.div_le_self N 2)
        have hsdiff : Ioc 0 N \ Ioc 0 (N / 2) = I := by
          ext n; simp only [I, Finset.mem_sdiff, mem_Ioc]; omega
        rw [← sum_sdiff_eq_sub hsub_Ioc, hsdiff]
      calc
        (∫ θ in u..(u + 1 / (B : ℝ)), ‖fourierOn I (fun n => (indBal U n : ℂ)) θ‖ ^ 2)
          = ∫ θ in u..(u + 1 / (B : ℝ)),
              ‖fourierOn (Ioc 0 N) (fun n => (indBal U n : ℂ)) (θ - (k_int : ℝ)) -
               fourierOn (Ioc 0 (N / 2)) (fun n => (indBal U n : ℂ)) (θ - (k_int : ℝ))‖ ^ 2 :=
            intervalIntegral.integral_congr fun θ _ => by rw [hid_θ θ]
        _ = ∫ t in (u - (k_int : ℝ))..(u + 1 / (B : ℝ) - (k_int : ℝ)),
              ‖fourierOn (Ioc 0 N) (fun n => (indBal U n : ℂ)) t -
               fourierOn (Ioc 0 (N / 2)) (fun n => (indBal U n : ℂ)) t‖ ^ 2 :=
            intervalIntegral.integral_comp_sub_right
              (fun t => ‖fourierOn (Ioc 0 N) (fun n => (indBal U n : ℂ)) t -
                fourierOn (Ioc 0 (N / 2)) (fun n => (indBal U n : ℂ)) t‖ ^ 2) (k_int : ℝ)
        _ = _ := by
            dsimp only [α]
            rw [show u + 1 / (B : ℝ) - (k_int : ℝ) = u - (k_int : ℝ) + 1 / (B : ℝ) by ring]
    rw [hchg]
    have hcN : Continuous (fourierOn (Ioc 0 N) (fun n => (indBal U n : ℂ))) :=
      fourierOn_continuous _ _
    have hcN2 : Continuous (fourierOn (Ioc 0 (N / 2)) (fun n => (indBal U n : ℂ))) :=
      fourierOn_continuous _ _
    have hc_diff : Continuous (fun t =>
        ‖fourierOn (Ioc 0 N) (fun n => (indBal U n : ℂ)) t -
         fourierOn (Ioc 0 (N / 2)) (fun n => (indBal U n : ℂ)) t‖ ^ 2) :=
      ((hcN.sub hcN2).norm).pow 2
    have hc2N : Continuous (fun t => 2 * ‖fourierOn (Ioc 0 N) (fun n => (indBal U n : ℂ)) t‖ ^ 2) :=
      continuous_const.mul ((hcN.norm).pow 2)
    have hc2N2 : Continuous (fun t => 2 * ‖fourierOn (Ioc 0 (N / 2)) (fun n => (indBal U n : ℂ)) t‖ ^ 2) :=
      continuous_const.mul ((hcN2.norm).pow 2)
    have hmono :
        (∫ t in α..(α + 1 / (B : ℝ)),
          ‖fourierOn (Ioc 0 N) (fun n => (indBal U n : ℂ)) t -
           fourierOn (Ioc 0 (N / 2)) (fun n => (indBal U n : ℂ)) t‖ ^ 2) ≤
        ∫ t in α..(α + 1 / (H : ℝ)),
          ‖fourierOn (Ioc 0 N) (fun n => (indBal U n : ℂ)) t -
           fourierOn (Ioc 0 (N / 2)) (fun n => (indBal U n : ℂ)) t‖ ^ 2 :=
      intervalIntegral.integral_mono_interval le_rfl (by linarith only [one_div_pos.mpr hBr_pos])
        (by linarith only [h1B_le_1H])
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (hc_diff.intervalIntegrable (μ := volume) _ _)
    refine hmono.trans ?_
    have hpt_sq : ∀ t : ℝ,
        ‖fourierOn (Ioc 0 N) (fun n => (indBal U n : ℂ)) t -
         fourierOn (Ioc 0 (N / 2)) (fun n => (indBal U n : ℂ)) t‖ ^ 2 ≤
        2 * ‖fourierOn (Ioc 0 N) (fun n => (indBal U n : ℂ)) t‖ ^ 2 +
        2 * ‖fourierOn (Ioc 0 (N / 2)) (fun n => (indBal U n : ℂ)) t‖ ^ 2 := by
      intro t
      have h1 := norm_sub_le (fourierOn (Ioc 0 N) (fun n => (indBal U n : ℂ)) t)
        (fourierOn (Ioc 0 (N / 2)) (fun n => (indBal U n : ℂ)) t)
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hsq0 := sq_nonneg (‖fourierOn (Ioc 0 N) (fun n => (indBal U n : ℂ)) t‖ -
        ‖fourierOn (Ioc 0 (N / 2)) (fun n => (indBal U n : ℂ)) t‖)
      have hid : (‖fourierOn (Ioc 0 N) (fun n => (indBal U n : ℂ)) t‖ +
          ‖fourierOn (Ioc 0 (N / 2)) (fun n => (indBal U n : ℂ)) t‖) ^ 2 +
          (‖fourierOn (Ioc 0 N) (fun n => (indBal U n : ℂ)) t‖ -
          ‖fourierOn (Ioc 0 (N / 2)) (fun n => (indBal U n : ℂ)) t‖) ^ 2 =
          2 * ‖fourierOn (Ioc 0 N) (fun n => (indBal U n : ℂ)) t‖ ^ 2 +
          2 * ‖fourierOn (Ioc 0 (N / 2)) (fun n => (indBal U n : ℂ)) t‖ ^ 2 := by ring
      linarith only [h2, hsq0, hid]
    calc
      (∫ t in α..(α + 1 / (H : ℝ)),
          ‖fourierOn (Ioc 0 N) (fun n => (indBal U n : ℂ)) t -
           fourierOn (Ioc 0 (N / 2)) (fun n => (indBal U n : ℂ)) t‖ ^ 2)
        ≤ ∫ t in α..(α + 1 / (H : ℝ)),
            (2 * ‖fourierOn (Ioc 0 N) (fun n => (indBal U n : ℂ)) t‖ ^ 2 +
             2 * ‖fourierOn (Ioc 0 (N / 2)) (fun n => (indBal U n : ℂ)) t‖ ^ 2) :=
          intervalIntegral.integral_mono_on (by linarith only [one_div_pos.mpr hHr_pos])
            (hc_diff.intervalIntegrable (μ := volume) _ _)
            ((hc2N.add hc2N2).intervalIntegrable (μ := volume) _ _)
            (fun t _ => hpt_sq t)
      _ = 2 * (∫ t in α..(α + 1 / (H : ℝ)), ‖fourierOn (Ioc 0 N) (fun n => (indBal U n : ℂ)) t‖ ^ 2) +
          2 * (∫ t in α..(α + 1 / (H : ℝ)), ‖fourierOn (Ioc 0 (N / 2)) (fun n => (indBal U n : ℂ)) t‖ ^ 2) := by
          rw [intervalIntegral.integral_add
                (hc2N.intervalIntegrable (μ := volume) _ _)
                (hc2N2.intervalIntegrable (μ := volume) _ _),
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      _ ≤ 2 * ((N : ℝ) / (g : ℝ) ^ 10) + 2 * ((N : ℝ) / (g : ℝ) ^ 10) :=
          add_le_add (mul_le_mul_of_nonneg_left hbN (by norm_num))
            (mul_le_mul_of_nonneg_left hbN2 (by norm_num))
      _ = 4 * (N : ℝ) / (g : ℝ) ^ 10 := by ring
  -- Combine `indPrime`, `indMed`, `indBal`, and multiply by `modelNorm (P - 1)`
  have hPU : P ≤ U := by
    have hP_hi : (P : ℝ) < (N : ℝ) ^ a + 1 := by
      rw [hP_def]; exact Nat.ceil_lt_add_one (Real.rpow_nonneg hN_pos.le _)
    have hU_hi : (N : ℝ) ^ (2 / 5 : ℝ) - 1 < (U : ℝ) := by
      have h := Nat.lt_floor_add_one ((N : ℝ) ^ (2 / 5 : ℝ))
      rw [← hU_def] at h; linarith only [h]
    have hgap : (N : ℝ) ^ a + 2 ≤ (N : ℝ) ^ (2 / 5 : ℝ) := by
      have h1 : 4 * (N : ℝ) ^ a ≤ (N : ℝ) ^ (1 / 10 : ℝ) := by
        calc
          4 * (N : ℝ) ^ a ≤ (N : ℝ) ^ (1 / 10 - a) * (N : ℝ) ^ a :=
            mul_le_mul_of_nonneg_right hNa10 (by positivity)
          _ = (N : ℝ) ^ (1 / 10 : ℝ) := by rw [← Real.rpow_add hN_pos]; congr 1; ring
      have h2 : (N : ℝ) ^ (1 / 10 : ℝ) ≤ (N : ℝ) ^ (2 / 5 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num)
      have h3 : (1 : ℝ) ≤ (N : ℝ) ^ a := Real.one_le_rpow hN1.le ha.le
      linarith only [h1, h2, h3]
    exact_mod_cast (show (P : ℝ) ≤ U by linarith only [hP_hi, hU_hi, hgap])
  have hU_le_N2 : U ≤ N / 2 := by
    have hU_r : (U : ℝ) ≤ (N : ℝ) ^ (2 / 5 : ℝ) := by
      rw [hU_def]; exact Nat.floor_le (Real.rpow_nonneg hN_pos.le _)
    have hr : 2 * (U : ℝ) ≤ (N : ℝ) := by
      calc
        2 * (U : ℝ) ≤ (N : ℝ) ^ (3 / 5 : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ) :=
          mul_le_mul (by linarith only [hN35]) hU_r (Nat.cast_nonneg _) (by positivity)
        _ = (N : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
    have hnat : 2 * U ≤ N := by exact_mod_cast hr
    omega
  have hP_le_N2 : P ≤ N / 2 := hPU.trans hU_le_N2
  have hm_norm_g : modelNorm (P - 1) ≤ (g : ℝ) := by
    have hm_le_M : modelNorm (P - 1) ≤ M_norm * Real.log (N : ℝ) :=
      (modelNorm_mono (by omega : P - 1 ≤ N)).trans ((div_lt_iff₀ hlog_pos).mp hnormN).le
    have ho' : Real.log (N : ℝ) / (N : ℝ) ^ δ₀ < 1 / (2 * M_norm) := by
      simpa only [Function.comp_apply, Real.rpow_one] using ho_gN
    have h1 := (div_lt_iff₀ (Real.rpow_pos_of_pos hN_pos δ₀)).mp ho'
    have h2 := mul_lt_mul_of_pos_left h1 (show 0 < 2 * M_norm by positivity)
    have h3 : (2 * M_norm) * (1 / (2 * M_norm) * (N : ℝ) ^ δ₀) = (N : ℝ) ^ δ₀ := by
      field_simp [hM_norm_pos.ne']
    have h4 : (2 * M_norm) * Real.log (N : ℝ) = 2 * (M_norm * Real.log (N : ℝ)) := by ring
    linarith only [hm_le_M, h2, h3, h4, hg_lo]
  have hm_norm_nn : 0 ≤ modelNorm (P - 1) := (cramer_bounds P 1).1.trans (cramer_bounds P 1).2
  let fp : ℕ → ℂ := fun n => (indPrime n : ℂ)
  let fm : ℕ → ℂ := fun n => (indMed P U n : ℂ)
  let fb : ℕ → ℂ := fun n => (indBal U n : ℂ)
  have hpt_cram : ∀ θ : ℝ, ‖fourierOn I (fun n => (cramer P n : ℂ)) θ‖ ^ 2 ≤
      (g : ℝ) ^ 2 * (3 * ‖fourierOn I fp θ‖ ^ 2 + 3 * ‖fourierOn I fm θ‖ ^ 2 + 3 * ‖fourierOn I fb θ‖ ^ 2) := by
    intro θ
    have hsplit : fourierOn I (fun n => (cramer P n : ℂ)) θ =
        (modelNorm (P - 1) : ℂ) * (fourierOn I fp θ + fourierOn I fm θ + fourierOn I fb θ) := by
      unfold fourierOn
      rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun n hn => ?_
      obtain ⟨hn_lo, _⟩ := mem_Ioc.mp hn
      dsimp only
      rw [cramer_eq_trichotomy_sum (by omega : 2 ≤ n) (by omega : P ≤ n) hPU]
      dsimp only [fp, fm, fb]; push_cast; ring
    rw [hsplit, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm_norm_nn, mul_pow]
    have hm_sq : modelNorm (P - 1) ^ 2 ≤ (g : ℝ) ^ 2 := pow_le_pow_left₀ hm_norm_nn hm_norm_g 2
    have htri3 : ‖fourierOn I fp θ + fourierOn I fm θ + fourierOn I fb θ‖ ^ 2 ≤
        3 * ‖fourierOn I fp θ‖ ^ 2 + 3 * ‖fourierOn I fm θ‖ ^ 2 + 3 * ‖fourierOn I fb θ‖ ^ 2 := by
      have h1 := (norm_add_le (fourierOn I fp θ + fourierOn I fm θ) (fourierOn I fb θ)).trans
        (add_le_add (norm_add_le (fourierOn I fp θ) (fourierOn I fm θ)) le_rfl)
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hs1 := sq_nonneg (‖fourierOn I fp θ‖ - ‖fourierOn I fm θ‖)
      have hs2 := sq_nonneg (‖fourierOn I fp θ‖ - ‖fourierOn I fb θ‖)
      have hs3 := sq_nonneg (‖fourierOn I fm θ‖ - ‖fourierOn I fb θ‖)
      have hid : (‖fourierOn I fp θ‖ + ‖fourierOn I fm θ‖ + ‖fourierOn I fb θ‖) ^ 2 +
          (‖fourierOn I fp θ‖ - ‖fourierOn I fm θ‖) ^ 2 +
          (‖fourierOn I fp θ‖ - ‖fourierOn I fb θ‖) ^ 2 +
          (‖fourierOn I fm θ‖ - ‖fourierOn I fb θ‖) ^ 2 =
          3 * ‖fourierOn I fp θ‖ ^ 2 + 3 * ‖fourierOn I fm θ‖ ^ 2 + 3 * ‖fourierOn I fb θ‖ ^ 2 := by ring
      linarith only [h2, hs1, hs2, hs3, hid]
    exact mul_le_mul hm_sq htri3 (sq_nonneg _) (by positivity)
  have hc_cr : Continuous (fun θ => ‖fourierOn I (fun n => (cramer P n : ℂ)) θ‖ ^ 2) :=
    ((fourierOn_continuous I _).norm).pow 2
  have hc3p : Continuous (fun θ => 3 * ‖fourierOn I fp θ‖ ^ 2) :=
    continuous_const.mul (((fourierOn_continuous I fp).norm).pow 2)
  have hc3m : Continuous (fun θ => 3 * ‖fourierOn I fm θ‖ ^ 2) :=
    continuous_const.mul (((fourierOn_continuous I fm).norm).pow 2)
  have hc3b : Continuous (fun θ => 3 * ‖fourierOn I fb θ‖ ^ 2) :=
    continuous_const.mul (((fourierOn_continuous I fb).norm).pow 2)
  have hc_rhs : Continuous (fun θ =>
      (g : ℝ) ^ 2 * (3 * ‖fourierOn I fp θ‖ ^ 2 + 3 * ‖fourierOn I fm θ‖ ^ 2 + 3 * ‖fourierOn I fb θ‖ ^ 2)) :=
    continuous_const.mul ((hc3p.add hc3m).add hc3b)
  have hp_u := hp_cell u hcell
  have hm_u := (hm_cell u hcell).trans
    (div_le_div_of_nonneg_left (by positivity) (pow_pos hgr_pos 10)
      (pow_le_pow_right₀ (by exact_mod_cast hg_ge1 : (1 : ℝ) ≤ g) (by norm_num : 10 ≤ 11)))
  have h684_bound :
      (∫ θ in u..(u + 1 / (B : ℝ)), ‖fourierOn I (fun n => (cramer P n : ℂ)) θ‖ ^ 2) ≤
      684 * (N : ℝ) / (g : ℝ) ^ 8 := by
    calc
      (∫ θ in u..(u + 1 / (B : ℝ)), ‖fourierOn I (fun n => (cramer P n : ℂ)) θ‖ ^ 2)
        ≤ ∫ θ in u..(u + 1 / (B : ℝ)),
            (g : ℝ) ^ 2 * (3 * ‖fourierOn I fp θ‖ ^ 2 + 3 * ‖fourierOn I fm θ‖ ^ 2 + 3 * ‖fourierOn I fb θ‖ ^ 2) :=
          intervalIntegral.integral_mono_on huv
            (hc_cr.intervalIntegrable (μ := volume) _ _)
            (hc_rhs.intervalIntegrable (μ := volume) _ _)
            (fun θ _ => hpt_cram θ)
      _ = (g : ℝ) ^ 2 *
            (3 * (∫ θ in u..(u + 1 / (B : ℝ)), ‖fourierOn I fp θ‖ ^ 2) +
             3 * (∫ θ in u..(u + 1 / (B : ℝ)), ‖fourierOn I fm θ‖ ^ 2) +
             3 * (∫ θ in u..(u + 1 / (B : ℝ)), ‖fourierOn I fb θ‖ ^ 2)) := by
          have hc3pm : Continuous (fun θ => 3 * ‖fourierOn I fp θ‖ ^ 2 + 3 * ‖fourierOn I fm θ‖ ^ 2) :=
            hc3p.add hc3m
          rw [intervalIntegral.integral_const_mul,
              intervalIntegral.integral_add (hc3pm.intervalIntegrable (μ := volume) _ _)
                (hc3b.intervalIntegrable (μ := volume) _ _),
              intervalIntegral.integral_add (hc3p.intervalIntegrable (μ := volume) _ _)
                (hc3m.intervalIntegrable (μ := volume) _ _),
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
              intervalIntegral.integral_const_mul]
      _ ≤ (g : ℝ) ^ 2 *
            (3 * (64 * (N : ℝ) / (g : ℝ) ^ 10) +
             3 * (160 * (N : ℝ) / (g : ℝ) ^ 10) +
             3 * (4 * (N : ℝ) / (g : ℝ) ^ 10)) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hp_u (by norm_num))
              (mul_le_mul_of_nonneg_left hm_u (by norm_num)))
              (mul_le_mul_of_nonneg_left hbal_I (by norm_num))) (by positivity)
      _ = 684 * (N : ℝ) / (g : ℝ) ^ 8 := by
          have hg_ne : (g : ℝ) ≠ 0 := hgr_pos.ne'
          field_simp [hg_ne]; norm_num
  refine h684_bound.trans ?_
  have hg8_lo : (1 / 256 : ℝ) * (N : ℝ) ^ (8 * δ₀) ≤ (g : ℝ) ^ 8 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hg_lo 8)
    rw [mul_pow, ← Real.rpow_mul_natCast hN_pos.le]
    have h256 : ((1 / 2 : ℝ) ^ 8) = 1 / 256 := by norm_num
    rw [h256]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply le_of_eq; congr 1; ring
  rw [div_le_iff₀ (pow_pos hgr_pos 8)]
  calc
    684 * (N : ℝ)
      = (1 / 16 : ℝ) * (((16 : ℝ) * 684 * 256) * ((N : ℝ) ^ (1 - 8 * δ₀) * (N : ℝ) ^ (8 * δ₀))) *
          (1 / 256 : ℝ) := by
        rw [← Real.rpow_add hN_pos, sub_add_cancel, Real.rpow_one]; ring
    _ ≤ (1 / 16 : ℝ) * ((N : ℝ) ^ (8 * δ₀ - ρ / 20) * ((N : ℝ) ^ (1 - 8 * δ₀) * (N : ℝ) ^ (8 * δ₀))) *
          (1 / 256 : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (by norm_num)
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_right hN_save (by positivity)
    _ = (1 / 16 : ℝ) * ((N : ℝ) ^ (8 * δ₀ - ρ / 20) * (N : ℝ) ^ (1 - 8 * δ₀)) *
          ((1 / 256 : ℝ) * (N : ℝ) ^ (8 * δ₀)) := by ring
    _ = (1 / 16 : ℝ) * (N : ℝ) ^ (1 - ρ / 20) * ((1 / 256 : ℝ) * (N : ℝ) ^ (8 * δ₀)) := by
        congr 2; rw [← Real.rpow_add hN_pos]; congr 1; ring
    _ ≤ (1 / 16 : ℝ) * (N : ℝ) ^ (1 - ρ / 20) * (g : ℝ) ^ 8 :=
        mul_le_mul_of_nonneg_left hg8_lo (by positivity)

set_option maxHeartbeats 800000 in
/-- Master bridge reducing the entire presieved `chenRawCramerDefect` deep-minor-arc cell `L²`
bound (for BOTH `tri = false` and `tri = true` and BOTH `pre = false` and `pre = true`)
purely to `BalancedPrimePairDeepCellBound N a`! -/
theorem chen_cramer_deep_cells_of_balanced_prime_pairs :
    ∃ A_pre : ℝ, 0 < A_pre ∧ ∀ {a : ℝ}, 0 < a → a ≤ A_pre →
      ∀ᶠ N : ℕ in atTop,
        BalancedPrimePairDeepCellBound N a →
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
  obtain ⟨A_cr, hA_cr, hdeep⟩ := chen_cramer_deep_cells_of_cramer_only
  refine ⟨min A_cr (1 / 40200), lt_min hA_cr (by norm_num), ?_⟩
  intro a ha ha_top
  filter_upwards [
    hdeep ha (ha_top.trans (min_le_left _ _)),
    cramer_deep_cell_of_balanced_prime_pairs ha (ha_top.trans (min_le_right _ _))]
    with N hdeepN hcramN
  intro hbal tri pre
  exact hdeepN (hcramN hbal) tri pre

end

end ChenMainSieve.DensityEstimates
