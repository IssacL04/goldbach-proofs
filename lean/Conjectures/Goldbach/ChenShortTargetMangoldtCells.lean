import Conjectures.Goldbach.BeaumontOneSidedHoleCluster
import Conjectures.Goldbach.AnalyticLargeSieve

/-!
Unconditional power-saving short-cell `L²` bound for `vonMangoldt` on `Ioc (N / 2) N`
at high-denominator frequencies:
Instantiates the polymorphic Heath-Brown `k = 3` box decomposition
(`mangoldt_prefix_energy`, `box_grouping`, `typeII_box_cell`, and `residual_box_cell`)
from `BeaumontOneSidedHoleCluster` at a small power scale `g = ⌊N^δ₀⌋₊` (`5000 * δ₀ ≤ 1 / 8`),
yielding an unconditional `4 * N / g^10` cell `L²` bound on every cell `[u, u + 1 / ⌈√N⌉]`
whose left endpoint is separated from low-denominator rationals `q ≤ g^1000`.
-/

namespace Conjectures.Goldbach.ChenMangoldtCells

open Filter Finset MeasureTheory
open scoped BigOperators Topology
open Conjectures.Goldbach.AnalyticLargeSieve_aux (Ex Ex_add Ex_int)
open GoldbachBeaumontHeathBrown (rangeCutoff lt_rangeCutoff_power)
open GoldbachBeaumontSharpBoxes
  (Choice slots activeChoices boxPrefix boxProduct box_grouping
   large_box_factor_is_smooth mangoldtPrefix mangoldt_prefix_energy
   coefficientPolynomial coefficientPolynomial_cont upper upperNat)
open GoldbachBeaumontHigh
  (cast_upperNat endpoint_approximant mangoldtPrefix_eq_prefixPoly prefixPoly prefixPoly_cont
   prefix_prime_eq prime_cell_of_mangoldt typeII_box_cell)
open GoldbachBeaumontResidualSmooth (residual_box_cell)
open GoldbachBeaumontCompletion (reducedRational reducedRational_cast)

noncomputable section

private lemma E_eq_Ex (x : ℝ) : GoldbachBeaumontBilinear.E x = Ex x := by
  unfold GoldbachBeaumontBilinear.E Ex
  congr 1

private lemma Ex_sub_int_mul_nat (θ : ℝ) (k : ℤ) (n : ℕ) :
    Ex ((θ - (k : ℝ)) * (n : ℝ)) = Ex (θ * (n : ℝ)) := by
  have hsplit : θ * (n : ℝ) = (θ - (k : ℝ)) * (n : ℝ) + ((k * (n : ℤ) : ℤ) : ℝ) := by
    push_cast
    ring
  rw [hsplit, Ex_add, Ex_int, mul_one]

private lemma log2_nat_add_one_le_two_mul_log {N : ℕ} (hN : 4 ≤ N) :
    ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ 4 * Real.log (N : ℝ) := by
  have hN_pos : 0 < N := by omega
  have hN_rpos : (0 : ℝ) < N := by exact_mod_cast hN_pos
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog2_lo : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [one_div, Real.log_inv] at h
    linarith
  have hpow_le : (2 : ℕ) ^ (Nat.log 2 N) ≤ N := Nat.pow_log_le_self 2 hN_pos.ne'
  have hpow_r : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by exact_mod_cast hpow_le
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
/-- Unconditional power-saving cell `L²` bounds for both `vonMangoldt` and `primeWeight`
on every subinterval `Ioc x N` (`x ≤ N`) at high-denominator frequencies. -/
theorem vonMangoldt_and_primeWeight_interval_deep_cell_le {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hδ₀_hi : 5000 * δ₀ ≤ 1 / 8) :
    ∀ᶠ N : ℕ in atTop,
      let g := ⌊(N : ℝ) ^ δ₀⌋₊
      let Q_g := g ^ 1000
      let R_g := Nat.sqrt N / g ^ 2000
      let B := ⌈(N : ℝ) ^ (1 / 2 : ℝ)⌉₊
      ∀ u : ℝ,
        (∀ q ∈ Icc 1 Q_g, ∀ b : ℤ, 1 / ((q : ℝ) * (R_g : ℝ)) < |u - (b : ℝ) / (q : ℝ)|) →
        ∀ x ≤ N,
          (∫ θ in u..(u + 1 / (B : ℝ)),
            ‖∑ n ∈ Ioc x N, (ArithmeticFunction.vonMangoldt n : ℂ) * Ex (θ * (n : ℝ))‖ ^ 2) ≤
            4 * (N : ℝ) / (g : ℝ) ^ 10 ∧
          (∫ θ in u..(u + 1 / (B : ℝ)),
            ‖∑ n ∈ Ioc x N, (Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeWeight n : ℂ) * Ex (θ * (n : ℝ))‖ ^ 2) ≤
            16 * (N : ℝ) / (g : ℝ) ^ 10 := by
  have ho_log := ((isLittleO_log_rpow_rpow_atTop 1 hδ₀).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))
  filter_upwards [ho_log,
    ((tendsto_rpow_atTop hδ₀).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (max 1000000 (16 * (1 + Real.log 64))),
    ((tendsto_rpow_atTop (show (0 : ℝ) < 3 / 8 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2,
    ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 256,
    ((tendsto_rpow_atTop (show 0 < 9 / 20 - 1000 * δ₀ by linarith)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 16,
    ((tendsto_rpow_atTop (show 0 < 1 / 2 - 100 * δ₀ - 17 / 36 by linarith)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 128,
    ((tendsto_rpow_atTop (show (0 : ℝ) < 5 / 12 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 65,
    ((tendsto_rpow_atTop (show (0 : ℝ) < 5 / 36 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2,
    eventually_ge_atTop (64 : ℕ)]
    with N ho_logN hg_big hN38 hN12 hNR hNBup hN512 hN536 hN
  dsimp only
  change (max 1000000 (16 * (1 + Real.log 64)) : ℝ) ≤ (N : ℝ) ^ δ₀ at hg_big
  change (2 : ℝ) ≤ (N : ℝ) ^ (3 / 8 : ℝ) at hN38
  change (256 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) at hN12
  change (16 : ℝ) ≤ (N : ℝ) ^ (9 / 20 - 1000 * δ₀) at hNR
  change (128 : ℝ) ≤ (N : ℝ) ^ (1 / 2 - 100 * δ₀ - 17 / 36) at hNBup
  change (65 : ℝ) ≤ (N : ℝ) ^ (5 / 12 : ℝ) at hN512
  change (2 : ℝ) ≤ (N : ℝ) ^ (5 / 36 : ℝ) at hN536
  obtain ⟨g, hg_def⟩ : ∃ y : ℕ, y = ⌊(N : ℝ) ^ δ₀⌋₊ := ⟨_, rfl⟩
  obtain ⟨Q_g, hQg_def⟩ : ∃ y : ℕ, y = g ^ 1000 := ⟨_, rfl⟩
  obtain ⟨H, hH_def⟩ : ∃ y : ℕ, y = Nat.sqrt N := ⟨_, rfl⟩
  obtain ⟨R_g, hRg_def⟩ : ∃ y : ℕ, y = H / g ^ 2000 := ⟨_, rfl⟩
  obtain ⟨B, hB_def⟩ : ∃ y : ℕ, y = ⌈(N : ℝ) ^ (1 / 2 : ℝ)⌉₊ := ⟨_, rfl⟩
  obtain ⟨HC, hHC_def⟩ : ∃ y : ℕ, y = rangeCutoff (N : ℝ) 3 := ⟨_, rfl⟩
  obtain ⟨h_phys, hh_def⟩ : ∃ y : ℕ, y = H / 24 := ⟨_, rfl⟩
  obtain ⟨A_low, hA_def⟩ : ∃ y : ℕ, y = g ^ 101 := ⟨_, rfl⟩
  obtain ⟨B_up, hBup_def⟩ : ∃ y : ℕ, y = h_phys / g ^ 100 := ⟨_, rfl⟩
  rw [← hg_def, ← hH_def, ← hQg_def, ← hRg_def, ← hB_def]
  intro u hsep x hxN
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hN_ge1 : 1 ≤ N := by omega
  -- 1. Scale bounds on `g`
  have hg_1M_r : (1000000 : ℝ) ≤ (N : ℝ) ^ δ₀ := (le_max_left _ _).trans hg_big
  have hg_log64_r : 16 * (1 + Real.log 64) ≤ (N : ℝ) ^ δ₀ := (le_max_right _ _).trans hg_big
  have hg_ge : 1000000 ≤ g := by
    rw [hg_def]; exact (Nat.le_floor_iff (Real.rpow_nonneg hN_pos.le δ₀)).mpr hg_1M_r
  have hg1 : 1 ≤ g := (by norm_num : 1 ≤ 1000000).trans hg_ge
  have hg_pos : 0 < g := hg1
  have hgr_pos : (0 : ℝ) < g := by exact_mod_cast hg_pos
  have hgr_ge1 : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  have hg_le : (g : ℝ) ≤ (N : ℝ) ^ δ₀ := by
    rw [hg_def]; exact Nat.floor_le (Real.rpow_nonneg hN_pos.le δ₀)
  have hg_lo : (1 / 2 : ℝ) * (N : ℝ) ^ δ₀ ≤ (g : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((N : ℝ) ^ δ₀)
    rw [← hg_def] at hlt
    linarith only [hlt, hg_1M_r]
  have hg_pow_le : ∀ k : ℕ, (g : ℝ) ^ k ≤ (N : ℝ) ^ ((k : ℝ) * δ₀) := by
    intro k
    refine (pow_le_pow_left₀ hgr_pos.le hg_le k).trans_eq ?_
    rw [← Real.rpow_mul_natCast hN_pos.le]
    congr 1; ring
  -- 2. Logarithmic margins controlled by `g`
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
    have hl2 := log2_nat_add_one_le_two_mul_log (by omega : 4 ≤ N)
    linarith only [hl2, hlogN_le, hg_lo]
  -- 3. Window `H = Nat.sqrt N` and `B = ⌈√N⌉₊`
  have hH_sq_le : H ^ 2 ≤ N := by rw [hH_def]; exact Nat.sqrt_le' N
  have hN_lt_H1 : N < (H + 1) ^ 2 := by rw [hH_def]; exact Nat.lt_succ_sqrt' N
  have hH1 : 1 ≤ H := by rw [hH_def]; exact Nat.le_sqrt'.mpr (by omega)
  have hHr_pos : (0 : ℝ) < H := by exact_mod_cast hH1
  have hNlo : (H : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hH_sq_le
  have hNhi : (N : ℝ) ≤ 12 * (H : ℝ) ^ 2 := by
    have hww : H ≤ H ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) H
    have hnat : N ≤ 12 * H ^ 2 := by
      have hexp : (H + 1) ^ 2 = H ^ 2 + 2 * H + 1 := by ring
      linarith only [hN_lt_H1, hexp, hH1, hww]
    exact_mod_cast hnat
  have hH_lo_root : (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) ≤ (H : ℝ) := by
    have hsqrt_eq : Real.sqrt (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (N : ℝ)
    have hlt_r : (N : ℝ) < ((H : ℝ) + 1) ^ 2 := by exact_mod_cast hN_lt_H1
    have hsqrt_lt : Real.sqrt (N : ℝ) < (H : ℝ) + 1 := by
      have hpos1 : (0 : ℝ) ≤ (H : ℝ) + 1 := by positivity
      have hs := Real.sqrt_lt_sqrt hN_pos.le hlt_r
      rwa [Real.sqrt_sq hpos1] at hs
    rw [hsqrt_eq] at hsqrt_lt
    linarith only [hN12, hsqrt_lt]
  have hH_le_B : (H : ℝ) ≤ (B : ℝ) := by
    have h1 : (H : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [← Real.sqrt_sq hHr_pos.le]
      exact Real.sqrt_le_sqrt hNlo
    rw [Real.sqrt_eq_rpow] at h1
    rw [hB_def]
    exact h1.trans (Nat.le_ceil _)
  have hB_pos : 0 < B := by rw [hB_def]; exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hN_pos _)
  have hBr_pos : (0 : ℝ) < B := by exact_mod_cast hB_pos
  have h1B_le_1H : 1 / (B : ℝ) ≤ 1 / (H : ℝ) :=
    one_div_le_one_div_of_le hHr_pos hH_le_B
  have hg5000_H : (g : ℝ) ^ 5000 ≤ (H : ℝ) := by
    calc
      (g : ℝ) ^ 5000 ≤ (N : ℝ) ^ ((5000 : ℕ) * δ₀) := hg_pow_le 5000
      _ ≤ (N : ℝ) ^ (1 / 8 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1.le (by push_cast; linarith only [hδ₀_hi])
      _ = (1 / 2 : ℝ) * (2 * (N : ℝ) ^ (1 / 8 : ℝ)) := by ring
      _ ≤ (1 / 2 : ℝ) * ((N : ℝ) ^ (3 / 8 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ)) := by gcongr
      _ = (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hN_pos]; congr 2; norm_num
      _ ≤ (H : ℝ) := hH_lo_root
  -- 4. Approximation bound `R_g = H / g^2000`
  have hg2000_pos : 0 < g ^ 2000 := pow_pos hg_pos 2000
  have hg2000_rpos : (0 : ℝ) < (g : ℝ) ^ 2000 := by exact_mod_cast hg2000_pos
  have hg2000_le : (g : ℝ) ^ 2000 ≤ (N : ℝ) ^ (1 / 20 : ℝ) := by
    refine (hg_pow_le 2000).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le hN1.le (by push_cast; linarith only [hδ₀_hi])
  have hRg_div_lt : (H : ℝ) < (g : ℝ) ^ 2000 * ((R_g : ℝ) + 1) := by
    have h := Nat.lt_mul_div_succ H hg2000_pos
    rw [← hRg_def] at h
    exact_mod_cast h
  have hRg_succ_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (9 / 20 : ℝ) ≤ (R_g : ℝ) + 1 := by
    have hmul : (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (1 / 20 : ℝ) * ((R_g : ℝ) + 1) := by
      calc
        (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) ≤ (H : ℝ) := hH_lo_root
        _ ≤ (g : ℝ) ^ 2000 * ((R_g : ℝ) + 1) := hRg_div_lt.le
        _ ≤ (N : ℝ) ^ (1 / 20 : ℝ) * ((R_g : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right hg2000_le (by positivity)
    have hsplit : (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) ^ (1 / 20 : ℝ) * (N : ℝ) ^ (9 / 20 : ℝ) := by
      rw [← Real.rpow_add hN_pos]; congr 1; norm_num
    rw [hsplit] at hmul
    have hp20 := Real.rpow_pos_of_pos hN_pos (1 / 20 : ℝ)
    have hmul' : (N : ℝ) ^ (1 / 20 : ℝ) * ((1 / 2 : ℝ) * (N : ℝ) ^ (9 / 20 : ℝ)) ≤
        (N : ℝ) ^ (1 / 20 : ℝ) * ((R_g : ℝ) + 1) := by
      calc
        (N : ℝ) ^ (1 / 20 : ℝ) * ((1 / 2 : ℝ) * (N : ℝ) ^ (9 / 20 : ℝ))
          = (1 / 2 : ℝ) * ((N : ℝ) ^ (1 / 20 : ℝ) * (N : ℝ) ^ (9 / 20 : ℝ)) := by ring
        _ ≤ (N : ℝ) ^ (1 / 20 : ℝ) * ((R_g : ℝ) + 1) := hmul
    exact le_of_mul_le_mul_left hmul' hp20
  have hN920_ge : (16 : ℝ) ≤ (N : ℝ) ^ (9 / 20 : ℝ) := by
    refine hNR.trans ?_
    exact Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith only [hδ₀])
  have hRg_lo : (1 / 4 : ℝ) * (N : ℝ) ^ (9 / 20 : ℝ) ≤ (R_g : ℝ) := by
    linarith only [hRg_succ_lo, hN920_ge]
  have hRg_ge1 : 1 ≤ R_g := by
    have h1 : (1 : ℝ) ≤ (R_g : ℝ) := by linarith only [hRg_lo, hN920_ge]
    exact_mod_cast h1
  have hRg_pos : 0 < R_g := hRg_ge1
  have hRlo : (H : ℝ) / (2 * (g : ℝ) ^ 2000) ≤ (R_g : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have h1r : (1 : ℝ) ≤ (R_g : ℝ) := by exact_mod_cast hRg_ge1
    have h2 : (R_g : ℝ) + 1 ≤ 2 * (R_g : ℝ) := by linarith only [h1r]
    have hm := mul_le_mul_of_nonneg_left h2 hg2000_rpos.le
    linarith only [hRg_div_lt, hm]
  have hRg_le_H : R_g ≤ H := by rw [hRg_def]; exact Nat.div_le_self H (g ^ 2000)
  have hRhi : (R_g : ℝ) ≤ (H : ℝ) := by exact_mod_cast hRg_le_H
  have hH_le_N : H ≤ N := by rw [hH_def]; exact Nat.sqrt_le_self N
  have hRN : R_g ≤ N := hRg_le_H.trans hH_le_N
  have hQR : 2 * (g : ℝ) ^ 1000 ≤ (R_g : ℝ) := by
    have hg1000 : (g : ℝ) ^ 1000 ≤ (N : ℝ) ^ (1000 * δ₀) := by
      simpa only [Nat.cast_ofNat] using hg_pow_le 1000
    calc
      2 * (g : ℝ) ^ 1000 ≤ 2 * (N : ℝ) ^ (1000 * δ₀) := by gcongr
      _ = (1 / 4 : ℝ) * (8 * (N : ℝ) ^ (1000 * δ₀)) := by ring
      _ ≤ (1 / 4 : ℝ) * ((N : ℝ) ^ (9 / 20 - 1000 * δ₀) * (N : ℝ) ^ (1000 * δ₀)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_right (by linarith only [hNR]) (by positivity)
      _ = (1 / 4 : ℝ) * (N : ℝ) ^ (9 / 20 : ℝ) := by
          rw [← Real.rpow_add hN_pos]; congr 2; ring
      _ ≤ (R_g : ℝ) := hRg_lo
  have hQH : 4 * (g : ℝ) ^ 1000 * (R_g : ℝ) ≤ (H : ℝ) := by
    have h4 : 4 * g ^ 1000 ≤ g ^ 2000 := by
      have hp4 : 4 ≤ g := (by norm_num : 4 ≤ 1000000).trans hg_ge
      calc
        4 * g ^ 1000 ≤ g * g ^ 1000 := Nat.mul_le_mul_right _ hp4
        _ = g ^ (1000 + 1) := (pow_succ' g 1000).symm
        _ ≤ g ^ 2000 := pow_le_pow_right₀ hg1 (by omega : 1000 + 1 ≤ 2000)
    have hmul : 4 * g ^ 1000 * R_g ≤ H := by
      rw [hRg_def]
      exact (Nat.mul_le_mul_right (H / g ^ 2000) h4).trans (Nat.mul_div_le H (g ^ 2000))
    exact_mod_cast hmul
  -- 5. Physical window `h_phys = H / 24` and grouping factors `(A_low, B_up, HC)`
  have hH_ge24 : 24 ≤ H := by
    have h1 : (128 : ℝ) ≤ (H : ℝ) := by linarith only [hH_lo_root, hN12]
    exact_mod_cast (show (24 : ℝ) ≤ (H : ℝ) by linarith only [h1])
  have hh_pos : 0 < h_phys := by rw [hh_def]; exact Nat.div_pos hH_ge24 (by decide)
  have hwidth : 6 * (h_phys : ℝ) * (1 / (H : ℝ)) ≤ 1 := by
    have h24 : 24 * (h_phys : ℝ) ≤ (H : ℝ) := by
      rw [hh_def]; exact_mod_cast Nat.mul_div_le H 24
    rw [mul_one_div, div_le_one hHr_pos]
    have hh_nn : (0 : ℝ) ≤ h_phys := Nat.cast_nonneg _
    linarith only [h24, hh_nn]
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
  have hBup_g100_le_h : (B_up : ℝ) * (g : ℝ) ^ 100 ≤ (h_phys : ℝ) := by
    rw [hBup_def]; exact_mod_cast Nat.div_mul_le_self h_phys (g ^ 100)
  have hBup_lo : (N : ℝ) ^ (17 / 36 : ℝ) ≤ (B_up : ℝ) := by
    have hh_div : (H : ℝ) < 24 * ((h_phys : ℝ) + 1) := by
      have h := Nat.lt_mul_div_succ H (by decide : 0 < 24)
      rw [← hh_def] at h
      exact_mod_cast h
    have hh_lo : (1 / 64 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) ≤ (h_phys : ℝ) := by
      linarith only [hH_lo_root, hh_div, hN12]
    have hb_div : (h_phys : ℝ) < (g : ℝ) ^ 100 * ((B_up : ℝ) + 1) := by
      have h := Nat.lt_mul_div_succ h_phys (pow_pos hg_pos 100)
      rw [← hBup_def] at h
      exact_mod_cast h
    have hg100_le : (g : ℝ) ^ 100 ≤ (N : ℝ) ^ (100 * δ₀) := by
      simpa only [Nat.cast_ofNat] using hg_pow_le 100
    have hmul : (1 / 64 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (100 * δ₀) * ((B_up : ℝ) + 1) := by
      calc
        (1 / 64 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) ≤ (h_phys : ℝ) := hh_lo
        _ ≤ (g : ℝ) ^ 100 * ((B_up : ℝ) + 1) := hb_div.le
        _ ≤ (N : ℝ) ^ (100 * δ₀) * ((B_up : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right hg100_le (by positivity)
    have hsplit : (N : ℝ) ^ (1 / 2 : ℝ) =
        (N : ℝ) ^ (100 * δ₀) * ((N : ℝ) ^ (1 / 2 - 100 * δ₀ - 17 / 36) * (N : ℝ) ^ (17 / 36 : ℝ)) := by
      rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; congr 1; ring
    rw [hsplit] at hmul
    have hp100 := Real.rpow_pos_of_pos hN_pos (100 * δ₀)
    have hstep : (1 / 64 : ℝ) * ((N : ℝ) ^ (1 / 2 - 100 * δ₀ - 17 / 36) * (N : ℝ) ^ (17 / 36 : ℝ)) ≤
        (B_up : ℝ) + 1 := by
      have hmul' : (N : ℝ) ^ (100 * δ₀) *
          ((1 / 64 : ℝ) * ((N : ℝ) ^ (1 / 2 - 100 * δ₀ - 17 / 36) * (N : ℝ) ^ (17 / 36 : ℝ))) ≤
          (N : ℝ) ^ (100 * δ₀) * ((B_up : ℝ) + 1) := by
        calc
          (N : ℝ) ^ (100 * δ₀) *
              ((1 / 64 : ℝ) * ((N : ℝ) ^ (1 / 2 - 100 * δ₀ - 17 / 36) * (N : ℝ) ^ (17 / 36 : ℝ)))
            = (1 / 64 : ℝ) *
              ((N : ℝ) ^ (100 * δ₀) * ((N : ℝ) ^ (1 / 2 - 100 * δ₀ - 17 / 36) * (N : ℝ) ^ (17 / 36 : ℝ))) := by
              ring
          _ ≤ (N : ℝ) ^ (100 * δ₀) * ((B_up : ℝ) + 1) := hmul
      exact le_of_mul_le_mul_left hmul' hp100
    have h17_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (17 / 36 : ℝ) := Real.one_le_rpow hN1.le (by norm_num)
    have hprod_ge : 2 * (N : ℝ) ^ (17 / 36 : ℝ) ≤ (B_up : ℝ) + 1 := by
      have h128 := mul_le_mul_of_nonneg_right hNBup (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ (17 / 36 : ℝ))
      linarith only [hstep, h128]
    linarith only [hprod_ge, h17_ge1]
  have hA_ge1 : (1 : ℝ) ≤ (A_low : ℝ) := by
    rw [hA_def]; exact_mod_cast one_le_pow₀ hg1 (n := 101)
  have hAB : (A_low : ℝ) ^ 2 ≤ (B_up : ℝ) := by
    have hA2 : (A_low : ℝ) ^ 2 = (g : ℝ) ^ 202 := by rw [hA_def]; push_cast; ring
    rw [hA2]
    calc
      (g : ℝ) ^ 202 ≤ (N : ℝ) ^ ((202 : ℕ) * δ₀) := hg_pow_le 202
      _ ≤ (N : ℝ) ^ (17 / 36 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1.le (by push_cast; linarith only [hδ₀_hi])
      _ ≤ (B_up : ℝ) := hBup_lo
  have hcube_Bup : 64 * (N : ℝ) < (B_up : ℝ) ^ 3 := by
    have h3 := pow_le_pow_left₀ (Real.rpow_nonneg hN_pos.le _) hBup_lo 3
    rw [← Real.rpow_mul_natCast hN_pos.le, show (17 / 36 : ℝ) * (3 : ℕ) = 17 / 12 by push_cast; norm_num] at h3
    have hsplit : (N : ℝ) ^ (17 / 12 : ℝ) = (N : ℝ) ^ (5 / 12 : ℝ) * (N : ℝ) := by
      rw [show (17 / 12 : ℝ) = 5 / 12 + 1 by norm_num, Real.rpow_add hN_pos, Real.rpow_one]
    rw [hsplit] at h3
    have h65 := mul_le_mul_of_nonneg_right hN512 hN_pos.le
    linarith only [h3, h65, hN_pos]
  have hHC_pos : 0 < HC := by
    rw [hHC_def]
    change 0 < ⌊(N : ℝ) ^ (1 / (3 : ℝ))⌋₊
    exact (Nat.le_floor_iff (by positivity)).mpr (Real.one_le_rpow hN1.le (by norm_num))
  have hHC_le_N : HC ≤ N := by
    have hle : (HC : ℝ) ≤ (N : ℝ) := by
      rw [hHC_def]
      exact (Nat.floor_le (by positivity)).trans (Real.rpow_le_self_of_one_le hN1.le (by norm_num))
    exact_mod_cast hle
  have hHC_cube : N < (HC + 1) ^ 3 := by
    rw [hHC_def]; exact lt_rangeCutoff_power hN_pos.le (by decide : 0 < 3) le_rfl
  have h2HC_le_Bup : 2 * (HC : ℝ) ≤ (B_up : ℝ) := by
    have hhc_r : (HC : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
      rw [hHC_def]; exact Nat.floor_le (by positivity)
    calc
      2 * (HC : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 3 : ℝ) := by gcongr
      _ ≤ (N : ℝ) ^ (5 / 36 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) := by gcongr
      _ = (N : ℝ) ^ (17 / 36 : ℝ) := by rw [← Real.rpow_add hN_pos]; congr 1; norm_num
      _ ≤ (B_up : ℝ) := hBup_lo
  -- 6. Shift `u` modulo 1 to `α = Int.fract u ∈ [0, 1]` and extract Dirichlet approximant
  let k : ℤ := ⌊u⌋
  let α : ℝ := u - (k : ℝ)
  have hα_mem : α ∈ Set.Icc (0 : ℝ) 1 := by
    change Int.fract u ∈ Set.Icc (0 : ℝ) 1
    exact ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩
  obtain ⟨q, a_num, hq_pos, hq_le_R, _, hcop, happ⟩ :=
    endpoint_approximant R_g hRg_pos α hα_mem
  have hQq : Q_g < q := by
    by_contra hle_not
    have hq_le_Q : q ≤ Q_g := le_of_not_gt hle_not
    have hq_mem : q ∈ Icc 1 Q_g := mem_Icc.mpr ⟨hq_pos, hq_le_Q⟩
    let b_int : ℤ := (a_num : ℤ) + k * (q : ℤ)
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq_pos
    have heq : α - (a_num : ℝ) / (q : ℝ) = u - (b_int : ℝ) / (q : ℝ) := by
      dsimp [α, b_int]
      push_cast
      field_simp [hqr.ne']
      ring
    have hgt := hsep q hq_mem b_int
    rw [← heq] at hgt
    exact not_lt_of_ge happ hgt
  have hqr_pos : (0 : ℝ) < q := by exact_mod_cast hq_pos
  have hq_le_N : (q : ℝ) ≤ (N : ℝ) := by exact_mod_cast (hq_le_R.trans hRN)
  have hlog2q : 1 + Real.log (2 * (q : ℝ)) ≤ (g : ℝ) := by
    have hl : Real.log (2 * (q : ℝ)) ≤ Real.log (64 * (N : ℝ)) :=
      Real.log_le_log (by positivity) (by linarith only [hq_le_N, hN_pos])
    linarith only [hl, hlog64N]
  -- 7. Prefix energy bound for any `C ≤ N`
  have hprefix : ∀ C ≤ N,
      (∫ θ in α..(α + 1 / (H : ℝ)), ‖mangoldtPrefix C θ‖ ^ 2) ≤ (N : ℝ) / (g : ℝ) ^ 10 := by
    intro C hCN
    have hg16 : (16 : ℝ) ≤ (g : ℝ) := by
      exact_mod_cast ((by omega : 16 ≤ 1000000).trans hg_ge)
    refine mangoldt_prefix_energy N HC C hCN hHC_le_N hHC_cube (g : ℝ) α (α + 1 / (H : ℝ))
      hg16 (by linarith only [one_div_pos.mpr hHr_pos]) hlog2_count ?_
    intro j hj b hb
    obtain ⟨n_act, hn_act, hnz⟩ := (mem_filter.mp hb).2
    have hn_le_N : (n_act : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast ((mem_Ioc.mp hn_act).2.trans hCN)
    rcases box_grouping hj b hnz hA_ge1 hAB hn_le_N hcube_Bup with ⟨t, ht, hlo, hhi⟩ | hrest
    · have hg128 : (128 : ℝ) ≤ (g : ℝ) := by
        exact_mod_cast ((by omega : 128 ≤ 1000000).trans hg_ge)
      have happ_q2 : |α - ((a_num : ℤ) : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 := by
        rw [Int.cast_natCast]
        refine happ.trans ?_
        apply one_div_le_one_div_of_le (by positivity)
        have hqR_r : (q : ℝ) ≤ (R_g : ℝ) := by exact_mod_cast hq_le_R
        have hmul_q : (q : ℝ) ^ 2 ≤ (q : ℝ) * (R_g : ℝ) := by
          rw [sq]; exact mul_le_mul_of_nonneg_left hqR_r hqr_pos.le
        exact hmul_q
      have hlo' : (g : ℝ) ^ 101 ≤ ∏ i ∈ t, upper j b i := by
        have hcast : (A_low : ℝ) = (g : ℝ) ^ 101 := by rw [hA_def]; push_cast; rfl
        rwa [← hcast]
      have hhi' : (∏ i ∈ t, upper j b i) * (g : ℝ) ^ 100 ≤ (h_phys : ℝ) :=
        (mul_le_mul_of_nonneg_right hhi (by positivity)).trans hBup_g100_le_h
      have hqlo' : (g : ℝ) ^ 100 ≤ (q : ℝ) := by
        have hq1000 : (g : ℝ) ^ 1000 ≤ (q : ℝ) := by
          have : g ^ 1000 ≤ q := hQg_def ▸ hQq.le
          exact_mod_cast this
        exact (pow_le_pow_right₀ hgr_ge1 (by omega : 100 ≤ 1000)).trans hq1000
      have hqhi' : (q : ℝ) * (g : ℝ) ^ 100 ≤ (h_phys : ℝ) :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hq_le_R) (by positivity)).trans hRg_g100_le_h
      exact typeII_box_cell hj b hb hCN t ht α (1 / (H : ℝ)) (g : ℝ)
        hg128 hh_pos hq_pos (by positivity) hwidth (a_num : ℤ) hcop.isCoprime
        happ_q2 hlo' hhi' hqlo' hqhi' hlog2q hlog64N
    · let S := (slots j).attach
      let t := S.filter (fun i => upper j b i < (A_low : ℝ))
      have ht : t ⊆ S := filter_subset _ _
      have hts : upperNat b t ≤ g ^ 101 := by
        have hh : (upperNat b t : ℝ) < (A_low : ℝ) := by
          simpa only [cast_upperNat] using hrest.1
        have hh' : upperNat b t < A_low := by exact_mod_cast hh
        rw [← hA_def]
        exact hh'.le
      have htN : upperNat b t ≤ N := by
        have h1 : (upperNat b t : ℝ) ≤ (g : ℝ) ^ 101 := by exact_mod_cast hts
        have h2 : (g : ℝ) ^ 101 ≤ (H : ℝ) :=
          (pow_le_pow_right₀ hgr_ge1 (by omega : 101 ≤ 5000)).trans hg5000_H
        have h3 : (H : ℝ) ≤ (N : ℝ) := by exact_mod_cast hH_le_N
        exact_mod_cast (h1.trans (h2.trans h3))
      have hcomp (i : {i // i ∈ slots j}) (hi : i ∈ S \ t) : (B_up : ℝ) < upper j b i := by
        have hh := mem_sdiff.mp hi
        rcases hrest.2.2 i hh.1 with hs | hb_gt
        · exact False.elim (hh.2 (mem_filter.mpr ⟨hh.1, hs⟩))
        · exact hb_gt
      have hcompcard : (S \ t).card ≤ 2 :=
        (card_le_card (show S \ t ⊆ S.filter (fun i => (B_up : ℝ) < upper j b i) from
          fun i hi => mem_filter.mpr ⟨(mem_sdiff.mp hi).1, hcomp i hi⟩)).trans hrest.2.1
      have hlarge : ∀ i ∈ S \ t, i.1 < j + 1 := fun i hi =>
        large_box_factor_is_smooth (mem_filter.mp hb).1 (Nat.ne_of_gt hHC_pos)
          h2HC_le_Bup (hcomp i hi)
      let r_rat := reducedRational a_num q hq_pos hcop
      have hrden : r_rat.den = q := rfl
      have hrcast : (r_rat : ℝ) = (a_num : ℝ) / (q : ℝ) := reducedRational_cast a_num q hq_pos hcop
      have hres := residual_box_cell (HC := HC) (N := N) (g := g) (H := H) (R := R_g)
        hj hCN b t ht hts htN hcompcard hlarge hg_ge hN_ge1
        hg5000_H hNlo hNhi hRlo hRhi hRN hQR hQH hlog64N
        r_rat (by simpa only [hrden, hQg_def] using hQq) (by simpa only [hrden] using hq_le_R)
        (by simpa only [hrden, hrcast] using happ)
      simpa only [boxPrefix, coefficientPolynomial] using hres
  -- 8. Combine `C = N` and `C = x` (`x ≤ N`) for both `vonMangoldt` and `primeWeight`
  constructor
  · have hI_diff : ∀ θ : ℝ,
        (∑ n ∈ Ioc x N, (ArithmeticFunction.vonMangoldt n : ℂ) * Ex (θ * (n : ℝ))) =
        mangoldtPrefix N (θ - (k : ℝ)) - mangoldtPrefix x (θ - (k : ℝ)) := by
      intro θ
      unfold mangoldtPrefix coefficientPolynomial
      have hsub_Ioc : Ioc 0 x ⊆ Ioc 0 N := Ioc_subset_Ioc le_rfl hxN
      have hsdiff : Ioc 0 N \ Ioc 0 x = Ioc x N := by
        ext n; simp only [Finset.mem_sdiff, mem_Ioc]; omega
      rw [← sum_sdiff_eq_sub hsub_Ioc, hsdiff]
      refine sum_congr rfl fun n _ => ?_
      rw [E_eq_Ex, Ex_sub_int_mul_nat]
    have hchg : (∫ θ in u..(u + 1 / (B : ℝ)),
        ‖∑ n ∈ Ioc x N, (ArithmeticFunction.vonMangoldt n : ℂ) * Ex (θ * (n : ℝ))‖ ^ 2) =
        ∫ t in α..(α + 1 / (B : ℝ)), ‖mangoldtPrefix N t - mangoldtPrefix x t‖ ^ 2 := by
      have hcongr : (∫ θ in u..(u + 1 / (B : ℝ)),
          ‖∑ n ∈ Ioc x N, (ArithmeticFunction.vonMangoldt n : ℂ) * Ex (θ * (n : ℝ))‖ ^ 2) =
          ∫ θ in u..(u + 1 / (B : ℝ)),
            ‖mangoldtPrefix N (θ - (k : ℝ)) - mangoldtPrefix x (θ - (k : ℝ))‖ ^ 2 :=
        intervalIntegral.integral_congr fun θ _ => by rw [hI_diff θ]
      rw [hcongr]
      have hcomp := intervalIntegral.integral_comp_sub_right
        (fun t => ‖mangoldtPrefix N t - mangoldtPrefix x t‖ ^ 2) (k : ℝ)
        (a := u) (b := u + 1 / (B : ℝ))
      have hend : u + 1 / (B : ℝ) - (k : ℝ) = α + 1 / (B : ℝ) := by dsimp [α]; ring
      rw [hend] at hcomp
      exact hcomp
    rw [hchg]
    have hcN : Continuous (mangoldtPrefix N) := coefficientPolynomial_cont _ _
    have hcx : Continuous (mangoldtPrefix x) := coefficientPolynomial_cont _ _
    have hcN_sq : Continuous (fun t => ‖mangoldtPrefix N t‖ ^ 2) := ((hcN.norm).pow 2)
    have hcx_sq : Continuous (fun t => ‖mangoldtPrefix x t‖ ^ 2) := ((hcx.norm).pow 2)
    have hc_diff : Continuous (fun t => ‖mangoldtPrefix N t - mangoldtPrefix x t‖ ^ 2) :=
      ((hcN.sub hcx).norm).pow 2
    have hc2N : Continuous (fun t => 2 * ‖mangoldtPrefix N t‖ ^ 2) :=
      continuous_const.mul hcN_sq
    have hc2x : Continuous (fun t => 2 * ‖mangoldtPrefix x t‖ ^ 2) :=
      continuous_const.mul hcx_sq
    have hmono_B_H : (∫ t in α..(α + 1 / (B : ℝ)), ‖mangoldtPrefix N t - mangoldtPrefix x t‖ ^ 2) ≤
        ∫ t in α..(α + 1 / (H : ℝ)), ‖mangoldtPrefix N t - mangoldtPrefix x t‖ ^ 2 :=
      intervalIntegral.integral_mono_interval le_rfl
        (by linarith only [one_div_pos.mpr hBr_pos])
        (by linarith only [h1B_le_1H])
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (hc_diff.intervalIntegrable (μ := volume) _ _)
    refine hmono_B_H.trans ?_
    have hpt_sq : ∀ t : ℝ, ‖mangoldtPrefix N t - mangoldtPrefix x t‖ ^ 2 ≤
        2 * ‖mangoldtPrefix N t‖ ^ 2 + 2 * ‖mangoldtPrefix x t‖ ^ 2 := by
      intro t
      have h1 := norm_sub_le (mangoldtPrefix N t) (mangoldtPrefix x t)
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hsq0 := sq_nonneg (‖mangoldtPrefix N t‖ - ‖mangoldtPrefix x t‖)
      have hid1 : (‖mangoldtPrefix N t‖ + ‖mangoldtPrefix x t‖) ^ 2 +
          (‖mangoldtPrefix N t‖ - ‖mangoldtPrefix x t‖) ^ 2 =
          2 * ‖mangoldtPrefix N t‖ ^ 2 + 2 * ‖mangoldtPrefix x t‖ ^ 2 := by ring
      linarith only [h2, hsq0, hid1]
    have hp_N := hprefix N le_rfl
    have hp_x := hprefix x hxN
    calc
      (∫ t in α..(α + 1 / (H : ℝ)), ‖mangoldtPrefix N t - mangoldtPrefix x t‖ ^ 2)
        ≤ ∫ t in α..(α + 1 / (H : ℝ)), (2 * ‖mangoldtPrefix N t‖ ^ 2 + 2 * ‖mangoldtPrefix x t‖ ^ 2) :=
          intervalIntegral.integral_mono_on (by linarith only [one_div_pos.mpr hHr_pos])
            (hc_diff.intervalIntegrable (μ := volume) _ _)
            ((hc2N.add hc2x).intervalIntegrable (μ := volume) _ _)
            (fun t _ => hpt_sq t)
      _ = 2 * (∫ t in α..(α + 1 / (H : ℝ)), ‖mangoldtPrefix N t‖ ^ 2) +
          2 * (∫ t in α..(α + 1 / (H : ℝ)), ‖mangoldtPrefix x t‖ ^ 2) := by
          rw [intervalIntegral.integral_add
                (hc2N.intervalIntegrable (μ := volume) _ _)
                (hc2x.intervalIntegrable (μ := volume) _ _),
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      _ ≤ 2 * ((N : ℝ) / (g : ℝ) ^ 10) + 2 * ((N : ℝ) / (g : ℝ) ^ 10) := by gcongr
      _ = 4 * (N : ℝ) / (g : ℝ) ^ 10 := by ring
  · have hlogN_g : Real.log (N : ℝ) ≤ (g : ℝ) := by
      have hl : Real.log (N : ℝ) ≤ Real.log (64 * (N : ℝ)) :=
        Real.log_le_log hN_pos (by linarith only [hN_pos])
      linarith only [hl, hlog64N]
    have h4g12_H : 4 * (g : ℝ) ^ 12 ≤ (H : ℝ) := by
      have hnat : 4 * g ^ 12 ≤ g ^ 5000 := by
        calc
          4 * g ^ 12 ≤ g * g ^ 12 := Nat.mul_le_mul_right _ ((by norm_num : 4 ≤ 1000000).trans hg_ge)
          _ = g ^ 13 := (pow_succ' g 12).symm
          _ ≤ g ^ 5000 := pow_le_pow_right₀ hg1 (by omega : 13 ≤ 5000)
      exact (by exact_mod_cast hnat : 4 * (g : ℝ) ^ 12 ≤ (g : ℝ) ^ 5000).trans hg5000_H
    have hprime_pref : ∀ C ≤ N,
        (∫ t in α..(α + 1 / (H : ℝ)), ‖Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeSum C t‖ ^ 2) ≤
        4 * (N : ℝ) / (g : ℝ) ^ 10 := by
      intro C hCN
      have hpC := hprefix C hCN
      simp_rw [mangoldtPrefix_eq_prefixPoly] at hpC
      exact prime_cell_of_mangoldt N C H α (g : ℝ) hN_ge1 hCN hH1
        (by exact_mod_cast ((by norm_num : 16 ≤ 1000000).trans hg_ge))
        hlogN_g h4g12_H hpC
    have hP_diff : ∀ θ : ℝ,
        (∑ n ∈ Ioc x N, (Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeWeight n : ℂ) * Ex (θ * (n : ℝ))) =
        Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeSum N (θ - (k : ℝ)) - Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeSum x (θ - (k : ℝ)) := by
      intro θ
      rw [← prefix_prime_eq, ← prefix_prime_eq]
      unfold prefixPoly
      have hdisj : Disjoint (range (x + 1)) (Ioc x N) := by
        refine Finset.disjoint_left.mpr fun n hn1 hn2 => ?_
        have h1 := mem_range.mp hn1
        have h2 := (mem_Ioc.mp hn2).1
        omega
      have hunion : range (x + 1) ∪ Ioc x N = range (N + 1) := by
        ext n; simp only [mem_union, mem_range, mem_Ioc]; omega
      rw [← hunion, sum_union hdisj, add_sub_cancel_left]
      refine sum_congr rfl fun n _ => ?_
      rw [E_eq_Ex, Ex_sub_int_mul_nat]
    have hchg_P : (∫ θ in u..(u + 1 / (B : ℝ)),
        ‖∑ n ∈ Ioc x N, (Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeWeight n : ℂ) * Ex (θ * (n : ℝ))‖ ^ 2) =
        ∫ t in α..(α + 1 / (B : ℝ)),
          ‖Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeSum N t - Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeSum x t‖ ^ 2 := by
      have hcongr : (∫ θ in u..(u + 1 / (B : ℝ)),
          ‖∑ n ∈ Ioc x N, (Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeWeight n : ℂ) * Ex (θ * (n : ℝ))‖ ^ 2) =
          ∫ θ in u..(u + 1 / (B : ℝ)),
            ‖Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeSum N (θ - (k : ℝ)) - Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeSum x (θ - (k : ℝ))‖ ^ 2 :=
        intervalIntegral.integral_congr fun θ _ => by rw [hP_diff θ]
      rw [hcongr]
      have hcomp := intervalIntegral.integral_comp_sub_right
        (fun t => ‖Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeSum N t - Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeSum x t‖ ^ 2) (k : ℝ)
        (a := u) (b := u + 1 / (B : ℝ))
      have hend : u + 1 / (B : ℝ) - (k : ℝ) = α + 1 / (B : ℝ) := by dsimp [α]; ring
      rw [hend] at hcomp
      exact hcomp
    rw [hchg_P]
    have hcP : ∀ C : ℕ, Continuous (Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeSum C) := fun C => by
      have heq : Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeSum C = prefixPoly C (fun m => (Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeWeight m : ℂ)) :=
        funext fun t => (prefix_prime_eq C t).symm
      rw [heq]; exact prefixPoly_cont C _
    have hcPN_sq : Continuous (fun t => ‖Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeSum N t‖ ^ 2) := (((hcP N).norm).pow 2)
    have hcPx_sq : Continuous (fun t => ‖Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeSum x t‖ ^ 2) := (((hcP x).norm).pow 2)
    have hcP_diff : Continuous (fun t => ‖Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeSum N t - Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeSum x t‖ ^ 2) :=
      (((hcP N).sub (hcP x)).norm).pow 2
    have hc2PN : Continuous (fun t => 2 * ‖Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeSum N t‖ ^ 2) :=
      continuous_const.mul hcPN_sq
    have hc2Px : Continuous (fun t => 2 * ‖Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeSum x t‖ ^ 2) :=
      continuous_const.mul hcPx_sq
    have hmono_P : (∫ t in α..(α + 1 / (B : ℝ)),
          ‖Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeSum N t - Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeSum x t‖ ^ 2) ≤
        ∫ t in α..(α + 1 / (H : ℝ)),
          ‖Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeSum N t - Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeSum x t‖ ^ 2 :=
      intervalIntegral.integral_mono_interval le_rfl
        (by linarith only [one_div_pos.mpr hBr_pos])
        (by linarith only [h1B_le_1H])
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (hcP_diff.intervalIntegrable (μ := volume) _ _)
    refine hmono_P.trans ?_
    have hpt_P : ∀ t : ℝ, ‖Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeSum N t - Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeSum x t‖ ^ 2 ≤
        2 * ‖Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeSum N t‖ ^ 2 + 2 * ‖Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeSum x t‖ ^ 2 := by
      intro t
      have h1 := norm_sub_le (Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeSum N t) (Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeSum x t)
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hsq0 := sq_nonneg (‖Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeSum N t‖ - ‖Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeSum x t‖)
      have hid1 : (‖Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeSum N t‖ + ‖Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeSum x t‖) ^ 2 +
          (‖Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeSum N t‖ - ‖Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeSum x t‖) ^ 2 =
          2 * ‖Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeSum N t‖ ^ 2 + 2 * ‖Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeSum x t‖ ^ 2 := by ring
      linarith only [h2, hsq0, hid1]
    have hpP_N := hprime_pref N le_rfl
    have hpP_x := hprime_pref x hxN
    calc
      (∫ t in α..(α + 1 / (H : ℝ)),
          ‖Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeSum N t - Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeSum x t‖ ^ 2)
        ≤ ∫ t in α..(α + 1 / (H : ℝ)),
            (2 * ‖Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeSum N t‖ ^ 2 + 2 * ‖Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeSum x t‖ ^ 2) :=
          intervalIntegral.integral_mono_on (by linarith only [one_div_pos.mpr hHr_pos])
            (hcP_diff.intervalIntegrable (μ := volume) _ _)
            ((hc2PN.add hc2Px).intervalIntegrable (μ := volume) _ _)
            (fun t _ => hpt_P t)
      _ = 2 * (∫ t in α..(α + 1 / (H : ℝ)), ‖Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeSum N t‖ ^ 2) +
          2 * (∫ t in α..(α + 1 / (H : ℝ)), ‖Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc.primeSum x t‖ ^ 2) := by
          rw [intervalIntegral.integral_add
                (hc2PN.intervalIntegrable (μ := volume) _ _)
                (hc2Px.intervalIntegrable (μ := volume) _ _),
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      _ ≤ 2 * (4 * (N : ℝ) / (g : ℝ) ^ 10) + 2 * (4 * (N : ℝ) / (g : ℝ) ^ 10) := by gcongr
      _ = 16 * (N : ℝ) / (g : ℝ) ^ 10 := by ring

/-- Unconditional power-saving cell `L²` bound for `vonMangoldt` on `Ioc (N / 2) N`. -/
theorem vonMangoldt_power_deep_cell_le {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hδ₀_hi : 5000 * δ₀ ≤ 1 / 8) :
    ∀ᶠ N : ℕ in atTop,
      let g := ⌊(N : ℝ) ^ δ₀⌋₊
      let Q_g := g ^ 1000
      let R_g := Nat.sqrt N / g ^ 2000
      let B := ⌈(N : ℝ) ^ (1 / 2 : ℝ)⌉₊
      let I := Ioc (N / 2) N
      ∀ u : ℝ,
        (∀ q ∈ Icc 1 Q_g, ∀ b : ℤ, 1 / ((q : ℝ) * (R_g : ℝ)) < |u - (b : ℝ) / (q : ℝ)|) →
        (∫ θ in u..(u + 1 / (B : ℝ)),
          ‖∑ n ∈ I, (ArithmeticFunction.vonMangoldt n : ℂ) * Ex (θ * (n : ℝ))‖ ^ 2) ≤
          4 * (N : ℝ) / (g : ℝ) ^ 10 := by
  filter_upwards [vonMangoldt_and_primeWeight_interval_deep_cell_le hδ₀ hδ₀_hi] with N hN
  dsimp only
  intro u hsep
  exact (hN u hsep (N / 2) (Nat.div_le_self N 2)).1

end

end Conjectures.Goldbach.ChenMangoldtCells
