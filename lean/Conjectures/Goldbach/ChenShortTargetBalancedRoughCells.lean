import Conjectures.Goldbach.ChenShortTargetBalancedTypeII
import Batteries.Tactic.OpenPrivate

/-!
Unconditional completion of `BalancedPrimePairDeepCellBound N a`, `CramerDeepCellBound N a`,
and the full presieved `chenRawCramerDefect` deep-minor-arc cell `L²` bound
(`docs/chen-short-target-balanced-rough-cells.md`):

1. `weighted_smoothRectangle_scaled_saving` & `weighted_residual_pair_conv_cell_le`:
   In the residual branch where both active Heath-Brown boxes `b₁` (`j₁ < 3`) and `b₂` (`j₂ < 3`)
   have small-slot product `< g^50` and a unique large smooth slot (`> N^(17/40) > 2 U`), the
   threshold `v_i > U` holds automatically, discrete 2D monotone telescoping reduces the remaining
   `(log(s₁ x))⁻¹ (log(s₂ y))⁻¹` weights to `smoothRectangle (C / s)` with `L¹` norm `≤ 1`, and
   `rectangle_scaled_saving` (`s = s₁ s₂ ≤ g^100 ≤ g^101`) + `finite_combination_energy` save
   `N / g^120 ≤ N / g^14` per box pair.
2. `balanced_prime_pair_deep_cell_unconditional`: combines `indBal_prefix_of_mangoldtTail_conv`,
   `mangoldtTail_eq_sum_active_tailBox`, `box_grouping`, `weighted_typeII_box_conv_cell_le`, and
   `weighted_residual_pair_conv_cell_le` to prove `BalancedPrimePairDeepCellBound N a` with
   zero hypotheses.
3. `cramer_deep_cell_unconditional` & `chen_cramer_deep_cells_unconditional`: closes Gap 1
   unconditionally for both `tri = false` and `tri = true` and both `pre = false` and `pre = true`.
-/

namespace ChenMainSieve.DensityEstimates

open Filter Finset MeasureTheory
open scoped BigOperators Classical
open Conjectures.Goldbach.AnalyticLargeSieve_aux (Ex)
open GoldbachBeaumontHeathBrown (rangeCutoff)
open GoldbachBeaumontSharpBoxes
  (Choice slots choices activeChoices card_activeChoices_le boxProduct box_grouping
   large_box_factor_is_smooth upper upperNat lowerNat lowerNat_pos lowerNat_le_upperNat
   groupInterval slotInterval groupedCoeff slotAF residual_one_sum smooth_slot_value
   subproduct_coeff_bound subproduct_log_degree subproduct_support logDegree)
open GoldbachBeaumontSmooth
  (smoothWeight smoothRectangle smoothRectangle_eq_Ioc continuous_smoothRectangle
   rectangle_scaled_saving finite_combination_energy)
open GoldbachBeaumontResidualSmooth
  (E_eq_smooth_phase slotInterval_eq small_group_budget)
open private betaDepth fourierOn from Conjectures.Goldbach.ChenCoprimeShiftProducts

noncomputable section

/-- Discrete telescoping weight `φ m - φ (m + 1)` (with endpoint `φ B`) on `Ioc A B`. -/
def telWeight (φ : ℕ → ℝ) (B m : ℕ) : ℝ :=
  if m < B then φ m - φ (m + 1) else φ B

private lemma sum_Icc_telWeight {x B : ℕ} (hxB : x ≤ B) (φ : ℕ → ℝ) :
    (∑ m ∈ Icc x B, telWeight φ B m) = φ x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxB
  induction d generalizing x with
  | zero =>
    rw [add_zero, Icc_self, sum_singleton]
    simp [telWeight]
  | succ k ih =>
    have hins : Icc x (x + (k + 1)) = insert x (Icc (x + 1) (x + (k + 1))) := by
      ext m; simp only [mem_Icc, mem_insert]; omega
    have hnot : x ∉ Icc (x + 1) (x + (k + 1)) := by simp only [mem_Icc]; omega
    rw [hins, sum_insert hnot]
    have hx_lt : x < x + (k + 1) := by omega
    have htail : (∑ m ∈ Icc (x + 1) (x + (k + 1)), telWeight φ (x + (k + 1)) m) = φ (x + 1) := by
      have heq : x + (k + 1) = (x + 1) + k := by omega
      rw [heq]; exact @ih (x + 1) (Nat.le_add_right _ _)
    rw [htail]
    dsimp [telWeight]
    rw [ite_eq_left hx_lt]
    ring

private lemma telWeight_Ioc_properties {A B : ℕ} (hAB : A < B) {φ : ℕ → ℝ}
    (hB_nn : 0 ≤ φ B) (hanti : ∀ x y : ℕ, A < x → x ≤ y → y ≤ B → φ y ≤ φ x) :
    (∀ m ∈ Ioc A B, 0 ≤ telWeight φ B m) ∧
    (∀ x ∈ Ioc A B, (∑ m ∈ Ioc A B, if x ≤ m then telWeight φ B m else 0) = φ x) ∧
    (∑ m ∈ Ioc A B, |telWeight φ B m|) = φ (A + 1) := by
  have hnn : ∀ m ∈ Ioc A B, 0 ≤ telWeight φ B m := by
    intro m hm
    obtain ⟨hm_gt, _⟩ := mem_Ioc.mp hm
    dsimp [telWeight]
    split_ifs with hlt
    · exact sub_nonneg.mpr (hanti m (m + 1) hm_gt (Nat.le_succ m) (Nat.succ_le_of_lt hlt))
    · exact hB_nn
  have htel : ∀ x ∈ Ioc A B, (∑ m ∈ Ioc A B, if x ≤ m then telWeight φ B m else 0) = φ x := by
    intro x hx
    obtain ⟨hx_gt, hx_hi⟩ := mem_Ioc.mp hx
    rw [← sum_filter]
    have hflt : (Ioc A B).filter (fun m => x ≤ m) = Icc x B := by
      ext m; simp only [mem_filter, mem_Ioc, mem_Icc]; omega
    rw [hflt]
    exact sum_Icc_telWeight hx_hi φ
  refine ⟨hnn, htel, ?_⟩
  have habs : (∑ m ∈ Ioc A B, |telWeight φ B m|) = ∑ m ∈ Ioc A B, telWeight φ B m :=
    sum_congr rfl fun m hm => abs_of_nonneg (hnn m hm)
  have hIoc_eq : Ioc A B = Icc (A + 1) B := by
    ext m; simp only [mem_Ioc, mem_Icc]; omega
  rw [habs, hIoc_eq]
  exact sum_Icc_telWeight (Nat.succ_le_of_lt hAB) φ

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
/-- 2D discrete monotone telescoping on `(log(s₁ x))⁻¹ (log(s₂ y))⁻¹` reduces the log-weighted
smooth-slot rectangle sum to a convex-like linear combination (`L¹` norm `≤ 1`) of
`smoothRectangle (C / (s₁ * s₂))`, inheriting the `N / g^600` cell bound from
`rectangle_scaled_saving`. -/
theorem weighted_smoothRectangle_scaled_saving
    {C N A₁ B₁ A₂ B₂ g H R_g s₁ s₂ : ℕ} (e₁ e₂ : Bool)
    (hg : 1000000 ≤ g) (hN : 1 ≤ N) (hCN : C ≤ N)
    (hH : (g : ℝ) ^ 5000 ≤ (H : ℝ)) (hNlo : (H : ℝ) ^ 2 ≤ (N : ℝ))
    (hNhi : (N : ℝ) ≤ 12 * (H : ℝ) ^ 2)
    (hRlo : (H : ℝ) / (2 * (g : ℝ) ^ 2000) ≤ (R_g : ℝ))
    (hRhi : (R_g : ℝ) ≤ (H : ℝ)) (hRN : R_g ≤ N)
    (hQR : 2 * (g : ℝ) ^ 1000 ≤ (R_g : ℝ))
    (hQH : 4 * (g : ℝ) ^ 1000 * (R_g : ℝ) ≤ (H : ℝ))
    (hlog : 1 + Real.log (64 * (N : ℝ)) ≤ (g : ℝ))
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (hsg : s₁ * s₂ ≤ g ^ 101)
    (hA₁ : 2 ≤ A₁) (hAB₁ : A₁ < B₁) (hA₂ : 2 ≤ A₂) (hAB₂ : A₂ < B₂)
    {r_rat : ℚ} (hQq : g ^ 1000 < r_rat.den) (hqR : r_rat.den ≤ R_g)
    {α : ℝ} (happrox : |α - (r_rat : ℝ)| ≤ 1 / ((r_rat.den : ℝ) * (R_g : ℝ))) :
    let s := s₁ * s₂
    let φ₁ : ℕ → ℝ := fun x => 1 / Real.log ((s₁ * x : ℕ) : ℝ)
    let φ₂ : ℕ → ℝ := fun y => 1 / Real.log ((s₂ * y : ℕ) : ℝ)
    (∫ θ in α..(α + 1 / (H : ℝ)),
      ‖∑ x ∈ Ioc A₁ B₁, ∑ y ∈ Ioc A₂ B₂,
        if 0 < x * y ∧ x * y ≤ C / s then
          (φ₁ x : ℂ) * (φ₂ y : ℂ) * smoothWeight e₁ x * smoothWeight e₂ y *
            OAI.Problem337.RealPhase.phase (((s : ℝ) * θ) * (x * y : ℕ))
        else 0‖ ^ 2) ≤
      (N : ℝ) / (g : ℝ) ^ 600 := by
  dsimp only
  let s := s₁ * s₂
  let φ₁ : ℕ → ℝ := fun x => 1 / Real.log ((s₁ * x : ℕ) : ℝ)
  let φ₂ : ℕ → ℝ := fun y => 1 / Real.log ((s₂ * y : ℕ) : ℝ)
  have hs_pos : 0 < s := Nat.mul_pos hs₁ hs₂
  have hgp : (0 : ℝ) < g := by exact_mod_cast ((by norm_num : 0 < 1000000).trans_le hg)
  have hHp : (0 : ℝ) < H := (pow_pos hgp 5000).trans_le hH
  have huv : α ≤ α + 1 / (H : ℝ) := by linarith only [one_div_pos.mpr hHp]
  -- Log lower bound `1 ≤ log(s_i * z)` for `z ≥ 3`
  have hlog_ge1 : ∀ (si z : ℕ), 1 ≤ si → 3 ≤ z → 1 ≤ Real.log ((si * z : ℕ) : ℝ) := by
    intro si z hsi hz
    have h3 : 3 ≤ si * z := by
      calc
        3 = 1 * 3 := by ring
        _ ≤ si * z := Nat.mul_le_mul hsi hz
    apply Real.exp_le_exp.mp
    rw [Real.exp_log (by exact_mod_cast (by omega : 0 < si * z))]
    exact Real.exp_one_lt_three.le.trans (by exact_mod_cast h3)
  have hφ₁_prop := telWeight_Ioc_properties hAB₁ (φ := φ₁)
    (by dsimp [φ₁]; exact one_div_nonneg.mpr (zero_le_one.trans (hlog_ge1 s₁ B₁ hs₁ (by omega))))
    (fun x y hx hxy _ => by
      dsimp [φ₁]
      have hlx := hlog_ge1 s₁ x hs₁ (by omega)
      exact one_div_le_one_div_of_le (zero_lt_one.trans_le hlx)
        (Real.log_le_log (by exact_mod_cast (Nat.mul_pos hs₁ (by omega : 0 < x)))
          (by exact_mod_cast (Nat.mul_le_mul_left s₁ hxy))))
  have hφ₂_prop := telWeight_Ioc_properties hAB₂ (φ := φ₂)
    (by dsimp [φ₂]; exact one_div_nonneg.mpr (zero_le_one.trans (hlog_ge1 s₂ B₂ hs₂ (by omega))))
    (fun x y hx hxy _ => by
      dsimp [φ₂]
      have hlx := hlog_ge1 s₂ x hs₂ (by omega)
      exact one_div_le_one_div_of_le (zero_lt_one.trans_le hlx)
        (Real.log_le_log (by exact_mod_cast (Nat.mul_pos hs₂ (by omega : 0 < x)))
          (by exact_mod_cast (Nat.mul_le_mul_left s₂ hxy))))
  let M_pair := Ioc A₁ B₁ ×ˢ Ioc A₂ B₂
  let w_pair : ℕ × ℕ → ℂ := fun mm =>
    ((telWeight φ₁ B₁ mm.1 * telWeight φ₂ B₂ mm.2 : ℝ) : ℂ)
  let R_pair : ℕ × ℕ → ℝ → ℂ := fun mm θ =>
    smoothRectangle (C / s) 0 A₁ mm.1 A₂ mm.2 e₁ e₂ ((s : ℝ) * θ)
  -- Pointwise identity expressing the log-weighted sum as a linear combination of `smoothRectangle`s
  have hid_θ : ∀ θ : ℝ,
      (∑ x ∈ Ioc A₁ B₁, ∑ y ∈ Ioc A₂ B₂,
        if 0 < x * y ∧ x * y ≤ C / s then
          (φ₁ x : ℂ) * (φ₂ y : ℂ) * smoothWeight e₁ x * smoothWeight e₂ y *
            OAI.Problem337.RealPhase.phase (((s : ℝ) * θ) * (x * y : ℕ))
        else 0) =
      ∑ mm ∈ M_pair, w_pair mm * R_pair mm θ := by
    intro θ
    have hrhs_exp : ∀ mm ∈ M_pair,
        w_pair mm * R_pair mm θ =
        ∑ x ∈ Ioc A₁ B₁, ∑ y ∈ Ioc A₂ B₂,
          if x ≤ mm.1 ∧ y ≤ mm.2 then
            w_pair mm *
              (if 0 < x * y ∧ x * y ≤ C / s then
                smoothWeight e₁ x * smoothWeight e₂ y *
                  OAI.Problem337.RealPhase.phase (((s : ℝ) * θ) * (x * y : ℕ))
              else 0)
          else 0 := by
      intro mm hmm
      obtain ⟨hm1, hm2⟩ := mem_product.mp hmm
      dsimp only [R_pair]
      rw [smoothRectangle_eq_Ioc, mul_sum]
      have hsub1 : Ioc A₁ mm.1 ⊆ Ioc A₁ B₁ := Ioc_subset_Ioc_right (mem_Ioc.mp hm1).2
      have hsub2 : Ioc A₂ mm.2 ⊆ Ioc A₂ B₂ := Ioc_subset_Ioc_right (mem_Ioc.mp hm2).2
      rw [← sum_subset hsub1]
      · refine sum_congr rfl fun x hx => ?_
        have hx_le : x ≤ mm.1 := (mem_Ioc.mp hx).2
        rw [mul_sum, ← sum_subset hsub2]
        · refine sum_congr rfl fun y hy => ?_
          have hy_le : y ≤ mm.2 := (mem_Ioc.mp hy).2
          conv_rhs => rw [ite_eq_left ⟨hx_le, hy_le⟩]
          rfl
        · intro y _ hnot2
          have hny : ¬ y ≤ mm.2 := fun h => hnot2 (mem_Ioc.mpr ⟨(mem_Ioc.mp (by assumption)).1, h⟩)
          have hna : ¬ (x ≤ mm.1 ∧ y ≤ mm.2) := fun h => hny h.2
          rw [ite_eq_right hna]
      · intro x hxB hnot1
        have hnx : ¬ x ≤ mm.1 := fun h => hnot1 (mem_Ioc.mpr ⟨(mem_Ioc.mp hxB).1, h⟩)
        apply sum_eq_zero; intro y _
        have hna : ¬ (x ≤ mm.1 ∧ y ≤ mm.2) := fun h => hnx h.1
        rw [ite_eq_right hna]
    rw [sum_congr rfl hrhs_exp]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun x hx => ?_
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun y hy => ?_
    symm
    have hfactor :
        (∑ mm ∈ M_pair,
          if x ≤ mm.1 ∧ y ≤ mm.2 then
            w_pair mm *
              (if 0 < x * y ∧ x * y ≤ C / s then
                smoothWeight e₁ x * smoothWeight e₂ y *
                  OAI.Problem337.RealPhase.phase (((s : ℝ) * θ) * (x * y : ℕ))
              else 0)
          else 0) =
        ((∑ m₁ ∈ Ioc A₁ B₁, if x ≤ m₁ then telWeight φ₁ B₁ m₁ else 0 : ℝ) : ℂ) *
        ((∑ m₂ ∈ Ioc A₂ B₂, if y ≤ m₂ then telWeight φ₂ B₂ m₂ else 0 : ℝ) : ℂ) *
        (if 0 < x * y ∧ x * y ≤ C / s then
          smoothWeight e₁ x * smoothWeight e₂ y *
            OAI.Problem337.RealPhase.phase (((s : ℝ) * θ) * (x * y : ℕ))
        else 0) := by
      let K_xy : ℂ :=
        if 0 < x * y ∧ x * y ≤ C / s then
          smoothWeight e₁ x * smoothWeight e₂ y *
            OAI.Problem337.RealPhase.phase (((s : ℝ) * θ) * (x * y : ℕ))
        else 0
      change (∑ mm ∈ M_pair, if x ≤ mm.1 ∧ y ≤ mm.2 then w_pair mm * K_xy else 0) =
        _ * _ * K_xy
      have h1 : (∑ mm ∈ M_pair, if x ≤ mm.1 ∧ y ≤ mm.2 then w_pair mm * K_xy else 0) =
          (∑ mm ∈ M_pair, if x ≤ mm.1 ∧ y ≤ mm.2 then w_pair mm else 0) * K_xy := by
        rw [sum_mul]
        refine sum_congr rfl fun mm _ => by split_ifs <;> simp
      rw [h1]
      congr 1
      dsimp only [M_pair, w_pair]
      rw [Finset.sum_product]
      push_cast
      rw [sum_mul]
      refine sum_congr rfl fun m₁ _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun m₂ _ => ?_
      by_cases hx1 : x ≤ m₁ <;> by_cases hy2 : y ≤ m₂ <;> simp [hx1, hy2]
    rw [hfactor, hφ₁_prop.2.1 x hx, hφ₂_prop.2.1 y hy]
    split_ifs <;> ring
  -- Bound each `R_pair mm` by `N / g^600` via `rectangle_scaled_saving`
  have hEach : ∀ mm ∈ M_pair,
      (∫ θ in α..(α + 1 / (H : ℝ)), ‖R_pair mm θ‖ ^ 2) ≤ (N : ℝ) / (g : ℝ) ^ 600 := by
    intro mm _
    exact rectangle_scaled_saving (C / s) N 0 A₁ mm.1 A₂ mm.2 g H R_g s e₁ e₂
      hg hN ((Nat.div_le_self C s).trans hCN) hH hNlo hNhi hRlo hRhi hRN hQR hQH hlog
      hs_pos hsg r_rat hQq hqR happrox
  have hRcont : ∀ mm ∈ M_pair, Continuous (R_pair mm) := fun mm _ =>
    (continuous_smoothRectangle (C / s) 0 A₁ mm.1 A₂ mm.2 e₁ e₂).comp
      (continuous_const.mul continuous_id)
  have hcomb := combination_energy M_pair w_pair R_pair
    α (α + 1 / (H : ℝ)) ((N : ℝ) / (g : ℝ) ^ 600) huv hRcont hEach
  rw [intervalIntegral.integral_congr (fun θ _ => by rw [hid_θ θ])]
  refine hcomb.trans ?_
  -- Show `(∑ mm ∈ M_pair, ‖w_pair mm‖) ≤ 1`
  have hl1_le1 : (∑ mm ∈ M_pair, ‖w_pair mm‖) ≤ 1 := by
    have heq_prod : (∑ mm ∈ M_pair, ‖w_pair mm‖) =
        (∑ m₁ ∈ Ioc A₁ B₁, |telWeight φ₁ B₁ m₁|) *
        (∑ m₂ ∈ Ioc A₂ B₂, |telWeight φ₂ B₂ m₂|) := by
      dsimp only [M_pair, w_pair]
      rw [Finset.sum_product, sum_mul]
      refine sum_congr rfl fun m₁ _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun m₂ _ => ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    rw [heq_prod, hφ₁_prop.2.2, hφ₂_prop.2.2]
    have h1_le1 : φ₁ (A₁ + 1) ≤ 1 :=
      div_le_one_of_le₀ (hlog_ge1 s₁ (A₁ + 1) hs₁ (by omega))
        (zero_le_one.trans (hlog_ge1 s₁ (A₁ + 1) hs₁ (by omega)))
    have h2_le1 : φ₂ (A₂ + 1) ≤ 1 :=
      div_le_one_of_le₀ (hlog_ge1 s₂ (A₂ + 1) hs₂ (by omega))
        (zero_le_one.trans (hlog_ge1 s₂ (A₂ + 1) hs₂ (by omega)))
    have h1_nn : 0 ≤ φ₁ (A₁ + 1) :=
      one_div_nonneg.mpr (zero_le_one.trans (hlog_ge1 s₁ (A₁ + 1) hs₁ (by omega)))
    exact (mul_le_of_le_one_right h1_nn h2_le1).trans h1_le1
  have hsq_le1 : (∑ mm ∈ M_pair, ‖w_pair mm‖) ^ 2 ≤ 1 :=
    (pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) hl1_le1 2).trans_eq (one_pow 2)
  calc
    (∑ mm ∈ M_pair, ‖w_pair mm‖) ^ 2 * ((N : ℝ) / (g : ℝ) ^ 600)
      ≤ 1 * ((N : ℝ) / (g : ℝ) ^ 600) := mul_le_mul_of_nonneg_right hsq_le1 (by positivity)
    _ = (N : ℝ) / (g : ℝ) ^ 600 := one_mul _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
/-- Residual × Residual box-pair deep-cell `L²` bound:
When both active boxes `b₁` (`j₁ < 3`) and `b₂` (`j₂ < 3`) have small-slot product `≤ g^50`
and a unique large smooth slot exceeding `U`, the prefix cell `L²` integral of
`convReal (tailBox U X_v HC₀ j₁ b₁) (tailBox U X_v HC₀ j₂ b₂)` is at most `N / g^14`. -/
theorem weighted_residual_pair_conv_cell_le
    {N C U X_v HC₀ g H R_g j₁ j₂ : ℕ}
    (hj₁ : j₁ < 3) (hj₂ : j₂ < 3) (hN : 1 ≤ N) (hCN : C ≤ N)
    (hXv_def : X_v = N / U) (hU2 : 2 ≤ U)
    (hg : 1000000 ≤ g)
    (hH : (g : ℝ) ^ 5000 ≤ (H : ℝ)) (hNlo : (H : ℝ) ^ 2 ≤ (N : ℝ))
    (hNhi : (N : ℝ) ≤ 12 * (H : ℝ) ^ 2)
    (hRlo : (H : ℝ) / (2 * (g : ℝ) ^ 2000) ≤ (R_g : ℝ))
    (hRhi : (R_g : ℝ) ≤ (H : ℝ)) (hRN : R_g ≤ N)
    (hQR : 2 * (g : ℝ) ^ 1000 ≤ (R_g : ℝ))
    (hQH : 4 * (g : ℝ) ^ 1000 * (R_g : ℝ) ≤ (H : ℝ))
    (hlog : 1 + Real.log (64 * (N : ℝ)) ≤ (g : ℝ))
    (hg50_le_N : g ^ 50 ≤ N)
    (b₁ : Choice j₁) (t₁ : Finset {i // i ∈ slots j₁}) (ht₁ : t₁ ⊆ (slots j₁).attach)
    (i₁ : {i // i ∈ slots j₁}) (hi₁_sm : i₁.1 < j₁ + 1)
    (hlarge₁ : (slots j₁).attach \ t₁ = {i₁})
    (hup₁ : upperNat b₁ t₁ ≤ g ^ 50) (hslot₁_gt : U < 2 ^ (b₁ i₁.1 i₁.2))
    (b₂ : Choice j₂) (t₂ : Finset {i // i ∈ slots j₂}) (ht₂ : t₂ ⊆ (slots j₂).attach)
    (i₂ : {i // i ∈ slots j₂}) (hi₂_sm : i₂.1 < j₂ + 1)
    (hlarge₂ : (slots j₂).attach \ t₂ = {i₂})
    (hup₂ : upperNat b₂ t₂ ≤ g ^ 50) (hslot₂_gt : U < 2 ^ (b₂ i₂.1 i₂.2))
    {r_rat : ℚ} (hQq : g ^ 1000 < r_rat.den) (hqR : r_rat.den ≤ R_g)
    {α : ℝ} (happrox : |α - (r_rat : ℝ)| ≤ 1 / ((r_rat.den : ℝ) * (R_g : ℝ))) :
    (∫ θ in α..(α + 1 / (H : ℝ)),
      ‖GoldbachBeaumontHigh.prefixPoly C
        (fun n => (convReal (tailBox U X_v HC₀ j₁ b₁) (tailBox U X_v HC₀ j₂ b₂) n : ℂ)) θ‖ ^ 2) ≤
      (N : ℝ) / (g : ℝ) ^ 14 := by
  have hg1 : 1 ≤ g := (by norm_num : 1 ≤ 1000000).trans hg
  have hgp : (0 : ℝ) < g := by exact_mod_cast hg1
  have hgr_ge1 : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  have hHp : (0 : ℝ) < H := (pow_pos hgp 5000).trans_le hH
  have huv : α ≤ α + 1 / (H : ℝ) := by linarith only [one_div_pos.mpr hHp]
  have hup₁_101 : upperNat b₁ t₁ ≤ g ^ 101 :=
    hup₁.trans (pow_le_pow_right₀ hg1 (by norm_num : 50 ≤ 101))
  have hup₂_101 : upperNat b₂ t₂ ≤ g ^ 101 :=
    hup₂.trans (pow_le_pow_right₀ hg1 (by norm_num : 50 ≤ 101))
  obtain ⟨hcard₁, _, hcoeff₁⟩ := small_group_budget (HC := HC₀) hj₁ b₁ t₁ ht₁
    hup₁_101 (hup₁.trans hg50_le_N) hlog
  obtain ⟨hcard₂, _, hcoeff₂⟩ := small_group_budget (HC := HC₀) hj₂ b₂ t₂ ht₂
    hup₂_101 (hup₂.trans hg50_le_N) hlog
  have hmem_s₁ : ∀ s₁ ∈ groupInterval b₁ t₁, 1 ≤ s₁ ∧ s₁ ≤ g ^ 50 := by
    intro s₁ hs₁
    change s₁ ∈ Ico (lowerNat b₁ t₁) (lowerNat b₁ t₁ + _) at hs₁
    rw [GoldbachBeaumontSharpBoxes.row_endpoint] at hs₁
    have hlo := lowerNat_pos b₁ t₁
    have hh := mem_Ico.mp hs₁
    exact ⟨by omega, (by omega : s₁ ≤ upperNat b₁ t₁).trans hup₁⟩
  have hmem_s₂ : ∀ s₂ ∈ groupInterval b₂ t₂, 1 ≤ s₂ ∧ s₂ ≤ g ^ 50 := by
    intro s₂ hs₂
    change s₂ ∈ Ico (lowerNat b₂ t₂) (lowerNat b₂ t₂ + _) at hs₂
    rw [GoldbachBeaumontSharpBoxes.row_endpoint] at hs₂
    have hlo := lowerNat_pos b₂ t₂
    have hh := mem_Ico.mp hs₂
    exact ⟨by omega, (by omega : s₂ ≤ upperNat b₂ t₂).trans hup₂⟩
  let A₁ := 2 ^ (b₁ i₁.1 i₁.2) - 1
  let B₁ := 2 ^ (b₁ i₁.1 i₁.2 + 1) - 1
  let A₂ := 2 ^ (b₂ i₂.1 i₂.2) - 1
  let B₂ := 2 ^ (b₂ i₂.1 i₂.2 + 1) - 1
  let e₁ := decide (i₁.1 = 0)
  let e₂ := decide (i₂.1 = 0)
  have hA₁_ge2 : 2 ≤ A₁ := by dsimp [A₁]; omega
  have hA₂_ge2 : 2 ≤ A₂ := by dsimp [A₂]; omega
  have hAB₁ : A₁ < B₁ := by
    dsimp [A₁, B₁]
    have hp : 0 < 2 ^ (b₁ i₁.1 i₁.2) := pow_pos (by decide) _
    rw [pow_succ]
    omega
  have hAB₂ : A₂ < B₂ := by
    dsimp [A₂, B₂]
    have hp : 0 < 2 ^ (b₂ i₂.1 i₂.2) := pow_pos (by decide) _
    rw [pow_succ]
    omega
  let S_pair := groupInterval b₁ t₁ ×ˢ groupInterval b₂ t₂
  let c_pair : ℕ × ℕ → ℂ := fun ss =>
    groupedCoeff HC₀ j₁ b₁ t₁ ss.1 * groupedCoeff HC₀ j₂ b₂ t₂ ss.2
  let F_pair : ℕ × ℕ → ℝ → ℂ := fun ss θ =>
    let s := ss.1 * ss.2
    ∑ x ∈ Ioc A₁ B₁, ∑ y ∈ Ioc A₂ B₂,
      if 0 < x * y ∧ x * y ≤ C / s then
        ((1 / Real.log ((ss.1 * x : ℕ) : ℝ) : ℝ) : ℂ) *
          ((1 / Real.log ((ss.2 * y : ℕ) : ℝ) : ℝ) : ℂ) *
          smoothWeight e₁ x * smoothWeight e₂ y *
          OAI.Problem337.RealPhase.phase (((s : ℝ) * θ) * (x * y : ℕ))
      else 0
  -- Exact identity relating `prefixPoly C (convReal tailBox₁ tailBox₂)` to `∑ ss ∈ S_pair, c_pair ss * F_pair ss θ`
  have hid_res : ∀ θ : ℝ,
      GoldbachBeaumontHigh.prefixPoly C
        (fun n => (convReal (tailBox U X_v HC₀ j₁ b₁) (tailBox U X_v HC₀ j₂ b₂) n : ℂ)) θ =
      ∑ ss ∈ S_pair, c_pair ss * F_pair ss θ := by
    intro θ
    -- First rewrite `prefixPoly C (convReal f₁ f₂) θ` as double sum over `v₁, v₂ ∈ Ioc U X_v`
    have hpref_2d :
        GoldbachBeaumontHigh.prefixPoly C
          (fun n => (convReal (tailBox U X_v HC₀ j₁ b₁) (tailBox U X_v HC₀ j₂ b₂) n : ℂ)) θ =
        ∑ v₁ ∈ Ioc U X_v, (boxProduct HC₀ j₁ b₁ v₁ : ℂ) *
          (((1 / Real.log (v₁ : ℝ) : ℝ) : ℂ) *
            ∑ v₂ ∈ Ioc U X_v, (boxProduct HC₀ j₂ b₂ v₂ : ℂ) *
              (if v₁ * v₂ ≤ C then
                ((1 / Real.log (v₂ : ℝ) : ℝ) : ℂ) * GoldbachBeaumontBilinear.E (θ * ((v₁ * v₂ : ℕ) : ℝ))
              else 0)) := by
      unfold GoldbachBeaumontHigh.prefixPoly
      have h0 : convReal (tailBox U X_v HC₀ j₁ b₁) (tailBox U X_v HC₀ j₂ b₂) 0 = 0 := by
        simp [convReal]
      rw [Nat.range_succ_eq_Icc_zero, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le C)]
      simp only [h0, Complex.ofReal_zero, zero_mul, zero_add]
      -- Expand `convReal` on each `n ∈ Ioc 0 C`
      have hn_exp : ∀ n ∈ Ioc 0 C,
          (convReal (tailBox U X_v HC₀ j₁ b₁) (tailBox U X_v HC₀ j₂ b₂) n : ℂ) *
            GoldbachBeaumontBilinear.E (θ * (n : ℝ)) =
          ∑ v₁ ∈ Ioc U X_v, ∑ v₂ ∈ Ioc U X_v,
            if v₁ * v₂ = n then
              (boxProduct HC₀ j₁ b₁ v₁ : ℂ) * ((1 / Real.log (v₁ : ℝ) : ℝ) : ℂ) *
                (boxProduct HC₀ j₂ b₂ v₂ : ℂ) * ((1 / Real.log (v₂ : ℝ) : ℝ) : ℂ) *
                GoldbachBeaumontBilinear.E (θ * ((v₁ * v₂ : ℕ) : ℝ))
            else 0 := by
        intro n hn
        have hn0 : n ≠ 0 := (mem_Ioc.mp hn).1.ne'
        unfold convReal
        push_cast
        rw [sum_mul, ← sum_product', ← sum_filter]
        have hsub_ant : (Ioc U X_v ×ˢ Ioc U X_v).filter (fun vv => vv.1 * vv.2 = n) ⊆
            n.divisorsAntidiagonal := fun vv hvv =>
          Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp hvv).2, hn0⟩
        rw [← sum_subset hsub_ant]
        · refine sum_congr rfl fun vv hvv => ?_
          obtain ⟨hmem, hmul⟩ := mem_filter.mp hvv
          obtain ⟨hv1, hv2⟩ := mem_product.mp hmem
          dsimp only [tailBox]
          rw [ite_eq_left (mem_Ioc.mp hv1), ite_eq_left (mem_Ioc.mp hv2), ← hmul]
          push_cast; ring
        · intro vv _ hnot
          by_cases hv1 : U < vv.1 ∧ vv.1 ≤ X_v
          · by_cases hv2 : U < vv.2 ∧ vv.2 ≤ X_v
            · exfalso; apply hnot
              exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ioc.mpr hv1, mem_Ioc.mpr hv2⟩,
                (Nat.mem_divisorsAntidiagonal.mp (by assumption)).1⟩
            · simp [tailBox, hv2]
          · simp [tailBox, hv1]
      rw [sum_congr rfl hn_exp, sum_comm]
      refine sum_congr rfl fun v₁ hv₁ => ?_
      rw [sum_comm]
      conv_rhs => rw [mul_sum, mul_sum]
      refine sum_congr rfl fun v₂ hv₂ => ?_
      have hv_pos : 0 < v₁ * v₂ :=
        Nat.mul_pos (by have := (mem_Ioc.mp hv₁).1; omega) (by have := (mem_Ioc.mp hv₂).1; omega)
      by_cases hleC : v₁ * v₂ ≤ C
      · rw [ite_eq_left hleC, sum_eq_single (v₁ * v₂)]
        · rw [ite_eq_left rfl]; ring
        · intro n _ hne; rw [ite_eq_right hne.symm]
        · intro hnot; exact absurd (mem_Ioc.mpr ⟨hv_pos, hleC⟩) hnot
      · rw [ite_eq_right hleC, mul_zero, mul_zero, mul_zero]
        apply sum_eq_zero; intro n hn
        have hne : v₁ * v₂ ≠ n := fun he => hleC (he ▸ (mem_Ioc.mp hn).2)
        rw [ite_eq_right hne]
    rw [hpref_2d]
    -- Apply `residual_one_sum` on `b₁` (outer) and on `b₂` (inner)
    rw [residual_one_sum b₁ t₁ ht₁ i₁ hlarge₁ (Ioc U X_v)]
    have hinner_s₁ : ∀ s₁ ∈ groupInterval b₁ t₁,
        (∑ x ∈ slotInterval b₁ i₁,
          if s₁ * x ∈ Ioc U X_v then
            groupedCoeff HC₀ j₁ b₁ t₁ s₁ * slotAF HC₀ j₁ b₁ i₁ x *
              (((1 / Real.log ((s₁ * x : ℕ) : ℝ) : ℝ) : ℂ) *
                ∑ v₂ ∈ Ioc U X_v, (boxProduct HC₀ j₂ b₂ v₂ : ℂ) *
                  (if (s₁ * x) * v₂ ≤ C then
                    ((1 / Real.log (v₂ : ℝ) : ℝ) : ℂ) *
                      GoldbachBeaumontBilinear.E (θ * (((s₁ * x) * v₂ : ℕ) : ℝ))
                  else 0))
          else 0) =
        ∑ s₂ ∈ groupInterval b₂ t₂,
          c_pair (s₁, s₂) * F_pair (s₁, s₂) θ := by
      intro s₁ hs₁
      have hs₁_1 : 1 ≤ s₁ := (hmem_s₁ s₁ hs₁).1
      -- Apply `residual_one_sum` to the inner `v₂` sum for each `x`
      have hx_exp : ∀ x ∈ slotInterval b₁ i₁,
          (if s₁ * x ∈ Ioc U X_v then
            groupedCoeff HC₀ j₁ b₁ t₁ s₁ * slotAF HC₀ j₁ b₁ i₁ x *
              (((1 / Real.log ((s₁ * x : ℕ) : ℝ) : ℝ) : ℂ) *
                ∑ v₂ ∈ Ioc U X_v, (boxProduct HC₀ j₂ b₂ v₂ : ℂ) *
                  (if (s₁ * x) * v₂ ≤ C then
                    ((1 / Real.log (v₂ : ℝ) : ℝ) : ℂ) *
                      GoldbachBeaumontBilinear.E (θ * (((s₁ * x) * v₂ : ℕ) : ℝ))
                  else 0))
          else 0) =
          ∑ s₂ ∈ groupInterval b₂ t₂, ∑ y ∈ slotInterval b₂ i₂,
            if 0 < x * y ∧ x * y ≤ C / (s₁ * s₂) then
              c_pair (s₁, s₂) *
                (((1 / Real.log ((s₁ * x : ℕ) : ℝ) : ℝ) : ℂ) *
                  ((1 / Real.log ((s₂ * y : ℕ) : ℝ) : ℝ) : ℂ) *
                  smoothWeight e₁ x * smoothWeight e₂ y *
                  OAI.Problem337.RealPhase.phase ((((s₁ * s₂ : ℕ) : ℝ) * θ) * (x * y : ℕ)))
            else 0 := by
        intro x hx
        rw [residual_one_sum b₂ t₂ ht₂ i₂ hlarge₂ (Ioc U X_v)]
        have hx_lo : U < x := hslot₁_gt.trans_le (mem_Ico.mp hx).1
        have hs₁x_gt : U < s₁ * x := hx_lo.trans_le (Nat.le_mul_of_pos_left x hs₁_1)
        have hsm₁ := smooth_slot_value (H := HC₀) b₁ i₁ hi₁_sm hx
        have hsw₁ : slotAF HC₀ j₁ b₁ i₁ x = smoothWeight e₁ x := by
          rw [hsm₁]; simp only [e₁, smoothWeight, decide_eq_true_eq]
        by_cases hs₁x_hi : s₁ * x ≤ X_v
        · rw [ite_eq_left (mem_Ioc.mpr ⟨hs₁x_gt, hs₁x_hi⟩), mul_sum, mul_sum]
          refine sum_congr rfl fun s₂ hs₂ => ?_
          have hs₂_1 : 1 ≤ s₂ := (hmem_s₂ s₂ hs₂).1
          rw [mul_sum, mul_sum]
          refine sum_congr rfl fun y hy => ?_
          have hy_lo : U < y := hslot₂_gt.trans_le (mem_Ico.mp hy).1
          have hs₂y_gt : U < s₂ * y := hy_lo.trans_le (Nat.le_mul_of_pos_left y hs₂_1)
          have hsm₂ := smooth_slot_value (H := HC₀) b₂ i₂ hi₂_sm hy
          have hsw₂ : slotAF HC₀ j₂ b₂ i₂ y = smoothWeight e₂ y := by
            rw [hsm₂]; simp only [e₂, smoothWeight, decide_eq_true_eq]
          have hxy_pos : 0 < x * y := Nat.mul_pos (by omega) (by omega)
          have hprod_equiv : ((s₁ * x) * (s₂ * y) ≤ C) ↔ (x * y ≤ C / (s₁ * s₂)) := by
            rw [Nat.le_div_iff_mul_le (Nat.mul_pos hs₁_1 hs₂_1)]
            have hm : (s₁ * x) * (s₂ * y) = (x * y) * (s₁ * s₂) := by ring
            rw [hm]
          by_cases hxy_le : x * y ≤ C / (s₁ * s₂)
          · have hprod_le : (s₁ * x) * (s₂ * y) ≤ C := hprod_equiv.mpr hxy_le
            have hs₂y_hi : s₂ * y ≤ X_v := by
              rw [hXv_def]
              exact (Nat.le_div_iff_mul_le (by omega : 0 < U)).mpr
                (by rw [mul_comm]; exact (Nat.mul_le_mul_right _ hs₁x_gt.le).trans (hprod_le.trans hCN))
            rw [ite_eq_left (mem_Ioc.mpr ⟨hs₂y_gt, hs₂y_hi⟩), ite_eq_left hprod_le,
              ite_eq_left ⟨hxy_pos, hxy_le⟩, hsw₁, hsw₂]
            have hphase_eq :
                GoldbachBeaumontBilinear.E (θ * (((s₁ * x) * (s₂ * y) : ℕ) : ℝ)) =
                OAI.Problem337.RealPhase.phase ((((s₁ * s₂ : ℕ) : ℝ) * θ) * (x * y : ℕ)) := by
              rw [E_eq_smooth_phase]
              congr 1; push_cast; ring
            rw [hphase_eq]
            dsimp only [c_pair]; push_cast; ring
          · have hprod_nle : ¬ (s₁ * x) * (s₂ * y) ≤ C := fun h => hxy_le (hprod_equiv.mp h)
            have hna : ¬ (0 < x * y ∧ x * y ≤ C / (s₁ * s₂)) := fun h => hxy_le h.2
            rw [ite_eq_right hna]
            by_cases hs₂y_in : s₂ * y ∈ Ioc U X_v
            · rw [ite_eq_left hs₂y_in, ite_eq_right hprod_nle]; ring
            · rw [ite_eq_right hs₂y_in]; ring
        · have hnot_in₁ : s₁ * x ∉ Ioc U X_v := fun h => hs₁x_hi (mem_Ioc.mp h).2
          rw [ite_eq_right hnot_in₁]
          symm
          apply sum_eq_zero; intro s₂ hs₂
          have hs₂_1 : 1 ≤ s₂ := (hmem_s₂ s₂ hs₂).1
          apply sum_eq_zero; intro y hy
          have hy_lo : U < y := hslot₂_gt.trans_le (mem_Ico.mp hy).1
          have hs₂y_gt : U < s₂ * y := hy_lo.trans_le (Nat.le_mul_of_pos_left y hs₂_1)
          have hna : ¬ (0 < x * y ∧ x * y ≤ C / (s₁ * s₂)) := by
            rintro ⟨_, hxy_le⟩
            have hmul_le := (Nat.le_div_iff_mul_le (Nat.mul_pos hs₁_1 hs₂_1)).mp hxy_le
            have hprod_le : (s₁ * x) * (s₂ * y) ≤ N := by
              calc
                (s₁ * x) * (s₂ * y) = (x * y) * (s₁ * s₂) := by ring
                _ ≤ C := hmul_le
                _ ≤ N := hCN
            have hs₁x_le : s₁ * x ≤ X_v := by
              rw [hXv_def]
              exact (Nat.le_div_iff_mul_le (by omega : 0 < U)).mpr
                ((Nat.mul_le_mul_left _ hs₂y_gt.le).trans hprod_le)
            exact hs₁x_hi hs₁x_le
          rw [ite_eq_right hna]
      rw [sum_congr rfl hx_exp, sum_comm]
      refine sum_congr rfl fun s₂ _ => ?_
      dsimp only [F_pair, A₁, B₁, A₂, B₂]
      rw [slotInterval_eq b₁ i₁, slotInterval_eq b₂ i₂, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun y _ => ?_
      split_ifs <;> simp
    rw [sum_congr rfl hinner_s₁]
    dsimp [S_pair]
    rw [← sum_product']
  -- Bound each `F_pair ss` by `N / g^600` via `weighted_smoothRectangle_scaled_saving`
  have hEach_pair : ∀ ss ∈ S_pair,
      (∫ θ in α..(α + 1 / (H : ℝ)), ‖F_pair ss θ‖ ^ 2) ≤ (N : ℝ) / (g : ℝ) ^ 600 := by
    intro ss hss
    obtain ⟨hs₁, hs₂⟩ := mem_product.mp hss
    have h1 := hmem_s₁ ss.1 hs₁
    have h2 := hmem_s₂ ss.2 hs₂
    have hs_101 : ss.1 * ss.2 ≤ g ^ 101 := by
      calc
        ss.1 * ss.2 ≤ g ^ 50 * g ^ 50 := Nat.mul_le_mul h1.2 h2.2
        _ = g ^ 100 := by rw [← pow_add]
        _ ≤ g ^ 101 := pow_le_pow_right₀ hg1 (by norm_num : 100 ≤ 101)
    exact weighted_smoothRectangle_scaled_saving e₁ e₂
      hg hN hCN hH hNlo hNhi hRlo hRhi hRN hQR hQH hlog
      h1.1 h2.1 hs_101 hA₁_ge2 hAB₁ hA₂_ge2 hAB₂ hQq hqR happrox
  have hF_cont : ∀ ss ∈ S_pair, Continuous (F_pair ss) := by
    intro ss _
    dsimp only [F_pair]
    apply continuous_finsetSum; intro x _
    apply continuous_finsetSum; intro y _
    split_ifs
    · unfold OAI.Problem337.RealPhase.phase; fun_prop
    · fun_prop
  have hfin := finite_combination_energy S_pair c_pair F_pair hF_cont huv (by positivity) hEach_pair
  rw [intervalIntegral.integral_congr (fun θ _ => by rw [hid_res θ])]
  refine hfin.trans ?_
  have hcard_pair : (S_pair.card : ℝ) ≤ (g : ℝ) ^ 202 := by
    have hc : (S_pair.card : ℝ) = ((groupInterval b₁ t₁).card : ℝ) * ((groupInterval b₂ t₂).card : ℝ) := by
      dsimp [S_pair]; rw [card_product]; push_cast; rfl
    rw [hc]
    calc
      ((groupInterval b₁ t₁).card : ℝ) * ((groupInterval b₂ t₂).card : ℝ)
        ≤ (g : ℝ) ^ 101 * (g : ℝ) ^ 101 := mul_le_mul hcard₁ hcard₂ (Nat.cast_nonneg _) (by positivity)
      _ = (g : ℝ) ^ 202 := by ring
  have hcoeff_pair : (∑ ss ∈ S_pair, ‖c_pair ss‖ ^ 2) ≤ (g : ℝ) ^ 278 := by
    have heq : (∑ ss ∈ S_pair, ‖c_pair ss‖ ^ 2) =
        (∑ s₁ ∈ groupInterval b₁ t₁, ‖groupedCoeff HC₀ j₁ b₁ t₁ s₁‖ ^ 2) *
        (∑ s₂ ∈ groupInterval b₂ t₂, ‖groupedCoeff HC₀ j₂ b₂ t₂ s₂‖ ^ 2) := by
      dsimp only [S_pair, c_pair]
      rw [Finset.sum_product, sum_mul]
      refine sum_congr rfl fun s₁ _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun s₂ _ => ?_
      rw [norm_mul, mul_pow]
    rw [heq]
    calc
      (∑ s₁ ∈ groupInterval b₁ t₁, ‖groupedCoeff HC₀ j₁ b₁ t₁ s₁‖ ^ 2) *
          (∑ s₂ ∈ groupInterval b₂ t₂, ‖groupedCoeff HC₀ j₂ b₂ t₂ s₂‖ ^ 2)
        ≤ (g : ℝ) ^ 139 * (g : ℝ) ^ 139 :=
          mul_le_mul hcoeff₁ hcoeff₂ (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = (g : ℝ) ^ 278 := by ring
  calc
    (S_pair.card : ℝ) * (∑ ss ∈ S_pair, ‖c_pair ss‖ ^ 2) * ((N : ℝ) / (g : ℝ) ^ 600)
      ≤ ((g : ℝ) ^ 202 * (g : ℝ) ^ 278) * ((N : ℝ) / (g : ℝ) ^ 600) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hcard_pair hcoeff_pair (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
          (by positivity)
    _ = (N : ℝ) / (g : ℝ) ^ 120 := by
        have hg_ne : (g : ℝ) ≠ 0 := hgp.ne'
        field_simp [hg_ne]
    _ ≤ (N : ℝ) / (g : ℝ) ^ 14 :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg N) (pow_pos hgp 14)
          (pow_le_pow_right₀ hgr_ge1 (by norm_num : 14 ≤ 120))

private lemma one_le_zeta_pow_bal {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    1 ≤ (ArithmeticFunction.zeta ^ m) n := by
  induction m generalizing n with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; rw [zero_add, pow_one, ArithmeticFunction.zeta_apply_ne (by omega)]
    · rw [pow_succ, ArithmeticFunction.mul_apply]
      have hmem : (n, 1) ∈ n.divisorsAntidiagonal :=
        Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one n, by omega⟩
      calc
        1 = 1 * 1 := by ring
        _ ≤ (ArithmeticFunction.zeta ^ k) n * ArithmeticFunction.zeta 1 :=
            Nat.mul_le_mul (ih (by omega) hn) (by rw [ArithmeticFunction.zeta_apply_ne one_ne_zero])
        _ ≤ ∑ x ∈ n.divisorsAntidiagonal, (ArithmeticFunction.zeta ^ k) x.1 * ArithmeticFunction.zeta x.2 :=
            single_le_sum (f := fun x => (ArithmeticFunction.zeta ^ k) x.1 * ArithmeticFunction.zeta x.2)
              (fun _ _ => Nat.zero_le _) hmem

private lemma zeta_pow_mono_bal {m₁ m₂ n : ℕ} (_hm1 : 1 ≤ m₁) (hle : m₁ ≤ m₂) (hn : 1 ≤ n) :
    (ArithmeticFunction.zeta ^ m₁) n ≤ (ArithmeticFunction.zeta ^ m₂) n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  by_cases hd0 : d = 0
  · subst hd0; simp
  · rw [pow_add, ArithmeticFunction.mul_apply]
    have hmem : (n, 1) ∈ n.divisorsAntidiagonal :=
      Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one n, by omega⟩
    calc
      (ArithmeticFunction.zeta ^ m₁) n
        = (ArithmeticFunction.zeta ^ m₁) n * 1 := (mul_one _).symm
      _ ≤ (ArithmeticFunction.zeta ^ m₁) n * (ArithmeticFunction.zeta ^ d) 1 :=
          Nat.mul_le_mul_left _ (one_le_zeta_pow_bal (by omega) le_rfl)
      _ ≤ ∑ x ∈ n.divisorsAntidiagonal,
            (ArithmeticFunction.zeta ^ m₁) x.1 * (ArithmeticFunction.zeta ^ d) x.2 :=
          single_le_sum (f := fun x => (ArithmeticFunction.zeta ^ m₁) x.1 * (ArithmeticFunction.zeta ^ d) x.2)
            (fun _ _ => Nat.zero_le _) hmem

private lemma tailBox_zeta6_bound {U X_v HC₀ N j : ℕ} (hj : j < 3) (hU2 : 2 ≤ U)
    (hXv_N : X_v ≤ N) (b : Choice j) {v : ℕ} (hv : v ∈ Icc 1 X_v) :
    |tailBox U X_v HC₀ j b v| ≤
      ((ArithmeticFunction.zeta ^ 6) v : ℝ) * (1 + Real.log (64 * (N : ℝ))) := by
  have hv1 := (mem_Icc.mp hv).1
  have hN1 : 1 ≤ N := hv1.trans ((mem_Icc.mp hv).2.trans hXv_N)
  have hL64_ge1 : (1 : ℝ) ≤ 1 + Real.log (64 * (N : ℝ)) := by
    have h64 : (1 : ℝ) ≤ 64 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 64 * N)
    linarith only [Real.log_nonneg h64]
  dsimp only [tailBox]
  split_ifs with hwin
  · have hlv_ge1 : (1 : ℝ) ≤ Real.log (v : ℝ) := by
      apply Real.exp_le_exp.mp
      rw [Real.exp_log (by exact_mod_cast (by omega : 0 < v))]
      exact Real.exp_one_lt_three.le.trans (by exact_mod_cast (by omega : 3 ≤ v))
    have hlv_pos : 0 < Real.log (v : ℝ) := zero_lt_one.trans_le hlv_ge1
    rw [abs_div, abs_of_pos hlv_pos]
    have hbp : |boxProduct HC₀ j b v| ≤
        ((ArithmeticFunction.zeta ^ ((slots j).attach.card)) v : ℝ) *
          (Real.log (v : ℝ)) ^ (∑ i ∈ (slots j).attach, logDegree i.1) := by
      have hc := subproduct_coeff_bound (H := HC₀) b (slots j).attach v
      simpa only [boxProduct, Complex.norm_real, Real.norm_eq_abs] using hc
    have hdeg := subproduct_log_degree (slots j).attach subset_rfl
    have hcard_eq : (slots j).attach.card = 2 * (j + 1) := by rw [card_attach, slots, card_range]
    have hzeta_le : ((ArithmeticFunction.zeta ^ ((slots j).attach.card)) v : ℝ) ≤
        ((ArithmeticFunction.zeta ^ 6) v : ℝ) := by
      rw [hcard_eq]
      exact_mod_cast zeta_pow_mono_bal (by omega : 1 ≤ 2 * (j + 1)) (by omega : 2 * (j + 1) ≤ 6) hv1
    have hlog_div : (Real.log (v : ℝ)) ^ (∑ i ∈ (slots j).attach, logDegree i.1) / Real.log (v : ℝ) ≤ 1 := by
      rw [div_le_one hlv_pos]
      calc
        (Real.log (v : ℝ)) ^ (∑ i ∈ (slots j).attach, logDegree i.1)
          ≤ (Real.log (v : ℝ)) ^ 1 := pow_le_pow_right₀ hlv_ge1 hdeg
        _ = Real.log (v : ℝ) := pow_one _
    calc
      |boxProduct HC₀ j b v| / Real.log (v : ℝ)
        ≤ (((ArithmeticFunction.zeta ^ ((slots j).attach.card)) v : ℝ) *
            (Real.log (v : ℝ)) ^ (∑ i ∈ (slots j).attach, logDegree i.1)) / Real.log (v : ℝ) :=
          div_le_div_of_nonneg_right hbp hlv_pos.le
      _ = ((ArithmeticFunction.zeta ^ ((slots j).attach.card)) v : ℝ) *
            ((Real.log (v : ℝ)) ^ (∑ i ∈ (slots j).attach, logDegree i.1) / Real.log (v : ℝ)) :=
          mul_div_assoc _ _ _
      _ ≤ ((ArithmeticFunction.zeta ^ 6) v : ℝ) * 1 :=
          mul_le_mul hzeta_le hlog_div (by positivity) (Nat.cast_nonneg _)
      _ ≤ ((ArithmeticFunction.zeta ^ 6) v : ℝ) * (1 + Real.log (64 * (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hL64_ge1 (Nat.cast_nonneg _)
  · rw [abs_zero]; positivity

private lemma log2_nat_add_one_le_four_log_bal {N : ℕ} (hN : 4 ≤ N) :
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
set_option maxHeartbeats 1200000 in
/-- Unconditional proof of `BalancedPrimePairDeepCellBound N a` (`docs/chen-short-target-balanced-rough-cells.md`, Equation (1)). -/
theorem balanced_prime_pair_deep_cell_unconditional {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 40200) :
    ∀ᶠ N : ℕ in atTop, BalancedPrimePairDeepCellBound N a := by
  let ρ := a ^ 3
  let δ₀ := ρ / 100
  have hρ : 0 < ρ := pow_pos ha 3
  have hρ_le : ρ ≤ 1 / 1000000 := (pow_le_pow_left₀ ha.le ha' 3).trans (by norm_num)
  have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; positivity
  have hδ₀_hi : 5000 * δ₀ ≤ 1 / 8 := by dsimp [δ₀]; linarith only [hρ_le]
  have ho_log1 := ((isLittleO_log_rpow_rpow_atTop 1 hδ₀).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))
  have ho_log_bil := ((isLittleO_log_rpow_rpow_atTop 1 (show 0 < (2 / 5 : ℝ) * δ₀ by positivity)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))
  have ho_log186 := ((isLittleO_log_rpow_rpow_atTop 1 (show 0 < (1 / 20 : ℝ) * δ₀ by positivity)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))
  have ho_log12 := ((isLittleO_log_rpow_rpow_atTop 12 hδ₀).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / (2 * 49 * 4 ^ 12)))
  have ho_log5 := ((isLittleO_log_rpow_rpow_atTop 5 (show (0 : ℝ) < 1 / 20 by norm_num)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / (64 * 4 ^ 5)))
  have ho_K := ((isLittleO_log_rpow_rpow_atTop 1 (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 64))
  filter_upwards [
    ho_log1, ho_log_bil, ho_log186, ho_log12, ho_log5, ho_K,
    ((tendsto_rpow_atTop hδ₀).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop
      (max 1000000 (16 * (1 + Real.log 64))),
    ((tendsto_rpow_atTop (show 0 < (2 / 5 : ℝ) * δ₀ by positivity)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (32 * (1 + Real.log 2)),
    ((tendsto_rpow_atTop (show 0 < (1 / 20 : ℝ) * δ₀ by positivity)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (16 * (1 + Real.log 64)),
    ((tendsto_rpow_atTop (show (0 : ℝ) < 3 / 8 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2,
    ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 256,
    ((tendsto_rpow_atTop (show 0 < 9 / 20 - 1000 * δ₀ by linarith only [hδ₀_hi])).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 16,
    ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 20 - 11 * δ₀ by linarith only [hδ₀_hi])).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 8,
    ((tendsto_rpow_atTop (show (0 : ℝ) < 2 / 5 - 50 * δ₀ by linarith only [hδ₀_hi])).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 16,
    ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 - 17 / 40 - 40 * δ₀ by linarith only [hδ₀_hi])).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 24,
    ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 5 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 8,
    ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 40 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 129,
    eventually_ge_atTop (64 : ℕ)]
    with N ho_1 ho_bil ho_186 ho_12 ho_5 ho_K1 hg_big hg_bil_big hg_20_big
      hN38 hN12 hNR hN_err hN_25_g50 hN_Mh hN15 hN140 hN
  dsimp only [BalancedPrimePairDeepCellBound]
  obtain ⟨g, hg_def⟩ : ∃ y : ℕ, y = ⌊(N : ℝ) ^ δ₀⌋₊ := ⟨_, rfl⟩
  obtain ⟨H, hH_def⟩ : ∃ y : ℕ, y = Nat.sqrt N := ⟨_, rfl⟩
  obtain ⟨R_g, hRg_def⟩ : ∃ y : ℕ, y = H / g ^ 2000 := ⟨_, rfl⟩
  obtain ⟨U, hU_def⟩ : ∃ y : ℕ, y = ⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊ := ⟨_, rfl⟩
  change (max 1000000 (16 * (1 + Real.log 64)) : ℝ) ≤ (N : ℝ) ^ δ₀ at hg_big
  change (32 * (1 + Real.log 2) : ℝ) ≤ (N : ℝ) ^ ((2 / 5 : ℝ) * δ₀) at hg_bil_big
  change (16 * (1 + Real.log 64) : ℝ) ≤ (N : ℝ) ^ ((1 / 20 : ℝ) * δ₀) at hg_20_big
  change (2 : ℝ) ≤ (N : ℝ) ^ (3 / 8 : ℝ) at hN38
  change (256 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) at hN12
  change (16 : ℝ) ≤ (N : ℝ) ^ (9 / 20 - 1000 * δ₀) at hNR
  change (8 : ℝ) ≤ (N : ℝ) ^ (1 / 20 - 11 * δ₀) at hN_err
  change (16 : ℝ) ≤ (N : ℝ) ^ (2 / 5 - 50 * δ₀) at hN_25_g50
  change (24 : ℝ) ≤ (N : ℝ) ^ (1 / 2 - 17 / 40 - 40 * δ₀) at hN_Mh
  change (8 : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ) at hN15
  change (129 : ℝ) ≤ (N : ℝ) ^ (1 / 40 : ℝ) at hN140
  rw [← hg_def, ← hH_def, ← hRg_def, ← hU_def]
  intro C hCN α r_rat hQq hqR happrox
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hlogN_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    apply Real.exp_le_exp.mp; rw [Real.exp_log hN_pos]
    exact Real.exp_one_lt_three.le.trans (by exact_mod_cast (by omega : 3 ≤ N))
  -- 1. Scale bounds on `g`, `H`, `R_g`, `U`
  have hg_1M_r : (1000000 : ℝ) ≤ (N : ℝ) ^ δ₀ := (le_max_left _ _).trans hg_big
  have hg_log64_r : 16 * (1 + Real.log 64) ≤ (N : ℝ) ^ δ₀ := (le_max_right _ _).trans hg_big
  have hg_ge : 1000000 ≤ g := by rw [hg_def]; exact (Nat.le_floor_iff (by positivity)).mpr hg_1M_r
  have hg1 : 1 ≤ g := (by norm_num : 1 ≤ 1000000).trans hg_ge
  have hg_pos : 0 < g := hg1
  have hgr_pos : (0 : ℝ) < g := by exact_mod_cast hg1
  have hgr_ge1 : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  have hg_le : (g : ℝ) ≤ (N : ℝ) ^ δ₀ := by rw [hg_def]; exact Nat.floor_le (by positivity)
  have hg_lo : (1 / 2 : ℝ) * (N : ℝ) ^ δ₀ ≤ (g : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((N : ℝ) ^ δ₀); rw [← hg_def] at hlt
    linarith only [hlt, hg_1M_r]
  have hg_pow_le : ∀ m : ℕ, (g : ℝ) ^ m ≤ (N : ℝ) ^ ((m : ℝ) * δ₀) := fun m => by
    refine (pow_le_pow_left₀ hgr_pos.le hg_le m).trans_eq ?_
    rw [← Real.rpow_mul_natCast hN_pos.le]; congr 1; ring
  have hH_sq_le : H ^ 2 ≤ N := by rw [hH_def]; exact Nat.sqrt_le' N
  have hN_lt_H1 : N < (H + 1) ^ 2 := by rw [hH_def]; exact Nat.lt_succ_sqrt' N
  have hH1 : 1 ≤ H := by rw [hH_def]; exact Nat.le_sqrt'.mpr (by omega)
  have hHr_pos : (0 : ℝ) < H := by exact_mod_cast hH1
  have huv : α ≤ α + 1 / (H : ℝ) := by linarith only [one_div_pos.mpr hHr_pos]
  have hNlo : (H : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hH_sq_le
  have hNhi : (N : ℝ) ≤ 12 * (H : ℝ) ^ 2 := by
    have hww : H ≤ H ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) H
    have hnat : N ≤ 12 * H ^ 2 := by
      have hexp : (H + 1) ^ 2 = H ^ 2 + 2 * H + 1 := by ring
      linarith only [hN_lt_H1, hexp, hH1, hww]
    exact_mod_cast hnat
  have hH_lo_root : (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) ≤ (H : ℝ) := by
    have hlt_r : (N : ℝ) < ((H : ℝ) + 1) ^ 2 := by exact_mod_cast hN_lt_H1
    have hs := Real.sqrt_lt_sqrt hN_pos.le hlt_r
    rw [Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (H : ℝ) + 1)] at hs
    linarith only [hN12, hs]
  have hH_le_N : H ≤ N := by rw [hH_def]; exact Nat.sqrt_le_self N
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
  have hg50_le_N : g ^ 50 ≤ N := by
    have hr : ((g ^ 50 : ℕ) : ℝ) ≤ (N : ℝ) := by
      push_cast
      exact ((pow_le_pow_right₀ hgr_ge1 (by norm_num : 50 ≤ 5000)).trans hg5000_H).trans
        (by exact_mod_cast hH_le_N)
    exact_mod_cast hr
  have hg16_le_N : (g : ℝ) ^ 16 ≤ (N : ℝ) :=
    ((pow_le_pow_right₀ hgr_ge1 (by norm_num : 16 ≤ 5000)).trans hg5000_H).trans
      (by exact_mod_cast hH_le_N)
  have hg2000_pos : 0 < g ^ 2000 := pow_pos hg_pos 2000
  have hg2000_rpos : (0 : ℝ) < (g : ℝ) ^ 2000 := by exact_mod_cast hg2000_pos
  have hg2000_le : (g : ℝ) ^ 2000 ≤ (N : ℝ) ^ (1 / 20 : ℝ) :=
    (hg_pow_le 2000).trans (Real.rpow_le_rpow_of_exponent_le hN1.le (by push_cast; linarith only [hδ₀_hi]))
  have hRg_div_lt : (H : ℝ) < (g : ℝ) ^ 2000 * ((R_g : ℝ) + 1) := by
    have h := Nat.lt_mul_div_succ H hg2000_pos; rw [← hRg_def] at h; exact_mod_cast h
  have hRg_succ_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (9 / 20 : ℝ) ≤ (R_g : ℝ) + 1 := by
    have hmul : (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (1 / 20 : ℝ) * ((R_g : ℝ) + 1) :=
      hH_lo_root.trans (hRg_div_lt.le.trans (mul_le_mul_of_nonneg_right hg2000_le (by positivity)))
    have hsplit : (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) ^ (1 / 20 : ℝ) * (N : ℝ) ^ (9 / 20 : ℝ) := by
      rw [← Real.rpow_add hN_pos]; congr 1; norm_num
    rw [hsplit] at hmul
    have hp20 := Real.rpow_pos_of_pos hN_pos (1 / 20 : ℝ)
    have hmul' : (N : ℝ) ^ (1 / 20 : ℝ) * ((1 / 2 : ℝ) * (N : ℝ) ^ (9 / 20 : ℝ)) ≤
        (N : ℝ) ^ (1 / 20 : ℝ) * ((R_g : ℝ) + 1) := by
      calc
        (N : ℝ) ^ (1 / 20 : ℝ) * ((1 / 2 : ℝ) * (N : ℝ) ^ (9 / 20 : ℝ))
          = (1 / 2 : ℝ) * ((N : ℝ) ^ (1 / 20 : ℝ) * (N : ℝ) ^ (9 / 20 : ℝ)) := by ring
        _ ≤ _ := hmul
    exact le_of_mul_le_mul_left hmul' hp20
  have hN920_ge : (16 : ℝ) ≤ (N : ℝ) ^ (9 / 20 : ℝ) :=
    hNR.trans (Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith only [hδ₀]))
  have hRg_lo : (1 / 4 : ℝ) * (N : ℝ) ^ (9 / 20 : ℝ) ≤ (R_g : ℝ) := by
    linarith only [hRg_succ_lo, hN920_ge]
  have hRg_ge1 : 1 ≤ R_g := by exact_mod_cast (show (1 : ℝ) ≤ R_g by linarith only [hRg_lo, hN920_ge])
  have hRlo : (H : ℝ) / (2 * (g : ℝ) ^ 2000) ≤ (R_g : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have h1r : (1 : ℝ) ≤ (R_g : ℝ) := by exact_mod_cast hRg_ge1
    have h2 : (R_g : ℝ) + 1 ≤ 2 * (R_g : ℝ) := by linarith only [h1r]
    have hm := mul_le_mul_of_nonneg_left h2 hg2000_rpos.le
    linarith only [hRg_div_lt, hm]
  have hRg_le_H : R_g ≤ H := by rw [hRg_def]; exact Nat.div_le_self H (g ^ 2000)
  have hRhi : (R_g : ℝ) ≤ (H : ℝ) := by exact_mod_cast hRg_le_H
  have hRN : R_g ≤ N := hRg_le_H.trans hH_le_N
  have hQR : 2 * (g : ℝ) ^ 1000 ≤ (R_g : ℝ) := by
    have hg1000 : (g : ℝ) ^ 1000 ≤ (N : ℝ) ^ (1000 * δ₀) := by
      simpa only [Nat.cast_ofNat] using hg_pow_le 1000
    calc
      2 * (g : ℝ) ^ 1000 ≤ 2 * (N : ℝ) ^ (1000 * δ₀) := by gcongr
      _ = (1 / 4 : ℝ) * (8 * (N : ℝ) ^ (1000 * δ₀)) := by ring
      _ ≤ (1 / 4 : ℝ) * ((N : ℝ) ^ (9 / 20 - 1000 * δ₀) * (N : ℝ) ^ (1000 * δ₀)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (by linarith only [hNR]) (by positivity)) (by norm_num)
      _ = (1 / 4 : ℝ) * (N : ℝ) ^ (9 / 20 : ℝ) := by rw [← Real.rpow_add hN_pos]; congr 2; ring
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
  -- 2. Logarithmic and Type II hypotheses
  have hlog64N : 1 + Real.log (64 * (N : ℝ)) ≤ (g : ℝ) := by
    have ho' : Real.log (N : ℝ) / (N : ℝ) ^ δ₀ < 1 / 16 := by
      simpa only [Function.comp_apply, Real.rpow_one] using ho_1
    have hlogN_le := (div_lt_iff₀ (Real.rpow_pos_of_pos hN_pos δ₀)).mp ho'
    have hl_split : Real.log (64 * (N : ℝ)) = Real.log 64 + Real.log (N : ℝ) :=
      Real.log_mul (by norm_num) hN_pos.ne'
    linarith only [hl_split, hlogN_le, hg_log64_r, hg_lo]
  have hg_bil_lo : (1 / 2 : ℝ) * (N : ℝ) ^ ((2 / 5 : ℝ) * δ₀) ≤ (g : ℝ) ^ (2 / 5 : ℝ) := by
    have h1 : ((1 / 2 : ℝ) * (N : ℝ) ^ δ₀) ^ (2 / 5 : ℝ) ≤ (g : ℝ) ^ (2 / 5 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hg_lo (by positivity)
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hN_pos.le] at h1
    have h12 : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 / 5 : ℝ) := by
      have hp := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1) (by norm_num : (2 / 5 : ℝ) ≤ 1)
      simpa only [Real.rpow_one] using hp
    calc
      (1 / 2 : ℝ) * (N : ℝ) ^ ((2 / 5 : ℝ) * δ₀)
        ≤ (1 / 2 : ℝ) ^ (2 / 5 : ℝ) * (N : ℝ) ^ (δ₀ * (2 / 5 : ℝ)) := by
          rw [mul_comm (2 / 5 : ℝ) δ₀]
          exact mul_le_mul_of_nonneg_right h12 (by positivity)
      _ ≤ (g : ℝ) ^ (2 / 5 : ℝ) := h1
  have hg_bil16 : (16 : ℝ) ≤ (g : ℝ) ^ (2 / 5 : ℝ) := by
    have hl2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith only [hg_bil_lo, hg_bil_big, hl2]
  have hlog2q_bil : 1 + Real.log (2 * (N : ℝ)) ≤ (g : ℝ) ^ (2 / 5 : ℝ) := by
    have ho' : Real.log (N : ℝ) / (N : ℝ) ^ ((2 / 5 : ℝ) * δ₀) < 1 / 16 := by
      simpa only [Function.comp_apply, Real.rpow_one] using ho_bil
    have h1 := (div_lt_iff₀ (Real.rpow_pos_of_pos hN_pos _)).mp ho'
    have hl_split : Real.log (2 * (N : ℝ)) = Real.log 2 + Real.log (N : ℝ) :=
      Real.log_mul (by norm_num) hN_pos.ne'
    have hl2_nn : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith only [hl_split, h1, hg_bil_big, hg_bil_lo, hl2_nn]
  have hlog64_pow : 65 * (1 + Real.log (64 * (N : ℝ))) ^ 186 ≤ (g : ℝ) ^ 20 := by
    have ho' : Real.log (N : ℝ) / (N : ℝ) ^ ((1 / 20 : ℝ) * δ₀) < 1 / 16 := by
      simpa only [Function.comp_apply, Real.rpow_one] using ho_186
    have h1 := (div_lt_iff₀ (Real.rpow_pos_of_pos hN_pos _)).mp ho'
    have hl_split : Real.log (64 * (N : ℝ)) = Real.log 64 + Real.log (N : ℝ) :=
      Real.log_mul (by norm_num) hN_pos.ne'
    have hl64_nn : (0 : ℝ) ≤ Real.log 64 := Real.log_nonneg (by norm_num)
    have hL_le : 1 + Real.log (64 * (N : ℝ)) ≤ (1 / 2 : ℝ) * (N : ℝ) ^ ((1 / 20 : ℝ) * δ₀) := by
      linarith only [hl_split, h1, hg_20_big, hl64_nn]
    have hL1_ge1 : (1 : ℝ) ≤ 1 + Real.log (64 * (N : ℝ)) := by
      linarith only [Real.log_nonneg (show (1 : ℝ) ≤ 64 * (N : ℝ) by linarith only [hN1])]
    have hL20 : (1 + Real.log (64 * (N : ℝ))) ^ 20 ≤ (g : ℝ) := by
      have hp20 := pow_le_pow_left₀ (by linarith only [hL1_ge1]) hL_le 20
      rw [mul_pow, ← Real.rpow_mul_natCast hN_pos.le] at hp20
      have he : ((1 / 20 : ℝ) * δ₀) * (20 : ℕ) = δ₀ := by push_cast; ring
      rw [he] at hp20
      have h12_20 : ((1 / 2 : ℝ) ^ 20) ≤ 1 / 2 := by norm_num
      exact hp20.trans ((mul_le_mul_of_nonneg_right h12_20 (by positivity)).trans hg_lo)
    have hL186 : (1 + Real.log (64 * (N : ℝ))) ^ 186 ≤ (g : ℝ) ^ 19 := by
      have hle200 : (1 + Real.log (64 * (N : ℝ))) ^ 186 ≤ ((1 + Real.log (64 * (N : ℝ))) ^ 20) ^ 19 := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ hL1_ge1 (by norm_num : 186 ≤ 20 * 19)
      exact hle200.trans (pow_le_pow_left₀ (by positivity) hL20 19)
    have h65_g : (65 : ℝ) ≤ g := by exact_mod_cast ((by norm_num : 65 ≤ 1000000).trans hg_ge)
    calc
      65 * (1 + Real.log (64 * (N : ℝ))) ^ 186
        ≤ (g : ℝ) * (g : ℝ) ^ 19 := mul_le_mul h65_g hL186 (by positivity) hgr_pos.le
      _ = (g : ℝ) ^ 20 := by ring
  have hN25_ge8 : (8 : ℝ) ≤ (N : ℝ) ^ (2 / 5 : ℝ) :=
    hN15.trans (Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num))
  have hU_le_r : (U : ℝ) ≤ (N : ℝ) ^ (2 / 5 : ℝ) := by
    rw [hU_def]; exact Nat.floor_le (by positivity)
  have hU_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ) ≤ (U : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((N : ℝ) ^ (2 / 5 : ℝ)); rw [← hU_def] at hlt
    linarith only [hlt, hN25_ge8]
  have hU4 : 4 ≤ U := by exact_mod_cast (show (4 : ℝ) ≤ U by linarith only [hU_lo, hN25_ge8])
  have hU_le_N : U ≤ N := by
    have hr : (U : ℝ) ≤ (N : ℝ) := hU_le_r.trans (by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num : (2 / 5 : ℝ) ≤ 1))
    exact_mod_cast hr
  have hlogU_lo : (1 / 5 : ℝ) * Real.log (N : ℝ) ≤ Real.log (U : ℝ) := by
    have hU_ge_15 : (N : ℝ) ^ (1 / 5 : ℝ) ≤ (U : ℝ) := by
      have hm : 2 * (N : ℝ) ^ (1 / 5 : ℝ) ≤ (N : ℝ) ^ (2 / 5 : ℝ) := by
        calc
          2 * (N : ℝ) ^ (1 / 5 : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ) * (N : ℝ) ^ (1 / 5 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith only [hN15]) (by positivity)
          _ = (N : ℝ) ^ (2 / 5 : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
      linarith only [hm, hU_lo]
    have hl := Real.log_le_log (Real.rpow_pos_of_pos hN_pos _) hU_ge_15
    rwa [Real.log_rpow hN_pos] at hl
  have hK_pow : (KGrid N : ℝ) ≤ (N : ℝ) ^ 52 := by
    have ho' : Real.log (N : ℝ) / (N : ℝ) < 1 / 64 := by
      simpa only [Function.comp_apply, Real.rpow_one] using ho_K1
    have h1 := (div_lt_iff₀ hN_pos).mp ho'
    have hl128 : Real.log (128 * (N : ℝ)) ≤ (N : ℝ) := by
      have hs : Real.log (128 * (N : ℝ)) = Real.log 128 + Real.log (N : ℝ) :=
        Real.log_mul (by norm_num) hN_pos.ne'
      have hl128_lt : Real.log 128 ≤ 7 := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 128)
        -- wait: 127 > 7, just use `128 ≤ 2 * N` (`64 ≤ N`)!
        have h64 : (64 : ℝ) ≤ N := by exact_mod_cast hN
        linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
          show Real.log 128 = 7 * Real.log 2 by
            rw [show (128 : ℝ) = 2 ^ 7 by norm_num, Real.log_pow]; push_cast; rfl]
      have h64 : (64 : ℝ) ≤ N := by exact_mod_cast hN
      linarith only [hs, hl128_lt, h1, h64]
    have hceil := (Nat.ceil_lt_add_one (show 0 ≤ 4 * LGrid N * Real.log (128 * (N : ℝ)) by
      dsimp [LGrid]; exact mul_nonneg (by positivity)
        (Real.log_nonneg (by linarith only [hN1])))).le
    calc
      (KGrid N : ℝ) ≤ 4 * LGrid N * Real.log (128 * (N : ℝ)) + 1 := hceil
      _ ≤ 4 * (4 * (N : ℝ) ^ 50) * (N : ℝ) + 1 := by
          dsimp [LGrid]
          linarith only [mul_le_mul_of_nonneg_left hl128 (show 0 ≤ 4 * (4 * (N : ℝ) ^ 50) by positivity)]
      _ = 16 * (N : ℝ) ^ 51 + 1 := by ring
      _ ≤ (N : ℝ) ^ 52 := by
          have h64 : (64 : ℝ) ≤ N := by exact_mod_cast hN
          have hp51 : (1 : ℝ) ≤ (N : ℝ) ^ 51 := one_le_pow₀ hN1.le
          have hmul : 17 * (N : ℝ) ^ 51 ≤ (N : ℝ) * (N : ℝ) ^ 51 :=
            mul_le_mul_of_nonneg_right (by linarith only [h64]) (by positivity)
          have heq52 : (N : ℝ) * (N : ℝ) ^ 51 = (N : ℝ) ^ 52 := by ring
          linarith only [hp51, hmul, heq52]
  have hh6_lo : (1 / 24 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) ≤ ((H / 6 : ℕ) : ℝ) := by
    have hlt : H < 6 * (H / 6 + 1) := by
      have h := Nat.lt_mul_div_succ H (by decide : 0 < 6)
      omega
    have hlt_r : (H : ℝ) < 6 * (((H / 6 : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
    linarith only [hH_lo_root, hN12, hlt_r]
  have hM_h_gap : (N : ℝ) ^ (17 / 40 : ℝ) * (g : ℝ) ^ 40 ≤ ((H / 6 : ℕ) : ℝ) := by
    have hg40 : (g : ℝ) ^ 40 ≤ (N : ℝ) ^ (40 * δ₀) := by
      simpa only [Nat.cast_ofNat] using hg_pow_le 40
    calc
      (N : ℝ) ^ (17 / 40 : ℝ) * (g : ℝ) ^ 40
        ≤ (N : ℝ) ^ (17 / 40 : ℝ) * (N : ℝ) ^ (40 * δ₀) :=
          mul_le_mul_of_nonneg_left hg40 (by positivity)
      _ = (1 / 24 : ℝ) * (24 * ((N : ℝ) ^ (17 / 40 : ℝ) * (N : ℝ) ^ (40 * δ₀))) := by ring
      _ ≤ (1 / 24 : ℝ) * ((N : ℝ) ^ (1 / 2 - 17 / 40 - 40 * δ₀) *
            ((N : ℝ) ^ (17 / 40 : ℝ) * (N : ℝ) ^ (40 * δ₀))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hN_Mh (by positivity)) (by norm_num)
      _ = (1 / 24 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
          congr 1; rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; congr 1; ring
      _ ≤ ((H / 6 : ℕ) : ℝ) := hh6_lo
  have hq_h_gap : (R_g : ℝ) * (g : ℝ) ^ 40 ≤ ((H / 6 : ℕ) : ℝ) := by
    have h24 : 24 * g ^ 40 ≤ g ^ 2000 := by
      have hp24 : 24 ≤ g := (by norm_num : 24 ≤ 1000000).trans hg_ge
      calc
        24 * g ^ 40 ≤ g * g ^ 40 := Nat.mul_le_mul_right _ hp24
        _ = g ^ 41 := (pow_succ' g 40).symm
        _ ≤ g ^ 2000 := pow_le_pow_right₀ hg1 (by norm_num : 41 ≤ 2000)
    have hnat : 24 * (R_g * g ^ 40) ≤ H := by
      calc
        24 * (R_g * g ^ 40) = (24 * g ^ 40) * R_g := by ring
        _ ≤ g ^ 2000 * R_g := Nat.mul_le_mul_right R_g h24
        _ ≤ H := by rw [hRg_def]; exact Nat.mul_div_le H (g ^ 2000)
    have h1 : 24 * ((R_g : ℝ) * (g : ℝ) ^ 40) ≤ (H : ℝ) := by exact_mod_cast hnat
    have h2 : (H : ℝ) ≤ 6 * (((H / 6 : ℕ) : ℝ) + 1) := by
      have hnat2 : H ≤ 6 * (H / 6 + 1) := (Nat.lt_mul_div_succ H (by decide : 0 < 6)).le
      exact_mod_cast hnat2
    have hh6_ge1 : (1 : ℝ) ≤ ((H / 6 : ℕ) : ℝ) := by linarith only [hh6_lo, hN12]
    linarith only [h1, h2, hh6_ge1]
  -- Error budgets for `indBal_prefix_of_mangoldtTail_conv`
  have hErr_budget : 64 * (N : ℝ) ^ (9 / 10 : ℝ) * (((Nat.log 2 N + 1 : ℕ) : ℝ) ^ 5) ≤
      (N : ℝ) / (g : ℝ) ^ 11 := by
    have hl2 := log2_nat_add_one_le_four_log_bal (by omega : 4 ≤ N)
    have hp5 : (((Nat.log 2 N + 1 : ℕ) : ℝ) ^ 5) ≤ (4 ^ 5 : ℝ) * (Real.log (N : ℝ)) ^ 5 :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hl2 5).trans_eq (by ring)
    have ho' : (Real.log (N : ℝ)) ^ 5 / (N : ℝ) ^ (1 / 20 : ℝ) < 1 / (64 * 4 ^ 5) := by
      simpa only [Function.comp_apply, Real.rpow_ofNat] using ho_5
    have h1 := (div_lt_iff₀ (Real.rpow_pos_of_pos hN_pos _)).mp ho'
    have hlog5_N : 64 * (((Nat.log 2 N + 1 : ℕ) : ℝ) ^ 5) ≤ (N : ℝ) ^ (1 / 20 : ℝ) := by
      linarith only [hp5, h1]
    have hg11 : (g : ℝ) ^ 11 ≤ (N : ℝ) ^ (11 * δ₀) := by
      simpa only [Nat.cast_ofNat] using hg_pow_le 11
    rw [le_div_iff₀ (pow_pos hgr_pos 11)]
    calc
      64 * (N : ℝ) ^ (9 / 10 : ℝ) * (((Nat.log 2 N + 1 : ℕ) : ℝ) ^ 5) * (g : ℝ) ^ 11
        = (N : ℝ) ^ (9 / 10 : ℝ) * (64 * (((Nat.log 2 N + 1 : ℕ) : ℝ) ^ 5)) * (g : ℝ) ^ 11 := by ring
      _ ≤ (N : ℝ) ^ (9 / 10 : ℝ) * (N : ℝ) ^ (1 / 20 : ℝ) * (N : ℝ) ^ (11 * δ₀) := by
          apply mul_le_mul _ hg11 (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hlog5_N (by positivity)
      _ ≤ (N : ℝ) ^ (9 / 10 : ℝ) * (N : ℝ) ^ (1 / 20 : ℝ) *
            ((N : ℝ) ^ (1 / 20 - 11 * δ₀) * (N : ℝ) ^ (11 * δ₀)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact le_mul_of_one_le_left (by positivity) (by linarith only [hN_err])
      _ = (N : ℝ) := by
          rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
          convert Real.rpow_one (N : ℝ) using 2; ring
  have hSq_budget : 8 * (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) / (g : ℝ) ^ 11 := by
    have hg11 : (g : ℝ) ^ 11 ≤ (N : ℝ) ^ (11 * δ₀) := by
      simpa only [Nat.cast_ofNat] using hg_pow_le 11
    rw [le_div_iff₀ (pow_pos hgr_pos 11)]
    have hle_exp : (N : ℝ) ^ (1 / 20 - 11 * δ₀) ≤ (N : ℝ) ^ (1 / 2 - 11 * δ₀) :=
      Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith only)
    calc
      8 * (N : ℝ) ^ (1 / 2 : ℝ) * (g : ℝ) ^ 11
        ≤ (N : ℝ) ^ (1 / 2 - 11 * δ₀) * (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (11 * δ₀) := by
          apply mul_le_mul _ hg11 (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right (hN_err.trans hle_exp) (by positivity)
      _ = (N : ℝ) := by
          rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
          convert Real.rpow_one (N : ℝ) using 2; ring
  -- 3. Bound `convReal (mangoldtTail U N) (mangoldtTail U N)` by `N / g^11`
  let X_v := N / U
  let HC₀ := rangeCutoff (X_v : ℝ) 3
  -- Box-count `L¹` budget: `7 * (Nat.log 2 N + 1)^6 ≤ g^(1/2)`, i.e. `49 * (Nat.log 2 N + 1)^12 ≤ g`
  have hbox_l1_sq : (7 * (((Nat.log 2 N + 1 : ℕ) : ℝ) ^ 6)) ^ 2 ≤ (g : ℝ) := by
    have hl2 := log2_nat_add_one_le_four_log_bal (by omega : 4 ≤ N)
    have hp12 : (7 * (((Nat.log 2 N + 1 : ℕ) : ℝ) ^ 6)) ^ 2 ≤
        (49 * 4 ^ 12 : ℝ) * (Real.log (N : ℝ)) ^ 12 := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hl2 12
      calc
        (7 * (((Nat.log 2 N + 1 : ℕ) : ℝ) ^ 6)) ^ 2
          = 49 * (((Nat.log 2 N + 1 : ℕ) : ℝ) ^ 12) := by ring
        _ ≤ 49 * ((4 * Real.log (N : ℝ)) ^ 12) := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = (49 * 4 ^ 12 : ℝ) * (Real.log (N : ℝ)) ^ 12 := by ring
    have ho' : (Real.log (N : ℝ)) ^ 12 / (N : ℝ) ^ δ₀ < 1 / (2 * 49 * 4 ^ 12) := by
      simpa only [Function.comp_apply, Real.rpow_ofNat] using ho_12
    have h2 := (div_lt_iff₀ (Real.rpow_pos_of_pos hN_pos δ₀)).mp ho'
    linarith only [hp12, h2, hg_lo]
  have hXv_le_N : X_v ≤ N := Nat.div_le_self N U
  have hHC₀_le_Xv : HC₀ ≤ X_v := by
    dsimp [HC₀, rangeCutoff]
    by_cases hX0 : X_v = 0
    · rw [hX0]; simp
    have hX1 : (1 : ℝ) ≤ X_v := by exact_mod_cast (Nat.pos_of_ne_zero hX0)
    have hr : (X_v : ℝ) ^ (1 / (3 : ℝ)) ≤ (X_v : ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (1 / (3 : ℝ)) ≤ 1)
    exact_mod_cast (Nat.floor_le (by positivity)).trans hr
  have hXv_le_2N35 : (X_v : ℝ) ≤ 2 * (N : ℝ) ^ (3 / 5 : ℝ) := by
    have h1 : (X_v : ℝ) * (U : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.div_mul_le_self N U
    have h2 : (X_v : ℝ) * ((1 / 2 : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ)) ≤ (N : ℝ) :=
      (mul_le_mul_of_nonneg_left hU_lo (Nat.cast_nonneg _)).trans h1
    have hsplit : (N : ℝ) = (2 * (N : ℝ) ^ (3 / 5 : ℝ)) * ((1 / 2 : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ)) := by
      have hr : (N : ℝ) ^ (3 / 5 : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ) = (N : ℝ) := by
        rw [← Real.rpow_add hN_pos]; norm_num
      linarith only [hr]
    exact le_of_mul_le_mul_right (h2.trans_eq hsplit) (by positivity)
  -- Helper classifying any active box `b ∈ activeChoices X_v HC₀ j (Ioc U X_v)` (`j < 3`)
  -- into either Type II (`g^50 ≤ upperNat ≤ N^(17/40)`) or 1-large-smooth-slot Residual!
  have hclassify_box : ∀ (j : ℕ) (hj : j < 3) (b : Choice j),
      b ∈ activeChoices X_v HC₀ j (Ioc U X_v) →
      (∃ t ⊆ (slots j).attach,
        (g : ℝ) ^ 50 ≤ (upperNat b t : ℝ) ∧ (upperNat b t : ℝ) ≤ (N : ℝ) ^ (17 / 40 : ℝ)) ∨
      (∃ (t : Finset {i // i ∈ slots j}) (i_sm : {i // i ∈ slots j}),
        t ⊆ (slots j).attach ∧ i_sm.1 < j + 1 ∧ (slots j).attach \ t = {i_sm} ∧
        upperNat b t ≤ g ^ 50 ∧ U < 2 ^ (b i_sm.1 i_sm.2)) := by
    intro j hj b hb
    obtain ⟨hb_ch, v_wit, hv_mem, hv_nz⟩ := mem_filter.mp hb
    obtain ⟨hv_gt_U, hv_le_Xv⟩ := mem_Ioc.mp hv_mem
    have hAB_grp : ((g : ℝ) ^ 50) ^ 2 ≤ (N : ℝ) ^ (17 / 40 : ℝ) := by
      rw [← pow_mul]
      exact (hg_pow_le 100).trans
        (Real.rpow_le_rpow_of_exponent_le hN1.le (by push_cast; linarith only [hδ₀_hi]))
    have hXB_grp : 64 * (X_v : ℝ) < ((N : ℝ) ^ (17 / 40 : ℝ)) ^ 3 := by
      have h64X : 64 * (X_v : ℝ) ≤ 128 * (N : ℝ) ^ (3 / 5 : ℝ) := by linarith only [hXv_le_2N35]
      have hcube_eq : ((N : ℝ) ^ (17 / 40 : ℝ)) ^ 3 = (N : ℝ) ^ (27 / 40 : ℝ) * (N : ℝ) ^ (3 / 5 : ℝ) := by
        rw [← Real.rpow_mul_natCast hN_pos.le, ← Real.rpow_add hN_pos]; congr 1; norm_num
      have h129 : (129 : ℝ) ≤ (N : ℝ) ^ (27 / 40 : ℝ) :=
        hN140.trans (Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num))
      rw [hcube_eq]
      have hp35 := Real.rpow_pos_of_pos hN_pos (3 / 5 : ℝ)
      have hm := mul_le_mul_of_nonneg_right h129 hp35.le
      linarith only [h64X, hm, hp35]
    rcases box_grouping hj b hv_nz (one_le_pow₀ hgr_ge1) hAB_grp
      (by exact_mod_cast hv_le_Xv) hXB_grp with ⟨t, ht, ht_lo, ht_hi⟩ | ⟨hsmall, hcard_le2, hdich⟩
    · left
      exact ⟨t, ht, by simpa only [GoldbachBeaumontHigh.cast_upperNat] using ht_lo,
        by simpa only [GoldbachBeaumontHigh.cast_upperNat] using ht_hi⟩
    · right
      let t := (slots j).attach.filter (fun i => upper j b i < (g : ℝ) ^ 50)
      let S := (slots j).attach.filter (fun i => (N : ℝ) ^ (17 / 40 : ℝ) < upper j b i)
      have ht_sub : t ⊆ (slots j).attach := filter_subset _ _
      have hsdiff_eq : (slots j).attach \ t = S := by
        ext i; simp only [t, S, Finset.mem_sdiff, mem_filter]
        constructor
        · rintro ⟨hi, hnot⟩
          exact ⟨hi, (hdich i hi).resolve_left (fun hlt => hnot ⟨hi, hlt⟩)⟩
        · rintro ⟨hi, hgt⟩
          refine ⟨hi, fun hlt => ?_⟩
          have hg50_le_B : (g : ℝ) ^ 50 ≤ (N : ℝ) ^ (17 / 40 : ℝ) :=
            (le_self_pow₀ (one_le_pow₀ hgr_ge1) (by decide : 2 ≠ 0)).trans hAB_grp
          linarith only [hlt, hgt, hg50_le_B]
      have hup_t_lt : (upperNat b t : ℝ) < (g : ℝ) ^ 50 := by
        simpa only [GoldbachBeaumontHigh.cast_upperNat] using hsmall
      have hup_t_le : upperNat b t ≤ g ^ 50 := by exact_mod_cast hup_t_lt.le
      have hg50_lt_U : (g : ℝ) ^ 50 ≤ (U : ℝ) := by
        have h1 : 2 * (g : ℝ) ^ 50 ≤ (N : ℝ) ^ (2 / 5 : ℝ) := by
          have hg50 : (g : ℝ) ^ 50 ≤ (N : ℝ) ^ (50 * δ₀) := by
            simpa only [Nat.cast_ofNat] using hg_pow_le 50
          calc
            2 * (g : ℝ) ^ 50 ≤ (N : ℝ) ^ (2 / 5 - 50 * δ₀) * (N : ℝ) ^ (50 * δ₀) :=
              mul_le_mul (by linarith only [hN_25_g50]) hg50 (by positivity) (by positivity)
            _ = (N : ℝ) ^ (2 / 5 : ℝ) := by rw [← Real.rpow_add hN_pos]; congr 1; ring
        linarith only [h1, hU_lo]
      -- `S` cannot be empty (`v_wit > U ≥ g^50 > upperNat b t`)
      have hS_ne_emp : S.Nonempty := by
        by_contra hemp
        rw [not_nonempty_iff_eq_empty] at hemp
        have ht_all : t = (slots j).attach := by
          ext i; constructor
          · exact fun h => ht_sub h
          · intro hi; by_contra hnt
            have : i ∈ S := by rw [← hsdiff_eq]; exact Finset.mem_sdiff.mpr ⟨hi, hnt⟩
            rw [hemp] at this; exact notMem_empty i this
        have hv_le_up : (v_wit : ℝ) ≤ (upperNat b (slots j).attach : ℝ) := by
          rw [GoldbachBeaumontHigh.cast_upperNat]
          exact (subproduct_support b (slots j).attach hv_nz).2
        rw [← ht_all] at hv_le_up
        have hv_gt_r : (U : ℝ) < (v_wit : ℝ) := by exact_mod_cast hv_gt_U
        linarith only [hv_le_up, hup_t_lt, hg50_lt_U, hv_gt_r]
      -- `S` cannot have `≥ 2` elements (`(N^(17/40))^2 = N^(34/40) > 128 * N^(24/40) ≥ 64 * X_v`)
      have hS_card1 : S.card = 1 := by
        have hpos_c : 1 ≤ S.card := card_pos.mpr hS_ne_emp
        by_contra hne1
        have hge2 : 2 ≤ S.card := by omega
        obtain ⟨S₂, hS₂_sub, hS₂_card⟩ := exists_subset_card_eq hge2
        have hS₂_att : S₂ ⊆ (slots j).attach := hS₂_sub.trans (filter_subset _ _)
        have hprod_S₂ : ((N : ℝ) ^ (17 / 40 : ℝ)) ^ 2 ≤ ∏ i ∈ S₂, upper j b i := by
          have hp := Finset.prod_le_prod₀ (s := S₂) (f := fun _ => (N : ℝ) ^ (17 / 40 : ℝ))
            (g := fun i => upper j b i) (fun _ _ => by positivity)
            (fun i hi => (mem_filter.mp (hS₂_sub hi)).2.le)
          simpa [hS₂_card] using hp
        have hle_all : (∏ i ∈ S₂, upper j b i) ≤ ∏ i ∈ (slots j).attach, upper j b i :=
          Finset.prod_le_prod_of_subset_of_one_le₀ hS₂_att
            (fun i _ => by dsimp [upper]; positivity)
            (fun i _ _ => by dsimp [upper]; exact one_le_pow₀ (by norm_num))
        have hall_64 : (∏ i ∈ (slots j).attach, upper j b i) ≤ 64 * (X_v : ℝ) := by
          have h1 := GoldbachBeaumontSharpBoxes.contributing_upper_product b hv_nz
          have hp2 : (2 : ℝ) ^ (2 * (j + 1)) ≤ 64 := by
            have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 2 * (j + 1) ≤ 6)
            norm_num at this ⊢; exact this
          exact h1.trans (mul_le_mul hp2 (by exact_mod_cast hv_le_Xv) (Nat.cast_nonneg _) (by norm_num))
        have h64X : 64 * (X_v : ℝ) ≤ 128 * (N : ℝ) ^ (3 / 5 : ℝ) := by linarith only [hXv_le_2N35]
        have hsq_eq : ((N : ℝ) ^ (17 / 40 : ℝ)) ^ 2 = (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (3 / 5 : ℝ) := by
          rw [← Real.rpow_mul_natCast hN_pos.le, ← Real.rpow_add hN_pos]; congr 1; norm_num
        have h129 : (129 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
          hN140.trans (Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num))
        have hp35 := Real.rpow_pos_of_pos hN_pos (3 / 5 : ℝ)
        have hm := mul_le_mul_of_nonneg_right h129 hp35.le
        rw [hsq_eq] at hprod_S₂
        linarith only [hprod_S₂, hle_all, hall_64, h64X, hm, hp35]
      obtain ⟨i_sm, hi_sm_eq⟩ := card_eq_one.mp hS_card1
      have hi_in_S : i_sm ∈ S := by rw [hi_sm_eq]; exact mem_singleton_self _
      have hi_gt_B : (N : ℝ) ^ (17 / 40 : ℝ) < upper j b i_sm := (mem_filter.mp hi_in_S).2
      -- Smoothness of `i_sm` via `large_box_factor_is_smooth`
      have hHC₀_pos : HC₀ ≠ 0 := by
        have hXv_ge1_nat : 1 ≤ X_v := (by omega : 1 ≤ U).trans (hv_gt_U.le.trans hv_le_Xv)
        have hXv_ge1 : (1 : ℝ) ≤ (X_v : ℝ) := by exact_mod_cast hXv_ge1_nat
        dsimp [HC₀, rangeCutoff]
        exact Nat.ne_of_gt ((Nat.one_le_floor_iff ((X_v : ℝ) ^ (1 / (3 : ℝ)))).mpr
          (Real.one_le_rpow hXv_ge1 (by positivity)))
      have h2HC₀_le_B : 2 * (HC₀ : ℝ) ≤ (N : ℝ) ^ (17 / 40 : ℝ) := by
        have hHC_r : (HC₀ : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 5 : ℝ) := by
          have hf : (HC₀ : ℝ) ≤ (X_v : ℝ) ^ (1 / (3 : ℝ)) := Nat.floor_le (by positivity)
          have h1 := Real.rpow_le_rpow (Nat.cast_nonneg X_v) hXv_le_2N35 (by positivity : (0 : ℝ) ≤ 1 / 3)
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hN_pos.le] at h1
          have h2_13 : (2 : ℝ) ^ (1 / (3 : ℝ)) ≤ 2 := by
            simpa only [Real.rpow_one] using
              Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / (3 : ℝ)) ≤ 1)
          have he : (3 / 5 : ℝ) * (1 / (3 : ℝ)) = 1 / 5 := by norm_num
          rw [he] at h1
          exact hf.trans (h1.trans (mul_le_mul_of_nonneg_right h2_13 (by positivity)))
        have h4N15 : 4 * (N : ℝ) ^ (1 / 5 : ℝ) ≤ (N : ℝ) ^ (17 / 40 : ℝ) := by
          calc
            4 * (N : ℝ) ^ (1 / 5 : ℝ)
              ≤ (N : ℝ) ^ (9 / 40 : ℝ) * (N : ℝ) ^ (1 / 5 : ℝ) := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                exact (by norm_num : (4 : ℝ) ≤ 129).trans
                  (hN140.trans (Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num)))
            _ = (N : ℝ) ^ (17 / 40 : ℝ) := by rw [← Real.rpow_add hN_pos]; congr 1; norm_num
        linarith only [hHC_r, h4N15]
      have hi_smooth : i_sm.1 < j + 1 :=
        large_box_factor_is_smooth hb_ch hHC₀_pos h2HC₀_le_B hi_gt_B
      -- Lower endpoint `2^(b i_sm) > U`
      have hslot_gt : U < 2 ^ (b i_sm.1 i_sm.2) := by
        have hup_eq : upper j b i_sm = 2 * ((2 ^ (b i_sm.1 i_sm.2) : ℕ) : ℝ) := by
          dsimp [upper]; rw [pow_succ']; push_cast; rfl
        have h2U_lt : 2 * (U : ℝ) < (N : ℝ) ^ (17 / 40 : ℝ) := by
          have h2N25 : 2 * (N : ℝ) ^ (2 / 5 : ℝ) < (N : ℝ) ^ (17 / 40 : ℝ) := by
            calc
              2 * (N : ℝ) ^ (2 / 5 : ℝ)
                < 129 * (N : ℝ) ^ (2 / 5 : ℝ) := by linarith only [Real.rpow_pos_of_pos hN_pos (2 / 5 : ℝ)]
              _ ≤ (N : ℝ) ^ (1 / 40 : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ) :=
                  mul_le_mul_of_nonneg_right hN140 (by positivity)
              _ = (N : ℝ) ^ (17 / 40 : ℝ) := by rw [← Real.rpow_add hN_pos]; congr 1; norm_num
          linarith only [hU_le_r, h2N25]
        have hlt_r : (U : ℝ) < ((2 ^ (b i_sm.1 i_sm.2) : ℕ) : ℝ) := by
          linarith only [hi_gt_B, hup_eq, h2U_lt]
        exact_mod_cast hlt_r
      exact ⟨t, i_sm, ht_sub, hi_smooth, hsdiff_eq.trans hi_sm_eq, hup_t_le, hslot_gt⟩
  -- Helper combining `∑ j ∈ range 3, c_hb j * ∑ b ∈ activeChoices, P j b` via `combination_energy`
  let c_hb : ℕ → ℝ := fun j => (-1 : ℝ) ^ j * ((3 : ℕ).choose (j + 1) : ℝ)
  have hsum_chb : (∑ j ∈ range 3, |c_hb j|) = 7 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    dsimp [c_hb]; norm_num
  have hcard_act : ∀ j < 3, ((activeChoices X_v HC₀ j (Ioc U X_v)).card : ℝ) ≤
      (((Nat.log 2 N + 1 : ℕ) : ℝ) ^ 6) := by
    intro j hj
    have hc := card_activeChoices_le X_v HC₀ j (Ioc U X_v) hHC₀_le_Xv
    have hlog_mono : Nat.log 2 X_v + 1 ≤ Nat.log 2 N + 1 :=
      Nat.add_le_add_right (Nat.log_mono_right hXv_le_N) 1
    have hp6 : (Nat.log 2 X_v + 1) ^ (2 * (j + 1)) ≤ (Nat.log 2 N + 1) ^ 6 :=
      (Nat.pow_le_pow_left hlog_mono _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega : 2 * (j + 1) ≤ 6))
    exact_mod_cast hc.trans hp6
  have hbox_sum_energy : ∀ (Φ : (j : ℕ) → Choice j → ℕ → ℝ) {E_box : ℝ},
      0 ≤ E_box →
      (∀ j < 3, ∀ b ∈ activeChoices X_v HC₀ j (Ioc U X_v),
        (∫ t in α..(α + 1 / (H : ℝ)),
          ‖GoldbachBeaumontHigh.prefixPoly C (fun n => (Φ j b n : ℂ)) t‖ ^ 2) ≤ E_box) →
      (∫ t in α..(α + 1 / (H : ℝ)),
        ‖GoldbachBeaumontHigh.prefixPoly C
          (fun n => ((∑ j ∈ range 3, c_hb j *
            ∑ b ∈ activeChoices X_v HC₀ j (Ioc U X_v), Φ j b n : ℝ) : ℂ)) t‖ ^ 2) ≤
      (g : ℝ) * E_box := by
    intro Φ E_box hE_nn hΦ_bound
    let SigmaIdx := Sigma (fun j => Choice j)
    let AllBoxes : Finset SigmaIdx :=
      (range 3).sigma (fun j => activeChoices X_v HC₀ j (Ioc U X_v))
    let hid_t : ∀ t : ℝ,
        GoldbachBeaumontHigh.prefixPoly C
          (fun n => ((∑ j ∈ range 3, c_hb j *
            ∑ b ∈ activeChoices X_v HC₀ j (Ioc U X_v), Φ j b n : ℝ) : ℂ)) t =
        ∑ jb ∈ AllBoxes, (c_hb jb.1 : ℂ) *
          GoldbachBeaumontHigh.prefixPoly C (fun n => (Φ jb.1 jb.2 n : ℂ)) t := by
      intro t
      dsimp only [AllBoxes]
      rw [sum_sigma]
      unfold GoldbachBeaumontHigh.prefixPoly
      calc
        (∑ n ∈ range (C + 1),
            ((∑ j ∈ range 3, c_hb j *
              ∑ b ∈ activeChoices X_v HC₀ j (Ioc U X_v), Φ j b n : ℝ) : ℂ) *
              GoldbachBeaumontBilinear.E (t * (n : ℝ)))
          = ∑ n ∈ range (C + 1), ∑ j ∈ range 3, ∑ b ∈ activeChoices X_v HC₀ j (Ioc U X_v),
              (c_hb j : ℂ) * ((Φ j b n : ℂ) * GoldbachBeaumontBilinear.E (t * (n : ℝ))) := by
              refine sum_congr rfl fun n _ => ?_
              push_cast; rw [sum_mul]
              refine sum_congr rfl fun j _ => ?_
              rw [mul_sum, sum_mul]
              exact sum_congr rfl fun b _ => mul_assoc _ _ _
        _ = _ := by
              rw [sum_comm]
              refine sum_congr rfl fun j _ => ?_
              rw [sum_comm]
              exact sum_congr rfl fun b _ => (mul_sum ..).symm
    have hcomb := combination_energy AllBoxes (fun jb => (c_hb jb.1 : ℂ))
      (fun jb t => GoldbachBeaumontHigh.prefixPoly C (fun n => (Φ jb.1 jb.2 n : ℂ)) t)
      α (α + 1 / (H : ℝ)) E_box huv
      (fun jb _ => GoldbachBeaumontHigh.prefixPoly_cont C _)
      (fun jb hjb => by
        obtain ⟨hj, hb⟩ := mem_sigma.mp hjb
        exact hΦ_bound jb.1 (mem_range.mp hj) jb.2 hb)
    rw [intervalIntegral.integral_congr (fun t _ => by rw [hid_t t])]
    refine hcomb.trans ?_
    have hl1_boxes : (∑ jb ∈ AllBoxes, ‖(c_hb jb.1 : ℂ)‖) ≤
        7 * (((Nat.log 2 N + 1 : ℕ) : ℝ) ^ 6) := by
      dsimp [AllBoxes]
      rw [sum_sigma]
      calc
        (∑ j ∈ range 3, ∑ _b ∈ activeChoices X_v HC₀ j (Ioc U X_v), ‖(c_hb j : ℂ)‖)
          = ∑ j ∈ range 3, ((activeChoices X_v HC₀ j (Ioc U X_v)).card : ℝ) * |c_hb j| := by
            refine sum_congr rfl fun j _ => ?_
            rw [sum_const, nsmul_eq_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ∑ j ∈ range 3, (((Nat.log 2 N + 1 : ℕ) : ℝ) ^ 6) * |c_hb j| :=
            sum_le_sum fun j hj =>
              mul_le_mul_of_nonneg_right (hcard_act j (mem_range.mp hj)) (abs_nonneg _)
        _ = (((Nat.log 2 N + 1 : ℕ) : ℝ) ^ 6) * (∑ j ∈ range 3, |c_hb j|) := (mul_sum ..).symm
        _ = 7 * (((Nat.log 2 N + 1 : ℕ) : ℝ) ^ 6) := by rw [hsum_chb]; ring
    have hsq_g : (∑ jb ∈ AllBoxes, ‖(c_hb jb.1 : ℂ)‖) ^ 2 ≤ (g : ℝ) :=
      (pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) hl1_boxes 2).trans hbox_l1_sq
    exact mul_le_mul_of_nonneg_right hsq_g hE_nn
  -- Prove each `(j₁, b₁)` against `mangoldtTail U N` has cell `L²` integral `≤ N / g^13`
  have hsingle_b₁ : ∀ j₁ < 3, ∀ b₁ ∈ activeChoices X_v HC₀ j₁ (Ioc U X_v),
      (∫ t in α..(α + 1 / (H : ℝ)),
        ‖GoldbachBeaumontHigh.prefixPoly C
          (fun n => (convReal (tailBox U X_v HC₀ j₁ b₁) (mangoldtTail U N) n : ℂ)) t‖ ^ 2) ≤
      (N : ℝ) / (g : ℝ) ^ 13 := by
    intro j₁ hj₁ b₁ hb₁
    rcases hclassify_box j₁ hj₁ b₁ hb₁ with ⟨t₁, ht₁, ht₁_lo, ht₁_hi⟩ |
      ⟨t₁, i₁, ht₁, hi₁_sm, hlarge₁, hup₁, hslot₁_gt⟩
    · -- Branch 1: `b₁` is Type II — apply `weighted_typeII_box_conv_cell_le` directly!
      have hψ_supp : ∀ v, mangoldtTail U N v ≠ 0 → U < v ∧ v ≤ X_v := by
        intro v hnz; dsimp [mangoldtTail] at hnz
        by_contra hnw; exact hnz (ite_eq_right hnw)
      have hψ_bnd : ∀ v ∈ Icc 1 X_v,
          |mangoldtTail U N v| ≤
            ((ArithmeticFunction.zeta ^ 6) v : ℝ) * (1 + Real.log (64 * (N : ℝ))) := by
        intro v hv
        have hv1 := (mem_Icc.mp hv).1
        have hz1 : (1 : ℝ) ≤ ((ArithmeticFunction.zeta ^ 6) v : ℝ) := by
          exact_mod_cast one_le_zeta_pow_bal (by decide : 1 ≤ 6) hv1
        have hL1 : (1 : ℝ) ≤ 1 + Real.log (64 * (N : ℝ)) := by
          linarith only [Real.log_nonneg (show (1 : ℝ) ≤ 64 * (N : ℝ) by linarith only [hN1])]
        have hm_le1 : |mangoldtTail U N v| ≤ 1 := by
          dsimp [mangoldtTail]
          split_ifs with hwin
          · have hlv_pos : 0 < Real.log (v : ℝ) :=
              Real.log_pos (by exact_mod_cast (by omega : 1 < v))
            rw [abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlv_pos.le)]
            exact (div_le_one hlv_pos).mpr (by
              by_cases hv0 : v = 0
              · omega
              by_cases hv_one : v = 1
              · omega
              rw [ArithmeticFunction.vonMangoldt_apply]
              split_ifs
              · exact Real.log_le_log (by exact_mod_cast Nat.minFac_pos v)
                  (by exact_mod_cast Nat.minFac_le (by omega))
              · exact hlv_pos.le)
          · rw [abs_zero]; exact zero_le_one
        exact hm_le1.trans ((one_mul (1 : ℝ)).symm.le.trans
          (mul_le_mul hz1 hL1 zero_le_one (by positivity)))
      have ht2 := weighted_typeII_box_conv_cell_le hN hCN hj₁ hg_ge hH_lo_root
        (by exact_mod_cast hH_le_N) hRg_le_H hg16_le_N hg_bil16 hM_h_gap hq_h_gap
        hlog2q_bil hlog64_pow (by rw [← hU_def]; exact hU4) (by rw [← hU_def]; exact hU_le_N)
        (by rw [← hU_def]; exact hlogU_lo) hK_pow b₁
        (by simpa only [← hU_def] using hb₁) t₁ ht₁ ht₁_lo ht₁_hi
        (mangoldtTail U N) (by simpa only [← hU_def] using hψ_supp)
        (by simpa only [← hU_def] using hψ_bnd) hQq hqR happrox
      dsimp only at ht2
      rw [← hU_def] at ht2
      exact ht2.trans (div_le_div_of_nonneg_left hN_pos.le (pow_pos hgr_pos 13)
        (pow_le_pow_right₀ hgr_ge1 (by norm_num : 13 ≤ 14)))
    · -- Branch 2: `b₁` is 1-large-smooth-slot Residual — expand the second `mangoldtTail U N`!
      have hpair_b₂ : ∀ j₂ < 3, ∀ b₂ ∈ activeChoices X_v HC₀ j₂ (Ioc U X_v),
          (∫ t in α..(α + 1 / (H : ℝ)),
            ‖GoldbachBeaumontHigh.prefixPoly C
              (fun n => (convReal (tailBox U X_v HC₀ j₁ b₁) (tailBox U X_v HC₀ j₂ b₂) n : ℂ)) t‖ ^ 2) ≤
          (N : ℝ) / (g : ℝ) ^ 14 := by
        intro j₂ hj₂ b₂ hb₂
        rcases hclassify_box j₂ hj₂ b₂ hb₂ with ⟨t₂, ht₂, ht₂_lo, ht₂_hi⟩ |
          ⟨t₂, i₂, ht₂, hi₂_sm, hlarge₂, hup₂, hslot₂_gt⟩
        · -- Subbranch 2a: `b₂` is Type II — swap via `convReal_comm` and apply `weighted_typeII_box_conv_cell_le`!
          have hψ₁_supp : ∀ v, tailBox U X_v HC₀ j₁ b₁ v ≠ 0 → U < v ∧ v ≤ X_v := by
            intro v hnz; dsimp [tailBox] at hnz
            by_contra hnw; exact hnz (ite_eq_right hnw)
          have hψ₁_bnd : ∀ v ∈ Icc 1 X_v,
              |tailBox U X_v HC₀ j₁ b₁ v| ≤
                ((ArithmeticFunction.zeta ^ 6) v : ℝ) * (1 + Real.log (64 * (N : ℝ))) :=
            fun v hv => tailBox_zeta6_bound hj₁ (by omega : 2 ≤ U) hXv_le_N b₁ hv
          have ht2 := weighted_typeII_box_conv_cell_le hN hCN hj₂ hg_ge hH_lo_root
            (by exact_mod_cast hH_le_N) hRg_le_H hg16_le_N hg_bil16 hM_h_gap hq_h_gap
            hlog2q_bil hlog64_pow (by rw [← hU_def]; exact hU4) (by rw [← hU_def]; exact hU_le_N)
            (by rw [← hU_def]; exact hlogU_lo) hK_pow b₂
            (by simpa only [← hU_def] using hb₂) t₂ ht₂ ht₂_lo ht₂_hi
            (tailBox U X_v HC₀ j₁ b₁) (by simpa only [← hU_def] using hψ₁_supp)
            (by simpa only [← hU_def] using hψ₁_bnd) hQq hqR happrox
          dsimp only at ht2
          rw [← hU_def] at ht2
          have hcomm_eq : (fun n => (convReal (tailBox U X_v HC₀ j₁ b₁) (tailBox U X_v HC₀ j₂ b₂) n : ℂ)) =
              (fun n => (convReal (tailBox U X_v HC₀ j₂ b₂) (tailBox U X_v HC₀ j₁ b₁) n : ℂ)) := by
            ext n; rw [convReal_comm]
          rwa [hcomm_eq]
        · -- Subbranch 2b: Both `b₁` and `b₂` are 1-large-smooth-slot Residual!
          exact weighted_residual_pair_conv_cell_le hj₁ hj₂ (by omega : 1 ≤ N) hCN
            rfl (by omega : 2 ≤ U) hg_ge hg5000_H hNlo hNhi hRlo hRhi hRN hQR hQH hlog64N
            hg50_le_N b₁ t₁ ht₁ i₁ hi₁_sm hlarge₁ hup₁ hslot₁_gt
            b₂ t₂ ht₂ i₂ hi₂_sm hlarge₂ hup₂ hslot₂_gt hQq hqR happrox
      have hcomb₂ := hbox_sum_energy
        (fun j₂ b₂ n => convReal (tailBox U X_v HC₀ j₁ b₁) (tailBox U X_v HC₀ j₂ b₂) n)
        (by positivity : 0 ≤ (N : ℝ) / (g : ℝ) ^ 14) hpair_b₂
      have hid₂ : (fun n => (convReal (tailBox U X_v HC₀ j₁ b₁) (mangoldtTail U N) n : ℂ)) =
          (fun n => ((∑ j₂ ∈ range 3, c_hb j₂ *
            ∑ b₂ ∈ activeChoices X_v HC₀ j₂ (Ioc U X_v),
              convReal (tailBox U X_v HC₀ j₁ b₁) (tailBox U X_v HC₀ j₂ b₂) n : ℝ) : ℂ)) := by
        ext n; congr 1
        rw [convReal_comm (tailBox U X_v HC₀ j₁ b₁)]
        have hm_eq : mangoldtTail U N = fun v => ∑ j₂ ∈ range 3, c_hb j₂ *
            ∑ b₂ ∈ activeChoices X_v HC₀ j₂ (Ioc U X_v), tailBox U X_v HC₀ j₂ b₂ v := by
          ext v; exact mangoldtTail_eq_sum_active_tailBox U N v
        conv_lhs => rw [hm_eq]
        rw [convReal_sum_left]
        refine sum_congr rfl fun j₂ _ => ?_
        congr 1
        have h1 : (fun v => ∑ b₂ ∈ activeChoices X_v HC₀ j₂ (Ioc U X_v), tailBox U X_v HC₀ j₂ b₂ v) =
            (fun v => ∑ b₂ ∈ activeChoices X_v HC₀ j₂ (Ioc U X_v), (1 : ℝ) * tailBox U X_v HC₀ j₂ b₂ v) := by
          ext v; simp
        rw [h1, convReal_sum_left]
        refine sum_congr rfl fun b₂ _ => ?_
        rw [one_mul, convReal_comm]
      rw [hid₂]
      refine hcomb₂.trans_eq ?_
      have hg_ne : (g : ℝ) ≠ 0 := hgr_pos.ne'
      field_simp [hg_ne]
  -- Sum over `(j₁, b₁)` to get `≤ N / g^12 ≤ N / g^11`
  have hmang_conv :
      (∫ t in α..(α + 1 / (H : ℝ)),
        ‖GoldbachBeaumontHigh.prefixPoly C
          (fun n => (convReal (mangoldtTail U N) (mangoldtTail U N) n : ℂ)) t‖ ^ 2) ≤
      (N : ℝ) / (g : ℝ) ^ 11 := by
    have hcomb₁ := hbox_sum_energy
      (fun j₁ b₁ n => convReal (tailBox U X_v HC₀ j₁ b₁) (mangoldtTail U N) n)
      (by positivity : 0 ≤ (N : ℝ) / (g : ℝ) ^ 13) hsingle_b₁
    have hid₁ : (fun n => (convReal (mangoldtTail U N) (mangoldtTail U N) n : ℂ)) =
        (fun n => ((∑ j₁ ∈ range 3, c_hb j₁ *
          ∑ b₁ ∈ activeChoices X_v HC₀ j₁ (Ioc U X_v),
            convReal (tailBox U X_v HC₀ j₁ b₁) (mangoldtTail U N) n : ℝ) : ℂ)) := by
      ext n; congr 1
      have hm_eq : mangoldtTail U N = fun v => ∑ j₁ ∈ range 3, c_hb j₁ *
          ∑ b₁ ∈ activeChoices X_v HC₀ j₁ (Ioc U X_v), tailBox U X_v HC₀ j₁ b₁ v := by
        ext v; exact mangoldtTail_eq_sum_active_tailBox U N v
      have hfirst : convReal (mangoldtTail U N) (mangoldtTail U N) n =
          convReal (fun v => ∑ j₁ ∈ range 3, c_hb j₁ *
            ∑ b₁ ∈ activeChoices X_v HC₀ j₁ (Ioc U X_v), tailBox U X_v HC₀ j₁ b₁ v)
            (mangoldtTail U N) n := by
        unfold convReal
        exact sum_congr rfl fun uv _ => by rw [hm_eq]
      rw [hfirst, convReal_sum_left]
      refine sum_congr rfl fun j₁ _ => ?_
      congr 1
      have h1 : (fun v => ∑ b₁ ∈ activeChoices X_v HC₀ j₁ (Ioc U X_v), tailBox U X_v HC₀ j₁ b₁ v) =
          (fun v => ∑ b₁ ∈ activeChoices X_v HC₀ j₁ (Ioc U X_v), (1 : ℝ) * tailBox U X_v HC₀ j₁ b₁ v) := by
        ext v; simp
      rw [h1, convReal_sum_left]
      exact sum_congr rfl fun _ _ => one_mul _
    rw [hid₁]
    refine hcomb₁.trans ?_
    have heq12 : (g : ℝ) * ((N : ℝ) / (g : ℝ) ^ 13) = (N : ℝ) / (g : ℝ) ^ 12 := by
      have hg_ne : (g : ℝ) ≠ 0 := hgr_pos.ne'
      field_simp [hg_ne]
    rw [heq12]
    exact div_le_div_of_nonneg_left hN_pos.le (pow_pos hgr_pos 11)
      (pow_le_pow_right₀ hgr_ge1 (by norm_num : 11 ≤ 12))
  -- Apply `indBal_prefix_of_mangoldtTail_conv` and absorb factor `12 ≤ g`
  have h12_cell := indBal_prefix_of_mangoldtTail_conv hN hCN hH1 hg1 hErr_budget hSq_budget
    (by rw [← hU_def]; exact hU_lo) hN25_ge8 (by simpa only [← hU_def] using hmang_conv)
  dsimp only at h12_cell
  rw [← hU_def] at h12_cell
  refine h12_cell.trans ?_
  have h12_g : (12 : ℝ) ≤ (g : ℝ) := by exact_mod_cast ((by norm_num : 12 ≤ 1000000).trans hg_ge)
  calc
    12 * (N : ℝ) / (g : ℝ) ^ 11
      ≤ (g : ℝ) * (N : ℝ) / (g : ℝ) ^ 11 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h12_g hN_pos.le) (by positivity)
    _ = (N : ℝ) / (g : ℝ) ^ 10 := by
        have hg_ne : (g : ℝ) ≠ 0 := hgr_pos.ne'
        field_simp [hg_ne]

/-- Unconditional deep-minor-arc cell `L²` bound for `cramer P` (`P = ⌈N^a⌉₊`) on `Ioc (N / 2) N`! -/
theorem cramer_deep_cell_unconditional {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 40200) :
    ∀ᶠ N : ℕ in atTop, CramerDeepCellBound N a := by
  filter_upwards [
    cramer_deep_cell_of_balanced_prime_pairs ha ha',
    balanced_prime_pair_deep_cell_unconditional ha ha']
    with N hcram hbal
  exact hcram hbal

set_option maxHeartbeats 800000 in
/-- **Unconditional Gap 1 Closure**:
Unconditional deep-minor-arc cell `L²` bound (`≤ N^(1 - a^3 / 40)`) for the full presieved
raw Cramer defect `chenRawCramerDefect N a tri pre` across ALL four `(tri, pre)` branches! -/
theorem chen_cramer_deep_cells_unconditional :
    ∃ A_pre : ℝ, 0 < A_pre ∧ ∀ {a : ℝ}, 0 < a → a ≤ A_pre →
      ∀ᶠ N : ℕ in atTop,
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
  obtain ⟨A_bp, hA_bp, hbridge⟩ := chen_cramer_deep_cells_of_balanced_prime_pairs
  refine ⟨min A_bp (1 / 40200), lt_min hA_bp (by norm_num), ?_⟩
  intro a ha ha_top
  filter_upwards [
    hbridge ha (ha_top.trans (min_le_left _ _)),
    balanced_prime_pair_deep_cell_unconditional ha (ha_top.trans (min_le_right _ _))]
    with N hbridgeN hbalN
  intro tri pre
  exact hbridgeN hbalN tri pre

end

end ChenMainSieve.DensityEstimates
