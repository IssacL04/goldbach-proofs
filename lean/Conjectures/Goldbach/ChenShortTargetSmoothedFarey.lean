import Conjectures.Goldbach.B13BilateralVaughanReduction
import Conjectures.Goldbach.AnalyticLargeSieve
import Conjectures.Goldbach.UnconditionalMinorFiveSixths

/-!
Uniform short-window Fourier bounds for the physical Farey smoothing operator,
retaining one nearest Farey frequency and bounding all remaining modes uniformly
across every output interval and every additive frequency.
-/

namespace Conjectures.Goldbach.ChenSmoothedFarey

open Finset
open B13BilateralVaughanReductionProof.BombieriVinogradov.LargeSieve
open Conjectures.Goldbach.AnalyticLargeSieve_aux
open OAI.Problem337
open OAI.Problem337.RealPhase

noncomputable section

/-- Cardinality bound for the Farey index set up to denominator `Q`. -/
theorem farey_indices_card_le (Q : ℕ) : (fareyIndices Q).card ≤ Q ^ 2 := by
  classical
  unfold fareyIndices
  rw [card_sigma]
  calc
    _ ≤ ∑ _q ∈ (Icc 1 Q).attach, Q := by
      apply sum_le_sum
      intro q _
      have : NeZero q.val := ⟨Nat.ne_of_gt (mem_Icc.mp q.property).1⟩
      have hc : @Fintype.card (ZMod q.val)ˣ (fareyUnitFintype q.val) = Nat.card (ZMod q.val)ˣ :=
        (@Nat.card_eq_fintype_card (ZMod q.val)ˣ (fareyUnitFintype q.val)).symm
      have ht : Nat.card (ZMod q.val)ˣ = q.val.totient := by
        rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
      exact ((@card_univ _ (fareyUnitFintype q.val)).trans (hc.trans ht)).le.trans
        ((Nat.totient_le _).trans (mem_Icc.mp q.property).2)
    _ = _ := by simp [pow_two]

/-- Nonemptiness of `fareyIndices Q` for `1 ≤ Q`. -/
theorem farey_indices_nonempty {Q : ℕ} (hQ : 1 ≤ Q) : (fareyIndices Q).Nonempty := by
  let q₁ : {q : ℕ // q ∈ Icc 1 Q} := ⟨1, mem_Icc.mpr ⟨le_rfl, hQ⟩⟩
  refine ⟨⟨q₁, (1 : (ZMod 1)ˣ)⟩, ?_⟩
  unfold fareyIndices
  exact mem_sigma.mpr ⟨mem_attach _ _, @mem_univ _ (fareyUnitFintype 1) _⟩

/-- Distinct Farey fractions up to `Q` have `Q⁻²`-separated signed nearest-integer residuals. -/
theorem farey_signed_residual_sep {Q : ℕ} (hQ : 0 < Q) {i j : FareyIndex Q} (hij : i ≠ j) (θ : ℝ) :
    1 / (Q : ℝ) ^ 2 ≤
      |(θ - (fareyValue i : ℝ) - round (θ - (fareyValue i : ℝ))) -
       (θ - (fareyValue j : ℝ) - round (θ - (fareyValue j : ℝ)))| := by
  let a : ℝ := fareyValue i
  let b : ℝ := fareyValue j
  have h := fareyValue_circle_separation hQ hij
  change 1 / (Q : ℝ) ^ 2 ≤ min |a - b| (1 - |a - b|) at h
  let k : ℤ := round (θ - b) - round (θ - a)
  have h₁ : min |a - b| (1 - |a - b|) ≤ |a - b - (k : ℝ)| := by
    by_cases hk : k = 0
    · rw [hk, Int.cast_zero, sub_zero]
      exact min_le_left ..
    · have hk' : (1 : ℝ) ≤ |(k : ℝ)| := by
        exact_mod_cast (show (1 : ℤ) ≤ |k| by have := abs_pos.mpr hk; omega)
      have ht := abs_add_le (a - b) (-(a - b - (k : ℝ)))
      rw [show a - b + -(a - b - (k : ℝ)) = (k : ℝ) by ring, abs_neg] at ht
      exact (min_le_right ..).trans (by linarith)
  have he : a - b - (k : ℝ) = (θ - b - round (θ - b)) - (θ - a - round (θ - a)) := by
    dsimp [k]
    push_cast
    ring
  rw [abs_sub_comm]
  exact (h.trans h₁).trans_eq (congrArg abs he)

/-- Any `k + 1` points in `[a, b]` with pairwise distance at least `d` span at least `k * d`. -/
theorem separated_points_span {α : Type*} [DecidableEq α] :
    ∀ (k : ℕ) (U : Finset α) (x : α → ℝ) {a b d : ℝ},
      U.card = k + 1 →
      (∀ u ∈ U, a ≤ x u ∧ x u ≤ b) →
      (∀ u ∈ U, ∀ v ∈ U, u ≠ v → d ≤ |x u - x v|) →
      (k : ℝ) * d ≤ b - a
  | 0, U, x, a, b, d, hcard, hmem, _ => by
      obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < U.card)
      obtain ⟨hl, hr⟩ := hmem u hu
      simp only [Nat.cast_zero, zero_mul]
      linarith
  | k + 1, U, x, a, b, d, hcard, hmem, hsep => by
      have hne : U.Nonempty := card_pos.mp (by omega : 0 < U.card)
      obtain ⟨umax, humax, htop⟩ := exists_max_image U x hne
      let U' := U.erase umax
      have hcard' : U'.card = k + 1 := by
        rw [card_erase_of_mem humax, hcard]
        omega
      have hmem' : ∀ v ∈ U', a ≤ x v ∧ x v ≤ x umax - d := by
        intro v hv
        have hvU := mem_of_mem_erase hv
        have hvne := ne_of_mem_erase hv
        have hle := htop v hvU
        have hd := hsep umax humax v hvU hvne.symm
        rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hd
        exact ⟨(hmem v hvU).1, by linarith⟩
      have hsep' : ∀ u ∈ U', ∀ v ∈ U', u ≠ v → d ≤ |x u - x v| :=
        fun u hu v hv huv => hsep u (mem_of_mem_erase hu) v (mem_of_mem_erase hv) huv
      have ih := separated_points_span k U' x hcard' hmem' hsep'
      have hub := (hmem umax humax).2
      push_cast
      linarith

/-- Elementary upper bound `1 + log M` for the harmonic sum through `M ≥ 1`. -/
theorem harmonic_le_one_add_log :
    ∀ {M : ℕ}, 1 ≤ M → (∑ k ∈ Icc 1 M, (1 : ℝ) / k) ≤ 1 + Real.log M
  | 0, h => by omega
  | 1, _ => by simp
  | m + 2, _ => by
      have hm : 1 ≤ m + 1 := by omega
      have ih := harmonic_le_one_add_log hm
      have hins : Icc 1 (m + 2) = insert (m + 2) (Icc 1 (m + 1)) := by
        ext k
        simp only [mem_Icc, mem_insert]
        omega
      have hnot : m + 2 ∉ Icc 1 (m + 1) := by simp only [mem_Icc]; omega
      rw [hins, sum_insert hnot]
      have hpos₁ : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      have hpos₂ : (0 : ℝ) < (m + 2 : ℕ) := by positivity
      have hlog := Real.log_le_sub_one_of_pos (div_pos hpos₁ hpos₂)
      rw [Real.log_div hpos₁.ne' hpos₂.ne'] at hlog
      have hstep : (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ≤ Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
        have hdiff : ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((m + 2 : ℕ) : ℝ)) := by
          push_cast
          field_simp
          ring
        linarith
      linarith

private lemma nonnearest_subset_harmonic {Q : ℕ} (hQ : 0 < Q) (α : ℝ)
    {i₀ : FareyIndex Q} (hi₀ : i₀ ∈ fareyIndices Q)
    (hmin : ∀ i ∈ fareyIndices Q,
      integerDistance (α - (fareyValue i₀ : ℝ)) ≤ integerDistance (α - (fareyValue i : ℝ))) :
    ∀ (m : ℕ) (T : Finset (FareyIndex Q)),
      T ⊆ (fareyIndices Q).erase i₀ → T.card = m →
      (∀ i ∈ T, 0 < integerDistance (α - (fareyValue i : ℝ))) ∧
      (∑ i ∈ T, 1 / (2 * integerDistance (α - (fareyValue i : ℝ)))) ≤
        (Q : ℝ) ^ 2 * ∑ k ∈ Icc 1 m, (1 : ℝ) / k
  | 0, T, _, hcard => by
      rw [card_eq_zero.mp hcard]
      simp
  | n + 1, T, hsub, hcard => by
      classical
      let x : FareyIndex Q → ℝ := fun i => α - (fareyValue i : ℝ) - round (α - (fareyValue i : ℝ))
      have hx_abs : ∀ i, |x i| = integerDistance (α - (fareyValue i : ℝ)) := fun _ => rfl
      have hne : T.Nonempty := card_pos.mp (by omega : 0 < T.card)
      obtain ⟨imax, himax, htop⟩ := exists_max_image T (fun i => |x i|) hne
      let U := insert i₀ T
      have hi₀_not : i₀ ∉ T := fun h => notMem_erase i₀ _ (hsub h)
      have hU_card : U.card = (n + 1) + 1 := by rw [card_insert_of_notMem hi₀_not, hcard]
      have hU_sub : U ⊆ fareyIndices Q := by
        intro j hj
        rcases mem_insert.mp hj with rfl | hjT
        · exact hi₀
        · exact mem_of_mem_erase (hsub hjT)
      have hU_mem : ∀ j ∈ U, -|x imax| ≤ x j ∧ x j ≤ |x imax| := by
        intro j hj
        apply abs_le.mp
        rcases mem_insert.mp hj with rfl | hjT
        · rw [hx_abs, hx_abs]
          exact hmin imax (mem_of_mem_erase (hsub himax))
        · exact htop j hjT
      have hU_sep : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → 1 / (Q : ℝ) ^ 2 ≤ |x u - x v| :=
        fun u _ v _ huv => farey_signed_residual_sep hQ huv α
      have hspan := separated_points_span (n + 1) U x hU_card hU_mem hU_sep
      have hQpos : (0 : ℝ) < (Q : ℝ) ^ 2 := by positivity
      have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hd_lo : ((n + 1 : ℕ) : ℝ) / (Q : ℝ) ^ 2 ≤ 2 * integerDistance (α - (fareyValue imax : ℝ)) := by
        rw [← hx_abs, div_eq_mul_inv, ← one_div]
        push_cast at hspan ⊢
        linarith
      have himax_pos : 0 < integerDistance (α - (fareyValue imax : ℝ)) := by
        have hpos : 0 < ((n + 1 : ℕ) : ℝ) / (Q : ℝ) ^ 2 := div_pos hn_pos hQpos
        linarith
      have hterm : 1 / (2 * integerDistance (α - (fareyValue imax : ℝ))) ≤
          (Q : ℝ) ^ 2 * ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) hn_pos]
        have hmul := (div_le_iff₀ hQpos).mp hd_lo
        linarith
      let T' := T.erase imax
      have hT'_sub : T' ⊆ (fareyIndices Q).erase i₀ := (erase_subset _ _).trans hsub
      have hT'_card : T'.card = n := by rw [card_erase_of_mem himax, hcard]; omega
      obtain ⟨hpos', hsum'⟩ := nonnearest_subset_harmonic hQ α hi₀ hmin n T' hT'_sub hT'_card
      refine ⟨?_, ?_⟩
      · intro i hi
        by_cases heq : i = imax
        · rwa [heq]
        · exact hpos' i (mem_erase.mpr ⟨heq, hi⟩)
      · rw [← sum_erase_add T _ himax]
        have hIcc : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
          ext k
          simp only [mem_Icc, mem_insert]
          omega
        have hnot : n + 1 ∉ Icc 1 n := by simp only [mem_Icc]; omega
        rw [hIcc, sum_insert hnot, mul_add]
        linarith

/-- Retaining one nearest Farey fraction bounds the reciprocal-distance sum of all remaining modes. -/
theorem farey_nonnearest_inv_sum {Q : ℕ} (hQ : 1 ≤ Q) (α : ℝ) :
    ∃ i₀ ∈ fareyIndices Q,
      (∀ i ∈ fareyIndices Q,
        integerDistance (α - (fareyValue i₀ : ℝ)) ≤ integerDistance (α - (fareyValue i : ℝ))) ∧
      (∀ i ∈ (fareyIndices Q).erase i₀, 0 < integerDistance (α - (fareyValue i : ℝ))) ∧
      (∑ i ∈ (fareyIndices Q).erase i₀, 1 / (2 * integerDistance (α - (fareyValue i : ℝ)))) ≤
        (Q : ℝ) ^ 2 * (1 + Real.log ((Q : ℝ) ^ 2)) := by
  classical
  obtain ⟨i₀, hi₀, hmin⟩ := exists_min_image (fareyIndices Q)
    (fun i => integerDistance (α - (fareyValue i : ℝ))) (farey_indices_nonempty hQ)
  let S' := (fareyIndices Q).erase i₀
  obtain ⟨hpos, hsum⟩ := nonnearest_subset_harmonic (by omega : 0 < Q) α hi₀ hmin S'.card S' subset_rfl rfl
  refine ⟨i₀, hi₀, hmin, hpos, hsum.trans ?_⟩
  have hQ2_ge : (1 : ℝ) ≤ (Q : ℝ) ^ 2 := by
    have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    nlinarith
  have hlog_nn : 0 ≤ Real.log ((Q : ℝ) ^ 2) := Real.log_nonneg hQ2_ge
  by_cases hc : S'.card = 0
  · rw [hc]
    simp only [Icc_eq_empty (by omega : ¬ 1 ≤ 0), sum_empty, mul_zero]
    positivity
  · have hc1 : 1 ≤ S'.card := Nat.pos_of_ne_zero hc
    have hcQ : S'.card ≤ Q ^ 2 :=
      ((card_erase_le (s := fareyIndices Q) (a := i₀)).trans (farey_indices_card_le Q))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      (∑ k ∈ Icc 1 S'.card, (1 : ℝ) / k) ≤ 1 + Real.log (S'.card : ℝ) := harmonic_le_one_add_log hc1
      _ ≤ 1 + Real.log ((Q : ℝ) ^ 2) := by
        gcongr
        exact_mod_cast hcQ

/-- Contiguous geometric sum bound in terms of interval length and nearest-integer distance. -/
theorem norm_sum_Icc_Ex_le (lo hi B : ℕ) (hcard : (Icc lo hi).card ≤ B) (t : ℝ) :
    ‖∑ n ∈ Icc lo hi, Ex (t * (n : ℝ))‖ ≤ (B : ℝ) ∧
    (0 < integerDistance t →
      ‖∑ n ∈ Icc lo hi, Ex (t * (n : ℝ))‖ ≤ min (B : ℝ) (1 / (2 * integerDistance t))) := by
  have htriv : ‖∑ n ∈ Icc lo hi, Ex (t * (n : ℝ))‖ ≤ (B : ℝ) := by
    apply (norm_sum_le ..).trans
    simp only [norm_Ex, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hcard
  refine ⟨htriv, fun hd => le_min htriv ?_⟩
  by_cases hle : lo ≤ hi
  · let K := hi + 1 - lo
    have hbij : (∑ n ∈ Icc lo hi, Ex (t * (n : ℝ))) =
        Ex (t * (lo : ℝ)) * ∑ k ∈ range K, (Complex.exp (Complex.I * (2 * Real.pi * t : ℝ))) ^ k := by
      rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      have hpow : ∀ m : ℕ, (Complex.exp (Complex.I * (2 * Real.pi * t : ℝ))) ^ m = Ex (t * (m : ℝ)) := by
        intro m
        induction m with
        | zero => simp [Ex]
        | succ m ih =>
          rw [pow_succ, ih, Nat.cast_succ, mul_add, mul_one, Ex_add]
          congr 1
          unfold Ex
          ring_nf
      rw [hpow k, ← Ex_add]
      congr 1
      push_cast
      ring
    rw [hbij, norm_mul, norm_Ex, one_mul]
    have hsin_lo := two_integerDistance_le_abs_sin t
    have hsin_pos : 0 < |Real.sin (Real.pi * t)| := by linarith
    exact (norm_geometric_phase_sum_le (abs_pos.mp hsin_pos) K).trans
      (one_div_le_one_div_of_le (by positivity) hsin_lo)
  · rw [Icc_eq_empty hle, sum_empty, norm_zero]
    positivity

/-- Physical Farey smoothing kernel matching `shortArcKernel` in `ChenCoprimeShiftProducts`. -/
def chenShortArcKernel (Q T : ℕ) (g : ℕ → ℝ) (j : ℕ) : ℂ :=
  (∑ i ∈ fareyIndices Q, (g i.1.1 : ℂ) * Ex (((T : ℝ) - j) * (fareyValue i : ℝ))) / (2 * (T : ℂ) + 1)

/-- Physical Farey smoothing operator matching `smoothedWeight` in `ChenCoprimeShiftProducts`. -/
def chenShortSmoothed (Q T : ℕ) (g : ℕ → ℝ) (I : Finset ℕ) (u : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ m ∈ I, ∑ j ∈ range (2 * T + 1), if m + j = n + T then u m * chenShortArcKernel Q T g j else 0

/-- Single-Farey-mode physical smoothing operator retaining only mode `i`. -/
def chenShortSmoothedMode (T : ℕ) (g : ℕ → ℝ) (I : Finset ℕ) (u : ℕ → ℂ) {Q : ℕ}
    (i : FareyIndex Q) (n : ℕ) : ℂ :=
  ∑ m ∈ I, ∑ j ∈ range (2 * T + 1),
    if m + j = n + T then
      u m * (((g i.1.1 : ℂ) * Ex (((T : ℝ) - j) * (fareyValue i : ℝ))) / (2 * (T : ℂ) + 1))
    else 0

theorem chenShortSmoothed_eq_sum_modes (Q T : ℕ) (g : ℕ → ℝ) (I : Finset ℕ) (u : ℕ → ℂ) (n : ℕ) :
    chenShortSmoothed Q T g I u n = ∑ i ∈ fareyIndices Q, chenShortSmoothedMode T g I u i n := by
  symm
  unfold chenShortSmoothed chenShortSmoothedMode chenShortArcKernel
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : m + j = n + T
  · simp only [ite_eq_left h, sum_div, mul_div_assoc, mul_sum]
  · simp [ite_eq_right h]

private lemma mode_interval_fourier_bound {Q : ℕ} (T lo hi B : ℕ) (hcard : (Icc lo hi).card ≤ B)
    (g : ℕ → ℝ) (hg : ∀ q, |g q| ≤ 1) (I : Finset ℕ) (u : ℕ → ℂ) {U : ℝ} (hU : 0 ≤ U)
    (hu : ∀ m ∈ I, ‖u m‖ ≤ U) (i : FareyIndex Q) (α : ℝ) :
    let d := integerDistance (α - (fareyValue i : ℝ))
    let L := (2 * (T : ℝ) + B) / (2 * (T : ℝ) + 1)
    ‖∑ n ∈ Icc lo hi, chenShortSmoothedMode T g I u i n * Ex (α * (n : ℝ))‖ ≤ L * U * B ∧
    (0 < d →
      ‖∑ n ∈ Icc lo hi, chenShortSmoothedMode T g I u i n * Ex (α * (n : ℝ))‖ ≤
        L * U * min (B : ℝ) (1 / (2 * d))) := by
  classical
  intro d L
  have hden_pos : (0 : ℝ) < 2 * (T : ℝ) + 1 := by positivity
  have hden_norm : ‖(2 * (T : ℂ) + 1)‖ = 2 * (T : ℝ) + 1 := by
    have he : (2 * (T : ℂ) + 1) = ((2 * (T : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hden_pos]
  by_cases hlo : lo ≤ hi
  · let M_act := I.filter (fun m => lo ≤ m + T ∧ m ≤ hi + T)
    have hM_sub : M_act ⊆ Icc (lo - T) (hi + T) := by
      intro m hm
      obtain ⟨_, h₁, h₂⟩ := mem_filter.mp hm
      exact mem_Icc.mpr ⟨by omega, h₂⟩
    have hB_ge : hi + 1 - lo ≤ B := by simpa [Nat.card_Icc] using hcard
    have hM_card : (M_act.card : ℝ) ≤ 2 * (T : ℝ) + B := by
      have hc := (card_le_card hM_sub).trans_eq (Nat.card_Icc _ _)
      have hlen : (hi + T) + 1 - (lo - T) ≤ 2 * T + B := by omega
      exact_mod_cast hc.trans hlen
    let ξ : ℝ := fareyValue i
    have hswap : (∑ n ∈ Icc lo hi, chenShortSmoothedMode T g I u i n * Ex (α * (n : ℝ))) =
        ∑ m ∈ M_act, (u m * (g i.1.1 : ℂ) * Ex ((m : ℝ) * ξ) / (2 * (T : ℂ) + 1)) *
          ∑ n ∈ Icc (max lo (m - T)) (min hi (m + T)), Ex ((α - ξ) * (n : ℝ)) := by
      let term : ℕ → ℕ → ℂ := fun m n =>
        (∑ j ∈ range (2 * T + 1),
          if m + j = n + T then
            u m * (((g i.1.1 : ℂ) * Ex (((T : ℝ) - j) * ξ)) / (2 * (T : ℂ) + 1))
          else 0) * Ex (α * (n : ℝ))
      have hlhs : (∑ n ∈ Icc lo hi, chenShortSmoothedMode T g I u i n * Ex (α * (n : ℝ))) =
          ∑ m ∈ I, ∑ n ∈ Icc lo hi, term m n := by
        symm
        rw [sum_comm]
        refine sum_congr rfl fun n _ => ?_
        unfold chenShortSmoothedMode
        rw [sum_mul]
      rw [hlhs]
      have hzero_out : ∀ m ∈ I, m ∉ M_act → (∑ n ∈ Icc lo hi, term m n) = 0 := by
        intro m hm hmnot
        apply sum_eq_zero
        intro n hn
        obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hn
        dsimp only [term]
        have hz : (∑ j ∈ range (2 * T + 1),
            if m + j = n + T then
              u m * (((g i.1.1 : ℂ) * Ex (((T : ℝ) - j) * ξ)) / (2 * (T : ℂ) + 1))
            else 0) = 0 := by
          apply sum_eq_zero
          intro j hj
          have hj' := mem_range.mp hj
          exact ite_eq_right (fun heq => hmnot (mem_filter.mpr ⟨hm, by omega, by omega⟩))
        rw [hz, zero_mul]
      rw [← sum_subset (filter_subset _ I) (fun m hm hmnot => hzero_out m hm hmnot)]
      refine sum_congr rfl fun m hm => ?_
      rw [mul_sum]
      let Jm := Icc (max lo (m - T)) (min hi (m + T))
      have hJm_sub : Jm ⊆ Icc lo hi := Icc_subset_Icc (le_max_left ..) (min_le_left ..)
      have hJm_out : ∀ n ∈ Icc lo hi, n ∉ Jm → term m n = 0 := by
        intro n hn hnnot
        dsimp only [term]
        have hz : (∑ j ∈ range (2 * T + 1),
            if m + j = n + T then
              u m * (((g i.1.1 : ℂ) * Ex (((T : ℝ) - j) * ξ)) / (2 * (T : ℂ) + 1))
            else 0) = 0 := by
          apply sum_eq_zero
          intro j hj
          have hj' := mem_range.mp hj
          obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hn
          exact ite_eq_right (fun heq => hnnot (mem_Icc.mpr ⟨max_le hn₁ (by omega), le_min hn₂ (by omega)⟩))
        rw [hz, zero_mul]
      rw [← sum_subset hJm_sub hJm_out]
      refine sum_congr rfl fun n hn => ?_
      dsimp only [term]
      obtain ⟨hmlo, hmhi⟩ := mem_Icc.mp hn
      have hmn : m ≤ n + T := by omega
      have hnm : n ≤ m + T := by omega
      let j₀ := n + T - m
      have hj₀_mem : j₀ ∈ range (2 * T + 1) := mem_range.mpr (by dsimp [j₀]; omega)
      rw [sum_eq_single_of_mem j₀ hj₀_mem (fun j _ hjne => ite_eq_right (by dsimp [j₀] at hjne; omega))]
      rw [ite_eq_left (by dsimp [j₀]; omega)]
      have hphase : Ex (((T : ℝ) - (j₀ : ℝ)) * ξ) * Ex (α * (n : ℝ)) =
          Ex ((m : ℝ) * ξ) * Ex ((α - ξ) * (n : ℝ)) := by
        rw [← Ex_add, ← Ex_add]
        congr 1
        have hj₀_cast : (j₀ : ℝ) = (n : ℝ) + (T : ℝ) - (m : ℝ) := by
          dsimp [j₀]
          rw [Nat.cast_sub hmn, Nat.cast_add]
        rw [hj₀_cast]
        ring
      calc
        u m * ((g i.1.1 : ℂ) * Ex (((T : ℝ) - (j₀ : ℝ)) * ξ) / (2 * (T : ℂ) + 1)) * Ex (α * (n : ℝ))
          = (u m * (g i.1.1 : ℂ) / (2 * (T : ℂ) + 1)) * (Ex (((T : ℝ) - (j₀ : ℝ)) * ξ) * Ex (α * (n : ℝ))) := by ring
        _ = (u m * (g i.1.1 : ℂ) / (2 * (T : ℂ) + 1)) * (Ex ((m : ℝ) * ξ) * Ex ((α - ξ) * (n : ℝ))) := by rw [hphase]
        _ = _ := by ring
    rw [hswap]
    have hcoeff : ∀ m ∈ M_act,
        ‖u m * (g i.1.1 : ℂ) * Ex ((m : ℝ) * ξ) / (2 * (T : ℂ) + 1)‖ ≤ U / (2 * (T : ℝ) + 1) := by
      intro m hm
      rw [norm_div, norm_mul, norm_mul, norm_Ex, mul_one, Complex.norm_real, Real.norm_eq_abs, hden_norm]
      apply div_le_div_of_nonneg_right _ hden_pos.le
      exact mul_le_of_le_one_right hU (hg i.1.1) |>.trans'
        (mul_le_mul_of_nonneg_right (hu m (mem_filter.mp hm).1) (abs_nonneg _))
    have hsub_card : ∀ m, (Icc (max lo (m - T)) (min hi (m + T))).card ≤ B := fun m =>
      (card_le_card (Icc_subset_Icc (le_max_left ..) (min_le_left ..))).trans hcard
    refine ⟨?_, fun hd => ?_⟩
    · apply (norm_sum_le ..).trans
      calc
        _ ≤ ∑ _m ∈ M_act, (U / (2 * (T : ℝ) + 1)) * (B : ℝ) := by
          refine sum_le_sum fun m hm => ?_
          rw [norm_mul]
          exact mul_le_mul (hcoeff m hm) (norm_sum_Icc_Ex_le _ _ B (hsub_card m) _).1
            (norm_nonneg _) (div_nonneg hU hden_pos.le)
        _ = (M_act.card : ℝ) * ((U / (2 * (T : ℝ) + 1)) * (B : ℝ)) := by simp [sum_const, nsmul_eq_mul]
        _ ≤ (2 * (T : ℝ) + B) * ((U / (2 * (T : ℝ) + 1)) * (B : ℝ)) :=
          mul_le_mul_of_nonneg_right hM_card (by positivity)
        _ = L * U * B := by dsimp [L]; ring
    · apply (norm_sum_le ..).trans
      calc
        _ ≤ ∑ _m ∈ M_act, (U / (2 * (T : ℝ) + 1)) * min (B : ℝ) (1 / (2 * d)) := by
          refine sum_le_sum fun m hm => ?_
          rw [norm_mul]
          exact mul_le_mul (hcoeff m hm) ((norm_sum_Icc_Ex_le _ _ B (hsub_card m) _).2 hd)
            (norm_nonneg _) (div_nonneg hU hden_pos.le)
        _ = (M_act.card : ℝ) * ((U / (2 * (T : ℝ) + 1)) * min (B : ℝ) (1 / (2 * d))) := by
          simp [sum_const, nsmul_eq_mul]
        _ ≤ (2 * (T : ℝ) + B) * ((U / (2 * (T : ℝ) + 1)) * min (B : ℝ) (1 / (2 * d))) :=
          mul_le_mul_of_nonneg_right hM_card (mul_nonneg (div_nonneg hU hden_pos.le)
            (le_min (Nat.cast_nonneg _) (by positivity)))
        _ = L * U * min (B : ℝ) (1 / (2 * d)) := by dsimp [L]; ring
  · rw [Icc_eq_empty hlo, sum_empty, norm_zero]
    have hL_nn : 0 ≤ L := by dsimp [L]; positivity
    exact ⟨by positivity, fun hd => mul_nonneg (mul_nonneg hL_nn hU) (le_min (Nat.cast_nonneg _) (by positivity))⟩

/-- Retaining one nearest Farey frequency uniformly bounds all remaining Farey modes
of `chenShortSmoothed` on any contiguous interval of length at most `B`. -/
theorem chen_short_smoothed_nearest_mode {Q : ℕ} (hQ : 1 ≤ Q) (T lo hi B : ℕ)
    (hcard : (Icc lo hi).card ≤ B) (g : ℕ → ℝ) (hg : ∀ q, |g q| ≤ 1)
    (I : Finset ℕ) (u : ℕ → ℂ) {U : ℝ} (hU : 0 ≤ U) (hu : ∀ m ∈ I, ‖u m‖ ≤ U) (α : ℝ) :
    let L := (2 * (T : ℝ) + B) / (2 * (T : ℝ) + 1)
    ∃ i₀ ∈ fareyIndices Q,
      (∀ i ∈ fareyIndices Q,
        integerDistance (α - (fareyValue i₀ : ℝ)) ≤ integerDistance (α - (fareyValue i : ℝ))) ∧
      ‖∑ n ∈ Icc lo hi, (chenShortSmoothed Q T g I u n - chenShortSmoothedMode T g I u i₀ n) * Ex (α * (n : ℝ))‖ ≤
        L * U * (Q : ℝ) ^ 2 * (1 + Real.log ((Q : ℝ) ^ 2)) ∧
      (0 < integerDistance (α - (fareyValue i₀ : ℝ)) →
        ‖∑ n ∈ Icc lo hi, chenShortSmoothed Q T g I u n * Ex (α * (n : ℝ))‖ ≤
          L * U * (min (B : ℝ) (1 / (2 * integerDistance (α - (fareyValue i₀ : ℝ)))) +
            (Q : ℝ) ^ 2 * (1 + Real.log ((Q : ℝ) ^ 2)))) := by
  classical
  intro L
  obtain ⟨i₀, hi₀, hmin, hpos, hinv⟩ := farey_nonnearest_inv_sum hQ α
  have hL_nn : 0 ≤ L := by dsimp [L]; positivity
  have hrem_eq : (∑ n ∈ Icc lo hi,
      (chenShortSmoothed Q T g I u n - chenShortSmoothedMode T g I u i₀ n) * Ex (α * (n : ℝ))) =
      ∑ i ∈ (fareyIndices Q).erase i₀,
        ∑ n ∈ Icc lo hi, chenShortSmoothedMode T g I u i n * Ex (α * (n : ℝ)) := by
    symm
    rw [sum_comm]
    refine sum_congr rfl fun n _ => ?_
    rw [chenShortSmoothed_eq_sum_modes, ← sum_erase_add (fareyIndices Q) _ hi₀,
      add_sub_cancel_right, sum_mul]
  have hrem : ‖∑ n ∈ Icc lo hi,
      (chenShortSmoothed Q T g I u n - chenShortSmoothedMode T g I u i₀ n) * Ex (α * (n : ℝ))‖ ≤
      L * U * (Q : ℝ) ^ 2 * (1 + Real.log ((Q : ℝ) ^ 2)) := by
    rw [hrem_eq]
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ i ∈ (fareyIndices Q).erase i₀,
          L * U * (1 / (2 * integerDistance (α - (fareyValue i : ℝ)))) := by
        refine sum_le_sum fun i hi_mem => ?_
        exact ((mode_interval_fourier_bound T lo hi B hcard g hg I u hU hu i α).2 (hpos i hi_mem)).trans
          (mul_le_mul_of_nonneg_left (min_le_right ..) (mul_nonneg hL_nn hU))
      _ = L * U * ∑ i ∈ (fareyIndices Q).erase i₀,
          1 / (2 * integerDistance (α - (fareyValue i : ℝ))) := by rw [← mul_sum]
      _ ≤ L * U * ((Q : ℝ) ^ 2 * (1 + Real.log ((Q : ℝ) ^ 2))) :=
        mul_le_mul_of_nonneg_left hinv (mul_nonneg hL_nn hU)
      _ = _ := by ring
  refine ⟨i₀, hi₀, hmin, hrem, fun hd₀ => ?_⟩
  have hsplit : (∑ n ∈ Icc lo hi, chenShortSmoothed Q T g I u n * Ex (α * (n : ℝ))) =
      (∑ n ∈ Icc lo hi, chenShortSmoothedMode T g I u i₀ n * Ex (α * (n : ℝ))) +
      (∑ n ∈ Icc lo hi, (chenShortSmoothed Q T g I u n - chenShortSmoothedMode T g I u i₀ n) * Ex (α * (n : ℝ))) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun n _ => by ring
  rw [hsplit]
  have hmain := (mode_interval_fourier_bound T lo hi B hcard g hg I u hU hu i₀ α).2 hd₀
  apply (norm_add_le ..).trans
  linarith [hmain, hrem]

/-- Uniform short-window Fourier bound for `chenShortSmoothed` at every frequency separated
by at least `δ > 0` from all Farey fractions up to `Q`. -/
theorem chen_short_smoothed_nonresonant_bound {Q : ℕ} (hQ : 1 ≤ Q) (T lo hi B : ℕ)
    (hcard : (Icc lo hi).card ≤ B) (g : ℕ → ℝ) (hg : ∀ q, |g q| ≤ 1)
    (I : Finset ℕ) (u : ℕ → ℂ) {U δ : ℝ} (hU : 0 ≤ U) (hδ : 0 < δ)
    (hu : ∀ m ∈ I, ‖u m‖ ≤ U) (α : ℝ)
    (hsep : ∀ i ∈ fareyIndices Q, δ ≤ integerDistance (α - (fareyValue i : ℝ))) :
    let L := (2 * (T : ℝ) + B) / (2 * (T : ℝ) + 1)
    ‖∑ n ∈ Icc lo hi, chenShortSmoothed Q T g I u n * Ex (α * (n : ℝ))‖ ≤
      L * U * (1 / (2 * δ) + (Q : ℝ) ^ 2 * (1 + Real.log ((Q : ℝ) ^ 2))) := by
  intro L
  obtain ⟨i₀, hi₀, _, _, hbound⟩ :=
    chen_short_smoothed_nearest_mode hQ T lo hi B hcard g hg I u hU hu α
  have hd₀ : δ ≤ integerDistance (α - (fareyValue i₀ : ℝ)) := hsep i₀ hi₀
  have hL_nn : 0 ≤ L := by dsimp [L]; positivity
  apply (hbound (hδ.trans_le hd₀)).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hL_nn hU)
  have hinv : 1 / (2 * integerDistance (α - (fareyValue i₀ : ℝ))) ≤ 1 / (2 * δ) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith [min_le_right (B : ℝ) (1 / (2 * integerDistance (α - (fareyValue i₀ : ℝ)))), hinv]

end

end Conjectures.Goldbach.ChenSmoothedFarey
