import Conjectures.Goldbach.ChenShortTargetBoxTransfer
import Conjectures.Goldbach.ChenShortTargetCrossModel
import Conjectures.Goldbach.ChenShortTargetTransfer
import Batteries.Tactic.OpenPrivate

namespace ChenMainSieve.DensityEstimates
open Finset Filter
open private boxConv boxConv_comm boxWeight_nonneg chen frozenPairTest normalizedChen normalized_convolution normalizer_nonneg pairModel paperSeries paperSeries_floor singularConstant_pos small_power_eventually weakBox from Conjectures.Goldbach.ChenCoprimeShiftProducts

/-- The two remaining short-interval comparisons only need the genuine Chen
weight as their test, because the mixed Chen/model convolution is pointwise positive. -/
theorem chen_weak_boxes_of_true_test (saving : ℝ→ℝ) (hsave : ∀ {a : ℝ},0<a → a≤ 1/40200 → 0<saving a)
    (hmain : ChenShortMainComparisonFor (fun N _ h=>h=normalizedChen N) saving)
    (hcramer : ChenShortCramerComparisonFor (fun N _ h=>h=normalizedChen N) saving) :
    ∃ δ C : ℝ,0<δ ∧ δ<1 ∧ 0<C ∧ ∃ T : ℕ,∀ N≥T,∀ s H : ℕ,(N:ℝ)^(1/2:ℝ)≤ H → H≤ 2*N →
      (((weakBox N)∩Icc s (s+H)).card:ℝ)≤ C*(H:ℝ)*(N:ℝ)^(-δ) := by
  classical
  obtain ⟨A,c,hA,hc,hcross⟩ := chen_cross_model_pointwise
  let η := (1/1000:ℝ)*c/4
  have hη : 0<η := by dsimp only [η];positivity
  obtain ⟨k,ha,ha₁,haA,hε,hεη,htransfer⟩ :=
    chen_short_equation_eight_one_for _ A hA saving hmain hcramer hη
  let a := 1/(k:ℝ)^2
  let ε := (1/2:ℝ)^k
  let δ := min (saving a) (97*a^4/100)
  have hδ : 0<δ := lt_min (hsave ha ha₁) (by positivity)
  have ha₄ : a^4≤ 1 := pow_le_one₀ ha.le (by linarith : a≤ 1)
  have hδ' : δ<1 := (min_le_right ..).trans_lt (by linarith only [ha₄])
  refine ⟨δ,148,hδ,hδ',by norm_num,?_⟩
  apply eventually_atTop.mp
  filter_upwards [hcross ha haA,htransfer,small_power_eventually (1/η) (49/50) 1 (by norm_num),eventually_ge_atTop (1:ℕ)]
    with N hcross htransfer hlarge hN
  intro s H hroot hHN
  let F := normalizedChen N
  let G := pairModel N a
  have hF : frozenPairTest N a F := fun n _=>⟨mul_nonneg (normalizer_nonneg N) (boxWeight_nonneg N n),le_max_left ..⟩
  obtain ⟨E,hE,hcomp⟩ := htransfer F rfl hF s H hroot hHN
  apply le_trans _ hE
  apply Nat.cast_le.mpr
  apply card_le_card
  intro m hm
  obtain ⟨hweak,hwin⟩ := mem_inter.mp hm
  obtain ⟨hbox,hmod,hweak⟩ := mem_filter.mp hweak
  by_contra hout
  have hcmp := hcomp m hwin hbox hmod hout
  change (1/1000:ℝ)*boxConv N G F m-ε*m*(paperSeries m+1)≤ boxConv N F F m at hcmp
  have hmix := hcross m hbox hmod
  change c*(m:ℝ)*(paperSeries m+1)≤ boxConv N F G m at hmix
  rw [boxConv_comm N m G F] at hcmp
  rw [←normalized_convolution] at hweak
  change boxConv N F F m≤ (N:ℝ)^(49/50:ℝ) at hweak
  have hser : 1≤ paperSeries m+1 := by linarith only [singularConstant_pos.le.trans (paperSeries_floor hmod)]
  have hmN : (N:ℝ)≤ (m:ℝ) := by
    have hh := (mem_Icc.mp hbox).1
    change (5*N+3)/4≤ m at hh
    exact_mod_cast (show N≤ m by omega)
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  have hmass := hmN.trans (le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) m) hser)
  have hbig := mul_le_mul_of_nonneg_left hlarge hη.le
  rw [Real.rpow_one] at hbig
  have hηd : η*(1/η)=1 := by field_simp
  rw [←mul_assoc,hηd,one_mul] at hbig
  have hε' := mul_le_mul_of_nonneg_right hεη (show 0≤ (m:ℝ)*(paperSeries m+1) by linarith only [hn,hmass])
  have hlow := mul_le_mul_of_nonneg_left hmix (by norm_num : (0:ℝ)≤ 1/1000)
  have hbudget := mul_le_mul_of_nonneg_left hmass hη.le
  have hpos := mul_pos hη hn
  change ε≤ η at hεη
  dsimp only [η] at hε' hbig hbudget hpos
  change _≤ _ at hcmp
  nlinarith only [hcmp,hlow,hε',hweak,hbig,hbudget,hpos]

/-- The literal frozen conclusion follows from the two local comparison estimates
against the genuine normalized Chen test. -/
theorem chen_short_target_of_true_comparisons (saving : ℝ→ℝ)
    (hsave : ∀ {a : ℝ},0<a → a≤1/40200 → 0<saving a)
    (hmain : ChenShortMainComparisonFor (fun N _ h=>h=normalizedChen N) saving)
    (hcramer : ChenShortCramerComparisonFor (fun N _ h=>h=normalizedChen N) saving) : by
  classical
  let chen := fun p : ℕ => Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2
  let good := fun n : ℕ => ∃ p q : ℕ, chen p ∧ chen q ∧ p+q=n
  exact ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X → ∀ H : ℕ, X ≤ H^2 → H ≤ X →
    (((Finset.Icc X (X+H)).filter (fun n => n%6=4 ∧ ¬good n)).card:ℝ) ≤ (H:ℝ)^(1-δ) := by
  classical
  obtain ⟨δ,C,hδ,hδ',hC,T,hbox⟩ := chen_weak_boxes_of_true_test saving hsave hmain hcramer
  apply Conjectures.Goldbach.ChenBoxTransfer.frozen_short_target_of_weak_boxes hδ hδ' hC.le
  filter_upwards [eventually_ge_atTop T] with N hN
  intro s H hsq hHN
  have hroot : (N:ℝ)^(1/2:ℝ)≤H := by
    rw [←Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _,by exact_mod_cast hsq⟩
  exact hbox N hN s H hroot hHN

end ChenMainSieve.DensityEstimates
