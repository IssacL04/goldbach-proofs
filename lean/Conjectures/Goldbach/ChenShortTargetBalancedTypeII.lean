import Conjectures.Goldbach.ChenShortTargetCramerTrichotomy
import Batteries.Tactic.OpenPrivate

/-!
Prime-pair reduction and Type II box-convolution deep-cell `L²` engine for
`BalancedPrimePairDeepCellBound N a` (`docs/chen-short-target-balanced-rough-cells.md`):

1. `indBal_prefix_of_mangoldtTail_conv`: reduces the prefix cell `L²` integral of `indBal U`
   (`U = ⌊N^(2/5)⌋₊`) on `Ioc 0 C` (`C ≤ N`) to the Dirichlet square of
   `mangoldtTail U N v = 1_{U < v ≤ N / U} Λ(v) / log v`, bounding both the prime-square
   diagonal (`≤ √N` integers) and proper-prime-power divisor contributions (`≤ 16 N^(9/10) log^5 N`)
   unconditionally via `fourierOn_real_cell_L2_le`.
2. `mangoldtTail_eq_sum_active_tailBox`: expands `mangoldtTail U N` pointwise into `k = 3`
   Heath-Brown sharp dyadic boxes `activeChoices (N / U) (rangeCutoff (N / U) 3) j (Ioc U (N / U))`.
3. `weighted_typeII_box_conv_cell_le`: whenever an active box `b₁` (`j₁ < 3`) admits a slot
   subset `t₁` with `g^50 ≤ upperNat b₁ t₁ ≤ N^(17/40)`, separates the single cross-factor weight
   `1_{u₁ w₁ > U} / log(u₁ w₁)` into two multiplicative phases via `periodicDFT_inversion` +
   `stepReciprocal_dft_l1_le` (`L¹` norm `≤ 170`, approximation error `≤ N^(-30)`) and applies
   `bilinear_cell_log_saving` at `g_bil = g^(2/5)` to save `N / g^14` against any `ζ^6`-bounded
   companion sequence `ψ` on `Ioc U (N / U)`.
-/

namespace ChenMainSieve.DensityEstimates

open Filter Finset MeasureTheory
open scoped BigOperators Classical
open Conjectures.Goldbach.AnalyticLargeSieve_aux (Ex Ex_add Ex_int norm_Ex)
open Conjectures.Goldbach.ChenBalancedCells
  (IsBalancedRough isBalancedRough_iff_prime_pair periodicDFT periodicDFT_inversion
   stepReciprocalProfile stepReciprocal_dft_l1_le)
open GoldbachBeaumontHeathBrown (rangeCutoff lt_rangeCutoff_power heathBrown_apply)
open GoldbachBeaumontSharpBoxes
  (Choice slots choices activeChoices card_activeChoices_le boxFactor boxProduct block_partition
   lowerNat upperNat rowLength groupedCoeff lowerNat_pos lowerNat_le_upperNat row_endpoint
   row_width_le groupedCoeff_support boxProduct_eq_bilinear subproduct_coeff_bound
   subproduct_log_degree subproduct_energy_log38 paired_upper_le logDegree)
open private fourierOn from Conjectures.Goldbach.ChenCoprimeShiftProducts

noncomputable section

/-- Real Dirichlet convolution on `ℕ`. -/
def convReal (f g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ uv ∈ n.divisorsAntidiagonal, f uv.1 * g uv.2

/-- Commutativity of `convReal`. -/
theorem convReal_comm (f g : ℕ → ℝ) (n : ℕ) :
    convReal f g n = convReal g f n := by
  unfold convReal
  refine sum_bij (fun uv _ => (uv.2, uv.1)) ?_ ?_ ?_ ?_
  · intro uv huv
    obtain ⟨h1, h2⟩ := Nat.mem_divisorsAntidiagonal.mp huv
    exact Nat.mem_divisorsAntidiagonal.mpr ⟨by rw [mul_comm, h1], h2⟩
  · intro a _ b _ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext h2 h1
  · intro uv huv
    obtain ⟨h1, h2⟩ := Nat.mem_divisorsAntidiagonal.mp huv
    exact ⟨(uv.2, uv.1), Nat.mem_divisorsAntidiagonal.mpr ⟨by rw [mul_comm, h1], h2⟩, rfl⟩
  · intro uv _; exact mul_comm (f uv.1) (g uv.2)

theorem convReal_add_left (f₁ f₂ g : ℕ → ℝ) (n : ℕ) :
    convReal (fun v => f₁ v + f₂ v) g n = convReal f₁ g n + convReal f₂ g n := by
  unfold convReal
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => add_mul _ _ _

theorem convReal_sub_left (f₁ f₂ g : ℕ → ℝ) (n : ℕ) :
    convReal (fun v => f₁ v - f₂ v) g n = convReal f₁ g n - convReal f₂ g n := by
  unfold convReal
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => sub_mul _ _ _

theorem convReal_sub_right (f g₁ g₂ : ℕ → ℝ) (n : ℕ) :
    convReal f (fun v => g₁ v - g₂ v) n = convReal f g₁ n - convReal f g₂ n := by
  rw [convReal_comm f, convReal_sub_left, convReal_comm g₁, convReal_comm g₂]

theorem convReal_sum_left {ι : Type*} (S : Finset ι) (c : ι → ℝ) (f : ι → ℕ → ℝ) (g : ℕ → ℝ) (n : ℕ) :
    convReal (fun v => ∑ i ∈ S, c i * f i v) g n = ∑ i ∈ S, c i * convReal (f i) g n := by
  unfold convReal
  calc
    (∑ uv ∈ n.divisorsAntidiagonal, (∑ i ∈ S, c i * f i uv.1) * g uv.2)
      = ∑ uv ∈ n.divisorsAntidiagonal, ∑ i ∈ S, c i * (f i uv.1 * g uv.2) := by
          refine sum_congr rfl fun uv _ => ?_
          rw [sum_mul]
          exact sum_congr rfl fun i _ => mul_assoc _ _ _
    _ = ∑ i ∈ S, c i * ∑ uv ∈ n.divisorsAntidiagonal, f i uv.1 * g uv.2 := by
          rw [sum_comm]
          exact sum_congr rfl fun i _ => (mul_sum ..).symm

/-- Prime indicator on `Ioc U (N / U)`. -/
def primeTailCap (U N v : ℕ) : ℝ :=
  if U < v ∧ v ≤ N / U ∧ v.Prime then 1 else 0

/-- Normalized von Mangoldt weight `Λ(v) / log v` on `Ioc U (N / U)`. -/
def mangoldtTail (U N v : ℕ) : ℝ :=
  if U < v ∧ v ≤ N / U then ArithmeticFunction.vonMangoldt v / Real.log (v : ℝ) else 0

/-- Single sharp-box weighted piece `boxProduct HC₀ j b v / log v` on `Ioc U X_v`. -/
def tailBox (U X_v HC₀ j : ℕ) (b : Choice j) (v : ℕ) : ℝ :=
  if U < v ∧ v ≤ X_v then boxProduct HC₀ j b v / Real.log (v : ℝ) else 0

private lemma E_eq_Ex_bal (x : ℝ) : GoldbachBeaumontBilinear.E x = Ex x := by
  unfold GoldbachBeaumontBilinear.E Ex
  congr 1

private lemma fourierOn_Ioc_zero_eq_prefixPoly (C : ℕ) (c : ℕ → ℂ) (hc0 : c 0 = 0) (t : ℝ) :
    fourierOn (Ioc 0 C) c t = GoldbachBeaumontHigh.prefixPoly C c t := by
  unfold fourierOn GoldbachBeaumontHigh.prefixPoly
  rw [Nat.range_succ_eq_Icc_zero, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le C), hc0,
    zero_mul, zero_add]
  refine sum_congr rfl fun n _ => ?_
  rw [E_eq_Ex_bal]

private lemma vonMangoldt_le_log_nat (n : ℕ) :
    ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  by_cases hn1 : n = 1
  · subst hn1; simp
  rw [ArithmeticFunction.vonMangoldt_apply]
  split_ifs with hpp
  · exact Real.log_le_log (by exact_mod_cast (Nat.minFac_pos n))
      (by exact_mod_cast (Nat.minFac_le (by omega : 0 < n)))
  · exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))

private lemma card_divisorsAntidiagonal_le_self {n : ℕ} (hn : 1 ≤ n) :
    n.divisorsAntidiagonal.card ≤ n := by
  have hinj : Set.InjOn Prod.fst (n.divisorsAntidiagonal : Set (ℕ × ℕ)) := by
    intro a ha b hb heq
    obtain ⟨ha_mul, _⟩ := Nat.mem_divisorsAntidiagonal.mp ha
    obtain ⟨hb_mul, _⟩ := Nat.mem_divisorsAntidiagonal.mp hb
    have ha1_pos : 0 < a.1 := by
      rcases Nat.eq_zero_or_pos a.1 with h0 | hp
      · rw [h0, zero_mul] at ha_mul; omega
      · exact hp
    have heq2 : a.2 = b.2 :=
      Nat.eq_of_mul_eq_mul_left ha1_pos (by rw [ha_mul, ← hb_mul, heq])
    exact Prod.ext heq heq2
  have hmaps : Set.MapsTo Prod.fst (n.divisorsAntidiagonal : Set (ℕ × ℕ)) (Icc 1 n : Set ℕ) := by
    intro a ha
    obtain ⟨ha_mul, _⟩ := Nat.mem_divisorsAntidiagonal.mp ha
    have ha2_pos : 1 ≤ a.2 := by
      rcases Nat.eq_zero_or_pos a.2 with h0 | hp
      · rw [h0, mul_zero] at ha_mul; omega
      · exact hp
    have ha1_pos : 1 ≤ a.1 := by
      rcases Nat.eq_zero_or_pos a.1 with h0 | hp
      · rw [h0, zero_mul] at ha_mul; omega
      · exact hp
    exact mem_Icc.mpr ⟨ha1_pos, (Nat.le_mul_of_pos_right a.1 ha2_pos).trans_eq ha_mul⟩
  exact (Finset.card_le_card_of_injOn Prod.fst hmaps hinj).trans_eq (by simp [Nat.card_Icc])

private lemma one_le_zeta_pow {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    1 ≤ (ArithmeticFunction.zeta ^ m) n := by
  induction m generalizing n with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      rw [zero_add, pow_one, ArithmeticFunction.zeta_apply_ne (by omega)]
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

private lemma zeta_pow_mono_exp {m₁ m₂ n : ℕ} (_hm1 : 1 ≤ m₁) (hle : m₁ ≤ m₂) (hn : 1 ≤ n) :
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
          Nat.mul_le_mul_left _ (one_le_zeta_pow (by omega) le_rfl)
      _ ≤ ∑ x ∈ n.divisorsAntidiagonal,
            (ArithmeticFunction.zeta ^ m₁) x.1 * (ArithmeticFunction.zeta ^ d) x.2 :=
          single_le_sum (f := fun x => (ArithmeticFunction.zeta ^ m₁) x.1 * (ArithmeticFunction.zeta ^ d) x.2)
            (fun _ _ => Nat.zero_le _) hmem

private lemma zeta_pow_le_pow_self (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (ArithmeticFunction.zeta ^ m) n ≤ n ^ m := by
  induction m generalizing n with
  | zero =>
    by_cases h1 : n = 1 <;> simp [h1]
  | succ k ih =>
    rw [pow_succ, ArithmeticFunction.mul_apply]
    calc
      (∑ x ∈ n.divisorsAntidiagonal, (ArithmeticFunction.zeta ^ k) x.1 * ArithmeticFunction.zeta x.2)
        ≤ ∑ _x ∈ n.divisorsAntidiagonal, n ^ k := by
          refine sum_le_sum fun x hx => ?_
          obtain ⟨hmul, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
          have hx1 : 1 ≤ x.1 := by
            rcases Nat.eq_zero_or_pos x.1 with h0 | hp
            · rw [h0, zero_mul] at hmul; omega
            · exact hp
          have hx2 : 1 ≤ x.2 := by
            rcases Nat.eq_zero_or_pos x.2 with h0 | hp
            · rw [h0, mul_zero] at hmul; omega
            · exact hp
          have hx1_le : x.1 ≤ n := (Nat.le_mul_of_pos_right x.1 hx2).trans_eq hmul
          rw [ArithmeticFunction.zeta_apply_ne (by omega : x.2 ≠ 0), mul_one]
          exact (ih hx1).trans (Nat.pow_le_pow_left hx1_le k)
      _ = n.divisorsAntidiagonal.card * n ^ k := by simp [sum_const]
      _ ≤ n * n ^ k := Nat.mul_le_mul_right _ (card_divisorsAntidiagonal_le_self hn)
      _ = n ^ (k + 1) := by rw [pow_succ']

private lemma card_divisorsAntidiagonal_prime_pow_mul_le {p q k l n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hn : p ^ k * q ^ l = n) :
    n.divisorsAntidiagonal.card ≤ (k + 1) * (l + 1) := by
  have hn_pos : 0 < n := by
    rw [← hn]; exact Nat.mul_pos (pow_pos hp.pos k) (pow_pos hq.pos l)
  let S_div : Finset ℕ := (Icc 0 k ×ˢ Icc 0 l).image (fun ij => p ^ ij.1 * q ^ ij.2)
  have hinj : Set.InjOn Prod.fst (n.divisorsAntidiagonal : Set (ℕ × ℕ)) := by
    intro a ha b hb heq
    obtain ⟨ha_mul, _⟩ := Nat.mem_divisorsAntidiagonal.mp ha
    obtain ⟨hb_mul, _⟩ := Nat.mem_divisorsAntidiagonal.mp hb
    have ha1_pos : 0 < a.1 := by
      rcases Nat.eq_zero_or_pos a.1 with h0 | hpos
      · rw [h0, zero_mul] at ha_mul; omega
      · exact hpos
    exact Prod.ext heq (Nat.eq_of_mul_eq_mul_left ha1_pos (by rw [ha_mul, ← hb_mul, heq]))
  have hmaps : Set.MapsTo Prod.fst (n.divisorsAntidiagonal : Set (ℕ × ℕ)) (S_div : Set ℕ) := by
    intro a ha
    obtain ⟨ha_mul, _⟩ := Nat.mem_divisorsAntidiagonal.mp ha
    have hdvd : a.1 ∣ p ^ k * q ^ l := ⟨a.2, by rw [hn, ha_mul]⟩
    obtain ⟨d₁, d₂, hd₁, hd₂, hd_mul⟩ := Nat.dvd_mul.mp hdvd
    obtain ⟨i, hi_le, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd₁
    obtain ⟨j, hj_le, rfl⟩ := (Nat.dvd_prime_pow hq).mp hd₂
    rw [← hd_mul]
    exact mem_image.mpr ⟨(i, j), mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, hi_le⟩,
      mem_Icc.mpr ⟨Nat.zero_le _, hj_le⟩⟩, rfl⟩
  calc
    n.divisorsAntidiagonal.card ≤ S_div.card := Finset.card_le_card_of_injOn Prod.fst hmaps hinj
    _ ≤ (Icc 0 k ×ˢ Icc 0 l).card := card_image_le
    _ = (k + 1) * (l + 1) := by simp [card_product, Nat.card_Icc]

/-- Pointwise identity relating `indBal U n` on `Ioc 0 C` (`C ≤ N < (U + 1)^3`) to
`(1 / 2) * convReal (primeTailCap U N) (primeTailCap U N) n` plus prime-square diagonal. -/
theorem indBal_eq_half_primeTailCap_conv_add_sq {U C N n : ℕ}
    (hU : 2 ≤ U) (hCN : C ≤ N) (hcube : N < (U + 1) ^ 3) (hn : n ∈ Ioc 0 C) :
    indBal U n =
      (1 / 2 : ℝ) * convReal (primeTailCap U N) (primeTailCap U N) n +
        (if ∃ p : ℕ, p.Prime ∧ U < p ∧ n = p * p then (1 / 2 : ℝ) else 0) := by
  obtain ⟨hn_pos, hn_hi⟩ := mem_Ioc.mp hn
  have hnN : n ≤ N := hn_hi.trans hCN
  have hn_cube : n < (U + 1) ^ 3 := hnN.trans_lt hcube
  have hU_pos : 0 < U := by omega
  by_cases hbal : IsBalancedRough U n
  · obtain ⟨p, q, hp, hq, hUp, hpq, rfl⟩ := (isBalancedRough_iff_prime_pair hn_cube).mp hbal
    have hUq : U < q := hUp.trans_le hpq
    have hp_cap : p ≤ N / U := (Nat.le_div_iff_mul_le hU_pos).mpr
      ((Nat.mul_le_mul_left p hUq.le).trans hnN)
    have hq_cap : q ≤ N / U := (Nat.le_div_iff_mul_le hU_pos).mpr
      (((Nat.mul_le_mul_left q hUp.le).trans_eq (mul_comm q p)).trans hnN)
    have hterm_zero : ∀ uv ∈ (p * q).divisorsAntidiagonal,
        uv ≠ (p, q) → uv ≠ (q, p) →
        primeTailCap U N uv.1 * primeTailCap U N uv.2 = 0 := by
      intro uv huv hne1 hne2
      obtain ⟨hmul, _⟩ := Nat.mem_divisorsAntidiagonal.mp huv
      by_contra hnz
      have h1_nz : primeTailCap U N uv.1 ≠ 0 := left_ne_zero_of_mul hnz
      have h2_nz : primeTailCap U N uv.2 ≠ 0 := right_ne_zero_of_mul hnz
      have huv1_pr : uv.1.Prime := by
        by_contra hnp; exact h1_nz (by simp [primeTailCap, hnp])
      rcases huv1_pr.dvd_mul.mp ⟨uv.2, hmul.symm⟩ with hdp | hdq
      · have he1 : uv.1 = p := (Nat.prime_dvd_prime_iff_eq huv1_pr hp).mp hdp
        have he2 : uv.2 = q := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [he1] at hmul; exact hmul)
        exact hne1 (Prod.ext he1 he2)
      · have he1 : uv.1 = q := (Nat.prime_dvd_prime_iff_eq huv1_pr hq).mp hdq
        have he2 : uv.2 = p := Nat.eq_of_mul_eq_mul_left hq.pos (by rw [he1, mul_comm p q] at hmul; exact hmul)
        exact hne2 (Prod.ext he1 he2)
    have hp_val : primeTailCap U N p = 1 := by simp [primeTailCap, hUp, hp_cap, hp]
    have hq_val : primeTailCap U N q = 1 := by simp [primeTailCap, hUq, hq_cap, hq]
    have hbal1 : indBal U (p * q) = 1 := by simp [indBal, hbal]
    rw [hbal1]
    by_cases hpq_eq : p = q
    · subst hpq_eq
      have hsq_ex : ∃ r : ℕ, r.Prime ∧ U < r ∧ p * p = r * r := ⟨p, hp, hUp, rfl⟩
      rw [ite_eq_left hsq_ex]
      have hconv1 : convReal (primeTailCap U N) (primeTailCap U N) (p * p) = 1 := by
        unfold convReal
        rw [sum_eq_single (p, p)]
        · rw [hp_val, mul_one]
        · intro uv huv hne; exact hterm_zero uv huv hne hne
        · intro hnot
          exact absurd (Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, (Nat.mul_pos hp.pos hp.pos).ne'⟩) hnot
      rw [hconv1]; norm_num
    · have hnot_sq : ¬ ∃ r : ℕ, r.Prime ∧ U < r ∧ p * q = r * r := by
        rintro ⟨r, hr, _, hrr⟩
        rcases hr.dvd_mul.mp ⟨r, hrr⟩ with hdp | hdq
        · have hrp : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp hdp
          subst hrp
          exact hpq_eq (Nat.eq_of_mul_eq_mul_left hr.pos hrr.symm)
        · have hrq : r = q := (Nat.prime_dvd_prime_iff_eq hr hq).mp hdq
          subst hrq
          exact hpq_eq (Nat.eq_of_mul_eq_mul_left hr.pos (by rw [mul_comm] at hrr; exact hrr))
      rw [ite_eq_right hnot_sq]
      have hpair_ne : (p, q) ≠ (q, p) := fun he => hpq_eq (Prod.mk.inj he).1
      have hpq_mem : (p, q) ∈ (p * q).divisorsAntidiagonal :=
        Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, (Nat.mul_pos hp.pos hq.pos).ne'⟩
      have hqp_mem : (q, p) ∈ (p * q).divisorsAntidiagonal :=
        Nat.mem_divisorsAntidiagonal.mpr ⟨mul_comm q p, (Nat.mul_pos hp.pos hq.pos).ne'⟩
      have hconv2 : convReal (primeTailCap U N) (primeTailCap U N) (p * q) = 2 := by
        unfold convReal
        have hsub : ({(p, q), (q, p)} : Finset (ℕ × ℕ)) ⊆ (p * q).divisorsAntidiagonal := by
          intro x hx
          rcases mem_insert.mp hx with rfl | hx2
          · exact hpq_mem
          · rw [mem_singleton.mp hx2]; exact hqp_mem
        rw [← sum_subset hsub]
        · rw [sum_pair hpair_ne, hp_val, hq_val]; norm_num
        · intro uv huv hnot
          have hne1 : uv ≠ (p, q) := fun h => hnot (by simp [h])
          have hne2 : uv ≠ (q, p) := fun h => hnot (by simp [h])
          exact hterm_zero uv huv hne1 hne2
      rw [hconv2]; norm_num
  · have hbal0 : indBal U n = 0 := by simp [indBal, hbal]
    have hnot_sq : ¬ ∃ r : ℕ, r.Prime ∧ U < r ∧ n = r * r := by
      rintro ⟨r, hr, hUr, rfl⟩
      exact hbal ((isBalancedRough_iff_prime_pair hn_cube).mpr ⟨r, r, hr, hr, hUr, le_rfl, rfl⟩)
    have hconv0 : convReal (primeTailCap U N) (primeTailCap U N) n = 0 := by
      unfold convReal
      apply sum_eq_zero; intro uv huv
      obtain ⟨hmul, _⟩ := Nat.mem_divisorsAntidiagonal.mp huv
      by_contra hnz
      have h1_nz : primeTailCap U N uv.1 ≠ 0 := left_ne_zero_of_mul hnz
      have h2_nz : primeTailCap U N uv.2 ≠ 0 := right_ne_zero_of_mul hnz
      have hp1 : uv.1.Prime := by by_contra hnp; exact h1_nz (by simp [primeTailCap, hnp])
      have hp2 : uv.2.Prime := by by_contra hnp; exact h2_nz (by simp [primeTailCap, hnp])
      have hU1 : U < uv.1 := by by_contra hnu; exact h1_nz (by simp [primeTailCap, hnu])
      have hU2 : U < uv.2 := by by_contra hnu; exact h2_nz (by simp [primeTailCap, hnu])
      by_cases hle : uv.1 ≤ uv.2
      · exact hbal ((isBalancedRough_iff_prime_pair hn_cube).mpr
          ⟨uv.1, uv.2, hp1, hp2, hU1, hle, hmul.symm⟩)
      · exact hbal ((isBalancedRough_iff_prime_pair hn_cube).mpr
          ⟨uv.2, uv.1, hp2, hp1, hU2, (lt_of_not_ge hle).le, by rw [mul_comm, hmul]⟩)
    rw [hbal0, hconv0, ite_eq_right hnot_sq]; norm_num

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
/-- Reduces the prefix deep-cell `L²` bound for `indBal U` (`U = ⌊N^(2/5)⌋₊`) on `Ioc 0 C`
to the prefix cell `L²` bound for `convReal (mangoldtTail U N) (mangoldtTail U N)`. -/
theorem indBal_prefix_of_mangoldtTail_conv {N C H g : ℕ}
    (hN : 64 ≤ N) (hCN : C ≤ N) (hH1 : 1 ≤ H) (hg1 : 1 ≤ g)
    (hErr_budget : 64 * (N : ℝ) ^ (9 / 10 : ℝ) * (((Nat.log 2 N + 1 : ℕ) : ℝ) ^ 5) ≤
      (N : ℝ) / (g : ℝ) ^ 11)
    (hSq_budget : 8 * (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) / (g : ℝ) ^ 11)
    (hU_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ) ≤ (⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊ : ℝ))
    (hN25_ge8 : (8 : ℝ) ≤ (N : ℝ) ^ (2 / 5 : ℝ))
    {α : ℝ}
    (hmang :
      (∫ t in α..(α + 1 / (H : ℝ)),
        ‖GoldbachBeaumontHigh.prefixPoly C
          (fun n => (convReal (mangoldtTail ⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊ N)
            (mangoldtTail ⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊ N) n : ℂ)) t‖ ^ 2) ≤
      (N : ℝ) / (g : ℝ) ^ 11) :
    let U := ⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊
    (∫ t in α..(α + 1 / (H : ℝ)),
      ‖∑ n ∈ Ioc 0 C, (indBal U n : ℂ) * Ex (t * (n : ℝ))‖ ^ 2) ≤
      12 * (N : ℝ) / (g : ℝ) ^ 11 := by
  obtain ⟨U, hU_def⟩ : ∃ y : ℕ, y = ⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊ := ⟨_, rfl⟩
  dsimp only
  rw [← hU_def] at hU_lo hmang ⊢
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hHr_pos : (0 : ℝ) < H := by exact_mod_cast hH1
  have huv : α ≤ α + 1 / (H : ℝ) := by linarith only [one_div_pos.mpr hHr_pos]
  have hU4 : 4 ≤ U := by
    have hr : (4 : ℝ) ≤ U := by linarith only [hU_lo, hN25_ge8]
    exact_mod_cast hr
  have hU_le : (U : ℝ) ≤ (N : ℝ) ^ (2 / 5 : ℝ) := by
    rw [hU_def]; exact Nat.floor_le (Real.rpow_nonneg hN_pos.le _)
  have hcube : N < (U + 1) ^ 3 := by
    have hgt : (N : ℝ) ^ (2 / 5 : ℝ) < (U : ℝ) + 1 := by
      rw [hU_def]; exact Nat.lt_floor_add_one _
    have hp3 := pow_lt_pow_left₀ hgt (Real.rpow_nonneg hN_pos.le _) (by decide : 3 ≠ 0)
    have hrpow : ((N : ℝ) ^ (2 / 5 : ℝ)) ^ 3 = (N : ℝ) ^ (6 / 5 : ℝ) := by
      rw [← Real.rpow_mul_natCast hN_pos.le]; congr 1; norm_num
    rw [hrpow] at hp3
    have hle65 : (N : ℝ) ≤ (N : ℝ) ^ (6 / 5 : ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 : ℝ) ≤ 6 / 5)
    have hlt_r : (N : ℝ) < (((U + 1) ^ 3 : ℕ) : ℝ) := by
      push_cast
      exact hle65.trans_lt hp3
    exact_mod_cast hlt_r
  let M_fn := mangoldtTail U N
  let P_fn := primeTailCap U N
  let E_fn : ℕ → ℝ := fun v => M_fn v - P_fn v
  let sqErr : ℕ → ℝ := fun n => if ∃ p : ℕ, p.Prime ∧ U < p ∧ n = p * p then (1 / 2 : ℝ) else 0
  let ppErr : ℕ → ℝ := fun n => (1 / 2 : ℝ) * (convReal P_fn P_fn n - convReal M_fn M_fn n)
  -- Pointwise decomposition on `Ioc 0 C`
  have hdecomp : ∀ n ∈ Ioc 0 C,
      indBal U n = (1 / 2 : ℝ) * convReal M_fn M_fn n + ppErr n + sqErr n := by
    intro n hn
    rw [indBal_eq_half_primeTailCap_conv_add_sq (by omega : 2 ≤ U) hCN hcube hn]
    dsimp only [P_fn, M_fn, ppErr, sqErr]
    ring
  -- 1. Prime-square diagonal cell `L²` bound via `fourierOn_real_cell_L2_le`
  have hsq_cell :
      (∫ t in α..(α + 1 / (H : ℝ)), ‖fourierOn (Ioc 0 C) (fun n => (sqErr n : ℂ)) t‖ ^ 2) ≤
      (N : ℝ) / (g : ℝ) ^ 11 := by
    have hsub : Ioc 0 C ⊆ range (C + 1) := fun n hn =>
      mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hn).2)
    refine (fourierOn_real_cell_L2_le hH1 hsub sqErr α).trans ?_
    let SqSet : Finset ℕ := (Icc 1 (Nat.sqrt N)).image (fun p => p * p)
    have hsum_sq : (∑ n ∈ Ioc 0 C, (sqErr n) ^ 2) ≤ (Nat.sqrt N : ℝ) := by
      calc
        (∑ n ∈ Ioc 0 C, (sqErr n) ^ 2)
          ≤ ∑ n ∈ Ioc 0 C, if n ∈ SqSet then (1 : ℝ) else 0 := by
            refine sum_le_sum fun n hn => ?_
            dsimp only [sqErr]
            split_ifs with hex hm
            · norm_num
            · exfalso
              obtain ⟨p, hp, _, rfl⟩ := hex
              have hpN : p ≤ Nat.sqrt N := Nat.le_sqrt.mpr ((mem_Ioc.mp hn).2.trans hCN)
              exact hm (mem_image.mpr ⟨p, mem_Icc.mpr ⟨hp.pos, hpN⟩, rfl⟩)
            · norm_num
            · norm_num
        _ = (((Ioc 0 C).filter (· ∈ SqSet)).card : ℝ) := by
            rw [← sum_filter]; simp [sum_const]
        _ ≤ (SqSet.card : ℝ) := by exact_mod_cast card_le_card (fun n hn => (mem_filter.mp hn).2)
        _ ≤ (Nat.sqrt N : ℝ) := by
            have hc : SqSet.card ≤ Nat.sqrt N := card_image_le.trans (by simp [Nat.card_Icc])
            exact_mod_cast hc
    have hsqrt_le : (Nat.sqrt N : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      have hsq' : (Nat.sqrt N : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast Nat.sqrt_le' N
      rw [← Real.sqrt_sq (Nat.cast_nonneg (Nat.sqrt N))]
      exact Real.sqrt_le_sqrt hsq'
    calc
      2 * (∑ n ∈ Ioc 0 C, (sqErr n) ^ 2) ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left (hsum_sq.trans hsqrt_le) (by norm_num)
      _ ≤ 8 * (N : ℝ) ^ (1 / 2 : ℝ) := by linarith only [Real.rpow_pos_of_pos hN_pos (1 / 2 : ℝ)]
      _ ≤ (N : ℝ) / (g : ℝ) ^ 11 := hSq_budget
  -- 2. Proper-prime-power error `ppErr` cell `L²` bound
  have hpp_cell :
      (∫ t in α..(α + 1 / (H : ℝ)), ‖fourierOn (Ioc 0 C) (fun n => (ppErr n : ℂ)) t‖ ^ 2) ≤
      (N : ℝ) / (g : ℝ) ^ 11 := by
    have hsub : Ioc 0 C ⊆ range (C + 1) := fun n hn =>
      mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hn).2)
    refine (fourierOn_real_cell_L2_le hH1 hsub ppErr α).trans ?_
    let X_v := N / U
    let S_pp : Finset ℕ :=
      (Icc 2 (Nat.sqrt X_v) ×ˢ Icc 2 (Nat.log 2 N)).image (fun bk => bk.1 ^ bk.2)
    let BadSet : Finset ℕ := (S_pp ×ˢ Ioc U X_v).image (fun ab => ab.1 * ab.2)
    -- Properties of `M_fn`, `P_fn`, `E_fn`
    have hM_bounds : ∀ v, 0 ≤ M_fn v ∧ M_fn v ≤ 1 := by
      intro v; dsimp [M_fn, mangoldtTail]
      split_ifs with hv
      · have hlv_pos : 0 < Real.log (v : ℝ) :=
          Real.log_pos (by exact_mod_cast (by omega : 1 < v))
        exact ⟨div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlv_pos.le,
          (div_le_one hlv_pos).mpr (vonMangoldt_le_log_nat v)⟩
      · exact ⟨le_rfl, zero_le_one⟩
    have hP_bounds : ∀ v, 0 ≤ P_fn v ∧ P_fn v ≤ 1 := by
      intro v; dsimp [P_fn, primeTailCap]; split_ifs <;> norm_num
    have hE_spec : ∀ v, E_fn v ≠ 0 →
        (0 ≤ E_fn v ∧ E_fn v ≤ 1) ∧ v ∈ S_pp ∧ ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ p ^ k = v := by
      intro v hnz
      dsimp [E_fn, M_fn, P_fn, mangoldtTail, primeTailCap] at hnz ⊢
      by_cases hwin : U < v ∧ v ≤ X_v
      · by_cases hpr : v.Prime
        · exfalso; apply hnz
          have h1 : U < v ∧ v ≤ N / U := hwin
          have h2 : U < v ∧ v ≤ N / U ∧ v.Prime := ⟨hwin.1, hwin.2, hpr⟩
          rw [ite_eq_left h1, ite_eq_left h2, ArithmeticFunction.vonMangoldt_apply_prime hpr,
            div_self (Real.log_pos (by exact_mod_cast hpr.one_lt)).ne', sub_self]
        · have h1 : U < v ∧ v ≤ N / U := hwin
          have h2 : ¬ (U < v ∧ v ≤ N / U ∧ v.Prime) := fun h => hpr h.2.2
          rw [ite_eq_left h1, ite_eq_right h2, sub_zero] at hnz ⊢
          have hvm_nz : ArithmeticFunction.vonMangoldt v ≠ 0 := fun hz => hnz (by rw [hz, zero_div])
          have hpp : IsPrimePow v := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hvm_nz
          obtain ⟨p, k, hp_nat, hk_pos, hpk⟩ := (isPrimePow_nat_iff v).mp hpp
          have hp : p.Prime := hp_nat
          have hk2 : 2 ≤ k := by
            by_contra hlt2
            have hk1 : k = 1 := by omega
            rw [hk1, pow_one] at hpk; exact hpr (hpk ▸ hp)
          have hlv_pos : 0 < Real.log (v : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < v))
          have hval : 0 ≤ ArithmeticFunction.vonMangoldt v / Real.log (v : ℝ) ∧
              ArithmeticFunction.vonMangoldt v / Real.log (v : ℝ) ≤ 1 :=
            ⟨div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlv_pos.le,
              (div_le_one hlv_pos).mpr (vonMangoldt_le_log_nat v)⟩
          have hp_sq : p * p ≤ X_v := by
            calc
              p * p = p ^ 2 := (sq p).symm
              _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
              _ = v := hpk
              _ ≤ X_v := hwin.2
          have hp_sqrt : p ≤ Nat.sqrt X_v := Nat.le_sqrt.mpr hp_sq
          have hk_log : k ≤ Nat.log 2 N := by
            have h2k : 2 ^ k ≤ N := by
              calc
                2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
                _ = v := hpk
                _ ≤ X_v := hwin.2
                _ ≤ N := Nat.div_le_self N U
            exact Nat.le_log_of_pow_le (by decide : 1 < 2) h2k
          have hv_mem : v ∈ S_pp := mem_image.mpr
            ⟨(p, k), mem_product.mpr ⟨mem_Icc.mpr ⟨hp.two_le, hp_sqrt⟩, mem_Icc.mpr ⟨hk2, hk_log⟩⟩, hpk⟩
          exact ⟨hval, hv_mem, p, k, hp, hk2, hpk⟩
      · exfalso; apply hnz
        have h1 : ¬ (U < v ∧ v ≤ N / U) := hwin
        have h2 : ¬ (U < v ∧ v ≤ N / U ∧ v.Prime) := fun h => hwin ⟨h.1, h.2.1⟩
        rw [ite_eq_right h1, ite_eq_right h2, sub_self]
    have hE_bounds : ∀ v, 0 ≤ E_fn v ∧ E_fn v ≤ 1 := by
      intro v
      by_cases hnz : E_fn v = 0
      · rw [hnz]; exact ⟨le_rfl, zero_le_one⟩
      · exact (hE_spec v hnz).1
    have hM_supp : ∀ v, M_fn v ≠ 0 → v ∈ Ioc U X_v ∧ ∃ q l : ℕ, q.Prime ∧ 1 ≤ l ∧ q ^ l = v := by
      intro v hnz
      dsimp [M_fn, mangoldtTail] at hnz
      by_cases hwin : U < v ∧ v ≤ N / U
      · rw [ite_eq_left hwin] at hnz
        have hvm : ArithmeticFunction.vonMangoldt v ≠ 0 := fun hz => hnz (by rw [hz, zero_div])
        obtain ⟨q, l, hq, hl, hql⟩ := (isPrimePow_nat_iff v).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hvm)
        exact ⟨mem_Ioc.mpr hwin, q, l, hq, hl, hql⟩
      · exact absurd (by simp [hwin]) hnz
    have hP_supp : ∀ v, P_fn v ≠ 0 → v ∈ Ioc U X_v ∧ ∃ q l : ℕ, q.Prime ∧ 1 ≤ l ∧ q ^ l = v := by
      intro v hnz
      dsimp [P_fn, primeTailCap] at hnz
      by_cases hwin : U < v ∧ v ≤ N / U ∧ v.Prime
      · exact ⟨mem_Ioc.mpr ⟨hwin.1, hwin.2.1⟩, v, 1, hwin.2.2, le_rfl, pow_one v⟩
      · exact absurd (by simp [hwin]) hnz
    -- Pointwise bound on `ppErr n` for `n ∈ Ioc 0 C`
    have hpp_pt : ∀ n ∈ Ioc 0 C,
        ppErr n = 0 ∨ (n ∈ BadSet ∧ |ppErr n| ≤ (((Nat.log 2 N + 1 : ℕ) : ℝ) ^ 2)) := by
      intro n hn
      have hnN : n ≤ N := (mem_Ioc.mp hn).2.trans hCN
      have hdiff_id : convReal M_fn M_fn n - convReal P_fn P_fn n =
          convReal E_fn M_fn n + convReal P_fn E_fn n := by
        unfold convReal
        rw [← sum_sub_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun uv _ => ?_
        dsimp [E_fn]; ring
      have hppeq : ppErr n = -(1 / 2 : ℝ) * (convReal E_fn M_fn n + convReal P_fn E_fn n) := by
        dsimp [ppErr]; linarith only [hdiff_id]
      have hEM_nn : 0 ≤ convReal E_fn M_fn n :=
        sum_nonneg fun uv _ => mul_nonneg (hE_bounds uv.1).1 (hM_bounds uv.2).1
      have hPE_nn : 0 ≤ convReal P_fn E_fn n :=
        sum_nonneg fun uv _ => mul_nonneg (hP_bounds uv.1).1 (hE_bounds uv.2).1
      by_cases hsum0 : convReal E_fn M_fn n + convReal P_fn E_fn n = 0
      · left; rw [hppeq, hsum0, mul_zero]
      · right
        -- Extract a witness `(p, k, q, l)` showing `n ∈ BadSet` and `n = p^k * q^l`
        have hwit : n ∈ BadSet ∧ ∃ p q k l : ℕ, p.Prime ∧ q.Prime ∧
            k ≤ Nat.log 2 N ∧ l ≤ Nat.log 2 N ∧ p ^ k * q ^ l = n := by
          by_cases h1_nz : convReal E_fn M_fn n ≠ 0
          · obtain ⟨uv, huv, hmul_nz⟩ := exists_ne_zero_of_sum_ne_zero h1_nz
            obtain ⟨hmul, _⟩ := Nat.mem_divisorsAntidiagonal.mp huv
            obtain ⟨_, huv1_S, p, k, hp, _, hpk⟩ := hE_spec uv.1 (left_ne_zero_of_mul hmul_nz)
            obtain ⟨huv2_I, q, l, hq, _, hql⟩ := hM_supp uv.2 (right_ne_zero_of_mul hmul_nz)
            have hk_le : k ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide)
              ((Nat.pow_le_pow_left hp.two_le k).trans (hpk.le.trans
                ((Nat.le_mul_of_pos_right uv.1 ((Nat.zero_le U).trans_lt (mem_Ioc.mp huv2_I).1)).trans
                  (hmul.le.trans hnN))))
            have hl_le : l ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide)
              ((Nat.pow_le_pow_left hq.two_le l).trans (hql.le.trans
                ((mem_Ioc.mp huv2_I).2.trans (Nat.div_le_self N U))))
            exact ⟨mem_image.mpr ⟨(uv.1, uv.2), mem_product.mpr ⟨huv1_S, huv2_I⟩, hmul⟩,
              p, q, k, l, hp, hq, hk_le, hl_le, by rw [hpk, hql, hmul]⟩
          · have h2_nz : convReal P_fn E_fn n ≠ 0 := fun h2 => hsum0 (by rw [not_not.mp h1_nz, h2, add_zero])
            obtain ⟨uv, huv, hmul_nz⟩ := exists_ne_zero_of_sum_ne_zero h2_nz
            obtain ⟨hmul, _⟩ := Nat.mem_divisorsAntidiagonal.mp huv
            obtain ⟨huv1_I, q, l, hq, _, hql⟩ := hP_supp uv.1 (left_ne_zero_of_mul hmul_nz)
            obtain ⟨_, huv2_S, p, k, hp, _, hpk⟩ := hE_spec uv.2 (right_ne_zero_of_mul hmul_nz)
            have hk_le : k ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide)
              ((Nat.pow_le_pow_left hp.two_le k).trans (hpk.le.trans
                ((Nat.le_mul_of_pos_left uv.2 ((Nat.zero_le U).trans_lt (mem_Ioc.mp huv1_I).1)).trans
                  (hmul.le.trans hnN))))
            have hl_le : l ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide)
              ((Nat.pow_le_pow_left hq.two_le l).trans (hql.le.trans
                ((mem_Ioc.mp huv1_I).2.trans (Nat.div_le_self N U))))
            exact ⟨mem_image.mpr ⟨(uv.2, uv.1), mem_product.mpr ⟨huv2_S, huv1_I⟩,
                by rw [mul_comm, hmul]⟩,
              p, q, k, l, hp, hq, hk_le, hl_le, by rw [hpk, hql, mul_comm, hmul]⟩
        obtain ⟨hn_bad, p, q, k, l, hp, hq, hk_le, hl_le, hpql⟩ := hwit
        refine ⟨hn_bad, ?_⟩
        have hcard_ant : n.divisorsAntidiagonal.card ≤ (Nat.log 2 N + 1) ^ 2 := by
          calc
            n.divisorsAntidiagonal.card ≤ (k + 1) * (l + 1) :=
              card_divisorsAntidiagonal_prime_pow_mul_le hp hq hpql
            _ ≤ (Nat.log 2 N + 1) * (Nat.log 2 N + 1) :=
              Nat.mul_le_mul (Nat.add_le_add_right hk_le 1) (Nat.add_le_add_right hl_le 1)
            _ = (Nat.log 2 N + 1) ^ 2 := (sq _).symm
        have hEM_hi : convReal E_fn M_fn n ≤ (n.divisorsAntidiagonal.card : ℝ) := by
          unfold convReal
          calc
            (∑ uv ∈ n.divisorsAntidiagonal, E_fn uv.1 * M_fn uv.2)
              ≤ ∑ _uv ∈ n.divisorsAntidiagonal, (1 : ℝ) :=
                sum_le_sum fun uv _ =>
                  (mul_le_of_le_one_right (hE_bounds uv.1).1 (hM_bounds uv.2).2).trans (hE_bounds uv.1).2
            _ = (n.divisorsAntidiagonal.card : ℝ) := by simp [sum_const]
        have hPE_hi : convReal P_fn E_fn n ≤ (n.divisorsAntidiagonal.card : ℝ) := by
          unfold convReal
          calc
            (∑ uv ∈ n.divisorsAntidiagonal, P_fn uv.1 * E_fn uv.2)
              ≤ ∑ _uv ∈ n.divisorsAntidiagonal, (1 : ℝ) :=
                sum_le_sum fun uv _ =>
                  (mul_le_of_le_one_right (hP_bounds uv.1).1 (hE_bounds uv.2).2).trans (hP_bounds uv.1).2
            _ = (n.divisorsAntidiagonal.card : ℝ) := by simp [sum_const]
        rw [hppeq, abs_mul, show |-(1 / 2 : ℝ)| = 1 / 2 by norm_num,
          abs_of_nonneg (add_nonneg hEM_nn hPE_nn)]
        have hc_r : (n.divisorsAntidiagonal.card : ℝ) ≤ (((Nat.log 2 N + 1 : ℕ) : ℝ) ^ 2) := by
          exact_mod_cast hcard_ant
        linarith only [hEM_hi, hPE_hi, hc_r]
    -- Bound `BadSet.card`
    have hBad_card : (BadSet.card : ℝ) ≤ 4 * (N : ℝ) ^ (9 / 10 : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ) := by
      have hS_card : S_pp.card ≤ Nat.sqrt X_v * (Nat.log 2 N + 1) := by
        calc
          S_pp.card ≤ (Icc 2 (Nat.sqrt X_v) ×ˢ Icc 2 (Nat.log 2 N)).card := card_image_le
          _ = (Nat.sqrt X_v - 1) * (Nat.log 2 N - 1) := by simp [card_product, Nat.card_Icc]
          _ ≤ Nat.sqrt X_v * (Nat.log 2 N + 1) :=
              Nat.mul_le_mul (Nat.sub_le _ _) ((Nat.sub_le _ _).trans (Nat.le_succ _))
      have hB_nat : BadSet.card ≤ S_pp.card * X_v := by
        calc
          BadSet.card ≤ (S_pp ×ˢ Ioc U X_v).card := card_image_le
          _ = S_pp.card * (X_v - U) := by simp [card_product, Nat.card_Ioc]
          _ ≤ S_pp.card * X_v := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have hXv_le : (X_v : ℝ) ≤ 2 * (N : ℝ) ^ (3 / 5 : ℝ) := by
        have hUr_pos : (0 : ℝ) < U := by exact_mod_cast (by omega : 0 < U)
        have h1 : (X_v : ℝ) * (U : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.div_mul_le_self N U
        have h2 : (X_v : ℝ) * ((1 / 2 : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ)) ≤ (N : ℝ) :=
          (mul_le_mul_of_nonneg_left hU_lo (Nat.cast_nonneg _)).trans h1
        have hsplit : (N : ℝ) = (2 * (N : ℝ) ^ (3 / 5 : ℝ)) * ((1 / 2 : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ)) := by
          have hr : (N : ℝ) ^ (3 / 5 : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ) = (N : ℝ) := by
            rw [← Real.rpow_add hN_pos]; norm_num
          linarith only [hr]
        have hc_pos : 0 < (1 / 2 : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ) := by positivity
        exact le_of_mul_le_mul_right (h2.trans_eq hsplit) hc_pos
      have hsqrt_Xv : (Nat.sqrt X_v : ℝ) ≤ 2 * (N : ℝ) ^ (3 / 10 : ℝ) := by
        have hsq1 : (Nat.sqrt X_v : ℝ) ^ 2 ≤ (X_v : ℝ) := by exact_mod_cast Nat.sqrt_le' X_v
        have hsq2 : (2 * (N : ℝ) ^ (3 / 5 : ℝ)) ≤ (2 * (N : ℝ) ^ (3 / 10 : ℝ)) ^ 2 := by
          rw [mul_pow, ← Real.rpow_mul_natCast hN_pos.le]
          have he : (3 / 10 : ℝ) * (2 : ℕ) = 3 / 5 := by norm_num
          rw [he]
          linarith only [Real.rpow_nonneg hN_pos.le (3 / 5 : ℝ)]
        exact (sq_le_sq₀ (Nat.cast_nonneg _) (by positivity)).mp (hsq1.trans (hXv_le.trans hsq2))
      have hprod_Xv : (Nat.sqrt X_v : ℝ) * (X_v : ℝ) ≤ 4 * (N : ℝ) ^ (9 / 10 : ℝ) := by
        calc
          (Nat.sqrt X_v : ℝ) * (X_v : ℝ)
            ≤ (2 * (N : ℝ) ^ (3 / 10 : ℝ)) * (2 * (N : ℝ) ^ (3 / 5 : ℝ)) :=
              mul_le_mul hsqrt_Xv hXv_le (Nat.cast_nonneg _) (by positivity)
          _ = 4 * ((N : ℝ) ^ (3 / 10 : ℝ) * (N : ℝ) ^ (3 / 5 : ℝ)) := by ring
          _ = 4 * (N : ℝ) ^ (9 / 10 : ℝ) := by
              congr 1; rw [← Real.rpow_add hN_pos]; congr 1; norm_num
      have hBn_r : (BadSet.card : ℝ) ≤
          (Nat.sqrt X_v : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ) * (X_v : ℝ) := by
        exact_mod_cast (hB_nat.trans (Nat.mul_le_mul_right X_v hS_card))
      calc
        (BadSet.card : ℝ) ≤ ((Nat.sqrt X_v : ℝ) * (X_v : ℝ)) * ((Nat.log 2 N + 1 : ℕ) : ℝ) := by
          linarith only [hBn_r]
        _ ≤ (4 * (N : ℝ) ^ (9 / 10 : ℝ)) * ((Nat.log 2 N + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hprod_Xv (Nat.cast_nonneg _)
        _ = 4 * (N : ℝ) ^ (9 / 10 : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ) := by ring
    let L_log : ℝ := ((Nat.log 2 N + 1 : ℕ) : ℝ)
    have hsum_pp : (∑ n ∈ Ioc 0 C, (ppErr n) ^ 2) ≤ (BadSet.card : ℝ) * L_log ^ 4 := by
      calc
        (∑ n ∈ Ioc 0 C, (ppErr n) ^ 2)
          ≤ ∑ n ∈ Ioc 0 C, if n ∈ BadSet then L_log ^ 4 else 0 := by
            refine sum_le_sum fun n hn => ?_
            rcases hpp_pt n hn with hz | ⟨hmem, habs⟩
            · rw [hz, sq, zero_mul]; split_ifs
              · dsimp [L_log]; positivity
              · exact le_rfl
            · rw [ite_eq_left hmem, ← sq_abs]
              exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (by ring)
        _ = (((Ioc 0 C).filter (· ∈ BadSet)).card : ℝ) * L_log ^ 4 := by
            rw [← sum_filter, sum_const, nsmul_eq_mul]
        _ ≤ (BadSet.card : ℝ) * L_log ^ 4 :=
            mul_le_mul_of_nonneg_right
              (by exact_mod_cast card_le_card (fun n hn => (mem_filter.mp hn).2))
              (by positivity)
    calc
      2 * (∑ n ∈ Ioc 0 C, (ppErr n) ^ 2)
        ≤ 2 * ((BadSet.card : ℝ) * L_log ^ 4) :=
          mul_le_mul_of_nonneg_left hsum_pp (by norm_num)
      _ ≤ 2 * ((4 * (N : ℝ) ^ (9 / 10 : ℝ) * L_log) * L_log ^ 4) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hBad_card (by positivity)) (by norm_num)
      _ = 8 * (N : ℝ) ^ (9 / 10 : ℝ) * L_log ^ 5 := by ring
      _ ≤ 64 * (N : ℝ) ^ (9 / 10 : ℝ) * L_log ^ 5 := by
          have hp : 0 ≤ (N : ℝ) ^ (9 / 10 : ℝ) * L_log ^ 5 := by positivity
          linarith only [hp]
      _ ≤ (N : ℝ) / (g : ℝ) ^ 11 := hErr_budget
  -- 3. Combine `(1 / 2) * convReal M_fn M_fn`, `ppErr`, and `sqErr`
  let fm : ℕ → ℂ := fun n => ((1 / 2 : ℝ) * convReal M_fn M_fn n : ℂ)
  let fp : ℕ → ℂ := fun n => (ppErr n : ℂ)
  let fs : ℕ → ℂ := fun n => (sqErr n : ℂ)
  have hm_cell :
      (∫ t in α..(α + 1 / (H : ℝ)), ‖fourierOn (Ioc 0 C) fm t‖ ^ 2) ≤
      (N : ℝ) / (g : ℝ) ^ 11 := by
    have heq : ∀ t : ℝ, ‖fourierOn (Ioc 0 C) fm t‖ ^ 2 =
        (1 / 4 : ℝ) * ‖GoldbachBeaumontHigh.prefixPoly C
          (fun n => (convReal M_fn M_fn n : ℂ)) t‖ ^ 2 := by
      intro t
      have h0 : convReal M_fn M_fn 0 = 0 := by simp [convReal]
      rw [← fourierOn_Ioc_zero_eq_prefixPoly C _ (by simp [h0]) t]
      have hf : fourierOn (Ioc 0 C) fm t =
          (1 / 2 : ℂ) * fourierOn (Ioc 0 C) (fun n => (convReal M_fn M_fn n : ℂ)) t := by
        unfold fourierOn; rw [mul_sum]
        refine sum_congr rfl fun n _ => by dsimp [fm]; push_cast; ring
      rw [hf, norm_mul, mul_pow]
      have hn12 : ‖(1 / 2 : ℂ)‖ ^ 2 = (1 / 4 : ℝ) := by norm_num
      rw [hn12]
    simp_rw [heq]
    rw [intervalIntegral.integral_const_mul]
    have hnn : 0 ≤ ∫ t in α..(α + 1 / (H : ℝ)),
        ‖GoldbachBeaumontHigh.prefixPoly C (fun n => (convReal M_fn M_fn n : ℂ)) t‖ ^ 2 :=
      intervalIntegral.integral_nonneg huv (fun _ _ => sq_nonneg _)
    linarith only [hmang, hnn]
  have hpt : ∀ t : ℝ, ‖(∑ n ∈ Ioc 0 C, (indBal U n : ℂ) * Ex (t * (n : ℝ)))‖ ^ 2 ≤
      3 * ‖fourierOn (Ioc 0 C) fm t‖ ^ 2 +
      3 * ‖fourierOn (Ioc 0 C) fp t‖ ^ 2 +
      3 * ‖fourierOn (Ioc 0 C) fs t‖ ^ 2 := by
    intro t
    have hsplit : (∑ n ∈ Ioc 0 C, (indBal U n : ℂ) * Ex (t * (n : ℝ))) =
        fourierOn (Ioc 0 C) fm t + fourierOn (Ioc 0 C) fp t + fourierOn (Ioc 0 C) fs t := by
      unfold fourierOn
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun n hn => ?_
      rw [hdecomp n hn]
      dsimp only [fm, fp, fs]; push_cast; ring
    rw [hsplit]
    have h1 := (norm_add_le (fourierOn (Ioc 0 C) fm t + fourierOn (Ioc 0 C) fp t)
      (fourierOn (Ioc 0 C) fs t)).trans
      (add_le_add (norm_add_le (fourierOn (Ioc 0 C) fm t) (fourierOn (Ioc 0 C) fp t)) le_rfl)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hs1 := sq_nonneg (‖fourierOn (Ioc 0 C) fm t‖ - ‖fourierOn (Ioc 0 C) fp t‖)
    have hs2 := sq_nonneg (‖fourierOn (Ioc 0 C) fm t‖ - ‖fourierOn (Ioc 0 C) fs t‖)
    have hs3 := sq_nonneg (‖fourierOn (Ioc 0 C) fp t‖ - ‖fourierOn (Ioc 0 C) fs t‖)
    have hid : (‖fourierOn (Ioc 0 C) fm t‖ + ‖fourierOn (Ioc 0 C) fp t‖ + ‖fourierOn (Ioc 0 C) fs t‖) ^ 2 +
        (‖fourierOn (Ioc 0 C) fm t‖ - ‖fourierOn (Ioc 0 C) fp t‖) ^ 2 +
        (‖fourierOn (Ioc 0 C) fm t‖ - ‖fourierOn (Ioc 0 C) fs t‖) ^ 2 +
        (‖fourierOn (Ioc 0 C) fp t‖ - ‖fourierOn (Ioc 0 C) fs t‖) ^ 2 =
        3 * ‖fourierOn (Ioc 0 C) fm t‖ ^ 2 + 3 * ‖fourierOn (Ioc 0 C) fp t‖ ^ 2 +
        3 * ‖fourierOn (Ioc 0 C) fs t‖ ^ 2 := by ring
    linarith only [h2, hs1, hs2, hs3, hid]
  have hc_lhs : Continuous (fun t => ‖∑ n ∈ Ioc 0 C, (indBal U n : ℂ) * Ex (t * (n : ℝ))‖ ^ 2) :=
    ((fourierOn_continuous (Ioc 0 C) (fun n => (indBal U n : ℂ))).norm).pow 2
  have hc_m : Continuous (fun t => 3 * ‖fourierOn (Ioc 0 C) fm t‖ ^ 2) :=
    continuous_const.mul (((fourierOn_continuous _ fm).norm).pow 2)
  have hc_p : Continuous (fun t => 3 * ‖fourierOn (Ioc 0 C) fp t‖ ^ 2) :=
    continuous_const.mul (((fourierOn_continuous _ fp).norm).pow 2)
  have hc_s : Continuous (fun t => 3 * ‖fourierOn (Ioc 0 C) fs t‖ ^ 2) :=
    continuous_const.mul (((fourierOn_continuous _ fs).norm).pow 2)
  calc
    (∫ t in α..(α + 1 / (H : ℝ)), ‖∑ n ∈ Ioc 0 C, (indBal U n : ℂ) * Ex (t * (n : ℝ))‖ ^ 2)
      ≤ ∫ t in α..(α + 1 / (H : ℝ)),
          (3 * ‖fourierOn (Ioc 0 C) fm t‖ ^ 2 +
           3 * ‖fourierOn (Ioc 0 C) fp t‖ ^ 2 +
           3 * ‖fourierOn (Ioc 0 C) fs t‖ ^ 2) :=
        intervalIntegral.integral_mono_on huv
          (hc_lhs.intervalIntegrable (μ := volume) _ _)
          (((hc_m.add hc_p).add hc_s).intervalIntegrable (μ := volume) _ _)
          (fun t _ => hpt t)
    _ = 3 * (∫ t in α..(α + 1 / (H : ℝ)), ‖fourierOn (Ioc 0 C) fm t‖ ^ 2) +
        3 * (∫ t in α..(α + 1 / (H : ℝ)), ‖fourierOn (Ioc 0 C) fp t‖ ^ 2) +
        3 * (∫ t in α..(α + 1 / (H : ℝ)), ‖fourierOn (Ioc 0 C) fs t‖ ^ 2) := by
        have hc_mp : Continuous (fun t => 3 * ‖fourierOn (Ioc 0 C) fm t‖ ^ 2 + 3 * ‖fourierOn (Ioc 0 C) fp t‖ ^ 2) :=
          hc_m.add hc_p
        rw [intervalIntegral.integral_add (hc_mp.intervalIntegrable (μ := volume) _ _)
              (hc_s.intervalIntegrable (μ := volume) _ _),
            intervalIntegral.integral_add (hc_m.intervalIntegrable (μ := volume) _ _)
              (hc_p.intervalIntegrable (μ := volume) _ _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul]
    _ ≤ 3 * ((N : ℝ) / (g : ℝ) ^ 11) + 3 * ((N : ℝ) / (g : ℝ) ^ 11) +
        3 * ((N : ℝ) / (g : ℝ) ^ 11) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hm_cell (by norm_num))
          (mul_le_mul_of_nonneg_left hpp_cell (by norm_num)))
          (mul_le_mul_of_nonneg_left hsq_cell (by norm_num))
    _ ≤ 12 * (N : ℝ) / (g : ℝ) ^ 11 := by
        have hg_pos : (0 : ℝ) < (g : ℝ) ^ 11 := pow_pos (by exact_mod_cast hg1) 11
        have h12 : 12 * (N : ℝ) / (g : ℝ) ^ 11 =
            3 * ((N : ℝ) / (g : ℝ) ^ 11) + 3 * ((N : ℝ) / (g : ℝ) ^ 11) +
            3 * ((N : ℝ) / (g : ℝ) ^ 11) + 3 * ((N : ℝ) / (g : ℝ) ^ 11) := by ring
        linarith only [div_pos hN_pos hg_pos, h12]

/-- Exact pointwise decomposition of `mangoldtTail U N` into `k = 3` Heath-Brown active sharp boxes
on `Ioc U (N / U)`. -/
theorem mangoldtTail_eq_sum_active_tailBox (U N v : ℕ) :
    let X_v := N / U
    let HC₀ := rangeCutoff (X_v : ℝ) 3
    mangoldtTail U N v =
      ∑ j ∈ range 3, ((-1 : ℝ) ^ j * ((3 : ℕ).choose (j + 1) : ℝ)) *
        ∑ b ∈ activeChoices X_v HC₀ j (Ioc U X_v), tailBox U X_v HC₀ j b v := by
  dsimp only [mangoldtTail, tailBox]
  let X_v := N / U
  let HC₀ := rangeCutoff (X_v : ℝ) 3
  by_cases hwin : U < v ∧ v ≤ X_v
  · rw [ite_eq_left hwin]
    have hv_lt : v < (HC₀ + 1) ^ 3 :=
      lt_rangeCutoff_power (Nat.cast_nonneg X_v) (by decide : 0 < 3) (by exact_mod_cast hwin.2)
    rw [heathBrown_apply HC₀ 3 v hv_lt, sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [block_partition X_v HC₀ j hwin.2, mul_div_assoc, sum_div]
    congr 1
    have hact : (∑ b ∈ activeChoices X_v HC₀ j (Ioc U X_v),
        (if U < v ∧ v ≤ X_v then boxProduct HC₀ j b v / Real.log (v : ℝ) else 0)) =
        ∑ b ∈ activeChoices X_v HC₀ j (Ioc U X_v), boxProduct HC₀ j b v / Real.log (v : ℝ) :=
      sum_congr rfl fun b _ => ite_eq_left hwin
    rw [hact]
    symm
    apply sum_subset (filter_subset _ _)
    intro b hb hnot
    have hz : boxProduct HC₀ j b v = 0 := by
      by_contra hnz
      exact hnot (mem_filter.mpr ⟨hb, v, mem_Ioc.mpr hwin, hnz⟩)
    rw [hz, zero_div]
  · rw [ite_eq_right hwin]
    symm
    apply sum_eq_zero; intro j _
    rw [sum_congr rfl (fun b _ => ite_eq_right hwin), sum_const_zero, mul_zero]

/-- Grid scale `L = 4 * N^50` for 2-factor log-cutoff separation. -/
def LGrid (N : ℕ) : ℝ := 4 * (N : ℝ) ^ 50

/-- Integer log-grid coordinate `⌊L * log m⌋₊`. -/
def zGrid (N m : ℕ) : ℕ := ⌊LGrid N * Real.log (m : ℝ)⌋₊

/-- Log-grid threshold `⌊L * log(U + 1/2)⌋₊`. -/
def s₀Grid (U N : ℕ) : ℕ := ⌊LGrid N * Real.log ((U : ℝ) + 1 / 2)⌋₊

/-- Periodic DFT modulus `⌈4 * L * log(128 * N)⌉₊`. -/
def KGrid (N : ℕ) : ℕ := ⌈4 * LGrid N * Real.log (128 * (N : ℝ))⌉₊

/-- Uncapped exact tail weight `1_{U < v} / log v`. -/
def wExactTail (U v : ℕ) : ℝ := if U < v then 1 / Real.log (v : ℝ) else 0

private lemma logGrid_properties {U N : ℕ} (hN : 64 ≤ N) (hU4 : 4 ≤ U) (hUN : U ≤ N) :
    2 ≤ KGrid N ∧
    (∀ u w : ℕ, 1 ≤ u → 1 ≤ w → u * w ≤ 64 * N →
      zGrid N u + zGrid N w ∈ range (KGrid N) ∧
      |wExactTail U (u * w) - stepReciprocalProfile (LGrid N) (s₀Grid U N)
        (zGrid N u + zGrid N w)| ≤ 1 / (N : ℝ) ^ 50) ∧
    ((1 / 5 : ℝ) * Real.log (N : ℝ) ≤ Real.log (U : ℝ) →
      (KGrid N : ℝ) ≤ (N : ℝ) ^ 52 →
      (∑ j ∈ range (KGrid N),
        ‖periodicDFT (KGrid N) (stepReciprocalProfile (LGrid N) (s₀Grid U N)) j‖) ≤ 270) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hL_pos : 0 < LGrid N := by dsimp [LGrid]; positivity
  have hL_ge : 4 * (64 : ℝ) ^ 50 ≤ LGrid N := by
    dsimp [LGrid]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hN : (64 : ℝ) ≤ N) 50) (by norm_num)
  have hlog128_ge1 : (1 : ℝ) ≤ Real.log (128 * (N : ℝ)) := by
    apply Real.exp_le_exp.mp
    rw [Real.exp_log (by positivity)]
    exact Real.exp_one_lt_three.le.trans (by linarith only [hN_pos, hN1])
  have hK2 : 2 ≤ KGrid N := by
    have hr : (2 : ℝ) ≤ KGrid N := by
      calc
        (2 : ℝ) ≤ 4 * LGrid N * 1 := by linarith only [hL_ge]
        _ ≤ 4 * LGrid N * Real.log (128 * (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog128_ge1 (by positivity)
        _ ≤ (KGrid N : ℝ) := Nat.le_ceil _
    exact_mod_cast hr
  refine ⟨hK2, ?_, ?_⟩
  · intro u w hu1 hw1 huw_hi
    have hu_r : (1 : ℝ) ≤ u := by exact_mod_cast hu1
    have hw_r : (1 : ℝ) ≤ w := by exact_mod_cast hw1
    have hu_nn : 0 ≤ LGrid N * Real.log (u : ℝ) := mul_nonneg hL_pos.le (Real.log_nonneg hu_r)
    have hw_nn : 0 ≤ LGrid N * Real.log (w : ℝ) := mul_nonneg hL_pos.le (Real.log_nonneg hw_r)
    let v := u * w
    let s := zGrid N u + zGrid N w
    have hv1 : 1 ≤ v := Nat.mul_pos hu1 hw1
    have hlog_v : LGrid N * Real.log (v : ℝ) =
        LGrid N * Real.log (u : ℝ) + LGrid N * Real.log (w : ℝ) := by
      dsimp [v]; push_cast
      rw [Real.log_mul (by positivity) (by positivity), mul_add]
    have hs_le : (s : ℝ) ≤ LGrid N * Real.log (v : ℝ) := by
      dsimp [s, zGrid]; push_cast
      linarith only [Nat.floor_le hu_nn, Nat.floor_le hw_nn, hlog_v]
    have hs_gt : LGrid N * Real.log (v : ℝ) - 2 < (s : ℝ) := by
      dsimp [s, zGrid]; push_cast
      linarith only [Nat.lt_floor_add_one (LGrid N * Real.log (u : ℝ)),
        Nat.lt_floor_add_one (LGrid N * Real.log (w : ℝ)), hlog_v]
    have hs_mem : s ∈ range (KGrid N) := by
      apply mem_range.mpr
      have hlt_r : (s : ℝ) < KGrid N := by
        have hl1 : Real.log (v : ℝ) < Real.log (128 * (N : ℝ)) :=
          Real.log_lt_log (by exact_mod_cast hv1) (by
            have h64 : (v : ℝ) ≤ 64 * (N : ℝ) := by exact_mod_cast huw_hi
            linarith only [h64, hN_pos])
        calc
          (s : ℝ) ≤ LGrid N * Real.log (v : ℝ) := hs_le
          _ < LGrid N * Real.log (128 * (N : ℝ)) := mul_lt_mul_of_pos_left hl1 hL_pos
          _ ≤ 4 * LGrid N * Real.log (128 * (N : ℝ)) := by
              linarith only [mul_pos hL_pos (zero_lt_one.trans_le hlog128_ge1)]
          _ ≤ (KGrid N : ℝ) := Nat.le_ceil _
      exact_mod_cast hlt_r
    let u₀ : ℝ := (U : ℝ) + 1 / 2
    have hu0_pos : 0 < u₀ := by dsimp [u₀]; positivity
    have hu0_ge1 : (1 : ℝ) ≤ u₀ := by
      have : (4 : ℝ) ≤ U := by exact_mod_cast hU4
      dsimp [u₀]; linarith only [this]
    have hs0_le : (s₀Grid U N : ℝ) ≤ LGrid N * Real.log u₀ :=
      Nat.floor_le (mul_nonneg hL_pos.le (Real.log_nonneg hu0_ge1))
    have hs0_gt : LGrid N * Real.log u₀ - 1 < (s₀Grid U N : ℝ) := by
      have h := Nat.lt_floor_add_one (LGrid N * Real.log u₀)
      change LGrid N * Real.log u₀ < (s₀Grid U N : ℝ) + 1 at h
      linarith only [h]
    have hUN_r : (U : ℝ) ≤ N := by exact_mod_cast hUN
    have hthresh : U < v ↔ s₀Grid U N < s := by
      constructor
      · intro hUv
        have hv_ge : (U : ℝ) + 1 ≤ (v : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hUv)
        have hgap_log : 1 / (4 * (N : ℝ)) ≤ Real.log (v : ℝ) - Real.log u₀ := by
          have h1 := Real.log_le_sub_one_of_pos (div_pos hu0_pos (by positivity : (0 : ℝ) < (U : ℝ) + 1))
          rw [Real.log_div hu0_pos.ne' (by positivity)] at h1
          have hsub : u₀ / ((U : ℝ) + 1) - 1 = -(1 / (2 * ((U : ℝ) + 1))) := by
            dsimp [u₀]; field_simp; ring
          rw [hsub] at h1
          have h2 : Real.log ((U : ℝ) + 1) ≤ Real.log (v : ℝ) := Real.log_le_log (by positivity) hv_ge
          have h3 : 1 / (4 * (N : ℝ)) ≤ 1 / (2 * ((U : ℝ) + 1)) :=
            one_div_le_one_div_of_le (by positivity) (by linarith only [hUN_r, hN1])
          linarith only [h1, h2, h3]
        have hgap_L : (4 : ℝ) ≤ LGrid N * (Real.log (v : ℝ) - Real.log u₀) := by
          calc
            (4 : ℝ) ≤ (N : ℝ) ^ 49 := by
              have h64 : (64 : ℝ) ≤ N := by exact_mod_cast hN
              exact (by norm_num : (4 : ℝ) ≤ 64 ^ 49).trans (pow_le_pow_left₀ (by norm_num) h64 49)
            _ = LGrid N * (1 / (4 * (N : ℝ))) := by
                dsimp [LGrid]; field_simp [hN_pos.ne']
            _ ≤ LGrid N * (Real.log (v : ℝ) - Real.log u₀) :=
                mul_le_mul_of_nonneg_left hgap_log hL_pos.le
        have hlt_s : (s₀Grid U N : ℝ) < (s : ℝ) := by
          have hexp : LGrid N * (Real.log (v : ℝ) - Real.log u₀) =
              LGrid N * Real.log (v : ℝ) - LGrid N * Real.log u₀ := by ring
          linarith only [hs0_le, hs_gt, hgap_L, hexp]
        exact_mod_cast hlt_s
      · intro hs_lt
        by_contra hnot_gt
        have hvU : (v : ℝ) ≤ U := by exact_mod_cast (Nat.le_of_not_lt hnot_gt)
        have hUr_pos : (0 : ℝ) < U := by exact_mod_cast (by omega : 0 < U)
        have hgap_log : 1 / (4 * (N : ℝ)) ≤ Real.log u₀ - Real.log (v : ℝ) := by
          have h1 := Real.log_le_sub_one_of_pos (div_pos hUr_pos hu0_pos)
          rw [Real.log_div hUr_pos.ne' hu0_pos.ne'] at h1
          have hsub : (U : ℝ) / u₀ - 1 = -(1 / (2 * u₀)) := by
            dsimp [u₀]; field_simp [hu0_pos.ne']; ring
          rw [hsub] at h1
          have h2 : Real.log (v : ℝ) ≤ Real.log (U : ℝ) :=
            Real.log_le_log (by exact_mod_cast hv1) hvU
          have h3 : 1 / (4 * (N : ℝ)) ≤ 1 / (2 * u₀) :=
            one_div_le_one_div_of_le (by positivity) (by dsimp [u₀]; linarith only [hUN_r, hN1])
          linarith only [h1, h2, h3]
        have hgap_L : (4 : ℝ) ≤ LGrid N * (Real.log u₀ - Real.log (v : ℝ)) := by
          calc
            (4 : ℝ) ≤ (N : ℝ) ^ 49 := by
              have h64 : (64 : ℝ) ≤ N := by exact_mod_cast hN
              exact (by norm_num : (4 : ℝ) ≤ 64 ^ 49).trans (pow_le_pow_left₀ (by norm_num) h64 49)
            _ = LGrid N * (1 / (4 * (N : ℝ))) := by
                dsimp [LGrid]; field_simp [hN_pos.ne']
            _ ≤ LGrid N * (Real.log u₀ - Real.log (v : ℝ)) :=
                mul_le_mul_of_nonneg_left hgap_log hL_pos.le
        have hexp : LGrid N * (Real.log u₀ - Real.log (v : ℝ)) =
            LGrid N * Real.log u₀ - LGrid N * Real.log (v : ℝ) := by ring
        have hs_lt_r : (s₀Grid U N : ℝ) < (s : ℝ) := by exact_mod_cast hs_lt
        linarith only [hs0_gt, hs_le, hgap_L, hexp, hs_lt_r]
    refine ⟨hs_mem, ?_⟩
    dsimp only [wExactTail, stepReciprocalProfile]
    by_cases hUv : U < v
    · have hs_gt0 : s₀Grid U N < s := hthresh.mp hUv
      rw [ite_eq_left hUv, ite_eq_left hs_gt0]
      have hlv_ge1 : (1 : ℝ) ≤ Real.log (v : ℝ) := by
        apply Real.exp_le_exp.mp
        rw [Real.exp_log (by exact_mod_cast (by omega : 0 < v))]
        exact Real.exp_one_lt_three.le.trans (by exact_mod_cast (by omega : 3 ≤ v))
      have hs_lo : (1 / 2 : ℝ) * LGrid N ≤ (s : ℝ) := by
        have h1 : LGrid N ≤ LGrid N * Real.log (v : ℝ) := le_mul_of_one_le_right hL_pos.le hlv_ge1
        linarith only [hs_gt, h1, hL_ge]
      have hs_pos : (0 : ℝ) < s := (by positivity : (0 : ℝ) < (1 / 2) * LGrid N).trans_le hs_lo
      have hlv_pos : (0 : ℝ) < Real.log (v : ℝ) := zero_lt_one.trans_le hlv_ge1
      have hdiff_eq : 1 / Real.log (v : ℝ) - LGrid N / (s : ℝ) =
          ((s : ℝ) - LGrid N * Real.log (v : ℝ)) / (Real.log (v : ℝ) * (s : ℝ)) := by
        field_simp [hlv_pos.ne', hs_pos.ne']
      rw [hdiff_eq, abs_div, abs_of_pos (mul_pos hlv_pos hs_pos)]
      have hnum : |(s : ℝ) - LGrid N * Real.log (v : ℝ)| ≤ 2 := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith only [hs_le])]
        linarith only [hs_gt]
      have hden : 2 * (N : ℝ) ^ 50 ≤ Real.log (v : ℝ) * (s : ℝ) := by
        calc
          2 * (N : ℝ) ^ 50 = 1 * ((1 / 2 : ℝ) * LGrid N) := by dsimp [LGrid]; ring
          _ ≤ Real.log (v : ℝ) * (s : ℝ) := mul_le_mul hlv_ge1 hs_lo (by positivity) hlv_pos.le
      calc
        |(s : ℝ) - LGrid N * Real.log (v : ℝ)| / (Real.log (v : ℝ) * (s : ℝ))
          ≤ 2 / (2 * (N : ℝ) ^ 50) :=
            div_le_div₀ (by norm_num) hnum (by positivity) hden
        _ = 1 / (N : ℝ) ^ 50 := by field_simp [hN_pos.ne']
    · have hns : ¬ s₀Grid U N < s := fun h => hUv (hthresh.mpr h)
      rw [ite_eq_right hUv, ite_eq_right hns, sub_self, abs_zero]
      positivity
  · intro hlogU_lo hK_pow
    have hlogN_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
      apply Real.exp_le_exp.mp
      rw [Real.exp_log hN_pos]
      exact Real.exp_one_lt_three.le.trans (by exact_mod_cast (by omega : 3 ≤ N))
    have hlogU_pos : 0 < Real.log (U : ℝ) := by linarith only [hlogU_lo, hlogN_ge1]
    have hs01_gt : LGrid N * Real.log (U : ℝ) ≤ ((s₀Grid U N + 1 : ℕ) : ℝ) := by
      have hl : Real.log (U : ℝ) ≤ Real.log ((U : ℝ) + 1 / 2) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < U)) (by linarith only)
      have h1 : LGrid N * Real.log (U : ℝ) ≤ LGrid N * Real.log ((U : ℝ) + 1 / 2) :=
        mul_le_mul_of_nonneg_left hl hL_pos.le
      have h2 := (Nat.lt_floor_add_one (LGrid N * Real.log ((U : ℝ) + 1 / 2))).le
      push_cast
      exact h1.trans h2
    have hdiv_le : LGrid N / ((s₀Grid U N + 1 : ℕ) : ℝ) ≤ 5 / Real.log (N : ℝ) := by
      calc
        LGrid N / ((s₀Grid U N + 1 : ℕ) : ℝ)
          ≤ LGrid N / (LGrid N * Real.log (U : ℝ)) :=
            div_le_div_of_nonneg_left hL_pos.le (mul_pos hL_pos hlogU_pos) hs01_gt
        _ = 1 / Real.log (U : ℝ) := by field_simp [hL_pos.ne', hlogU_pos.ne']
        _ ≤ 1 / ((1 / 5 : ℝ) * Real.log (N : ℝ)) :=
            one_div_le_one_div_of_le (by positivity) hlogU_lo
        _ = 5 / Real.log (N : ℝ) := by field_simp [(zero_lt_one.trans_le hlogN_ge1).ne']
    have hlogK_le : 2 + Real.log (KGrid N : ℝ) ≤ 54 * Real.log (N : ℝ) := by
      have hl : Real.log (KGrid N : ℝ) ≤ 52 * Real.log (N : ℝ) := by
        have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < KGrid N)) hK_pow
        rwa [Real.log_pow, Nat.cast_ofNat] at h1
      linarith only [hl, hlogN_ge1]
    refine (stepReciprocal_dft_l1_le hK2 hL_pos.le).trans ?_
    calc
      (LGrid N / ((s₀Grid U N + 1 : ℕ) : ℝ)) * (2 + Real.log (KGrid N : ℝ))
        ≤ (5 / Real.log (N : ℝ)) * (54 * Real.log (N : ℝ)) :=
          mul_le_mul hdiv_le hlogK_le (by positivity) (by positivity)
      _ = 270 := by field_simp [(zero_lt_one.trans_le hlogN_ge1).ne']; norm_num

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
/-- Core Type II box-convolution deep-cell `L²` bound:
Given an active Heath-Brown box `b₁` (`j₁ < 3`) with a slot subset `t₁` satisfying
`g^50 ≤ upperNat b₁ t₁ ≤ N^(17/40)`, and any companion sequence `ψ` supported on `Ioc U (N / U)`
bounded by `ζ^6(v) * (1 + log(64 N))`, the prefix cell `L²` integral of
`convReal (tailBox U (N / U) HC₀ j₁ b₁) ψ` on `Ioc 0 C` (`C ≤ N`) is at most `N / g^14`. -/
theorem weighted_typeII_box_conv_cell_le {N C H g R_g j₁ : ℕ}
    (hN : 64 ≤ N) (hCN : C ≤ N) (hj₁ : j₁ < 3)
    (hg : 1000000 ≤ g) (hH_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) ≤ (H : ℝ))
    (hH_hi : (H : ℝ) ≤ (N : ℝ))
    (hRg_le_H : R_g ≤ H)
    (hg16_le_N : (g : ℝ) ^ 16 ≤ (N : ℝ))
    (hg_bil16 : (16 : ℝ) ≤ (g : ℝ) ^ (2 / 5 : ℝ))
    (hM_h_gap : (N : ℝ) ^ (17 / 40 : ℝ) * ((g : ℝ) ^ 40) ≤ ((H / 6 : ℕ) : ℝ))
    (hq_h_gap : (R_g : ℝ) * ((g : ℝ) ^ 40) ≤ ((H / 6 : ℕ) : ℝ))
    (hlog2q_bil : 1 + Real.log (2 * (N : ℝ)) ≤ (g : ℝ) ^ (2 / 5 : ℝ))
    (hlog64_pow : 65 * (1 + Real.log (64 * (N : ℝ))) ^ 186 ≤ (g : ℝ) ^ 20)
    (hU4 : 4 ≤ ⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊)
    (hU_le_N : ⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊ ≤ N)
    (hlogU_lo : (1 / 5 : ℝ) * Real.log (N : ℝ) ≤ Real.log (⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊ : ℝ))
    (hK_pow : (KGrid N : ℝ) ≤ (N : ℝ) ^ 52)
    (b₁ : Choice j₁)
    (hb₁ : b₁ ∈ activeChoices (N / ⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊)
      (rangeCutoff ((N / ⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊ : ℕ) : ℝ) 3) j₁
      (Ioc ⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊ (N / ⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊)))
    (t₁ : Finset {i // i ∈ slots j₁}) (ht₁ : t₁ ⊆ (slots j₁).attach)
    (ht₁_lo : (g : ℝ) ^ 50 ≤ (upperNat b₁ t₁ : ℝ))
    (ht₁_hi : (upperNat b₁ t₁ : ℝ) ≤ (N : ℝ) ^ (17 / 40 : ℝ))
    (ψ : ℕ → ℝ)
    (hψ_supp : ∀ v, ψ v ≠ 0 → ⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊ < v ∧ v ≤ N / ⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊)
    (hψ_bound : ∀ v ∈ Icc 1 (N / ⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊),
      |ψ v| ≤ ((ArithmeticFunction.zeta ^ 6) v : ℝ) * (1 + Real.log (64 * (N : ℝ))))
    {α : ℝ} {r_rat : ℚ}
    (hQq : g ^ 1000 < r_rat.den) (hqR : r_rat.den ≤ R_g)
    (happrox : |α - (r_rat : ℝ)| ≤ 1 / ((r_rat.den : ℝ) * (R_g : ℝ))) :
    let U := ⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊
    let X_v := N / U
    let HC₀ := rangeCutoff (X_v : ℝ) 3
    (∫ t in α..(α + 1 / (H : ℝ)),
      ‖GoldbachBeaumontHigh.prefixPoly C
        (fun n => (convReal (tailBox U X_v HC₀ j₁ b₁) ψ n : ℂ)) t‖ ^ 2) ≤
      (N : ℝ) / (g : ℝ) ^ 14 := by
  obtain ⟨U, hU_def⟩ : ∃ y : ℕ, y = ⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊ := ⟨_, rfl⟩
  dsimp only
  rw [← hU_def] at hU4 hU_le_N hlogU_lo hb₁ hψ_supp hψ_bound ⊢
  let X_v := N / U
  let HC₀ := rangeCutoff (X_v : ℝ) 3
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hg1 : 1 ≤ g := (by norm_num : 1 ≤ 1000000).trans hg
  have hgr_pos : (0 : ℝ) < g := by exact_mod_cast hg1
  have hgr_ge1 : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  have hH_ge4 : 4 ≤ H := by
    have hN12 : (8 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact (by norm_num : (8 : ℝ) = Real.sqrt 64).trans_le (Real.sqrt_le_sqrt (by exact_mod_cast hN))
    exact_mod_cast (show (4 : ℝ) ≤ H by linarith only [hH_lo, hN12])
  have hHr_pos : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have huv : α ≤ α + 1 / (H : ℝ) := by linarith only [one_div_pos.mpr hHr_pos]
  -- Extract witness `v₁*` from `activeChoices` to bound `upperNat b₁ t₁ * upperNat b₁ t₁_c ≤ 64 * N`
  obtain ⟨_, v₁_star, hv₁_mem, hv₁_nz⟩ := mem_filter.mp hb₁
  let t₁_c := (slots j₁).attach \ t₁
  have ht₁_c_sub : t₁_c ⊆ (slots j₁).attach := sdiff_subset
  have hpair_up : upperNat b₁ t₁ * upperNat b₁ t₁_c ≤ 64 * N :=
    (paired_upper_le hj₁ b₁ t₁ ht₁ hv₁_nz (mem_Ioc.mp hv₁_mem).2).trans
      (Nat.mul_le_mul_left 64 (Nat.div_le_self N U))
  let M₁ := lowerNat b₁ t₁
  let J₁ := rowLength b₁ t₁
  let M₂ := lowerNat b₁ t₁_c
  let J₂ := rowLength b₁ t₁_c
  let I₁ := Ico M₁ (M₁ + J₁)
  let I₂ := Ico M₂ (M₂ + J₂)
  have hM₁_pos : 0 < M₁ := lowerNat_pos b₁ t₁
  have hM₂_pos : 0 < M₂ := lowerNat_pos b₁ t₁_c
  have hI₁_bounds : ∀ u ∈ I₁, 1 ≤ u ∧ u ≤ upperNat b₁ t₁ := by
    intro u hu
    dsimp only [I₁, M₁, J₁] at hu
    rw [row_endpoint] at hu
    obtain ⟨h1, h2⟩ := mem_Ico.mp hu; omega
  have hI₂_bounds : ∀ w ∈ I₂, 1 ≤ w ∧ w ≤ upperNat b₁ t₁_c := by
    intro w hw
    dsimp only [I₂, M₂, J₂] at hw
    rw [row_endpoint] at hw
    obtain ⟨h1, h2⟩ := mem_Ico.mp hw; omega
  -- Exact 3-fold representation of `convReal (tailBox ...) ψ n` on `Ioc 0 C`
  have hconv_3fold : ∀ n ≤ C,
      (convReal (tailBox U X_v HC₀ j₁ b₁) ψ n : ℂ) =
      if n = 0 then 0 else
        ∑ u₁ ∈ I₁, ∑ w₁ ∈ I₂, ∑ v₂ ∈ Ioc U X_v,
          if u₁ * (w₁ * v₂) = n then
            (wExactTail U (u₁ * w₁) : ℂ) *
              groupedCoeff HC₀ j₁ b₁ t₁ u₁ *
              groupedCoeff HC₀ j₁ b₁ t₁_c w₁ *
              (ψ v₂ : ℂ)
          else 0 := by
    intro n hnC
    by_cases hn0 : n = 0
    · subst hn0; simp [convReal]
    rw [ite_eq_right hn0]
    have hnN : n ≤ N := hnC.trans hCN
    -- First drop `v₁ ≤ X_v` from `tailBox` using `U < v₂` and `v₁ * v₂ = n ≤ N`
    have hdrop_hi : convReal (tailBox U X_v HC₀ j₁ b₁) ψ n =
        ∑ v₂ ∈ Ioc U X_v, ∑ v₁ ∈ Icc 1 N,
          if v₁ * v₂ = n then wExactTail U v₁ * boxProduct HC₀ j₁ b₁ v₁ * ψ v₂ else 0 := by
      unfold convReal
      have hprod_eq :
          (∑ v₂ ∈ Ioc U X_v, ∑ v₁ ∈ Icc 1 N,
            if v₁ * v₂ = n then wExactTail U v₁ * boxProduct HC₀ j₁ b₁ v₁ * ψ v₂ else 0) =
          ∑ uv ∈ (Icc 1 N ×ˢ Ioc U X_v).filter (fun uv => uv.1 * uv.2 = n),
            wExactTail U uv.1 * boxProduct HC₀ j₁ b₁ uv.1 * ψ uv.2 := by
        rw [sum_comm, ← sum_product', ← sum_filter]
      rw [hprod_eq]
      have hsub_ant : (Icc 1 N ×ˢ Ioc U X_v).filter (fun uv => uv.1 * uv.2 = n) ⊆
          n.divisorsAntidiagonal := by
        intro uv huv
        exact Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp huv).2, hn0⟩
      rw [← sum_subset hsub_ant]
      · refine sum_congr rfl fun uv huv => ?_
        obtain ⟨hmem_p, hmul⟩ := mem_filter.mp huv
        have hv₂_gt : U < uv.2 := (mem_Ioc.mp (mem_product.mp hmem_p).2).1
        have hv₁_hi : uv.1 ≤ X_v := (Nat.le_div_iff_mul_le (by omega : 0 < U)).mpr
          ((Nat.mul_le_mul_left uv.1 hv₂_gt.le).trans (hmul.le.trans hnN))
        dsimp only [tailBox, wExactTail]
        by_cases hU1 : U < uv.1
        · have hw1 : U < uv.1 ∧ uv.1 ≤ X_v := ⟨hU1, hv₁_hi⟩
          rw [ite_eq_left hw1, ite_eq_left hU1]; ring
        · have hnw1 : ¬ (U < uv.1 ∧ uv.1 ≤ X_v) := fun h => hU1 h.1
          rw [ite_eq_right hnw1, ite_eq_right hU1]; ring
      · intro uv huv hnot
        obtain ⟨hmul, _⟩ := Nat.mem_divisorsAntidiagonal.mp huv
        by_cases hψ0 : ψ uv.2 = 0
        · rw [hψ0, mul_zero]
        · exfalso; apply hnot
          obtain ⟨hU2, h2_hi⟩ := hψ_supp uv.2 hψ0
          have h1_pos : 1 ≤ uv.1 := by
            rcases Nat.eq_zero_or_pos uv.1 with h0 | hp
            · rw [h0, zero_mul] at hmul; exact absurd hmul.symm hn0
            · exact hp
          have h1_hi : uv.1 ≤ N :=
            (Nat.le_mul_of_pos_right uv.1 (by omega : 0 < uv.2)).trans (hmul.le.trans hnN)
          exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨h1_pos, h1_hi⟩,
            mem_Ioc.mpr ⟨hU2, h2_hi⟩⟩, hmul⟩
    rw [hdrop_hi]
    simp only [Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_mul, Complex.ofReal_zero]
    -- Expand `(boxProduct HC₀ j₁ b₁ v₁ : ℂ)` via `boxProduct_eq_bilinear`
    have hinner_v₂ : ∀ v₂ ∈ Ioc U X_v,
        (∑ v₁ ∈ Icc 1 N,
          if v₁ * v₂ = n then (wExactTail U v₁ : ℂ) * (boxProduct HC₀ j₁ b₁ v₁ : ℂ) * (ψ v₂ : ℂ) else 0) =
        ∑ u₁ ∈ I₁, ∑ w₁ ∈ I₂,
          if u₁ * (w₁ * v₂) = n then
            (wExactTail U (u₁ * w₁) : ℂ) * groupedCoeff HC₀ j₁ b₁ t₁ u₁ *
              groupedCoeff HC₀ j₁ b₁ t₁_c w₁ * (ψ v₂ : ℂ)
          else 0 := by
      intro v₂ hv₂
      have hv₂_pos : 0 < v₂ := by have := (mem_Ioc.mp hv₂).1; omega
      have hexp_v₁ : ∀ v₁ ∈ Icc 1 N,
          (if v₁ * v₂ = n then (wExactTail U v₁ : ℂ) * (boxProduct HC₀ j₁ b₁ v₁ : ℂ) * (ψ v₂ : ℂ) else 0) =
          ∑ u₁ ∈ I₁, ∑ w₁ ∈ I₂,
            if u₁ * w₁ = v₁ ∧ v₁ * v₂ = n then
              (wExactTail U (u₁ * w₁) : ℂ) * groupedCoeff HC₀ j₁ b₁ t₁ u₁ *
                groupedCoeff HC₀ j₁ b₁ t₁_c w₁ * (ψ v₂ : ℂ)
            else 0 := by
        intro v₁ _
        rw [boxProduct_eq_bilinear b₁ t₁ ht₁ v₁]
        unfold GoldbachBeaumontBilinear.bilinearCoefficient
        by_cases hvn : v₁ * v₂ = n
        · rw [ite_eq_left hvn, mul_sum, sum_mul]
          refine sum_congr rfl fun u₁ _ => ?_
          rw [mul_sum, sum_mul]
          refine sum_congr rfl fun w₁ _ => ?_
          by_cases huw : u₁ * w₁ = v₁
          · subst huw; rw [ite_eq_left rfl, ite_eq_left ⟨rfl, hvn⟩]; ring
          · have hna : ¬ (u₁ * w₁ = v₁ ∧ v₁ * v₂ = n) := fun h => huw h.1
            rw [ite_eq_right huw, ite_eq_right hna]; ring
        · rw [ite_eq_right hvn]
          symm
          apply sum_eq_zero; intro u₁ _
          apply sum_eq_zero; intro w₁ _
          have hna : ¬ (u₁ * w₁ = v₁ ∧ v₁ * v₂ = n) := fun h => hvn h.2
          rw [ite_eq_right hna]
      rw [sum_congr rfl hexp_v₁, sum_comm]
      refine sum_congr rfl fun u₁ hu₁ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun w₁ hw₁ => ?_
      by_cases hmul_n : u₁ * (w₁ * v₂) = n
      · have huw_mem : u₁ * w₁ ∈ Icc 1 N := by
          have h1 : 1 ≤ u₁ * w₁ := Nat.mul_pos (hI₁_bounds u₁ hu₁).1 (hI₂_bounds w₁ hw₁).1
          have h2 : u₁ * w₁ ≤ N :=
            (Nat.le_mul_of_pos_right (u₁ * w₁) hv₂_pos).trans (by rw [mul_assoc, hmul_n]; exact hnN)
          exact mem_Icc.mpr ⟨h1, h2⟩
        rw [sum_eq_single (u₁ * w₁)]
        · rw [ite_eq_left ⟨rfl, by rwa [mul_assoc]⟩, ite_eq_left hmul_n]
        · intro v₁ _ hne
          have hna : ¬ (u₁ * w₁ = v₁ ∧ v₁ * v₂ = n) := fun h => hne h.1.symm
          rw [ite_eq_right hna]
        · intro hnot; exact absurd huw_mem hnot
      · rw [ite_eq_right hmul_n]
        apply sum_eq_zero; intro v₁ _
        have hna : ¬ (u₁ * w₁ = v₁ ∧ v₁ * v₂ = n) := by
          rintro ⟨rfl, hv⟩; exact hmul_n (by rwa [← mul_assoc])
        rw [ite_eq_right hna]
    rw [sum_congr rfl hinner_v₂]
    rw [sum_comm]
    refine sum_congr rfl fun u₁ _ => ?_
    rw [sum_comm]
  -- Split `wExactTail` into `wProf + wErr` using `logGrid_properties`
  obtain ⟨hK2, hgrid_pt, hdft_l1_imp⟩ := logGrid_properties hN hU4 hU_le_N
  have hdft_l1 := hdft_l1_imp hlogU_lo hK_pow
  let K_g := KGrid N
  let wProf := stepReciprocalProfile (LGrid N) (s₀Grid U N)
  let wErr : ℕ → ℕ → ℝ := fun u w => wExactTail U (u * w) - wProf (zGrid N u + zGrid N w)
  let c_mode : ℕ → ℕ → ℂ := fun j u =>
    groupedCoeff HC₀ j₁ b₁ t₁ u * Ex ((j : ℝ) * (zGrid N u : ℝ) / (K_g : ℝ))
  let b_mode : ℕ → ℕ → ℂ := fun j k =>
    ∑ w₁ ∈ I₂, ∑ v₂ ∈ Ioc U X_v,
      if w₁ * v₂ = k then
        groupedCoeff HC₀ j₁ b₁ t₁_c w₁ *
          Ex ((j : ℝ) * (zGrid N w₁ : ℝ) / (K_g : ℝ)) * (ψ v₂ : ℂ)
      else 0
  let K_set := Icc 1 (N / M₁)
  let mainCoeff : ℕ → ℂ := fun n =>
    ∑ j ∈ range K_g, periodicDFT K_g wProf j *
      GoldbachBeaumontBilinear.bilinearCoefficient I₁ K_set (c_mode j) (b_mode j) n
  let errCoeff : ℕ → ℂ := fun n =>
    if n = 0 then 0 else
      ∑ u₁ ∈ I₁, ∑ w₁ ∈ I₂, ∑ v₂ ∈ Ioc U X_v,
        if u₁ * (w₁ * v₂) = n then
          (wErr u₁ w₁ : ℂ) * groupedCoeff HC₀ j₁ b₁ t₁ u₁ *
            groupedCoeff HC₀ j₁ b₁ t₁_c w₁ * (ψ v₂ : ℂ)
        else 0
  -- Verify `convReal ... n = mainCoeff n + errCoeff n` for all `n ≤ C`
  have hsplit_coeff : ∀ n ≤ C,
      (convReal (tailBox U X_v HC₀ j₁ b₁) ψ n : ℂ) = mainCoeff n + errCoeff n := by
    intro n hnC
    rw [hconv_3fold n hnC]
    by_cases hn0 : n = 0
    · subst hn0
      have hm0 : mainCoeff 0 = 0 := by
        dsimp only [mainCoeff]
        apply sum_eq_zero; intro j _
        unfold GoldbachBeaumontBilinear.bilinearCoefficient
        have hz : (∑ m ∈ I₁, ∑ k ∈ K_set, if m * k = 0 then c_mode j m * b_mode j k else 0) = 0 := by
          apply sum_eq_zero; intro m hm
          apply sum_eq_zero; intro k hk
          have hmk_pos : 0 < m * k := Nat.mul_pos (hI₁_bounds m hm).1 (mem_Icc.mp hk).1
          rw [ite_eq_right hmk_pos.ne']
        rw [hz, mul_zero]
      simp [hm0, errCoeff]
    rw [ite_eq_right hn0]
    have herr_n : errCoeff n =
        ∑ u₁ ∈ I₁, ∑ w₁ ∈ I₂, ∑ v₂ ∈ Ioc U X_v,
          if u₁ * (w₁ * v₂) = n then
            (wErr u₁ w₁ : ℂ) * groupedCoeff HC₀ j₁ b₁ t₁ u₁ *
              groupedCoeff HC₀ j₁ b₁ t₁_c w₁ * (ψ v₂ : ℂ)
          else 0 := by simp [errCoeff, hn0]
    rw [herr_n]
    -- Show `mainCoeff n` equals the `wProf` 3-fold sum via `periodicDFT_inversion`
    have hmain_3fold : mainCoeff n =
        ∑ u₁ ∈ I₁, ∑ w₁ ∈ I₂, ∑ v₂ ∈ Ioc U X_v,
          if u₁ * (w₁ * v₂) = n then
            (wProf (zGrid N u₁ + zGrid N w₁) : ℂ) * groupedCoeff HC₀ j₁ b₁ t₁ u₁ *
              groupedCoeff HC₀ j₁ b₁ t₁_c w₁ * (ψ v₂ : ℂ)
          else 0 := by
      -- For fixed `j`, `bilinearCoefficient I₁ K_set (c_mode j) (b_mode j) n` equals the 3-fold sum
      have hbil_3fold : ∀ j ∈ range K_g,
          GoldbachBeaumontBilinear.bilinearCoefficient I₁ K_set (c_mode j) (b_mode j) n =
          ∑ u₁ ∈ I₁, ∑ w₁ ∈ I₂, ∑ v₂ ∈ Ioc U X_v,
            if u₁ * (w₁ * v₂) = n then
              Ex ((j : ℝ) * ((zGrid N u₁ + zGrid N w₁ : ℕ) : ℝ) / (K_g : ℝ)) *
                groupedCoeff HC₀ j₁ b₁ t₁ u₁ * groupedCoeff HC₀ j₁ b₁ t₁_c w₁ * (ψ v₂ : ℂ)
            else 0 := by
        intro j _
        unfold GoldbachBeaumontBilinear.bilinearCoefficient
        refine sum_congr rfl fun u₁ hu₁ => ?_
        have hexp_k : ∀ k ∈ K_set,
            (if u₁ * k = n then c_mode j u₁ * b_mode j k else 0) =
            ∑ w₁ ∈ I₂, ∑ v₂ ∈ Ioc U X_v,
              if w₁ * v₂ = k ∧ u₁ * k = n then
                Ex ((j : ℝ) * ((zGrid N u₁ + zGrid N w₁ : ℕ) : ℝ) / (K_g : ℝ)) *
                  groupedCoeff HC₀ j₁ b₁ t₁ u₁ * groupedCoeff HC₀ j₁ b₁ t₁_c w₁ * (ψ v₂ : ℂ)
              else 0 := by
          intro k _
          by_cases huk : u₁ * k = n
          · rw [ite_eq_left huk]
            dsimp only [c_mode, b_mode]
            rw [mul_sum]
            refine sum_congr rfl fun w₁ _ => ?_
            rw [mul_sum]
            refine sum_congr rfl fun v₂ _ => ?_
            by_cases hwv : w₁ * v₂ = k
            · rw [ite_eq_left hwv, ite_eq_left ⟨hwv, huk⟩]
              have hex_add :
                  Ex ((j : ℝ) * (zGrid N u₁ : ℝ) / (K_g : ℝ)) *
                  Ex ((j : ℝ) * (zGrid N w₁ : ℝ) / (K_g : ℝ)) =
                  Ex ((j : ℝ) * ((zGrid N u₁ + zGrid N w₁ : ℕ) : ℝ) / (K_g : ℝ)) := by
                rw [← Ex_add]
                congr 1; push_cast; ring
              calc
                (groupedCoeff HC₀ j₁ b₁ t₁ u₁ * Ex ((j : ℝ) * (zGrid N u₁ : ℝ) / (K_g : ℝ))) *
                    (groupedCoeff HC₀ j₁ b₁ t₁_c w₁ * Ex ((j : ℝ) * (zGrid N w₁ : ℝ) / (K_g : ℝ)) * (ψ v₂ : ℂ))
                  = (Ex ((j : ℝ) * (zGrid N u₁ : ℝ) / (K_g : ℝ)) *
                      Ex ((j : ℝ) * (zGrid N w₁ : ℝ) / (K_g : ℝ))) *
                      groupedCoeff HC₀ j₁ b₁ t₁ u₁ * groupedCoeff HC₀ j₁ b₁ t₁_c w₁ * (ψ v₂ : ℂ) := by ring
                _ = Ex ((j : ℝ) * ((zGrid N u₁ + zGrid N w₁ : ℕ) : ℝ) / (K_g : ℝ)) *
                      groupedCoeff HC₀ j₁ b₁ t₁ u₁ * groupedCoeff HC₀ j₁ b₁ t₁_c w₁ * (ψ v₂ : ℂ) := by
                      rw [hex_add]
            · have hna : ¬ (w₁ * v₂ = k ∧ u₁ * k = n) := fun h => hwv h.1
              rw [ite_eq_right hwv, mul_zero, ite_eq_right hna]
          · rw [ite_eq_right huk]
            symm
            apply sum_eq_zero; intro w₁ _
            apply sum_eq_zero; intro v₂ _
            have hna : ¬ (w₁ * v₂ = k ∧ u₁ * k = n) := fun h => huk h.2
            rw [ite_eq_right hna]
        rw [sum_congr rfl hexp_k, sum_comm]
        refine sum_congr rfl fun w₁ hw₁ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun v₂ hv₂ => ?_
        by_cases hmul_n : u₁ * (w₁ * v₂) = n
        · have hk_mem : w₁ * v₂ ∈ K_set := by
            have hk1 : 1 ≤ w₁ * v₂ := Nat.mul_pos (hI₂_bounds w₁ hw₁).1
              (by have := (mem_Ioc.mp hv₂).1; omega)
            have hk_hi : w₁ * v₂ ≤ N / M₁ := by
              rw [Nat.le_div_iff_mul_le hM₁_pos, mul_comm]
              exact (Nat.mul_le_mul_right (w₁ * v₂) (mem_Ico.mp hu₁).1).trans
                (hmul_n.le.trans (hnC.trans hCN))
            exact mem_Icc.mpr ⟨hk1, hk_hi⟩
          rw [sum_eq_single (w₁ * v₂)]
          · rw [ite_eq_left ⟨rfl, hmul_n⟩, ite_eq_left hmul_n]
          · intro k _ hne
            have hna : ¬ (w₁ * v₂ = k ∧ u₁ * k = n) := fun h => hne h.1.symm
            rw [ite_eq_right hna]
          · intro hnot; exact absurd hk_mem hnot
        · rw [ite_eq_right hmul_n]
          apply sum_eq_zero; intro k _
          have hna : ¬ (w₁ * v₂ = k ∧ u₁ * k = n) := by rintro ⟨rfl, hk⟩; exact hmul_n hk
          rw [ite_eq_right hna]
      dsimp only [mainCoeff]
      calc
        (∑ j ∈ range K_g, periodicDFT K_g wProf j *
            GoldbachBeaumontBilinear.bilinearCoefficient I₁ K_set (c_mode j) (b_mode j) n)
          = ∑ j ∈ range K_g, ∑ u₁ ∈ I₁, ∑ w₁ ∈ I₂, ∑ v₂ ∈ Ioc U X_v,
              if u₁ * (w₁ * v₂) = n then
                (periodicDFT K_g wProf j *
                  Ex ((j : ℝ) * ((zGrid N u₁ + zGrid N w₁ : ℕ) : ℝ) / (K_g : ℝ))) *
                  groupedCoeff HC₀ j₁ b₁ t₁ u₁ * groupedCoeff HC₀ j₁ b₁ t₁_c w₁ * (ψ v₂ : ℂ)
              else 0 := by
              refine sum_congr rfl fun j hj => ?_
              rw [hbil_3fold j hj, mul_sum]
              refine sum_congr rfl fun u₁ _ => ?_
              rw [mul_sum]
              refine sum_congr rfl fun w₁ _ => ?_
              rw [mul_sum]
              refine sum_congr rfl fun v₂ _ => ?_
              split_ifs <;> ring
        _ = ∑ u₁ ∈ I₁, ∑ w₁ ∈ I₂, ∑ v₂ ∈ Ioc U X_v, ∑ j ∈ range K_g,
              if u₁ * (w₁ * v₂) = n then
                (periodicDFT K_g wProf j *
                  Ex ((j : ℝ) * ((zGrid N u₁ + zGrid N w₁ : ℕ) : ℝ) / (K_g : ℝ))) *
                  groupedCoeff HC₀ j₁ b₁ t₁ u₁ * groupedCoeff HC₀ j₁ b₁ t₁_c w₁ * (ψ v₂ : ℂ)
              else 0 := by
              rw [sum_comm]
              refine sum_congr rfl fun u₁ _ => ?_
              rw [sum_comm]
              refine sum_congr rfl fun w₁ _ => ?_
              rw [sum_comm]
        _ = _ := by
              refine sum_congr rfl fun u₁ hu₁ => sum_congr rfl fun w₁ hw₁ => sum_congr rfl fun v₂ _ => ?_
              by_cases hmul_n : u₁ * (w₁ * v₂) = n
              · simp_rw [ite_eq_left hmul_n]
                have huw_le : u₁ * w₁ ≤ 64 * N :=
                  (Nat.mul_le_mul (hI₁_bounds u₁ hu₁).2 (hI₂_bounds w₁ hw₁).2).trans hpair_up
                have hs_in := (hgrid_pt u₁ w₁ (hI₁_bounds u₁ hu₁).1 (hI₂_bounds w₁ hw₁).1 huw_le).1
                have hinv := periodicDFT_inversion (by omega : 0 < K_g) wProf hs_in
                calc
                  (∑ j ∈ range K_g, (periodicDFT K_g wProf j *
                      Ex ((j : ℝ) * ((zGrid N u₁ + zGrid N w₁ : ℕ) : ℝ) / (K_g : ℝ))) *
                      groupedCoeff HC₀ j₁ b₁ t₁ u₁ * groupedCoeff HC₀ j₁ b₁ t₁_c w₁ * (ψ v₂ : ℂ))
                    = (∑ j ∈ range K_g, periodicDFT K_g wProf j *
                        Ex ((j : ℝ) * ((zGrid N u₁ + zGrid N w₁ : ℕ) : ℝ) / (K_g : ℝ))) *
                        (groupedCoeff HC₀ j₁ b₁ t₁ u₁ * groupedCoeff HC₀ j₁ b₁ t₁_c w₁ * (ψ v₂ : ℂ)) := by
                        rw [sum_mul]
                        exact sum_congr rfl fun j _ => by ring
                  _ = (wProf (zGrid N u₁ + zGrid N w₁) : ℂ) *
                        groupedCoeff HC₀ j₁ b₁ t₁ u₁ * groupedCoeff HC₀ j₁ b₁ t₁_c w₁ * (ψ v₂ : ℂ) := by
                        rw [hinv]; ring
              · simp_rw [ite_eq_right hmul_n, sum_const_zero]
    rw [hmain_3fold, ← sum_add_distrib]
    refine sum_congr rfl fun u₁ _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun w₁ _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v₂ _ => ?_
    by_cases hmul_n : u₁ * (w₁ * v₂) = n
    · rw [ite_eq_left hmul_n, ite_eq_left hmul_n, ite_eq_left hmul_n]
      dsimp only [wErr]; push_cast; ring
    · simp [hmul_n]
  -- 1. Bound `mainCoeff` cell `L²` integral via `bilinear_cell_log_saving` + `combination_energy`
  let g_bil : ℝ := (g : ℝ) ^ (2 / 5 : ℝ)
  have hg_bil_40 : g_bil ^ 40 = (g : ℝ) ^ 16 := by
    dsimp [g_bil]; rw [← Real.rpow_mul_natCast hgr_pos.le, show (2 / 5 : ℝ) * (40 : ℕ) = (16 : ℕ) by norm_num,
      Real.rpow_natCast]
  have hg_bil_50 : g_bil ^ 50 = (g : ℝ) ^ 20 := by
    dsimp [g_bil]; rw [← Real.rpow_mul_natCast hgr_pos.le, show (2 / 5 : ℝ) * (50 : ℕ) = (20 : ℕ) by norm_num,
      Real.rpow_natCast]
  have hg_bil_100 : g_bil ^ 100 = (g : ℝ) ^ 40 := by
    dsimp [g_bil]; rw [← Real.rpow_mul_natCast hgr_pos.le, show (2 / 5 : ℝ) * (100 : ℕ) = (40 : ℕ) by norm_num,
      Real.rpow_natCast]
  have hmode_cell : ∀ j ∈ range K_g,
      (∫ t in α..(α + 1 / (H : ℝ)),
        ‖GoldbachBeaumontHigh.prefixPoly C
          (GoldbachBeaumontBilinear.bilinearCoefficient I₁ K_set (c_mode j) (b_mode j)) t‖ ^ 2) ≤
      (N : ℝ) / (g : ℝ) ^ 16 := by
    intro j _
    let h_phys := H / 6
    have hh_pos : 0 < h_phys := by
      have hp : (0 : ℝ) < (h_phys : ℝ) := lt_of_lt_of_le (by positivity) hM_h_gap
      exact_mod_cast hp
    have hq_pos : 0 < r_rat.den := r_rat.pos
    have hqr_pos : (0 : ℝ) < r_rat.den := by exact_mod_cast hq_pos
    have hwidth : 6 * (h_phys : ℝ) * (1 / (H : ℝ)) ≤ 1 := by
      rw [mul_one_div, div_le_one hHr_pos]
      have h6 : 6 * h_phys ≤ H := by
        dsimp [h_phys]; rw [mul_comm]; exact Nat.div_mul_le_self H 6
      exact_mod_cast h6
    have happ_sq : |α - (r_rat.num : ℝ) / (r_rat.den : ℝ)| ≤ 1 / (r_rat.den : ℝ) ^ 2 := by
      rw [← Rat.cast_def]
      refine happrox.trans ?_
      rw [sq]
      exact one_div_le_one_div_of_le (mul_pos hqr_pos hqr_pos)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hqR) hqr_pos.le)
    have hup_le_65M₁ : (upperNat b₁ t₁ : ℝ) ≤ 65 * (M₁ : ℝ) := by
      have he := row_endpoint b₁ t₁
      have hlen := row_width_le hj₁ b₁ t₁ ht₁
      have hnat : upperNat b₁ t₁ ≤ 65 * M₁ := by dsimp [M₁]; omega
      exact_mod_cast hnat
    have hg_bil_M₁ : g_bil ^ 100 ≤ (M₁ : ℝ) := by
      rw [hg_bil_100]
      have h65_g10 : (65 : ℝ) ≤ (g : ℝ) ^ 10 :=
        (show (65 : ℝ) ≤ g by exact_mod_cast ((by norm_num : 65 ≤ 1000000).trans hg)).trans
          (le_self_pow₀ hgr_ge1 (by decide : 10 ≠ 0))
      have hmul65 : 65 * (g : ℝ) ^ 40 ≤ 65 * (M₁ : ℝ) := by
        calc
          65 * (g : ℝ) ^ 40 ≤ (g : ℝ) ^ 10 * (g : ℝ) ^ 40 :=
            mul_le_mul_of_nonneg_right h65_g10 (by positivity)
          _ = (g : ℝ) ^ 50 := by ring
          _ ≤ (upperNat b₁ t₁ : ℝ) := ht₁_lo
          _ ≤ 65 * (M₁ : ℝ) := hup_le_65M₁
      linarith only [hmul65]
    have hg_bil_q : g_bil ^ 100 ≤ (r_rat.den : ℝ) := by
      rw [hg_bil_100]
      exact (pow_le_pow_right₀ hgr_ge1 (by norm_num : 40 ≤ 1000)).trans (by exact_mod_cast hQq.le)
    have hJ₁_64 : (J₁ : ℝ) ≤ 64 * (M₁ : ℝ) := by exact_mod_cast row_width_le hj₁ b₁ t₁ ht₁
    have hM₁_h : (M₁ : ℝ) * g_bil ^ 100 ≤ (h_phys : ℝ) := by
      rw [hg_bil_100]
      have hM_up : (M₁ : ℝ) ≤ (upperNat b₁ t₁ : ℝ) := by exact_mod_cast lowerNat_le_upperNat b₁ t₁
      exact (mul_le_mul_of_nonneg_right (hM_up.trans ht₁_hi) (by positivity)).trans hM_h_gap
    have hq_h : (r_rat.den : ℝ) * g_bil ^ 100 ≤ (h_phys : ℝ) := by
      rw [hg_bil_100]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hqR) (by positivity)).trans hq_h_gap
    have hlog2q : 1 + Real.log (2 * (r_rat.den : ℝ)) ≤ g_bil := by
      have hq_N : (r_rat.den : ℝ) ≤ (N : ℝ) :=
        (by exact_mod_cast (hqR.trans hRg_le_H) : (r_rat.den : ℝ) ≤ H).trans hH_hi
      have hl : Real.log (2 * (r_rat.den : ℝ)) ≤ Real.log (2 * (N : ℝ)) :=
        Real.log_le_log (by positivity) (by linarith only [hq_N])
      linarith only [hl, hlog2q_bil]
    let L64 : ℝ := 1 + Real.log (64 * (N : ℝ))
    have hL64_ge1 : 1 ≤ L64 := by
      dsimp [L64]
      have h64 : (1 : ℝ) ≤ 64 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 64 * N)
      linarith only [Real.log_nonneg h64]
    have hL64_pos : 0 < L64 := zero_lt_one.trans_le hL64_ge1
    -- Row `L²` bound on `c_mode j`
    have hc_sum : (∑ m ∈ I₁, ‖c_mode j m‖ ^ 2) ≤ 65 * (M₁ : ℝ) * L64 ^ 38 := by
      have hnorm_eq : ∀ m, ‖c_mode j m‖ = ‖groupedCoeff HC₀ j₁ b₁ t₁ m‖ := fun m => by
        dsimp [c_mode]; rw [norm_mul, norm_Ex, mul_one]
      simp_rw [hnorm_eq]
      have hsub_I₁ : I₁ ⊆ Icc 1 (upperNat b₁ t₁) := fun m hm =>
        mem_Icc.mpr (hI₁_bounds m hm)
      have hup_pos : 1 ≤ upperNat b₁ t₁ := (lowerNat_pos b₁ t₁).trans_le (lowerNat_le_upperNat b₁ t₁)
      have hup_64N : upperNat b₁ t₁ ≤ 64 * N :=
        (Nat.le_mul_of_pos_right _ ((lowerNat_pos b₁ t₁_c).trans_le (lowerNat_le_upperNat b₁ t₁_c))).trans hpair_up
      have hlog_up : 1 + Real.log (upperNat b₁ t₁ : ℝ) ≤ L64 := by
        dsimp [L64]
        have hl := Real.log_le_log
          (by exact_mod_cast (Nat.pos_of_ne_zero (by omega : upperNat b₁ t₁ ≠ 0)) : (0 : ℝ) < upperNat b₁ t₁)
          (by exact_mod_cast hup_64N : (upperNat b₁ t₁ : ℝ) ≤ 64 * (N : ℝ))
        linarith only [hl]
      calc
        (∑ m ∈ I₁, ‖groupedCoeff HC₀ j₁ b₁ t₁ m‖ ^ 2)
          ≤ ∑ m ∈ Icc 1 (upperNat b₁ t₁), ‖groupedCoeff HC₀ j₁ b₁ t₁ m‖ ^ 2 :=
            sum_le_sum_of_subset_of_nonneg hsub_I₁ (fun _ _ _ => sq_nonneg _)
        _ ≤ (upperNat b₁ t₁ : ℝ) * (1 + Real.log (upperNat b₁ t₁ : ℝ)) ^ 38 := by
            simpa only [groupedCoeff] using subproduct_energy_log38 (H := HC₀) hj₁ b₁ t₁ ht₁ hup_pos
        _ ≤ (65 * (M₁ : ℝ)) * L64 ^ 38 :=
            mul_le_mul hup_le_65M₁
              (pow_le_pow_left₀ (by linarith only [Real.log_nonneg (by exact_mod_cast hup_pos : (1 : ℝ) ≤ upperNat b₁ t₁)]) hlog_up 38)
              (by positivity) (by positivity)
    -- Divisor `L²` bound on `b_mode j`
    have hb_sum : (∑ k ∈ K_set, ‖b_mode j k‖ ^ 2) ≤ ((N : ℝ) / (M₁ : ℝ)) * L64 ^ 148 := by
      by_cases hNM0 : N / M₁ = 0
      · have hK_emp : K_set = ∅ := by dsimp [K_set]; rw [hNM0]; simp
        rw [hK_emp, sum_empty]; positivity
      have hNM1 : 1 ≤ N / M₁ := Nat.pos_of_ne_zero hNM0
      let m_div := t₁_c.card + 6
      have ht₁_c_card : t₁_c.card ≤ 6 := by
        refine (card_le_card ht₁_c_sub).trans ?_
        rw [card_attach, slots, card_range]; omega
      have hm_sq : m_div * m_div ≤ 144 :=
        Nat.mul_le_mul (Nat.add_le_add_right ht₁_c_card 6) (Nat.add_le_add_right ht₁_c_card 6)
      have hpt_b : ∀ k ∈ Icc 1 (N / M₁),
          ‖b_mode j k / ((L64 ^ 2 : ℝ) : ℂ)‖ ≤
            ((ArithmeticFunction.zeta ^ m_div) k : ℝ) * (Real.log (k : ℝ)) ^ (0 : ℝ) := by
        intro k hk
        rw [Real.rpow_zero, mul_one, norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (pow_pos hL64_pos 2), div_le_iff₀ (pow_pos hL64_pos 2)]
        have hk_ne0 : k ≠ 0 := by have := (mem_Icc.mp hk).1; omega
        have hb_eq : b_mode j k =
            ∑ wv ∈ (I₂ ×ˢ Ioc U X_v).filter (fun wv => wv.1 * wv.2 = k),
              groupedCoeff HC₀ j₁ b₁ t₁_c wv.1 *
                Ex ((j : ℝ) * (zGrid N wv.1 : ℝ) / (K_g : ℝ)) * (ψ wv.2 : ℂ) := by
          dsimp [b_mode]; rw [← sum_product', ← sum_filter]
        rw [hb_eq]
        have hsub_ant : (I₂ ×ˢ Ioc U X_v).filter (fun wv => wv.1 * wv.2 = k) ⊆
            k.divisorsAntidiagonal := fun wv hwv =>
          Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp hwv).2, hk_ne0⟩
        calc
          ‖∑ wv ∈ (I₂ ×ˢ Ioc U X_v).filter (fun wv => wv.1 * wv.2 = k),
              groupedCoeff HC₀ j₁ b₁ t₁_c wv.1 *
                Ex ((j : ℝ) * (zGrid N wv.1 : ℝ) / (K_g : ℝ)) * (ψ wv.2 : ℂ)‖
            ≤ ∑ wv ∈ (I₂ ×ˢ Ioc U X_v).filter (fun wv => wv.1 * wv.2 = k),
                ‖groupedCoeff HC₀ j₁ b₁ t₁_c wv.1 *
                  Ex ((j : ℝ) * (zGrid N wv.1 : ℝ) / (K_g : ℝ)) * (ψ wv.2 : ℂ)‖ := norm_sum_le _ _
          _ ≤ ∑ wv ∈ (I₂ ×ˢ Ioc U X_v).filter (fun wv => wv.1 * wv.2 = k),
                (((ArithmeticFunction.zeta ^ t₁_c.card) wv.1 : ℝ) * L64) *
                  (((ArithmeticFunction.zeta ^ 6) wv.2 : ℝ) * L64) := by
                refine sum_le_sum fun wv hwv => ?_
                obtain ⟨hmem_p, _⟩ := mem_filter.mp hwv
                obtain ⟨hw₁_mem, hv₂_mem⟩ := mem_product.mp hmem_p
                rw [norm_mul, norm_mul, norm_Ex, mul_one, Complex.norm_real, Real.norm_eq_abs]
                have hw₁_1 : 1 ≤ wv.1 := (hI₂_bounds wv.1 hw₁_mem).1
                have hw₁_64N : wv.1 ≤ 64 * N :=
                  (hI₂_bounds wv.1 hw₁_mem).2.trans
                    ((Nat.le_mul_of_pos_left _ ((lowerNat_pos b₁ t₁).trans_le (lowerNat_le_upperNat b₁ t₁))).trans hpair_up)
                have hgc := subproduct_coeff_bound (H := HC₀) b₁ t₁_c wv.1
                have hdeg := subproduct_log_degree t₁_c ht₁_c_sub
                have hlog_w₁ : (Real.log (wv.1 : ℝ)) ^ (∑ i ∈ t₁_c, logDegree i.1) ≤ L64 := by
                  have hl0 : 0 ≤ Real.log (wv.1 : ℝ) := Real.log_nonneg (by exact_mod_cast hw₁_1)
                  have hl_le : Real.log (wv.1 : ℝ) ≤ Real.log (64 * (N : ℝ)) :=
                    Real.log_le_log (by exact_mod_cast hw₁_1) (by exact_mod_cast hw₁_64N)
                  calc
                    (Real.log (wv.1 : ℝ)) ^ (∑ i ∈ t₁_c, logDegree i.1)
                      ≤ L64 ^ (∑ i ∈ t₁_c, logDegree i.1) :=
                        pow_le_pow_left₀ hl0 (by dsimp [L64]; linarith only [hl_le]) _
                    _ ≤ L64 ^ 1 := pow_le_pow_right₀ hL64_ge1 hdeg
                    _ = L64 := pow_one L64
                have hw_bnd : ‖groupedCoeff HC₀ j₁ b₁ t₁_c wv.1‖ ≤
                    ((ArithmeticFunction.zeta ^ t₁_c.card) wv.1 : ℝ) * L64 :=
                  hgc.trans (mul_le_mul_of_nonneg_left hlog_w₁ (Nat.cast_nonneg _))
                have hv₂_in : wv.2 ∈ Icc 1 X_v :=
                  mem_Icc.mpr ⟨by have := (mem_Ioc.mp hv₂_mem).1; omega, (mem_Ioc.mp hv₂_mem).2⟩
                exact mul_le_mul hw_bnd (hψ_bound wv.2 hv₂_in) (abs_nonneg _) (by positivity)
          _ = ∑ wv ∈ (I₂ ×ˢ Ioc U X_v).filter (fun wv => wv.1 * wv.2 = k),
                (((ArithmeticFunction.zeta ^ t₁_c.card) wv.1 : ℝ) *
                  ((ArithmeticFunction.zeta ^ 6) wv.2 : ℝ)) * L64 ^ 2 :=
                sum_congr rfl fun _ _ => by ring
          _ ≤ ∑ wv ∈ k.divisorsAntidiagonal,
                (((ArithmeticFunction.zeta ^ t₁_c.card) wv.1 : ℝ) *
                  ((ArithmeticFunction.zeta ^ 6) wv.2 : ℝ)) * L64 ^ 2 :=
                sum_le_sum_of_subset_of_nonneg hsub_ant (fun _ _ _ => by positivity)
          _ = ((ArithmeticFunction.zeta ^ m_div) k : ℝ) * L64 ^ 2 := by
                rw [← sum_mul]
                congr 1
                dsimp [m_div]
                rw [pow_add ArithmeticFunction.zeta, ArithmeticFunction.mul_apply, Nat.cast_sum]
                exact sum_congr rfl fun _ _ => (Nat.cast_mul ..).symm
      have hdiv := GoldbachBeaumontDivisor.divisor_energy (N / M₁) m_div 0 le_rfl
        (fun k => b_mode j k / ((L64 ^ 2 : ℝ) : ℂ)) hpt_b
      rw [Real.rpow_zero, one_pow, one_mul] at hdiv
      have hnorm_scale : (∑ k ∈ K_set, ‖b_mode j k‖ ^ 2) =
          L64 ^ 4 * ∑ k ∈ K_set, ‖b_mode j k / ((L64 ^ 2 : ℝ) : ℂ)‖ ^ 2 := by
        rw [mul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hL64_pos 2), div_pow]
        have hne4 : (L64 ^ 2) ^ 2 ≠ 0 := by positivity
        field_simp [hne4]
      have hNM_le : ((N / M₁ : ℕ) : ℝ) ≤ (N : ℝ) / (M₁ : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hM₁_pos)]
        exact_mod_cast Nat.div_mul_le_self N M₁
      have hlog_NM : 1 + Real.log ((N / M₁ : ℕ) : ℝ) ≤ L64 := by
        dsimp [L64]
        have hle_64 : ((N / M₁ : ℕ) : ℝ) ≤ 64 * (N : ℝ) := by
          have h1 : ((N / M₁ : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.div_le_self N M₁)
          linarith only [h1, hN_pos]
        linarith only [Real.log_le_log (by exact_mod_cast hNM1) hle_64]
      rw [hnorm_scale]
      calc
        L64 ^ 4 * (∑ k ∈ K_set, ‖b_mode j k / ((L64 ^ 2 : ℝ) : ℂ)‖ ^ 2)
          ≤ L64 ^ 4 * (((N / M₁ : ℕ) : ℝ) * (1 + Real.log ((N / M₁ : ℕ) : ℝ)) ^ (m_div * m_div)) :=
            mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ ≤ L64 ^ 4 * (((N : ℝ) / (M₁ : ℝ)) * L64 ^ 144) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply mul_le_mul hNM_le _ (by positivity) (by positivity)
            exact (pow_le_pow_left₀
              (by linarith only [Real.log_nonneg (by exact_mod_cast hNM1 : (1 : ℝ) ≤ (N / M₁ : ℕ))])
              hlog_NM (m_div * m_div)).trans (pow_le_pow_right₀ hL64_ge1 hm_sq)
        _ = ((N : ℝ) / (M₁ : ℝ)) * L64 ^ 148 := by ring
    have hcoeff_j :
        (∑ m ∈ I₁, ‖c_mode j m‖ ^ 2) * (∑ k ∈ K_set, ‖b_mode j k‖ ^ 2) ≤ (N : ℝ) * g_bil ^ 50 := by
      have hM₁_ne : (M₁ : ℝ) ≠ 0 := by positivity
      calc
        (∑ m ∈ I₁, ‖c_mode j m‖ ^ 2) * (∑ k ∈ K_set, ‖b_mode j k‖ ^ 2)
          ≤ (65 * (M₁ : ℝ) * L64 ^ 38) * (((N : ℝ) / (M₁ : ℝ)) * L64 ^ 148) :=
            mul_le_mul hc_sum hb_sum (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = (N : ℝ) * (65 * L64 ^ 186) := by field_simp [hM₁_ne]
        _ ≤ (N : ℝ) * (g : ℝ) ^ 20 := mul_le_mul_of_nonneg_left hlog64_pow hN_pos.le
        _ = (N : ℝ) * g_bil ^ 50 := by rw [hg_bil_50]
    have hbil := GoldbachBeaumontHigh.bilinear_cell_log_saving
      K_set (c_mode j) (b_mode j) C M₁ J₁ h_phys r_rat.den α (1 / (H : ℝ)) g_bil (N : ℝ)
      hM₁_pos hh_pos hq_pos (by positivity) hwidth r_rat.num (Rat.isCoprime_num_den r_rat) happ_sq
      hg_bil16 hN_pos.le hg_bil_M₁ hg_bil_q hJ₁_64 hM₁_h hq_h hlog2q hcoeff_j
    rwa [hg_bil_40] at hbil
  -- Combine over `j ∈ range K_g` via `combination_energy`
  have hmain_cell :
      (∫ t in α..(α + 1 / (H : ℝ)), ‖GoldbachBeaumontHigh.prefixPoly C mainCoeff t‖ ^ 2) ≤
      72900 * (N : ℝ) / (g : ℝ) ^ 16 := by
    have hid_main : ∀ t : ℝ, GoldbachBeaumontHigh.prefixPoly C mainCoeff t =
        ∑ j ∈ range K_g, periodicDFT K_g wProf j *
          GoldbachBeaumontHigh.prefixPoly C
            (GoldbachBeaumontBilinear.bilinearCoefficient I₁ K_set (c_mode j) (b_mode j)) t := by
      intro t
      unfold GoldbachBeaumontHigh.prefixPoly
      calc
        (∑ n ∈ range (C + 1), mainCoeff n * GoldbachBeaumontBilinear.E (t * (n : ℝ)))
          = ∑ n ∈ range (C + 1), ∑ j ∈ range K_g,
              periodicDFT K_g wProf j *
                (GoldbachBeaumontBilinear.bilinearCoefficient I₁ K_set (c_mode j) (b_mode j) n *
                  GoldbachBeaumontBilinear.E (t * (n : ℝ))) := by
              refine sum_congr rfl fun n _ => ?_
              dsimp only [mainCoeff]; rw [sum_mul]
              exact sum_congr rfl fun j _ => mul_assoc _ _ _
        _ = _ := by
              rw [sum_comm]
              exact sum_congr rfl fun j _ => (mul_sum ..).symm
    have hcomb := combination_energy (range K_g) (periodicDFT K_g wProf)
      (fun j t => GoldbachBeaumontHigh.prefixPoly C
        (GoldbachBeaumontBilinear.bilinearCoefficient I₁ K_set (c_mode j) (b_mode j)) t)
      α (α + 1 / (H : ℝ)) ((N : ℝ) / (g : ℝ) ^ 16) huv
      (fun j _ => GoldbachBeaumontHigh.prefixPoly_cont C _) hmode_cell
    rw [intervalIntegral.integral_congr (fun t _ => by rw [hid_main t])]
    refine hcomb.trans ?_
    have hsq_l1 : (∑ j ∈ range K_g, ‖periodicDFT K_g wProf j‖) ^ 2 ≤ 72900 :=
      (pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) hdft_l1 2).trans_eq (by norm_num)
    calc
      (∑ j ∈ range K_g, ‖periodicDFT K_g wProf j‖) ^ 2 * ((N : ℝ) / (g : ℝ) ^ 16)
        ≤ 72900 * ((N : ℝ) / (g : ℝ) ^ 16) :=
          mul_le_mul_of_nonneg_right hsq_l1 (by positivity)
      _ = 72900 * (N : ℝ) / (g : ℝ) ^ 16 := by ring
  -- 2. Bound `errCoeff` cell `L²` integral uniformly by `≤ 1`
  have herr_cell :
      (∫ t in α..(α + 1 / (H : ℝ)), ‖GoldbachBeaumontHigh.prefixPoly C errCoeff t‖ ^ 2) ≤ 1 := by
    let L64 : ℝ := 1 + Real.log (64 * (N : ℝ))
    have h64_N : (64 : ℝ) ≤ N := by exact_mod_cast hN
    have h1_N : (1 : ℝ) ≤ N := by linarith only [h64_N]
    have hL64_ge1 : 1 ≤ L64 := by
      dsimp [L64]; linarith only [Real.log_nonneg (show (1 : ℝ) ≤ 64 * (N : ℝ) by linarith only [h64_N])]
    have hL64_N2 : L64 ≤ (N : ℝ) ^ 2 := by
      have hl : L64 ≤ 64 * (N : ℝ) := by
        dsimp [L64]; linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 64 * (N : ℝ) by positivity)]
      exact hl.trans (by nlinarith only [h64_N])
    have h64N_N2 : (64 * (N : ℝ)) ≤ (N : ℝ) ^ 2 := by nlinarith only [h64_N]
    have hpt_err_term : ∀ u₁ ∈ I₁, ∀ w₁ ∈ I₂, ∀ v₂ ∈ Ioc U X_v,
        ‖(wErr u₁ w₁ : ℂ) * groupedCoeff HC₀ j₁ b₁ t₁ u₁ *
          groupedCoeff HC₀ j₁ b₁ t₁_c w₁ * (ψ v₂ : ℂ)‖ ≤ 1 / (N : ℝ) ^ 14 := by
      intro u₁ hu₁ w₁ hw₁ v₂ hv₂
      have hu₁_1 := (hI₁_bounds u₁ hu₁).1
      have hw₁_1 := (hI₂_bounds w₁ hw₁).1
      have hu₁_64N : u₁ ≤ 64 * N :=
        (hI₁_bounds u₁ hu₁).2.trans
          ((Nat.le_mul_of_pos_right _ ((lowerNat_pos b₁ t₁_c).trans_le (lowerNat_le_upperNat b₁ t₁_c))).trans hpair_up)
      have hw₁_64N : w₁ ≤ 64 * N :=
        (hI₂_bounds w₁ hw₁).2.trans
          ((Nat.le_mul_of_pos_left _ ((lowerNat_pos b₁ t₁).trans_le (lowerNat_le_upperNat b₁ t₁))).trans hpair_up)
      have huw_64N : u₁ * w₁ ≤ 64 * N :=
        (Nat.mul_le_mul (hI₁_bounds u₁ hu₁).2 (hI₂_bounds w₁ hw₁).2).trans hpair_up
      have hw_err_le := (hgrid_pt u₁ w₁ hu₁_1 hw₁_1 huw_64N).2
      have hgc_bound : ∀ (t : Finset {i // i ∈ slots j₁}) (ht : t ⊆ (slots j₁).attach)
          (m : ℕ), 1 ≤ m → m ≤ 64 * N →
          ‖groupedCoeff HC₀ j₁ b₁ t m‖ ≤ (N : ℝ) ^ 14 := by
        intro t ht m hm1 hm64
        have hcard6 : t.card ≤ 6 := by
          refine (card_le_card ht).trans ?_; rw [card_attach, slots, card_range]; omega
        have hdeg1 := subproduct_log_degree t ht
        have hlog_m : (Real.log (m : ℝ)) ^ (∑ i ∈ t, logDegree i.1) ≤ L64 := by
          have hl0 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
          have hl_le : Real.log (m : ℝ) ≤ Real.log (64 * (N : ℝ)) :=
            Real.log_le_log (by exact_mod_cast hm1) (by exact_mod_cast hm64)
          calc
            (Real.log (m : ℝ)) ^ (∑ i ∈ t, logDegree i.1)
              ≤ L64 ^ (∑ i ∈ t, logDegree i.1) :=
                pow_le_pow_left₀ hl0 (by dsimp [L64]; linarith only [hl_le]) _
            _ ≤ L64 ^ 1 := pow_le_pow_right₀ hL64_ge1 hdeg1
            _ = L64 := pow_one L64
        have hzeta_m : ((ArithmeticFunction.zeta ^ t.card) m : ℝ) ≤ (N : ℝ) ^ 12 := by
          have hz1 : (ArithmeticFunction.zeta ^ t.card) m ≤ (64 * N) ^ 6 :=
            (zeta_pow_le_pow_self t.card hm1).trans
              ((Nat.pow_le_pow_left hm64 t.card).trans
                (Nat.pow_le_pow_right (by omega : 0 < 64 * N) hcard6))
          calc
            ((ArithmeticFunction.zeta ^ t.card) m : ℝ)
              ≤ (64 * (N : ℝ)) ^ 6 := by exact_mod_cast hz1
            _ ≤ ((N : ℝ) ^ 2) ^ 6 := pow_le_pow_left₀ (by positivity) h64N_N2 6
            _ = (N : ℝ) ^ 12 := by ring
        calc
          ‖groupedCoeff HC₀ j₁ b₁ t m‖
            ≤ ((ArithmeticFunction.zeta ^ t.card) m : ℝ) * L64 :=
              (subproduct_coeff_bound (H := HC₀) b₁ t m).trans
                (mul_le_mul_of_nonneg_left hlog_m (Nat.cast_nonneg _))
          _ ≤ (N : ℝ) ^ 12 * (N : ℝ) ^ 2 := mul_le_mul hzeta_m hL64_N2 (by positivity) (by positivity)
          _ = (N : ℝ) ^ 14 := by ring
      have hψ_N8 : |ψ v₂| ≤ (N : ℝ) ^ 8 := by
        have hv₂_in : v₂ ∈ Icc 1 X_v :=
          mem_Icc.mpr ⟨by have := (mem_Ioc.mp hv₂).1; omega, (mem_Ioc.mp hv₂).2⟩
        have hv₂_N : v₂ ≤ N := (mem_Ioc.mp hv₂).2.trans (Nat.div_le_self N U)
        have hz6 : ((ArithmeticFunction.zeta ^ 6) v₂ : ℝ) ≤ (N : ℝ) ^ 6 := by
          exact_mod_cast ((zeta_pow_le_pow_self 6 (mem_Icc.mp hv₂_in).1).trans
            (Nat.pow_le_pow_left hv₂_N 6))
        calc
          |ψ v₂| ≤ ((ArithmeticFunction.zeta ^ 6) v₂ : ℝ) * L64 := hψ_bound v₂ hv₂_in
          _ ≤ (N : ℝ) ^ 6 * (N : ℝ) ^ 2 := mul_le_mul hz6 hL64_N2 (by positivity) (by positivity)
          _ = (N : ℝ) ^ 8 := by ring
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_real, Real.norm_eq_abs]
      calc
        |wErr u₁ w₁| * ‖groupedCoeff HC₀ j₁ b₁ t₁ u₁‖ *
            ‖groupedCoeff HC₀ j₁ b₁ t₁_c w₁‖ * |ψ v₂|
          ≤ (1 / (N : ℝ) ^ 50) * (N : ℝ) ^ 14 * (N : ℝ) ^ 14 * (N : ℝ) ^ 8 := by
            apply mul_le_mul _ hψ_N8 (abs_nonneg _) (by positivity)
            apply mul_le_mul _ (hgc_bound t₁_c ht₁_c_sub w₁ hw₁_1 hw₁_64N) (norm_nonneg _) (by positivity)
            exact mul_le_mul hw_err_le (hgc_bound t₁ ht₁ u₁ hu₁_1 hu₁_64N) (norm_nonneg _) (by positivity)
        _ = 1 / (N : ℝ) ^ 14 := by field_simp [hN_pos.ne']
    have herr_n_le : ∀ n ≤ C, ‖errCoeff n‖ ≤ 1 / (N : ℝ) ^ 8 := by
      intro n _
      dsimp only [errCoeff]
      split_ifs with hn0
      · rw [norm_zero]; positivity
      have hcard_I₁ : (I₁.card : ℝ) ≤ (N : ℝ) ^ 2 := by
        have hup1 : upperNat b₁ t₁ ≤ 64 * N :=
          (Nat.le_mul_of_pos_right _ ((lowerNat_pos b₁ t₁_c).trans_le (lowerNat_le_upperNat b₁ t₁_c))).trans hpair_up
        have hc : I₁.card ≤ 64 * N := by
          dsimp [I₁, M₁, J₁]; rw [row_endpoint, Nat.card_Ico]
          have := lowerNat_pos b₁ t₁; omega
        exact (by exact_mod_cast hc : (I₁.card : ℝ) ≤ 64 * (N : ℝ)).trans h64N_N2
      have hcard_I₂ : (I₂.card : ℝ) ≤ (N : ℝ) ^ 2 := by
        have hup2 : upperNat b₁ t₁_c ≤ 64 * N :=
          (Nat.le_mul_of_pos_left _ ((lowerNat_pos b₁ t₁).trans_le (lowerNat_le_upperNat b₁ t₁))).trans hpair_up
        have hc : I₂.card ≤ 64 * N := by
          dsimp [I₂, M₂, J₂]; rw [row_endpoint, Nat.card_Ico]
          have := lowerNat_pos b₁ t₁_c; omega
        exact (by exact_mod_cast hc : (I₂.card : ℝ) ≤ 64 * (N : ℝ)).trans h64N_N2
      have hcard_v₂ : ((Ioc U X_v).card : ℝ) ≤ (N : ℝ) := by
        rw [Nat.card_Ioc]
        exact_mod_cast ((Nat.sub_le X_v U).trans (Nat.div_le_self N U))
      calc
        ‖∑ u₁ ∈ I₁, ∑ w₁ ∈ I₂, ∑ v₂ ∈ Ioc U X_v,
            if u₁ * (w₁ * v₂) = n then
              (wErr u₁ w₁ : ℂ) * groupedCoeff HC₀ j₁ b₁ t₁ u₁ *
                groupedCoeff HC₀ j₁ b₁ t₁_c w₁ * (ψ v₂ : ℂ)
            else 0‖
          ≤ ∑ u₁ ∈ I₁, ∑ w₁ ∈ I₂, ∑ v₂ ∈ Ioc U X_v, (1 / (N : ℝ) ^ 14) := by
            refine (norm_sum_le ..).trans (sum_le_sum fun u₁ hu₁ => ?_)
            refine (norm_sum_le ..).trans (sum_le_sum fun w₁ hw₁ => ?_)
            refine (norm_sum_le ..).trans (sum_le_sum fun v₂ hv₂ => ?_)
            split_ifs
            · exact hpt_err_term u₁ hu₁ w₁ hw₁ v₂ hv₂
            · rw [norm_zero]; positivity
        _ = (I₁.card : ℝ) * (I₂.card : ℝ) * ((Ioc U X_v).card : ℝ) * (1 / (N : ℝ) ^ 14) := by
            simp [sum_const, nsmul_eq_mul]; ring
        _ ≤ (N : ℝ) ^ 2 * (N : ℝ) ^ 2 * (N : ℝ) * (1 / (N : ℝ) ^ 14) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul (mul_le_mul hcard_I₁ hcard_I₂ (Nat.cast_nonneg _) (by positivity))
              hcard_v₂ (Nat.cast_nonneg _) (by positivity)
        _ = 1 / (N : ℝ) ^ 9 := by field_simp [hN_pos.ne']
        _ ≤ 1 / (N : ℝ) ^ 8 :=
            one_div_le_one_div_of_le (by positivity)
              (pow_le_pow_right₀ h1_N (by norm_num : 8 ≤ 9))
    have hpref_err_le1 : ∀ t : ℝ, ‖GoldbachBeaumontHigh.prefixPoly C errCoeff t‖ ≤ 1 := by
      intro t
      unfold GoldbachBeaumontHigh.prefixPoly
      have h0 : errCoeff 0 = 0 := by simp [errCoeff]
      rw [Nat.range_succ_eq_Icc_zero, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le C), h0,
        zero_mul, zero_add]
      calc
        ‖∑ n ∈ Ioc 0 C, errCoeff n * GoldbachBeaumontBilinear.E (t * (n : ℝ))‖
          ≤ ∑ _n ∈ Ioc 0 C, (1 / (N : ℝ) ^ 8) := by
            refine (norm_sum_le ..).trans (sum_le_sum fun n hn => ?_)
            rw [E_eq_Ex_bal, norm_mul, norm_Ex, mul_one]
            exact herr_n_le n (mem_Ioc.mp hn).2
        _ = (C : ℝ) * (1 / (N : ℝ) ^ 8) := by simp [sum_const, Nat.card_Ioc, nsmul_eq_mul]
        _ ≤ (N : ℝ) * (1 / (N : ℝ) ^ 8) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hCN) (by positivity)
        _ = 1 / (N : ℝ) ^ 7 := by field_simp [hN_pos.ne']
        _ ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ h1_N) (by positivity)
    have hc_err : Continuous (fun t => ‖GoldbachBeaumontHigh.prefixPoly C errCoeff t‖ ^ 2) :=
      ((GoldbachBeaumontHigh.prefixPoly_cont C errCoeff).norm).pow 2
    calc
      (∫ t in α..(α + 1 / (H : ℝ)), ‖GoldbachBeaumontHigh.prefixPoly C errCoeff t‖ ^ 2)
        ≤ ∫ _t in α..(α + 1 / (H : ℝ)), (1 : ℝ) :=
          intervalIntegral.integral_mono_on huv
            (hc_err.intervalIntegrable (μ := volume) _ _)
            intervalIntegrable_const
            (fun t _ => (pow_le_pow_left₀ (norm_nonneg _) (hpref_err_le1 t) 2).trans_eq (one_pow 2))
      _ = 1 / (H : ℝ) := by simp [intervalIntegral.integral_const]
      _ ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ H)) hHr_pos.le
  -- 3. Combine `mainCoeff` and `errCoeff` into `N / g^14`
  have hpt_sum : ∀ t : ℝ,
      ‖GoldbachBeaumontHigh.prefixPoly C
        (fun n => (convReal (tailBox U X_v HC₀ j₁ b₁) ψ n : ℂ)) t‖ ^ 2 ≤
      2 * ‖GoldbachBeaumontHigh.prefixPoly C mainCoeff t‖ ^ 2 +
      2 * ‖GoldbachBeaumontHigh.prefixPoly C errCoeff t‖ ^ 2 := by
    intro t
    have hadd_t : GoldbachBeaumontHigh.prefixPoly C
        (fun n => (convReal (tailBox U X_v HC₀ j₁ b₁) ψ n : ℂ)) t =
        GoldbachBeaumontHigh.prefixPoly C mainCoeff t +
        GoldbachBeaumontHigh.prefixPoly C errCoeff t := by
      unfold GoldbachBeaumontHigh.prefixPoly
      rw [← sum_add_distrib]
      refine sum_congr rfl fun n hn => ?_
      dsimp only
      rw [hsplit_coeff n (Nat.le_of_lt_succ (mem_range.mp hn)), add_mul]
    rw [hadd_t]
    have h1 := norm_add_le (GoldbachBeaumontHigh.prefixPoly C mainCoeff t)
      (GoldbachBeaumontHigh.prefixPoly C errCoeff t)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hsq0 := sq_nonneg (‖GoldbachBeaumontHigh.prefixPoly C mainCoeff t‖ -
      ‖GoldbachBeaumontHigh.prefixPoly C errCoeff t‖)
    have hid : (‖GoldbachBeaumontHigh.prefixPoly C mainCoeff t‖ +
        ‖GoldbachBeaumontHigh.prefixPoly C errCoeff t‖) ^ 2 +
        (‖GoldbachBeaumontHigh.prefixPoly C mainCoeff t‖ -
        ‖GoldbachBeaumontHigh.prefixPoly C errCoeff t‖) ^ 2 =
        2 * ‖GoldbachBeaumontHigh.prefixPoly C mainCoeff t‖ ^ 2 +
        2 * ‖GoldbachBeaumontHigh.prefixPoly C errCoeff t‖ ^ 2 := by ring
    linarith only [h2, hsq0, hid]
  have hc_tot : Continuous (fun t =>
      ‖GoldbachBeaumontHigh.prefixPoly C
        (fun n => (convReal (tailBox U X_v HC₀ j₁ b₁) ψ n : ℂ)) t‖ ^ 2) :=
    ((GoldbachBeaumontHigh.prefixPoly_cont C _).norm).pow 2
  have hc_2m : Continuous (fun t => 2 * ‖GoldbachBeaumontHigh.prefixPoly C mainCoeff t‖ ^ 2) :=
    continuous_const.mul (((GoldbachBeaumontHigh.prefixPoly_cont C mainCoeff).norm).pow 2)
  have hc_2e : Continuous (fun t => 2 * ‖GoldbachBeaumontHigh.prefixPoly C errCoeff t‖ ^ 2) :=
    continuous_const.mul (((GoldbachBeaumontHigh.prefixPoly_cont C errCoeff).norm).pow 2)
  have h1_le_Ng16 : 1 ≤ (N : ℝ) / (g : ℝ) ^ 16 :=
    (one_le_div (pow_pos hgr_pos 16)).mpr hg16_le_N
  calc
    (∫ t in α..(α + 1 / (H : ℝ)),
        ‖GoldbachBeaumontHigh.prefixPoly C
          (fun n => (convReal (tailBox U X_v HC₀ j₁ b₁) ψ n : ℂ)) t‖ ^ 2)
      ≤ ∫ t in α..(α + 1 / (H : ℝ)),
          (2 * ‖GoldbachBeaumontHigh.prefixPoly C mainCoeff t‖ ^ 2 +
           2 * ‖GoldbachBeaumontHigh.prefixPoly C errCoeff t‖ ^ 2) :=
        intervalIntegral.integral_mono_on huv
          (hc_tot.intervalIntegrable (μ := volume) _ _)
          ((hc_2m.add hc_2e).intervalIntegrable (μ := volume) _ _)
          (fun t _ => hpt_sum t)
    _ = 2 * (∫ t in α..(α + 1 / (H : ℝ)), ‖GoldbachBeaumontHigh.prefixPoly C mainCoeff t‖ ^ 2) +
        2 * (∫ t in α..(α + 1 / (H : ℝ)), ‖GoldbachBeaumontHigh.prefixPoly C errCoeff t‖ ^ 2) := by
        rw [intervalIntegral.integral_add
              (hc_2m.intervalIntegrable (μ := volume) _ _)
              (hc_2e.intervalIntegrable (μ := volume) _ _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ ≤ 2 * (72900 * (N : ℝ) / (g : ℝ) ^ 16) + 2 * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hmain_cell (by norm_num))
          (mul_le_mul_of_nonneg_left herr_cell (by norm_num))
    _ ≤ 145802 * ((N : ℝ) / (g : ℝ) ^ 16) := by
        have heq_m : 2 * (72900 * (N : ℝ) / (g : ℝ) ^ 16) = 145800 * ((N : ℝ) / (g : ℝ) ^ 16) := by ring
        linarith only [h1_le_Ng16, heq_m]
    _ ≤ (g : ℝ) ^ 2 * ((N : ℝ) / (g : ℝ) ^ 16) := by
        have hg2 : (145802 : ℝ) ≤ (g : ℝ) ^ 2 :=
          (show (145802 : ℝ) ≤ g by exact_mod_cast ((by norm_num : 145802 ≤ 1000000).trans hg)).trans
            (le_self_pow₀ hgr_ge1 (by decide : 2 ≠ 0))
        exact mul_le_mul_of_nonneg_right hg2 (by positivity)
    _ = (N : ℝ) / (g : ℝ) ^ 14 := by
        have hg_ne : (g : ℝ) ≠ 0 := hgr_pos.ne'
        field_simp [hg_ne]

end

end ChenMainSieve.DensityEstimates
