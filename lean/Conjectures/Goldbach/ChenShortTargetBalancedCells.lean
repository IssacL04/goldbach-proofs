import Conjectures.Goldbach.ChenShortTargetSmoothedFarey

/-!
Combinatorial and Fourier building blocks for the balanced-semiprime deep-cell bound:
1. Exact disjoint trichotomy of `P ≤ n.minFac` into primes, unique medium-`minFac` products,
   and balanced semiprimes `B₂(n)` when `n < (U + 1)^3`.
2. Explicit count of integers up to `N` divisible by a proper prime power exceeding `U`.
3. Periodic bounded-variation discrete Fourier inversion and `L¹` mode-separation bound
   for the logarithmic reciprocal cutoff weight `w(s) = L / s · 1_{s > s₀}`.
-/

namespace Conjectures.Goldbach.ChenBalancedCells

open Finset
open Conjectures.Goldbach.AnalyticLargeSieve_aux
open OAI.Problem337.RealPhase
open Conjectures.Goldbach.ChenSmoothedFarey

noncomputable section

/-- Balanced semiprime predicate: composite integers whose least prime factor exceeds `U`. -/
def IsBalancedRough (U n : ℕ) : Prop :=
  2 ≤ n ∧ ¬ n.Prime ∧ U < n.minFac

/-- Above cube-root threshold `n < (U + 1)^3`, every composite `U`-rough integer is a
product of two primes `U < p ≤ q`, with `p = n.minFac` and `q = n / p` uniquely determined. -/
theorem isBalancedRough_iff_prime_pair {U n : ℕ} (hcube : n < (U + 1) ^ 3) :
    IsBalancedRough U n ↔
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ U < p ∧ p ≤ q ∧ n = p * q := by
  constructor
  · rintro ⟨hn2, hnpr, hU⟩
    let p := n.minFac
    let q := n / p
    have hp_prime : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd : p ∣ n := Nat.minFac_dvd n
    have hnq : p * q = n := Nat.mul_div_cancel' hp_dvd
    have hq_gt1 : 1 < q := by
      by_contra hle
      have hq_le1 : q ≤ 1 := Nat.le_of_not_lt hle
      rcases Nat.eq_zero_or_pos q with h0 | hpos
      · rw [h0, mul_zero] at hnq; exact absurd hnq.symm (by omega)
      · have h1 : q = 1 := le_antisymm hq_le1 hpos
        rw [h1, mul_one] at hnq; exact hnpr (hnq ▸ hp_prime)
    have hpq : p ≤ q := by
      have hmin_q : p ≤ q.minFac := by
        have hq_pr : q.minFac.Prime := Nat.minFac_prime (by omega)
        have hq_dvd_n : q.minFac ∣ n := dvd_trans (Nat.minFac_dvd q) ⟨p, by rw [mul_comm, hnq]⟩
        exact Nat.minFac_le_of_dvd hq_pr.two_le hq_dvd_n
      exact hmin_q.trans (Nat.minFac_le (by omega))
    have hq_prime : q.Prime := by
      by_contra hq_npr
      let r1 := q.minFac
      let r2 := q / r1
      have hr1_pr : r1.Prime := Nat.minFac_prime (by omega)
      have hr1_dvd : r1 ∣ q := Nat.minFac_dvd q
      have hqr : r1 * r2 = q := Nat.mul_div_cancel' hr1_dvd
      have hr2_gt1 : 1 < r2 := by
        by_contra hle
        have hr2_le1 : r2 ≤ 1 := Nat.le_of_not_lt hle
        rcases Nat.eq_zero_or_pos r2 with h0 | hpos
        · rw [h0, mul_zero] at hqr; exact absurd hqr.symm (by omega)
        · have h1 : r2 = 1 := le_antisymm hr2_le1 hpos
          rw [h1, mul_one] at hqr; exact hq_npr (hqr ▸ hr1_pr)
      have hp_le_r1 : U + 1 ≤ r1 := by
        have hdvd_n : r1 ∣ n := dvd_trans hr1_dvd ⟨p, by rw [mul_comm, hnq]⟩
        have hle := Nat.minFac_le_of_dvd hr1_pr.two_le hdvd_n
        omega
      have hr1_le_r2 : U + 1 ≤ r2 := by
        have hr2_pr : r2.minFac.Prime := Nat.minFac_prime (by omega)
        have hdvd_q : r2.minFac ∣ q := dvd_trans (Nat.minFac_dvd r2) ⟨r1, by rw [mul_comm, hqr]⟩
        have hle1 : r1 ≤ r2.minFac := Nat.minFac_le_of_dvd hr2_pr.two_le hdvd_q
        have hle2 : r2.minFac ≤ r2 := Nat.minFac_le (by omega)
        omega
      have hp_ge : U + 1 ≤ p := by omega
      have hprod_ge : (U + 1) ^ 3 ≤ n := by
        calc
          (U + 1) ^ 3 = (U + 1) * ((U + 1) * (U + 1)) := by ring
          _ ≤ p * (r1 * r2) := Nat.mul_le_mul hp_ge (Nat.mul_le_mul hp_le_r1 hr1_le_r2)
          _ = n := by rw [hqr, hnq]
      omega
    exact ⟨p, q, hp_prime, hq_prime, hU, hpq, hnq.symm⟩
  · rintro ⟨p, q, hp, hq, hUp, hpq, rfl⟩
    have hp2 := hp.two_le
    have hq2 := hq.two_le
    have hn2 : 2 ≤ p * q := by nlinarith
    have hnpr : ¬ (p * q).Prime := by
      intro hpr
      rcases (Nat.dvd_prime hpr).mp (dvd_mul_right p q) with h1 | heq
      · omega
      · nlinarith
    have hmin_eq : (p * q).minFac = p := by
      apply le_antisymm
      · exact Nat.minFac_le_of_dvd hp2 (dvd_mul_right p q)
      · have hm_pr : (p * q).minFac.Prime := Nat.minFac_prime (by omega)
        rcases hm_pr.dvd_mul.mp (Nat.minFac_dvd (p * q)) with hdp | hdq
        · exact (Nat.prime_dvd_prime_iff_eq hm_pr hp).mp hdp |>.ge
        · exact hpq.trans ((Nat.prime_dvd_prime_iff_eq hm_pr hq).mp hdq).ge
    exact ⟨hn2, hnpr, by rw [hmin_eq]; exact hUp⟩

/-- Exact disjoint trichotomy of `P ≤ n.minFac` on `[P, (U + 1)^3)`:
prime, unique medium-`minFac` factorization `n = p * r` (`P ≤ p ≤ U`, `p ≤ r.minFac`),
or balanced semiprime `IsBalancedRough U n`. -/
theorem rough_minFac_trichotomy {P U n : ℕ} (hP : 2 ≤ P) (hPU : P ≤ U)
    (hnP : P ≤ n) (hcube : n < (U + 1) ^ 3) :
    (P ≤ n.minFac ↔
      n.Prime ∨
      (∃! p : ℕ, p.Prime ∧ P ≤ p ∧ p ≤ U ∧ p ∣ n ∧ 2 ≤ n / p ∧ p ≤ (n / p).minFac) ∨
      IsBalancedRough U n) ∧
    ¬ (n.Prime ∧ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 2 ≤ n / p) ∧
    ¬ (n.Prime ∧ IsBalancedRough U n) ∧
    ¬ ((∃ p : ℕ, p.Prime ∧ P ≤ p ∧ p ≤ U ∧ p ∣ n ∧ 2 ≤ n / p ∧ p ≤ (n / p).minFac) ∧
       IsBalancedRough U n) := by
  have hn2 : 2 ≤ n := hP.trans hnP
  have huniq_char : ∀ p : ℕ,
      (p.Prime ∧ P ≤ p ∧ p ≤ U ∧ p ∣ n ∧ 2 ≤ n / p ∧ p ≤ (n / p).minFac) ↔
      (¬ n.Prime ∧ P ≤ n.minFac ∧ n.minFac ≤ U ∧ p = n.minFac) := by
    intro p
    constructor
    · rintro ⟨hp, hPp, hpU, hdvd, hr2, hpr⟩
      let r := n / p
      have hnr : p * r = n := Nat.mul_div_cancel' hdvd
      have hnpr : ¬ n.Prime := by
        intro hpr_n
        rcases (Nat.dvd_prime hpr_n).mp hdvd with h1 | heq
        · have := hp.two_le; omega
        · rw [heq] at hnr
          have : r = 1 := by nlinarith
          omega
      have hmin_eq : n.minFac = p := by
        apply le_antisymm
        · exact Nat.minFac_le_of_dvd hp.two_le hdvd
        · have hm_pr : n.minFac.Prime := Nat.minFac_prime (by omega)
          have hm_dvd : n.minFac ∣ p * r := hnr.symm ▸ Nat.minFac_dvd n
          rcases hm_pr.dvd_mul.mp hm_dvd with hdp | hdr
          · exact ((Nat.prime_dvd_prime_iff_eq hm_pr hp).mp hdp).ge
          · exact hpr.trans (Nat.minFac_le_of_dvd hm_pr.two_le hdr)
      exact ⟨hnpr, hmin_eq ▸ hPp, hmin_eq ▸ hpU, hmin_eq.symm⟩
    · rintro ⟨hnpr, hPm, hmU, rfl⟩
      let p := n.minFac
      let r := n / p
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hdvd : p ∣ n := Nat.minFac_dvd n
      have hnr : p * r = n := Nat.mul_div_cancel' hdvd
      have hr2 : 2 ≤ r := by
        by_contra hlt
        have hr_le1 : r ≤ 1 := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)
        rcases Nat.eq_zero_or_pos r with h0 | hpos
        · rw [h0, mul_zero] at hnr; exact absurd hnr.symm (by omega)
        · have h1 : r = 1 := le_antisymm hr_le1 hpos
          rw [h1, mul_one] at hnr; exact hnpr (hnr ▸ hp)
      have hpr : p ≤ r.minFac := by
        have hr_pr : r.minFac.Prime := Nat.minFac_prime (by omega)
        have hdr_n : r.minFac ∣ n := dvd_trans (Nat.minFac_dvd r) ⟨p, by rw [mul_comm, hnr]⟩
        exact Nat.minFac_le_of_dvd hr_pr.two_le hdr_n
      exact ⟨hp, hPm, hmU, hdvd, hr2, hpr⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro hmin
      by_cases hpr : n.Prime
      · exact Or.inl hpr
      · by_cases hmU : n.minFac ≤ U
        · refine Or.inr (Or.inl ⟨n.minFac, ?_, ?_⟩)
          · exact (huniq_char n.minFac).mpr ⟨hpr, hmin, hmU, rfl⟩
          · intro q hq
            exact ((huniq_char q).mp hq).2.2.2
        · exact Or.inr (Or.inr ⟨hn2, hpr, lt_of_not_ge hmU⟩)
    · rintro (hpr | ⟨p, hp, _⟩ | ⟨_, _, hU⟩)
      · rw [hpr.minFac_eq]
        exact hnP
      · exact ((huniq_char p).mp hp).2.1
      · omega
  · rintro ⟨hpr, p, hp, hdvd, hr2⟩
    rcases (Nat.dvd_prime hpr).mp hdvd with h1 | rfl
    · exact absurd h1 hp.ne_one
    · rw [Nat.div_self hp.pos] at hr2
      omega
  · rintro ⟨hpr, _, hnpr, _⟩
    exact hnpr hpr
  · rintro ⟨⟨p, hp⟩, _, _, hU⟩
    have hmU := ((huniq_char p).mp hp).2.2.1
    omega

/-- Normalized discrete Fourier coefficient on `ℤ / Kℤ` represented on `range K`. -/
def periodicDFT (K : ℕ) (w : ℕ → ℝ) (j : ℕ) : ℂ :=
  (1 / (K : ℂ)) * ∑ s ∈ range K, (w s : ℂ) * Ex (-((j : ℝ) * (s : ℝ) / (K : ℝ)))

/-- Exact discrete Fourier inversion on `range K`. -/
theorem periodicDFT_inversion {K : ℕ} (hK : 0 < K) (w : ℕ → ℝ) {s : ℕ} (hs : s ∈ range K) :
    (∑ j ∈ range K, periodicDFT K w j * Ex ((j : ℝ) * (s : ℝ) / (K : ℝ))) = (w s : ℂ) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hKc : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  unfold periodicDFT
  have houter : (∑ j ∈ range K, ((1 / (K : ℂ)) * ∑ t ∈ range K, (w t : ℂ) * Ex (-((j : ℝ) * (t : ℝ) / (K : ℝ)))) * Ex ((j : ℝ) * (s : ℝ) / (K : ℝ))) =
      (1 / (K : ℂ)) * ∑ t ∈ range K, ∑ j ∈ range K,
        (w t : ℂ) * (Ex (-((j : ℝ) * (t : ℝ) / (K : ℝ))) * Ex ((j : ℝ) * (s : ℝ) / (K : ℝ))) := by
    calc
      _ = ∑ j ∈ range K, (1 / (K : ℂ)) * ∑ t ∈ range K,
            (w t : ℂ) * (Ex (-((j : ℝ) * (t : ℝ) / (K : ℝ))) * Ex ((j : ℝ) * (s : ℝ) / (K : ℝ))) := by
        refine sum_congr rfl fun j _ => ?_
        rw [mul_assoc, sum_mul]
        congr 1
        refine sum_congr rfl fun t _ => by ring
      _ = (1 / (K : ℂ)) * ∑ j ∈ range K, ∑ t ∈ range K,
            (w t : ℂ) * (Ex (-((j : ℝ) * (t : ℝ) / (K : ℝ))) * Ex ((j : ℝ) * (s : ℝ) / (K : ℝ))) := by
        rw [← mul_sum]
      _ = _ := by rw [sum_comm]
  rw [houter]
  have hinner : ∀ t ∈ range K,
      (∑ j ∈ range K, (w t : ℂ) * (Ex (-((j : ℝ) * (t : ℝ) / (K : ℝ))) * Ex ((j : ℝ) * (s : ℝ) / (K : ℝ)))) =
      if t = s then (K : ℂ) * (w s : ℂ) else 0 := by
    intro t ht
    rw [← mul_sum]
    by_cases hts : t = s
    · subst hts
      have hone : ∀ j ∈ range K, Ex (-((j : ℝ) * (t : ℝ) / (K : ℝ))) * Ex ((j : ℝ) * (t : ℝ) / (K : ℝ)) = 1 := by
        intro j _
        rw [← Ex_add]
        simp [Ex]
      rw [sum_congr rfl hone, sum_const, card_range, nsmul_eq_mul, mul_one, mul_comm]
      simp
    · have hzero : (∑ j ∈ range K,
          Ex (-((j : ℝ) * (t : ℝ) / (K : ℝ))) * Ex ((j : ℝ) * (s : ℝ) / (K : ℝ))) = 0 := by
        let q : ℂ := Ex (((s : ℝ) - (t : ℝ)) / (K : ℝ))
        have hpow : ∀ j : ℕ, Ex (-((j : ℝ) * (t : ℝ) / (K : ℝ))) * Ex ((j : ℝ) * (s : ℝ) / (K : ℝ)) = q ^ j := by
          intro j
          rw [← Ex_add, show -((j : ℝ) * (t : ℝ) / (K : ℝ)) + (j : ℝ) * (s : ℝ) / (K : ℝ) =
            (j : ℝ) * (((s : ℝ) - (t : ℝ)) / (K : ℝ)) by ring]
          induction j with
          | zero => simp [Ex]
          | succ m ih =>
            rw [Nat.cast_succ, add_mul, one_mul, Ex_add, ih, pow_succ]
        simp_rw [hpow]
        have hq_ne : q ≠ 1 := by
          intro hq1
          let x : ℝ := ((s : ℝ) - (t : ℝ)) / (K : ℝ)
          have hst_lt : |(s : ℝ) - (t : ℝ)| < (K : ℝ) := by
            have hs' : (s : ℝ) < (K : ℝ) := by exact_mod_cast (mem_range.mp hs)
            have ht' : (t : ℝ) < (K : ℝ) := by exact_mod_cast (mem_range.mp ht)
            have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
            have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
            rw [abs_lt]
            constructor <;> linarith
          have hx_pos : 0 < |x| := by
            dsimp [x]
            rw [abs_div, abs_of_pos hKr]
            exact div_pos (abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast Ne.symm hts))) hKr
          have hx_lt1 : |x| < 1 := by dsimp [x]; rw [abs_div, abs_of_pos hKr]; exact (div_lt_one hKr).mpr hst_lt
          have hint_pos : 0 < integerDistance x := by
            by_cases hr0 : round x = 0
            · simpa [integerDistance, hr0] using hx_pos
            · have hr1 : (1 : ℝ) ≤ |(round x : ℝ)| := by
                exact_mod_cast (show (1 : ℤ) ≤ |round x| by have := abs_pos.mpr hr0; omega)
              have htri := abs_sub_abs_le_abs_sub (round x : ℝ) x
              rw [abs_sub_comm] at htri
              unfold integerDistance
              linarith
          have hsin_pos : 0 < |Real.sin (Real.pi * x)| :=
            lt_of_lt_of_le (by positivity) (two_integerDistance_le_abs_sin x)
          have hre : (q : ℂ).re = Real.cos (2 * Real.pi * x) := by
            dsimp [q, Ex]
            exact Complex.exp_ofReal_mul_I_re (2 * Real.pi * x)
          have hcos1 : Real.cos (2 * Real.pi * x) = 1 := by rw [← hre, hq1]; simp
          have hsin2 : Real.sin (Real.pi * x) ^ 2 = 0 := by
            have hdbl := Real.cos_two_mul' (Real.pi * x)
            have hsc := Real.sin_sq_add_cos_sq (Real.pi * x)
            rw [show 2 * (Real.pi * x) = 2 * Real.pi * x by ring, hcos1] at hdbl
            linarith [hdbl, hsc]
          have hsin0 : Real.sin (Real.pi * x) = 0 := sq_eq_zero_iff.mp hsin2
          rw [hsin0, abs_zero] at hsin_pos
          exact lt_irrefl 0 hsin_pos
        rw [geom_sum_eq hq_ne]
        have hqK : q ^ K = 1 := by
          have hpowK : ∀ m : ℕ, q ^ m = Ex ((m : ℝ) * (((s : ℝ) - (t : ℝ)) / (K : ℝ))) := by
            intro m
            induction m with
            | zero => simp [Ex]
            | succ m ih => rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, Ex_add]
          rw [hpowK K, show (K : ℝ) * (((s : ℝ) - (t : ℝ)) / (K : ℝ)) = (((s : ℤ) - (t : ℤ) : ℤ) : ℝ) by
            push_cast; field_simp [hKr.ne']]
          exact Ex_int ((s : ℤ) - (t : ℤ))
        simp [hqK]
      simp [hts, hzero]
  rw [sum_congr rfl hinner, sum_ite_eq' (range K) s (fun _ => (K : ℂ) * (w s : ℂ)), ite_eq_left hs]
  field_simp [hKc]

/-- Circular total variation of a real profile on `range K` (`K ≥ 1`). -/
def circularVariation (K : ℕ) (w : ℕ → ℝ) : ℝ :=
  |w 0 - w (K - 1)| + ∑ s ∈ range (K - 1), |w (s + 1) - w s|

private theorem one_sub_mul_sum_range (z : ℂ) (w : ℕ → ℝ) (m : ℕ) :
    (1 - z) * (∑ s ∈ range (m + 1), (w s : ℂ) * z ^ s) =
      ((w 0 : ℂ) - (w m : ℂ) * z ^ (m + 1)) +
      ∑ s ∈ range m, ((w (s + 1) : ℂ) - (w s : ℂ)) * z ^ (s + 1) := by
  induction m with
  | zero =>
    simp
    ring
  | succ n ih =>
    rw [sum_range_succ (n := n + 1), mul_add, ih, sum_range_succ (n := n)]
    simp only [pow_succ]
    ring

/-- Summation-by-parts bound on every nonzero DFT mode on `range K`. -/
theorem norm_periodicDFT_le_of_nonzero {K j : ℕ} (hK : 2 ≤ K) (hj1 : 1 ≤ j) (hjK : j < K)
    (w : ℕ → ℝ) :
    ‖periodicDFT K w j‖ ≤ circularVariation K w / (4 * ((min j (K - j) : ℕ) : ℝ)) := by
  let z : ℂ := Ex (-((j : ℝ) / (K : ℝ)))
  have hKr : (0 : ℝ) < K := by positivity
  have hpow : ∀ s : ℕ, Ex (-((j : ℝ) * (s : ℝ) / (K : ℝ))) = z ^ s := by
    intro s
    induction s with
    | zero => simp [Ex]
    | succ m ih =>
      rw [pow_succ, ← ih, ← Ex_add]
      congr 1
      push_cast
      ring
  have hsbp : (1 - z) * (∑ s ∈ range K, (w s : ℂ) * z ^ s) =
      ((w 0 : ℂ) - (w (K - 1) : ℂ) * z ^ K) +
      ∑ s ∈ range (K - 1), ((w (s + 1) : ℂ) - (w s : ℂ)) * z ^ (s + 1) := by
    have hKeq : K = (K - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ K)).symm
    conv_lhs => rw [hKeq]
    rw [one_sub_mul_sum_range z w (K - 1), ← hKeq]
  have hzK : z ^ K = 1 := by
    rw [← hpow K, show -((j : ℝ) * (K : ℝ) / (K : ℝ)) = ((-(j : ℤ) : ℤ) : ℝ) by
      push_cast; field_simp [hKr.ne']]
    exact Ex_int (-(j : ℤ))
  rw [hzK, mul_one] at hsbp
  have hz_norm : ∀ m : ℕ, ‖z ^ m‖ = 1 := fun m => by rw [← hpow m]; exact norm_Ex _
  have hrhs_le : ‖(1 - z) * (∑ s ∈ range K, (w s : ℂ) * z ^ s)‖ ≤ circularVariation K w := by
    rw [hsbp]
    apply (norm_add_le ..).trans
    have h0 : ‖(w 0 : ℂ) - (w (K - 1) : ℂ)‖ = |w 0 - w (K - 1)| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hsum : ‖∑ s ∈ range (K - 1), ((w (s + 1) : ℂ) - (w s : ℂ)) * z ^ (s + 1)‖ ≤
        ∑ s ∈ range (K - 1), |w (s + 1) - w s| := by
      apply (norm_sum_le ..).trans
      refine sum_le_sum fun s _ => ?_
      rw [norm_mul, hz_norm, mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    unfold circularVariation
    linarith [h0, hsum]
  let x : ℝ := (j : ℝ) / (K : ℝ)
  have h1z : 2 * |Real.sin (Real.pi * x)| ≤ ‖1 - z‖ := by
    have heq : 1 - z = 1 - Complex.exp (((-(2 * Real.pi * x) : ℝ) : ℂ) * Complex.I) := by
      dsimp [z, x, Ex]
      congr 2
      push_cast
      ring
    rw [heq]
    have hre : (1 - Complex.exp (((-(2 * Real.pi * x) : ℝ) : ℂ) * Complex.I)).re =
        2 * Real.sin (Real.pi * x) ^ 2 := by
      simp only [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      have hdbl := Real.cos_two_mul' (Real.pi * x)
      have hsc := Real.sin_sq_add_cos_sq (Real.pi * x)
      rw [show 2 * (Real.pi * x) = 2 * Real.pi * x by ring] at hdbl
      linarith [hdbl, hsc]
    have him : (1 - Complex.exp (((-(2 * Real.pi * x) : ℝ) : ℂ) * Complex.I)).im =
        2 * Real.sin (Real.pi * x) * Real.cos (Real.pi * x) := by
      simp only [Complex.sub_im, Complex.one_im, zero_sub, Complex.exp_ofReal_mul_I_im,
        Real.sin_neg, neg_neg]
      rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.sin_two_mul]
    have hsq : ‖1 - Complex.exp (((-(2 * Real.pi * x) : ℝ) : ℂ) * Complex.I)‖ ^ 2 =
        (2 * |Real.sin (Real.pi * x)|) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him, mul_pow, sq_abs]
      have hsc := Real.sin_sq_add_cos_sq (Real.pi * x)
      nlinarith
    nlinarith [norm_nonneg (1 - Complex.exp (((-(2 * Real.pi * x) : ℝ) : ℂ) * Complex.I)),
      abs_nonneg (Real.sin (Real.pi * x)), hsq]
  have hint_eq : ((min j (K - j) : ℕ) : ℝ) / (K : ℝ) ≤ integerDistance x := by
    unfold integerDistance
    let m : ℤ := round x
    have hmin_x : ((min j (K - j) : ℕ) : ℝ) / (K : ℝ) ≤ min x (1 - x) := by
      apply le_min
      · dsimp [x]
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_left j (K - j))) hKr.le
      · dsimp [x]
        rw [div_le_iff₀ hKr]
        have hsub : (1 - (j : ℝ) / (K : ℝ)) * (K : ℝ) = ((K - j : ℕ) : ℝ) := by
          rw [Nat.cast_sub hjK.le]; field_simp [hKr.ne']
        rw [hsub]
        exact Nat.cast_le.mpr (min_le_right j (K - j))
    refine hmin_x.trans ?_
    by_cases hm0 : m ≤ 0
    · have hmr : (m : ℝ) ≤ 0 := by exact_mod_cast hm0
      exact (min_le_left ..).trans (by linarith [le_abs_self (x - (m : ℝ))])
    · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ m by omega)
      exact (min_le_right ..).trans (by linarith [neg_le_abs (x - (m : ℝ))])
  have hmin_pos : (0 : ℝ) < ((min j (K - j) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (lt_min (by omega) (by omega))
  have h1z_lo : 4 * ((min j (K - j) : ℕ) : ℝ) / (K : ℝ) ≤ ‖1 - z‖ := by
    have hsin := two_integerDistance_le_abs_sin x
    have hstep := mul_le_mul_of_nonneg_left hint_eq (by norm_num : (0 : ℝ) ≤ 4)
    have hassoc : 4 * (((min j (K - j) : ℕ) : ℝ) / (K : ℝ)) =
        4 * ((min j (K - j) : ℕ) : ℝ) / (K : ℝ) := by ring
    linarith [h1z, hsin, hstep, hassoc]
  unfold periodicDFT
  simp_rw [hpow]
  rw [norm_mul, one_div, norm_inv, Complex.norm_natCast]
  rw [norm_mul] at hrhs_le
  rw [le_div_iff₀ (by positivity)]
  have hmul : (K : ℝ)⁻¹ * ‖∑ s ∈ range K, (w s : ℂ) * z ^ s‖ * (4 * ((min j (K - j) : ℕ) : ℝ)) ≤
      ‖1 - z‖ * ‖∑ s ∈ range K, (w s : ℂ) * z ^ s‖ := by
    calc
      (K : ℝ)⁻¹ * ‖∑ s ∈ range K, (w s : ℂ) * z ^ s‖ * (4 * ((min j (K - j) : ℕ) : ℝ))
        = (4 * ((min j (K - j) : ℕ) : ℝ) / (K : ℝ)) * ‖∑ s ∈ range K, (w s : ℂ) * z ^ s‖ := by ring
      _ ≤ ‖1 - z‖ * ‖∑ s ∈ range K, (w s : ℂ) * z ^ s‖ :=
          mul_le_mul_of_nonneg_right h1z_lo (norm_nonneg _)
  exact hmul.trans hrhs_le

/-- Global `L¹` norm bound on the periodic DFT coefficients in terms of sup-norm and circular variation. -/
theorem sum_norm_periodicDFT_le {K : ℕ} (hK : 2 ≤ K) (w : ℕ → ℝ) {M : ℝ} (_hM : 0 ≤ M)
    (hw : ∀ s ∈ range K, |w s| ≤ M) :
    (∑ j ∈ range K, ‖periodicDFT K w j‖) ≤
      M + (circularVariation K w / 2) * (1 + Real.log (K : ℝ)) := by
  have hKr : (0 : ℝ) < K := by positivity
  have h0_mem : 0 ∈ range K := mem_range.mpr (by omega)
  rw [← sum_erase_add (range K) _ h0_mem, add_comm]
  have h0_le : ‖periodicDFT K w 0‖ ≤ M := by
    unfold periodicDFT
    rw [norm_mul, one_div, norm_inv, Complex.norm_natCast]
    apply (inv_mul_le_iff₀ hKr).mpr
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _s ∈ range K, M := by
        refine sum_le_sum fun s hs => ?_
        rw [norm_mul, norm_Ex, mul_one, Complex.norm_real, Real.norm_eq_abs]
        exact hw s hs
      _ = (K : ℝ) * M := by simp [sum_const, nsmul_eq_mul]
  have hvar_nn : 0 ≤ circularVariation K w := by
    unfold circularVariation
    exact add_nonneg (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)
  have herase_eq : (range K).erase 0 = Icc 1 (K - 1) := by
    ext j
    simp only [mem_erase, mem_range, mem_Icc]
    omega
  rw [herase_eq]
  have hrest : (∑ j ∈ Icc 1 (K - 1), ‖periodicDFT K w j‖) ≤
      (circularVariation K w / 2) * (1 + Real.log (K : ℝ)) := by
    calc
      _ ≤ ∑ j ∈ Icc 1 (K - 1), circularVariation K w / (4 * ((min j (K - j) : ℕ) : ℝ)) := by
        refine sum_le_sum fun j hj => ?_
        obtain ⟨hj1, hj2⟩ := mem_Icc.mp hj
        exact norm_periodicDFT_le_of_nonzero hK hj1 (by omega) w
      _ ≤ ∑ j ∈ Icc 1 (K - 1), (circularVariation K w / 4) * ((1 : ℝ) / (j : ℝ) + (1 : ℝ) / ((K - j : ℕ) : ℝ)) := by
        refine sum_le_sum fun j hj => ?_
        obtain ⟨hj1, hj2⟩ := mem_Icc.mp hj
        have hjpos : (0 : ℝ) < j := by positivity
        have hkjpos : (0 : ℝ) < ((K - j : ℕ) : ℝ) := by exact_mod_cast (show 0 < K - j by omega)
        by_cases hle : j ≤ K - j
        · rw [show (min j (K - j) : ℕ) = j from min_eq_left hle]
          have h1 : circularVariation K w / (4 * (j : ℝ)) = (circularVariation K w / 4) * ((1 : ℝ) / (j : ℝ)) := by ring
          rw [h1]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
        · rw [show (min j (K - j) : ℕ) = K - j from min_eq_right (Nat.le_of_not_le hle)]
          have h1 : circularVariation K w / (4 * ((K - j : ℕ) : ℝ)) =
              (circularVariation K w / 4) * ((1 : ℝ) / ((K - j : ℕ) : ℝ)) := by ring
          rw [h1]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
      _ = (circularVariation K w / 4) *
            ((∑ j ∈ Icc 1 (K - 1), (1 : ℝ) / (j : ℝ)) + ∑ j ∈ Icc 1 (K - 1), (1 : ℝ) / ((K - j : ℕ) : ℝ)) := by
        rw [← mul_sum, sum_add_distrib]
      _ = (circularVariation K w / 2) * ∑ j ∈ Icc 1 (K - 1), (1 : ℝ) / (j : ℝ) := by
        have hrev : (∑ j ∈ Icc 1 (K - 1), (1 : ℝ) / ((K - j : ℕ) : ℝ)) =
            ∑ k ∈ Icc 1 (K - 1), (1 : ℝ) / (k : ℝ) := by
          refine sum_bij (fun j _ => K - j) ?_ ?_ ?_ ?_
          · intro j hj; obtain ⟨h1, h2⟩ := mem_Icc.mp hj; exact mem_Icc.mpr ⟨by omega, by omega⟩
          · intro a ha b hb heq; obtain ⟨_, ha2⟩ := mem_Icc.mp ha; obtain ⟨_, hb2⟩ := mem_Icc.mp hb; omega
          · intro k hk; obtain ⟨h1, h2⟩ := mem_Icc.mp hk; exact ⟨K - k, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro _ _; rfl
        rw [hrev]
        ring
      _ ≤ (circularVariation K w / 2) * (1 + Real.log ((K - 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (harmonic_le_one_add_log (by omega : 1 ≤ K - 1)) (by positivity)
      _ ≤ (circularVariation K w / 2) * (1 + Real.log (K : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hlog_le : Real.log ((K - 1 : ℕ) : ℝ) ≤ Real.log (K : ℝ) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < K - 1))
            (by exact_mod_cast (by omega : K - 1 ≤ K))
        linarith [hlog_le]
  linarith [h0_le, hrest]

/-- Step-reciprocal log-grid cutoff profile `w(s) = L / s · 1_{s₀ < s}` from the balanced-cell reduction. -/
def stepReciprocalProfile (L : ℝ) (s₀ s : ℕ) : ℝ :=
  if s₀ < s then L / (s : ℝ) else 0

/-- Circular variation of `stepReciprocalProfile L s₀` on `range K` is at most `2 * L / (s₀ + 1)`. -/
theorem circularVariation_stepReciprocal_le {K s₀ : ℕ} (hK : 2 ≤ K) {L : ℝ} (hL : 0 ≤ L) :
    circularVariation K (stepReciprocalProfile L s₀) ≤ 2 * L / ((s₀ + 1 : ℕ) : ℝ) := by
  let w := stepReciprocalProfile L s₀
  have hs0_pos : (0 : ℝ) < ((s₀ + 1 : ℕ) : ℝ) := by positivity
  by_cases hlt : s₀ + 1 < K
  · have hw0 : w 0 = 0 := by simp [w, stepReciprocalProfile]
    have hlast : w (K - 1) = L / ((K - 1 : ℕ) : ℝ) := by
      simp [w, stepReciprocalProfile, show s₀ < K - 1 by omega]
    have hlast_nn : 0 ≤ w (K - 1) := by rw [hlast]; positivity
    have hend : |w 0 - w (K - 1)| = w (K - 1) := by rw [hw0, zero_sub, abs_neg, abs_of_nonneg hlast_nn]
    have htel : ∀ m : ℕ, s₀ < m →
        (∑ s ∈ range m, |w (s + 1) - w s|) = w (s₀ + 1) + (w (s₀ + 1) - w m) := by
      intro m hm
      induction m with
      | zero => omega
      | succ n ih =>
        by_cases hsn : s₀ = n
        · subst hsn
          rw [sum_range_succ]
          have hz : (∑ s ∈ range s₀, |w (s + 1) - w s|) = 0 := by
            apply sum_eq_zero
            intro s hs
            have hs' := mem_range.mp hs
            simp [w, stepReciprocalProfile, show ¬ s₀ < s + 1 by omega, show ¬ s₀ < s by omega]
          have hjump : |w (s₀ + 1) - w s₀| = w (s₀ + 1) := by
            have hws0 : w s₀ = 0 := by simp [w, stepReciprocalProfile]
            have hws1 : 0 ≤ w (s₀ + 1) := by
              dsimp [w, stepReciprocalProfile]
              rw [ite_eq_left (Nat.lt_succ_self s₀)]
              positivity
            rw [hws0, sub_zero, abs_of_nonneg hws1]
          rw [hz, zero_add, hjump]
          ring
        · have hlt' : s₀ < n := by omega
          rw [sum_range_succ, ih hlt']
          have hdec : w (n + 1) ≤ w n := by
            dsimp only [w, stepReciprocalProfile]
            rw [ite_eq_left (by omega : s₀ < n + 1), ite_eq_left hlt']
            exact div_le_div_of_nonneg_left hL
              (by exact_mod_cast (by omega : 0 < n) : (0 : ℝ) < (n : ℝ))
              (by exact_mod_cast (Nat.le_succ n))
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hdec)]
          ring
    unfold circularVariation
    change |w 0 - w (K - 1)| + ∑ s ∈ range (K - 1), |w (s + 1) - w s| ≤ _
    rw [hend, htel (K - 1) (by omega)]
    have hw_s1 : w (s₀ + 1) = L / ((s₀ + 1 : ℕ) : ℝ) := by simp [w, stepReciprocalProfile]
    have h2 : 2 * L / ((s₀ + 1 : ℕ) : ℝ) = 2 * (L / ((s₀ + 1 : ℕ) : ℝ)) := by ring
    linarith [hw_s1, h2]
  · have hz : ∀ s ∈ range K, w s = 0 := by
      intro s hs
      have hs' := mem_range.mp hs
      simp [w, stepReciprocalProfile, show ¬ s₀ < s by omega]
    unfold circularVariation
    change |w 0 - w (K - 1)| + ∑ s ∈ range (K - 1), |w (s + 1) - w s| ≤ _
    rw [hz 0 (mem_range.mpr (by omega)), hz (K - 1) (mem_range.mpr (by omega)), sub_self, abs_zero, zero_add]
    have hsum0 : (∑ s ∈ range (K - 1), |w (s + 1) - w s|) = 0 := by
      apply sum_eq_zero
      intro s hs
      have hs' := mem_range.mp hs
      rw [hz (s + 1) (mem_range.mpr (by omega)), hz s (mem_range.mpr (by omega)), sub_self, abs_zero]
    rw [hsum0]
    positivity

/-- Uniform `L¹` Fourier mode-separation bound for `stepReciprocalProfile L s₀` on `range K`. -/
theorem stepReciprocal_dft_l1_le {K s₀ : ℕ} (hK : 2 ≤ K) {L : ℝ} (hL : 0 ≤ L) :
    (∑ j ∈ range K, ‖periodicDFT K (stepReciprocalProfile L s₀) j‖) ≤
      (L / ((s₀ + 1 : ℕ) : ℝ)) * (2 + Real.log (K : ℝ)) := by
  let M := L / ((s₀ + 1 : ℕ) : ℝ)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hsup : ∀ s ∈ range K, |stepReciprocalProfile L s₀ s| ≤ M := by
    intro s _
    unfold stepReciprocalProfile
    split_ifs with hs
    · rw [abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_left hL (by positivity) (by exact_mod_cast (by omega : s₀ + 1 ≤ s))
    · rw [abs_zero]
      exact hM
  have hl1 := sum_norm_periodicDFT_le hK (stepReciprocalProfile L s₀) hM hsup
  have hvar := circularVariation_stepReciprocal_le (K := K) hK (s₀ := s₀) hL
  have hlog : 0 ≤ 1 + Real.log (K : ℝ) := by
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
    linarith [Real.log_nonneg hK1]
  have hmul : (circularVariation K (stepReciprocalProfile L s₀) / 2) * (1 + Real.log (K : ℝ)) ≤
      M * (1 + Real.log (K : ℝ)) := by
    apply mul_le_mul_of_nonneg_right _ hlog
    have h2 : 2 * L / ((s₀ + 1 : ℕ) : ℝ) = 2 * M := by dsimp [M]; ring
    linarith [hvar, h2]
  calc
    (∑ j ∈ range K, ‖periodicDFT K (stepReciprocalProfile L s₀) j‖)
      ≤ M + (circularVariation K (stepReciprocalProfile L s₀) / 2) * (1 + Real.log (K : ℝ)) := hl1
    _ ≤ M + M * (1 + Real.log (K : ℝ)) := by linarith
    _ = M * (2 + Real.log (K : ℝ)) := by ring

end

end Conjectures.Goldbach.ChenBalancedCells
