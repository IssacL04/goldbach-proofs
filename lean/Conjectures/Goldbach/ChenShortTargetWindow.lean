import Mathlib

namespace Conjectures.Goldbach.ChenWindow

def chen (p : ℕ) : Prop := Nat.Prime p ∧ (p + 2).primeFactorsList.length ≤ 2

noncomputable def exceptions (X H : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc X (X + H)).filter fun n =>
    Nat.mod n 6 = 4 ∧ ¬ ∃ p q : ℕ, chen p ∧ chen q ∧ p + q = n

-- The last block can extend beyond the right endpoint of the target window.
private theorem blockCover (X H B : ℕ) (hB : 0 < B) :
    exceptions X H ⊆ (Finset.range (H / B + 1)).biUnion
      (fun j => exceptions (X + j * B) B) := by
  classical
  intro n hn
  obtain ⟨hi, hbad⟩ := Finset.mem_filter.mp hn
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hi
  let j := (n - X) / B
  have hj : j ≤ H / B := Nat.div_le_div_right (by omega)
  have hlo : j * B ≤ n - X := Nat.div_mul_le_self _ _
  have hrem := Nat.mod_lt (n - X) hB
  have hdiv := Nat.mod_add_div (n - X) B
  rw [Nat.mul_comm B ((n - X) / B)] at hdiv
  change (n - X) % B + j * B = n - X at hdiv
  refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hbad⟩

-- A uniform power saving on square-root scale blocks suffices for every
-- admissible length. C is independent of the starting point and block length.
theorem of_square_scale
    {η C : ℝ} (hη : 0 < η) (hη₁ : η < 1) (hC : 0 ≤ C)
    (T : ℕ) (hsmall : ∀ Y B : ℕ, T ≤ Y → Y ≤ 2 * B ^ 2 → B ^ 2 ≤ 4 * Y →
      ((exceptions Y B).card : ℝ) ≤ C * (B : ℝ) ^ (1 - η)) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T₀ : ℕ, ∀ X : ℕ, T₀ ≤ X → ∀ H : ℕ,
      X ≤ H ^ 2 → H ≤ X → ((exceptions X H).card : ℝ) ≤ (H : ℝ) ^ (1 - δ) := by
  classical
  obtain ⟨K, hK⟩ := Filter.tendsto_atTop_atTop.mp
    ((tendsto_rpow_atTop (show 0 < η / 4 by positivity)).comp
      tendsto_natCast_atTop_atTop) (3 * C)
  refine ⟨η / 4, by positivity, by linarith, max (max T 1) (K ^ 2), ?_⟩
  intro X hX H hXH hHX
  have hXpos : 1 ≤ X := by omega
  have hHpos : 0 < H := by
    by_contra! hz
    have : H = 0 := by omega
    simp_all
  have hKH : K ≤ H := by
    by_contra! h
    have : H ^ 2 < K ^ 2 := Nat.pow_lt_pow_left h (by decide)
    omega
  let B := X.sqrt + 1
  have hBpos : 0 < B := Nat.succ_pos _
  have hXB : X < B ^ 2 := Nat.lt_succ_sqrt' _
  have hs := Nat.sqrt_le' X
  have hspos : 1 ≤ X.sqrt := Nat.le_sqrt'.mpr (by simpa using hXpos)
  have hBX : B ^ 2 ≤ 4 * X := calc
    B ^ 2 ≤ (2 * X.sqrt) ^ 2 := Nat.pow_le_pow_left (by dsimp [B]; omega) _
    _ ≤ 4 * X := by nlinarith only [hs]
  have hBH : B ≤ H + 1 := by
    have : X.sqrt ≤ H := by
      by_contra! h
      have := Nat.pow_lt_pow_left h (show 2 ≠ 0 by decide)
      omega
    omega
  let J := H / B + 1
  have hJB : J * B ≤ 3 * H := by
    dsimp [J]
    rw [Nat.add_mul, Nat.one_mul]
    have := Nat.div_mul_le_self H B
    omega
  have hcount : ((exceptions X H).card : ℝ) ≤ (J : ℝ) * (C * (B : ℝ) ^ (1 - η)) := by
    calc
      _ ≤ (((Finset.range J).biUnion (fun j => exceptions (X + j * B) B)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (blockCover X H B hBpos)
      _ ≤ ∑ j ∈ Finset.range J, ((exceptions (X + j * B) B).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ Finset.range J, C * (B : ℝ) ^ (1 - η) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' : j ≤ H / B := by simpa [J, Nat.lt_succ_iff] using Finset.mem_range.mp hj
        have hoff := (Nat.mul_le_mul_right B hj').trans (Nat.div_mul_le_self H B)
        exact hsmall _ _ (by omega) (by omega) (by omega)
      _ = _ := by simp
  have bpos : 0 < (B : ℝ) := by exact_mod_cast hBpos
  have hpos : 0 < (H : ℝ) := by exact_mod_cast hHpos
  have hpow : (H : ℝ) ^ (η / 2) ≤ (B : ℝ) ^ η := by
    have hle : (H : ℝ) ≤ (B : ℝ) ^ 2 := by exact_mod_cast hHX.trans hXB.le
    have hh := Real.rpow_le_rpow hpos.le hle (show 0 ≤ η / 2 by positivity)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul bpos.le, Nat.cast_ofNat,
      show 2 * (η / 2) = η by ring] at hh
  have hscale : 3 * C ≤ (H : ℝ) ^ (η / 4) := hK H hKH
  have hprod : (J : ℝ) * (B : ℝ) ≤ 3 * (H : ℝ) := by exact_mod_cast hJB
  rw [Real.rpow_sub bpos, Real.rpow_one] at hcount
  have hc : ((exceptions X H).card : ℝ) * (B : ℝ) ^ η ≤ 3 * (H : ℝ) * C := by
    apply le_trans ((le_div_iff₀ (Real.rpow_pos_of_pos bpos η)).mp ?_)
      (mul_le_mul_of_nonneg_right hprod hC)
    convert hcount using 1
    ring
  have hf : ((exceptions X H).card : ℝ) * (H : ℝ) ^ (η / 2) ≤
      (H : ℝ) * (H : ℝ) ^ (η / 4) := by
    calc
      _ ≤ ((exceptions X H).card : ℝ) * (B : ℝ) ^ η := by gcongr
      _ ≤ 3 * (H : ℝ) * C := hc
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hscale hpos.le]
  rw [Real.rpow_sub hpos, Real.rpow_one]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hpos _)).2
  apply le_of_mul_le_mul_right (a := (H : ℝ) ^ (η / 4)) _ (Real.rpow_pos_of_pos hpos _)
  rwa [mul_assoc, ← Real.rpow_add hpos, show η / 4 + η / 4 = η / 2 by ring]

end Conjectures.Goldbach.ChenWindow
