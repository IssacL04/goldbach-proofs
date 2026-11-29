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

-- Each exceptional integer belongs to at most H + 1 of the sliding windows.
theorem sliding_sum_le (X H : ℕ) (hH : H ≤ X) :
    ∑ y ∈ Finset.Icc X (2 * X), (exceptions y H).card ≤
      (H + 1) * (exceptions 0 (3 * X)).card := by
  classical
  let S := exceptions 0 (3 * X)
  let A := Finset.Icc X (2 * X)
  have hslice (y : ℕ) (hy : y ∈ A) :
      exceptions y H = S.filter (fun n => y ≤ n ∧ n ≤ y + H) := by
    have hy' := Finset.mem_Icc.mp hy
    ext n
    simp only [S, exceptions, Finset.mem_filter, Finset.mem_Icc, Nat.zero_le,
      zero_add, true_and]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, hbad⟩
      exact ⟨⟨by omega, hbad⟩, h₁, h₂⟩
    · rintro ⟨⟨_, hbad⟩, hp⟩
      exact ⟨hp, hbad⟩
  have hfiber (n : ℕ) :
      (A.filter (fun y => y ≤ n ∧ n ≤ y + H)).card ≤ H + 1 := by
    calc
      _ ≤ (Finset.Icc (n - H) n).card := by
        apply Finset.card_le_card
        intro y hy
        obtain ⟨_, h₁, h₂⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_Icc.mpr ⟨by omega, h₁⟩
      _ ≤ _ := by rw [Nat.card_Icc]; omega
  calc
    _ = ∑ y ∈ A, ∑ n ∈ S, if y ≤ n ∧ n ≤ y + H then 1 else 0 := by
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [hslice y hy, Finset.card_filter]
    _ = ∑ n ∈ S, ∑ y ∈ A, if y ≤ n ∧ n ≤ y + H then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ _n ∈ S, (H + 1) := by
      apply Finset.sum_le_sum
      intro n _
      simpa only [Finset.card_filter] using hfiber n
    _ = _ := by simp [S, Nat.mul_comm]

-- A cumulative estimate controls the number of bad starting points for each
-- length, even when the starting points of the windows overlap.
theorem exceptional_starts_le (X H : ℕ) (hH : 0 < H) (hHX : H ≤ X)
    {η C : ℝ} (hη : 0 ≤ η) (hC : 0 ≤ C)
    (hglobal : ((exceptions 0 (3 * X)).card : ℝ) ≤ C * (X : ℝ) ^ (1 - η)) :
    (((Finset.Icc X (2 * X)).filter (fun y =>
      (H : ℝ) ^ (1 - η / 2) ≤ ((exceptions y H).card : ℝ))).card : ℝ) ≤
        2 * C * (X : ℝ) ^ (1 - η / 2) := by
  classical
  let A := Finset.Icc X (2 * X)
  let u := (H : ℝ) ^ (1 - η / 2)
  let D := A.filter (fun y => u ≤ ((exceptions y H).card : ℝ))
  have hp : 0 < (H : ℝ) := by exact_mod_cast hH
  have hone : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have xp : 0 < (X : ℝ) := by exact_mod_cast hH.trans_le hHX
  have htotal : (D.card : ℝ) * u ≤ (2 * (H : ℝ)) * (C * (X : ℝ) ^ (1 - η)) := calc
    _ = ∑ _y ∈ D, u := by simp
    _ ≤ ∑ y ∈ D, ((exceptions y H).card : ℝ) :=
      Finset.sum_le_sum fun y hy => (Finset.mem_filter.mp hy).2
    _ ≤ ∑ y ∈ A, ((exceptions y H).card : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; positivity)
    _ ≤ ((H : ℝ) + 1) * ((exceptions 0 (3 * X)).card : ℝ) := by
      exact_mod_cast sliding_sum_le X H hHX
    _ ≤ _ := mul_le_mul (by linarith only [hone])
      hglobal (by positivity) (by positivity)
  have hpow := Real.rpow_le_rpow hp.le (show (H : ℝ) ≤ X by exact_mod_cast hHX)
    (show 0 ≤ η / 2 by positivity)
  have hd : (D.card : ℝ) ≤ 2 * C * (X : ℝ) ^ (1 - η) * (H : ℝ) ^ (η / 2) := by
    dsimp [u] at htotal
    rw [Real.rpow_sub hp, Real.rpow_one] at htotal
    have hg := (div_le_iff₀ (Real.rpow_pos_of_pos hp (η / 2))).mp
      (show (D.card : ℝ) * (H : ℝ) / (H : ℝ) ^ (η / 2) ≤ _ by
        simpa only [mul_div_assoc] using htotal)
    apply le_of_mul_le_mul_right (a := (H : ℝ)) _ hp
    linarith only [hg]
  calc
    (D.card : ℝ) ≤ _ := hd
    _ ≤ 2 * C * (X : ℝ) ^ (1 - η) * (X : ℝ) ^ (η / 2) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add xp, show 1 - η + η / 2 = 1 - η / 2 by ring]

-- The weight can be chosen separately for each block. Its convolution
-- vanishes on exceptions because both factors are supported on Chen primes.
noncomputable def pairWeight (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ Finset.range (n + 1), w p * w (n - p)

theorem exceptions_le_deficit (Y B : ℕ) (w main : ℕ → ℝ)
    (hsupp : ∀ p, ¬ chen p → w p = 0) :
    ((exceptions Y B).card : ℝ) ≤
      ∑ n ∈ (Finset.Icc Y (Y + B)).filter (fun n => Nat.mod n 6 = 4),
        (max 0 (1 - pairWeight w n / main n)) ^ 2 := by
  classical
  have hz (n : ℕ) (hn : n ∈ exceptions Y B) : pairWeight w n = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    have hpn := Finset.mem_range.mp hp
    obtain ⟨_, _, hbad⟩ := Finset.mem_filter.mp hn
    by_cases hc : chen p
    · have hq : ¬ chen (n - p) := fun h => hbad ⟨p, n - p, hc, h, by omega⟩
      rw [hsupp _ hq, mul_zero]
    · rw [hsupp _ hc, zero_mul]
  calc
    _ = ∑ n ∈ exceptions Y B, (max 0 (1 - pairWeight w n / main n)) ^ 2 := by
      symm
      calc
        _ = ∑ _n ∈ exceptions Y B, (1 : ℝ) := by
          exact Finset.sum_congr rfl fun n hn => by simp [hz n hn]
        _ = _ := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro n hn
        obtain ⟨hi, hmod, _⟩ := Finset.mem_filter.mp hn
        exact Finset.mem_filter.mpr ⟨hi, hmod⟩
      · intros
        positivity

noncomputable def chenIndicator (p : ℕ) : ℝ := by
  classical
  exact if chen p then 1 else 0

-- At this normalization the input is a lower-tail estimate for the actual
-- representation count, with a single reference level throughout each block.
theorem of_block_deficit {η C : ℝ} (hη : 0 < η) (hη₁ : η < 1) (hC : 0 ≤ C)
    (κ : ℝ) (A : ℕ)
    (T : ℕ) (hbound : ∀ Y B : ℕ, T ≤ Y → Y ≤ 2 * B ^ 2 → B ^ 2 ≤ 4 * Y →
      let M := κ * (Y : ℝ) / (Real.log (Y + 2 : ℝ)) ^ A
      ∑ n ∈ (Finset.Icc Y (Y + B)).filter (fun n => Nat.mod n 6 = 4),
        (max 0 (1 - pairWeight chenIndicator n / M)) ^ 2 ≤ C * (B : ℝ) ^ (1 - η)) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T₀ : ℕ, ∀ X : ℕ, T₀ ≤ X → ∀ H : ℕ,
      X ≤ H ^ 2 → H ≤ X → ((exceptions X H).card : ℝ) ≤ (H : ℝ) ^ (1 - δ) := by
  apply of_square_scale hη hη₁ hC T
  intro Y B hT hY hB
  exact (exceptions_le_deficit Y B chenIndicator
    (fun _ => κ * (Y : ℝ) / (Real.log (Y + 2 : ℝ)) ^ A)
    (fun p hp => by simp [chenIndicator, hp])).trans (hbound Y B hT hY hB)

end Conjectures.Goldbach.ChenWindow
