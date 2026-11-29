import Mathlib
import Conjectures.Cuts.Taske724d7d203de1af512de02c5
import Conjectures.Goldbach.FareyHyperbolaRectangles
import Conjectures.Goldbach.DeepPrimeMovingDiagonal
import Conjectures.Goldbach.FareyCubeSqrtDensityRatio
import Conjectures.QuadraticPrimes.LeventFiniteDftParseval
import Conjectures.Goldbach.FareyInitialSieveLower
import Conjectures.Goldbach.BeaumontScaledDeletionSurvival

namespace Conjectures.Goldbach.ChenWindow

-- Arithmetic tactics recognize the typeclass presentation used by the library lemmas.
private theorem natMod_library (a b : ℕ) : Nat.mod a b = HMod.hMod a b := rfl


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
  change Nat.mod (n - X) B + j * B = n - X at hdiv
  rw [natMod_library] at hdiv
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

private theorem pairWeight_zero_of_exception {Y B n : ℕ} (w : ℕ → ℝ)
    (hsupp : ∀ p, ¬ chen p → w p = 0) (hn : n ∈ exceptions Y B) : pairWeight w n = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro p hp
  have hpn := Finset.mem_range.mp hp
  obtain ⟨_, _, hbad⟩ := Finset.mem_filter.mp hn
  by_cases hc : chen p
  · have hq : ¬ chen (n - p) := fun h => hbad ⟨p, n - p, hc, h, by omega⟩
    rw [hsupp _ hq, mul_zero]
  · rw [hsupp _ hc, zero_mul]

theorem exceptions_le_deficit (Y B : ℕ) (w main : ℕ → ℝ)
    (hsupp : ∀ p, ¬ chen p → w p = 0) :
    ((exceptions Y B).card : ℝ) ≤
      ∑ n ∈ (Finset.Icc Y (Y + B)).filter (fun n => Nat.mod n 6 = 4),
        (max 0 (1 - pairWeight w n / main n)) ^ 2 := by
  classical
  calc
    _ = ∑ n ∈ exceptions Y B, (max 0 (1 - pairWeight w n / main n)) ^ 2 := by
      symm
      calc
        _ = ∑ _n ∈ exceptions Y B, (1 : ℝ) := by
          exact Finset.sum_congr rfl fun n hn => by simp [pairWeight_zero_of_exception w hsupp hn]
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

private def allowed (n d : ℕ) : Finset ℕ :=
  Finset.range d \ {0, (-(2 : ZMod d)).val, Nat.mod n d, Nat.mod (n + 2) d}

private lemma four_classes (n d : ℕ) : d - 4 ≤ (allowed n d).card := by
  have h := Finset.le_card_sdiff ({0, (-(2 : ZMod d)).val, Nat.mod n d, Nat.mod (n + 2) d} : Finset ℕ) (Finset.range d)
  have h4 := @Finset.card_le_four ℕ _ 0 (-(2 : ZMod d)).val (Nat.mod n d) (Nat.mod (n + 2) d)
  simp only [Finset.card_range] at h
  exact (Nat.sub_le_sub_left h4 d).trans h

def siftedPairs (P : Finset ℕ) (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun a => ∀ p ∈ P,
    ¬ p ∣ a ∧ ¬ p ∣ a + 2 ∧ ¬ p ∣ n - a ∧ ¬ p ∣ n - a + 2

private lemma avoids_of_allowed {n p a : ℕ} (han : a ≤ n)
    (h : Nat.mod a p ∈ allowed n p) :
    ¬ p ∣ a ∧ ¬ p ∣ a + 2 ∧ ¬ p ∣ n - a ∧ ¬ p ∣ n - a + 2 := by
  obtain ⟨_, hb⟩ := Finset.mem_sdiff.mp h
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
  obtain ⟨h₀, h₁, h₂, h₃⟩ := hb
  refine ⟨fun hp => h₀ (Nat.mod_eq_zero_of_dvd hp), ?_, ?_, ?_⟩
  · intro hd
    have hz := (ZMod.natCast_eq_zero_iff _ _).2 hd
    push_cast at hz
    have he : (a : ZMod p) = -2 := by linear_combination hz
    exact h₁ ((ZMod.val_natCast p a).symm.trans (congrArg ZMod.val he))
  · intro hd
    have hz := (ZMod.natCast_eq_zero_iff _ _).2 hd
    rw [Nat.cast_sub han, sub_eq_zero] at hz
    exact h₂ (by simpa only [natMod_library,ZMod.val_natCast] using congrArg ZMod.val hz.symm)
  · intro hd
    have hz := (ZMod.natCast_eq_zero_iff _ _).2 hd
    rw [Nat.cast_add, Nat.cast_sub han] at hz
    have he : (a : ZMod p) = ((n + 2 : ℕ) : ZMod p) := by push_cast; linear_combination -hz
    exact h₃ (by simpa only [natMod_library,ZMod.val_natCast] using congrArg ZMod.val he)

private theorem wheel_count (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (n : ℕ) :
    ((n + 1) / (∏ p ∈ P, p)) * (∏ p ∈ P, (allowed n p).card) ≤ (siftedPairs P n).card := by
  classical
  let W := ∏ p ∈ P, p
  have hW : 0 < W := Finset.prod_pos fun p h => (hp p h).pos
  have hne : ∀ p ∈ P, id p ≠ 0 := fun p h => (hp p h).ne_zero
  have hco : Set.Pairwise (P : Set ℕ) (fun x y => (id x).Coprime (id y)) := by
    intro p h₁ q h₂ h
    exact (Nat.coprime_primes (hp p h₁) (hp q h₂)).mpr h
  let R := (p : P) → ↥(allowed n p.1)
  let res (v : R) (p : ℕ) := if h : p ∈ P then (v ⟨p, h⟩).val else 0
  let lift (v : R) := (Nat.chineseRemainderOfFinset (res v) id P hne hco).val
  have hlt (v : R) : lift v < W := Nat.chineseRemainderOfFinset_lt_prod (res v) id hne hco
  have hres (v : R) (p : P) : Nat.mod (lift v) p.val = (v p).val := by
    have e := (Nat.chineseRemainderOfFinset (res v) id P hne hco).property p p.property
    have hl := Finset.mem_range.mp (Finset.mem_sdiff.mp (v p).property).1
    simpa [natMod_library,Nat.ModEq, lift, res, p.property, Nat.mod_eq_of_lt hl] using e
  let enc (i : Fin ((n + 1) / W) × R) := i.1.val * W + lift i.2
  have enc_res (i : Fin ((n + 1) / W) × R) (p : P) :
      Nat.mod (enc i) p.val = (i.2 p).val := by
    have hd : p.val ∣ W := Finset.dvd_prod_of_mem id p.property
    have hz := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hd i.1.val)
    dsimp only [enc]
    rw [natMod_library,Nat.add_mod, hz, Nat.zero_add, Nat.mod_mod]
    exact hres _ _
  have enc_mem (i : Fin ((n + 1) / W) × R) : enc i ∈ siftedPairs P n := by
    have hi := (Nat.le_div_iff_mul_le hW).mp i.1.isLt
    rw [Nat.succ_mul] at hi
    have hl := hlt i.2
    have he : enc i ≤ n := by dsimp only [enc]; omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    intro p hp'
    apply avoids_of_allowed he
    rw [enc_res i ⟨p, hp'⟩]
    exact (i.2 ⟨p, hp'⟩).property
  let f (i : Fin ((n + 1) / W) × R) : ↥(siftedPairs P n) := ⟨enc i, enc_mem i⟩
  have hinj : Function.Injective f := by
    rintro ⟨i, v⟩ ⟨j, w⟩ e
    have E : enc (i, v) = enc (j, w) := congrArg Subtype.val e
    have hv : v = w := by
      funext p
      apply Subtype.ext
      rw [← enc_res (i, v) p, ← enc_res (j, w) p, E]
    subst w
    change i.val * W + lift v = j.val * W + lift v at E
    have hij := Nat.eq_of_mul_eq_mul_right hW (Nat.add_right_cancel E)
    exact Prod.ext (Fin.ext hij) rfl
  have hc := Fintype.card_le_of_injective f hinj
  have cardR : Fintype.card R = ∏ p ∈ P, (allowed n p).card := by
    dsimp only [R]
    rw [Fintype.card_pi]
    simp only [Fintype.card_coe]
    exact Finset.prod_attach P (fun p => (allowed n p).card)
  simpa only [Fintype.card_prod, Fintype.card_fin, cardR, Fintype.card_coe, W] using hc

-- At a prime p at least p - 4 residues remain out of p. The correction
-- compares this worst case with four independent single-residue exclusions.
private noncomputable def correction (p : ℕ) : ℝ :=
  ((p : ℝ) - 4) * (p : ℝ) ^ 3 / ((p : ℝ) - 1) ^ 4

private theorem correction_floor (S : Finset ℕ) (hS : ∀ p ∈ S, 5 ≤ p) :
    (3 / 32 : ℝ) ≤ ∏ p ∈ S, correction p := by
  let G (k : ℕ) : ℝ := 3 * ((k : ℝ) + 4) ^ 3 /
    (32 * ((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3))
  have hall (k : ℕ) : ∏ p ∈ Finset.Icc 5 (k + 4), correction p = G k := by
    induction k with
    | zero => norm_num [G, Finset.Icc_eq_empty_of_lt (by decide : 4 < 5)]
    | succ k ih =>
      rw [show k + 1 + 4 = (k + 4) + 1 by omega,
        Finset.prod_Icc_succ_top (by omega), ih]
      simp only [G, correction, Nat.cast_succ]
      field_simp (disch := first | positivity | linarith [Nat.cast_nonneg (α := ℝ) k])
      ring
  have hc (p : ℕ) (hp : 5 ≤ p) : 0 ≤ correction p ∧ correction p ≤ 1 := by
    have h : (5 : ℝ) ≤ p := by exact_mod_cast hp
    unfold correction
    constructor
    · exact div_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity)
    · apply (div_le_iff₀ (pow_pos (show 0 < (p : ℝ) - 1 by linarith) 4)).mpr
      nlinarith only [sq_nonneg ((p : ℝ) - 1), sq_nonneg (p : ℝ), h]
  let k := S.sup id
  have hs : S ⊆ Finset.Icc 5 (k + 4) := by
    intro p hp
    exact Finset.mem_Icc.mpr ⟨hS _ hp, (Finset.le_sup (f := id) hp).trans (Nat.le_add_right k 4)⟩
  calc
    (3 / 32 : ℝ) ≤ G k := by
      unfold G
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith only [sq_nonneg (k : ℝ), Nat.cast_nonneg (α := ℝ) k]
    _ = _ := (hall k).symm
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_le_one₀ hs
      (fun p hp => (hc p (Finset.mem_Icc.mp hp).1).1)
      (fun p hp _ => (hc p (Finset.mem_Icc.mp hp).1).2)

private theorem large_classes_floor (n : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, 5 ≤ p) :
    (3 / 32 : ℝ) * (∏ p ∈ S, (p : ℝ) * (1 - 1 / (p : ℝ)) ^ 4) ≤
      ∏ p ∈ S, ((allowed n p).card : ℝ) := by
  have hlocal (p : ℕ) (hp : p ∈ S) :
      correction p * ((p : ℝ) * (1 - 1 / (p : ℝ)) ^ 4) ≤ ((allowed n p).card : ℝ) := by
    have hp' := hS p hp
    have h : (5 : ℝ) ≤ p := by exact_mod_cast hp'
    have hbound := four_classes n p
    have h4 : 4 ≤ p := by omega
    have hc : (p : ℝ) - 4 ≤ ((allowed n p).card : ℝ) := by
      exact_mod_cast hbound
    calc
      _ = (p : ℝ) - 4 := by
        dsimp [correction]
        field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]

      _ ≤ _ := hc
  calc
    _ ≤ (∏ p ∈ S, correction p) * (∏ p ∈ S, (p : ℝ) * (1 - 1 / (p : ℝ)) ^ 4) :=
      mul_le_mul_of_nonneg_right (correction_floor S hS) (Finset.prod_nonneg fun p _ => by positivity)
    _ = _ := (Finset.prod_mul_distrib).symm
    _ ≤ _ := by
      apply Finset.prod_le_prod₀ _ hlocal
      intro p hp
      have h : (5 : ℝ) ≤ p := by exact_mod_cast hS p hp
      dsimp [correction]
      exact mul_nonneg (div_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity))
        (by positivity)

-- The bound counts ordered pairs a, n-a in the actual range 0 through n.
-- Every tested prime is excluded from each of a, a+2, n-a and n-a+2.
theorem sifted_pairs_floor (n : ℕ) (hn : Nat.mod n 6 = 4)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p ∧ 5 ≤ p) :
    let W := 6 * ∏ p ∈ S, p
    (((n + 1) / W : ℕ) : ℝ) * (W : ℝ) / 64 *
      (∏ p ∈ S, (1 - 1 / (p : ℝ)) ^ 4) ≤
      ((siftedPairs (insert 2 (insert 3 S)) n).card : ℝ) := by
  classical
  dsimp only
  have h2 : 2 ∉ S := fun h => by have := (hS 2 h).2; omega
  have h3 : 3 ∉ S := fun h => by have := (hS 3 h).2; omega
  have h23 : (2 : ℕ) ∉ insert 3 S := by simp [h2]
  have hp : ∀ p ∈ insert 2 (insert 3 S), Nat.Prime p := by
    intro p h
    simp only [Finset.mem_insert] at h
    rcases h with rfl | rfl | h
    · decide
    · decide
    · exact (hS p h).1
  have hr2 : 1 ∈ allowed n 2 := by
    have he : Nat.mod n 2 = 0 := by simp only [natMod_library] at hn ⊢; omega
    have he' : Nat.mod (n + 2) 2 = 0 := by simp only [natMod_library] at hn ⊢; omega
    simp only [allowed, Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton, he, he', show (-(2 : ZMod 2)).val = 0 by decide]
    decide
  have hr3 : 2 ∈ allowed n 3 := by
    have he : Nat.mod n 3 = 1 := by simp only [natMod_library] at hn ⊢; omega
    have he' : Nat.mod (n + 2) 3 = 0 := by simp only [natMod_library] at hn ⊢; omega
    simp [allowed, he, he', show (-(2 : ZMod 3)).val = 1 by decide]
  have c2 := Finset.card_pos.mpr ⟨1, hr2⟩
  have c3 := Finset.card_pos.mpr ⟨2, hr3⟩
  have h := wheel_count (insert 2 (insert 3 S)) hp n
  simp only [Finset.prod_insert h23, Finset.prod_insert h3, ← Nat.mul_assoc] at h
  let K := (n + 1) / (6 * ∏ p ∈ S, p)
  have hw : K * (∏ p ∈ S, (allowed n p).card) ≤
      (siftedPairs (insert 2 (insert 3 S)) n).card := by
    apply le_trans _ h
    apply Nat.mul_le_mul_right
    exact (Nat.le_mul_of_pos_right K c2).trans (Nat.le_mul_of_pos_right _ c3)
  have hlarge := large_classes_floor n S (fun p h => (hS p h).2)
  rw [Finset.prod_mul_distrib] at hlarge
  calc
    _ = (K : ℝ) * ((3 / 32 : ℝ) * ((∏ p ∈ S, (p : ℝ)) *
        ∏ p ∈ S, (1 - 1 / (p : ℝ)) ^ 4)) := by
      dsimp only [K]
      rw [Nat.cast_mul, Nat.cast_prod]
      push_cast
      ring
    _ ≤ (K : ℝ) * ∏ p ∈ S, ((allowed n p).card : ℝ) :=
      mul_le_mul_of_nonneg_left hlarge (by positivity)
    _ ≤ _ := by rw [← Nat.cast_prod]; exact_mod_cast hw

-- The primorial bound allows a growing cutoff. In this range the result
-- gives a positive lower bound directly in terms of n and z.
theorem sifted_pairs_growing (n z : ℕ) (hn : Nat.mod n 6 = 4) (hz : 4 ≤ z)
    (hnz : 4 ^ z ≤ n + 1) :
    2 * (n + 1) ≤ z ^ 4 * (siftedPairs (Nat.primesLE z) n).card := by
  classical
  let S := (Nat.primesLE z).filter (fun p => 5 ≤ p)
  have hS (p : ℕ) (hp : p ∈ S) : p.Prime ∧ 5 ≤ p :=
    ⟨(Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2, (Finset.mem_filter.mp hp).2⟩
  have hset : insert 2 (insert 3 S) = Nat.primesLE z := by
    ext p
    simp only [S, Finset.mem_insert, Finset.mem_filter, Nat.mem_primesLE]
    constructor
    · rintro (rfl | rfl | h)
      · exact ⟨by omega, by decide⟩
      · exact ⟨by omega, by decide⟩
      · exact h.1
    · intro h
      have hp := h.2.two_le
      by_cases h5 : 5 ≤ p
      · exact Or.inr (Or.inr ⟨h, h5⟩)
      · have h4 : p ≠ 4 := fun e => by subst p; exact (by decide : ¬ Nat.Prime 4) h.2
        omega
  have h2 : 2 ∉ S := fun h => by have := (hS 2 h).2; omega
  have h3 : 3 ∉ S := fun h => by have := (hS 3 h).2; omega
  have hW : primorial z = 6 * ∏ p ∈ S, p := by
    rw [primorial_eq_prod_primesLE, ← hset, Finset.prod_insert (by simp [h2]),
      Finset.prod_insert h3, ← Nat.mul_assoc]
  have hw := (primorial_le_four_pow z).trans hnz
  have hpos := primorial_pos z
  let W := primorial z
  let K := (n + 1) / W
  have htotal : n + 1 ≤ 2 * (K * W) := by
    have hk : 1 ≤ K := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using hw)
    have hk' := Nat.le_mul_of_pos_left W hk
    have hr := Nat.mod_lt (n + 1) hpos
    have he := Nat.mod_add_div' (n + 1) W
    change Nat.mod (n + 1) W < W at hr
    change Nat.mod (n + 1) W + K * W = n + 1 at he
    omega
  have hall (k : ℕ) : (∏ p ∈ Finset.Icc 5 (k + 4), (1 - 1 / (p : ℝ)) ^ 4) =
      (4 / ((k : ℝ) + 4)) ^ 4 := by
    induction k with
    | zero => norm_num [Finset.Icc_eq_empty_of_lt (by decide : 4 < 5)]
    | succ k ih =>
      rw [show k + 1 + 4 = (k + 4) + 1 by omega, Finset.prod_Icc_succ_top (by omega), ih]
      simp only [Nat.cast_succ]
      field_simp
      ring
  have hsub : S ⊆ Finset.Icc 5 z := by
    intro p hp
    exact Finset.mem_Icc.mpr ⟨(hS p hp).2, (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).1⟩
  have hfactor : (4 / (z : ℝ)) ^ 4 ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ)) ^ 4 := by
    have hatt := hall (z - 4)
    have hh : ((z - 4 : ℕ) : ℝ) + 4 = z := by exact_mod_cast Nat.sub_add_cancel hz
    rw [Nat.sub_add_cancel hz, hh] at hatt
    rw [← hatt]
    apply Finset.prod_le_prod_of_subset_of_le_one₀ hsub (fun _ _ => by positivity)
    intro p hp _
    have h5 : (5 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_Icc.mp hp).1
    have hb : 0 ≤ 1 - 1 / (p : ℝ) := by
      apply sub_nonneg.mpr
      exact (div_le_one (by linarith)).mpr (by linarith)
    have hf : 0 ≤ 1 / (p : ℝ) := by positivity
    exact pow_le_one₀ hb (by linarith)
  have hfloor := sifted_pairs_floor n hn S hS
  dsimp only at hfloor
  rw [← hW, hset] at hfloor
  have hcounts : (K : ℝ) * (W : ℝ) / 64 * (4 / (z : ℝ)) ^ 4 ≤
      ((siftedPairs (Nat.primesLE z) n).card : ℝ) :=
    (mul_le_mul_of_nonneg_left hfactor (by positivity)).trans hfloor
  have zpos : 0 < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  rw [div_pow, ← mul_div_assoc] at hcounts
  have hb := (div_le_iff₀ (pow_pos zpos 4)).mp hcounts
  have ht : (n : ℝ) + 1 ≤ 2 * ((K : ℝ) * (W : ℝ)) := by exact_mod_cast htotal
  exact_mod_cast (show 2 * ((n : ℝ) + 1) ≤ (z : ℝ)^4 * ((siftedPairs (Nat.primesLE z) n).card : ℝ) by
    linarith only [ht, hb])

-- Positive integers up to N with a square divisor d^2 and d > R.
def largeSquares (N R : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun m => ∃ d ∈ Finset.Icc (R + 1) N, d ^ 2 ∣ m

private theorem square_tail_step (N a : ℕ) (ha : 0 < a) : N / (a + 1) ^ 2 + N / (a + 1) ≤ N / a := by
  let x := N / (a + 1) ^ 2
  let y := N / (a + 1)
  have hy := Nat.div_mul_le_self N (a + 1)
  have hx : x * (a + 1) ≤ y := by
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos a)).mpr
    rw [Nat.mul_assoc, ← Nat.pow_two]
    exact Nat.div_mul_le_self N ((a + 1) ^ 2)
  apply (Nat.le_div_iff_mul_le ha).mpr
  change (x + y) * a ≤ N
  change y * (a + 1) ≤ N at hy
  nlinarith only [hx, hy]

theorem largeSquares_card (N R : ℕ) (hR : 0 < R) : (largeSquares N R).card ≤ N / R := by
  let d (i : ℕ) := R + i + 1
  let block (i : ℕ) := (Finset.Icc 1 (N / d i ^ 2)).image (fun k => k * d i ^ 2)
  have hcover : largeSquares N R ⊆ (Finset.range N).biUnion block := by
    intro m hm
    obtain ⟨hm₁, e, he, hd⟩ := Finset.mem_filter.mp hm
    obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hm₁
    obtain ⟨he₁, he₂⟩ := Finset.mem_Icc.mp he
    let i := e - (R + 1)
    have hi : i < N := by dsimp [i]; omega
    have heq : d i = e := by dsimp [d, i]; omega
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi,
      Finset.mem_image.mpr ⟨m / e ^ 2, ?_, ?_⟩⟩
    · rw [heq]
      exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h₁ hd) (Nat.pow_pos (by omega : 0 < e)),
        Nat.div_le_div_right h₂⟩
    · rw [heq, Nat.div_mul_cancel hd]
  have hsum (k : ℕ) : (∑ i ∈ Finset.range k, N / (d i) ^ 2) + N / (R + k) ≤ N / R := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have h := square_tail_step N (R + k) (by omega)
      change N / (d k) ^ 2 + N / (R + (k + 1)) ≤ N / (R + k) at h
      omega
  calc
    _ ≤ _ := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    _ ≤ ∑ i ∈ Finset.range N, N / (d i) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.card_image_le.trans (by simp [Nat.card_Icc])
    _ ≤ _ := (Nat.le_add_right _ _).trans (hsum N)

-- Count indices of an increasing sequence whose values land in one fixed interval.
private theorem slope_window_card (S : Finset ℕ) (f : ℕ → ℕ) (A H g : ℕ) (hg : 0 < g)
    (hI : ∀ x ∈ S, f x ∈ Finset.Icc A (A+H))
    (hgap : ∀ x ∈ S, ∀ y ∈ S, x ≤ y → (y-x)*g + f x ≤ f y) :
    S.card ≤ H/g+1 := by
  classical
  by_cases he : S.Nonempty
  · let b := S.min' he
    have hb : b ∈ S := Finset.min'_mem S he
    have hs : S ⊆ Finset.Icc b (b+H/g) := by
      intro x hx
      have hl : b ≤ x := Finset.min'_le S x hx
      have hh := hgap b hb x hx hl
      have ha := (Finset.mem_Icc.mp (hI b hb)).1
      have hh' := (Finset.mem_Icc.mp (hI x hx)).2
      have : x-b ≤ H/g := (Nat.le_div_iff_mul_le hg).mpr (by omega)
      exact Finset.mem_Icc.mpr ⟨hl,by omega⟩
    exact (Finset.card_le_card hs).trans (by rw [Nat.card_Icc,Nat.add_assoc,Nat.add_sub_cancel_left])
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]

-- A large factor and its translate divide m as a product, including repeated factors.
private def largeProducts (N z h : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun m => ∃ d ∈ Finset.Icc (z+1) N, d*(d+h) ∣ m

-- Split products by their smaller factor and by the complementary factor.
private theorem largeProducts_in_window (A H N z D h : ℕ) (hz : 0 < z) (hD : 0 < D) :
    ((Finset.Icc A (A+H)) ∩ largeProducts N z h).card ≤
      H/z + D + (N/D^2)*(H/D+1) := by
  classical
  let I := Finset.Icc A (A+H)
  let prod := fun d : ℕ => d*(d+h)
  let idx := fun i => z+i+1
  let small := fun i => (Finset.Icc 1 N).filter (fun k => k*prod (idx i) ∈ I)
  let big := fun k => (Finset.Icc (D+1) N).filter (fun d => k*prod d ∈ I)
  let B := N/D^2
  have cover : I ∩ largeProducts N z h ⊆
      ((Finset.range D).biUnion (fun i => (small i).image (fun k => k*prod (idx i)))) ∪
      ((Finset.Icc 1 B).biUnion (fun k => (big k).image (fun d => k*prod d))) := by
    intro m hm
    obtain ⟨hI,hS⟩ := Finset.mem_inter.mp hm
    obtain ⟨hN,d,hd,hdiv⟩ := Finset.mem_filter.mp hS
    obtain ⟨hdz,hdN⟩ := Finset.mem_Icc.mp hd
    obtain ⟨hm₁,hmN⟩ := Finset.mem_Icc.mp hN
    obtain ⟨k,hk⟩ := hdiv
    have he : m = k*prod d := by change m = prod d * k at hk; rw [Nat.mul_comm k (prod d)]; exact hk
    have hkpos : 0 < k := by
      cases k with
      | zero => simp only [Nat.zero_mul] at he; omega
      | succ k => omega
    have hkN : k ≤ N := (Nat.le_of_dvd hm₁ (Dvd.intro (prod d) he.symm)).trans hmN
    by_cases h : d ≤ D
    · apply Finset.mem_union_left
      let i := d-(z+1)
      have hi : i < D := by dsimp [i]; omega
      have hi' : idx i = d := by dsimp [idx,i]; omega
      apply Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr hi,?_⟩
      exact Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hkpos,hkN⟩,
        by simpa only [hi',←he] using hI⟩,by rw [hi',←he]⟩
    · have hkB : k ≤ B := (Nat.le_div_iff_mul_le (Nat.pow_pos hD)).mpr (by
        calc k*D^2 ≤ k*prod d := Nat.mul_le_mul_left k (by dsimp [prod]; rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega))
             _ ≤ N := he ▸ hmN)
      apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr ⟨k,Finset.mem_Icc.mpr ⟨hkpos,hkB⟩,?_⟩
      exact Finset.mem_image.mpr ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hdN⟩,
        he ▸ hI⟩,he.symm⟩
  have hs (i : ℕ) : (small i).card ≤ H/(idx i)^2+1 := by
    apply slope_window_card (small i) (fun k => k*prod (idx i)) A H ((idx i)^2) (by dsimp [idx]; positivity)
      (fun k hk => (Finset.mem_filter.mp hk).2)
    intro x _ y _ hxy
    have hd : (idx i)^2 ≤ prod (idx i) := by rw [pow_two]; exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    calc (y-x)*(idx i)^2 + x*prod (idx i) ≤ (y-x)*prod (idx i) + x*prod (idx i) := by gcongr
         _ = y*prod (idx i) := by rw [←Nat.add_mul,Nat.sub_add_cancel hxy]
  have hb (k : ℕ) (hk : k ∈ Finset.Icc 1 B) : (big k).card ≤ H/D+1 := by
    apply slope_window_card (big k) (fun d => k*prod d) A H D hD (fun d hd => (Finset.mem_filter.mp hd).2)
    intro x hx y _ hxy
    have hxD := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).1
    have hk₁ := (Finset.mem_Icc.mp hk).1
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hxy
    simp only [Nat.add_sub_cancel_left]
    have hmult : t*D ≤ t*x := Nat.mul_le_mul_left t (by omega)
    have hmult' : t*x ≤ k*(t*x) := Nat.le_mul_of_pos_left _ hk₁
    dsimp [prod]
    nlinarith only [hmult,hmult',Nat.zero_le (k*t^2),Nat.zero_le (k*t*x),Nat.zero_le (k*t*h)]
  have htel (j : ℕ) : (∑ i ∈ Finset.range j, H/(idx i)^2) + H/(z+j) ≤ H/z := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ]
      have h := square_tail_step H (z+j) (by omega)
      change H/(idx j)^2 + H/(z+(j+1)) ≤ H/(z+j) at h
      omega
  have hsmall : ((Finset.range D).biUnion (fun i => (small i).image (fun k => k*prod (idx i)))).card ≤ H/z+D := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum (fun i _ => Finset.card_image_le.trans (hs i))).trans ?_)
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id,mul_one]
    exact Nat.add_le_add_right ((Nat.le_add_right _ _).trans (htel D)) D
  have hbig : ((Finset.Icc 1 B).biUnion (fun k => (big k).image (fun d => k*prod d))).card ≤ B*(H/D+1) := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum (fun k hk => Finset.card_image_le.trans (hb k hk))).trans ?_)
    simp [Nat.card_Icc]
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hsmall hbig))

-- At square-root window length the bound is uniform in the factor gap.
private theorem product_tail_short (A H N z t h : ℕ) (ht : 0 < t) (htz : t ≤ z)
    (hsize : t^4 ≤ H) (hN : N ≤ 4*H^2) :
    ((Finset.Icc A (A+H)) ∩ largeProducts N z h).card ≤ 50*(H/t) := by
  let D := H/t
  have htH : t ≤ H := (Nat.le_self_pow (by decide : 4 ≠ 0) t).trans hsize
  have hD : 0 < D := Nat.div_pos htH ht
  have hHD : H ≤ (2*t)*D := by
    have hmod := Nat.mod_lt H ht
    have hEq := Nat.mod_add_div H t
    have htD : t ≤ t*D := Nat.le_mul_of_pos_right t hD
    change Nat.mod H t + t*D = H at hEq
    rw [natMod_library] at hEq
    nlinarith only [hmod,hEq,htD]
  have hq : H/D ≤ 2*t := Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self H D).trans hHD) hD
  have hQ : N/D^2 ≤ 16*t^2 := Nat.le_of_mul_le_mul_right (b := 16*t^2) (c := D^2) (by
    have hsq := Nat.pow_le_pow_left hHD 2
    have hc : N ≤ (16*t^2)*D^2 := by nlinarith only [hN,hsq]
    exact (Nat.div_mul_le_self N (D^2)).trans hc) (Nat.pow_pos hD)
  have he : (N/D^2)*(H/D+1) ≤ 48*t^3 := by
    have hh := Nat.mul_le_mul hQ (show H/D+1 ≤ 3*t by omega)
    nlinarith only [hh]
  have h₃ : t^3 ≤ D := (Nat.le_div_iff_mul_le ht).mpr (by simpa only [←pow_succ] using hsize)
  have hzH : H/z ≤ D := Nat.div_le_div_left htz ht
  have hb := largeProducts_in_window A H N z D h (by omega) hD
  exact hb.trans (by change H/z + D + (N/D^2)*(H/D+1) ≤ 50*D; omega)


-- Retain the square case as the zero-gap specialization.
theorem largeSquares_in_window (A H N z D : ℕ) (hz : 0 < z) (hD : 0 < D) :
    ((Finset.Icc A (A+H)) ∩ largeSquares N z).card ≤ H/z + D + (N/D^2)*(H/D+1) := by
  simpa only [largeSquares,largeProducts,Nat.add_zero,pow_two] using largeProducts_in_window A H N z D 0 hz hD

theorem square_tail_short (A H N z t : ℕ) (ht : 0 < t) (htz : t ≤ z)
    (hsize : t^4 ≤ H) (hN : N ≤ 4*H^2) :
    ((Finset.Icc A (A+H)) ∩ largeSquares N z).card ≤ 50*(H/t) := by
  simpa only [largeSquares,largeProducts,Nat.add_zero,pow_two] using product_tail_short A H N z t 0 ht htz hsize hN

def squareCleanPairs (n z : ℕ) : Finset ℕ :=
  let D := largeSquares (n + 2) (2 * z ^ 4)
  (siftedPairs (Nat.primesLE z) n).filter (fun a => a + 2 ∉ D ∧ n - a + 2 ∉ D)

-- Discard large square divisors on both shifted sides. The first and last
-- possible multiples are included in the tail estimate.
theorem sifted_without_large_squares (n z : ℕ) (hn : Nat.mod n 6 = 4) (hz : 4 ≤ z)
    (hnz : 4 ^ z ≤ n + 1) : n ≤ z ^ 4 * (squareCleanPairs n z).card := by
  classical
  let A := siftedPairs (Nat.primesLE z) n
  let R := 2 * z ^ 4
  let D := largeSquares (n + 2) R
  let C := A.filter (fun a => a + 2 ∉ D ∧ n - a + 2 ∉ D)
  let U := A.filter (fun a => a + 2 ∈ D)
  let V := A.filter (fun a => n - a + 2 ∈ D)
  have hu : U.card ≤ D.card := by
    apply Finset.card_le_card_of_injOn (fun a => a + 2)
    · exact fun _ ha => (Finset.mem_filter.mp ha).2
    · intro a _ b _ he
      exact Nat.add_right_cancel he
  have hv : V.card ≤ D.card := by
    apply Finset.card_le_card_of_injOn (fun a => n - a + 2)
    · exact fun _ ha => (Finset.mem_filter.mp ha).2
    · intro a ha b hb he
      change n - a + 2 = n - b + 2 at he
      have ha' := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
      have hb' := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1
      omega
  have cover : A ⊆ C ∪ (U ∪ V) := by
    intro a ha
    by_cases h : a + 2 ∈ D
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, h⟩))
    by_cases h' : n - a + 2 ∈ D
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, h'⟩))
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, h, h'⟩)
  have htotal := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have hbad := Finset.card_union_le U V
  have hd := largeSquares_card (n + 2) R (by dsimp [R]; positivity)
  have hsize : A.card ≤ C.card + 2 * ((n + 2) / R) := by change D.card ≤ _ at hd; omega
  have hmain := sifted_pairs_growing n z hn hz hnz
  change 2 * (n + 1) ≤ z ^ 4 * A.card at hmain
  have hscaled := Nat.mul_le_mul_left (z ^ 4) hsize
  rw [Nat.mul_add] at hscaled
  have ht := Nat.div_mul_le_self (n + 2) R
  change (n + 2) / R * (2 * z ^ 4) ≤ n + 2 at ht
  change n ≤ z ^ 4 * C.card
  nlinarith only [ht, hmain, hscaled]

-- For a survivor of the small-prime sieve, these are two remaining ways
-- for one summand to fail the Chen condition.
abbrev factorLoss (P : Finset ℕ) (a : ℕ) : Prop :=
  (a.minFac.Prime ∧ a.minFac ∉ P ∧ a.minFac ^ 2 ≤ a) ∨
    ((a + 2).minFac ∉ P ∧ (a + 2).minFac ^ 3 ≤ a + 2 ∧
      ¬ Nat.Prime ((a + 2) / (a + 2).minFac))

private theorem factorLoss_of_failure {P : Finset ℕ} {n a : ℕ}
    (h2 : 2 ∈ P) (h3 : 3 ∈ P) (ha : a ∈ siftedPairs P n) (hc : ¬ chen a) :
    factorLoss P a := by
  obtain ⟨_, hs⟩ := Finset.mem_filter.mp ha
  have ha0 : a ≠ 0 := fun e => (hs 2 h2).1 (by simp [e])
  have ha1 : a ≠ 1 := fun e => (hs 3 h3).2.1 (by simp [e])
  by_cases hp : a.Prime
  · have hlen : 3 ≤ (a + 2).primeFactorsList.length := by
      by_contra! h
      exact hc ⟨hp, by omega⟩
    let m := a + 2
    change 3 ≤ m.primeFactorsList.length at hlen
    let r := m.minFac
    have hm : 1 < m := by dsimp [m]; omega
    have hr : r.Prime := Nat.minFac_prime (by omega : m ≠ 1)
    have hd : r ∣ m := Nat.minFac_dvd _
    have hpow : r ^ 3 ≤ m := by
      calc
        r ^ 3 ≤ r ^ m.primeFactorsList.length := Nat.pow_le_pow_right hr.pos hlen
        _ ≤ m.primeFactorsList.prod := by
          apply List.pow_length_le_prod
          intro q hq
          exact Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hq).two_le
            (Nat.mem_primeFactorsList'.mp hq).2.1
        _ = m := Nat.prod_primeFactorsList (by omega)
    refine Or.inr ⟨fun h => (hs r h).2.1 hd, hpow, ?_⟩
    intro hq
    have e := (Nat.perm_primeFactorsList_mul hr.ne_zero hq.ne_zero).length_eq
    rw [Nat.mul_div_cancel' hd, Nat.primeFactorsList_prime hr,
      Nat.primeFactorsList_prime hq] at e
    change m.primeFactorsList.length = 2 at e
    omega
  · exact Or.inl ⟨Nat.minFac_prime ha1, fun h => (hs _ h).1 (Nat.minFac_dvd _),
      Nat.minFac_sq_le_self (Nat.pos_of_ne_zero ha0) hp⟩

private theorem sifted_reflect {P : Finset ℕ} {n a : ℕ} (ha : a ∈ siftedPairs P n) :
    n - a ∈ siftedPairs P n := by
  obtain ⟨hle, hs⟩ := Finset.mem_filter.mp ha
  have he := Finset.mem_range.mp hle
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
  intro p hp
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hs p hp
  rw [Nat.sub_sub_self (by omega : a ≤ n)]
  exact ⟨h₃, h₄, h₁, h₂⟩

-- This compares the sieve model with the actual ordered representation count.
-- The intersection restores the double-counted loss when both summands fail.
theorem sieve_to_chen_count (n : ℕ) (P : Finset ℕ) (h2 : 2 ∈ P) (h3 : 3 ∈ P)
    (A : Finset ℕ) (hA : A ⊆ siftedPairs P n) (hreflect : ∀ a ∈ A, n - a ∈ A) :
    let F := A.filter (factorLoss P)
    (A.card : ℝ) + ((F ∩ F.image (fun a => n - a)).card : ℝ) ≤
      pairWeight chenIndicator n + 2 * (F.card : ℝ) := by
  classical
  let G := (Finset.range (n + 1)).filter fun a => chen a ∧ chen (n - a)
  let F := A.filter (factorLoss P)
  have hG : (G.card : ℝ) = pairWeight chenIndicator n := by
    rw [Finset.card_filter]
    push_cast
    unfold pairWeight
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : chen a <;> by_cases h' : chen (n - a) <;> simp [chenIndicator, h, h']
  have hcover : A ⊆ G ∪ (F ∪ F.image (fun a => n - a)) := by
    intro a ha
    have hr := Finset.mem_range.mp (Finset.mem_filter.mp (hA ha)).1
    by_cases h : chen a
    · by_cases h' : chen (n - a)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, h, h'⟩)
      · have href := hreflect a ha
        apply Finset.mem_union_right
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨n - a, Finset.mem_filter.mpr
          ⟨href, factorLoss_of_failure h2 h3 (hA href) h'⟩, by omega⟩
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨ha, factorLoss_of_failure h2 h3 (hA ha) h⟩))
  have hcard := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have hboth := Finset.card_union_add_card_inter F (F.image (fun a => n - a))
  have hf : (F.image (fun a => n - a)).card ≤ F.card := Finset.card_image_le
  dsimp only
  rw [← hG]
  exact_mod_cast (show A.card + (F ∩ F.image (fun a => n - a)).card ≤ G.card + 2 * F.card by omega)

-- Thus an exceptional target forces a quantitative loss from the growing sieve.
theorem exception_forces_factor_loss {Y B n z : ℕ} (hn : n ∈ exceptions Y B)
    (hz : 4 ≤ z) (hnz : 4 ^ z ≤ n + 1) :
    let P := Nat.primesLE z
    let F := (squareCleanPairs n z).filter (factorLoss P)
    n + z ^ 4 * (F ∩ F.image (fun a => n - a)).card ≤
      z ^ 4 * (2 * F.card) := by
  classical
  let P := Nat.primesLE z
  let F := (squareCleanPairs n z).filter (factorLoss P)
  have h2 : 2 ∈ P := Nat.mem_primesLE.mpr ⟨by omega, by decide⟩
  have h3 : 3 ∈ P := Nat.mem_primesLE.mpr ⟨by omega, by decide⟩
  have hsub : squareCleanPairs n z ⊆ siftedPairs P n := Finset.filter_subset _ _
  have href (a : ℕ) (ha : a ∈ squareCleanPairs n z) : n - a ∈ squareCleanPairs n z := by
    obtain ⟨hbase, hleft, hright⟩ := Finset.mem_filter.mp ha
    have hle := Finset.mem_range.mp (Finset.mem_filter.mp hbase).1
    refine Finset.mem_filter.mpr ⟨sifted_reflect hbase, hright, ?_⟩
    rwa [Nat.sub_sub_self (by omega : a ≤ n)]
  have h := sieve_to_chen_count n P h2 h3 _ hsub href
  dsimp only at h
  rw [pairWeight_zero_of_exception _ (fun p hp => by simp [chenIndicator, hp]) hn, zero_add] at h
  have hh : (squareCleanPairs n z).card + (F ∩ F.image (fun a => n - a)).card ≤ 2 * F.card := by
    exact_mod_cast h
  obtain ⟨_, hmod, _⟩ := Finset.mem_filter.mp hn
  have hmain := sifted_without_large_squares n z hmod hz hnz
  exact (Nat.add_le_add_right hmain _).trans (by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ hh)

-- Doubled weights for switched triples, with prime factors in increasing order.
private def triplePenalty (y : ℕ) : List ℕ → ℕ
  | [a, b, _c] => if y ≤ b then (if y ≤ a then 2 else 1) else 0
  | _ => 0

private theorem triplePenalty_le_two (y : ℕ) (l : List ℕ) : triplePenalty y l ≤ 2 := by
  cases l with
  | nil => simp [triplePenalty]
  | cons a l =>
    cases l with
    | nil => simp [triplePenalty]
    | cons b l =>
      cases l with
      | nil => simp [triplePenalty]
      | cons c l =>
        cases l with
        | nil => by_cases h : y ≤ b <;> by_cases h' : y ≤ a <;> simp [triplePenalty,h,h']
        | cons d l => simp [triplePenalty]

private def smallPrimeCount (y m : ℕ) : ℕ :=
  (m.primeFactors.filter (fun q => q < y)).card

private theorem two_penalties {m N z y : ℕ} (hm : 0 < m) (hN : m ≤ N)
    (hrough : z < m.minFac) (hcut : N < (z + 1) * y ^ 3)
    (hl : 2 < m.primeFactorsList.length) (hsq : m ∉ largeSquares N z) :
    2 ≤ smallPrimeCount y m + triplePenalty y m.primeFactorsList := by
  obtain ⟨a,b,c,r, he⟩ : ∃ a b c r, m.primeFactorsList = a :: b :: c :: r := by
    cases h : m.primeFactorsList with
    | nil => simp [h] at hl
    | cons a s =>
      cases s with
      | nil => simp [h] at hl
      | cons b t =>
        cases t with
        | nil => simp [h] at hl
        | cons c r => exact ⟨a,b,c,r,rfl⟩
  have hprod := Nat.prod_primeFactorsList hm.ne'
  rw [he] at hprod
  have hsort := (Nat.primeFactorsList_sorted m).pairwise
  rw [he] at hsort
  have hab : a ≤ b := (List.pairwise_cons.mp hsort).1 _ (by simp)
  have has : a ∈ m.primeFactorsList := by simp [he]
  have hbs : b ∈ m.primeFactorsList := by simp [he]
  have ha := Nat.mem_primeFactorsList'.mp has
  have haz : z < a := hrough.trans_le (Nat.minFac_le_of_dvd ha.1.two_le ha.2.1)
  have haN := (Nat.le_of_dvd hm ha.2.1).trans hN
  have hmem (q : ℕ) (hq : q ∈ m.primeFactorsList) (hsmall : q < y) :
      q ∈ m.primeFactors.filter (fun d => d < y) :=
    Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hq, hsmall⟩
  rw [he]
  by_cases hb : b < y
  · have hne : a ≠ b := by
      rintro rfl
      apply hsq
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Icc.mpr ⟨hm, hN⟩, a, Finset.mem_Icc.mpr ⟨haz, haN⟩, ?_⟩
      rw [← hprod]
      exact ⟨(c :: r).prod, by simp [pow_two, Nat.mul_assoc]⟩
    have sub : ({a,b} : Finset ℕ) ⊆ m.primeFactors.filter (fun d => d < y) := by
      intro q hq
      rcases Finset.mem_insert.mp hq with e | e
      · exact e ▸ hmem a has (hab.trans_lt hb)
      · exact (Finset.mem_singleton.mp e) ▸ hmem b hbs hb
    have hc := Finset.card_le_card sub
    rw [Finset.card_pair hne] at hc
    exact hc.trans (Nat.le_add_right _ _)
  · have hyb : y ≤ b := by omega
    cases r with
    | nil =>
      by_cases hya : y ≤ a
      · simp [triplePenalty, hyb, hya]
      · have hpos := Finset.card_pos.mpr ⟨a, hmem a has (by omega)⟩
        simp only [triplePenalty, hyb, hya, ↓reduceIte]
        change 0 < (m.primeFactors.filter (fun q => q < y)).card at hpos
        unfold smallPrimeCount
        omega
    | cons d tail =>
      have hrest := (List.pairwise_cons.mp hsort).2
      have hyc := hyb.trans ((List.pairwise_cons.mp hrest).1 c (by simp))
      have hyd := hyb.trans ((List.pairwise_cons.mp hrest).1 d (by simp))
      have ht : 1 ≤ tail.prod := List.one_le_prod (fun q hq =>
        (Nat.prime_of_mem_primeFactorsList
          (show q ∈ m.primeFactorsList by rw [he]; simp [hq])).pos)
      have hlo : (z + 1) * y^3 ≤ (a :: b :: c :: d :: tail).prod := by
        simp only [List.prod_cons]
        calc
          _ = (z + 1) * (y * (y * (y * 1))) := by ring
          _ ≤ _ := Nat.mul_le_mul haz (Nat.mul_le_mul hyb
            (Nat.mul_le_mul hyc (Nat.mul_le_mul hyd ht)))
      omega

-- Divisor-counting minorant following the splitting in Grimmelt and Teräväinen, (3.11).
noncomputable def chenMinorant (N z y p : ℕ) : ℝ :=
  if p.Prime ∧ p + 2 ≤ N ∧ z < (p + 2).minFac then
    1 - ((smallPrimeCount y (p + 2) + triplePenalty y (p + 2).primeFactorsList : ℕ) : ℝ) / 2
  else 0

noncomputable def squareError (N z p : ℕ) : ℝ :=
  if p + 2 ∈ largeSquares N z then 1 else 0

theorem chenMinorant_le (N z y p : ℕ) (hcut : N < (z + 1) * y ^ 3) :
    chenMinorant N z y p ≤ chenIndicator p + squareError N z p := by
  classical
  have ha : 0 ≤ chenIndicator p := by unfold chenIndicator; split <;> norm_num
  have he : 0 ≤ squareError N z p := by unfold squareError; split <;> norm_num
  unfold chenMinorant
  split
  · rename_i hp
    have hle : 1 - ((smallPrimeCount y (p+2) + triplePenalty y (p+2).primeFactorsList : ℕ) : ℝ) / 2 ≤ 1 :=
      sub_le_self _ (by positivity)
    by_cases hc : chen p
    · simpa [chenIndicator, hc] using hle.trans (show 1 ≤ 1 + squareError N z p by linarith)
    by_cases hsq : p + 2 ∈ largeSquares N z
    · simpa [squareError, hsq] using hle.trans (show 1 ≤ chenIndicator p + 1 by linarith)
    · have hl : 2 < (p + 2).primeFactorsList.length := by
        by_contra! hle'
        exact hc ⟨hp.1, hle'⟩
      have hb := two_penalties (by omega : 0 < p + 2) hp.2.1 hp.2.2 hcut hl hsq
      have hb' : (2 : ℝ) ≤ ((smallPrimeCount y (p+2) + triplePenalty y (p+2).primeFactorsList : ℕ) : ℝ) := by
        exact_mod_cast hb
      linarith
  · linarith

-- The support of the square error has the same bound on either side of a sum.
private theorem squareError_sum {N z n : ℕ} (φ : ℕ → ℕ)
    (hi : Set.InjOn φ (Finset.range (n + 1) : Set ℕ)) :
    ∑ p ∈ Finset.range (n + 1), squareError N z (φ p) ≤ ((largeSquares N z).card : ℝ) := by
  classical
  let A := (Finset.range (n + 1)).filter (fun p => φ p + 2 ∈ largeSquares N z)
  have hcard : A.card ≤ (largeSquares N z).card := by
    apply Finset.card_le_card_of_injOn (fun p => φ p + 2)
    · exact fun _ hp => (Finset.mem_filter.mp hp).2
    · intro a ha b hb he
      exact hi (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 (Nat.add_right_cancel he)
  calc
    _ = (A.card : ℝ) := by simp [squareError, A]
    _ ≤ _ := by exact_mod_cast hcard

noncomputable def mixedWeight (u v : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ Finset.range (n + 1), u p * v (n - p)

-- Compare with a nonnegative model using the signed minorant one factor at a time.
theorem chen_model_comparison {N z y : ℕ} (hcut : N < (z + 1) * y ^ 3) (hz : 0 < z)
    (n : ℕ) (M : ℕ → ℝ) (L : ℝ) (hM : ∀ p ≤ n, 0 ≤ M p ∧ M p ≤ L) :
    let e := fun p => chenMinorant N z y p - M p
    pairWeight M n + mixedWeight e chenIndicator n + mixedWeight M e n ≤
      pairWeight chenIndicator n + (1 + L) * ((N / z : ℕ) : ℝ) := by
  classical
  let A := chenIndicator
  let S := chenMinorant N z y
  let E := squareError N z
  let P := Finset.range (n + 1)
  have hA (p : ℕ) : 0 ≤ A p ∧ A p ≤ 1 := by
    dsimp [A, chenIndicator]
    split <;> norm_num
  have hE (p : ℕ) : 0 ≤ E p := by
    dsimp [E, squareError]
    split <;> norm_num
  have hL : 0 ≤ L := (hM 0 n.zero_le).1.trans (hM 0 n.zero_le).2
  have hpwise (p : ℕ) (hp : p ∈ P) :
      M p * M (n-p) + (S p - M p) * A (n-p) + M p * (S (n-p) - M (n-p)) ≤
        A p * A (n-p) + E p + L * E (n-p) := by
    have hp' : p ≤ n := by simpa [P, Nat.lt_succ_iff] using hp
    have hs (k : ℕ) : S k ≤ A k + E k := chenMinorant_le N z y k hcut
    have h₁ := mul_le_mul_of_nonneg_right (hs p) (hA (n-p)).1
    have h₂ := mul_le_mul_of_nonneg_left (hs (n-p)) (hM p hp').1
    have h₃ := mul_le_mul_of_nonneg_left (hA (n-p)).2 (hE p)
    have h₄ := mul_le_mul_of_nonneg_right (hM p hp').2 (hE (n-p))
    linarith only [h₁, h₂, h₃, h₄]
  have hf : ∑ p ∈ P, E p ≤ ((largeSquares N z).card : ℝ) :=
    squareError_sum (fun p => p) (fun _ _ _ _ h => h)
  have hr : ∑ p ∈ P, E (n-p) ≤ ((largeSquares N z).card : ℝ) := by
    apply squareError_sum
    intro a ha b hb he
    have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    change n - a = n - b at he
    omega
  have hsize : ((largeSquares N z).card : ℝ) ≤ ((N / z : ℕ) : ℝ) := by
    exact_mod_cast largeSquares_card N z hz
  have hsums := Finset.sum_le_sum hpwise
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsums
  change (∑ p ∈ P, M p * M (n-p)) + (∑ p ∈ P, (S p - M p) * A (n-p)) +
    (∑ p ∈ P, M p * (S (n-p) - M (n-p))) ≤
    (∑ p ∈ P, A p * A (n-p)) + (1 + L) * ((N / z : ℕ) : ℝ)
  linarith only [hsums, hf.trans hsize, mul_le_mul_of_nonneg_left (hr.trans hsize) hL]

-- Shift the summation variable by U so every translate has full support.
private def shiftedRow (U : ℕ) (u : ℕ → ℝ) (n j : ℕ) : ℝ :=
  if n ≤ j ∧ j ≤ n + U then u (n + U - j) else 0

private def shiftedInput (U : ℕ) (v : ℕ → ℝ) (j : ℕ) : ℝ :=
  if U ≤ j then v (j - U) else 0

def lagSum (U : ℕ) (u : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ q ∈ Finset.range (U - d + 1), u q * u (q + d)

private theorem sum_shifted_weight {n U : ℕ} (hn : n ≤ U) (v u : ℕ → ℝ) :
    ∑ j ∈ Finset.range (2 * U + 1), shiftedInput U v j * shiftedRow U u n j =
      mixedWeight v u n := by
  let I := Finset.Icc U (U+n)
  have sub : I ⊆ Finset.range (2*U+1) := by
    intro j hj
    obtain ⟨_,_⟩ := Finset.mem_Icc.mp hj
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_subset sub]
  · apply Finset.sum_nbij' (fun j => j-U) (fun p => U+p)
    · intro j hj
      obtain ⟨_,_⟩ := Finset.mem_Icc.mp hj
      exact Finset.mem_range.mpr (by omega)
    · intro p hp
      have := Finset.mem_range.mp hp
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j hj
      obtain ⟨_,_⟩ := Finset.mem_Icc.mp hj
      omega
    · intro p _
      omega
    · intro j hj
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hj
      simp only [shiftedInput, shiftedRow, hl, show n ≤ j ∧ j ≤ n + U by omega, and_self, ↓reduceIte]
      rw [show n+U-j = n-(j-U) by omega]
  · intro j _ hj
    change j ∉ Finset.Icc U (U+n) at hj
    simp only [Finset.mem_Icc, not_and] at hj
    by_cases h : U ≤ j
    · simp [shiftedRow, show ¬ (n ≤ j ∧ j ≤ n+U) by have := hj h; omega]
    · simp [shiftedInput, h]

private theorem sum_shifted_sq (U : ℕ) (v : ℕ → ℝ) :
    ∑ j ∈ Finset.range (2*U+1), (shiftedInput U v j)^2 =
      ∑ p ∈ Finset.range (U+1), (v p)^2 := by
  let I := Finset.Icc U (2*U)
  have sub : I ⊆ Finset.range (2*U+1) :=
    fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)
  rw [← Finset.sum_subset sub]
  · apply Finset.sum_nbij' (fun j => j-U) (fun p => U+p)
    · intro j hj
      obtain ⟨_,_⟩ := Finset.mem_Icc.mp hj
      exact Finset.mem_range.mpr (by omega)
    · intro p hp
      have := Finset.mem_range.mp hp
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j hj
      obtain ⟨_,_⟩ := Finset.mem_Icc.mp hj
      omega
    · intro p _
      omega
    · intro j hj
      simp [shiftedInput, (Finset.mem_Icc.mp hj).1]
  · intro j hj h
    have h' : ¬ U ≤ j := fun he => h (Finset.mem_Icc.mpr ⟨he, Nat.le_of_lt_succ (Finset.mem_range.mp hj)⟩)
    simp [shiftedInput, h']

private theorem row_inner_of_le {n m U : ℕ} (h : n ≤ m) (hm : m ≤ U) (u : ℕ → ℝ) :
    ∑ j ∈ Finset.range (2*U+1), shiftedRow U u n j * shiftedRow U u m j =
      lagSum U u (m-n) := by
  let I := Finset.Icc m (n+U)
  have sub : I ⊆ Finset.range (2*U+1) := by
    intro j hj
    obtain ⟨_,_⟩ := Finset.mem_Icc.mp hj
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_subset sub]
  · apply Finset.sum_nbij' (fun j => n+U-j) (fun q => n+U-q)
    · intro j hj
      obtain ⟨_,_⟩ := Finset.mem_Icc.mp hj
      exact Finset.mem_range.mpr (by omega)
    · intro q hq
      have := Finset.mem_range.mp hq
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j hj
      obtain ⟨_,_⟩ := Finset.mem_Icc.mp hj
      omega
    · intro q hq
      have := Finset.mem_range.mp hq
      omega
    · intro j hj
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hj
      simp only [shiftedRow, show n ≤ j ∧ j ≤ n+U by omega, show m ≤ j ∧ j ≤ m+U by omega, and_self, ↓reduceIte]
      rw [show m+U-j = n+U-j+(m-n) by omega]
  · intro j _ hj
    by_cases h' : m ≤ j
    · have hu : ¬ j ≤ n+U := fun e => hj (Finset.mem_Icc.mpr ⟨h',e⟩)
      simp [shiftedRow, hu]
    · simp [shiftedRow, h']

private theorem mixedWeight_comm (v u : ℕ → ℝ) (n : ℕ) :
    mixedWeight v u n = mixedWeight u v n := by
  unfold mixedWeight
  apply Finset.sum_nbij' (fun j => n-j) (fun q => n-q)
  · intro j _
    exact Finset.mem_range.mpr (by omega)
  · intro q _
    exact Finset.mem_range.mpr (by omega)
  · intro j hj
    have := Finset.mem_range.mp hj
    omega
  · intro q hq
    have := Finset.mem_range.mp hq
    omega
  · intro j hj
    have := Finset.mem_range.mp hj
    rw [show n-(n-j) = j by omega, mul_comm]

private theorem sum_lag_row {X H : ℕ} (S : Finset ℕ) (hs : S ⊆ Finset.Icc X (X+H))
    (n : ℕ) (hn : n ∈ S) (u : ℕ → ℝ) (D : ℝ) :
    let U := X+H
    (∑ m ∈ S, ((∑ j ∈ Finset.range (2*U+1), shiftedRow U u n j * shiftedRow U u m j) - D)) ≤
      2 * ∑ d ∈ Finset.range (H+1), max 0 (lagSum U u d - D) := by
  let U := X+H
  let C := fun d => max 0 (lagSum U u d - D)
  have hC (d : ℕ) : 0 ≤ C d := le_max_left _ _
  obtain ⟨hnl,hnu⟩ := Finset.mem_Icc.mp (hs hn)
  have hright (R : Finset ℕ) (hR : R ⊆ S) (hr : ∀ m ∈ R, n ≤ m) :
      ∑ m ∈ R, C (m-n) ≤ ∑ d ∈ Finset.range (H+1), C d := by
    let f := fun m => m-n
    have hi : Set.InjOn f (R : Set ℕ) := by
      intro a ha b hb he
      have := hr a ha
      have := hr b hb
      change a-n = b-n at he
      omega
    rw [← Finset.sum_image (f := C) hi]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro d hd
      obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hd
      have := (Finset.mem_Icc.mp (hs (hR hm))).2
      exact Finset.mem_range.mpr (by dsimp [f]; omega)
    · exact fun d _ _ => hC d
  have hleft (R : Finset ℕ) (hR : R ⊆ S) (hr : ∀ m ∈ R, m ≤ n) :
      ∑ m ∈ R, C (n-m) ≤ ∑ d ∈ Finset.range (H+1), C d := by
    let f := fun m => n-m
    have hi : Set.InjOn f (R : Set ℕ) := by
      intro a ha b hb he
      have := hr a ha
      have := hr b hb
      change n-a = n-b at he
      omega
    rw [← Finset.sum_image (f := C) hi]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro d hd
      obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hd
      have := (Finset.mem_Icc.mp (hs (hR hm))).1
      exact Finset.mem_range.mpr (by dsimp [f]; omega)
    · exact fun d _ _ => hC d
  have he := Finset.sum_filter_add_sum_filter_not S (fun m => n ≤ m)
    (fun m => (∑ j ∈ Finset.range (2*U+1), shiftedRow U u n j * shiftedRow U u m j) - D)
  dsimp only
  change _ ≤ 2 * ∑ d ∈ Finset.range (H+1), C d
  rw [← he, two_mul (∑ d ∈ Finset.range (H+1), C d)]
  apply add_le_add
  · refine (Finset.sum_le_sum (g := fun m => C (m-n)) ?_).trans
      (hright _ (Finset.filter_subset _ _) (fun _ hm => (Finset.mem_filter.mp hm).2))
    intro m hm
    obtain ⟨hm,hle⟩ := Finset.mem_filter.mp hm
    rw [row_inner_of_le hle (Finset.mem_Icc.mp (hs hm)).2]
    exact le_max_right _ _
  · refine (Finset.sum_le_sum (g := fun m => C (n-m)) ?_).trans
      (hleft _ (Finset.filter_subset _ _) (fun _ hm => Nat.le_of_not_ge (Finset.mem_filter.mp hm).2))
    intro m hm
    obtain ⟨hm,hle⟩ := Finset.mem_filter.mp hm
    simp_rw [mul_comm (shiftedRow U u n _)]
    rw [row_inner_of_le (Nat.le_of_not_ge hle) hnu]
    exact le_max_right _ _

-- Sum over arbitrary targets in the window before applying Cauchy-Schwarz.
theorem mixed_sum_sq_le_lags {X H : ℕ} (S : Finset ℕ) (hs : S ⊆ Finset.Icc X (X+H))
    (v u : ℕ → ℝ) (D : ℝ) :
    (∑ n ∈ S, mixedWeight v u n)^2 ≤
      (∑ p ∈ Finset.range (X+H+1), (v p)^2) * S.card *
        (S.card * D + 2 * ∑ d ∈ Finset.range (H+1), max 0 (lagSum (X+H) u d - D)) := by
  let U := X+H
  let J := Finset.range (2*U+1)
  let R := shiftedRow U u
  let V := shiftedInput U v
  have hsum : ∑ n ∈ S, mixedWeight v u n = ∑ j ∈ J, V j * ∑ n ∈ S, R n j := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun n hn => (sum_shifted_weight (Finset.mem_Icc.mp (hs hn)).2 v u).symm
  have hgram : ∑ j ∈ J, (∑ n ∈ S, R n j)^2 =
      ∑ n ∈ S, ∑ m ∈ S, ∑ j ∈ J, R n j * R m j := by
    simp only [pow_two, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hh : ∑ j ∈ J, (∑ n ∈ S, R n j)^2 ≤
      (S.card : ℝ) * (S.card * D + 2 * ∑ d ∈ Finset.range (H+1), max 0 (lagSum U u d - D)) := by
    rw [hgram]
    have hr (n : ℕ) (hn : n ∈ S) :
        ∑ m ∈ S, (∑ j ∈ J, R n j * R m j) ≤
          S.card * D + 2 * ∑ d ∈ Finset.range (H+1), max 0 (lagSum U u d - D) := by
      have hc := sum_lag_row S hs n hn u D
      simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hc
      exact (sub_le_iff_le_add.mp hc).trans_eq (add_comm _ _)
    simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hr
  have hv : ∑ j ∈ J, (V j)^2 = ∑ p ∈ Finset.range (U+1), (v p)^2 := sum_shifted_sq U v
  rw [hsum, mul_assoc]
  have hill := Finset.sum_mul_sq_le_sq_mul_sq J V (fun j => ∑ n ∈ S, R n j)
  rw [hv] at hill
  exact hill.trans (mul_le_mul_of_nonneg_left hh (Finset.sum_nonneg fun _ _ => sq_nonneg _))

-- Bound the true exceptional count by correlations of just the signed sieve error.
theorem chen_exceptions_le_lags (X H N z y : ℕ) (M : ℕ → ℝ) (L K D : ℝ)
    (hcut : N < (z+1)*y^3) (hz : 0 < z) (hK : 0 ≤ K)
    (hM : ∀ p ≤ X+H, 0 ≤ M p ∧ M p ≤ L)
    (hmain : ∀ n ∈ Finset.Icc X (X+H), Nat.mod n 6 = 4 →
      K + (1+L)*((N/z : ℕ) : ℝ) ≤ pairWeight M n) :
    let u := fun p => chenMinorant N z y p - M p
    let V := ∑ p ∈ Finset.range (X+H+1), (chenIndicator p+M p)^2
    ((exceptions X H).card : ℝ)*(K^2 - V*D) ≤
      (∑ p ∈ Finset.range (X+H+1), (chenIndicator p+M p)^2) *
        (2*∑ d ∈ Finset.range (H+1), max 0 (lagSum (X+H) u d - D)) := by
  classical
  let u := fun p => chenMinorant N z y p - M p
  let v := fun p => chenIndicator p + M p
  let S := exceptions X H
  have hs : S ⊆ Finset.Icc X (X+H) := Finset.filter_subset _ _
  have hneg (n : ℕ) (hn : n ∈ S) : K ≤ -(mixedWeight v u n) := by
    have hii := chen_model_comparison hcut hz n M L (fun p hp => hM p (hp.trans (Finset.mem_Icc.mp (hs hn)).2))
    have hzero := pairWeight_zero_of_exception chenIndicator (fun p hp => by simp [chenIndicator, hp]) hn
    have hbase := hmain n (hs hn) (Finset.mem_filter.mp hn).2.1
    change pairWeight M n + mixedWeight u chenIndicator n + mixedWeight M u n ≤ _ at hii
    rw [hzero, zero_add, mixedWeight_comm u chenIndicator] at hii
    have heq : mixedWeight v u n = mixedWeight chenIndicator u n + mixedWeight M u n := by
      simp [mixedWeight, v, add_mul, Finset.sum_add_distrib]
    linarith only [hii, hbase, heq]
  have htot : (S.card : ℝ) * K ≤ -(∑ n ∈ S, mixedWeight v u n) := by
    simpa using Finset.sum_le_sum hneg
  let V := ∑ p ∈ Finset.range (X+H+1), (v p)^2
  let B := 2 * ∑ d ∈ Finset.range (H+1), max 0 (lagSum (X+H) u d - D)
  have hadj : (∑ n ∈ S, mixedWeight v u n)^2 ≤ V * S.card * (S.card * D + B) :=
    mixed_sum_sq_le_lags S hs v u D
  change (S.card : ℝ)*(K^2 - V*D) ≤ V * B
  have hsq := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hK) htot 2
  rw [neg_sq] at hsq
  by_cases hcard : S.card = 0
  · have hv : 0 ≤ V := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hb : 0 ≤ B := mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ => le_max_left _ _))
    simpa [hcard] using mul_nonneg hv hb
  have hcp : 0 < (S.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hcard
  apply (le_of_mul_le_mul_right ?_ hcp : _ ≤ _)
  nlinarith only [hsq.trans hadj]


-- Each subset in the Brun expansion imposes one set of residues per prime.
private theorem simultaneous_modEq (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    {a b : ℕ} (h : ∀ p ∈ P, a ≡ b [MOD p]) : a ≡ b [MOD ∏ p ∈ P, p] := by
  induction P using Finset.induction_on with
  | empty => simp [Nat.ModEq, Nat.mod_one]
  | insert p T hne ih =>
    have hT (q : ℕ) (hq : q ∈ T) := hp q (Finset.mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ T, q) := Nat.coprime_prod_right_iff.mpr
      (fun q hq => (Nat.coprime_primes (hp p (Finset.mem_insert_self _ _)) (hT q hq)).mpr
        (fun e => hne (e ▸ hq)))
    rw [Finset.prod_insert hne]
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
      ⟨h p (Finset.mem_insert_self _ _), ih hT (fun q hq => h q (Finset.mem_insert_of_mem hq))⟩

private theorem roots_per_period (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (F : ℕ → Finset ℕ) (hF : ∀ p ∈ P, F p ⊆ Finset.range p) :
    ((Finset.range (∏ p ∈ P, p)).filter fun a => ∀ p ∈ P, Nat.mod a p ∈ F p).card =
      ∏ p ∈ P, (F p).card := by
  classical
  let W := ∏ p ∈ P, p
  let A := (Finset.range W).filter (fun a => ∀ p ∈ P, Nat.mod a p ∈ F p)
  let R := (p : P) → ↥(F p.val)
  let f (a : A) (p : P) : ↥(F p.val) :=
    ⟨Nat.mod a.val p.val, (Finset.mem_filter.mp a.property).2 p.val p.property⟩
  have hi : Function.Injective f := by
    intro a b h
    have he := simultaneous_modEq P hp (fun p h => congrArg Subtype.val (congrFun ‹f a = f b› ⟨p,h⟩))
    apply Subtype.ext
    have ha := Finset.mem_range.mp (Finset.mem_filter.mp a.property).1
    have hb := Finset.mem_range.mp (Finset.mem_filter.mp b.property).1
    change Nat.mod a.val W = Nat.mod b.val W at he
    simpa only [natMod_library,Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using he
  have hs : Function.Surjective f := by
    intro t
    let res (p : ℕ) := if h : p ∈ P then (t ⟨p,h⟩).val else 0
    have hne (p : ℕ) (h : p ∈ P) : id p ≠ 0 := (hp p h).ne_zero
    have hco : Set.Pairwise (P : Set ℕ) (fun x y => (id x).Coprime (id y)) :=
      fun _ hx _ hy he => (Nat.coprime_primes (hp _ hx) (hp _ hy)).mpr he
    let c := Nat.chineseRemainderOfFinset res id P hne hco
    have hc : c.val < W := Nat.chineseRemainderOfFinset_lt_prod res id hne hco
    have hr (p : P) : Nat.mod c.val p.val = (t p).val := by
      have h := c.property p.val p.property
      have hl := Finset.mem_range.mp (hF _ p.property (t p).property)
      simpa [natMod_library,Nat.ModEq, res, p.property, Nat.mod_eq_of_lt hl] using h
    have ha : c.val ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc,
      fun p h => (hr ⟨p,h⟩) ▸ (t ⟨p,h⟩).property⟩
    exact ⟨⟨c.val,ha⟩, funext (fun p => Subtype.ext (hr p))⟩
  have hc := Fintype.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)
  simp only [Fintype.card_coe, Fintype.card_pi] at hc
  exact hc.trans (Finset.prod_attach P (fun p => (F p).card))

private theorem periodic_count_error (Q : ℕ → Prop) [DecidablePred Q] {W : ℕ}
    (hW : 0 < W) (hper : ∀ k, Q (k+W) = Q k) (x : ℕ) :
    |(Nat.count Q x : ℝ) - (x : ℝ) * Nat.count Q W / W| ≤ W := by
  have blocks (a b : ℕ) : Nat.count Q (b+a*W) = Nat.count Q b + a*Nat.count Q W := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, Nat.count_add']
      simp_rw [show ∀ k, Q (k+W) = Q k from hper]
      rw [ih, Nat.succ_mul, Nat.add_assoc]
  have hd : Nat.mod x W + (x/W)*W = x := by simpa only [natMod_library,Nat.mul_comm W] using Nat.mod_add_div x W
  have hb := blocks (x/W) (Nat.mod x W)
  rw [hd] at hb
  have hb' : (Nat.count Q x : ℝ) = Nat.count Q (Nat.mod x W) + ((x/W:ℕ):ℝ)*Nat.count Q W := by exact_mod_cast hb
  have hd' : (x:ℝ) = ((Nat.mod x W:ℕ):ℝ) + ((x/W:ℕ):ℝ)*W := by exact_mod_cast hd.symm
  have hwpos : (0 : ℝ) < W := by exact_mod_cast hW
  have htail : (Nat.count Q (Nat.mod x W) : ℝ) ≤ W := by
    exact_mod_cast (Nat.count_le Q).trans (Nat.mod_lt _ hW).le
  have hz : 0 ≤ ((Nat.mod x W : ℕ):ℝ)/W * Nat.count Q W := by positivity
  have hfrac : ((Nat.mod x W : ℕ):ℝ)/W ≤ 1 :=
    (div_le_one hwpos).mpr (by exact_mod_cast (Nat.mod_lt x hW).le)
  have hm : ((Nat.mod x W : ℕ):ℝ)/W * Nat.count Q W ≤ W := by
    have h := mul_le_mul_of_nonneg_right hfrac (by positivity : 0 ≤ (Nat.count Q W : ℝ))
    have h' : (Nat.count Q W : ℝ) ≤ W := by exact_mod_cast (Nat.count_le Q : Nat.count Q W ≤ W)
    linarith
  have hmain : (x : ℝ) * Nat.count Q W / W =
      ((x/W:ℕ):ℝ)*Nat.count Q W + ((Nat.mod x W : ℕ):ℝ)/W * Nat.count Q W := by
    conv_lhs => rw [hd']
    field_simp
    ring
  rw [hb',hmain,abs_le]
  constructor <;> linarith [show 0 ≤ (Nat.count Q (Nat.mod x W) : ℝ) by positivity]

private theorem squarefree_root_round (x : ℕ) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (F : ℕ → Finset ℕ) (hF : ∀ p ∈ P, F p ⊆ Finset.range p) :
    |(((Finset.range x).filter fun a => ∀ p ∈ P, Nat.mod a p ∈ F p).card : ℝ) -
      (x : ℝ) * ∏ p ∈ P, ((F p).card : ℝ) / p| ≤ ((∏ p ∈ P, p : ℕ) : ℝ) := by
  classical
  let W := ∏ p ∈ P, p
  let Q := fun a : ℕ => ∀ p ∈ P, Nat.mod a p ∈ F p
  have hW : 0 < W := Finset.prod_pos (fun p h => (hp p h).pos)
  have per : ∀ k, Q (k+W) = Q k := by
    intro a
    apply propext
    have he (p : ℕ) (h : p ∈ P) : Nat.mod (a+W) p = Nat.mod a p := by
      have hd : p ∣ W := Finset.dvd_prod_of_mem id h
      simp only [natMod_library]
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.add_zero, Nat.mod_mod]
    exact ⟨fun h p hp => he p hp ▸ h p hp, fun h p hp => (he p hp).symm ▸ h p hp⟩
  have hb := periodic_count_error Q hW per x
  have hr : Nat.count Q W = ∏ p ∈ P, (F p).card := by
    rw [Nat.count_eq_card_filter_range]
    exact roots_per_period P hp F hF
  rw [hr, Nat.count_eq_card_filter_range] at hb
  simpa only [W, Q, Finset.prod_div_distrib, Nat.cast_prod, mul_div_assoc] using hb



-- The selections in the Brun expansion have distinct squarefree products.
private theorem brun_round {m : ℕ} (A : Fin m → Finset ℕ) (k : Fin m → ℕ)
    (hp : ∀ j p, p ∈ A j → p.Prime) (hd : Pairwise (fun j l => Disjoint (A j) (A l)))
    (F : ℕ → Finset ℕ) (hF : ∀ p, F p ⊆ Finset.range p) (W x : ℕ)
    (hsup : ∀ f ∈ ErdosStraus.BrunHooley.choices A k,
      ErdosStraus.BrunHooley.selectedProduct f ≤ W) :
    let w := fun p => ((F p).card : ℝ) / p
    ∃ E : ℝ, ((ErdosStraus.BrunHooley.choices A k).card : ℝ)*E ≤ (W : ℝ)^2 ∧
      ∀ f ∈ ErdosStraus.BrunHooley.choices A k,
        |ErdosStraus.RoughEstimates.intersectionCount (Finset.range x) (fun p a => Nat.mod a p ∈ F p)
          (ErdosStraus.BrunHooley.selected f) - (x:ℝ)*∏ j, ∏ p ∈ f j, w p| ≤ E := by
  classical
  open ErdosStraus.BrunHooley in
  have hc := choices_card_le_of_product_le A hp hd k W hsup
  refine ⟨W, ?_, ?_⟩
  · rw [sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _)
  · intro f hf
    open ErdosStraus.BrunHooley in
    have hpr := selected_primes hp hf
    have h := squarefree_root_round x _ hpr F (fun p _ => hF p)
    have hdis : (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint f := by
      intro i _ j _ hij
      exact Disjoint.mono ((ErdosStraus.BrunHooley.mem_choices.mp hf i).1)
        ((ErdosStraus.BrunHooley.mem_choices.mp hf j).1) (hd hij)
    unfold ErdosStraus.BrunHooley.selected at h
    rw [Finset.prod_biUnion hdis] at h
    have hW : (∏ p ∈ Finset.univ.biUnion f, p) ≤ W := hsup f hf
    have hW' : ((∏ p ∈ Finset.univ.biUnion f, p : ℕ) : ℝ) ≤ W := by exact_mod_cast hW
    unfold ErdosStraus.RoughEstimates.intersectionCount ErdosStraus.BrunHooley.selected
    convert! h.trans hW' using 5
    ext a
    simp

private noncomputable def brunLoss (K : ℕ) : ℝ := Real.exp 112 / 2^(2*K)

private theorem four_class_tail {m : ℕ} (K : ℕ) (P : Fin m → Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ j p, p ∈ P j → 0 ≤ w p) (hmass : ∀ j, ∑ p ∈ P j, w p ≤ 16)
    (hprod : ∀ j, Real.exp (-80) ≤ ∏ p ∈ P j, (1-w p)) :
    (∑ j : Fin m, ((∑ p ∈ P j, w p)^(2*FareyBrun.rank K j.val+1) /
      ((2*FareyBrun.rank K j.val+1).factorial : ℝ)) / (∏ p ∈ P j, (1-w p))) ≤ brunLoss K := by
  let d := fun j : ℕ => 2*FareyBrun.rank K j+1
  let t := fun k : ℕ => (32:ℝ)^k/(k.factorial:ℝ)
  have hi : Function.Injective d := by intro a b he; dsimp [d,FareyBrun.rank] at he; omega
  have hpoint (j : Fin m) :
      ((∑ p ∈ P j, w p)^(d j.val)/((d j.val).factorial : ℝ)) / (∏ p ∈ P j, (1-w p)) ≤
        (Real.exp 80 / 2^(2*K))*t (d j.val) := by
    have hpow := pow_le_pow_left₀ (Finset.sum_nonneg (fun p hp => hw j p hp)) (hmass j) (d j.val)
    have hf : (0:ℝ) < (d j.val).factorial := by positivity
    have hfrac := div_le_div_of_nonneg_right hpow hf.le
    refine (div_le_div₀ (by positivity : 0 ≤ (16:ℝ)^(d j.val)/((d j.val).factorial : ℝ))
      hfrac (Real.exp_pos _) (hprod j)).trans ?_
    have hk : 2*K ≤ d j.val := by dsimp [d,FareyBrun.rank]; omega
    have h2 := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk
    dsimp [t]
    rw [show (32:ℝ) = 2*16 by norm_num, mul_pow, Real.exp_neg, div_inv_eq_mul]
    field_simp
    exact h2
  have hseries : ∑ j : Fin m, t (d j.val) ≤ Real.exp 32 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => t (d j))]
    rw [←Finset.sum_image (f := t) (g := d) (fun a _ b _ h => hi h)]
    have hsub : (Finset.range m).image d ⊆ Finset.range (d m + 1) := by
      rintro k hk
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
      have := Finset.mem_range.mp hj
      exact Finset.mem_range.mpr (by dsimp [d,FareyBrun.rank]; omega)
    exact (Finset.sum_le_sum_of_subset_of_nonneg (f := t) hsub
      (fun _ _ _ => by dsimp [t]; positivity)).trans (Real.sum_le_exp_of_nonneg (by norm_num) _)
  refine (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hpoint j)).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hseries (by positivity)).trans_eq ?_
  unfold brunLoss
  rw [show (112:ℝ) = 80+32 by norm_num,Real.exp_add]
  ring

-- A finite sieve on an arbitrary family of at most four forbidden residues at each prime.
set_option maxHeartbeats 600000 in
theorem brun_four_residues_bounds (z x K : ℕ) (hz : 2 ≤ z) (F : ℕ → Finset ℕ)
    (hF : ∀ p, F p ⊆ Finset.range p)
    (hfour : ∀ p, (F p).card ≤ 4)
    (hlocal : ∀ p ∈ Nat.primesLE z, 5*(F p).card ≤ 4*p) :
    let w := fun p => ((F p).card : ℝ) / p
    let W := z^(8*(K+2))
    (x:ℝ)*(∏ p ∈ Nat.primesLE z, (1-w p))*(1-brunLoss K*Real.exp (brunLoss K)) -
      (1+2*(FareyBrun.blockCount z : ℝ))*(W:ℝ)^2 ≤
        (((Finset.range x).filter (fun a => ∀ p ∈ Nat.primesLE z, Nat.mod a p ∉ F p)).card : ℝ) ∧
    (((Finset.range x).filter (fun a => ∀ p ∈ Nat.primesLE z, Nat.mod a p ∉ F p)).card : ℝ) ≤
      (x:ℝ)*(∏ p ∈ Nat.primesLE z, (1-w p))*Real.exp (brunLoss K) + (W:ℝ)^2 := by
  classical
  let m := FareyBrun.blockCount z
  let P := fun j : Fin m => FareyBrun.blocks 1 z j.val
  let w := fun p : ℕ => ((F p).card : ℝ) / p
  let W := z^(8*(K+2))
  have hall : FareyBrun.good 1 z = Nat.primesLE z := by
    ext p
    simp only [FareyBrun.good, FareyBrun.primes, Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE]
    constructor
    · exact fun h => ⟨h.1.1.2,h.1.2⟩
    · rintro ⟨hle,hp⟩
      exact ⟨⟨⟨hp.two_le,hle⟩,hp⟩, hp.not_dvd_one⟩
  have cover : Finset.univ.biUnion P = Nat.primesLE z := (FareyBrun.block_cover 1 z hz).trans hall
  have hP (j : Fin m) {p : ℕ} (hp : p ∈ P j) : p ∈ Nat.primesLE z :=
    cover ▸ Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hp⟩
  have hpr (j : Fin m) (p : ℕ) (hp : p ∈ P j) := (Nat.mem_primesLE.mp (hP j hp)).2
  have hd : Pairwise (fun i j => Disjoint (P i) (P j)) := FareyBrun.block_disjoint 1 z hz
  have hw (j : Fin m) (p : ℕ) (hp : p ∈ P j) : 0 ≤ w p ∧ w p ≤ 4/5 := by
    refine ⟨by dsimp [w]; positivity, ?_⟩
    have hp0 : (0:ℝ) < p := by exact_mod_cast (hpr j p hp).pos
    have h := hlocal p (hP j hp)
    dsimp [w]
    rw [div_le_div_iff₀ hp0 (by norm_num : (0:ℝ) < 5)]
    exact_mod_cast (show (F p).card*5 ≤ 4*p by simpa [Nat.mul_comm 5] using h)
  have hmass (j : Fin m) : ∑ p ∈ P j, w p ≤ 16 := by
    have h : ∑ p ∈ P j, w p ≤ ∑ p ∈ P j, 2*(2/(p:ℝ)) := by
      apply Finset.sum_le_sum
      intro p _
      dsimp [w]
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact_mod_cast hfour p
    rw [←Finset.mul_sum] at h
    linarith only [h, FareyBrun.block_mass 1 z j.val hz]
  have hprod (j : Fin m) : Real.exp (-80) ≤ ∏ p ∈ P j, (1-w p) := by
    calc
      _ ≤ Real.exp (∑ p ∈ P j, (-5)*w p) := by
        rw [←Finset.mul_sum]; exact Real.exp_le_exp.mpr (by linarith only [hmass j])
      _ = _ := Real.exp_sum _ _
      _ ≤ _ := by
        apply Finset.prod_le_prod₀ (fun p _ => (Real.exp_pos _).le)
        intro p hp
        have ⟨hlo,hhi⟩ := hw j p hp
        have hv : 0 < 1-w p := by linarith
        have hinv : (1-w p)⁻¹ ≤ 5 := by rw [inv_eq_one_div,div_le_iff₀ hv]; linarith
        have can := inv_mul_cancel₀ hv.ne'
        have h := Real.one_sub_inv_le_log_of_pos hv
        apply (Real.le_log_iff_exp_le hv).mp
        nlinarith only [h, can, mul_le_mul_of_nonneg_right hinv hlo]
  have hround (k : Fin m → ℕ) (hk : ∀ j, k j ≤ 2*FareyBrun.rank K j.val+1) :=
    brun_round P k hpr hd F hF W x (fun f hf => by
      have h := FareyBrun.rank_support K P hd (by exact_mod_cast (by omega : 1 ≤ z) : (1:ℝ) ≤ z)
        (fun j p hp => (Finset.mem_filter.mp hp).2.2) k hk hf
      exact_mod_cast h)
  have hh := FareyBrun.finite_block_lower (Finset.range x) P (fun p a => Nat.mod a p ∈ F p)
    (fun j => FareyBrun.rank K j.val) w (x:ℝ) ((W:ℝ)^2) (brunLoss K)
    (Nat.cast_nonneg _) (fun j p hp => ⟨(hw j p hp).1,lt_of_le_of_lt (hw j p hp).2 (by norm_num)⟩)
    (four_class_tail K P w (fun j p hp => (hw j p hp).1) hmass hprod) hround
  have hV : (∏ j, ∏ p ∈ P j, (1-w p)) = ∏ p ∈ Nat.primesLE z, (1-w p) := by
    rw [←cover,Finset.prod_biUnion]
    exact hd.set_pairwise _
  rw [hV,Fintype.card_fin] at hh
  constructor
  · dsimp only
    rw [mul_assoc (x:ℝ)]
    apply hh.trans
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro a ha
    simp only [Finset.mem_filter] at ha
    obtain ⟨hr,hf⟩ := ha
    refine Finset.mem_filter.mpr ⟨hr,?_⟩
    intro p hp
    rw [←cover] at hp
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hp
    exact hf j p hj
  · let r := fun j : Fin m => FareyBrun.rank K j.val
    let k := fun j => 2*r j
    obtain ⟨E,hE,hre⟩ := hround k (fun j => Nat.le_succ _)
    let hit := fun p a : ℕ => Nat.mod a p ∈ F p
    let empirical := ∑ a ∈ Finset.range x, FareyBrun.box P (fun p => @ite ℝ (hit p a) (Classical.propDecidable _) 1 0) k
    have hbox : |empirical - x*FareyBrun.box P w k| ≤ (W:ℝ)^2 :=
      (FareyBrun.box_mean (Finset.range x) P hit k w x E hre).trans hE
    have hstep : (∑ a ∈ Finset.range x,
        if ∀ p ∈ Nat.primesLE z, Nat.mod a p ∉ F p then (1:ℝ) else 0) ≤ empirical := by
      apply Finset.sum_le_sum
      intro a _
      have hi := ErdosStraus.BrunHooley.sift_indicator_le_weight P (fun p => hit p a) r
      have he : (∀ p ∈ Nat.primesLE z, Nat.mod a p ∉ F p) ↔ (∀ j p, p ∈ P j → ¬hit p a) := by
        constructor
        · exact fun h j p hp => h p (hP j hp)
        · intro h p hp
          rw [←cover] at hp
          obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hp
          exact h j p hj
      have hid : (if ∀ p ∈ Nat.primesLE z, Nat.mod a p ∉ F p then (1:ℝ) else 0) =
          (if ∀ j p, p ∈ P j → ¬hit p a then (1:ℝ) else 0) := by
        split_ifs with h₁ h₂ h₃
        · rfl
        · exact (h₂ (he.mp h₁)).elim
        · exact (h₁ (he.mpr h₃)).elim
        · rfl
      apply hid.le.trans
      convert! hi using 1
      congr 1
    have hpositive : 0 ≤ ∏ j, ∏ p ∈ P j, (1-w p) := Finset.prod_nonneg
      (fun j _ => Finset.prod_nonneg (fun p hp => sub_nonneg.mpr ((hw j p hp).2.trans (by norm_num))))
    have hinc := ErdosStraus.BrunHooley.product_truncation_upper P w
      (fun j p hp => ⟨(hw j p hp).1, lt_of_le_of_lt (hw j p hp).2 (by norm_num)⟩) r
    have hmodel : FareyBrun.box P w k ≤ (∏ p ∈ Nat.primesLE z, (1-w p))*Real.exp (brunLoss K) := by
      rw [← hV]
      exact hinc.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (four_class_tail K P w (fun j p hp => (hw j p hp).1) hmass hprod)) hpositive)
    have hcount : ((((Finset.range x).filter (fun a => ∀ p ∈ Nat.primesLE z, Nat.mod a p ∉ F p)).card) : ℝ) ≤ empirical := by
      simpa only [Finset.sum_boole] using hstep
    dsimp only
    linarith only [hcount,(abs_le.mp hbox).2,mul_le_mul_of_nonneg_left hmodel (Nat.cast_nonneg x)]

theorem brun_four_residues (z x K : ℕ) (hz : 2 ≤ z) (F : ℕ → Finset ℕ)
    (hF : ∀ p, F p ⊆ Finset.range p)
    (hfour : ∀ p, (F p).card ≤ 4)
    (hlocal : ∀ p ∈ Nat.primesLE z, 5*(F p).card ≤ 4*p) :
    let w := fun p => ((F p).card : ℝ) / p
    let W := z^(8*(K+2))
    (x:ℝ)*(∏ p ∈ Nat.primesLE z, (1-w p))*(1-brunLoss K*Real.exp (brunLoss K)) -
      (1+2*(FareyBrun.blockCount z : ℝ))*(W:ℝ)^2 ≤
        (((Finset.range x).filter (fun a => ∀ p ∈ Nat.primesLE z, Nat.mod a p ∉ F p)).card : ℝ) :=
  (brun_four_residues_bounds z x K hz F hF hfour hlocal).1
private def forbidden (n p : ℕ) : Finset ℕ := Finset.range p \ allowed n p

private theorem forbidden_four (n p : ℕ) : (forbidden n p).card ≤ 4 := by
  have sub : forbidden n p ⊆ ({0, (-(2 : ZMod p)).val, Nat.mod n p, Nat.mod (n+2) p} : Finset ℕ) := by
    intro a ha
    obtain ⟨hr,he⟩ := Finset.mem_sdiff.mp ha
    by_contra h
    exact he (Finset.mem_sdiff.mpr ⟨hr,h⟩)
  exact (Finset.card_le_card sub).trans (Finset.card_le_four ..)

private theorem forbidden_fraction {n p : ℕ} (hn : Nat.mod n 6 = 4) (hp : p.Prime) :
    5*(forbidden n p).card ≤ 4*p := by
  have hcard : (forbidden n p).card + (allowed n p).card = p := by
    have h := Finset.card_sdiff_add_card_eq_card (s := allowed n p) (t := Finset.range p)
      Finset.sdiff_subset
    simpa [forbidden] using h
  by_cases hh : 5 ≤ p
  · have := forbidden_four n p
    omega
  have hp2 := hp.two_le
  have hp4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hp
  obtain h | h : p = 2 ∨ p = 3 := by omega
  · subst p
    have hr : 1 ∈ allowed n 2 := by
      simp only [allowed, Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert,
        Finset.mem_singleton, show Nat.mod n 2 = 0 by simp only [natMod_library] at hn ⊢; omega, show Nat.mod (n+2) 2 = 0 by simp only [natMod_library] at hn ⊢; omega,
        show (-(2 : ZMod 2)).val = 0 by decide]
      decide
    have := Finset.card_pos.mpr ⟨1,hr⟩
    omega
  · subst p
    have hr : 2 ∈ allowed n 3 := by
      simp [allowed, show Nat.mod n 3 = 1 by simp only [natMod_library] at hn ⊢; omega, show Nat.mod (n+2) 3 = 0 by simp only [natMod_library] at hn ⊢; omega,
        show (-(2 : ZMod 3)).val = 1 by decide]
    have := Finset.card_pos.mpr ⟨2,hr⟩
    omega

private theorem brun_constant : 1/2 ≤ 1 - brunLoss 200 * Real.exp (brunLoss 200) := by
  have hpow : Real.exp 112 ≤ (3:ℝ)^112 := by
    have h := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 112
    simpa only [←Real.exp_nat_mul, Nat.cast_ofNat, mul_one] using h
  have hsmall : brunLoss 200 ≤ 1/8 := by
    unfold brunLoss
    apply (div_le_iff₀ (by positivity)).mpr
    have hf : (3:ℝ)^112 ≤ ((2:ℝ)^2)^112 := pow_le_pow_left₀ (by norm_num) (by norm_num) 112
    rw [←pow_mul] at hf
    have ht : (2:ℝ)^3 * 2^(2*112) ≤ 2^(2*200) := by
      rw [←pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by decide)
    rw [show (2:ℝ)^3=8 by norm_num] at ht
    rw [div_mul_eq_mul_div, one_mul]
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 8)).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (hpow.trans hf) (by norm_num : (0:ℝ) ≤ 8)).trans ht
  have hpos : 0 ≤ brunLoss 200 := by unfold brunLoss; positivity
  have h := (Real.exp_le_exp.mpr (show brunLoss 200 ≤ 1 by linarith)).trans Real.exp_one_lt_three.le
  linarith only [mul_le_mul hsmall h (Real.exp_pos _).le (by norm_num : (0:ℝ) ≤ 1/8)]

-- Here the sieve level depends on a fixed power of z even when the primorial greatly exceeds n.
-- Translate all root sets as the summation interval moves, preserving each local density.
private def translateRoots (A p : ℕ) (F : Finset ℕ) : Finset ℕ :=
  F.image fun a : ℕ => ((a:ZMod p) - (A:ZMod p)).val

private theorem translate_subset (A p : ℕ) (F : Finset ℕ) (hF : F ⊆ Finset.range p) :
    translateRoots A p F ⊆ Finset.range p := by
  by_cases hp : p = 0
  · subst p
    have he : F = ∅ := Finset.subset_empty.mp (by simpa only [Finset.range_zero] using hF)
    simp [translateRoots,he]
  · let : NeZero p := ⟨hp⟩
    intro t ht
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_range.mpr (ZMod.val_lt _)

private theorem translate_card (A p : ℕ) (F : Finset ℕ) (hp : 0 < p) (hF : F ⊆ Finset.range p) :
    (translateRoots A p F).card = F.card := by
  let : NeZero p := ⟨hp.ne'⟩
  apply Finset.card_image_iff.mpr
  intro a ha b hb h
  have he : (a:ZMod p) = (b:ZMod p) := sub_left_inj.mp (ZMod.val_injective p h)
  simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (Finset.mem_range.mp (hF ha)),
    Nat.mod_eq_of_lt (Finset.mem_range.mp (hF hb))] using congrArg ZMod.val he

private theorem translate_mem (A p i : ℕ) (F : Finset ℕ) (hp : 0 < p) (hF : F ⊆ Finset.range p) :
    Nat.mod i p ∈ translateRoots A p F ↔ Nat.mod (A+i) p ∈ F := by
  let : NeZero p := ⟨hp.ne'⟩
  constructor
  · intro h
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp h
    have hh : (a:ZMod p) - (A:ZMod p) = (i:ZMod p) :=
      ZMod.val_injective p (by simpa only [natMod_library,ZMod.val_natCast] using he)
    have he' : ((A+i:ℕ):ZMod p) = (a:ZMod p) := by push_cast; linear_combination -hh
    have hr : Nat.mod (A+i) p = a := by
      simpa only [natMod_library,ZMod.val_natCast,Nat.mod_eq_of_lt (Finset.mem_range.mp (hF ha))] using congrArg ZMod.val he'
    rwa [hr]
  · intro h
    refine Finset.mem_image.mpr ⟨Nat.mod (A+i) p,h,?_⟩
    have hh : ((Nat.mod (A+i) p:ℕ):ZMod p) - (A:ZMod p) = (i:ZMod p) := by
      rw [natMod_library,ZMod.natCast_mod,Nat.cast_add]; abel
    simpa only [natMod_library,ZMod.val_natCast] using congrArg ZMod.val hh

def boxPairs (n A t z : ℕ) : Finset ℕ :=
  (Finset.range (t+1)).filter fun i => A+i ∈ siftedPairs (Nat.primesLE z) n

private theorem box_pairs_brun (n A t z : ℕ) (ht : A+t ≤ n) (hn : Nat.mod n 6 = 4) (hz : 2 ≤ z) :
    ((t+1:ℕ):ℝ)/2 * (∏ p ∈ Nat.primesLE z, (1 - ((forbidden n p).card : ℝ) / p)) -
      (1+2*(FareyBrun.blockCount z : ℝ))*((z:ℝ)^1616)^2 ≤
      ((boxPairs n A t z).card : ℝ) := by
  classical
  let F := fun p => translateRoots A p (forbidden n p)
  have hd (p : ℕ) (hp : p ∈ Nat.primesLE z) : (F p).card = (forbidden n p).card :=
    translate_card A p _ (Nat.mem_primesLE.mp hp).2.pos Finset.sdiff_subset
  have h := brun_four_residues z (t+1) 200 hz F
    (fun p => translate_subset A p _ Finset.sdiff_subset)
    (fun p => Finset.card_image_le.trans (forbidden_four n p))
    (fun p hp => by rw [hd p hp]; exact forbidden_fraction hn (Nat.mem_primesLE.mp hp).2)
  have heuler : (∏ p ∈ Nat.primesLE z, (1-((F p).card:ℝ)/p)) =
      ∏ p ∈ Nat.primesLE z, (1-((forbidden n p).card:ℝ)/p) :=
    Finset.prod_congr rfl (fun p hp => by rw [hd p hp])
  dsimp only at h
  rw [heuler] at h
  let E := ∏ p ∈ Nat.primesLE z, (1 - ((forbidden n p).card : ℝ) / p)
  have hE : 0 ≤ E := by
    apply Finset.prod_nonneg
    intro p hp
    have hpos : (0:ℝ) < p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos
    apply sub_nonneg.mpr
    apply (div_le_one hpos).mpr
    exact_mod_cast ((Finset.card_le_card (Finset.sdiff_subset : forbidden n p ⊆ Finset.range p)).trans_eq (Finset.card_range p))
  have hsub : ((Finset.range (t+1)).filter (fun a => ∀ p ∈ Nat.primesLE z, Nat.mod a p ∉ F p)) ⊆
      boxPairs n A t z := by
    intro a ha
    obtain ⟨hr,hf⟩ := Finset.mem_filter.mp ha
    have hn' := Finset.mem_range.mp hr
    refine Finset.mem_filter.mpr ⟨hr,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
    intro p hp
    apply avoids_of_allowed (by omega)
    by_contra hbad
    apply hf p hp
    apply (translate_mem A p a _ (Nat.mem_primesLE.mp hp).2.pos Finset.sdiff_subset).mpr
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.mem_primesLE.mp hp).2.pos),hbad⟩
  have hcard : ((((Finset.range (t+1)).filter (fun a => ∀ p ∈ Nat.primesLE z, Nat.mod a p ∉ F p)).card) : ℝ) ≤
      ((boxPairs n A t z).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
  have hbase := mul_le_mul_of_nonneg_left brun_constant (show 0 ≤ ((t+1 : ℕ):ℝ)*E by positivity)
  change ((t+1 : ℕ):ℝ)*E*(1-brunLoss 200*Real.exp (brunLoss 200)) - _ ≤ _ at h
  norm_num only [Nat.reduceAdd,Nat.reduceMul,Nat.cast_pow] at h
  change ((t+1:ℕ):ℝ)/2*E - _ ≤ _
  linarith only [hbase,h.trans hcard]

theorem sifted_pairs_brun (n z : ℕ) (hn : Nat.mod n 6 = 4) (hz : 2 ≤ z) :
    ((n+1:ℕ):ℝ)/2 * (∏ p ∈ Nat.primesLE z, (1 - ((forbidden n p).card : ℝ) / p)) -
      (1+2*(FareyBrun.blockCount z : ℝ))*((z:ℝ)^1616)^2 ≤
      ((siftedPairs (Nat.primesLE z) n).card : ℝ) := by
  refine (box_pairs_brun n 0 n z (by omega) hn hz).trans ?_
  have hs : boxPairs n 0 n z ⊆ siftedPairs (Nat.primesLE z) n := by
    intro a ha
    simpa only [Nat.zero_add] using (Finset.mem_filter.mp ha).2
  exact_mod_cast Finset.card_le_card hs

private noncomputable def basicFactor (p : ℕ) : ℝ :=
  if p ≤ 4 then 1/5 else ((p:ℝ)-4)/p

private theorem euler_four_lower (z : ℕ) (hz : 4 ≤ z) (w : ℕ → ℝ)
    (hw : ∀ p ∈ Nat.primesLE z, 5*w p ≤ 4 ∧ (p:ℝ)*w p ≤ 4) :
    (1/32:ℝ)/(z:ℝ)^4 ≤ ∏ p ∈ Nat.primesLE z, (1-w p) := by
  have hb (p : ℕ) : 0 ≤ basicFactor p ∧ basicFactor p ≤ 1 := by
    unfold basicFactor
    split
    · norm_num
    · rename_i h
      have hp : (4:ℝ) < p := by exact_mod_cast Nat.lt_of_not_ge h
      constructor
      · exact div_nonneg (by linarith) (by linarith)
      · apply (div_le_one (by linarith)).mpr; linarith
  have hl (p : ℕ) (hp : p ∈ Nat.primesLE z) : basicFactor p ≤ 1-w p := by
    have ⟨hsmall,hlarge⟩ := hw p hp
    unfold basicFactor
    split
    · linarith
    · have hpos : (0:ℝ) < p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos
      apply (div_le_iff₀ hpos).mpr
      linarith
  let T := fun k : ℕ => (24/625:ℝ) / (((k:ℝ)+1)*((k:ℝ)+2)*((k:ℝ)+3)*((k:ℝ)+4))
  have ht (k : ℕ) : ∏ p ∈ Finset.Icc 1 (k+4), basicFactor p = T k := by
    induction k with
    | zero => norm_num [T, basicFactor, Finset.prod_Icc_succ_top]
    | succ k ih =>
      rw [show k+1+4 = (k+4)+1 by omega, Finset.prod_Icc_succ_top (by omega), ih]
      simp only [basicFactor, show ¬ k+4+1 ≤ 4 by omega, ↓reduceIte, T, Nat.cast_succ]
      field_simp
      ring
  have hs : Nat.primesLE z ⊆ Finset.Icc 1 z := by
    intro p hp
    have h := Nat.mem_primesLE.mp hp
    exact Finset.mem_Icc.mpr ⟨h.2.pos,h.1⟩
  let k := z-4
  have hk : k+4=z := Nat.sub_add_cancel hz
  have hkr : (k:ℝ)+4=z := by exact_mod_cast hk
  have hden : ((k:ℝ)+1)*((k:ℝ)+2)*((k:ℝ)+3)*((k:ℝ)+4) ≤ (z:ℝ)^4 := by
    rw [←hkr,show ((k:ℝ)+4)^4 = ((k:ℝ)+4)*((k:ℝ)+4)*((k:ℝ)+4)*((k:ℝ)+4) by ring]
    gcongr <;> linarith
  calc
    _ ≤ (24/625:ℝ)/(z:ℝ)^4 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ T k := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
    _ = ∏ p ∈ Finset.Icc 1 z, basicFactor p := by rw [←ht k,hk]
    _ ≤ ∏ p ∈ Nat.primesLE z, basicFactor p :=
      Finset.prod_le_prod_of_subset_of_le_one₀ hs (fun p _ => (hb p).1) (fun p _ _ => (hb p).2)
    _ ≤ _ := Finset.prod_le_prod₀ (fun p _ => (hb p).1) hl

-- The model retains a positive proportion on its predicted scale up to a power of n.
theorem sifted_pairs_power_cutoff (n z : ℕ) (hn : Nat.mod n 6 = 4) (hz : 4 ≤ z)
    (hsize : z^4000 ≤ n+1) : n+1 ≤ 128 * z^4 * (siftedPairs (Nat.primesLE z) n).card := by
  let w := fun p : ℕ => ((forbidden n p).card : ℝ)/p
  have hz' : (4:ℝ) ≤ z := by exact_mod_cast hz
  have hpos : (0:ℝ) < z := by linarith
  have hw (p : ℕ) (hp : p ∈ Nat.primesLE z) : 5*w p ≤ 4 ∧ (p:ℝ)*w p ≤ 4 := by
    have hpr := (Nat.mem_primesLE.mp hp).2
    have hpp : (0:ℝ) < p := by exact_mod_cast hpr.pos
    dsimp [w]
    rw [←mul_div_assoc,div_le_iff₀ hpp,mul_div_cancel₀ _ hpp.ne']
    exact ⟨by exact_mod_cast forbidden_fraction hn hpr,by exact_mod_cast forbidden_four n p⟩
  have hcount : (FareyBrun.blockCount z : ℝ) ≤ 2*(z:ℝ)+2 := by
    have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.log (z:ℝ) / Real.log 2)
    have hl := Real.log_le_sub_one_of_pos hpos
    have hl2 : (1/2:ℝ) ≤ Real.log 2 := by
      have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
      norm_num at h ⊢
      linarith
    have ht : Real.log (z:ℝ) / Real.log 2 ≤ 2*(z:ℝ) := by
      apply (div_le_iff₀ (Real.log_pos (by norm_num))).mpr
      nlinarith only [hl,mul_le_mul_of_nonneg_left hl2 hpos.le]
    unfold FareyBrun.blockCount
    push_cast
    linarith
  have hfac : 128 * (1+2*(FareyBrun.blockCount z : ℝ)) ≤ (z:ℝ)^6 := by
    have h₁ : 128*(1+2*(FareyBrun.blockCount z : ℝ)) ≤ 1024*z := by linarith
    have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hz' 5
    have ht : 1024 ≤ (z:ℝ)^5 := by norm_num at hpow; exact hpow
    exact h₁.trans (by rw [pow_succ]; exact mul_le_mul_of_nonneg_right ht hpos.le)
  have hbudget : 128*(z:ℝ)^4*((1+2*(FareyBrun.blockCount z : ℝ))*((z:ℝ)^1616)^2) ≤ (n+1:ℕ) := by
    calc
      _ = (128*(1+2*(FareyBrun.blockCount z : ℝ)))*(z:ℝ)^3236 := by ring
      _ ≤ (z:ℝ)^6*(z:ℝ)^3236 := mul_le_mul_of_nonneg_right hfac (by positivity)
      _ = (z:ℝ)^3242 := by rw [←pow_add]
      _ ≤ (z:ℝ)^4000 := pow_le_pow_right₀ (by linarith) (by decide)
      _ ≤ _ := by exact_mod_cast hsize
  have he := mul_le_mul_of_nonneg_left (euler_four_lower z hz w hw) (show (0:ℝ) ≤ (n+1:ℕ)/2 by positivity)
  have hl := sifted_pairs_brun n z hn (by omega)
  change ((n+1:ℕ):ℝ)/2 * (∏ p ∈ Nat.primesLE z, (1-w p)) - _ ≤ _ at hl
  have hboth := (sub_le_sub_right he _).trans hl
  have hmul := mul_le_mul_of_nonneg_left hboth (show 0 ≤ 128*(z:ℝ)^4 by positivity)
  have hclean : 128*(z:ℝ)^4*(((n+1:ℕ):ℝ)/2*((1/32:ℝ)/(z:ℝ)^4)) = 2*((n+1:ℕ):ℝ) := by
    field_simp
    ring
  rw [mul_sub,hclean] at hmul
  exact_mod_cast (show ((n+1:ℕ):ℝ) ≤ 128*(z:ℝ)^4*((siftedPairs (Nat.primesLE z) n).card : ℝ) by
    linarith only [hmul,hbudget])

private noncomputable def shiftedChenWeight (N z y p : ℕ) : ℝ :=
  if p+2 ≤ N ∧ z < (p+2).minFac then
    1 - ((smallPrimeCount y (p+2) + triplePenalty y (p+2).primeFactorsList : ℕ):ℝ)/2
  else 0

private theorem chenMinorant_split (N z y p : ℕ) :
    chenMinorant N z y p = (if p.Prime then 1 else 0)*shiftedChenWeight N z y p := by
  by_cases h : p.Prime <;> simp [chenMinorant,shiftedChenWeight,h]

-- Boundedness at the arithmetic roughness cutoff controls individual exceptional shifts.
private theorem shiftedChenWeight_abs_le {N z y : ℕ} (hN : N < (z+1)^11) (p : ℕ) :
    |shiftedChenWeight N z y p| ≤ 5 := by
  unfold shiftedChenWeight
  split
  · rename_i hp
    let m := p+2
    have hlen : m.primeFactorsList.length ≤ 10 := by
      by_contra! hlen
      have hle : (z+1)^11 ≤ (z+1)^m.primeFactorsList.length :=
        Nat.pow_le_pow_right (by omega) hlen
      have hprod : (z+1)^m.primeFactorsList.length ≤ m.primeFactorsList.prod := by
        apply List.pow_length_le_prod
        intro q hq
        exact hp.2.trans_le (Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hq).two_le
          (Nat.mem_primeFactorsList'.mp hq).2.1)
      rw [Nat.prod_primeFactorsList (by dsimp [m]; omega)] at hprod
      exact (Nat.not_lt_of_ge ((hle.trans hprod).trans hp.1)) hN
    have hsmall : smallPrimeCount y m ≤ m.primeFactorsList.length :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans (List.toFinset_card_le m.primeFactorsList)
    have hcap : ((smallPrimeCount y m + triplePenalty y m.primeFactorsList : ℕ):ℝ) ≤ 12 := by
      exact_mod_cast (show smallPrimeCount y m + triplePenalty y m.primeFactorsList ≤ 12 by
        have := triplePenalty_le_two y m.primeFactorsList
        omega)
    change |1- ((smallPrimeCount y m + triplePenalty y m.primeFactorsList : ℕ):ℝ)/2| ≤ 5
    rw [abs_le]
    constructor <;> linarith [show 0 ≤ ((smallPrimeCount y m + triplePenalty y m.primeFactorsList : ℕ):ℝ) by positivity]
  · norm_num

theorem chenMinorant_abs_le {N z y : ℕ} (hN : N < (z+1)^11) (p : ℕ) :
    |chenMinorant N z y p| ≤ 5 := by
  rw [chenMinorant_split]
  by_cases h : p.Prime
  · simpa only [h,↓reduceIte,one_mul] using (shiftedChenWeight_abs_le (y := y) hN p)
  · simp [h]

theorem sieve_lag_excess_le {N z y U H : ℕ} (hN : N < (z+1)^11) (M : ℕ → ℝ) (L D : ℝ)
    (hD : 0 ≤ D) (hL : 0 ≤ L) (hM : ∀ p ≤ U, |M p| ≤ L) (hH : H ≤ U) :
    let u := fun p => chenMinorant N z y p - M p
    let bad := (Finset.range (H+1)).filter fun d => D < lagSum U u d
    (∑ d ∈ Finset.range (H+1), max 0 (lagSum U u d - D)) ≤
      (bad.card : ℝ)*((U+1:ℕ):ℝ)*(5+L)^2 := by
  classical
  let u := fun p => chenMinorant N z y p - M p
  have hu (p : ℕ) (hp : p ≤ U) : |u p| ≤ 5+L :=
    (abs_sub _ _).trans (add_le_add (chenMinorant_abs_le hN p) (hM p hp))
  have hcap (d : ℕ) (hd : d ∈ Finset.range (H+1)) :
      lagSum U u d ≤ ((U+1:ℕ):ℝ)*(5+L)^2 := by
    have hd' := Finset.mem_range.mp hd
    have hsum : lagSum U u d ≤ ∑ _q ∈ Finset.range (U-d+1), (5+L)^2 := by
      apply Finset.sum_le_sum
      intro q hq
      have h := Finset.mem_range.mp hq
      calc
        _ ≤ |u q * u (q+d)| := le_abs_self _
        _ ≤ _ := by
          rw [abs_mul, sq]
          exact mul_le_mul (hu q (by omega)) (hu (q+d) (by omega)) (abs_nonneg _) (by linarith)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    exact hsum.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show U-d+1 ≤ U+1 by omega)) (sq_nonneg _))
  let R := Finset.range (H+1)
  let S := R.filter fun d => D < lagSum U u d
  have hsum : (∑ d ∈ R, max 0 (lagSum U u d - D)) ≤ ∑ _d ∈ S, ((U+1:ℕ):ℝ)*(5+L)^2 := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun d => D < lagSum U u d) R)]
    · apply Finset.sum_le_sum
      intro d hd
      obtain ⟨hdr,h⟩ := Finset.mem_filter.mp hd
      rw [max_eq_right (sub_nonneg.mpr h.le)]
      linarith only [hcap d hdr,hD]
    · intro d hd h
      have hd' : lagSum U u d ≤ D := le_of_not_gt (fun he => h (Finset.mem_filter.mpr ⟨hd,he⟩))
      exact max_eq_left (sub_nonpos.mpr hd')
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_assoc] using hsum


private def survives (z a : ℕ) : Prop :=
  ∀ p ∈ Nat.primesLE z, ¬p ∣ a ∧ ¬p ∣ a+2

noncomputable def sieveModel (z : ℕ) (c : ℝ) (a : ℕ) : ℝ := by
  classical
  exact if survives z a then c else 0

private theorem model_pairs (w : ℕ) (c : ℝ) (n : ℕ) :
    pairWeight (sieveModel w c) n = c^2 * ((siftedPairs (Nat.primesLE w) n).card : ℝ) := by
  classical
  unfold pairWeight siftedPairs
  rw [Finset.card_filter]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  have he : (∀ r ∈ Nat.primesLE w, ¬r ∣ p ∧ ¬r ∣ p+2 ∧ ¬r ∣ n-p ∧ ¬r ∣ n-p+2) ↔
      survives w p ∧ survives w (n-p) := by
    constructor
    · intro h
      exact ⟨fun r hr => ⟨(h r hr).1,(h r hr).2.1⟩,fun r hr => (h r hr).2.2⟩
    · rintro ⟨h,g⟩ r hr
      exact ⟨(h r hr).1,(h r hr).2,g r hr⟩
  by_cases h : survives w p <;> by_cases g : survives w (n-p) <;>
    simp [sieveModel,he,h,g,sq]

-- Only the count of excessive short correlations of the arithmetic error remains.
theorem chen_window_via_sieve_lags (X H w N z y : ℕ) (c K D : ℝ)
    (hw : 4 ≤ w) (hscale : w^4000 ≤ X+1) (hc : 0 ≤ c) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hcut : N < (z+1)*y^3) (hz : 0 < z) (hN : N < (z+1)^11)
    (hmain : K+(1+c)*((N/z:ℕ):ℝ) ≤ c^2*((X+1:ℕ):ℝ)/(128*(w:ℝ)^4))
    (hthreshold : 2*((X+H+1:ℕ):ℝ)*(1+c)^2*D ≤ K^2) :
    let U := X+H
    let u := fun p => chenMinorant N z y p - sieveModel w c p
    let bad := (Finset.range (H+1)).filter fun d => D < lagSum U u d
    ((exceptions X H).card : ℝ)*K^2 ≤
      4*((U+1:ℕ):ℝ)^2*(1+c)^2*(5+c)^2*bad.card := by
  classical
  let U := X+H
  let M := sieveModel w c
  let u := fun p => chenMinorant N z y p - M p
  let V := ∑ p ∈ Finset.range (U+1), (chenIndicator p + M p)^2
  let B := (Finset.range (H+1)).filter fun d => D < lagSum U u d
  let T := ∑ d ∈ Finset.range (H+1), max 0 (lagSum U u d - D)
  have hm (p : ℕ) : 0 ≤ M p ∧ M p ≤ c := by dsimp [M,sieveModel]; split <;> simp [hc]
  have ha (p : ℕ) : 0 ≤ chenIndicator p ∧ chenIndicator p ≤ 1 := by
    dsimp [chenIndicator]; split <;> norm_num
  have hv : V ≤ ((U+1:ℕ):ℝ)*(1+c)^2 := by
    have h := Finset.sum_le_sum (s := Finset.range (U+1)) (fun p _ =>
      pow_le_pow_left₀ (add_nonneg (ha p).1 (hm p).1) (add_le_add (ha p).2 (hm p).2) 2)
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using h
  have hmain' (n : ℕ) (hn : n ∈ Finset.Icc X U) (hn6 : Nat.mod n 6 = 4) :
      K+(1+c)*((N/z:ℕ):ℝ) ≤ pairWeight M n := by
    have hnX := (Finset.mem_Icc.mp hn).1
    have hh := sifted_pairs_power_cutoff n w hn6 hw (hscale.trans (by omega))
    have hlow : ((X+1:ℕ):ℝ) ≤ 128*(w:ℝ)^4*((siftedPairs (Nat.primesLE w) n).card : ℝ) := by
      exact_mod_cast ((Nat.add_le_add_right hnX 1).trans hh)
    apply hmain.trans
    rw [model_pairs]
    have hwpos : (0:ℝ) < w := by exact_mod_cast (show 0 < w by omega)
    apply (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ) < 128) (pow_pos hwpos 4))).mpr
    linarith only [mul_le_mul_of_nonneg_left hlow (sq_nonneg c)]
  have he := chen_exceptions_le_lags X H N z y M c K D hcut hz hK (fun p _ => hm p) hmain'
  change ((exceptions X H).card : ℝ)*(K^2-V*D) ≤ V*(2*T) at he
  have hbad := sieve_lag_excess_le (H := H) (U := U) (y := y) hN M c D hD hc
    (fun p _ => by simpa only [abs_of_nonneg (hm p).1] using (hm p).2) (Nat.le_add_left _ _)
  change T ≤ (B.card : ℝ)*((U+1:ℕ):ℝ)*(5+c)^2 at hbad
  have hT : 0 ≤ T := Finset.sum_nonneg (fun _ _ => le_max_left _ _)
  have hv0 : 0 ≤ V := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hlow : K^2 ≤ 2*(K^2-V*D) := by
    change 2*((U+1:ℕ):ℝ)*(1+c)^2*D ≤ K^2 at hthreshold
    linarith only [hthreshold,mul_le_mul_of_nonneg_right hv hD]
  change ((exceptions X H).card : ℝ)*K^2 ≤ 4*((U+1:ℕ):ℝ)^2*(1+c)^2*(5+c)^2*B.card
  calc
    _ ≤ ((exceptions X H).card : ℝ)*(2*(K^2-V*D)) :=
      mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg _)
    _ ≤ 4*(V*T) := by linarith only [he]
    _ ≤ 4*((((U+1:ℕ):ℝ)*(1+c)^2)*((B.card:ℝ)*((U+1:ℕ):ℝ)*(5+c)^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hv hbad hT (by positivity)) (by norm_num)
    _ = _ := by ring

-- A logarithmic moment removes the large squarefree divisors from the Euler product.
private theorem subset_log_moment (P : Finset ℕ) (a b : ℕ → ℝ)
    (ha : ∀ i ∈ P, 0 ≤ a i) (hb : ∀ i ∈ P, 0 ≤ b i) :
    (∑ s ∈ P.powerset, (∑ i ∈ s, a i) * ∏ i ∈ s, b i) ≤
      (∑ i ∈ P, a i*b i) * ∏ i ∈ P, (1+b i) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    have has (i : ℕ) (hi : i ∈ S) := ha i (Finset.mem_insert_of_mem hi)
    have hbs (i : ℕ) (hi : i ∈ S) := hb i (Finset.mem_insert_of_mem hi)
    let V := ∏ i ∈ S, (1+b i)
    let T := ∑ s ∈ S.powerset, (∑ i ∈ s, a i)*∏ i ∈ s, b i
    have hV : (∑ s ∈ S.powerset, ∏ i ∈ s, b i) = V := (Finset.prod_one_add S).symm
    have hex : (∑ s ∈ S.powerset, (∑ i ∈ insert p s, a i)*∏ i ∈ insert p s, b i) =
        a p*b p*V + b p*T := by
      dsimp only [T]
      rw [←hV, Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s hs
      have hn : p ∉ s := fun hm => hp (Finset.mem_powerset.mp hs hm)
      rw [Finset.sum_insert hn,Finset.prod_insert hn]
      ring
    have hi : T ≤ (∑ i ∈ S, a i*b i)*V := ih has hbs
    have hb0 := hb p (Finset.mem_insert_self _ _)
    have hpos : 0 ≤ a p*(b p)^2*V :=
      mul_nonneg (mul_nonneg (ha p (Finset.mem_insert_self _ _)) (sq_nonneg _))
        (Finset.prod_nonneg (fun i h => by linarith only [hbs i h]))
    rw [Finset.sum_powerset_insert hp, hex, Finset.sum_insert hp, Finset.prod_insert hp]
    change _ ≤ (a p*b p + _)*((1+b p)*V)
    change T + _ ≤ _
    nlinarith only [hi, mul_le_mul_of_nonneg_left hi hb0,hpos]

private theorem prime_plus_product (z : ℕ) (hz : 2 ≤ z) (P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≤ z) :
    (∏ p ∈ P, (1+(p:ℝ)⁻¹)) ≤ 2*(1+4*Real.log z) := by
  classical
  let d := fun s : Finset ℕ => ∏ p ∈ s, p
  let V := ∏ p ∈ P, (1+(p:ℝ)⁻¹)
  let B := P.powerset.filter (fun s => d s ≤ z^4)
  let C := P.powerset.filter (fun s => ¬d s ≤ z^4)
  have hpos {s : Finset ℕ} (hs : s ⊆ P) : 0 < d s := Finset.prod_pos (fun p h => (hp p (hs h)).1.pos)
  have hw (s : Finset ℕ) : (∏ p ∈ s, (p:ℝ)⁻¹) = ((d s:ℕ):ℝ)⁻¹ := by simp [d]
  have hmass : ∑ s ∈ P.powerset, ((d s:ℕ):ℝ)⁻¹ = V := by
    exact (Finset.sum_congr rfl (fun s _ => (hw s).symm)).trans (Finset.prod_one_add P).symm
  have hmoment : (∑ s ∈ P.powerset, Real.log (d s)*((d s:ℕ):ℝ)⁻¹) ≤ 2*Real.log z * V := by
    have h := subset_log_moment P (fun p => Real.log p) (fun p => (p:ℝ)⁻¹)
      (fun p hp' => Real.log_nonneg (by exact_mod_cast (hp p hp').1.pos)) (fun _ _ => by positivity)
    have hl (s : Finset ℕ) (hs : s ∈ P.powerset) : ∑ i ∈ s, Real.log i = Real.log (d s) := by
      simp only [d,Nat.cast_prod]
      rw [Real.log_prod (fun p h => by exact_mod_cast (hp p (Finset.mem_powerset.mp hs h)).1.ne_zero)]
    have he : (∑ s ∈ P.powerset, (∑ i ∈ s, Real.log i)*∏ i ∈ s, (i:ℝ)⁻¹) =
        ∑ s ∈ P.powerset, Real.log (d s)*((d s:ℕ):ℝ)⁻¹ :=
      Finset.sum_congr rfl (fun s hs => by rw [hl s hs, hw])
    rw [he] at h
    have hbudget := FareyBrun.log_prime_budget z (by omega) P hp
    exact h.trans (mul_le_mul_of_nonneg_right (by simpa only [div_eq_mul_inv] using hbudget)
      (Finset.prod_nonneg (fun _ _ => by positivity)))
  have hsumsmall : ∑ s ∈ B, ((d s:ℕ):ℝ)⁻¹ ≤ 1+4*Real.log z := by
    have hinj : Set.InjOn d (B : Set (Finset ℕ)) := by
      intro s hs t ht e
      have hpr {u : Finset ℕ} (hu : u ∈ B) : ∀ p ∈ u, p.Prime :=
        fun p h => (hp p (Finset.mem_powerset.mp (Finset.mem_filter.mp hu).1 h)).1
      exact (Nat.primeFactors_prod (hpr hs)).symm.trans ((congrArg Nat.primeFactors e).trans (Nat.primeFactors_prod (hpr ht)))
    rw [←Finset.sum_image (f := fun k : ℕ => (k:ℝ)⁻¹) hinj]
    have hsub : B.image d ⊆ Finset.Icc 1 (z^4) := by
      intro k hk
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hs,hb⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_Icc.mpr ⟨hpos (Finset.mem_powerset.mp hs),hb⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
    have hh := harmonic_le_one_add_log (z^4)
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,Nat.cast_pow,Real.log_pow,
      Nat.cast_ofNat] using hh
  have hlz : 0 < Real.log (z:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hlarge : (4*Real.log z)*(∑ s ∈ C, ((d s:ℕ):ℝ)⁻¹) ≤ 2*Real.log z*V := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum (g := fun s => Real.log (d s)*((d s:ℕ):ℝ)⁻¹) ?_).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun s hs _ => mul_nonneg (Real.log_nonneg (by exact_mod_cast hpos (Finset.mem_powerset.mp hs))) (by positivity))).trans hmoment)
    intro s hs
    have ht : (z^4:ℕ) ≤ d s := (Nat.lt_of_not_ge (Finset.mem_filter.mp hs).2).le
    have ht' : (z:ℝ)^4 ≤ (d s : ℝ) := by exact_mod_cast ht
    have hl := Real.log_le_log (by positivity : (0:ℝ)<(z:ℝ)^4) ht'
    rw [Real.log_pow] at hl
    exact mul_le_mul_of_nonneg_right hl (by positivity)
  have hhalf : 2 * (∑ s ∈ C, ((d s:ℕ):ℝ)⁻¹) ≤ V := by
    apply le_of_mul_le_mul_left (a := 2*Real.log z) _ (by positivity)
    linarith only [hlarge]
  have hsplit := Finset.sum_filter_add_sum_filter_not P.powerset (fun s => d s ≤ z^4) (fun s => ((d s:ℕ):ℝ)⁻¹)
  change (∑ s ∈ B, _) + (∑ s ∈ C, _) = _ at hsplit
  linarith only [hsumsmall,hhalf,hsplit.trans hmass]

private theorem prime_euler_floor (z : ℕ) (hz : 2 ≤ z) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ p ≤ z) :
    1/(4*(1+4*Real.log z)) ≤ ∏ p ∈ P, (1-1/(p:ℝ)) := by
  let f := fun p : ℕ => 1-(p:ℝ)⁻¹^2
  have hf (p : ℕ) (h : 2 ≤ p) : 0 ≤ f p ∧ f p ≤ 1 := by
    have h1 : 1 ≤ (p:ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
    have hi := inv_le_one_of_one_le₀ h1
    dsimp [f]
    constructor
    · exact sub_nonneg.mpr (pow_le_one₀ (by positivity) hi)
    · exact sub_le_self _ (sq_nonneg _)
  have hfprod (k : ℕ) : ∏ p ∈ Finset.Icc 2 (k+1), f p = ((k:ℝ)+2)/(2*((k:ℝ)+1)) := by
    induction k with
    | zero => norm_num [Finset.Icc_eq_empty_of_lt (by decide : 1 < 2)]
    | succ k ih =>
      rw [Finset.prod_Icc_succ_top (by omega), ih]
      simp only [f,Nat.cast_succ]
      field_simp
      ring
  have hsub : P ⊆ Finset.Icc 2 z := fun p h => Finset.mem_Icc.mpr ⟨(hp p h).1.two_le,(hp p h).2⟩
  have hbase : 1/2 ≤ ∏ p ∈ P, f p := by
    refine le_trans ?_ (Finset.prod_le_prod_of_subset_of_le_one₀ hsub
      (fun p h => (hf p (Finset.mem_Icc.mp h).1).1) (fun p h _ => (hf p (Finset.mem_Icc.mp h).1).2))
    have he := hfprod (z-1)
    rw [Nat.sub_add_cancel (by omega)] at he
    rw [he]
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  let E := ∏ p ∈ P, (1-1/(p:ℝ))
  have hE : 0 ≤ E := Finset.prod_nonneg (fun p h => by
    have h1 : 1 ≤ (p:ℝ) := by exact_mod_cast (hp p h).1.pos
    exact sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le h1)).mpr h1))
  have heq : (∏ p ∈ P, f p) = E * ∏ p ∈ P, (1+(p:ℝ)⁻¹) := by
    dsimp only [E]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    simp only [f,one_div]
    ring
  rw [heq] at hbase
  have h := hbase.trans (mul_le_mul_of_nonneg_left (prime_plus_product z hz P hp) hE)
  have hz' : 0 ≤ Real.log z := Real.log_nonneg (by exact_mod_cast (show 1 ≤ z by omega))
  apply (div_le_iff₀ (by positivity : 0 < 4*(1+4*Real.log z))).mpr
  change 1 ≤ E*_
  linarith only [h]


-- Uniform local density at the natural fourth power of the logarithm.
private theorem four_prime_euler_floor (n z : ℕ) (hn : Nat.mod n 6 = 4) (hz : 4 ≤ z) :
    (1/100000 : ℝ)/(1+4*Real.log z)^4 ≤
      ∏ p ∈ Nat.primesLE z, (1-((forbidden n p).card:ℝ)/p) := by
  let S := (Nat.primesLE z).filter (fun p => 5 ≤ p)
  let t := fun p : ℕ => 1-((forbidden n p).card:ℝ)/p
  let B := 1+4*Real.log z
  have hB : 0 < B := by
    have h : 0 ≤ Real.log z := Real.log_nonneg (by exact_mod_cast (show 1 ≤ z by omega))
    dsimp [B]; linarith
  have hp (p : ℕ) (h : p ∈ S) : p.Prime ∧ p ≤ z :=
    ⟨(Nat.mem_primesLE.mp (Finset.mem_filter.mp h).1).2,(Nat.mem_primesLE.mp (Finset.mem_filter.mp h).1).1⟩
  have hlarge := large_classes_floor n S (fun _ h => (Finset.mem_filter.mp h).2)
  have heq (p : ℕ) (h : p ∈ S) : (p:ℝ)*t p = ((allowed n p).card:ℝ) := by
    have hpp : (p:ℝ) ≠ 0 := by exact_mod_cast (hp p h).1.ne_zero
    have hl : (forbidden n p).card + (allowed n p).card = p := by
      simpa [forbidden] using (Finset.card_sdiff_add_card_eq_card (s := allowed n p) (t := Finset.range p) Finset.sdiff_subset)
    have he : ((forbidden n p).card:ℝ) + ((allowed n p).card:ℝ) = p := by exact_mod_cast hl
    dsimp [t]; rw [mul_sub,mul_one,mul_div_cancel₀ _ hpp]; linarith
  have hmul := Finset.prod_congr rfl heq
  rw [Finset.prod_mul_distrib] at hlarge hmul
  rw [←hmul] at hlarge
  have hprodpos : 0 < ∏ p ∈ S, (p:ℝ) := Finset.prod_pos (fun p h => by exact_mod_cast (hp p h).1.pos)
  have hbig : (3/32:ℝ)*(∏ p ∈ S, (1-1/(p:ℝ)))^4 ≤ ∏ p ∈ S, t p := by
    apply le_of_mul_le_mul_left (a := ∏ p ∈ S, (p:ℝ)) _ hprodpos
    rw [←Finset.prod_pow]
    linarith only [hlarge]
  have hm : (1/(4*B))^4 ≤ (∏ p ∈ S, (1-1/(p:ℝ)))^4 :=
    pow_le_pow_left₀ (by positivity) (prime_euler_floor z (by omega) S hp) 4
  have htwo : 2 ∉ S := fun h => by have := (Finset.mem_filter.mp h).2; omega
  have hthree : 3 ∉ S := fun h => by have := (Finset.mem_filter.mp h).2; omega
  have hall : insert 2 (insert 3 S) = Nat.primesLE z := by
    ext p
    simp only [S,Finset.mem_insert,Finset.mem_filter,Nat.mem_primesLE]
    constructor
    · rintro (rfl|rfl|h)
      · exact ⟨by omega,by decide⟩
      · exact ⟨by omega,by decide⟩
      · exact h.1
    · rintro ⟨h,pr⟩
      have := pr.two_le
      have h4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) pr
      by_cases he : 5 ≤ p
      · exact Or.inr (Or.inr ⟨⟨h,pr⟩,he⟩)
      · omega
  have hsmall (p : ℕ) (pr : p.Prime) : 1/5 ≤ t p := by
    have hpr : 0 < (p:ℝ) := by exact_mod_cast pr.pos
    have h : 5*((forbidden n p).card:ℝ) ≤ 4*p := by exact_mod_cast forbidden_fraction hn pr
    have h' : ((forbidden n p).card:ℝ)/p ≤ 4/5 := (div_le_iff₀ hpr).mpr (by linarith only [h])
    dsimp [t]; linarith
  have h23 := mul_le_mul (hsmall 2 (by decide)) (hsmall 3 (by decide)) (by norm_num : (0:ℝ) ≤ 1/5)
    ((by norm_num : (0:ℝ) ≤ 1/5).trans (hsmall 2 (by decide)))
  change (1/100000:ℝ)/B^4 ≤ ∏ p ∈ Nat.primesLE z, t p
  rw [←hall, Finset.prod_insert (by simp [htwo]),Finset.prod_insert hthree,←mul_assoc]
  have hBnd := (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 3/32)).trans hbig
  calc
    _ ≤ (1/5:ℝ)*(1/5)*((3/32)*(1/(4*B))^4) := by
      field_simp
      nlinarith only [pow_pos hB 4]
    _ ≤ _ := mul_le_mul h23 hBnd (by positivity) (by linarith only [h23])

private theorem box_log_floor (n A t z : ℕ) (ht : A+t ≤ n) (hn : Nat.mod n 6 = 4) (hz : 4 ≤ z) :
    ((t+1:ℕ):ℝ)/(200000*(1+4*Real.log z)^4) -
      (1+2*(FareyBrun.blockCount z:ℝ))*((z:ℝ)^1616)^2 ≤
      ((boxPairs n A t z).card:ℝ) := by
  have h := mul_le_mul_of_nonneg_left (four_prime_euler_floor n z hn hz)
    (show 0 ≤ ((t+1:ℕ):ℝ)/2 by positivity)
  refine le_trans ?_ (box_pairs_brun n A t z ht hn (by omega))
  apply sub_le_sub_right
  convert h using 1
  rw [div_mul_eq_div_div]
  ring

-- At a power cutoff the rounding costs are absorbed uniformly in the target.
theorem power_cutoff_log_floor (n A t z : ℕ) (ht : A+t ≤ n) (hn : Nat.mod n 6 = 4) (hz : 4 ≤ z)
    (hsize : z^4000 ≤ t+1) :
    ((t+1:ℕ):ℝ)/(400000*(1+4*Real.log z)^4) ≤
      ((boxPairs n A t z).card:ℝ) := by
  let B := 1+4*Real.log (z:ℝ)
  let E := (1+2*(FareyBrun.blockCount z:ℝ))*((z:ℝ)^1616)^2
  have hz' : (4:ℝ) ≤ z := by exact_mod_cast hz
  have hp : 0 < (z:ℝ) := by linarith
  have hB : 0 < B := by
    have h := Real.log_nonneg (x := (z:ℝ)) (by linarith)
    dsimp [B]; linarith
  have hBz : B ≤ 4*(z:ℝ) := by
    dsimp [B]; linarith only [Real.log_le_sub_one_of_pos hp]
  have hcnt : (FareyBrun.blockCount z:ℝ) ≤ 2*(z:ℝ)+2 := by
    have hh := Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.log (z:ℝ) / Real.log 2)
    have h₂ := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at h₂
    have ht : Real.log (z:ℝ)/Real.log 2 ≤ 2*(z:ℝ) := by
      apply (div_le_iff₀ (Real.log_pos (by norm_num))).mpr
      nlinarith only [Real.log_le_sub_one_of_pos hp,mul_le_mul_of_nonneg_left h₂ hp.le]
    unfold FareyBrun.blockCount
    push_cast
    linarith
  have hfac : 1+2*(FareyBrun.blockCount z:ℝ) ≤ 6*z := by linarith
  have hb : 400000*B^4*E ≤ ((t+1:ℕ):ℝ) := by
    have hE := mul_le_mul_of_nonneg_right hfac (sq_nonneg ((z:ℝ)^1616))
    have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB.le hBz 4) (by norm_num : (0:ℝ) ≤ 400000)
    have hc : (614400000:ℝ) ≤ (z:ℝ)^15 :=
      (by norm_num : (614400000:ℝ) ≤ 4^15).trans (pow_le_pow_left₀ (by norm_num) hz' 15)
    calc
      _ ≤ 400000*(4*(z:ℝ))^4*(6*z*((z:ℝ)^1616)^2) :=
        mul_le_mul h₁ hE (by positivity) (by positivity)
      _ = 614400000*(z:ℝ)^3237 := by ring
      _ ≤ (z:ℝ)^15*(z:ℝ)^3237 := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (z:ℝ)^3252 := by rw [←pow_add]
      _ ≤ (z:ℝ)^4000 := pow_le_pow_right₀ (by linarith) (by decide)
      _ ≤ _ := by exact_mod_cast hsize
  have hd : 0 < 400000*B^4 := by positivity
  have he : E ≤ ((t+1:ℕ):ℝ)/(400000*B^4) :=
    (le_div_iff₀ hd).mpr (by simpa only [mul_comm E] using hb)
  have hl := box_log_floor n A t z ht hn hz
  change ((t+1:ℕ):ℝ)/(200000*B^4) - E ≤ _ at hl
  change ((t+1:ℕ):ℝ)/(400000*B^4) ≤ _
  apply le_trans _ hl
  have eq : ((t+1:ℕ):ℝ)/(200000*B^4) = 2*(((t+1:ℕ):ℝ)/(400000*B^4)) := by
    simp only [div_mul_eq_div_div]; ring
  linarith only [he,eq]

private def lagForbidden (d p : ℕ) : Finset ℕ :=
  Finset.range p ∩ {0, (-(2 : ZMod p)).val, (-(d : ZMod p)).val, (-((d:ZMod p)+2)).val}

private theorem lag_classes {d : ℕ} (hd : 6 ∣ d) (p : ℕ) (hp : p.Prime) :
    5*(lagForbidden d p).card ≤ 4*p := by
  have h4 : (lagForbidden d p).card ≤ 4 := (Finset.card_le_card (Finset.inter_subset_right : lagForbidden d p ⊆ _)).trans
    (Finset.card_le_four ..)
  by_cases h : 5 ≤ p
  · omega
  have h2 := hp.two_le
  have h3 : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hp
  obtain e | e : p = 2 ∨ p = 3 := by omega
  · subst p
    have he := (ZMod.natCast_eq_zero_iff d 2).mpr ((by decide : 2 ∣ 6).trans hd)
    simp [lagForbidden,he,show (2:ZMod 2)=0 by decide]
  · subst p
    have he := (ZMod.natCast_eq_zero_iff d 3).mpr ((by decide : 3 ∣ 6).trans hd)
    have sub : lagForbidden d 3 ⊆ ({0, (-(2:ZMod 3)).val} : Finset ℕ) := by
      simp [lagForbidden,he]
    have hc := (Finset.card_le_card sub).trans (Finset.card_le_two ..)
    omega

private theorem residue_dvd {p a k : ℕ} (hp : p.Prime)
    (h : Nat.mod a p = (-(k : ZMod p)).val) : p ∣ a+k := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have he : (a:ZMod p) = - (k:ZMod p) :=
    ZMod.val_injective p (by simpa only [natMod_library,ZMod.val_natCast] using h)
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_add,he,neg_add_cancel]

private theorem error_survives {N z y w : ℕ} (c : ℝ) {a : ℕ} (hwz : w ≤ z) (ha : w < a)
    (hne : chenMinorant N z y a - sieveModel w c a ≠ 0) : survives w a := by
  classical
  by_contra h
  have hm : sieveModel w c a = 0 := by simp [sieveModel,h]
  rw [hm,sub_zero] at hne
  unfold chenMinorant at hne
  split at hne
  · rename_i hr
    apply h
    intro p hp
    have ⟨hpw,hpr⟩ := Nat.mem_primesLE.mp hp
    constructor
    · intro hdiv
      have eq := (Nat.prime_dvd_prime_iff_eq hpr hr.1).mp hdiv
      omega
    · intro hdiv
      have hh := Nat.minFac_le_of_dvd hpr.two_le hdiv
      omega
  · exact hne rfl

-- Off-diagonal correlations of the actual signed arithmetic error have a four-form sieve envelope.
theorem arithmetic_lag_upper (U d w z y N : ℕ) (c : ℝ)
    (h6 : 6 ∣ d) (hw : 2 ≤ w) (hwz : w ≤ z) (hc : 0 ≤ c)
    (hN : N < (z+1)^11) :
    let u := fun p => chenMinorant N z y p - sieveModel w c p
    let F := lagForbidden d
    |lagSum U u d| ≤ (5+c)^2 * (((w+1:ℕ):ℝ) +
      ((U-d+1:ℕ):ℝ)*(∏ p ∈ Nat.primesLE w, (1-((F p).card:ℝ)/p))*Real.exp (brunLoss 200) +
        ((w:ℝ)^1616)^2) := by
  classical
  let u := fun p => chenMinorant N z y p - sieveModel w c p
  let F := lagForbidden d
  let R := Finset.range (U-d+1)
  let A := R.filter fun a => ∀ p ∈ Nat.primesLE w, Nat.mod a p ∉ F p
  have hu (a : ℕ) : |u a| ≤ 5+c := by
    have hm : |sieveModel w c a| ≤ c := by dsimp [sieveModel]; split <;> simp [abs_of_nonneg hc,hc]
    exact (abs_sub _ _).trans (add_le_add (chenMinorant_abs_le hN a) hm)
  have hcap (a : ℕ) : |u a*u (a+d)| ≤ (5+c)^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul (hu a) (hu (a+d)) (abs_nonneg _) (by linarith)
  have hmem (a : ℕ) (hr : a ∈ R) (ha : w < a) (h₁ : u a ≠ 0) (h₂ : u (a+d) ≠ 0) : a ∈ A := by
    have hs := error_survives c hwz ha h₁
    have ht := error_survives c hwz (by omega : w < a+d) h₂
    refine Finset.mem_filter.mpr ⟨hr,?_⟩
    intro p hp h
    have hpr := (Nat.mem_primesLE.mp hp).2
    have he := (Finset.mem_inter.mp h).2
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with e|e|e|e
    · exact (hs p hp).1 (Nat.dvd_of_mod_eq_zero e)
    · exact (hs p hp).2 (residue_dvd (k := 2) hpr (by simpa using e))
    · exact (ht p hp).1 (residue_dvd hpr e)
    · have hdiv : p ∣ a+(d+2) := residue_dvd (k := d+2) hpr
          (by simpa only [Nat.cast_add,Nat.cast_ofNat] using e)
      exact (ht p hp).2 (by simpa only [Nat.add_assoc] using hdiv)
  have hsum : (∑ a ∈ R, |u a*u (a+d)|) ≤
      (∑ a ∈ R, (if a ≤ w then (5+c)^2 else 0)) + ∑ a ∈ R, (if a ∈ A then (5+c)^2 else 0) := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro a hr
    by_cases h : a ≤ w
    · by_cases e : a ∈ A <;> simp only [h,e,↓reduceIte,add_zero] <;> linarith only [hcap a,sq_nonneg (5+c)]
    · by_cases e : a ∈ A
      · simpa [h,e] using hcap a
      · have hz : u a * u (a+d) = 0 := by
          by_contra he
          exact e (hmem a hr (Nat.lt_of_not_ge h) (left_ne_zero_of_mul he) (right_ne_zero_of_mul he))
        simp [h,e,hz]
  have hsmall : (R.filter (fun a => a ≤ w)).card ≤ w+1 :=
    (Finset.card_le_card (t := Finset.range (w+1)) (fun a ha =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp ha).2)) ).trans_eq (Finset.card_range _)
  have hA : A ⊆ R := Finset.filter_subset _ _
  have hfilt : (R.filter fun a => a ∈ A) = A := by ext a; simp only [Finset.mem_filter]; exact and_iff_right_of_imp (fun h => hA h)
  simp only [Finset.sum_ite,Finset.sum_const,nsmul_eq_mul,hfilt] at hsum
  have hBr := (brun_four_residues_bounds w (U-d+1) 200 hw F
    (fun _ => Finset.inter_subset_left) (fun p => (Finset.card_le_card Finset.inter_subset_right).trans
      (Finset.card_le_four ..)) (fun p hp => lag_classes h6 p (Nat.mem_primesLE.mp hp).2)).2
  change (A.card:ℝ) ≤ _ at hBr
  norm_num only [Nat.reduceAdd,Nat.reduceMul,Nat.cast_pow] at hBr
  have hsmall' : ((R.filter (fun a => a ≤ w)).card : ℝ) ≤ ((w+1:ℕ):ℝ) := by exact_mod_cast hsmall
  change |∑ a ∈ R, u a*u (a+d)| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans (hsum.trans ?_)
  linarith only [mul_le_mul_of_nonneg_right hsmall' (sq_nonneg (5+c)),mul_le_mul_of_nonneg_right hBr (sq_nonneg (5+c))]

private theorem squareError_box {N z A B t : ℕ} (ht : 0 < t) (htz : t ≤ z)
    (hsize : t^4 ≤ B) (hN : N ≤ 4*B^2) (f : ℕ → ℕ)
    (hI : ∀ i ≤ B, f i+2 ∈ Finset.Icc A (A+B))
    (hi : Set.InjOn f (Finset.range (B+1) : Set ℕ)) :
    ∑ i ∈ Finset.range (B+1), squareError N z (f i) ≤ (50*(B/t):ℕ) := by
  classical
  let P := (Finset.range (B+1)).filter fun i => f i+2 ∈ largeSquares N z
  have hsub : P.card ≤ ((Finset.Icc A (A+B)) ∩ largeSquares N z).card := by
    apply Finset.card_le_card_of_injOn (fun i => f i+2)
    · intro i hi
      have ⟨hr,h⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_inter.mpr ⟨hI i (Nat.le_of_lt_succ (Finset.mem_range.mp hr)),h⟩
    · intro i h j g e
      exact hi (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp g).1 (Nat.add_right_cancel e)
  calc
    _ = (P.card:ℝ) := by simp [squareError,P]
    _ ≤ _ := by exact_mod_cast hsub.trans (square_tail_short A B N z t ht htz hsize hN)

def boxMix (n A B : ℕ) (u v : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (B+1), u (A+i)*v (n-(A+i))

-- Both summands range over translated intervals of length B.
theorem chen_box_comparison (n A B N z y t : ℕ) (c : ℝ) (M : ℕ → ℝ)
    (hA : A+B ≤ n) (hM : ∀ p, 0 ≤ M p ∧ M p ≤ c)
    (ht : 0 < t) (htz : t ≤ z) (hsize : t^4 ≤ B) (hN : N ≤ 4*B^2)
    (hcut : N < (z+1)*y^3) :
    let e := fun p => chenMinorant N z y p - M p
    boxMix n A B M M + boxMix n A B e chenIndicator + boxMix n A B M e ≤
      boxMix n A B chenIndicator chenIndicator + (1+c)*(50*(B/t):ℕ) := by
  classical
  let C := chenIndicator
  let S := chenMinorant N z y
  let E := squareError N z
  let P := Finset.range (B+1)
  have hC (p : ℕ) : 0 ≤ C p ∧ C p ≤ 1 := by dsimp [C,chenIndicator]; split <;> norm_num
  have hE (p : ℕ) : 0 ≤ E p := by dsimp [E,squareError]; split <;> norm_num
  have hpoint (i : ℕ) :
      M (A+i)*M (n-(A+i)) + (S (A+i)-M (A+i))*C (n-(A+i)) + M (A+i)*(S (n-(A+i))-M (n-(A+i))) ≤
        C (A+i)*C (n-(A+i)) + E (A+i) + c*E (n-(A+i)) := by
    let a := A+i
    let b := n-a
    have h₁ := mul_le_mul_of_nonneg_right (chenMinorant_le N z y a hcut) (hC b).1
    have h₂ := mul_le_mul_of_nonneg_left (chenMinorant_le N z y b hcut) (hM a).1
    have h₃ := mul_le_mul_of_nonneg_left (hC b).2 (hE a)
    have h₄ := mul_le_mul_of_nonneg_right (hM a).2 (hE b)
    change M a*M b + (S a-M a)*C b + M a*(S b-M b) ≤ C a*C b + E a + c*E b
    change S a*C b ≤ (C a+E a)*C b at h₁
    change M a*S b ≤ M a*(C b+E b) at h₂
    linarith only [h₁,h₂,h₃,h₄]
  have hf := squareError_box (N := N) (A := A+2) ht htz hsize hN (fun i => A+i)
    (fun i hi => Finset.mem_Icc.mpr ⟨by omega,by omega⟩) (fun _ _ _ _ he => Nat.add_left_cancel he)
  have hr := squareError_box (N := N) (A := n-(A+B)+2) ht htz hsize hN (fun i => n-(A+i))
    (fun i hi => Finset.mem_Icc.mpr ⟨by omega,by omega⟩) (by
      intro a ha b hb he
      have h₁ := Finset.mem_range.mp ha
      have h₂ := Finset.mem_range.mp hb
      change n-(A+a) = n-(A+b) at he
      omega)
  have hs := Finset.sum_le_sum (s := P) (fun i _ => hpoint i)
  simp only [Finset.sum_add_distrib, ←Finset.mul_sum] at hs
  change (∑ i ∈ P, M (A+i)*M (n-(A+i))) + (∑ i ∈ P, (S (A+i)-M (A+i))*C (n-(A+i))) +
      (∑ i ∈ P, M (A+i)*(S (n-(A+i))-M (n-(A+i)))) ≤ (∑ i ∈ P, C (A+i)*C (n-(A+i))) + _
  change ∑ i ∈ P, E (A+i) ≤ ((50*(B/t):ℕ):ℝ) at hf
  change ∑ i ∈ P, E (n-(A+i)) ≤ ((50*(B/t):ℕ):ℝ) at hr
  linarith only [hs,hf,mul_le_mul_of_nonneg_left hr ((hM 0).1.trans (hM 0).2)]

private theorem box_model_pairs (n A B w : ℕ) (hA : A+B ≤ n) (c : ℝ) :
    boxMix n A B (sieveModel w c) (sieveModel w c) = c^2*((boxPairs n A B w).card:ℝ) := by
  classical
  unfold boxMix boxPairs
  rw [Finset.card_filter]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hle : A+i < n+1 := by have := Finset.mem_range.mp hi; omega
  have he : A+i ∈ siftedPairs (Nat.primesLE w) n ↔ survives w (A+i) ∧ survives w (n-(A+i)) := by
    simp only [siftedPairs,Finset.mem_filter,Finset.mem_range,hle,true_and]
    constructor
    · exact fun h => ⟨fun r hr => ⟨(h r hr).1,(h r hr).2.1⟩,fun r hr => (h r hr).2.2⟩
    · exact fun ⟨h,g⟩ r hr => ⟨(h r hr).1,(h r hr).2,g r hr⟩
  by_cases h : survives w (A+i) <;> by_cases g : survives w (n-(A+i)) <;>
    simp [sieveModel,he,h,g,sq]

-- A genuinely exceptional target forces a signed discrepancy in every admissible summand interval.
theorem exception_box_deficit (X H n A B N z y w t : ℕ) (c : ℝ) (hn : n ∈ exceptions X H)
    (hA : A+B ≤ n) (hw : 4 ≤ w) (hscale : w^4000 ≤ B+1) (hc : 0 ≤ c)
    (ht : 0 < t) (htz : t ≤ z) (hsize : t^4 ≤ B) (hN : N ≤ 4*B^2)
    (hcut : N < (z+1)*y^3) :
    let M := sieveModel w c
    let e := fun p => chenMinorant N z y p - M p
    c^2*(((B+1:ℕ):ℝ)/(400000*(1+4*Real.log w)^4)) - (1+c)*(50*(B/t):ℕ) ≤
      -(boxMix n A B e chenIndicator + boxMix n A B M e) := by
  classical
  let M := sieveModel w c
  let e := fun p => chenMinorant N z y p - M p
  have ⟨_,hn6,hnc⟩ := Finset.mem_filter.mp hn
  have hz₀ : boxMix n A B chenIndicator chenIndicator = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hle : A+i ≤ n := by have := Finset.mem_range.mp hi; omega
    by_cases h : chen (A+i)
    · have hh : ¬chen (n-(A+i)) := fun hh => hnc ⟨A+i,n-(A+i),h,hh,Nat.add_sub_of_le hle⟩
      simp [chenIndicator,hh]
    · simp [chenIndicator,h]
  have hb := mul_le_mul_of_nonneg_left (power_cutoff_log_floor n A B w hA hn6 hw hscale) (sq_nonneg c)
  rw [←box_model_pairs n A B w hA c] at hb
  have hm (p : ℕ) : 0 ≤ M p ∧ M p ≤ c := by dsimp [M,sieveModel]; split <;> simp [hc]
  have h := chen_box_comparison n A B N z y t c M hA hm ht htz hsize hN hcut
  change boxMix n A B M M + boxMix n A B e chenIndicator + boxMix n A B M e ≤
    boxMix n A B chenIndicator chenIndicator + (1+c)*(50*(B/t):ℕ) at h
  rw [hz₀] at h
  change _ ≤ -(boxMix n A B e chenIndicator + boxMix n A B M e)
  change _ ≤ boxMix n A B M M at hb
  linarith only [hb,h]

private theorem small_power_cost (B N t : ℕ) (ht : 0 < t) (hB : t^4 ≤ B) (hN : N ≤ 4*B^2) :
    t*Nat.log 2 N ≤ 8*(B/t) := by
  let W := B/t^2
  have ht' : 0 < t^2 := Nat.pow_pos ht
  have hw : t^2 ≤ W := (Nat.le_div_iff_mul_le ht').mpr (by simpa only [←pow_add] using hB)
  have hw₁ : 1 ≤ W := ht'.trans_le hw
  have hb : B ≤ 2*W^2 := by
    have hrem := Nat.mod_lt B ht'
    have he := Nat.mod_add_div B (t^2)
    change Nat.mod B (t^2) + t^2*W = B at he
    rw [natMod_library] at he
    have hmul := Nat.mul_le_mul_right W hw
    have hself : W ≤ W*W := Nat.le_mul_of_pos_right W hw₁
    nlinarith only [he,hrem,hw,hmul,hself]
  have hpow : N ≤ 2^(4+W*4) := by
    rw [pow_add,pow_mul]
    have hnb : N ≤ 16*W^4 := by nlinarith only [hN,Nat.pow_le_pow_left hb 2]
    exact hnb.trans (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) 4))
  have hl : Nat.log 2 N ≤ 8*W := by
    have h := Nat.log_mono_right (b := 2) hpow
    rw [Nat.log_pow (by decide : 1 < 2)] at h
    omega
  have hW : t*W ≤ B/t := (Nat.le_div_iff_mul_le ht).mpr (by
    rw [show t*W*t = W*t^2 by ring]; exact Nat.div_mul_le_self _ _)
  have h := Nat.mul_le_mul_left t hl
  nlinarith only [h,hW]

-- In a square-root-length interval only few composite prime powers contribute to Λ.
private theorem composite_powers_in_box (A B N t : ℕ) (ht : 0 < t) (hB : t^4 ≤ B)
    (hN : N ≤ 4*B^2) :
    (((Finset.Icc A (A+B)).filter (fun n => n ≤ N ∧ IsPrimePow n ∧ ¬n.Prime)).card) ≤
      58*(B/t) := by
  classical
  let T := (Finset.Icc 1 t) ×ˢ (Finset.Icc 1 (Nat.log 2 N))
  let P := (Finset.Icc A (A+B)).filter (fun n => n ≤ N ∧ IsPrimePow n ∧ ¬n.Prime)
  have hs : P ⊆ ((Finset.Icc A (A+B)) ∩ largeSquares N t) ∪ T.image (fun e => e.1^e.2) := by
    intro n hn
    obtain ⟨hI,hnN,hpow,hnot⟩ := Finset.mem_filter.mp hn
    obtain ⟨p,k,pr,hk,he⟩ := (isPrimePow_nat_iff n).mp hpow
    have hk2 : 2 ≤ k := by
      by_contra! h
      have : k=1 := by omega
      have ep : p=n := by simpa only [this,pow_one] using he
      exact hnot (ep ▸ pr)
    have hpN : p ≤ N := ((Nat.le_self_pow hk.ne' p).trans_eq he).trans hnN
    by_cases h : p ≤ t
    · apply Finset.mem_union_right
      have hlog : k ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide)
        (((Nat.pow_le_pow_left pr.two_le k).trans_eq he).trans hnN)
      exact Finset.mem_image.mpr ⟨(p,k),Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨pr.pos,h⟩,
        Finset.mem_Icc.mpr ⟨hk,hlog⟩⟩,he⟩
    · apply Finset.mem_union_left
      refine Finset.mem_inter.mpr ⟨hI,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_,hnN⟩,p,
        Finset.mem_Icc.mpr ⟨by omega,hpN⟩,?_⟩⟩
      · rw [←he]; exact Nat.pow_pos pr.pos
      · rw [←he]; exact Nat.pow_dvd_pow p hk2
  have hT : (T.image (fun e => e.1^e.2)).card ≤ t*Nat.log 2 N :=
    Finset.card_image_le.trans (by simp [T,Nat.card_Icc])
  have h := (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (square_tail_short A B N t t ht le_rfl hB hN) hT))
  have hlog := small_power_cost B N t ht hB hN
  exact h.trans (by omega)

private noncomputable def normalizedLambda (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n / Real.log n

private theorem normalizedLambda_bounds (n : ℕ) : 0 ≤ normalizedLambda n ∧ normalizedLambda n ≤ 1 := by
  by_cases h : 1 < n
  · have hl : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast h)
    exact ⟨div_nonneg ArithmeticFunction.vonMangoldt_nonneg hl.le,
      (div_le_one hl).mpr ArithmeticFunction.vonMangoldt_le_log⟩
  · obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    all_goals norm_num [normalizedLambda]

-- In a rough shifted triple, two nearby prime factors force membership in this set.
private def nearProducts (N z Y : ℕ) : Finset ℕ :=
  (Finset.range (Y+1)).biUnion (largeProducts N z)

private theorem nearProducts_of_triple {m N z Y a b c : ℕ} (hm : 0 < m) (hN : m ≤ N)
    (hr : z < m.minFac) (hf : m.primeFactorsList = [a,b,c])
    (hg : b-a ≤ Y ∨ c-b ≤ Y) : m ∈ nearProducts N z Y := by
  have hp := Nat.prod_primeFactorsList hm.ne'
  rw [hf] at hp
  simp only [List.prod_cons,List.prod_nil,mul_one] at hp
  have hs := (Nat.primeFactorsList_sorted m).pairwise
  rw [hf] at hs
  have hab : a ≤ b := (List.pairwise_cons.mp hs).1 _ (by simp)
  have hbc : b ≤ c := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1 _ (by simp)
  have insertPair (d e k : ℕ) (hde : d ≤ e) (hd : d ∈ m.primeFactorsList)
      (he : m = d*e*k) (hdif : e-d ≤ Y) : m ∈ nearProducts N z Y := by
    have hpd := Nat.mem_primeFactorsList'.mp hd
    have hzd := hr.trans_le (Nat.minFac_le_of_dvd hpd.1.two_le hpd.2.1)
    have hdN := (Nat.le_of_dvd hm hpd.2.1).trans hN
    refine Finset.mem_biUnion.mpr ⟨e-d,Finset.mem_range.mpr (by omega),?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm,hN⟩,d,Finset.mem_Icc.mpr ⟨hzd,hdN⟩,k,?_⟩
    rwa [Nat.add_sub_of_le hde]
  rcases hg with h | h
  · exact insertPair a b c hab (by simp [hf]) (by rw [←hp]; ring) h
  · exact insertPair b c a hbc (by simp [hf]) (by rw [←hp]; ring) h

-- The allowance is paid only once when both gaps of the triple are small.
private theorem nearProducts_short (A B N z t Y u : ℕ) (hu : 0 < u) (hwidth : (Y+1)*u ≤ t)
    (htz : t ≤ z) (hB : t^4 ≤ B) (hN : N ≤ 4*B^2) :
    ((Finset.Icc A (A+B)) ∩ nearProducts N z Y).card ≤ 50*(B/u) := by
  classical
  have ht : 0 < t := lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos Y) hu) hwidth
  let I := Finset.Icc A (A+B)
  have hc : I ∩ nearProducts N z Y ⊆ (Finset.range (Y+1)).biUnion (fun h => I ∩ largeProducts N z h) := by
    intro m hm
    obtain ⟨hi,hn⟩ := Finset.mem_inter.mp hm
    obtain ⟨h,hh,hp⟩ := Finset.mem_biUnion.mp hn
    exact Finset.mem_biUnion.mpr ⟨h,hh,Finset.mem_inter.mpr ⟨hi,hp⟩⟩
  have hfloor : (Y+1)*(B/t) ≤ B/u := (Nat.le_div_iff_mul_le hu).mpr (calc
    (Y+1)*(B/t)*u = (B/t)*((Y+1)*u) := by ring
    _ ≤ (B/t)*t := Nat.mul_le_mul_left _ hwidth
    _ ≤ B := Nat.div_mul_le_self _ _)
  calc
    _ ≤ _ := (Finset.card_le_card hc).trans Finset.card_biUnion_le
    _ ≤ ∑ h ∈ Finset.range (Y+1), 50*(B/t) := Finset.sum_le_sum fun h _ => product_tail_short A B N z t h ht htz hB hN
    _ = 50*((Y+1)*(B/t)) := by simp; ring
    _ ≤ _ := Nat.mul_le_mul_left 50 hfloor

-- Remove the triple penalty only at shifts in the sparse near-product set.
private noncomputable def separatedShiftedWeight (N z y Y p : ℕ) : ℝ :=
  if p+2 ≤ N ∧ z < (p+2).minFac then
    1 - ((smallPrimeCount y (p+2) +
      (if p+2 ∈ nearProducts N z Y then 0 else triplePenalty y (p+2).primeFactorsList) : ℕ):ℝ)/2
  else 0

-- This change of the actual shifted Chen weight costs a power saving in every box.
theorem separated_triples_in_box (A B N z y t Y u : ℕ) (hu : 0 < u) (hwidth : (Y+1)*u ≤ t)
    (htz : t ≤ z) (hB : t^4 ≤ B) (hN : N ≤ 4*B^2)
    (v : ℕ → ℝ) (V : ℝ) (hV : 0 ≤ V) (hv : ∀ p ∈ Finset.Icc A (A+B), |v p| ≤ V) :
    (∑ p ∈ Finset.Icc A (A+B), |v p*(normalizedLambda p*
      (separatedShiftedWeight N z y Y p - shiftedChenWeight N z y p))|) ≤
        50*(B/u : ℕ)*V := by
  classical
  let I := Finset.Icc A (A+B)
  let S := I.filter (fun p => p+2 ∈ nearProducts N z Y)
  have hcard : S.card ≤ 50*(B/u) := by
    apply le_trans _ (nearProducts_short (A+2) B N z t Y u hu hwidth htz hB hN)
    apply Finset.card_le_card_of_injOn (fun p => p+2)
    · intro p hp
      obtain ⟨hi,hm⟩ := Finset.mem_filter.mp hp
      obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hi
      change p+2 ∈ (Finset.Icc (A+2) (A+2+B)) ∩ nearProducts N z Y
      exact Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hm⟩
    · intro a _ b _ h
      exact Nat.add_right_cancel h
  have hd (p : ℕ) : |separatedShiftedWeight N z y Y p - shiftedChenWeight N z y p| ≤
      if p+2 ∈ nearProducts N z Y then 1 else 0 := by
    unfold separatedShiftedWeight shiftedChenWeight
    by_cases h : p+2 ≤ N ∧ z < (p+2).minFac <;> by_cases h' : p+2 ∈ nearProducts N z Y
    all_goals simp only [h,h',↓reduceIte,Nat.add_zero,Nat.cast_add,sub_self,abs_zero]
    all_goals norm_num
    have h₁ : (triplePenalty y (p+2).primeFactorsList : ℝ) ≤ 2 := by exact_mod_cast triplePenalty_le_two y (p+2).primeFactorsList
    rw [abs_le]
    constructor <;> linarith [show 0 ≤ (triplePenalty y (p+2).primeFactorsList : ℝ) by positivity]
  have he (p : ℕ) (hp : p ∈ I) : |v p*(normalizedLambda p*
      (separatedShiftedWeight N z y Y p - shiftedChenWeight N z y p))| ≤
      if p+2 ∈ nearProducts N z Y then V else 0 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (normalizedLambda_bounds p).1]
    have hLam := (normalizedLambda_bounds p).2
    have hh := hd p
    split <;> rename_i hm <;> simp only [hm,↓reduceIte] at hh
    · calc _ ≤ V*(1*1) := mul_le_mul (hv p hp)
            (mul_le_mul hLam hh (abs_nonneg _) (by norm_num)) (mul_nonneg (normalizedLambda_bounds p).1 (abs_nonneg _)) hV
           _ = V := by ring
    · have hz' := le_antisymm hh (abs_nonneg _)
      rw [hz',mul_zero,mul_zero]
  calc
    _ ≤ ∑ p ∈ I, (if p+2 ∈ nearProducts N z Y then V else 0) := Finset.sum_le_sum he
    _ = (S.card : ℝ)*V := by
      rw [←Finset.sum_filter]
      simp [S]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hV

-- A switched triple can lower the weight to zero. Only three distinct small
-- prime divisors can make the true shifted weight strictly negative.
private theorem triple_excess (m y : ℕ) :
    smallPrimeCount y m + triplePenalty y m.primeFactorsList - 2 = smallPrimeCount y m - 2 := by
  by_cases ht : triplePenalty y m.primeFactorsList = 0
  · simp [ht]
  have hform : ∃ a b c, m.primeFactorsList = [a,b,c] := by
    cases hh : m.primeFactorsList with
    | nil => simp [hh,triplePenalty] at ht
    | cons a l =>
      cases l with
      | nil => simp [hh,triplePenalty] at ht
      | cons b l =>
        cases l with
        | nil => simp [hh,triplePenalty] at ht
        | cons c l =>
          cases l with
          | nil => exact ⟨a,b,c,rfl⟩
          | cons e l => simp [hh,triplePenalty] at ht
  obtain ⟨a,b,c,he⟩ := hform
  have hsort := (Nat.primeFactorsList_sorted m).pairwise
  rw [he] at hsort
  have hbc : b ≤ c := (List.pairwise_cons.mp (List.pairwise_cons.mp hsort).2).1 _ (by simp)
  have hyb : y ≤ b := by by_contra! hb; simp [he,triplePenalty,show ¬ y ≤ b by omega] at ht
  let S := m.primeFactors.filter (fun q => q < y)
  have hmem (q : ℕ) (hq : q ∈ S) : q=a ∧ q<y := by
    obtain ⟨hs,hsmall⟩ := Finset.mem_filter.mp hq
    have hm : q ∈ m.primeFactorsList := List.mem_toFinset.mp hs
    simp only [he,List.mem_cons,List.not_mem_nil,or_false] at hm
    exact ⟨by rcases hm with h|h|h <;> omega,hsmall⟩
  by_cases hya : y ≤ a
  · have hS : S=∅ := Finset.eq_empty_iff_forall_notMem.mpr fun q hq => by have := hmem q hq; omega
    have hs : smallPrimeCount y m=0 := by change S.card=0; simp [hS]
    simp [he,triplePenalty,hyb,hya,hs]
  · have hS : S ⊆ {a} := fun q hq => Finset.mem_singleton.mpr (hmem q hq).1
    have hs : smallPrimeCount y m ≤ 1 := (Finset.card_le_card hS).trans (by simp)
    simp only [he,triplePenalty,hyb,hya,↓reduceIte]
    omega

theorem shifted_negative_mass (N z y p : ℕ) :
    2*max 0 (-(shiftedChenWeight N z y p)) =
      if p+2 ≤ N ∧ z < (p+2).minFac then ((smallPrimeCount y (p+2)-2:ℕ):ℝ) else 0 := by
  unfold shiftedChenWeight
  split <;> rename_i h
  · rw [←triple_excess (p+2) y]
    let a := smallPrimeCount y (p+2) + triplePenalty y (p+2).primeFactorsList
    change 2*max 0 (-(1-(a:ℝ)/2)) = ((a-2:ℕ):ℝ)
    by_cases ha : 2≤a
    · have ha' : (2:ℝ) ≤ a := by exact_mod_cast ha
      rw [max_eq_right (by linarith),Nat.cast_sub ha,Nat.cast_ofNat]; ring
    · have h' : (a:ℝ) ≤ 2 := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge ha))
      rw [max_eq_left (by linarith),
          Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero,mul_zero]
  · simp

private theorem excess_le_triples (k : ℕ) : k-2 ≤ k.choose 3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : 2≤k
    · have hp := Nat.choose_pos hk
      rw [show (k+1).choose 3 = k.choose 2 + k.choose 3 from Nat.choose_succ_succ k 2]
      omega
    · omega

private def smallTriples (z y : ℕ) : Finset (Finset ℕ) :=
  ((Nat.primesLE y).filter (fun p => z<p ∧ p<y)).powersetCard 3

private theorem small_divisor_choices (m z y j : ℕ) (hz : z < m.minFac) :
    (smallPrimeCount y m).choose j ≤
      ((((Nat.primesLE y).filter (fun p => z<p ∧ p<y)).powersetCard j).filter
        (fun U => (∏ d ∈ U, d) ∣ m)).card := by
  classical
  let S := m.primeFactors.filter (fun d => d<y)
  have hsub : S.powersetCard j ⊆ (((Nat.primesLE y).filter (fun p => z<p ∧ p<y)).powersetCard j).filter (fun T => (∏ d ∈ T, d) ∣ m) := by
    intro T hT
    obtain ⟨hTS,hthree⟩ := Finset.mem_powersetCard.mp hT
    have hpr (d : ℕ) (hd : d ∈ T) : d ∈ m.primeFactors := (Finset.mem_filter.mp (hTS hd)).1
    have hnum : (∏ d ∈ T, d) ∣ m := (Finset.prod_dvd_prod_of_subset T m.primeFactors id (fun d hd => hpr d hd)).trans m.prod_primeFactors_dvd
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_,hthree⟩,hnum⟩
    intro d hd
    have hp := (Nat.mem_primeFactors.mp (hpr d hd)).1
    have hdy := (Finset.mem_filter.mp (hTS hd)).2
    have hdz := hz.trans_le (Nat.minFac_le_of_dvd hp.two_le (Nat.dvd_of_mem_primeFactors (hpr d hd)))
    exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hdy.le,hp⟩,hdz,hdy⟩
  change S.card.choose j ≤ _
  simpa only [Finset.card_powersetCard] using Finset.card_le_card hsub

private theorem negative_triple_witnesses (N z y p : ℕ) :
    2*max 0 (-(shiftedChenWeight N z y p)) ≤
      ∑ T ∈ smallTriples z y, (if p+2 ≤ N ∧ (∏ d ∈ T, d) ∣ p+2 then (1:ℝ) else 0) := by
  classical
  rw [shifted_negative_mass]
  split <;> rename_i h
  · let m := p+2
    have hb := (excess_le_triples (smallPrimeCount y m)).trans (small_divisor_choices m z y 3 h.2)
    rw [Finset.sum_boole]
    simp only [smallTriples,h.1,true_and]
    exact_mod_cast hb
  · exact Finset.sum_nonneg fun _ _ => by split <;> norm_num

-- The sign loss of the normalized coefficient is bounded by the third reciprocal prime moment.
-- Distinct witnesses have multiplicity, which is already accounted for by the factorial.
private noncomputable def negativeChen (N z y p : ℕ) : ℝ :=
  max 0 (-(normalizedLambda p*shiftedChenWeight N z y p))

theorem chen_negative_sum (N z y : ℕ) :
    12*(∑ p ∈ Finset.range (N+1), negativeChen N z y p) ≤
      N*(∑ d ∈ (Nat.primesLE y).filter (fun d => z<d ∧ d<y), ((d:ℝ))⁻¹)^3 := by
  classical
  let P := (Nat.primesLE y).filter (fun d => z<d ∧ d<y)
  let T := smallTriples z y
  let I := Finset.range (N+1)
  let v := fun u : Finset ℕ => ∏ d ∈ u, d
  have hneg (p : ℕ) : negativeChen N z y p ≤ max 0 (-(shiftedChenWeight N z y p)) := by
    unfold negativeChen
    rw [←mul_neg,←mul_zero (normalizedLambda p),←mul_max_of_nonneg _ _ (normalizedLambda_bounds p).1]
    simpa only [mul_zero] using mul_le_of_le_one_left (le_max_left 0 (-(shiftedChenWeight N z y p))) (normalizedLambda_bounds p).2
  have hsum := Finset.sum_le_sum (s := I) (fun p _ => (mul_le_mul_of_nonneg_left (hneg p) (by norm_num : (0:ℝ) ≤ 2)).trans (negative_triple_witnesses N z y p))
  rw [←Finset.mul_sum,Finset.sum_comm] at hsum
  have hfreq (u : Finset ℕ) (hu : u ∈ T) :
      (∑ p ∈ I, if p+2 ≤ N ∧ v u ∣ p+2 then (1:ℝ) else 0) ≤ (N:ℝ)*(v u:ℝ)⁻¹ := by
    have hpos : 0 < v u := Finset.prod_pos fun d hd =>
      (Nat.mem_primesLE.mp (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hu).1 hd)).1).2.pos
    let S := I.filter (fun p => p+2 ≤ N ∧ v u ∣ p+2)
    have hc : S.card ≤ (Finset.Icc 1 (N/v u)).card := by
      apply Finset.card_le_card_of_injOn (fun p => (p+2)/v u)
      · intro p hp
        obtain ⟨_,hN,hdiv⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdiv) hpos,Nat.div_le_div_right hN⟩
      · intro p hp q hq he
        have hh := congrArg (· * v u) he
        change (p+2)/v u*v u = (q+2)/v u*v u at hh
        rw [Nat.div_mul_cancel (Finset.mem_filter.mp hp).2.2,Nat.div_mul_cancel (Finset.mem_filter.mp hq).2.2] at hh
        omega
    have hh : S.card*v u ≤ N := (Nat.mul_le_mul_right _ (by simpa [Nat.card_Icc] using hc)).trans (Nat.div_mul_le_self N (v u))
    rw [Finset.sum_boole,←div_eq_mul_inv,le_div_iff₀ (by exact_mod_cast hpos : (0:ℝ)<v u)]
    exact_mod_cast hh
  have hb := Finset.sum_le_sum hfreq
  rw [←Finset.mul_sum] at hb
  have he : (∑ u ∈ T, (v u:ℝ)⁻¹) = ErdosStraus.RoughEstimates.elementary P (fun d => (d:ℝ)⁻¹) 3 := by
    unfold ErdosStraus.RoughEstimates.elementary
    apply Finset.sum_congr rfl
    intro u _
    simp [v,Finset.prod_inv_distrib]
  rw [he] at hb
  have hm := ErdosStraus.RoughEstimates.elementary_le_sum_pow_div_factorial P (fun d => (d:ℝ)⁻¹)
    (fun _ _ => by positivity) 3
  norm_num at hm
  have hh := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg N)
  change 2*(∑ p ∈ I, negativeChen N z y p) ≤ ∑ u ∈ T, ∑ p ∈ I, (if p+2≤N ∧ v u ∣ p+2 then 1 else 0) at hsum
  change 12*(∑ p ∈ I, negativeChen N z y p) ≤ (N:ℝ)*(∑ d ∈ P, (d:ℝ)⁻¹)^3
  linarith only [hsum,hb,hh]

-- Summand windows may be selected at any family of starts. Averaging pays no endpoint error.
theorem chen_negative_in_sliding_boxes (N z y B : ℕ) (C : Finset ℕ) (hC : ∀ A ∈ C, A+B ≤ N) :
    12*(∑ A ∈ C, ∑ i ∈ Finset.range (B+1), negativeChen N z y (A+i)) ≤
      ((B+1:ℕ):ℝ)*N*(∑ d ∈ (Nat.primesLE y).filter (fun d => z<d ∧ d<y), ((d:ℝ))⁻¹)^3 := by
  let F := negativeChen N z y
  have hh (i : ℕ) (hi : i ∈ Finset.range (B+1)) :
      (∑ A ∈ C, F (A+i)) ≤ ∑ p ∈ Finset.range (N+1), F p := by
    rw [←Finset.sum_image (f := F) (show Set.InjOn (fun A : ℕ => A+i) (C : Set ℕ) from fun _ _ _ _ eq => Nat.add_right_cancel eq)]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => le_max_left 0 _)
    apply Finset.image_subset_iff.mpr
    intro A hA
    have h := hC A hA
    have h' := Finset.mem_range.mp hi
    exact Finset.mem_range.mpr (by omega)
  have h := Finset.sum_le_sum hh
  rw [Finset.sum_comm,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h
  have he := mul_le_mul_of_nonneg_left (chen_negative_sum N z y) (Nat.cast_nonneg (B+1))
  change 12*(∑ A ∈ C, ∑ i ∈ Finset.range (B+1), F (A+i)) ≤ _
  linarith only [mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 12),he]

-- If m+2=d*k has no small factor and m is prime, k avoids two residue classes.
private noncomputable def cofactorRoots (d p : ℕ) : Finset ℕ :=
  if p.Prime then {0, ((2:ZMod p)*(d:ZMod p)⁻¹).val} else ∅

private theorem cofactorRoots_range (d p : ℕ) : cofactorRoots d p ⊆ Finset.range p := by
  intro a ha
  by_cases hp : p.Prime
  · let : NeZero p := ⟨hp.ne_zero⟩
    simp only [cofactorRoots,hp,↓reduceIte,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact Finset.mem_range.mpr hp.pos
    · exact Finset.mem_range.mpr (ZMod.val_lt _)
  · simp [cofactorRoots,hp] at ha

private theorem cofactorRoots_card (d p : ℕ) : (cofactorRoots d p).card ≤ 2 := by
  unfold cofactorRoots; split
  · exact Finset.card_le_two
  · simp

private theorem cofactorRoots_two (d : ℕ) : cofactorRoots d 2={0} := by
  simp only [cofactorRoots,Nat.prime_two,↓reduceIte]
  rw [show (2:ZMod 2)=0 by decide,zero_mul]
  decide

private theorem cofactorRoots_odd (d p : ℕ) (hp : p.Prime) (hp' : 2<p) (hd : ¬p ∣ d) :
    (cofactorRoots d p).card=2 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have hcop : d.Coprime p := (hp.coprime_iff_not_dvd.mpr hd).symm
  have hinv := ZMod.coe_mul_inv_eq_one d hcop
  have hne : (0:ℕ) ≠ ((2:ZMod p)*(d:ZMod p)⁻¹).val := by
    intro h
    have e : (2:ZMod p)*(d:ZMod p)⁻¹=0 := ZMod.val_injective p (by simpa using h.symm)
    have eq := congrArg (fun a : ZMod p => (d:ZMod p)*a) e
    rw [show (d:ZMod p)*(2*(d:ZMod p)⁻¹)=2*((d:ZMod p)*(d:ZMod p)⁻¹) by ring,hinv,mul_one,mul_zero] at eq
    have hh : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using eq)
    exact (Nat.not_le_of_gt hp') (Nat.le_of_dvd (by decide) hh)
  simpa only [cofactorRoots,hp,↓reduceIte] using Finset.card_pair hne

private theorem cofactor_avoids {p d k m : ℕ} (hp : p.Prime) (hpm : p < m) (hm : m.Prime)
    (hrough : p < (m+2).minFac) (he : m+2=d*k) :
    Nat.mod k p ∉ cofactorRoots d p := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have hmiss : ¬p ∣ m+2 := fun h => (Nat.not_le_of_gt hrough) (Nat.minFac_le_of_dvd hp.two_le h)
  have hd : ¬p ∣ d := fun h => hmiss (he ▸ dvd_mul_of_dvd_left h k)
  have hk : ¬p ∣ k := fun h => hmiss (he ▸ dvd_mul_of_dvd_right h d)
  have hm' : ¬p ∣ m := fun h => hpm.ne ((Nat.dvd_prime hm).mp h |>.resolve_left hp.ne_one)
  intro h
  simp only [cofactorRoots,hp,↓reduceIte,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with h|h
  · exact hk (Nat.dvd_of_mod_eq_zero h)
  · have eq : (k:ZMod p)=2*(d:ZMod p)⁻¹ := ZMod.val_injective p (by simpa only [ZMod.val_natCast,natMod_library] using h)
    have hcop : d.Coprime p := (hp.coprime_iff_not_dvd.mpr hd).symm
    have hc : (m:ZMod p)+2=(d:ZMod p)*(k:ZMod p) := by exact_mod_cast congrArg (fun a : ℕ => (a:ZMod p)) he
    rw [eq,show (d:ZMod p)*(2*(d:ZMod p)⁻¹)=2*((d:ZMod p)*(d:ZMod p)⁻¹) by ring,ZMod.coe_mul_inv_eq_one d hcop,mul_one] at hc
    exact hm' ((ZMod.natCast_eq_zero_iff _ _).mp (by linear_combination hc))

private theorem cofactor_euler (d w : ℕ) (hw : 2≤w) (hcop : ∀ p ∈ Nat.primesLE w, ¬p ∣ d) :
    (∏ p ∈ Nat.primesLE w, (1-((cofactorRoots d p).card:ℝ)/p))*(Real.log w)^2 ≤ 2 := by
  classical
  let O := (Nat.primesLE w).erase 2
  let g := fun p : ℕ => 1-((cofactorRoots d p).card:ℝ)/p
  let t := fun p : ℕ => (p:ℝ)/((p:ℝ)-1)
  have h2 : 2 ∈ Nat.primesLE w := Nat.mem_primesLE.mpr ⟨hw,Nat.prime_two⟩
  have htwo : g 2=1/2 := by norm_num [g,cofactorRoots_two]
  have hset : O = Conjectures.Goldbach.BeaumontScaledDeletionSurvival_aux.GoldbachSieve.oddPrimes w := by
    ext p
    simp only [O,Finset.mem_erase,Nat.mem_primesLE,Conjectures.Goldbach.BeaumontScaledDeletionSurvival_aux.GoldbachSieve.mem_oddPrimes]
    constructor
    · rintro ⟨hne,hle,hp⟩; exact ⟨hp,by have := hp.two_le; omega,hle⟩
    · rintro ⟨hp,hl,hu⟩; exact ⟨by omega,hu,hp⟩
  have hlog := Conjectures.Goldbach.BeaumontScaledDeletionSurvival_aux.GoldbachSieve.log_le_twice_odd_product w hw
  change Real.log (w:ℝ) ≤ 2*(∏ p ∈ Conjectures.Goldbach.BeaumontScaledDeletionSurvival_aux.GoldbachSieve.oddPrimes w,t p) at hlog
  rw [←hset] at hlog
  have hpdata (p : ℕ) (hp : p ∈ O) : 2 < (p:ℝ) ∧ g p=1-2/(p:ℝ) := by
    have h := (Finset.mem_erase.mp hp)
    have hpr := (Nat.mem_primesLE.mp h.2).2
    have hlt : 2<p := by have := hpr.two_le; omega
    exact ⟨by exact_mod_cast hlt,by simp only [g,cofactorRoots_odd d p hpr hlt (hcop p h.2),Nat.cast_ofNat]⟩
  have hg (p : ℕ) (hp : p ∈ O) : 0 ≤ g p := by
    obtain ⟨hl,he⟩ := hpdata p hp; rw [he]; exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hl.le)
  have hpoint (p : ℕ) (hp : p ∈ O) : g p*(t p)^2 ≤ 1 := by
    obtain ⟨hl,he⟩ := hpdata p hp; rw [he]; dsimp [t]
    field_simp [show (0:ℝ)<p by linarith,show (0:ℝ)<p-1 by linarith]
    nlinarith
  have hprod : (∏ p ∈ O,g p)*(∏ p ∈ O,t p)^2 ≤ 1 := by
    rw [←Finset.prod_pow,←Finset.prod_mul_distrib]
    exact (Finset.prod_le_prod₀ (fun p hp => mul_nonneg (hg p hp) (sq_nonneg _)) hpoint).trans_eq (by simp)
  have hwlog : 0 ≤ Real.log (w:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤w by omega))
  have hsq := pow_le_pow_left₀ hwlog hlog 2
  have hm := mul_le_mul_of_nonneg_left hsq (Finset.prod_nonneg hg)
  have he := Finset.mul_prod_erase (Nat.primesLE w) g h2
  rw [htwo] at he
  change (∏ p ∈ Nat.primesLE w,g p)*(Real.log w)^2 ≤ 2
  rw [←he]; change (1/2:ℝ)*(∏ p ∈ O,g p)*_ ≤ 2
  linarith only [hm,hprod]

private theorem cofactor_sifted_count (N w z K d : ℕ) (hw : 2 ≤ w) (hwz : w ≤ z) (hd : 0<d)
    (hfree : ∀ r ∈ Nat.primesLE w, ¬r ∣ d) :
    let W := w^(8*(K+2))
    let S := (Finset.range (N+1)).filter (fun m => m.Prime ∧ w < m ∧ z<(m+2).minFac ∧ m+2≤N ∧ d ∣ m+2)
    (S.card:ℝ)*(Real.log w)^2 ≤ 2*Real.exp (brunLoss K)*((N:ℝ)/d+1) + (W:ℝ)^2*(Real.log w)^2 := by
  classical
  let x := N/d+1
  let S := (Finset.range (N+1)).filter (fun m => m.Prime ∧ w < m ∧ z<(m+2).minFac ∧ m+2≤N ∧ d ∣ m+2)
  let T := (Finset.range x).filter (fun k => ∀ p ∈ Nat.primesLE w, Nat.mod k p ∉ cofactorRoots d p)
  have ht : S.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (fun m => (m+2)/d)
    · intro m hm
      obtain ⟨_,hpr,hgt,hr,hN,hdiv⟩ := Finset.mem_filter.mp hm
      have hk : (m+2)/d ≤ N/d := Nat.div_le_div_right hN
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [x]; omega),?_⟩
      intro p hp
      obtain ⟨hpw,hp'⟩ := Nat.mem_primesLE.mp hp
      exact cofactor_avoids hp' (hpw.trans_lt hgt) hpr ((hpw.trans hwz).trans_lt hr) (Nat.mul_div_cancel' hdiv).symm
    · intro a ha b hb he
      have hh := congrArg (· * d) he
      change (a+2)/d*d=(b+2)/d*d at hh
      rw [Nat.div_mul_cancel (Finset.mem_filter.mp ha).2.2.2.2.2,Nat.div_mul_cancel (Finset.mem_filter.mp hb).2.2.2.2.2] at hh
      omega
  have hlocal (p : ℕ) (hp : p ∈ Nat.primesLE w) : 5*(cofactorRoots d p).card ≤ 4*p := by
    by_cases hh : p=2
    · subst p; simp [cofactorRoots_two]
    · have := (Nat.mem_primesLE.mp hp).2.two_le
      have := cofactorRoots_card d p
      omega
  have h := (brun_four_residues_bounds w x K hw (cofactorRoots d) (cofactorRoots_range d)
    (fun p => (cofactorRoots_card d p).trans (by decide)) hlocal).2
  let V := ∏ p ∈ Nat.primesLE w, (1-((cofactorRoots d p).card:ℝ)/p)
  let W := w^(8*(K+2))
  have hh : (S.card:ℝ) ≤ (x:ℝ)*V*Real.exp (brunLoss K)+(W:ℝ)^2 := (by exact_mod_cast ht : (S.card:ℝ) ≤ T.card).trans h
  have hx : (x:ℝ) ≤ (N:ℝ)/d+1 := by
    dsimp [x]; push_cast
    apply add_le_add_left
    exact (le_div_iff₀ (by exact_mod_cast hd)).mpr (by exact_mod_cast Nat.div_mul_le_self N d)
  have hV := cofactor_euler d w hw hfree
  change V*(Real.log w)^2 ≤ 2 at hV
  have hmul := mul_le_mul_of_nonneg_left hV (show 0≤(x:ℝ)*Real.exp (brunLoss K) by positivity)
  have hmul' := mul_le_mul_of_nonneg_left hx (show 0≤2*Real.exp (brunLoss K) by positivity)
  change (S.card:ℝ)*(Real.log w)^2 ≤ _
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (Real.log w)),hmul,hmul']

-- Bound the negative part with the genuine prime condition and with roughness on m+2.
theorem chen_prime_negative_sieved (N z y w K : ℕ) (hw : 2 ≤ w) (hwz : w ≤ z) :
    let I := Finset.range (N+1)
    let P := (Nat.primesLE y).filter (fun p => z<p ∧ p<y)
    let W := w^(8*(K+2))
    12*(∑ m ∈ I, (if m.Prime then max 0 (-(shiftedChenWeight N z y m)) else 0))*(Real.log w)^2 ≤
      2*Real.exp (brunLoss K)*N*(∑ p ∈ P, (p:ℝ)⁻¹)^3 +
      6*(P.powersetCard 3).card*(2*Real.exp (brunLoss K)+(W:ℝ)^2*(Real.log w)^2) := by
  classical
  let P := (Nat.primesLE y).filter (fun p => z<p ∧ p<y)
  let W := w^(8*(K+2))
  let I := Finset.range (N+1)
  let T := P.powersetCard 3
  let D := fun u : Finset ℕ => ∏ p ∈ u, p
  let S := fun u => I.filter (fun m => m.Prime ∧ w < m ∧ z<(m+2).minFac ∧ m+2≤N ∧ D u ∣ m+2)
  let F := fun m => if m.Prime then max 0 (-(shiftedChenWeight N z y m)) else 0
  have hU (u : Finset ℕ) (hu : u ∈ T) : 0 < D u ∧ w+2 < D u ∧ ∀ p ∈ Nat.primesLE w, ¬p ∣ D u := by
    obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hu
    have hgt (p : ℕ) (hp : p ∈ u) : w+1 ≤ p := hwz.trans_lt (Finset.mem_filter.mp (hsub hp)).2.1
    have hpow := Finset.pow_card_le_prod u id (w+1) hgt
    rw [hcard] at hpow
    have hstrong : w+2 < D u := (show w+2 < (w+1)^3 by nlinarith only [hw,Nat.zero_le (w^2),Nat.zero_le (w^3)]).trans_le hpow
    refine ⟨by omega,hstrong,?_⟩
    intro p hp hdiv
    have hpr := (Nat.mem_primesLE.mp hp).2
    obtain ⟨q,hq,hpq⟩ := (hpr.prime.dvd_finsetProd_iff id).mp hdiv
    have hqr := (Nat.mem_primesLE.mp (Finset.mem_filter.mp (hsub hq)).1).2
    have he := (Nat.dvd_prime hqr).mp hpq
    have := hgt q hq
    have := (Nat.mem_primesLE.mp hp).1
    rcases he with e|e
    · exact hpr.ne_one e
    · omega
  have hpoint (m : ℕ) (hm : m ∈ I) : 2*F m ≤ ∑ u ∈ T, (if m ∈ S u then (1:ℝ) else 0) := by
    by_cases hp : m.Prime
    · simp only [F,hp,↓reduceIte]
      by_cases hr : m+2≤N ∧ z<(m+2).minFac
      · refine (negative_triple_witnesses N z y m).trans ?_
        apply Finset.sum_le_sum
        intro u hu
        by_cases hdiv : D u ∣ m+2
        · have h := Nat.le_of_dvd (by omega : 0 < m+2) hdiv
          have hg := (hU u hu).2.1
          have hs : m ∈ S u := Finset.mem_filter.mpr ⟨hm,hp,by omega,hr.2,hr.1,hdiv⟩
          simp [D] at hdiv
          simp [hr.1,hdiv,hs]
        · simp only [D] at hdiv
          simp [hr.1,hdiv]; split <;> norm_num
      · simp [shiftedChenWeight,hr]
    · simpa only [F,hp,↓reduceIte,mul_zero] using (Finset.sum_nonneg (s := T) (f := fun u => if m ∈ S u then (1:ℝ) else 0) (fun _ _ => by split <;> norm_num))
  have htot := Finset.sum_le_sum hpoint
  rw [←Finset.mul_sum,Finset.sum_comm] at htot
  have hcount (u : Finset ℕ) : (∑ m ∈ I, if m ∈ S u then (1:ℝ) else 0) = ((S u).card:ℝ) := by
    rw [Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
  simp only [hcount] at htot
  have hc := Finset.sum_le_sum (fun u hu => cofactor_sifted_count N w z K (D u) hw hwz (hU u hu).1 (hU u hu).2.2)
  change (∑ u ∈ T, (S u).card*(Real.log w)^2) ≤ ∑ u ∈ T, (2*Real.exp (brunLoss K)*((N:ℝ)/D u+1)+(W:ℝ)^2*(Real.log w)^2) at hc
  rw [←Finset.sum_mul] at hc
  have hterm (u : Finset ℕ) : 2*Real.exp (brunLoss K)*((N:ℝ)/D u+1)+(W:ℝ)^2*(Real.log w)^2 =
      (2*Real.exp (brunLoss K)*N)*(D u:ℝ)⁻¹ + (2*Real.exp (brunLoss K)+(W:ℝ)^2*(Real.log w)^2) := by ring
  simp only [hterm,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at hc
  have he : (∑ u ∈ T, (D u:ℝ)⁻¹) = ErdosStraus.RoughEstimates.elementary P (fun p => (p:ℝ)⁻¹) 3 := by
    apply Finset.sum_congr rfl; intro u _; simp [D,Finset.prod_inv_distrib]
  rw [he] at hc
  have hsym := ErdosStraus.RoughEstimates.elementary_le_sum_pow_div_factorial P (fun p => (p:ℝ)⁻¹) (fun _ _ => by positivity) 3
  norm_num at hsym
  have hmul := mul_le_mul_of_nonneg_left hsym (show 0≤2*Real.exp (brunLoss K)*N by positivity)
  change 12*(∑ m ∈ I, F m)*(Real.log w)^2 ≤ 2*Real.exp (brunLoss K)*N*(∑ p ∈ P, (p:ℝ)⁻¹)^3+6*T.card*_
  linarith only [mul_le_mul_of_nonneg_right htot (sq_nonneg (Real.log w)),hc,hmul]

-- The map from the original summand to its cofactor preserves all four local densities.
private noncomputable def cofactorResidues (d r : ℕ) (F : Finset ℕ) : Finset ℕ :=
  F.image fun a : ℕ => (((a:ZMod r)+2)*(d:ZMod r)⁻¹).val

private theorem cofactorResidues_subset (d r : ℕ) (F : Finset ℕ) (hF : F ⊆ Finset.range r) :
    cofactorResidues d r F ⊆ Finset.range r := by
  by_cases hr : r=0
  · subst r; have he : F=∅ := Finset.subset_empty.mp (by simpa only [Finset.range_zero] using hF)
    simp [cofactorResidues,he]
  · let : NeZero r := ⟨hr⟩
    intro b hb
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_range.mpr (ZMod.val_lt _)

private theorem cofactorResidues_card (d r : ℕ) (F : Finset ℕ) (hF : F ⊆ Finset.range r)
    (hr : 0 < r) (hcop : d.Coprime r) : (cofactorResidues d r F).card=F.card := by
  let : NeZero r := ⟨hr.ne'⟩
  apply Finset.card_image_iff.mpr
  intro a ha b hb he
  have hz := congrArg (fun x : ZMod r => x*(d:ZMod r)) (ZMod.val_injective r he)
  change ((a:ZMod r)+2)*(d:ZMod r)⁻¹*d = ((b:ZMod r)+2)*(d:ZMod r)⁻¹*d at hz
  simp only [mul_assoc,mul_comm (d:ZMod r)⁻¹ (d:ZMod r),ZMod.coe_mul_inv_eq_one d hcop,mul_one,add_left_inj] at hz
  simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (Finset.mem_range.mp (hF ha)),Nat.mod_eq_of_lt (Finset.mem_range.mp (hF hb))] using congrArg ZMod.val hz

private theorem cofactorResidues_back {d r k a : ℕ} {F : Finset ℕ} (hF : F ⊆ Finset.range r)
    (hr : 0<r) (hcop : d.Coprime r) (ha : a+2=d*k) :
    Nat.mod k r ∈ cofactorResidues d r F → Nat.mod a r ∈ F := by
  let : NeZero r := ⟨hr.ne'⟩
  intro hh
  obtain ⟨b,hb,he⟩ := Finset.mem_image.mp hh
  have h₁ : ((b:ZMod r)+2)*(d:ZMod r)⁻¹ = (k:ZMod r) :=
    ZMod.val_injective r (by simpa only [ZMod.val_natCast,natMod_library] using he)
  have h₂ : (a:ZMod r)+2=(d:ZMod r)*(k:ZMod r) := by exact_mod_cast congrArg (fun n : ℕ => (n:ZMod r)) ha
  have h₃ := congrArg (fun x : ZMod r => x*(d:ZMod r)) h₁
  change ((b:ZMod r)+2)*(d:ZMod r)⁻¹*d = (k:ZMod r)*d at h₃
  rw [mul_assoc,mul_comm (d:ZMod r)⁻¹ (d:ZMod r),ZMod.coe_mul_inv_eq_one d hcop,mul_one,mul_comm (k:ZMod r),←h₂] at h₃
  have e := congrArg ZMod.val (add_right_cancel h₃)
  simp only [ZMod.val_natCast,Nat.mod_eq_of_lt (Finset.mem_range.mp (hF hb))] at e
  rw [natMod_library,←e]; exact hb

private def siftedResidues (n w : ℕ) : Finset ℕ :=
  (Finset.range (n+1)).filter (fun a => ∀ r ∈ Nat.primesLE w, Nat.mod a r ∉ forbidden n r)

private noncomputable def pairSieveDensity (n w : ℕ) : ℝ :=
  ∏ r ∈ Nat.primesLE w, (1-((forbidden n r).card:ℝ)/r)

private theorem pairSieveDensity_nonneg (n w : ℕ) : 0 ≤ pairSieveDensity n w := by
  apply Finset.prod_nonneg
  intro r hr
  apply sub_nonneg.mpr
  apply (div_le_one (by exact_mod_cast (Nat.mem_primesLE.mp hr).2.pos : (0:ℝ)<r)).mpr
  exact_mod_cast (Finset.card_le_card (Finset.sdiff_subset : forbidden n r ⊆ Finset.range r)).trans_eq (Finset.card_range r)

private theorem sifted_cofactor_count (n w d K : ℕ) (hn : Nat.mod n 6=4) (hw : 2≤w) (hd : 0<d)
    (hfree : ∀ r ∈ Nat.primesLE w, ¬r ∣ d) :
    let W := w^(8*(K+2))
    ((((siftedResidues n w).filter (fun a => d ∣ a+2)).card:ℕ):ℝ) ≤
      (((n+2:ℕ):ℝ)/d+1)*pairSieveDensity n w*Real.exp (brunLoss K)+(W:ℝ)^2 := by
  classical
  let F := fun r => cofactorResidues d r (forbidden n r)
  let x := (n+2)/d+1
  let A := (siftedResidues n w).filter (fun a => d ∣ a+2)
  let T := (Finset.range x).filter (fun k => ∀ r ∈ Nat.primesLE w, Nat.mod k r ∉ F r)
  have hc (r : ℕ) (hr : r ∈ Nat.primesLE w) : (F r).card=(forbidden n r).card :=
    cofactorResidues_card d r _ Finset.sdiff_subset (Nat.mem_primesLE.mp hr).2.pos
      ((Nat.mem_primesLE.mp hr).2.coprime_iff_not_dvd.mpr (hfree r hr)).symm
  have hcard : A.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (fun a => (a+2)/d)
    · intro a ha
      obtain ⟨ha,hdiv⟩ := Finset.mem_filter.mp ha
      obtain ⟨hsize,haf⟩ := Finset.mem_filter.mp ha
      have han := Finset.mem_range.mp hsize
      have he : a+2=d*((a+2)/d) := (Nat.mul_div_cancel' hdiv).symm
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))),?_⟩
      intro r hr hbad
      exact haf r hr (cofactorResidues_back Finset.sdiff_subset (Nat.mem_primesLE.mp hr).2.pos
        ((Nat.mem_primesLE.mp hr).2.coprime_iff_not_dvd.mpr (hfree r hr)).symm he hbad)
    · intro a ha b hb eq
      have hh := congrArg (· *d) eq
      change (a+2)/d*d=(b+2)/d*d at hh
      rw [Nat.div_mul_cancel (Finset.mem_filter.mp ha).2,Nat.div_mul_cancel (Finset.mem_filter.mp hb).2] at hh
      omega
  have hf (r : ℕ) : (F r).card ≤ 4 := Finset.card_image_le.trans (forbidden_four n r)
  have hl := (brun_four_residues_bounds w x K hw F (fun r => cofactorResidues_subset _ _ _ Finset.sdiff_subset)
    hf (fun r hr => (hc r hr) ▸ forbidden_fraction hn (Nat.mem_primesLE.mp hr).2)).2
  have he : (∏ r ∈ Nat.primesLE w, (1-((F r).card:ℝ)/r)) = pairSieveDensity n w :=
    Finset.prod_congr rfl (fun r hr => by rw [hc r hr])
  dsimp only at hl
  rw [he] at hl
  have hx : (x:ℝ) ≤ ((n+2:ℕ):ℝ)/d+1 := by
    dsimp only [x]; rw [Nat.cast_add,Nat.cast_one]; gcongr
    exact (le_div_iff₀ (by exact_mod_cast hd)).mpr (by exact_mod_cast Nat.div_mul_le_self (n+2) d)
  have ht := (show (A.card:ℝ) ≤ T.card by exact_mod_cast hcard).trans hl
  apply ht.trans
  gcongr
  exact pairSieveDensity_nonneg n w

-- Fixed-target third moment with the same four Euler factors as the lower-bound sieve.
private theorem chen_negative_sifted_moment (n N z y w K j : ℕ)
    (hcomb : ∀ k : ℕ, 6*(k-2) ≤ j.factorial*k.choose j) (hn : Nat.mod n 6=4) (hw : 2≤w) (hwz : w≤z) :
    let P := (Nat.primesLE y).filter (fun p => z<p ∧ p<y)
    let V := pairSieveDensity n w*Real.exp (brunLoss K)
    let W := w^(8*(K+2))
    12*(∑ a ∈ siftedResidues n w, negativeChen N z y a) ≤
      ((n+2:ℕ):ℝ)*V*(∑ p ∈ P, (p:ℝ)⁻¹)^j+(j.factorial:ℝ)*(P.powersetCard j).card*(V+(W:ℝ)^2) := by
  classical
  let P := (Nat.primesLE y).filter (fun p => z<p ∧ p<y)
  let T := P.powersetCard j
  let I := siftedResidues n w
  let D := fun u : Finset ℕ => ∏ p ∈ u, p
  let V := pairSieveDensity n w*Real.exp (brunLoss K)
  let W := w^(8*(K+2))
  have hV : 0≤V := mul_nonneg (pairSieveDensity_nonneg n w) (Real.exp_pos _).le
  have hfreq (u : Finset ℕ) (hu : u ∈ T) :
      (((I.filter (fun a => D u ∣ a+2)).card:ℕ):ℝ) ≤
        (((n+2:ℕ):ℝ)*V)*(D u:ℝ)⁻¹ + (V+(W:ℝ)^2) := by
    have hpr (d : ℕ) (hd : d ∈ u) := Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hu).1 hd)
    have hp : 0<D u := Finset.prod_pos fun p hp => (Nat.mem_primesLE.mp (hpr p hp).1).2.pos
    have hmiss (p : ℕ) (hp : p ∈ Nat.primesLE w) : ¬p ∣ D u := by
      intro hdiv
      have hprime := (Nat.mem_primesLE.mp hp).2
      obtain ⟨d,hd,hpd⟩ := (hprime.prime.dvd_finsetProd_iff id).mp hdiv
      have hdp := (Nat.mem_primesLE.mp (hpr d hd).1).2
      have eq := ((Nat.dvd_prime hdp).mp hpd).resolve_left hprime.ne_one
      have := (hpr d hd).2.1
      have := (Nat.mem_primesLE.mp hp).1
      change p=d at eq
      omega
    exact (sifted_cofactor_count n w (D u) K hn hw hp hmiss).trans_eq (by dsimp only [V,W]; ring)
  have hpoint (a : ℕ) : 12*negativeChen N z y a ≤ (j.factorial:ℝ)*
      ∑ u ∈ T, (if D u ∣ a+2 then (1:ℝ) else 0) := by
    have he : negativeChen N z y a ≤ max 0 (-(shiftedChenWeight N z y a)) := by
      unfold negativeChen
      rw [←mul_neg,←mul_zero (normalizedLambda a),←mul_max_of_nonneg _ _ (normalizedLambda_bounds a).1,mul_zero]
      exact mul_le_of_le_one_left (le_max_left 0 _) (normalizedLambda_bounds a).2
    have hneg := shifted_negative_mass N z y a
    rw [Finset.sum_boole]
    by_cases h : a+2 ≤ N ∧ z < (a+2).minFac
    · simp only [h.1,h.2,and_self,↓reduceIte] at hneg
      have hc := (hcomb (smallPrimeCount y (a+2))).trans (Nat.mul_le_mul_left j.factorial
        (small_divisor_choices (a+2) z y j h.2))
      have hR : 6*(((smallPrimeCount y (a+2))-2:ℕ):ℝ) ≤ (j.factorial:ℝ)*((T.filter (fun u => D u ∣ a+2)).card:ℝ) := by exact_mod_cast hc
      linarith only [he,hneg,hR]
    · simp only [h,↓reduceIte] at hneg
      linarith only [he,hneg,show (0:ℝ)≤(j.factorial:ℝ)*((T.filter (fun u => D u ∣ a+2)).card:ℝ) by positivity]
  have hc := Finset.sum_le_sum (s := I) (fun a _ => hpoint a)
  simp only [←Finset.mul_sum] at hc
  rw [Finset.sum_comm] at hc
  simp only [Finset.sum_boole] at hc
  have hu := Finset.sum_le_sum hfreq
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at hu
  have he : (∑ u ∈ T, (D u:ℝ)⁻¹) = ErdosStraus.RoughEstimates.elementary P (fun p => (p:ℝ)⁻¹) j := by
    apply Finset.sum_congr rfl; intro u _; simp [D,Finset.prod_inv_distrib]
  rw [he] at hu
  have hs := ErdosStraus.RoughEstimates.elementary_le_sum_pow_div_factorial P (fun p => (p:ℝ)⁻¹) (fun _ _ => by positivity) j
  have hs' := (le_div_iff₀ (show (0:ℝ) < j.factorial by exact_mod_cast Nat.factorial_pos j)).mp hs
  have hm := mul_le_mul_of_nonneg_left hs' (show 0≤((n+2:ℕ):ℝ)*V by positivity)
  have hu' := mul_le_mul_of_nonneg_left hu (show (0:ℝ)≤j.factorial by positivity)
  change 12*(∑ a ∈ I, negativeChen N z y a) ≤ ((n+2:ℕ):ℝ)*V*(∑ p ∈ P, (p:ℝ)⁻¹)^j+(j.factorial:ℝ)*T.card*_
  linarith only [hc,hu',hm]

theorem chen_negative_sifted_pair (n N z y w K : ℕ) (hn : Nat.mod n 6=4) (hw : 2≤w) (hwz : w≤z) :
    let P := (Nat.primesLE y).filter (fun p => z<p ∧ p<y)
    let V := pairSieveDensity n w*Real.exp (brunLoss K)
    let W := w^(8*(K+2))
    12*(∑ a ∈ siftedResidues n w, negativeChen N z y a) ≤
      ((n+2:ℕ):ℝ)*V*(∑ p ∈ P, (p:ℝ)⁻¹)^3+6*(P.powersetCard 3).card*(V+(W:ℝ)^2) := by
  have hc (k : ℕ) : 6*(k-2) ≤ (3:ℕ).factorial*k.choose 3 := by
    simpa only [show (3:ℕ).factorial=6 by decide] using Nat.mul_le_mul_left 6 (excess_le_triples k)
  simpa only [show (3:ℕ).factorial=6 by decide,Nat.cast_ofNat] using
    chen_negative_sifted_moment n N z y w K 3 hc hn hw hwz

-- Mertens' estimate on the actual range z < p < z squared.
private theorem square_band_small : ∃ Z : ℕ, ∀ z ≥ Z,
    (∑ p ∈ (Nat.primesLE (z^2)).filter (fun p => z<p ∧ p<z^2), (p:ℝ)⁻¹) ≤ 1 := by
  classical
  obtain ⟨C,hC,hM⟩ := ErdosStraus.PrimeEstimates.Mertens.mertensSecond
  refine ⟨max 2 ⌈Real.exp (8*C)⌉₊,?_⟩
  intro z hz
  have hz2 : 2≤z := (le_max_left ..).trans hz
  have he : Real.exp (8*C) ≤ (z:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right ..).trans hz)
  have hlog : 8*C ≤ Real.log (z:ℝ) := (Real.le_log_iff_exp_le (by positivity)).mpr he
  have hpos : 0<Real.log (z:ℝ) := by linarith
  have hlog2 : 0 < Real.log ((z^2:ℕ):ℝ) := Real.log_pos (by exact_mod_cast (show 1<z^2 by nlinarith))
  have hl : C/Real.log z ≤ (1/8:ℝ) := (div_le_iff₀ hpos).mpr (by linarith)
  have hh : C/Real.log ((z^2:ℕ):ℝ) ≤ (1/8:ℝ) := by
    apply (div_le_iff₀ hlog2).mpr
    rw [Nat.cast_pow,Real.log_pow]; norm_num; linarith
  have hlow := (abs_le.mp (hM z (by exact_mod_cast hz2))).1
  have hhigh := (abs_le.mp (hM ((z^2:ℕ):ℝ) (by exact_mod_cast (show 2 ≤ z^2 by nlinarith)))).2
  rw [Nat.floor_natCast] at hlow hhigh
  have hrec :
      (∑ p ∈ (Nat.primesLE (z^2)).filter (fun p => z<p ∧ p<z^2), (p:ℝ)⁻¹) ≤
        ErdosStraus.PrimeEstimates.Mertens.primeReciprocalSum (z^2) -
        ErdosStraus.PrimeEstimates.Mertens.primeReciprocalSum z := by
    let U := ErdosStraus.PrimeEstimates.Mertens.primesUpTo (z^2)
    let L := ErdosStraus.PrimeEstimates.Mertens.primesUpTo z
    have sub : L ⊆ U := by
      intro p hp
      obtain ⟨hpr,hp'⟩ := ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo.mp hp
      exact ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo.mpr ⟨hpr,hp'.trans (by nlinarith)⟩
    have hin : (Nat.primesLE (z^2)).filter (fun p => z<p ∧ p<z^2) ⊆ U \ L := by
      intro p hp
      obtain ⟨hpz,hgt,_⟩ := Finset.mem_filter.mp hp
      obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp hpz
      exact Finset.mem_sdiff.mpr ⟨ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo.mpr ⟨hpr,hle⟩,
        fun h => (Nat.not_le_of_gt hgt) (ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo.mp h).2⟩
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (p:ℝ)⁻¹) hin (fun _ _ _ => by positivity)
    have heq := Finset.sum_sdiff (f := fun p : ℕ => (p:ℝ)⁻¹) sub
    unfold ErdosStraus.PrimeEstimates.Mertens.primeReciprocalSum
    simp only [one_div]
    change _ ≤ (∑ p ∈ U, (p:ℝ)⁻¹) - ∑ p ∈ L, (p:ℝ)⁻¹
    linarith only [h,heq]
  have hloglog : Real.log (Real.log ((z^2:ℕ):ℝ)) = Real.log 2 + Real.log (Real.log z) := by
    rw [Nat.cast_pow,Real.log_pow]; norm_num; exact Real.log_mul (by norm_num) hpos.ne'
  rw [hloglog] at hhigh
  linarith only [hrec,hlow,hhigh,hl,hh,Real.log_two_lt_d9]

private theorem exp_le_two_of_half {v : ℝ} (h₀ : 0≤v) (h : v≤1/2) : Real.exp v ≤ 2 := by
  have h₁ : v < 1 := by linarith
  have h₂ : 0 < 1-v := sub_pos.mpr h₁
  exact (Real.exp_bound_div_one_sub_of_interval h₀ h₁).trans ((div_le_iff₀ h₂).mpr (by linarith))

-- With polynomial cutoffs the signed losses on the four-class candidates fit
-- a fixed fraction of the actual fixed-target sieve density, uniformly in n.
private theorem excess_pair_factorial (k : ℕ) : 6*(k-2) ≤ (2:ℕ).factorial*k.choose 2 := by
  suffices h : 3*(k-2) ≤ k.choose 2 by
    rw [show (2:ℕ).factorial=2 by decide]; omega
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show (k+1).choose 2 = k+k.choose 2 by rw [Nat.choose_succ_succ,Nat.choose_one_right]]
    by_cases hk : 3≤k
    · omega
    · interval_cases k <;> decide

theorem chen_negative_pair_budget_two : ∃ Z : ℕ, ∀ z ≥ Z, ∀ w n N : ℕ, 4 ≤ w → w ≤ z →
    Nat.mod n 6=4 → z^4*w^3260 ≤ n →
    4*(∑ a ∈ siftedResidues n w, negativeChen N z (z^2) a) ≤ ((n+2:ℕ):ℝ)*pairSieveDensity n w := by
  obtain ⟨Z,hZ⟩ := square_band_small
  refine ⟨Z,?_⟩
  intro z hz w n N hw hwz hn hscale
  let P := (Nat.primesLE (z^2)).filter (fun p => z<p ∧ p<z^2)
  let E := pairSieveDensity n w
  let W := w^(8*(200+2))
  let V := E*Real.exp (brunLoss 200)
  have hE : 0 ≤ E := pairSieveDensity_nonneg n w
  have hEU : E ≤ 1 := by
    dsimp only [E,pairSieveDensity]
    apply Finset.prod_le_one₀
    · intro r hr
      have hh := Finset.card_le_card (Finset.sdiff_subset : forbidden n r ⊆ Finset.range r)
      rw [Finset.card_range] at hh
      exact sub_nonneg.mpr ((div_le_one (by exact_mod_cast (Nat.mem_primesLE.mp hr).2.pos : (0:ℝ)<r)).mpr (by exact_mod_cast hh))
    · intro r _; exact sub_le_self _ (by positivity)
  have hu := brun_constant
  have hpos : 0≤brunLoss 200 := by unfold brunLoss; positivity
  have hoe := Real.add_one_le_exp (brunLoss 200)
  have h₁ := mul_le_mul_of_nonneg_left (show 1≤Real.exp (brunLoss 200) by linarith only [hoe,hpos]) hpos
  have hL : brunLoss 200 ≤ 1/2 := by linarith only [hu,h₁]
  have hExp := exp_le_two_of_half hpos hL
  have hV : V ≤ 2*E := by dsimp [V]; rw [mul_comm]; exact mul_le_mul_of_nonneg_right hExp hE
  have hw' : (4:ℝ) ≤ w := by exact_mod_cast hw
  have hlog : 0≤Real.log (w:ℝ) := Real.log_nonneg (by linarith only [hw'])
  have hlogU : Real.log (w:ℝ) ≤ w := by linarith only [Real.log_le_sub_one_of_pos (by linarith only [hw'] : (0:ℝ)<w)]
  have hmod := four_prime_euler_floor n w hn hw
  change (1/100000:ℝ)/(1+4*Real.log w)^4 ≤ E at hmod
  have hden : (0:ℝ)<(1+4*Real.log w)^4 := by positivity
  have hlow := (div_le_iff₀ hden).mp hmod
  have hu' := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1+4*Real.log w) (by linarith only [hlogU,hw'] : 1+4*Real.log w ≤ 5*w) 4
  have heconst : 1 ≤ 62500000*(w:ℝ)^4*E := by
    change 0≤E at hE
    linarith only [hlow,mul_le_mul_of_nonneg_left hu' hE]
  have hcardP : P.card ≤ z^2 := by
    have hs : P ⊆ Finset.Icc 1 (z^2) := by
      intro p hp
      obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_Icc.mpr ⟨pr.pos,le⟩
    exact (Finset.card_le_card hs).trans (by simp [Nat.card_Icc])
  have hcardT : (P.powersetCard 2).card ≤ z^4 := by
    rw [Finset.card_powersetCard]
    exact (Nat.choose_le_pow ..).trans ((Nat.pow_le_pow_left hcardP 2).trans_eq (by ring))
  have hwbig : (1125000000:ℝ) ≤ (w:ℝ)^24 := by
    exact (show (1125000000:ℝ) ≤ 4^24 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hw' 24)
  have herr : 18*(z:ℝ)^4*(w:ℝ)^3232 ≤ ((n+2:ℕ):ℝ)*E := by
    have hl := mul_le_mul_of_nonneg_left heconst (show 0≤18*(z:ℝ)^4*(w:ℝ)^3232 by positivity)
    have hg := mul_le_mul_of_nonneg_right hwbig (show 0≤(z:ℝ)^4*(w:ℝ)^3236*E by positivity)
    have hn' : (z:ℝ)^4*(w:ℝ)^3260 ≤ ((n+2:ℕ):ℝ) := by exact_mod_cast hscale.trans (Nat.le_add_right n 2)
    have hm := mul_le_mul_of_nonneg_right hn' hE
    linarith only [hl,hg,hm]
  have hh := chen_negative_sifted_moment n N z (z^2) w 200 2 excess_pair_factorial hn (by omega) hwz
  let S := ∑ a ∈ siftedResidues n w, negativeChen N z (z^2) a
  simp only [show (2:ℕ).factorial=2 by decide,Nat.cast_ofNat] at hh
  change 12*S ≤ ((n+2:ℕ):ℝ)*V*(∑ p ∈ P, (p:ℝ)⁻¹)^2 + 2*(P.powersetCard 2).card*(V+(W:ℝ)^2) at hh
  have hR : (∑ p ∈ P, (p:ℝ)⁻¹)^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))) (hZ z hz) 2
  have hvnn : 0≤V := mul_nonneg hE (Real.exp_pos _).le
  have hmain := mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg (n+2)) hvnn) hR
  have hV2 := mul_le_mul_of_nonneg_left hV (Nat.cast_nonneg (n+2))
  have hW : (W:ℝ)^2=(w:ℝ)^3232 := by dsimp [W]; push_cast; rw [←pow_mul]
  have hwp : (1:ℝ) ≤ (w:ℝ)^3232 := one_le_pow₀ (by linarith only [hw'])
  have hvw : V+(W:ℝ)^2 ≤ 3*(w:ℝ)^3232 := by rw [hW]; linarith only [hV,hEU,hwp]
  have hTC : ((P.powersetCard 2).card:ℝ) ≤ (z:ℝ)^4 := by exact_mod_cast hcardT
  have hprod := mul_le_mul hTC hvw (by positivity : (0:ℝ)≤ V+(W:ℝ)^2) (by positivity : (0:ℝ)≤(z:ℝ)^4)
  change 4*S ≤ ((n+2:ℕ):ℝ)*E
  linarith only [hh,hmain,hV2,hprod,herr,mul_nonneg (Nat.cast_nonneg (n+2)) hE]

theorem chen_negative_pair_budget : ∃ Z : ℕ, ∀ z ≥ Z, ∀ w n N : ℕ, 4 ≤ w → w ≤ z →
    Nat.mod n 6=4 → z^6*w^3260 ≤ n →
    4*(∑ a ∈ siftedResidues n w, negativeChen N z (z^2) a) ≤ ((n+2:ℕ):ℝ)*pairSieveDensity n w := by
  obtain ⟨Z,hZ⟩ := chen_negative_pair_budget_two
  refine ⟨Z,?_⟩
  intro z hz w n N hw hwz hn hscale
  exact hZ z hz w n N hw hwz hn (le_trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by omega : 0 < z) (by decide : 4≤6))) hscale)

-- The coefficients may include the signed shifted sieve or a second summand.
theorem mangoldt_replacement_in_box (A B N t : ℕ) (ht : 0 < t) (hB : t^4 ≤ B)
    (hN : N ≤ 4*B^2) (v : ℕ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hv : ∀ n ∈ Finset.Icc A (A+B), |v n| ≤ L)
    (hout : ∀ n ∈ Finset.Icc A (A+B), N < n → v n = 0) :
    (∑ n ∈ Finset.Icc A (A+B), |(normalizedLambda n - (if n.Prime then 1 else 0))*v n|) ≤
      L*((58*(B/t) : ℕ):ℝ) := by
  classical
  let I := Finset.Icc A (A+B)
  let P := fun n : ℕ => n ≤ N ∧ IsPrimePow n ∧ ¬n.Prime
  have hs (n : ℕ) (hn : n ∈ I) :
      |(normalizedLambda n - (if n.Prime then 1 else 0))*v n| ≤ (if P n then L else 0) := by
    by_cases hp : n.Prime
    · have hl : Real.log (n:ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
      simp [normalizedLambda,ArithmeticFunction.vonMangoldt_apply_prime hp,hl,hp,P]
    · by_cases hnN : n ≤ N
      · by_cases hq : IsPrimePow n
        · simpa only [P,hnN,hq,hp,not_false_eq_true,and_self,↓reduceIte,sub_zero,abs_mul,
            abs_of_nonneg (normalizedLambda_bounds n).1,one_mul] using
            mul_le_mul (normalizedLambda_bounds n).2 (hv n hn) (abs_nonneg (v n)) (by norm_num : (0:ℝ) ≤ 1)
        · simp [P,hq,hp,normalizedLambda,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hq]
      · simp [P,hnN,hout n hn (by omega)]
  have hcard : (((I.filter P).card):ℝ) ≤ ((58*(B/t):ℕ):ℝ) := by
    exact_mod_cast composite_powers_in_box A B N t ht hB hN
  refine (Finset.sum_le_sum hs).trans ?_
  simpa only [Finset.sum_ite,Finset.sum_const_zero,Finset.sum_const,add_zero,nsmul_eq_mul,mul_comm L] using
    (mul_le_mul_of_nonneg_right hcard hL)

-- The translated signed Chen sieve can use Λ/log in local Fourier or convolution estimates.
theorem chen_mangoldt_box_error (A B N z y t : ℕ) (ht : 0 < t) (hB : t^4 ≤ B)
    (hN : N ≤ 4*B^2) (hcut : N < (z+1)^11) :
    (∑ p ∈ Finset.Icc A (A+B), |normalizedLambda p*shiftedChenWeight N z y p - chenMinorant N z y p|) ≤
      5*((58*(B/t):ℕ):ℝ) := by
  have hs := mangoldt_replacement_in_box A B N t ht hB hN (shiftedChenWeight N z y) 5 (by norm_num)
    (fun p _ => shiftedChenWeight_abs_le hcut p) (fun p _ h => by simp [shiftedChenWeight,show ¬p+2 ≤ N by omega])
  simpa only [chenMinorant_split,sub_mul] using hs

-- Absorb both prime-power errors into the square-divisor budget of the short box.
theorem exception_mangoldt_box_deficit (X H n A B N z y w t : ℕ) (c : ℝ)
    (hn : n ∈ exceptions X H) (hA : A+B ≤ n) (hw : 4 ≤ w) (hscale : w^4000 ≤ B+1)
    (hc : 0 ≤ c) (ht : 0 < t) (htz : t ≤ z) (hsize : t^4 ≤ B) (hN : N ≤ 4*B^2)
    (hcut : N < (z+1)*y^3) (hrough : N < (z+1)^11) :
    let M := sieveModel w c
    let e := fun p => normalizedLambda p*shiftedChenWeight N z y p - M p
    c^2*(((B+1:ℕ):ℝ)/(400000*(1+4*Real.log w)^4)) - (1+c)*(340*(B/t):ℕ) ≤
      -(boxMix n A B e chenIndicator + boxMix n A B M e) := by
  classical
  let M := sieveModel w c
  let u := fun p => chenMinorant N z y p-M p
  let e := fun p => normalizedLambda p*shiftedChenWeight N z y p-M p
  let err := fun p => normalizedLambda p*shiftedChenWeight N z y p-chenMinorant N z y p
  let K := 5*((58*(B/t):ℕ):ℝ)
  let I := Finset.range (B+1)
  have hsum (f : ℕ → ℕ) (a : ℕ) (hf : ∀ i ∈ I, f i ∈ Finset.Icc a (a+B)) (hi : Set.InjOn f (I : Set ℕ)) :
      ∑ i ∈ I, |err (f i)| ≤ K := by
    rw [←Finset.sum_image (f := fun p => |err p|) hi]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hf) (fun _ _ _ => abs_nonneg _)).trans ?_
    exact chen_mangoldt_box_error a B N z y t ht hsize hN hrough
  have hleft := hsum (fun i => A+i) A (fun i hi => by
      have := Finset.mem_range.mp hi; exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
      (fun _ _ _ _ he => Nat.add_left_cancel he)
  have hright := hsum (fun i => n-(A+i)) (n-(A+B)) (fun i hi => by
      have := Finset.mem_range.mp hi; exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩) (by
        intro i hi j hj he
        have h₁ := Finset.mem_range.mp hi
        have h₂ := Finset.mem_range.mp hj
        change n-(A+i) = n-(A+j) at he
        omega)
  have hp (p : ℕ) : e p-u p = err p := by dsimp [e,u,err]; ring
  have hC (p : ℕ) : |chenIndicator p| ≤ 1 := by dsimp [chenIndicator]; split <;> norm_num
  have hM (p : ℕ) : |M p| ≤ c := by dsimp [M,sieveModel]; split <;> simp [abs_of_nonneg hc,hc]
  have h₁ : boxMix n A B e chenIndicator - boxMix n A B u chenIndicator ≤ K := by
    unfold boxMix
    rw [←Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum (fun i _ => ?_)).trans hleft
    rw [←sub_mul,hp]
    exact (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_of_le_one_right (abs_nonneg _) (hC _)))
  have h₂ : boxMix n A B M e - boxMix n A B M u ≤ c*K := by
    unfold boxMix
    rw [←Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum (g := fun i => c*|err (n-(A+i))|) (fun i _ => ?_)).trans ?_
    · rw [←mul_sub,hp]
      exact (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _)))
    · rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hright hc
  have hx := exception_box_deficit X H n A B N z y w t c hn hA hw hscale hc ht htz hsize hN hcut
  change _ - (1+c)*((50*(B/t):ℕ):ℝ) ≤ -(boxMix n A B u chenIndicator + boxMix n A B M u) at hx
  change _ - (1+c)*((340*(B/t):ℕ):ℝ) ≤ -(boxMix n A B e chenIndicator + boxMix n A B M e)
  dsimp only [K] at h₁ h₂
  push_cast at h₁ h₂ hx ⊢
  linarith only [h₁,h₂,hx]

-- A shifted simultaneous divisor condition occupies at most one residue in an lcm-period.
private theorem divisor_block_one (A d r h : ℕ) (hh : h ≤ d.lcm r) :
    ((Finset.range h).filter fun i => d ∣ A+i ∧ r ∣ A+i+2).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨hi,hi₁,hi₂⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj,hj₁,hj₂⟩ := Finset.mem_filter.mp hj
  have h₁ := (Nat.modEq_zero_iff_dvd.mpr hi₁).trans (Nat.modEq_zero_iff_dvd.mpr hj₁).symm
  have h₂ := (Nat.modEq_zero_iff_dvd.mpr hi₂).trans (Nat.modEq_zero_iff_dvd.mpr hj₂).symm
  have he := Nat.modEq_and_modEq_iff_modEq_lcm.mp
    ⟨Nat.ModEq.add_left_cancel' A h₁,Nat.ModEq.add_left_cancel' A (Nat.ModEq.add_right_cancel' 2 h₂)⟩
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt ((Finset.mem_range.mp hi).trans_le hh),
    Nat.mod_eq_of_lt ((Finset.mem_range.mp hj).trans_le hh)] using he

-- Separate full blocks for a sequence transforming by a fixed phase after a shift.
private theorem phase_blocks (f : ℕ → ℂ) (L : ℕ) (v : ℂ) (hf : ∀ i, f (i+L) = v*f i) (k b : ℕ) :
    ∑ i ∈ Finset.range (k*L+b), f i =
      (∑ j ∈ Finset.range k, v^j)*(∑ i ∈ Finset.range L, f i) +
        v^k*(∑ i ∈ Finset.range b, f i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,show k*L+L+b = L+(k*L+b) by omega,Finset.sum_range_add]
    simp_rw [show ∀ i, f (L+i) = v*f i from fun i => (Nat.add_comm L i) ▸ hf i]
    rw [←Finset.mul_sum,ih]
    have hr := Finset.sum_range_succ' (fun j : ℕ => v^j) k
    simp only [pow_succ',←Finset.mul_sum,pow_zero] at hr
    rw [hr,pow_succ']; ring

private theorem geom_root_bound {v : ℂ} {q : ℕ} (hq : 0 < q) (hv : v^q = 1) (hne : v ≠ 1)
    (hnorm : ‖v‖ = 1) (k : ℕ) : ‖∑ j ∈ Finset.range k, v^j‖ ≤ ((q-1:ℕ):ℝ) := by
  have hz : ∑ j ∈ Finset.range q, v^j = 0 := by rw [geom_sum_eq hne,hv]; simp
  have h := phase_blocks (fun i => v^i) q 1 (fun i => by rw [pow_add,hv,mul_one,one_mul]) (k/q) (Nat.mod k q)
  simp only [natMod_library] at h
  rw [Nat.div_add_mod',hz,mul_zero,zero_add,one_pow,one_mul] at h
  rw [h]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_pow,hnorm,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
  exact_mod_cast (show Nat.mod k q ≤ q-1 by rw [natMod_library]; have := Nat.mod_lt k hq; omega)

private def divisorPhase (d r : ℕ) (ξ : ℂ) (n : ℕ) : ℂ :=
  if d ∣ n ∧ r ∣ n+2 then ξ^n else 0

private theorem divisorPhase_step (d r : ℕ) (ξ : ℂ) (n : ℕ) :
    divisorPhase d r ξ (n+d.lcm r) = ξ^(d.lcm r)*divisorPhase d r ξ n := by
  have he : (d ∣ n+d.lcm r ∧ r ∣ n+d.lcm r+2) ↔ (d ∣ n ∧ r ∣ n+2) := by
    rw [show n+d.lcm r+2=n+2+d.lcm r by omega]
    simp only [Nat.dvd_add_left (Nat.dvd_lcm_left d r),Nat.dvd_add_left (Nat.dvd_lcm_right d r)]
  by_cases h : d ∣ n ∧ r ∣ n+2 <;> simp [divisorPhase,he,h,pow_add,mul_comm]

private theorem divisorPhase_piece (A d r m : ℕ) (ξ : ℂ) (hn : ‖ξ‖=1) (hm : m ≤ d.lcm r) :
    ‖∑ i ∈ Finset.range m, divisorPhase d r ξ (A+i)‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans ?_
  have he (i : ℕ) : ‖divisorPhase d r ξ (A+i)‖ = (if d ∣ A+i ∧ r ∣ A+i+2 then (1:ℝ) else 0) := by
    unfold divisorPhase; split <;> simp [norm_pow,hn]
  simp only [he,Finset.sum_boole]
  exact_mod_cast divisor_block_one A d r m hm

private theorem period_sum_translate (f : ℕ → ℂ) (L : ℕ) (hf : ∀ n, f (n+L)=f n) (A : ℕ) :
    (∑ i ∈ Finset.range L, f (A+i)) = ∑ i ∈ Finset.range L, f i := by
  induction A with
  | zero => simp
  | succ a ih =>
    calc
      _ = ∑ i ∈ Finset.range L, f (a+i) := by
        have he := Finset.sum_range_succ' (fun i => f (a+i)) L
        rw [Finset.sum_range_succ,hf] at he
        simp only [Nat.add_zero] at he
        simpa only [Nat.succ_add,Nat.add_succ] using (add_right_cancel he).symm
      _ = _ := ih

-- The exact rational frequency receives a main term only from resonant periods.
private noncomputable def cellMean (d r q : ℕ) (ξ : ℂ) : ℂ :=
  if q ∣ d.lcm r then (∑ i ∈ Finset.range (d.lcm r), divisorPhase d r ξ i)/(d.lcm r:ℕ) else 0

-- Each complete lcm-period contains at most one nonzero term.
private theorem divisor_pair_fourier (A B d r : ℕ) (hd : 0 < d) (hr : 0 < r) (ξ : ℂ) (hn : ‖ξ‖=1) :
    ‖∑ i ∈ Finset.range B, (if d ∣ A+i ∧ r ∣ A+i+2 then ξ^(A+i) else 0)‖ ≤
      ‖∑ j ∈ Finset.range (B/(d.lcm r)), (ξ^(d.lcm r))^j‖ + 1 := by
  let L := d.lcm r
  let f := fun i => divisorPhase d r ξ (A+i)
  let v := ξ^L
  have hL : 0 < L := Nat.lcm_pos hd hr
  have hnv : ‖v‖=1 := by simp [v,norm_pow,hn]
  have hstep (i : ℕ) : f (i+L) = v*f i := by
    dsimp only [f]; rw [←Nat.add_assoc]; exact divisorPhase_step d r ξ _
  have hpiece (m : ℕ) (hm : m ≤ L) : ‖∑ i ∈ Finset.range m, f i‖ ≤ 1 :=
    divisorPhase_piece A d r m ξ hn hm
  have hb := phase_blocks f L v hstep (B/L) (Nat.mod B L)
  simp only [natMod_library] at hb
  rw [Nat.div_add_mod'] at hb
  change ‖∑ i ∈ Finset.range B, f i‖ ≤ _
  rw [hb]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_pow,hnv,one_pow,one_mul]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) (hpiece L le_rfl))
    (hpiece (Nat.mod B L) (Nat.mod_lt _ hL).le)

private def divisorPrefix (D : ℕ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 D, if d ∣ n then a d else 0

private def geomBound (D R : ℕ) (ξ : ℂ) (G : ℝ) : Prop :=
  ∀ d ∈ Finset.Icc 1 D, ∀ r ∈ Finset.Icc 1 R, ∀ k : ℕ,
    ‖∑ j ∈ Finset.range k, (ξ^(d.lcm r))^j‖ + 1 ≤ G

private theorem divisor_fourier_expansion (A B D R : ℕ) (a b : ℕ → ℂ) (ξ : ℂ) :
    (∑ i ∈ Finset.range B, ξ^(A+i)*divisorPrefix D a (A+i)*divisorPrefix R b (A+i+2)) =
      ∑ d ∈ Finset.Icc 1 D, ∑ r ∈ Finset.Icc 1 R, (a d*b r)*(∑ i ∈ Finset.range B, divisorPhase d r ξ (A+i)) := by
  let cell := fun i d r : ℕ => if d ∣ A+i ∧ r ∣ A+i+2 then ξ^(A+i) else 0
  have hsplit (i : ℕ) : ξ^(A+i)*divisorPrefix D a (A+i)*divisorPrefix R b (A+i+2) =
      ∑ d ∈ Finset.Icc 1 D, ∑ r ∈ Finset.Icc 1 R, (a d*b r)*cell i d r := by
    unfold divisorPrefix
    rw [Finset.mul_sum (Finset.Icc 1 D),Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    by_cases h : d ∣ A+i <;> by_cases g : r ∣ A+i+2 <;> simp [cell,h,g]
    ring
  have he : (∑ i ∈ Finset.range B, ξ^(A+i)*divisorPrefix D a (A+i)*divisorPrefix R b (A+i+2)) =
      ∑ d ∈ Finset.Icc 1 D, ∑ r ∈ Finset.Icc 1 R, (a d*b r)*(∑ i ∈ Finset.range B, cell i d r) := by
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  exact he

theorem low_divisor_fourier (A B D R : ℕ) (a b : ℕ → ℂ) (ξ : ℂ) (hn : ‖ξ‖=1)
    (G : ℝ) (hg : geomBound D R ξ G) :
    ‖∑ i ∈ Finset.range B, ξ^(A+i)*divisorPrefix D a (A+i)*divisorPrefix R b (A+i+2)‖ ≤
       (∑ d ∈ Finset.Icc 1 D, ‖a d‖)*(∑ r ∈ Finset.Icc 1 R, ‖b r‖)*G := by
  rw [divisor_fourier_expansion]
  calc
    _ ≤ ∑ d ∈ Finset.Icc 1 D, ∑ r ∈ Finset.Icc 1 R, ‖a d‖*‖b r‖*G := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d dd => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r rr => ?_)
      rw [norm_mul,norm_mul]
      exact mul_le_mul_of_nonneg_left ((divisor_pair_fourier A B d r
        (Finset.mem_Icc.mp dd).1 (Finset.mem_Icc.mp rr).1 ξ hn).trans (hg d dd r rr _)) (by positivity)
    _ = _ := by simp only [Finset.mul_sum,Finset.sum_mul]; exact Finset.sum_comm

private theorem prime_geom_bound (D R q : ℕ) (ξ : ℂ) (hξ : IsPrimitiveRoot ξ q) (hn : ‖ξ‖=1)
    (hq : q.Prime) (hd : D < q) (hr : R < q) : geomBound D R ξ q := by
  have hfree (d : ℕ) (hd' : d ∈ Finset.Icc 1 D) (r : ℕ) (hr' : r ∈ Finset.Icc 1 R) :
      ¬q ∣ d.lcm r := by
    intro h
    obtain hdvd|hrvd := hq.dvd_mul.mp (h.trans (Nat.lcm_dvd_mul d r))
    · have := Nat.le_of_dvd (Finset.mem_Icc.mp hd').1 hdvd
      have := (Finset.mem_Icc.mp hd').2
      omega
    · have := Nat.le_of_dvd (Finset.mem_Icc.mp hr').1 hrvd
      have := (Finset.mem_Icc.mp hr').2
      omega
  intro d dd r rr k
  let l := d.lcm r
  have hper : (ξ^l)^q=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul,hξ.pow_eq_one,one_pow]
  have h := geom_root_bound hq.pos hper (fun e => hfree d dd r rr ((hξ.pow_eq_one_iff_dvd _).mp e))
    (by rw [norm_pow,hn,one_pow]) k
  have he : ((q-1:ℕ):ℝ)+1=q := by exact_mod_cast (show q-1+1=q by have := hq.pos; omega)
  exact (add_le_add_left h 1).trans_eq he

private theorem minor_geom_bound (D R : ℕ) (ξ : ℂ) (hn : ‖ξ‖=1) (ρ : ℝ) (hρ : 0 < ρ)
    (hsep : ∀ l ∈ Finset.Icc 1 (D*R), ρ ≤ ‖ξ^l-1‖) : geomBound D R ξ (2/ρ+1) := by
  intro d dd r rr k
  let l := d.lcm r
  let v := ξ^l
  obtain ⟨hd,hD⟩ := Finset.mem_Icc.mp dd
  obtain ⟨hr,hR⟩ := Finset.mem_Icc.mp rr
  have hl : l ∈ Finset.Icc 1 (D*R) := Finset.mem_Icc.mpr ⟨Nat.lcm_pos hd hr,
    (Nat.le_of_dvd (Nat.mul_pos hd hr) (Nat.lcm_dvd_mul d r)).trans (Nat.mul_le_mul hD hR)⟩
  have hb := hsep l hl
  have hne : v ≠ 1 := by intro e; change ρ ≤ ‖v-1‖ at hb; simp [e] at hb; linarith
  have hv : ‖v‖=1 := by simp [v,norm_pow,hn]
  apply add_le_add_left
  change ‖∑ j ∈ Finset.range k, v^j‖ ≤ 2/ρ
  rw [geom_sum_eq hne,norm_div]
  have hnum : ‖v^k-1‖ ≤ 2 := (norm_sub_le _ _).trans (by norm_num [norm_pow,hv])
  exact div_le_div₀ (by norm_num) hnum hρ hb


-- Goldston and Yıldırım’s truncated divisor weight; summing all divisors recovers Λ.
private noncomputable def lambdaDiv (D d : ℕ) : ℝ :=
  (ArithmeticFunction.moebius d:ℝ)*(Real.log D - Real.log d)

private noncomputable def shiftDiv (g : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  g * (ArithmeticFunction.moebius : ArithmeticFunction ℝ)

private theorem sum_shiftDiv (g : ArithmeticFunction ℝ) (m : ℕ) :
    ∑ r ∈ m.divisors, shiftDiv g r = g m := by
  rw [←ArithmeticFunction.coe_mul_zeta_apply]
  simp only [shiftDiv,mul_assoc,ArithmeticFunction.coe_moebius_mul_coe_zeta,mul_one]

private theorem sum_lambdaDiv (n : ℕ) : ∑ d ∈ n.divisors, lambdaDiv n d = ArithmeticFunction.vonMangoldt n := by
  by_cases hn : n=1
  · subst n; simp [lambdaDiv]
  have hz : (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d:ℝ)) = 0 := by
    change (∑ d ∈ n.divisors, (ArithmeticFunction.moebius : ArithmeticFunction ℝ) d) = 0
    rw [←ArithmeticFunction.coe_mul_zeta_apply,ArithmeticFunction.coe_moebius_mul_coe_zeta,ArithmeticFunction.one_apply_ne hn]
  have h := ArithmeticFunction.sum_moebius_mul_log_eq (n := n)
  simp only [ArithmeticFunction.log_apply] at h
  simp only [lambdaDiv,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,hz,zero_mul,h,sub_neg_eq_add,zero_add]

private theorem complete_divisorPrefix (n : ℕ) (hn : 0 < n) (a : ℕ → ℝ) :
    divisorPrefix n (fun d => (a d : ℂ)) n = ↑(∑ d ∈ n.divisors, a d) := by
  have hset : ((Finset.Icc 1 n).filter fun d => d ∣ n) = n.divisors := by
    ext d
    simp only [Finset.mem_filter,Finset.mem_Icc,Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2,hn.ne'⟩, fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn,Nat.le_of_dvd hn h.1⟩,h.1⟩⟩
  simp only [divisorPrefix,←Finset.sum_filter,hset,Complex.ofReal_sum]

private theorem norm_lambdaDiv_bank (D : ℕ) :
    (∑ d ∈ Finset.Icc 1 D, |lambdaDiv D d|) ≤ (D:ℝ)*Real.log D := by
  have hb (d : ℕ) (hd : d ∈ Finset.Icc 1 D) : |lambdaDiv D d| ≤ Real.log D := by
    have hp : 0 < (d:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
    have hl := Real.log_nonneg (show 1 ≤ (d:ℝ) by exact_mod_cast (Finset.mem_Icc.mp hd).1)
    have hμ : |(ArithmeticFunction.moebius d:ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    have hlog := Real.log_le_log hp (by exact_mod_cast (Finset.mem_Icc.mp hd).2 : (d:ℝ)≤D)
    rw [lambdaDiv,abs_mul,abs_of_nonneg (sub_nonneg.mpr hlog)]
    exact (mul_le_of_le_one_left (sub_nonneg.mpr hlog) hμ).trans (sub_le_self _ hl)
  simpa only [Finset.sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul] using Finset.sum_le_sum hb

private theorem norm_shiftDiv (g : ArithmeticFunction ℝ) (L : ℝ) (hg : ∀ m, |g m| ≤ L) (r : ℕ) :
    |shiftDiv g r| ≤ (r.divisors.card:ℝ)*L := by
  simp only [shiftDiv,ArithmeticFunction.mul_apply,ArithmeticFunction.intCoe_apply]
  rw [Nat.sum_divisorsAntidiagonal (fun i j => g i * ((ArithmeticFunction.moebius j):ℝ))]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hh (d : ℕ) (_ : d ∈ r.divisors) : |g d * (ArithmeticFunction.moebius (r/d):ℝ)| ≤ L := by
    rw [abs_mul]
    have h : |(ArithmeticFunction.moebius (r/d):ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := r/d)
    exact (mul_le_of_le_one_right (abs_nonneg _) h).trans (hg d)
  simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum hh

private theorem divisor_count_sum (R : ℕ) :
    (∑ r ∈ Finset.Icc 1 R, (r.divisors.card:ℝ)) ≤ (R:ℝ)*(harmonic R:ℝ) := by
  classical
  let I := Finset.Icc 1 R
  have hh (r : ℕ) (hr : r ∈ I) : (r.divisors.card:ℝ) = ∑ d ∈ I, if d ∣ r then (1:ℝ) else 0 := by
    have hr₀ := (Finset.mem_Icc.mp hr).1
    have hrR := (Finset.mem_Icc.mp hr).2
    have hs : (I.filter fun d => d ∣ r) = r.divisors := by
      ext d
      simp only [I,Finset.mem_filter,Finset.mem_Icc,Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2,Nat.ne_of_gt hr₀⟩,fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hr₀,(Nat.le_of_dvd hr₀ h.1).trans hrR⟩,h.1⟩⟩
    rw [Finset.sum_boole,hs]
  have hmult (d : ℕ) (hd : d ∈ I) : ((I.filter fun r => d ∣ r).card : ℝ) ≤ (R:ℝ)*(d:ℝ)⁻¹ := by
    have hp := (Finset.mem_Icc.mp hd).1
    have hs : (I.filter fun r => d ∣ r).card ≤ (Finset.Icc 1 (R/d)).card := by
      apply Finset.card_le_card_of_injOn (fun r => r/d)
      · intro r hr
        obtain ⟨hr,hdiv⟩ := Finset.mem_filter.mp hr
        have hpos := (Finset.mem_Icc.mp hr).1
        exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hpos hdiv) hp,
          Nat.div_le_div_right (Finset.mem_Icc.mp hr).2⟩
      · intro a ha b hb he
        have eq := congrArg (· * d) he
        simpa only [Nat.div_mul_cancel (Finset.mem_filter.mp ha).2,Nat.div_mul_cancel (Finset.mem_filter.mp hb).2] using eq
    have hn : (I.filter fun r => d ∣ r).card*d ≤ R := by
      simp [Nat.card_Icc] at hs
      exact (Nat.mul_le_mul_right d hs).trans (Nat.div_mul_le_self R d)
    rw [←div_eq_mul_inv,le_div_iff₀ (by exact_mod_cast hp : (0:ℝ) < d)]
    exact_mod_cast hn
  change (∑ r ∈ I, _) ≤ _
  rw [Finset.sum_congr rfl hh,Finset.sum_comm]
  simp only [Finset.sum_boole]
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,Finset.mul_sum]
  exact Finset.sum_le_sum hmult

theorem low_mangoldt_shift (A B D R : ℕ) (g : ArithmeticFunction ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hg : ∀ m, |g m| ≤ L) (ξ : ℂ) (hn : ‖ξ‖=1) (G : ℝ) (hG : 0 ≤ G) (hgeom : geomBound D R ξ G) :
    ‖∑ i ∈ Finset.range B, ξ^(A+i)*divisorPrefix D (fun d => (lambdaDiv D d:ℂ)) (A+i)*
      divisorPrefix R (fun r => (shiftDiv g r:ℂ)) (A+i+2)‖ ≤
      ((D:ℝ)*Real.log D)*((R:ℝ)*(harmonic R:ℝ)*L)*G := by
  have h := low_divisor_fourier A B D R (fun d => (lambdaDiv D d:ℂ)) (fun r => (shiftDiv g r:ℂ))
    ξ hn G hgeom
  simp only [Complex.norm_real,Real.norm_eq_abs] at h
  have hsum : (∑ r ∈ Finset.Icc 1 R, |shiftDiv g r|) ≤ (R:ℝ)*(harmonic R:ℝ)*L := by
    have h' := Finset.sum_le_sum (s := Finset.Icc 1 R) (fun r _ => norm_shiftDiv g L hg r)
    rw [←Finset.sum_mul] at h'
    exact h'.trans (mul_le_mul_of_nonneg_right (divisor_count_sum R) hL)
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul (norm_lambdaDiv_bank D) hsum
    (Finset.sum_nonneg fun _ _ => abs_nonneg _) ((Finset.sum_nonneg fun _ _ => abs_nonneg _).trans (norm_lambdaDiv_bank D))) hG)

-- Summation by parts preserves a bound on the initial sums under a positive decreasing factor.
private theorem abel_prefix (f : ℕ → ℂ) (v : ℕ → ℝ) (T : ℝ) (B : ℕ)
    (hpre : ∀ k ≤ B, ‖∑ i ∈ Finset.range k, f i‖ ≤ T)
    (hv : ∀ j, 0 ≤ v j) (hdec : ∀ j, v (j+1) ≤ v j) :
    ‖∑ i ∈ Finset.range B, (v i:ℂ)*f i‖ ≤ v 0*T := by
  let S := fun k => ∑ i ∈ Finset.range k, f i
  let F := fun k => ∑ i ∈ Finset.range k, (v i:ℂ)*f i
  have haux (k : ℕ) (hk : k ≤ B) : ‖F k - v k*S k‖ ≤ (v 0-v k)*T := by
    induction k with
    | zero => simp [S,F]
    | succ k ih =>
      have he : F (k+1) - v (k+1)*S (k+1) =
          (F k - v k*S k) + (((v k-v (k+1)):ℝ):ℂ)*S (k+1) := by
        dsimp only [S,F]; rw [Finset.sum_range_succ,Finset.sum_range_succ,Complex.ofReal_sub]; ring
      rw [he]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hdec k))]
      have hh := mul_le_mul_of_nonneg_left (hpre (k+1) hk) (sub_nonneg.mpr (hdec k))
      change _*‖S (k+1)‖ ≤ _ at hh
      linarith only [hh,ih (by omega)]
  have he : F B = (F B - v B * S B) + v B * S B := by ring
  change ‖F B‖ ≤ _
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hv B)]
  have hh := mul_le_mul_of_nonneg_left (hpre B le_rfl) (hv B)
  change _*‖S B‖ ≤ _ at hh
  linarith only [hh,haux B le_rfl]

-- The empty factorization has weight one. The Chen summand only evaluates this function at m ≥ 2.
private noncomputable def chenDivisorInput (N z y : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun m => if m=1 then 1 else if 2 ≤ m then shiftedChenWeight N z y (m-2) else 0,by simp⟩

private theorem chenDivisorInput_add_two (N z y n : ℕ) :
    chenDivisorInput N z y (n+2) = shiftedChenWeight N z y n := by
  simp [chenDivisorInput]

private noncomputable def analyticPrefix (D R n N z y : ℕ) : ℂ :=
  (↑((Real.log (n:ℝ))⁻¹):ℂ)*divisorPrefix D (fun d => (lambdaDiv D d:ℂ)) n *
    divisorPrefix R (fun r => (shiftDiv (chenDivisorInput N z y) r:ℂ)) (n+2)

private theorem analyticPrefix_full (n N z y : ℕ) (hn : 0 < n) :
    analyticPrefix n (n+2) n N z y = ↑(normalizedLambda n*shiftedChenWeight N z y n) := by
  unfold analyticPrefix
  rw [complete_divisorPrefix n hn,complete_divisorPrefix (n+2) (by omega),sum_lambdaDiv,sum_shiftDiv,
    chenDivisorInput_add_two]
  simp [normalizedLambda,div_eq_mul_inv,mul_comm,mul_left_comm]

-- The low-divisor portion of the actual log-normalized Chen coefficient has uniform cancellation.
private theorem chen_low_fourier_bound (N z y A B D R : ℕ) (hcut : N < (z+1)^11)
    (hA : 2 ≤ A) (ξ : ℂ) (hn : ‖ξ‖=1) (G : ℝ) (hG : 0 ≤ G) (hgeom : geomBound D R ξ G) :
    ‖∑ i ∈ Finset.range B, ξ^(A+i)*analyticPrefix D R (A+i) N z y‖ ≤
      (Real.log (A:ℝ))⁻¹*((D:ℝ)*Real.log D*((R:ℝ)*(harmonic R:ℝ)*5)*G) := by
  let g := chenDivisorInput N z y
  let f := fun i : ℕ => ξ^(A+i)*divisorPrefix D (fun d => (lambdaDiv D d:ℂ)) (A+i)*
    divisorPrefix R (fun r => (shiftDiv g r:ℂ)) (A+i+2)
  let v := fun i : ℕ => (Real.log ((A+i:ℕ):ℝ))⁻¹
  have hg (m : ℕ) : |g m| ≤ 5 := by
    dsimp [g,chenDivisorInput]; split
    · norm_num
    · split
      · exact shiftedChenWeight_abs_le hcut _
      · norm_num
  have hl (i : ℕ) : 0 < Real.log ((A+i:ℕ):ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < A+i by omega))
  have hv (i : ℕ) : 0 ≤ v i := inv_nonneg.mpr (hl i).le
  have hdec (i : ℕ) : v (i+1) ≤ v i :=
    inv_anti₀ (hl i) (Real.log_le_log (by positivity) (by exact_mod_cast (show A+i ≤ A+(i+1) by omega)))
  have hb := abel_prefix f v _ B (fun k _ => low_mangoldt_shift A k D R g 5 (by norm_num)
    hg ξ hn G hG hgeom) hv hdec
  have he (i : ℕ) : ξ^(A+i)*analyticPrefix D R (A+i) N z y = (v i:ℂ)*f i := by
    dsimp only [analyticPrefix,f,v,g]; ring
  simp_rw [he]
  simpa only [v,Nat.add_zero] using hb

-- The low-divisor portion of the actual log-normalized Chen coefficient has uniform cancellation.
theorem chen_low_divisor_fourier (N z y A B D R q : ℕ) (hcut : N < (z+1)^11)
    (hA : 2 ≤ A) (ξ : ℂ) (hξ : IsPrimitiveRoot ξ q) (hn : ‖ξ‖=1) (hq : q.Prime)
    (hd : D < q) (hr : R < q) :
    ‖∑ i ∈ Finset.range B, ξ^(A+i)*analyticPrefix D R (A+i) N z y‖ ≤
      (Real.log (A:ℝ))⁻¹*((D:ℝ)*Real.log D*((R:ℝ)*(harmonic R:ℝ)*5)*q) :=
  chen_low_fourier_bound N z y A B D R hcut hA ξ hn q (Nat.cast_nonneg _) (prime_geom_bound D R q ξ hξ hn hq hd hr)

-- The low-divisor portion of the actual log-normalized Chen coefficient has uniform cancellation.
theorem chen_low_divisor_minor_arcs (N z y A B D R : ℕ) (hcut : N < (z+1)^11)
    (hA : 2 ≤ A) (ξ : ℂ) (hn : ‖ξ‖=1) (ρ : ℝ) (hρ : 0 < ρ)
    (hsep : ∀ l ∈ Finset.Icc 1 (D*R), ρ ≤ ‖ξ^l-1‖) :
    ‖∑ i ∈ Finset.range B, ξ^(A+i)*analyticPrefix D R (A+i) N z y‖ ≤
      (Real.log (A:ℝ))⁻¹*((D:ℝ)*Real.log D*((R:ℝ)*(harmonic R:ℝ)*5)*(2/ρ+1)) :=
  chen_low_fourier_bound N z y A B D R hcut hA ξ hn _ (by positivity) (minor_geom_bound D R ξ hn ρ hρ hsep)

private theorem divisorPrefix_only_one (n D : ℕ) (a : ℕ → ℂ) (hD : 1 ≤ D)
    (h : ∀ d ∈ Finset.Icc 1 D, d ∣ n → d=1) : divisorPrefix D a n = a 1 := by
  unfold divisorPrefix
  rw [Finset.sum_eq_single 1]
  · simp
  · intro d hd hn
    exact ite_eq_right (fun hdiv => hn (h d hd hdiv))
  · simp [hD]

-- The local truncation keeps the usual log D weight on genuine primes with rough shift.
theorem analyticPrefix_on_rough_prime (N z y p D R : ℕ) (hp : p.Prime) (hD : 1 ≤ D)
    (hR : 1 ≤ R) (hDp : D < p) (hrough : R < (p+2).minFac) :
    analyticPrefix D R p N z y = ↑(Real.log D / Real.log p) := by
  have h₁ (d : ℕ) (hd : d ∈ Finset.Icc 1 D) (hdiv : d ∣ p) : d=1 := by
    rcases (Nat.dvd_prime hp).mp hdiv with h|rfl
    · exact h
    · have := (Finset.mem_Icc.mp hd).2; omega
  have h₂ (r : ℕ) (hr : r ∈ Finset.Icc 1 R) (hdiv : r ∣ p+2) : r=1 := by
    obtain ⟨rl,ru⟩ := Finset.mem_Icc.mp hr
    by_contra he
    have bound := Nat.minFac_le_of_dvd (by omega : 2 ≤ r) hdiv
    omega
  have hc : shiftDiv (chenDivisorInput N z y) 1 = 1 := by
    rw [shiftDiv,ArithmeticFunction.mul_apply_one]
    simp [chenDivisorInput,ArithmeticFunction.intCoe_apply]
  rw [analyticPrefix,divisorPrefix_only_one p D _ hD h₁,divisorPrefix_only_one (p+2) R _ hR h₂,hc]
  simp [lambdaDiv,div_eq_mul_inv,mul_comm]

private def boxOnCycle (J A B : ℕ) (u : ℕ → ℂ) (n : ZMod J) : ℂ :=
  ∑ i ∈ Finset.range B, if ((A+i:ℕ):ZMod J) = n then u (A+i) else 0

private theorem box_dft (J A B : ℕ) [NeZero J] (u : ℕ → ℂ) (k : ZMod J) :
    ZMod.dft (boxOnCycle J A B u) k =
      ∑ i ∈ Finset.range B, ZMod.stdAddChar (-k)^(A+i)*u (A+i) := by
  rw [ZMod.dft_apply]
  simp only [smul_eq_mul,boxOnCycle,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte]
  rw [←AddChar.map_nsmul_eq_pow,nsmul_eq_mul,mul_neg]

-- Parseval applied once to the inverse transform and once to the companion weight.
private theorem cycle_parseval (J : ℕ) [NeZero J] (f : ZMod J → ℂ) :
    (∑ n, ‖ZMod.dft f n‖^2) = (J:ℝ)*∑ n, ‖f n‖^2 := by
  have h := Conjectures.QuadraticPrimes.LeventFiniteDftParseval J f f
  simp only [RCLike.star_def,Complex.mul_conj',←Complex.ofReal_natCast] at h
  exact_mod_cast h

private noncomputable def freqPart {J : ℕ} [NeZero J] (K : Finset (ZMod J)) (u : ZMod J → ℂ) :=
  ZMod.dft.symm (fun k => if k ∈ K then ZMod.dft u k else 0)

private theorem freqPart_add_compl {J : ℕ} [NeZero J] (K : Finset (ZMod J)) (u : ZMod J → ℂ) :
    freqPart K u + freqPart Kᶜ u = u := by
  apply ZMod.dft.injective
  rw [map_add]
  funext k
  simp only [freqPart,LinearEquiv.apply_symm_apply,Pi.add_apply,Finset.mem_compl]
  by_cases h : k ∈ K <;> simp [h]

private theorem freqPart_energy {J : ℕ} [NeZero J] (K : Finset (ZMod J)) (u : ZMod J → ℂ)
    (T : ℝ) (ht : ∀ k ∈ K, ‖ZMod.dft u k‖ ≤ T) :
    (∑ n, ‖freqPart K u n‖^2) ≤ T^2 := by
  classical
  have h := cycle_parseval J (freqPart K u)
  have he : ZMod.dft (freqPart K u) = (fun k => if k ∈ K then ZMod.dft u k else 0) := ZMod.dft.apply_symm_apply _
  rw [he] at h
  have hb := Finset.sum_le_sum (s := Finset.univ) (g := fun _ => T^2) (fun k _ =>
    show ‖if k ∈ K then ZMod.dft u k else 0‖^2 ≤ T^2 by
      by_cases hk : k ∈ K
      · simpa only [hk,↓reduceIte] using pow_le_pow_left₀ (norm_nonneg _) (ht k hk) 2
      · simpa only [hk,↓reduceIte,norm_zero,zero_pow (by decide : 2 ≠ 0)] using sq_nonneg T)
  rw [h] at hb
  apply le_of_mul_le_mul_left (a := (J:ℝ)) _ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne J))
  simpa only [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul] using hb

private theorem box_injective (J A B : ℕ) (hB : B ≤ J) :
    Set.InjOn (fun i : ℕ => ((A+i:ℕ):ZMod J)) (Finset.range B : Set ℕ) := by
  intro i hi j hj he
  have h := Nat.ModEq.add_left_cancel' A ((ZMod.natCast_eq_natCast_iff _ _ _).mp he)
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt ((Finset.mem_range.mp hi).trans_le hB),
    Nat.mod_eq_of_lt ((Finset.mem_range.mp hj).trans_le hB)] using h

private theorem cyclic_box_at (J A B : ℕ) (hB : B ≤ J) (u : ℕ → ℂ) (i : ℕ)
    (hi : i ∈ Finset.range B) : boxOnCycle J A B u ((A+i:ℕ):ZMod J) = u (A+i) := by
  unfold boxOnCycle
  rw [Finset.sum_eq_single i]
  · simp
  · intro b hb hbi
    exact ite_eq_right (fun he => hbi (box_injective J A B hB hb hi he))
  · simp [hi]

private theorem freqPart_box_test {J : ℕ} [NeZero J] (A B : ℕ) (hB : B ≤ J)
    (K : Finset (ZMod J)) (u : ZMod J → ℂ) (T : ℝ) (hT : ∀ k ∈ K, ‖ZMod.dft u k‖ ≤ T)
    (v : ℕ → ℂ) (V : ℝ) (hv : ∀ i ∈ Finset.range B, ‖v i‖ ≤ V) :
    ‖∑ i ∈ Finset.range B, freqPart K u ((A+i:ℕ):ZMod J) * v i‖^2 ≤ T^2*((B:ℝ)*V^2) := by
  let f := fun i : ℕ => ‖freqPart K u ((A+i:ℕ):ZMod J)‖
  have h₁ : (∑ i ∈ Finset.range B, (f i)^2) ≤ T^2 := by
    dsimp [f]
    rw [←Finset.sum_image (f := fun k => ‖freqPart K u k‖^2) (box_injective J A B hB)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)).trans
      (freqPart_energy K u T hT)
  have h₂ : (∑ i ∈ Finset.range B, ‖v i‖^2) ≤ (B:ℝ)*V^2 := by
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
      Finset.sum_le_sum (fun i hi => pow_le_pow_left₀ (norm_nonneg _) (hv i hi) 2)
  have hs : ‖∑ i ∈ Finset.range B, freqPart K u ((A+i:ℕ):ZMod J)*v i‖ ≤ ∑ i ∈ Finset.range B, f i*‖v i‖ := by
    simpa only [f,norm_mul] using norm_sum_le (Finset.range B) (fun i => freqPart K u ((A+i:ℕ):ZMod J)*v i)
  exact (pow_le_pow_left₀ (norm_nonneg _) hs 2).trans ((Finset.sum_mul_sq_le_sq_mul_sq ..
    ).trans (mul_le_mul h₁ h₂ (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg T)))

private theorem harmonic_le_nat (R : ℕ) : (harmonic R:ℝ) ≤ (R:ℝ) := by
  have hh := Finset.sum_le_sum (s := Finset.Icc 1 R) (fun d hd =>
    inv_le_one_of_one_le₀ (by exact_mod_cast (Finset.mem_Icc.mp hd).1 : (1:ℝ) ≤ d))
  simpa [harmonic_eq_sum_Icc,Nat.card_Icc] using hh

private theorem spectral_low_bound (N z y A B D R P : ℕ) (hcut : N < (z+1)^11)
    (hA : 2 ≤ A) (hP : 0 < P) (hD : D ≤ P) (hR : R ≤ P) (ξ : ℂ) (hn : ‖ξ‖=1)
    (hsep : ∀ l ∈ Finset.Icc 1 (D*R), (P:ℝ)⁻¹ ≤ ‖ξ^l-1‖) :
    ‖∑ i ∈ Finset.range B, ξ^(A+i)*analyticPrefix D R (A+i) N z y‖ ≤ 30*(P:ℝ)^5 := by
  have hP' : (1:ℝ) ≤ P := by exact_mod_cast hP
  have hA' : (2:ℝ) ≤ A := by exact_mod_cast hA
  have hlogA : (1/2:ℝ) ≤ Real.log A := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at hh
    exact hh.trans (Real.log_le_log (by norm_num) hA')
  have hi : (Real.log A)⁻¹ ≤ 2 := by simpa using (inv_anti₀ (by norm_num : (0:ℝ)<1/2) hlogA)
  have hl : Real.log (D:ℝ) ≤ (D:ℝ) := by
    by_cases h : D=0
    · simp [h]
    · linarith only [Real.log_le_sub_one_of_pos (by exact_mod_cast Nat.pos_of_ne_zero h : (0:ℝ)<D)]
  have h₁ : (D:ℝ)*Real.log D ≤ (P:ℝ)^2 := by
    refine (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg D)).trans ?_
    simpa only [sq] using (pow_le_pow_left₀ (Nat.cast_nonneg D) (by exact_mod_cast hD : (D:ℝ)≤P) 2)
  have h₂ : (R:ℝ)*(harmonic R:ℝ)*5 ≤ (P:ℝ)^2*5 := by
    apply mul_le_mul_of_nonneg_right _ (by norm_num)
    refine (mul_le_mul_of_nonneg_left (harmonic_le_nat R) (Nat.cast_nonneg R)).trans ?_
    simpa only [sq] using (pow_le_pow_left₀ (Nat.cast_nonneg R) (by exact_mod_cast hR : (R:ℝ)≤P) 2)
  have h₃ : 2/(P:ℝ)⁻¹+1 ≤ 3*P := by rw [div_inv_eq_mul]; linarith
  have hpr : (0:ℝ)<P := by exact_mod_cast hP
  have hb := chen_low_divisor_minor_arcs N z y A B D R hcut hA ξ hn _ (inv_pos.mpr hpr) hsep
  apply hb.trans
  have hhar : (0:ℝ) ≤ harmonic R := by
    exact_mod_cast (show (0:ℚ) ≤ harmonic R by rw [harmonic_eq_sum_Icc]; exact Finset.sum_nonneg (fun _ _ => by positivity))
  have hh₁ := mul_le_mul h₁ h₂ (by positivity) (sq_nonneg (P:ℝ))
  have hh₂ := mul_le_mul hh₁ h₃ (by positivity) (by positivity)
  have hh₃ := mul_le_mul hi hh₂ (by
    have hlogD : 0 ≤ Real.log (D:ℝ) := by
      by_cases h : D=0
      · simp [h]
      · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)
    positivity) (by norm_num : (0:ℝ) ≤ 2)
  exact hh₃.trans_eq (by ring)

private noncomputable def minorGrid (J D R P : ℕ) [NeZero J] : Finset (ZMod J) := by
  classical
  exact Finset.univ.filter (fun k => ∀ l ∈ Finset.Icc 1 (D*R),
    (P:ℝ)⁻¹ ≤ ‖ZMod.stdAddChar (-k)^l-1‖)

private theorem grid_separation {J D R P : ℕ} [NeZero J] {k : ZMod J} (h : k ∈ minorGrid J D R P) :
    ∀ l ∈ Finset.Icc 1 (D*R), (P:ℝ)⁻¹ ≤ ‖ZMod.stdAddChar (-k)^l-1‖ := by
  unfold minorGrid at h
  simp only [Finset.mem_filter] at h
  exact h.2

-- At every target the low-divisor minor arcs can be discarded against any bounded companion.
theorem chen_box_discard_low_minor (J N z y A B D R P : ℕ) [NeZero J] (hcut : N < (z+1)^11)
    (hA : 2 ≤ A) (hP : 0 < P) (hD : D ≤ P) (hR : R ≤ P) (hsize : P^12 ≤ B) (hB : B ≤ J)
    (v : ℕ → ℂ) (V : ℝ) (hV : 0 ≤ V) (hv : ∀ i ∈ Finset.range B, ‖v i‖ ≤ V) :
    let K := minorGrid J D R P
    let lo := fun m => analyticPrefix D R m N z y
    let major := freqPart Kᶜ (boxOnCycle J A B lo)
    ‖∑ i ∈ Finset.range B, (lo (A+i) - major ((A+i:ℕ):ZMod J))*v i‖*(P:ℝ) ≤ 30*(B:ℝ)*V := by
  classical
  let K := minorGrid J D R P
  let lo := fun m => analyticPrefix D R m N z y
  let u := boxOnCycle J A B lo
  have hu (k : ZMod J) (hk : k ∈ K) : ‖ZMod.dft u k‖ ≤ 30*(P:ℝ)^5 := by
    rw [show u = boxOnCycle J A B lo from rfl,box_dft]
    exact spectral_low_bound N z y A B D R P hcut hA hP hD hR _ (by simp [ZMod.stdAddChar_apply])
      (grid_separation hk)
  let e := ∑ i ∈ Finset.range B, freqPart K u ((A+i:ℕ):ZMod J)*v i
  have hs := freqPart_box_test A B hB K u (30*(P:ℝ)^5) hu v V hv
  change ‖e‖^2 ≤ _ at hs
  have hh := mul_le_mul_of_nonneg_right hs (sq_nonneg (P:ℝ))
  have hpow : (P:ℝ)^12 ≤ (B:ℝ) := by exact_mod_cast hsize
  have hh' := mul_le_mul_of_nonneg_right hpow (show 0 ≤ 900*(B:ℝ)*V^2 by positivity)
  have hbound : ‖e‖*(P:ℝ) ≤ 30*(B:ℝ)*V := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    nlinarith only [hh,hh']
  have he : (∑ i ∈ Finset.range B, (lo (A+i) - freqPart Kᶜ u ((A+i:ℕ):ZMod J))*v i) = e := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have h := congrFun (freqPart_add_compl K u) ((A+i:ℕ):ZMod J)
    change freqPart K u _ + freqPart Kᶜ u _ = boxOnCycle J A B lo _ at h
    rw [cyclic_box_at J A B hB lo i hi] at h
    rw [←h,add_sub_cancel_right]
  change ‖∑ i ∈ Finset.range B, (lo (A+i) - freqPart Kᶜ u ((A+i:ℕ):ZMod J))*v i‖*(P:ℝ) ≤ _
  rwa [he]

private theorem unit_pow_error (v : ℂ) (hv : ‖v‖=1) (i : ℕ) : ‖v^i-1‖ ≤ (i:ℝ)*‖v-1‖ := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show v^(i+1)-1 = (v^i-1)*v+(v-1) by rw [pow_succ]; ring]
    have hh := norm_add_le ((v^i-1)*v) (v-1)
    rw [norm_mul,hv,mul_one] at hh
    push_cast; linarith only [hh,ih]


-- A short geometric progression detects grid phases close to one.
private theorem near_one_sum (v : ℂ) (T : ℕ) (hT : 0 < T) (hv : ‖v‖=1)
    (hnear : ‖v-1‖ < (((2*T:ℕ):ℝ))⁻¹) :
    (T:ℝ)/2 ≤ ‖∑ i ∈ Finset.range T, v^i‖ := by
  have hpos : (0:ℝ) < T := by exact_mod_cast hT
  have hnear' : ‖v-1‖*(2*(T:ℝ)) ≤ 1 := by
    rw [←le_div_iff₀ (by positivity : 0 < 2*(T:ℝ))]
    simpa only [Nat.cast_mul,Nat.cast_ofNat,one_div] using hnear.le
  have each (i : ℕ) (hi : i ∈ Finset.range T) : ‖v^i-1‖ ≤ (1/2:ℝ) := by
    have hz : (i:ℝ) ≤ T := by exact_mod_cast (Finset.mem_range.mp hi).le
    linarith only [unit_pow_error v hv i,mul_le_mul_of_nonneg_right hz (norm_nonneg (v-1)),hnear']
  have hdiff : ‖(∑ i ∈ Finset.range T, v^i) - (T:ℂ)‖ ≤ (T:ℝ)/2 := by
    have eq : (T:ℂ) = ∑ _i ∈ Finset.range T, (1:ℂ) := by simp
    rw [eq,←Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum each).trans_eq ?_)
    simp; ring
  have hrev := norm_sub_norm_le ((T:ℂ)) (∑ i ∈ Finset.range T, v^i)
  rw [norm_sub_rev,Complex.norm_natCast] at hrev
  linarith only [hrev,hdiff]

private theorem sparse_fourier (J l T : ℕ) [NeZero J] (hl : 0 < l) (hwidth : l*T ≤ J) :
    let S := (Finset.range T).image (fun i : ℕ => ((i*l:ℕ):ZMod J))
    let f := fun x : ZMod J => if x ∈ S then (1:ℂ) else 0
    (∀ k, ZMod.dft f k = ∑ i ∈ Finset.range T, (ZMod.stdAddChar (-k)^l)^i) ∧
      ∑ k, ‖ZMod.dft f k‖^2 = (J:ℝ)*T := by
  classical
  let S := (Finset.range T).image (fun i : ℕ => ((i*l:ℕ):ZMod J))
  let f := fun x : ZMod J => if x ∈ S then (1:ℂ) else 0
  have hinj : Set.InjOn (fun i : ℕ => ((i*l:ℕ):ZMod J)) (Finset.range T : Set ℕ) := by
    intro i hi j hj he
    have small (a : ℕ) (ha : a ∈ Finset.range T) : a*l < J := by
      exact (Nat.mul_lt_mul_of_pos_right (Finset.mem_range.mp ha) hl).trans_le ((Nat.mul_comm T l) ▸ hwidth)
    have h := (ZMod.natCast_eq_natCast_iff' _ _ _).mp he
    rw [Nat.mod_eq_of_lt (small i hi),Nat.mod_eq_of_lt (small j hj)] at h
    exact Nat.eq_of_mul_eq_mul_right hl h
  have hcard : S.card = T := (Finset.card_image_of_injOn hinj).trans (Finset.card_range T)
  constructor
  · intro k
    change ZMod.dft f k = _
    rw [ZMod.dft_apply]
    simp only [f,smul_eq_mul,mul_ite,mul_one,mul_zero,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro i _
    rw [←pow_mul,←AddChar.map_nsmul_eq_pow,nsmul_eq_mul,mul_neg,Nat.mul_comm l i]
  · change (∑ k, ‖ZMod.dft f k‖^2) = _
    rw [cycle_parseval]
    have hpoint (x : ZMod J) : ‖f x‖^2 = (if x ∈ S then (1:ℝ) else 0) := by
      by_cases h : x ∈ S <;> simp [f,h]
    simp only [hpoint,Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter,hcard]

-- On a sufficiently fine grid the number of discarded frequencies is O(J D R/T).
theorem major_grid_count (J D R T : ℕ) [NeZero J] (hT : 0 < T) (hwidth : (D*R)*T ≤ J) :
    (((minorGrid J D R (2*T))ᶜ.card:ℕ):ℝ)*T ≤ 4*(D*R:ℕ)*(J:ℝ) := by
  classical
  let I := Finset.Icc 1 (D*R)
  let bad := fun l : ℕ => Finset.univ.filter (fun k : ZMod J =>
    ‖ZMod.stdAddChar (-k)^l-1‖ < (((2*T:ℕ):ℝ))⁻¹)
  have hsub : (minorGrid J D R (2*T))ᶜ ⊆ I.biUnion bad := by
    intro k hk
    have h := Finset.mem_compl.mp hk
    unfold minorGrid at h
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at h
    push Not at h
    obtain ⟨l,hl,he⟩ := h
    exact Finset.mem_biUnion.mpr ⟨l,hl,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩
  have hc (l : ℕ) (hl : l ∈ I) : ((bad l).card:ℝ)*T ≤ 4*(J:ℝ) := by
    obtain ⟨hl₀,hle⟩ := Finset.mem_Icc.mp hl
    let S := (Finset.range T).image (fun i : ℕ => ((i*l:ℕ):ZMod J))
    let f := fun x : ZMod J => if x ∈ S then (1:ℂ) else 0
    have ⟨hf,he⟩ := sparse_fourier J l T hl₀ ((Nat.mul_le_mul_right T hle).trans hwidth)
    change ∀ k, ZMod.dft f k = _ at hf
    change (∑ k, ‖ZMod.dft f k‖^2) = _ at he
    have hlow (k : ZMod J) (hk : k ∈ bad l) : (T:ℝ)/2 ≤ ‖ZMod.dft f k‖ := by
      rw [hf]
      exact near_one_sum _ T hT (by simp [ZMod.stdAddChar_apply,norm_pow]) (Finset.mem_filter.mp hk).2
    have hh := (Finset.sum_le_sum (s := bad l) (fun k hk => pow_le_pow_left₀ (by positivity : 0 ≤ (T:ℝ)/2) (hlow k hk) 2)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _))
    rw [he] at hh
    simp only [Finset.sum_const,nsmul_eq_mul] at hh
    apply le_of_mul_le_mul_right (a := (T:ℝ)) _ (by exact_mod_cast hT)
    linarith only [hh]
  have hn := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hh : (((minorGrid J D R (2*T))ᶜ.card:ℕ):ℝ) ≤ ∑ l ∈ I, ((bad l).card:ℝ) := by exact_mod_cast hn
  have hs := Finset.sum_le_sum hc
  rw [←Finset.sum_mul] at hs
  refine (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg T)).trans (hs.trans_eq ?_)
  simp [I,Nat.card_Icc]; ring

-- Keep only major frequencies of the low-divisor block. The remaining arithmetic tail is exact.
theorem chen_short_box_low_divisors (J N z y A B s : ℕ) [NeZero J] (hcut : N < (z+1)^11)
    (hA : 2 ≤ A) (hs : 0 < s) (hsize : (8*s^3)^12 ≤ B) (hB : B ≤ J)
    (v : ℕ → ℂ) (V : ℝ) (hV : 0 ≤ V) (hv : ∀ i ∈ Finset.range B, ‖v i‖ ≤ V) :
    let K := minorGrid J s s (8*s^3)
    let lo := fun m => analyticPrefix s s m N z y
    let tail := fun m => analyticPrefix m (m+2) m N z y - lo m
    let major := freqPart Kᶜ (boxOnCycle J A B lo)
    Kᶜ.card*s ≤ J ∧
    ‖∑ i ∈ Finset.range B, ((↑(normalizedLambda (A+i)*shiftedChenWeight N z y (A+i)):ℂ) -
      (tail (A+i)+major ((A+i:ℕ):ZMod J)))*v i‖*(8*s^3:ℕ) ≤ 30*(B:ℝ)*V := by
  let P := 8*s^3
  have hp : 0 < P := by dsimp [P]; positivity
  have hsP : s ≤ P := by
    have h := Nat.le_self_pow (by decide : 3 ≠ 0) s
    dsimp [P]; omega
  have hsmall : s*s*(4*s^3) ≤ P^12 := by
    have hsq : s^2 ≤ s^3 := Nat.pow_le_pow_right hs (by decide)
    have h₁ : s*s ≤ P := by dsimp [P]; rw [←sq]; omega
    exact (Nat.mul_le_mul h₁ (by dsimp [P]; omega : 4*s^3 ≤ P)).trans (by
      rw [←sq]; exact Nat.pow_le_pow_right hp (by decide))
  have hc := major_grid_count J s s (4*s^3) (by positivity) (hsmall.trans (hsize.trans hB))
  rw [show 2*(4*s^3) = P by dsimp [P]; ring] at hc
  have hc' : ((minorGrid J s s P)ᶜ.card)*(4*s^3) ≤ 4*(s*s)*J := by exact_mod_cast hc
  constructor
  · change ((minorGrid J s s P)ᶜ.card)*s ≤ J
    apply Nat.le_of_mul_le_mul_right (c := 4*s^2) _ (by positivity)
    nlinarith only [hc']
  · have h := chen_box_discard_low_minor J N z y A B s s P hcut hA hp hsP hsP hsize hB v V hV hv
    let lo := fun m => analyticPrefix s s m N z y
    let major := freqPart (minorGrid J s s P)ᶜ (boxOnCycle J A B lo)
    have he (i : ℕ) : (↑(normalizedLambda (A+i)*shiftedChenWeight N z y (A+i)):ℂ) -
        (analyticPrefix (A+i) (A+i+2) (A+i) N z y-lo (A+i)+major ((A+i:ℕ):ZMod J)) =
        lo (A+i)-major ((A+i:ℕ):ZMod J) := by
      rw [analyticPrefix_full (A+i) N z y (by omega)]
      ring
    let act := fun m => (↑(normalizedLambda m*shiftedChenWeight N z y m):ℂ)
    let rem := fun m => analyticPrefix m (m+2) m N z y-lo m
    change ‖∑ i ∈ Finset.range B, (act (A+i)-(rem (A+i)+major ((A+i:ℕ):ZMod J)))*v i‖*(P:ℝ) ≤ _
    change ‖∑ i ∈ Finset.range B, (lo (A+i)-major ((A+i:ℕ):ZMod J))*v i‖*(P:ℝ) ≤ _ at h
    have eq : (∑ i ∈ Finset.range B, (act (A+i)-(rem (A+i)+major ((A+i:ℕ):ZMod J)))*v i) =
        ∑ i ∈ Finset.range B, (lo (A+i)-major ((A+i:ℕ):ZMod J))*v i :=
      Finset.sum_congr rfl (fun i _ => congrArg (·*v i) (he i))
    rwa [eq]

private theorem geom_delta (v : ℂ) (hv : ‖v‖=1) (k : ℕ) :
    ‖∑ i ∈ Finset.range k, v^i‖*‖v-1‖ ≤ 2 := by
  rw [←norm_mul,geom_sum_mul]
  exact (norm_sub_le _ _).trans (by simp [norm_pow,hv]; norm_num)

-- The geometric sums over successive blocks cancel the drift inside each complete period.
private theorem slow_zero_period (f : ℕ → ℂ) (L B : ℕ) (hL : 0 < L) (C : ℝ)
    (hper : ∀ i, f (i+L)=f i) (hzero : ∑ i ∈ Finset.range L, f i = 0)
    (hmass : ∀ m ≤ L, ∑ i ∈ Finset.range m, ‖f i‖ ≤ C)
    (ω : ℂ) (hw : ‖ω‖=1) (hnear : ‖ω-1‖ < (((2*L:ℕ):ℝ))⁻¹) :
    ‖∑ i ∈ Finset.range B, ω^i*f i‖ ≤ 5*C := by
  let F := fun i => ω^i*f i
  have hstep (i : ℕ) : F (i+L) = ω^L*F i := by dsimp [F]; rw [pow_add,hper]; ring
  have hlocal : ‖∑ i ∈ Finset.range L, F i‖ ≤ (L:ℝ)*‖ω-1‖*C := by
    have he : ∑ i ∈ Finset.range L, F i = ∑ i ∈ Finset.range L, (ω^i-1)*f i := by
      simp only [F,sub_mul,one_mul,Finset.sum_sub_distrib,hzero,sub_zero]
    rw [he]
    refine (norm_sum_le _ _).trans ?_
    have hb (i : ℕ) (hi : i ∈ Finset.range L) : ‖(ω^i-1)*f i‖ ≤ ((L:ℝ)*‖ω-1‖)*‖f i‖ := by
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact (unit_pow_error ω hw i).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.mp hi).le) (norm_nonneg _))
    refine (Finset.sum_le_sum hb).trans ?_
    rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hmass L le_rfl) (by positivity)
  have hgeom (k : ℕ) : ‖∑ j ∈ Finset.range k, (ω^L)^j‖*((L:ℝ)*‖ω-1‖) ≤ 4 := by
    have hlow := near_one_sum ω L hL hw hnear
    have h := mul_le_mul_of_nonneg_right hlow (norm_nonneg (ω-1))
    rw [←norm_mul,geom_sum_mul] at h
    have hL' : (L:ℝ)*‖ω-1‖ ≤ 2*‖ω^L-1‖ := by linarith only [h]
    have hb := mul_le_mul_of_nonneg_left hL' (norm_nonneg (∑ j ∈ Finset.range k,(ω^L)^j))
    have hc := geom_delta (ω^L) (by simp [norm_pow,hw]) k
    linarith only [hb,hc]
  have hC : 0 ≤ C := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (hmass L le_rfl)
  have he := phase_blocks F L (ω^L) hstep (B/L) (Nat.mod B L)
  simp only [natMod_library] at he
  rw [Nat.div_add_mod'] at he
  change ‖∑ i ∈ Finset.range B, F i‖ ≤ _
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_pow,norm_pow,hw,one_pow,one_pow,one_mul]
  have hu : ‖∑ i ∈ Finset.range (Nat.mod B L), F i‖ ≤ C := by
    refine (norm_sum_le _ _).trans ?_
    simpa only [F,norm_mul,norm_pow,hw,one_pow,one_mul] using hmass (Nat.mod B L) (Nat.mod_lt _ hL).le
  have hmain := mul_le_mul_of_nonneg_left hlocal (norm_nonneg (∑ j ∈ Finset.range (B/L),(ω^L)^j))
  have hg := mul_le_mul_of_nonneg_right (hgeom (B/L)) hC
  change _ + ‖∑ i ∈ Finset.range (Nat.mod B L), F i‖ ≤ _
  linarith only [hmain,hg,hu]

-- A nontrivial q-th root stays away from one, uniformly over composite q as well.
private theorem root_chord (v : ℂ) (q : ℕ) (hq : 0 < q) (hv : ‖v‖=1) (hr : v^q=1)
    (hne : v ≠ 1) : (((2*q:ℕ):ℝ))⁻¹ ≤ ‖v-1‖ := by
  by_contra! hsmall
  have hh := near_one_sum v q hq hv hsmall
  rw [geom_sum_eq hne,hr,sub_self,zero_div,norm_zero] at hh
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  linarith
private theorem rational_cell_slow (A B d r q U : ℕ) (hd : 0 < d) (hr : 0 < r) (hq : 0 < q)
    (hU : d.lcm r ≤ U) (ξ ω : ℂ) (hξ : IsPrimitiveRoot ξ q) (hn : ‖ξ‖=1) (hw : ‖ω‖=1)
    (hclose : 4*(q:ℝ)*U*‖ω-1‖ < 1) :
    ‖∑ i ∈ Finset.range B, ω^(A+i)*(divisorPhase d r ξ (A+i)-cellMean d r q ξ)‖ ≤ 10*q := by
  let L := d.lcm r
  let f := divisorPhase d r ξ
  have hL : 0 < L := Nat.lcm_pos hd hr
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have ht : (L:ℝ)*‖ω-1‖ ≤ (U:ℝ)*‖ω-1‖ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hU) (norm_nonneg _)
  have hcloseL : 4*(q:ℝ)*((L:ℝ)*‖ω-1‖) < 1 := by
    have hh := mul_le_mul_of_nonneg_left ht (show 0 ≤ 4*(q:ℝ) by positivity)
    linarith only [hh,hclose]
  have hnear : ‖ω-1‖ < (((2*L:ℕ):ℝ))⁻¹ := by
    rw [←one_div,lt_div_iff₀ (by positivity)]
    push_cast
    have hqL := mul_le_mul_of_nonneg_right hq' (show 0 ≤ (L:ℝ)*‖ω-1‖ by positivity)
    linarith only [hcloseL,hqL,show 0 ≤ (L:ℝ)*‖ω-1‖ by positivity]
  by_cases hres : q ∣ L
  · have hper (i : ℕ) : f (i+L)=f i := by
      change divisorPhase d r ξ (i+d.lcm r)=_
      rw [divisorPhase_step,(hξ.pow_eq_one_iff_dvd L).mpr hres,one_mul]
    let S := ∑ i ∈ Finset.range L, f i
    let c := S/(L:ℂ)
    have hec : cellMean d r q ξ = c := by simp only [cellMean,show q ∣ d.lcm r from hres,↓reduceIte]; rfl
    have hs : ‖S‖ ≤ 1 := by simpa only [Nat.zero_add] using divisorPhase_piece 0 d r L ξ hn le_rfl
    have onePeriod : (L:ℂ)*c=S := by dsimp [c]; field_simp [show (L:ℂ) ≠ 0 by exact_mod_cast hL.ne']
    have hzero : ∑ i ∈ Finset.range L, (f (A+i)-c)=0 := by
      rw [Finset.sum_sub_distrib,period_sum_translate f L hper,Finset.sum_const,Finset.card_range,nsmul_eq_mul,onePeriod]
      exact sub_self _
    have hmass (m : ℕ) (hm : m ≤ L) : ∑ i ∈ Finset.range m, ‖f (A+i)-c‖ ≤ 2 := by
      refine (Finset.sum_le_sum (fun i _ => norm_sub_le (f (A+i)) c)).trans ?_
      rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      have hpoint (i : ℕ) : ‖f (A+i)‖ = (if d ∣ A+i ∧ r ∣ A+i+2 then (1:ℝ) else 0) := by
        dsimp [f,divisorPhase]; split <;> simp [norm_pow,hn]
      have hraw : ∑ i ∈ Finset.range m, ‖f (A+i)‖ ≤ 1 := by
        simp only [hpoint,Finset.sum_boole]; exact_mod_cast divisor_block_one A d r m hm
      have hrat : (m:ℝ)/L ≤ 1 := (div_le_one hL').mpr (by exact_mod_cast hm)
      have hcm : (m:ℝ)*‖c‖ ≤ 1 := by
        dsimp only [c]; rw [norm_div,Complex.norm_natCast,mul_div_left_comm]
        exact (mul_le_mul_of_nonneg_left hrat (norm_nonneg S)).trans (by simpa using hs)
      linarith
    have hb := slow_zero_period (fun i => f (A+i)-c) L B hL 2
      (fun i => by rw [←Nat.add_assoc,hper]) hzero hmass ω hw hnear
    rw [hec]
    simp_rw [pow_add,mul_assoc]
    rw [←Finset.mul_sum,norm_mul,norm_pow,hw,one_pow,one_mul]
    exact hb.trans (by linarith)
  · have hec : cellMean d r q ξ = 0 := by simp [cellMean,show ¬q ∣ d.lcm r from hres]
    have hh (i : ℕ) : ω^(A+i)*(divisorPhase d r ξ (A+i)-cellMean d r q ξ) =
          divisorPhase d r (ξ*ω) (A+i) := by
      rw [hec,sub_zero]; unfold divisorPhase; split <;> simp [mul_pow,mul_comm]
    simp_rw [hh]
    have hunit : ‖ξ*ω‖=1 := by simp [hn,hw]
    have hx := divisor_pair_fourier A B d r hd hr (ξ*ω) hunit
    have hnon : ξ^L ≠ 1 := fun he => hres ((hξ.pow_eq_one_iff_dvd L).mp he)
    have hroot : (ξ^L)^q=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul,hξ.pow_eq_one,one_pow]
    have sep := root_chord (ξ^L) q hq (by simp [norm_pow,hn]) hroot hnon
    have hfar : ‖ξ^L-1‖ ≤ (L:ℝ)*‖ω-1‖ + ‖(ξ*ω)^L-1‖ := by
      have he : ξ^L-1 = ξ^L*(1-ω^L)+((ξ*ω)^L-1) := by rw [mul_pow]; ring
      calc
        ‖ξ^L-1‖ = _ := congrArg norm he
        _ ≤ _ := norm_add_le _ _
        _ ≤ _ := by rw [norm_mul,norm_pow,hn,one_pow,one_mul,norm_sub_rev (1:ℂ)]; exact add_le_add_left (unit_pow_error ω hw L) _
    have hsep : 1 ≤ (4*(q:ℝ))*‖(ξ*ω)^L-1‖ := by
      have hpq : (0:ℝ)<2*q := by positivity
      have hlo : 1 ≤ ‖ξ^L-1‖*(2*(q:ℝ)) := (div_le_iff₀ hpq).mp (by simpa only [one_div,Nat.cast_mul,Nat.cast_ofNat] using sep)
      have hc := mul_le_mul_of_nonneg_right hfar hpq.le
      linarith only [hlo,hc,hcloseL]
    let K := ‖∑ j ∈ Finset.range (B/L), ((ξ*ω)^L)^j‖
    have hg := geom_delta ((ξ*ω)^L) (by rw [norm_pow,hunit,one_pow]) (B/L)
    have hK : K ≤ 8*q := by
      have hh' := mul_le_mul_of_nonneg_left hsep (show 0 ≤ K by dsimp [K]; positivity)
      have hh'' := mul_le_mul_of_nonneg_left hg (show 0 ≤ 4*(q:ℝ) by positivity)
      dsimp only [K] at *
      linarith only [hh',hh'']
    change ‖∑ i ∈ Finset.range B, divisorPhase d r (ξ*ω) (A+i)‖ ≤ _
    exact hx.trans (by change K+1 ≤ 10*q; linarith)
private noncomputable def bankMean (D R q : ℕ) (a b : ℕ → ℂ) (ξ : ℂ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 D, ∑ r ∈ Finset.Icc 1 R, (a d*b r)*cellMean d r q ξ

private theorem bank_slow (A B D R q : ℕ) (a b : ℕ → ℂ) (ξ ω : ℂ)
    (hξ : IsPrimitiveRoot ξ q) (hn : ‖ξ‖=1) (hq : 0 < q) (hw : ‖ω‖=1)
    (hclose : 4*(q:ℝ)*(D*R:ℕ)*‖ω-1‖ < 1) :
    ‖∑ i ∈ Finset.range B, ω^(A+i)*(ξ^(A+i)*divisorPrefix D a (A+i)*divisorPrefix R b (A+i+2)
      - bankMean D R q a b ξ)‖ ≤
      (∑ d ∈ Finset.Icc 1 D, ‖a d‖)*(∑ r ∈ Finset.Icc 1 R, ‖b r‖)*(10*(q:ℝ)) := by
  have he (i : ℕ) : ξ^(A+i)*divisorPrefix D a (A+i)*divisorPrefix R b (A+i+2) =
      ∑ d ∈ Finset.Icc 1 D, ∑ r ∈ Finset.Icc 1 R, (a d*b r)*divisorPhase d r ξ (A+i) := by
    unfold divisorPrefix
    rw [Finset.mul_sum (Finset.Icc 1 D),Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hd : d ∣ A+i <;> by_cases hr : r ∣ A+i+2 <;> simp [divisorPhase,hd,hr]
    ring
  have hc (i : ℕ) : ξ^(A+i)*divisorPrefix D a (A+i)*divisorPrefix R b (A+i+2) - bankMean D R q a b ξ =
      ∑ d ∈ Finset.Icc 1 D, ∑ r ∈ Finset.Icc 1 R, (a d*b r)*(divisorPhase d r ξ (A+i)-cellMean d r q ξ) := by
    rw [he]; simp only [bankMean,mul_sub,Finset.sum_sub_distrib]
  have hew (i : ℕ) : ω^(A+i)*(ξ^(A+i)*divisorPrefix D a (A+i)*divisorPrefix R b (A+i+2) - bankMean D R q a b ξ) =
      ∑ d ∈ Finset.Icc 1 D, ∑ r ∈ Finset.Icc 1 R, (a d*b r)*(ω^(A+i)*(divisorPhase d r ξ (A+i)-cellMean d r q ξ)) := by
    rw [hc]; simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro d _; apply Finset.sum_congr rfl; intro r _; ring
  simp_rw [hew]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ d ∈ Finset.Icc 1 D, ∑ r ∈ Finset.Icc 1 R, ‖a d‖*‖b r‖*(10*(q:ℝ)) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
      rw [Finset.sum_comm]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr => ?_)
      rw [←Finset.mul_sum,norm_mul,norm_mul]
      exact mul_le_mul_of_nonneg_left
        (rational_cell_slow A B d r q (D*R) (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hr).1 hq
          ((Nat.le_of_dvd (Nat.mul_pos (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hr).1) (Nat.lcm_dvd_mul d r)).trans
            (Nat.mul_le_mul (Finset.mem_Icc.mp hd).2 (Finset.mem_Icc.mp hr).2)) ξ ω hξ hn hw hclose) (by positivity)
    _ = _ := by simp only [Finset.mul_sum,Finset.sum_mul]; exact Finset.sum_comm

-- The Fourier transform of the log-normalized low-divisor part has an explicit rational main term.
private noncomputable def chenBankMean (D R q N z y : ℕ) (ξ : ℂ) : ℂ :=
  bankMean D R q (fun d => (lambdaDiv D d:ℂ)) (fun r => (shiftDiv (chenDivisorInput N z y) r:ℂ)) ξ

theorem chen_low_slow (N z y A B D R q : ℕ) (hcut : N < (z+1)^11) (hA : 2 ≤ A) (hq : 0 < q)
    (ξ ω : ℂ) (hξ : IsPrimitiveRoot ξ q) (hn : ‖ξ‖=1) (hw : ‖ω‖=1)
    (hclose : 4*(q:ℝ)*(D*R:ℕ)*‖ω-1‖ < 1) :
    ‖∑ i ∈ Finset.range B, (ω^(A+i)*(ξ^(A+i)*analyticPrefix D R (A+i) N z y -
       chenBankMean D R q N z y ξ*((Real.log ((A+i:ℕ):ℝ))⁻¹:ℝ)))‖ ≤
      (Real.log (A:ℝ))⁻¹*((D:ℝ)*Real.log D*((R:ℝ)*(harmonic R:ℝ)*5)*(10*(q:ℝ))) := by
  let g := chenDivisorInput N z y
  let a := fun d => (lambdaDiv D d:ℂ)
  let b := fun r => (shiftDiv g r:ℂ)
  let M := chenBankMean D R q N z y ξ
  let f := fun i : ℕ => ω^(A+i)*(ξ^(A+i)*divisorPrefix D a (A+i)*divisorPrefix R b (A+i+2)-M)
  let v := fun i : ℕ => (Real.log ((A+i:ℕ):ℝ))⁻¹
  have hg (m : ℕ) : |g m| ≤ 5 := by
    dsimp [g,chenDivisorInput]; split
    · norm_num
    · split
      · exact shiftedChenWeight_abs_le hcut _
      · norm_num
  have hmass : (∑ r ∈ Finset.Icc 1 R, |shiftDiv g r|) ≤ (R:ℝ)*(harmonic R:ℝ)*5 := by
    have h := Finset.sum_le_sum (s := Finset.Icc 1 R) (fun r _ => norm_shiftDiv g 5 hg r)
    rw [←Finset.sum_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (divisor_count_sum R) (by norm_num))
  have hpre (k : ℕ) : ‖∑ i ∈ Finset.range k, f i‖ ≤
      (D:ℝ)*Real.log D*((R:ℝ)*(harmonic R:ℝ)*5)*(10*(q:ℝ)) := by
    have h := bank_slow A k D R q a b ξ ω hξ hn hq hw hclose
    simp only [a,b,Complex.norm_real,Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul (norm_lambdaDiv_bank D) hmass
      (Finset.sum_nonneg fun _ _ => abs_nonneg _) ((Finset.sum_nonneg fun _ _ => abs_nonneg _).trans (norm_lambdaDiv_bank D))) (by positivity))
  have hl (i : ℕ) : 0 < Real.log ((A+i:ℕ):ℝ) := Real.log_pos (by exact_mod_cast (show 1 < A+i by omega))
  have hh := abel_prefix f v _ B (fun k _ => hpre k) (fun i => inv_nonneg.mpr (hl i).le) (fun i =>
      inv_anti₀ (hl i) (Real.log_le_log (by positivity) (by exact_mod_cast (show A+i ≤ A+(i+1) by omega))))
  have he (i : ℕ) : (ω^(A+i)*(ξ^(A+i)*analyticPrefix D R (A+i) N z y -
      chenBankMean D R q N z y ξ*((Real.log ((A+i:ℕ):ℝ))⁻¹:ℝ))) = (v i:ℂ)*f i := by
    dsimp only [v,f,a,b,g,M,analyticPrefix]; ring
  simpa only [he,v,Nat.add_zero] using hh
-- Resolve a near return of the l-th power into a rational frequency and a slow phase.
private theorem rational_near_phase (v : ℂ) (hn : ‖v‖=1) (l : ℕ) (hl : 0 < l) :
    ∃ q : ℕ, 0 < q ∧ q ∣ l ∧ ∃ ξ ω : ℂ, IsPrimitiveRoot ξ q ∧ ‖ξ‖=1 ∧ ‖ω‖=1 ∧
      ξ*ω=v ∧ (l:ℝ)*‖ω-1‖ ≤ 2*‖v^l-1‖ := by
  let θ := (v^l).arg
  let ω := Complex.exp (Complex.I*((θ/l:ℝ):ℂ))
  let ξ := v/ω
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  have hvl : ‖v^l‖=1 := by simp [norm_pow,hn]
  have hbase : Complex.exp (Complex.I*(θ:ℂ))=v^l := by
    have h := Complex.norm_mul_exp_arg_mul_I (v^l)
    rw [hvl,Complex.ofReal_one,one_mul,mul_comm] at h
    exact h
  have hw : ‖ω‖=1 := by dsimp [ω]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  have hω : ω ≠ 0 := fun h => by simp [h] at hw
  have hwL : ω^l = v^l := by
    dsimp [ω]
    rw [←Complex.exp_nat_mul,←hbase]
    congr 1
    push_cast
    field_simp [show (l:ℂ) ≠ 0 by exact_mod_cast hl.ne']
  have hvne : v ≠ 0 := fun h => by simp [h] at hn
  have hx : ξ^l=1 := by dsimp [ξ]; rw [div_pow,hwL,div_self (pow_ne_zero _ hvne)]
  have hq := orderOf_dvd_of_pow_eq_one hx
  refine ⟨orderOf ξ,Nat.pos_of_dvd_of_pos hq hl,hq,ξ,ω,IsPrimitiveRoot.orderOf ξ,?_,hw,div_mul_cancel₀ v hω,?_⟩
  · simp [ξ,hn,hw]
  have hangle : |θ| ≤ 2*‖v^l-1‖ := by
    have hθ : |θ/2| ≤ Real.pi/2 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; gcongr; exact Complex.abs_arg_le_pi _
    have hs := Real.mul_abs_le_abs_sin hθ
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hs
    have hch := Complex.norm_exp_I_mul_ofReal_sub_one θ
    rw [hbase,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hch
    have hπ := Real.pi_lt_four
    have hpi := mul_le_mul_of_nonneg_left hs Real.pi_pos.le
    field_simp [Real.pi_ne_zero] at hpi
    nlinarith [abs_nonneg (Real.sin (θ/2)), mul_nonneg (by linarith : 0 ≤ 4-Real.pi) (abs_nonneg (Real.sin (θ/2)))]
  have hsmall := Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ/l)
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hl'] at hsmall
  exact (show (l:ℝ)*‖ω-1‖ ≤ |θ| by
    rw [mul_comm]; exact (le_div_iff₀ hl').mp hsmall).trans hangle
private theorem low_mass_bound (s A : ℕ) (hs : 0<s) (hA : 2≤A) :
    (Real.log (A:ℝ))⁻¹*((s:ℝ)*Real.log s*((s:ℝ)*(harmonic s:ℝ)*5)) ≤ 10*(s:ℝ)^4 := by
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hl := Real.log_nonneg hs'
  have hlogA : (1/2:ℝ) ≤ Real.log A := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at hh
    exact hh.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hA))
  have hi : (Real.log A)⁻¹ ≤ 2 := by simpa using (inv_anti₀ (by norm_num : (0:ℝ)<1/2) hlogA)
  have hls : Real.log (s:ℝ) ≤ s := by linarith only [Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<s)]
  have hharm : (0:ℝ) ≤ harmonic s := by exact_mod_cast (show (0:ℚ) ≤ harmonic s by
    rw [harmonic_eq_sum_Icc]; exact Finset.sum_nonneg (fun _ _ => by positivity))
  have h₁ := mul_le_mul hls (harmonic_le_nat s) hharm (Nat.cast_nonneg s)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (s:ℝ)^2*5 by positivity)
  have h₃ := mul_le_mul hi (le_refl ((s:ℝ)*Real.log s*((s:ℝ)*(harmonic s:ℝ)*5))) (by positivity) (by norm_num : (0:ℝ) ≤ 2)
  linarith only [h₂,h₃]

-- One rational main term suffices at every major frequency, uniformly in the box length.
-- Outside the major arcs the same bound holds with zero main term.
theorem chen_low_frequency_profile (N z y A B s : ℕ) (hcut : N < (z+1)^11) (hA : 2 ≤ A) (hs : 0 < s)
    (v : ℂ) (hv : ‖v‖=1) :
    let S := ∑ i ∈ Finset.range B, v^(A+i)*analyticPrefix s s (A+i) N z y
    let P : ℝ := 16*(s:ℝ)^3
    let distant := ∀ l ∈ Finset.Icc 1 (s*s), P⁻¹ ≤ ‖v^l-1‖
    (distant → ‖S‖ ≤ 330*(s:ℝ)^7) ∧ (¬distant → ∃ q : ℕ, 0 < q ∧ q ≤ s*s ∧ ∃ ξ ω : ℂ, IsPrimitiveRoot ξ q ∧ ‖ξ‖=1 ∧ ‖ω‖=1 ∧ ξ*ω=v ∧
      ‖S-chenBankMean s s q N z y ξ*
        (∑ i ∈ Finset.range B, ω^(A+i)*((Real.log ((A+i:ℕ):ℝ))⁻¹:ℝ))‖ ≤ 100*(s:ℝ)^6) := by
  classical
  let P : ℝ := 16*(s:ℝ)^3
  let S := ∑ i ∈ Finset.range B, v^(A+i)*analyticPrefix s s (A+i) N z y
  have hP : 0 < P := by dsimp [P]; positivity
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hs3 : (1:ℝ) ≤ (s:ℝ)^3 := one_le_pow₀ hs'
  have hm := low_mass_bound s A hs hA
  dsimp only
  constructor
  · intro hsep
    have hb := chen_low_divisor_minor_arcs N z y A B s s hcut hA v hv (P⁻¹) (inv_pos.mpr hP) hsep
    rw [div_inv_eq_mul,←mul_assoc] at hb
    have hb' := mul_le_mul_of_nonneg_right hm (show 0 ≤ 2*P+1 by positivity)
    have hp' : 2*P+1 ≤ 33*(s:ℝ)^3 := by dsimp [P]; linarith
    have ht := mul_le_mul_of_nonneg_left hp' (show 0≤10*(s:ℝ)^4 by positivity)
    calc
      _ ≤ _ := hb
      _ = _ := by ring
      _ ≤ _ := hb'
      _ ≤ _ := ht
      _ = _ := by ring
  · intro hsep
    push Not at hsep
    obtain ⟨l,hl,hnear⟩ := hsep
    obtain ⟨hl₀,hlU⟩ := Finset.mem_Icc.mp hl
    obtain ⟨q,hq,hql,ξ,ω,hξ,hn,hw,hv',hω⟩ := rational_near_phase v hv l hl₀
    have hql' : q ≤ l := Nat.le_of_dvd hl₀ hql
    have hS2 : ((s*s:ℕ):ℝ) ≤ (s:ℝ)^3 := by
      push_cast
      calc (s:ℝ)*s ≤ (s*s)*s := le_mul_of_one_le_right (by positivity) hs'
           _ = _ := by ring
    have hh : ‖v^l-1‖*P < 1 := (lt_div_iff₀ hP).mp (by simpa only [one_div] using hnear)
    have hsmall : 4*(q:ℝ)*(s*s:ℕ)*‖ω-1‖ < 1 := by
      have hqω := mul_le_mul_of_nonneg_right (by exact_mod_cast hql' : (q:ℝ) ≤ l) (norm_nonneg (ω-1))
      have hqg := mul_le_mul (hqω.trans hω) hS2 (by positivity) (by positivity : 0 ≤ 2*‖v^l-1‖)
      dsimp only [P] at hh
      push_cast at hqg ⊢
      nlinarith only [hqg,hh,show 0 ≤ ‖v^l-1‖*(s:ℝ)^3 by positivity]
    refine ⟨q,hq,hql'.trans hlU,ξ,ω,hξ,hn,hw,hv',?_⟩
    have hb := chen_low_slow N z y A B s s q hcut hA hq ξ ω hξ hn hw hsmall
    have e (i : ℕ) : ω^(A+i)*(ξ^(A+i)*analyticPrefix s s (A+i) N z y -
          chenBankMean s s q N z y ξ*((Real.log ((A+i:ℕ):ℝ))⁻¹:ℝ)) =
        v^(A+i)*analyticPrefix s s (A+i) N z y -
          chenBankMean s s q N z y ξ*(ω^(A+i)*((Real.log ((A+i:ℕ):ℝ))⁻¹:ℝ)) := by
      rw [←hv',mul_pow]; ring
    simp only [e,Finset.sum_sub_distrib,←Finset.mul_sum] at hb
    have hq2 : (q:ℝ) ≤ (s:ℝ)^2 := by rw [sq]; exact_mod_cast hql'.trans hlU
    have ht := mul_le_mul_of_nonneg_right hm (show 0 ≤ 10*(q:ℝ) by positivity)
    have ht' := mul_le_mul_of_nonneg_left hq2 (show 0 ≤ 100*(s:ℝ)^4 by positivity)
    refine hb.trans ?_
    linarith only [ht,ht']
-- Below the roughness threshold the shifted Dirichlet coefficients are exactly Möbius.
private theorem chen_shift_small (N z y r : ℕ) (hr : 0 < r) (hrz : r ≤ z) :
    shiftDiv (chenDivisorInput N z y) r = (ArithmeticFunction.moebius r:ℝ) := by
  simp only [shiftDiv,ArithmeticFunction.mul_apply,ArithmeticFunction.intCoe_apply]
  rw [Nat.sum_divisorsAntidiagonal (fun i j => chenDivisorInput N z y i * (ArithmeticFunction.moebius j:ℝ))]
  rw [Finset.sum_eq_single 1]
  · simp [chenDivisorInput]
  · intro d hd hne
    have hd₁ := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hr
    have hdz := (Nat.le_of_dvd hr (Nat.mem_divisors.mp hd).1).trans hrz
    have hd₂ : 2 ≤ d := by omega
    have he : d-2+2=d := by omega
    have hf : ¬z < d.minFac := not_lt.mpr ((Nat.minFac_le hd₁).trans hdz)
    simp [chenDivisorInput,hne,hd₂,shiftedChenWeight,he,hf]
  · exact fun h => (h (Nat.one_mem_divisors.mpr hr.ne')).elim

-- At the principal frequency CRT compatibility determines the exact local density.
private theorem divisors_compatible (d r : ℕ) (hd : 0 < d) (hr : 0 < r) :
    (∃ i ∈ Finset.range (d.lcm r), d ∣ i ∧ r ∣ i+2) ↔ d.gcd r ∣ 2 := by
  constructor
  · rintro ⟨i,_,hi,hj⟩
    exact (Nat.dvd_add_right ((Nat.gcd_dvd_left d r).trans hi)).mp ((Nat.gcd_dvd_right d r).trans hj)
  · intro h
    have hd' := Nat.gcd_dvd_left d r
    have hr' := Nat.gcd_dvd_right d r
    have he : 0 ≡ (2*r-2) [MOD d.gcd r] := by
      apply Nat.ModEq.symm
      apply Nat.modEq_zero_iff_dvd.mpr
      exact Nat.dvd_sub (hr'.trans (dvd_mul_left r 2)) h
    obtain ⟨k,hkd,hkr⟩ := Nat.chineseRemainder' he
    let i := Nat.mod k (d.lcm r)
    have hi : i ≡ k [MOD d.lcm r] := Nat.mod_modEq _ _
    have hk : d ∣ i := Nat.modEq_zero_iff_dvd.mp ((hi.of_dvd (Nat.dvd_lcm_left d r)).trans hkd)
    have hj : i+2 ≡ 2*r [MOD r] := by
      have h₁ := ((hi.of_dvd (Nat.dvd_lcm_right d r)).trans hkr).add_right 2
      simpa only [Nat.sub_add_cancel (show 2 ≤ 2*r by omega)] using h₁
    refine ⟨i,Finset.mem_range.mpr (Nat.mod_lt _ (Nat.lcm_pos hd hr)),hk,?_⟩
    exact Nat.modEq_zero_iff_dvd.mp (hj.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left r 2)))

private theorem principal_cell (d r : ℕ) (hd : 0 < d) (hr : 0 < r) :
    cellMean d r 1 1 = if d.gcd r ∣ 2 then (((d.lcm r:ℕ):ℂ))⁻¹ else 0 := by
  let S := (Finset.range (d.lcm r)).filter (fun i => d ∣ i ∧ r ∣ i+2)
  have hc : S.card ≤ 1 := by simpa only [S,Nat.zero_add] using divisor_block_one 0 d r (d.lcm r) le_rfl
  have he : S.Nonempty ↔ d.gcd r ∣ 2 := by
    simpa only [S,Finset.filter_nonempty_iff] using divisors_compatible d r hd hr
  simp only [cellMean,one_dvd,↓reduceIte,divisorPhase,one_pow,Finset.sum_boole]
  change (S.card:ℂ)/(d.lcm r:ℕ) = _
  by_cases h : d.gcd r ∣ 2
  · have hs := Finset.card_pos.mpr (he.mpr h)
    simp [h,show S.card=1 by omega,one_div]
  · have hs := Finset.not_nonempty_iff_eq_empty.mp (fun hh => h (he.mp hh))
    simp [h,hs]

theorem chen_principal_coefficient (D R N z y : ℕ) (hR : R ≤ z) :
    chenBankMean D R 1 N z y 1 = ∑ d ∈ Finset.Icc 1 D, ∑ r ∈ Finset.Icc 1 R,
      (lambdaDiv D d:ℂ)*(ArithmeticFunction.moebius r:ℂ)*
      (if d.gcd r ∣ 2 then (((d.lcm r:ℕ):ℂ))⁻¹ else 0) := by
  unfold chenBankMean bankMean
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro r hr
  dsimp only
  rw [principal_cell d r (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hr).1,
    chen_shift_small N z y r (Finset.mem_Icc.mp hr).1 ((Finset.mem_Icc.mp hr).2.trans hR)]
  norm_cast

private noncomputable def arithPhase (x : ℝ) : ℂ := Complex.exp ((2*Real.pi*x:ℝ)*Complex.I)

private theorem arithPhase_add (x y : ℝ) : arithPhase (x+y)=arithPhase x*arithPhase y := by
  unfold arithPhase
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem arithPhase_norm (x : ℝ) : ‖arithPhase x‖=1 := by
  simp [arithPhase,Complex.norm_exp]

private theorem phase_filter (r m : ℕ) [NeZero r] :
    (∑ h : ZMod r, arithPhase ((h.val:ℝ)/r*m)) = if r ∣ m then (r:ℂ) else 0 := by
  have he (h : ZMod r) : arithPhase ((h.val:ℝ)/r*m) = ZMod.stdAddChar ((m:ZMod r)*h) := by
    have eq : ((m*h.val:ℕ):ZMod r)=(m:ZMod r)*h := by simp
    have hcast := ZMod.stdAddChar_coe (N := r) ((m*h.val:ℕ):ℤ)
    simp only [Int.cast_natCast] at hcast
    rw [←eq,hcast]
    unfold arithPhase
    congr 1
    push_cast
    ring
  simp_rw [he]
  by_cases hd : r ∣ m
  · have hm := (ZMod.natCast_eq_zero_iff m r).mpr hd
    simp [hm,hd,ZMod.card]
  · have hm : (m:ZMod r)≠0 := fun h => hd ((ZMod.natCast_eq_zero_iff m r).mp h)
    simp only [hd,↓reduceIte]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar r hm)

private noncomputable def lambdaFourierSum (N : ℕ) (θ : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc 0 N, (ArithmeticFunction.vonMangoldt n:ℂ)*arithPhase (θ*n)

-- A divisor of n+2 introduces r translates of the prime sum, with total coefficient norm one.
private theorem lambda_congruence_bound (N r : ℕ) (hr : 0<r) (θ M : ℝ)
    (hb : ∀ h : ZMod r, ‖lambdaFourierSum N (θ+(h.val:ℝ)/r)‖ ≤ M) :
    ‖∑ n ∈ Finset.Ioc 0 N, if r ∣ n+2 then
      (ArithmeticFunction.vonMangoldt n:ℂ)*arithPhase (θ*n) else 0‖ ≤ M := by
  let : NeZero r := ⟨hr.ne'⟩
  let S := ∑ n ∈ Finset.Ioc 0 N, if r ∣ n+2 then (ArithmeticFunction.vonMangoldt n:ℂ)*arithPhase (θ*n) else 0
  have he : (r:ℂ)*S = ∑ h : ZMod r, arithPhase ((h.val:ℝ)/r*2)*lambdaFourierSum N (θ+(h.val:ℝ)/r) := by
    dsimp only [S,lambdaFourierSum]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n _
    have hterm (h : ZMod r) : arithPhase ((h.val:ℝ)/r*2)*((ArithmeticFunction.vonMangoldt n:ℂ)*arithPhase ((θ+(h.val:ℝ)/r)*n)) =
        ((ArithmeticFunction.vonMangoldt n:ℂ)*arithPhase (θ*n))*arithPhase ((h.val:ℝ)/r*(n+2)) := by
      rw [add_mul,arithPhase_add, mul_add ((h.val:ℝ)/r),arithPhase_add]
      ring
    simp_rw [hterm]
    rw [←Finset.mul_sum]
    have hf := phase_filter r (n+2)
    push_cast at hf
    rw [hf]
    split <;> ring
  have ht := norm_sum_le (Finset.univ : Finset (ZMod r)) (fun h => arithPhase ((h.val:ℝ)/r*2)*lambdaFourierSum N (θ+(h.val:ℝ)/r))
  rw [←he,norm_mul,Complex.norm_natCast] at ht
  simp only [norm_mul,arithPhase_norm,one_mul] at ht
  have hv := Finset.sum_le_sum (s := (Finset.univ:Finset (ZMod r))) (fun h _ => hb h)
  simp only [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul] at hv
  exact le_of_mul_le_mul_left (ht.trans hv) (by exact_mod_cast hr : (0:ℝ)<r)

private theorem rat_shift_den (x : ℚ) (h r : ℕ) (hr : 0<r) :
    let y := x+(h:ℚ)/r
    y.den ≤ x.den*r ∧ x.den ≤ y.den*r := by
  let b := (h:ℚ)/r
  have hdvd : b.den ∣ r := by
    have hd := Rat.den_dvd (h:ℤ) (r:ℤ)
    rwa [Rat.divInt_eq_div,Int.cast_natCast,Int.cast_natCast,Int.natCast_dvd_natCast] at hd
  have hb : b.den ≤ r := Nat.le_of_dvd hr hdvd
  refine ⟨(Nat.le_of_dvd (Nat.mul_pos x.den_pos b.den_pos) (Rat.add_den_dvd x b)).trans (Nat.mul_le_mul_left _ hb),?_⟩
  have hs := Rat.sub_den_dvd (x+b) b
  rw [add_sub_cancel_right] at hs
  exact (Nat.le_of_dvd (Nat.mul_pos (x+b).den_pos b.den_pos) hs).trans (Nat.mul_le_mul_left _ hb)

private noncomputable def fullLambdaBudget (N P U : ℕ) : ℝ :=
  16200*(Real.log N)^4*((N:ℝ)/Real.sqrt P+(N:ℝ)^(4/5:ℝ)+Real.sqrt ((N:ℝ)*U))

private theorem fullLambdaBudget_nonneg (N P U : ℕ) : 0 ≤ fullLambdaBudget N P U := by
  unfold fullLambdaBudget
  positivity

-- Perturbing a rational by h/r preserves a whole range of Vaughan denominators.
private theorem shifted_vaughan_bound (N R P U r h : ℕ) (x : ℚ) (θ : ℝ)
    (hr : 0<r) (hrR : r≤R) (hP : 0<P) (hlo : P*R ≤ x.den) (hhi : x.den*R≤U)
    (hU : U ≤ N) (hθ : |θ-(x:ℝ)| ≤ 1/(U:ℝ)^2)
    (hpow : 2 ≤ (N:ℝ)^(2/5:ℝ)) (hlog : 1≤Real.log N) :
    ‖lambdaFourierSum N (θ+(h:ℝ)/r)‖ ≤ fullLambdaBudget N P U := by
  let b := x+(h:ℚ)/r
  obtain ⟨hl,hu⟩ := rat_shift_den x h r hr
  change b.den ≤ x.den*r at hl
  change x.den ≤ b.den*r at hu
  have hsmall : P ≤ b.den := by
    exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left P hrR).trans (hlo.trans hu)) hr
  have hbig : b.den ≤ U := hl.trans ((Nat.mul_le_mul_left _ hrR).trans hhi)
  have hden : (0:ℝ)<b.den := by exact_mod_cast b.den_pos
  have happrox : |θ+(h:ℝ)/r-(b.num:ℝ)/b.den| ≤ 1/(b.den:ℝ)^2 := by
    rw [←Rat.cast_def (K := ℝ) b]
    have he : (b:ℝ)=(x:ℝ)+(h:ℝ)/r := by simp [b]
    rw [he,add_sub_add_right_eq_sub]
    exact hθ.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hden.le (by exact_mod_cast hbig) 2))
  have hv := OAI.Problem337.Vaughan.vonMangoldt_sum_log_bound (θ+(h:ℝ)/r) b.num b.den
    b.den_pos b.isCoprime_num_den happrox N (hbig.trans hU) hpow hlog
  change ‖lambdaFourierSum N (θ+(h:ℝ)/r)‖ ≤ _ at hv
  apply hv.trans
  unfold fullLambdaBudget OAI.Problem337.Vaughan.approximationEnvelope
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add
  · apply add_le_add_left
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.sqrt_pos.mpr (by exact_mod_cast hP))
      (Real.sqrt_le_sqrt (by exact_mod_cast hsmall))
  · apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hbig) (Nat.cast_nonneg N)

-- Only the translated divisor coefficient is truncated. The prime sum is complete.
private theorem vaughan_shifted_divisors (N R P U : ℕ) (x : ℚ) (θ : ℝ) (a : ℕ → ℂ)
    (hP : 0<P) (hlo : P*R≤x.den) (hhi : x.den*R≤U) (hU : U≤N)
    (hθ : |θ-(x:ℝ)|≤1/(U:ℝ)^2) (hpow : 2≤(N:ℝ)^(2/5:ℝ)) (hlog : 1≤Real.log N) :
    ‖∑ n ∈ Finset.Ioc 0 N, (ArithmeticFunction.vonMangoldt n:ℂ)*arithPhase (θ*n)*
      divisorPrefix R a (n+2)‖ ≤ (∑ r ∈ Finset.Icc 1 R, ‖a r‖)*fullLambdaBudget N P U := by
  let g (n : ℕ) := (ArithmeticFunction.vonMangoldt n:ℂ)*arithPhase (θ*n)
  have he : (∑ n ∈ Finset.Ioc 0 N, g n*divisorPrefix R a (n+2)) =
      ∑ r ∈ Finset.Icc 1 R, a r*∑ n ∈ Finset.Ioc 0 N, if r ∣ n+2 then g n else 0 := by
    simp only [divisorPrefix,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro n _
    split <;> ring
  change ‖∑ n ∈ Finset.Ioc 0 N, g n*divisorPrefix R a (n+2)‖ ≤ _
  rw [he,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro r hr
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  obtain ⟨hr₀,hrR⟩ := Finset.mem_Icc.mp hr
  apply lambda_congruence_bound N r hr₀
  intro h
  exact shifted_vaughan_bound N R P U r h.val x θ hr₀ hrR hP hlo hhi hU hθ hpow hlog

private theorem harmonic_real_nonneg (R : ℕ) : (0:ℝ) ≤ harmonic R := by
  exact_mod_cast (show (0:ℚ) ≤ harmonic R by
    rw [harmonic_eq_sum_Icc]
    exact Finset.sum_nonneg (fun _ _ => by positivity))

private theorem fullLambdaBudget_scale (N U t : ℕ) (ht : 0<t) (ht5 : t^5≤N) (hU : U*t^2≤N) :
    fullLambdaBudget N (t^2) U * (t:ℝ) ≤ 48600*(Real.log N)^4*N := by
  have ht₀ : (0:ℝ)<t := by exact_mod_cast ht
  have hN : (0:ℝ)≤N := Nat.cast_nonneg _
  have ht5' : (t:ℝ)^5 ≤ N := by exact_mod_cast ht5
  have hroot := Real.rpow_le_rpow (pow_nonneg ht₀.le 5) ht5' (by norm_num : (0:ℝ)≤1/5)
  rw [←Real.rpow_natCast,←Real.rpow_mul ht₀.le] at hroot
  norm_num at hroot
  have hmiddle : (N:ℝ)^(4/5:ℝ)*t ≤ N := by
    calc
      _ ≤ (N:ℝ)^(4/5:ℝ)*(N:ℝ)^(1/5:ℝ) := mul_le_mul_of_nonneg_left hroot (by positivity)
      _ = N := by
        have hp : (0:ℝ)<N := lt_of_lt_of_le (by positivity : (0:ℝ)<(t:ℝ)^5) ht5'
        rw [←Real.rpow_add hp]; norm_num
  have hu' : (U:ℝ)*(t:ℝ)^2 ≤ N := by exact_mod_cast hU
  have hsqrt : Real.sqrt ((N:ℝ)*U)*(t:ℝ) ≤ N := by
    rw [←Real.sqrt_sq ht₀.le,←Real.sqrt_mul (mul_nonneg hN (Nat.cast_nonneg U))]
    apply (Real.sqrt_le_left hN).mpr
    calc
      _ = (N:ℝ)*(U*(t:ℝ)^2) := by ring
      _ ≤ (N:ℝ)*N := mul_le_mul_of_nonneg_left hu' hN
      _ = _ := by ring
  have hfirst : (N:ℝ)/Real.sqrt (((t^2:ℕ):ℝ))*(t:ℝ) = N := by
    rw [Nat.cast_pow,Real.sqrt_sq ht₀.le,div_mul_cancel₀ _ ht₀.ne']
  have hs : ((N:ℝ)/Real.sqrt (((t^2:ℕ):ℝ)) + (N:ℝ)^(4/5:ℝ) + Real.sqrt ((N:ℝ)*U))*t ≤ 3*N := by
    rw [add_mul,add_mul,hfirst]
    linarith only [hmiddle,hsqrt]
  unfold fullLambdaBudget
  linarith only [mul_le_mul_of_nonneg_left hs (show 0≤16200*(Real.log N)^4 by positivity)]

theorem chen_full_prime_low_shift (L N z y R U t : ℕ) (x : ℚ) (θ : ℝ)
    (ht : 0<t) (ht5 : t^5≤L) (hU : U*t^2≤L) (hlo : t^2*R≤x.den) (hhi : x.den*R≤U)
    (hθ : |θ-(x:ℝ)|≤1/(U:ℝ)^2) (hpow : 2≤(L:ℝ)^(2/5:ℝ)) (hlog : 1≤Real.log L)
    (hcut : N < (z+1)^11) :
    ‖∑ n ∈ Finset.Ioc 0 L, (ArithmeticFunction.vonMangoldt n:ℂ)*arithPhase (θ*n)*
      divisorPrefix R (fun r => (shiftDiv (chenDivisorInput N z y) r:ℂ)) (n+2)‖*(t:ℝ) ≤
      243000*(R:ℝ)*(harmonic R:ℝ)*(Real.log L)^4*L := by
  let g := chenDivisorInput N z y
  have hg (m : ℕ) : |g m| ≤ 5 := by
    dsimp [g,chenDivisorInput]; split
    · norm_num
    · split
      · exact shiftedChenWeight_abs_le hcut _
      · norm_num
  have hS := Finset.sum_le_sum (s := Finset.Icc 1 R) (fun r _ => norm_shiftDiv g 5 hg r)
  rw [←Finset.sum_mul] at hS
  have hsum := hS.trans (mul_le_mul_of_nonneg_right (divisor_count_sum R) (by norm_num))
  have ht2 : 0<t^2 := pow_pos ht _
  have hU' : U ≤ L := (Nat.le_mul_of_pos_right U ht2).trans hU
  have hf := vaughan_shifted_divisors L R (t^2) U x θ (fun r => (shiftDiv g r:ℂ)) ht2 hlo hhi hU' hθ hpow hlog
  simp only [Complex.norm_real,Real.norm_eq_abs] at hf
  have h := mul_le_mul_of_nonneg_right (hf.trans (mul_le_mul_of_nonneg_right hsum (fullLambdaBudget_nonneg ..))) (Nat.cast_nonneg t (α:=ℝ))
  have hscale := fullLambdaBudget_scale L U t ht ht5 hU
  have hR : 0≤(R:ℝ)*(harmonic R:ℝ)*5 := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (harmonic_real_nonneg R)) (by norm_num)
  linarith only [h,mul_le_mul_of_nonneg_left hscale hR]

-- Passing to a translated interval uses bounds at its two endpoints.
private theorem sum_after (A k : ℕ) (f : ℕ → ℂ) :
    (∑ i ∈ Finset.range k, f (A+i+1)) =
      (∑ n ∈ Finset.Ioc 0 (A+k), f n) - ∑ n ∈ Finset.Ioc 0 A, f n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,ih]
    change _ = (∑ n ∈ Finset.Ioc 0 ((A+k)+1), f n) - _
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le (A+k)) f]
    ring

theorem chen_full_prime_low_shift_box (A B N z y R U t : ℕ) (x : ℚ) (θ : ℝ)
    (ht : 0<t) (ht5 : t^5≤A) (hU : U*t^2≤A) (hlo : t^2*R≤x.den) (hhi : x.den*R≤U)
    (hθ : |θ-(x:ℝ)|≤1/(U:ℝ)^2) (hpow : 2≤(A:ℝ)^(2/5:ℝ)) (hlog : 1≤Real.log A)
    (hcut : N < (z+1)^11) :
    ‖∑ i ∈ Finset.range B, arithPhase (θ*((A+i+1:ℕ):ℝ))*(normalizedLambda (A+i+1):ℂ)*
      divisorPrefix R (fun r => (shiftDiv (chenDivisorInput N z y) r:ℂ)) (A+i+1+2)‖*(t:ℝ) ≤
      (Real.log ((A+1:ℕ):ℝ))⁻¹*(486000*(R:ℝ)*(harmonic R:ℝ)*(Real.log ((A+B:ℕ):ℝ))^4*((A+B:ℕ):ℝ)) := by
  let a := fun r => (shiftDiv (chenDivisorInput N z y) r:ℂ)
  let F (n : ℕ) := (ArithmeticFunction.vonMangoldt n:ℂ)*arithPhase (θ*n)*divisorPrefix R a (n+2)
  let v (i : ℕ) := (Real.log ((A+i+1:ℕ):ℝ))⁻¹
  let M := 243000*(R:ℝ)*(harmonic R:ℝ)*(Real.log ((A+B:ℕ):ℝ))^4*((A+B:ℕ):ℝ)
  have hA : 0<A := (pow_pos ht 5).trans_le ht5
  have hb (L : ℕ) (h₁ : A≤L) (h₂ : L≤A+B) : ‖∑ n ∈ Finset.Ioc 0 L, F n‖*(t:ℝ) ≤ M := by
    have h₁' : (A:ℝ) ≤ L := by exact_mod_cast h₁
    have h₂' : (L:ℝ) ≤ ((A+B:ℕ):ℝ) := by exact_mod_cast h₂
    have hLA : 0 < (L:ℝ) := by exact_mod_cast hA.trans_le h₁
    have hmono := Real.log_le_log (by exact_mod_cast hA) h₁'
    have hbound := chen_full_prime_low_shift L N z y R U t x θ ht (ht5.trans h₁) (hU.trans h₁) hlo hhi hθ
      (hpow.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) h₁' (by norm_num))) (hlog.trans hmono) hcut
    apply hbound.trans
    dsimp only [M]
    have hh := harmonic_real_nonneg R
    have hℓ := pow_le_pow_left₀ (by linarith only [hmono,hlog] : 0≤Real.log (L:ℝ)) (Real.log_le_log hLA h₂') 4
    exact mul_le_mul (mul_le_mul_of_nonneg_left hℓ (by positivity)) h₂' (Nat.cast_nonneg _) (by positivity)
  have ht₀ : (0:ℝ)<t := by exact_mod_cast ht
  have hpre (k : ℕ) (hk : k≤B) : ‖∑ i ∈ Finset.range k, F (A+i+1)‖ ≤ (2*M)/(t:ℝ) := by
    rw [sum_after,le_div_iff₀ ht₀]
    have hu := mul_le_mul_of_nonneg_right (norm_sub_le (∑ n ∈ Finset.Ioc 0 (A+k),F n) (∑ n ∈ Finset.Ioc 0 A,F n)) ht₀.le
    linarith only [hu,hb (A+k) (by omega) (by omega),hb A le_rfl (by omega)]
  have hl (i : ℕ) : 0 < Real.log ((A+i+1:ℕ):ℝ) := Real.log_pos (by exact_mod_cast (show 1<A+i+1 by omega))
  have ha := abel_prefix (fun i => F (A+i+1)) v _ B hpre (fun i => inv_nonneg.mpr (hl i).le)
    (fun i => inv_anti₀ (hl i) (Real.log_le_log (by positivity) (by exact_mod_cast (show A+i+1≤A+(i+1)+1 by omega))))
  have he (i : ℕ) : arithPhase (θ*((A+i+1:ℕ):ℝ))*(normalizedLambda (A+i+1):ℂ)*divisorPrefix R a (A+i+1+2) =
      (v i:ℂ)*F (A+i+1) := by
    dsimp only [normalizedLambda,v,F]
    push_cast
    ring
  change ‖∑ i ∈ Finset.range B, arithPhase (θ*((A+i+1:ℕ):ℝ))*(normalizedLambda (A+i+1):ℂ)*divisorPrefix R a (A+i+1+2)‖*_ ≤ _
  simp_rw [he]
  have hm := mul_le_mul_of_nonneg_right ha ht₀.le
  rw [mul_assoc,div_mul_cancel₀ _ ht₀.ne'] at hm
  simpa only [v,Nat.add_zero] using hm.trans_eq (by dsimp only [v,M]; ring)

private def bandAtom (y : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun m => if m.Prime ∧ m<y then 1 else 0,by simp [Nat.not_prime_zero]⟩

private def switchedTriple (y : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun m => (triplePenalty y m.primeFactorsList:ℝ),by simp [triplePenalty]⟩

private theorem bandAtom_sum (y m : ℕ) :
    (bandAtom y*(ArithmeticFunction.zeta:ArithmeticFunction ℝ)) m = (smallPrimeCount y m:ℝ) := by
  rw [ArithmeticFunction.coe_mul_zeta_apply]
  change (∑ d ∈ m.divisors, if d.Prime ∧ d<y then (1:ℝ) else 0) = _
  rw [Finset.sum_boole]
  unfold smallPrimeCount
  congr 1
  apply congrArg Finset.card
  ext d
  simp only [Finset.mem_filter,Nat.mem_divisors,Nat.mem_primeFactors]
  tauto

private theorem shiftDiv_sum_mul (g : ArithmeticFunction ℝ) (r : ℕ) :
    shiftDiv g r = ∑ k ∈ r.divisors, g k*(ArithmeticFunction.moebius (r/k):ℝ) := by
  simp only [shiftDiv,ArithmeticFunction.mul_apply,ArithmeticFunction.intCoe_apply]
  exact Nat.sum_divisorsAntidiagonal (fun i j => g i*(ArithmeticFunction.moebius j:ℝ))

-- At a rough modulus the entire large-divisor coefficient splits into one prime
-- and the Möbius transform of the switched three-factor term.
theorem chen_rough_coefficient (N z y r : ℕ) (hr : 2≤r) (hN : r≤N) (hz : z<r.minFac) :
    2*shiftDiv (chenDivisorInput N z y) r = -(bandAtom y r)-shiftDiv (switchedTriple y) r := by
  let Z := (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
  let A := bandAtom y
  let T := switchedTriple y
  let g := chenDivisorInput N z y
  have hpoint (d : ℕ) (hd : d ∈ r.divisors) :
      2*g d = 2*Z d - (A*Z) d - T d := by
    have hdv := (Nat.mem_divisors.mp hd).1
    have hdp : 0<d := Nat.pos_of_dvd_of_pos hdv (by omega)
    have hdN := (Nat.le_of_dvd (by omega) hdv).trans hN
    change 2*chenDivisorInput N z y d = 2*Z d - (bandAtom y*(_ : ArithmeticFunction ℝ)) d - switchedTriple y d
    rw [bandAtom_sum]
    have hZ : Z d=1 := by simp [Z,ArithmeticFunction.zeta_apply,hdp.ne']
    rw [hZ]
    by_cases he : d=1
    · subst d
      simp [chenDivisorInput,smallPrimeCount,switchedTriple,triplePenalty]
    · have hd₂ : 2≤d := by omega
      have hdist := hz.trans_le (Nat.minFac_le_of_dvd (Nat.minFac_prime he).two_le ((Nat.minFac_dvd d).trans hdv))
      have hback : d-2+2=d := by omega
      simp [chenDivisorInput,he,hd₂,shiftedChenWeight,hback,hdN,hdist,switchedTriple]
      ring
  have hZ : shiftDiv Z r=0 := by
    change ((ArithmeticFunction.zeta:ArithmeticFunction ℝ)*(ArithmeticFunction.moebius:ArithmeticFunction ℝ)) r=0
    rw [ArithmeticFunction.coe_zeta_mul_coe_moebius,ArithmeticFunction.one_apply_ne (by omega)]
  have hAZ : shiftDiv (A*Z) r = A r := by
    simp [shiftDiv,Z,mul_assoc,ArithmeticFunction.coe_zeta_mul_coe_moebius]
  have hs := Finset.sum_congr rfl (fun d hd => congrArg (fun v : ℝ => v*(ArithmeticFunction.moebius (r/d):ℝ)) (hpoint d hd))
  simp only [sub_mul,Finset.sum_sub_distrib,mul_assoc,←Finset.mul_sum] at hs
  rw [←shiftDiv_sum_mul,←shiftDiv_sum_mul,←shiftDiv_sum_mul,←shiftDiv_sum_mul,hZ,hAZ] at hs
  change 2*shiftDiv g r = -A r-shiftDiv T r
  linarith only [hs]

private theorem triplePenalty_of_length_le_two (y : ℕ) (l : List ℕ) (hl : l.length ≤ 2) : triplePenalty y l=0 := by
  cases l with
  | nil => rfl
  | cons a l =>
    cases l with
    | nil => rfl
    | cons b l =>
      cases l with
      | nil => rfl
      | cons c l => simp at hl

-- In particular rough semiprime moduli, including prime squares, have zero coefficient.
theorem chen_rough_semiprime_coefficient (N z y r : ℕ) (hr : 2≤r) (hN : r≤N) (hz : z<r.minFac)
    (hlen : r.primeFactorsList.length ≤ 2) :
    2*shiftDiv (chenDivisorInput N z y) r = if r.Prime ∧ r<y then -1 else 0 := by
  have ht : shiftDiv (switchedTriple y) r=0 := by
    rw [shiftDiv_sum_mul]
    apply Finset.sum_eq_zero
    intro d hd
    have sub := Nat.primeFactorsList_sublist_of_dvd (Nat.mem_divisors.mp hd).1 (Nat.mem_divisors.mp hd).2
    change (triplePenalty y d.primeFactorsList:ℝ)*_ = 0
    rw [triplePenalty_of_length_le_two y _ (sub.length_le.trans hlen)]
    norm_num
  rw [chen_rough_coefficient N z y r hr hN hz,ht]
  by_cases h : r.Prime ∧ r<y <;> simp [bandAtom,h]

-- All small prime powers in a modulus factor out through the actual Möbius coefficient.
theorem chen_shift_smooth_factor (N z y s t : ℕ) (hs : 0<s) (ht : 0<t) (hc : s.Coprime t)
    (hsmall : ∀ p ∈ s.primeFactors, p≤z) :
    shiftDiv (chenDivisorInput N z y) (s*t) =
        (ArithmeticFunction.moebius s:ℝ)*shiftDiv (chenDivisorInput N z y) t := by
  let g := chenDivisorInput N z y
  have hst := Nat.mul_pos hs ht
  have hsub : t.divisors ⊆ (s*t).divisors := by
    intro d hd
    exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hd).1.trans (dvd_mul_left t s),hst.ne'⟩
  have hzero (d : ℕ) (hd : d ∈ (s*t).divisors) (hne : d ∉ t.divisors) : g d=0 := by
    have hdv := (Nat.mem_divisors.mp hd).1
    have hnd : ¬d ∣ t := fun h => hne (Nat.mem_divisors.mpr ⟨h,ht.ne'⟩)
    have hnc : ¬d.Coprime s := fun h => hnd (h.dvd_of_dvd_mul_left hdv)
    obtain ⟨p,hp,hpd,hps⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hdz := (Nat.minFac_le_of_dvd hp.two_le hpd).trans (hsmall p (Nat.mem_primeFactors.mpr ⟨hp,hps,hs.ne'⟩))
    have hpD := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hdv hst) hpd
    have htwo : 2≤d := hp.two_le.trans hpD
    have hback : d-2+2=d := by omega
    simp [g,chenDivisorInput,show d≠1 by omega,htwo,shiftedChenWeight,hback,not_lt.mpr hdz]
  rw [shiftDiv_sum_mul,shiftDiv_sum_mul,Finset.mul_sum]
  change (∑ d ∈ (s*t).divisors, g d*(ArithmeticFunction.moebius (s*t/d):ℝ)) = _
  rw [←Finset.sum_subset hsub (fun d hd hn => by rw [hzero d hd hn,zero_mul])]
  apply Finset.sum_congr rfl
  intro d hd
  have hdv := (Nat.mem_divisors.mp hd).1
  have hc' := hc.coprime_dvd_right (Nat.div_dvd_of_dvd hdv)
  rw [Nat.mul_div_assoc s hdv,ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc',Int.cast_mul]
  ring

private theorem triplePenalty_ne_zero_length (y : ℕ) (l : List ℕ) (h : triplePenalty y l≠0) : l.length=3 := by
  cases l with
  | nil => simp [triplePenalty] at h
  | cons a l =>
    cases l with
    | nil => simp [triplePenalty] at h
    | cons b l =>
      cases l with
      | nil => simp [triplePenalty] at h
      | cons c l =>
        cases l with
        | nil => rfl
        | cons d l => simp [triplePenalty] at h

private theorem switched_transform_bound (y r : ℕ) (hr : 0<r) :
    |shiftDiv (switchedTriple y) r| ≤ 2*(r.primeFactorsList.length.choose 3:ℕ) := by
  let D := r.divisors.filter (fun d => d.primeFactorsList.length=3)
  have hcard : D.card ≤ r.primeFactorsList.length.choose 3 := by
    let S := List.sublistsLen 3 r.primeFactorsList
    have hsub : D ⊆ (S.map List.prod).toFinset := by
      intro d hd
      obtain ⟨hdiv,h₃⟩ := Finset.mem_filter.mp hd
      have hd' := (Nat.mem_divisors.mp hdiv).1
      refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨d.primeFactorsList,List.mem_sublistsLen.mpr
        ⟨Nat.primeFactorsList_sublist_of_dvd hd' hr.ne',h₃⟩,Nat.prod_primeFactorsList (Nat.pos_of_dvd_of_pos hd' hr).ne'⟩)
    exact (Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans_eq (by simp [S,List.length_sublistsLen]))
  have hs : (∑ d ∈ r.divisors, (switchedTriple y d)*(ArithmeticFunction.moebius (r/d):ℝ)) =
      ∑ d ∈ D, (switchedTriple y d)*(ArithmeticFunction.moebius (r/d):ℝ) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro d hd hnot
    have h₃ : ¬d.primeFactorsList.length=3 := fun h => hnot (Finset.mem_filter.mpr ⟨hd,h⟩)
    have hz : triplePenalty y d.primeFactorsList=0 := by
      by_contra h
      exact h₃ (triplePenalty_ne_zero_length y _ h)
    simp [switchedTriple,hz]
  rw [shiftDiv_sum_mul,hs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have ht (d : ℕ) (_ : d ∈ D) : |switchedTriple y d*(ArithmeticFunction.moebius (r/d):ℝ)| ≤ 2 := by
    have hh : |(ArithmeticFunction.moebius (r/d):ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=r/d)
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) hh).trans ?_
    change |(triplePenalty y d.primeFactorsList:ℝ)| ≤ 2
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast triplePenalty_le_two y d.primeFactorsList
  have hk := Finset.sum_le_sum ht
  simp only [Finset.sum_const,nsmul_eq_mul] at hk
  have hc : (D.card:ℝ) ≤ (r.primeFactorsList.length.choose 3:ℕ) := by exact_mod_cast hcard
  linarith only [hk,hc]

private theorem rough_length_cap (r z : ℕ) (hr : 0<r) (hz : z<r.minFac) (hc : r<(z+1)^11) :
    r.primeFactorsList.length ≤ 10 := by
  have hprod : (z+1)^r.primeFactorsList.length ≤ r.primeFactorsList.prod := by
    apply List.pow_length_le_prod
    intro q hq
    exact hz.trans_le (Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hq).two_le (Nat.dvd_of_mem_primeFactorsList hq))
  rw [Nat.prod_primeFactorsList hr.ne'] at hprod
  by_contra! h
  exact (Nat.not_lt_of_ge ((Nat.pow_le_pow_right (by omega : 0<z+1) (by omega : 11≤r.primeFactorsList.length)).trans hprod)) hc

private theorem split_prime_list (l : List ℕ) (z : ℕ) (hl : ∀ p ∈ l, p.Prime) :
    ∃ s t : ℕ, l.prod=s*t ∧ 0<s ∧ 0<t ∧
      (∀ p : ℕ, p.Prime → p ∣ s → p≤z) ∧ (∀ p : ℕ, p.Prime → p ∣ t → z<p) := by
  induction l with
  | nil => exact ⟨1,1,by simp,by decide,by decide,fun p hp hd => (hp.not_dvd_one hd).elim,fun p hp hd => (hp.not_dvd_one hd).elim⟩
  | cons a l ih =>
    have ha := hl a (by simp)
    obtain ⟨s,t,he,hs,ht,h₁,h₂⟩ := ih (fun p hp => hl p (List.mem_cons_of_mem _ hp))
    by_cases hz : a≤z
    · refine ⟨a*s,t,by simp only [List.prod_cons,he,mul_assoc],Nat.mul_pos ha.pos hs,ht,?_,h₂⟩
      intro p hp hd
      rcases hp.dvd_mul.mp hd with h|h
      · exact ((Nat.prime_dvd_prime_iff_eq hp ha).mp h).le.trans hz
      · exact h₁ p hp h
    · refine ⟨s,a*t,by simp only [List.prod_cons,he]; ring,hs,Nat.mul_pos ha.pos ht,h₁,?_⟩
      intro p hp hd
      rcases hp.dvd_mul.mp hd with h|h
      · rw [(Nat.prime_dvd_prime_iff_eq hp ha).mp h]; omega
      · exact h₂ p hp h

-- The coefficient bound is independent of the total divisor count of the modulus.
theorem chen_coefficient_bounded (N z y r : ℕ) (hr : 0<r) (hrN : r≤N) (hcut : N<(z+1)^11) :
    |shiftDiv (chenDivisorInput N z y) r| ≤ 121 := by
  obtain ⟨s,t,he,hs,ht,h₁,h₂⟩ := split_prime_list r.primeFactorsList z (fun _ hp => Nat.prime_of_mem_primeFactorsList hp)
  rw [Nat.prod_primeFactorsList hr.ne'] at he
  have hc : s.Coprime t := by
    by_contra hn
    obtain ⟨p,hp,hs',ht'⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    exact (h₂ p hp ht').not_ge (h₁ p hp hs')
  have hs' (p : ℕ) (hp : p ∈ s.primeFactors) := h₁ p (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hp).2.1
  rw [he,chen_shift_smooth_factor N z y s t hs ht hc hs',abs_mul]
  have hm : |(ArithmeticFunction.moebius s:ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=s)
  refine (mul_le_of_le_one_left (abs_nonneg _) hm).trans ?_
  by_cases ht₁ : t=1
  · rw [ht₁,shiftDiv_sum_mul]
    norm_num [chenDivisorInput]
  have ht₂ : 2≤t := by omega
  have hz := h₂ t.minFac (Nat.minFac_prime ht₁) (Nat.minFac_dvd t)
  have htR : t≤r := by rw [he]; exact Nat.le_of_dvd (Nat.mul_pos hs ht) (dvd_mul_left t s)
  have htN := htR.trans hrN
  have hlen := rough_length_cap t z ht hz (htN.trans_lt hcut)
  have hchoose : t.primeFactorsList.length.choose 3 ≤ 120 :=
    (Nat.choose_le_choose 3 hlen).trans_eq (by decide)
  have htri := switched_transform_bound y t ht
  have hb : |bandAtom y t| ≤ 1 := by
    change |(if t.Prime ∧ t<y then (1:ℝ) else 0)| ≤ 1
    split <;> norm_num
  have hh := congrArg abs (chen_rough_coefficient N z y t ht₂ htN hz)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
  have hsum := abs_sub (-bandAtom y t) (shiftDiv (switchedTriple y) t)
  rw [abs_neg] at hsum
  have hC : (t.primeFactorsList.length.choose 3:ℝ) ≤ 120 := by exact_mod_cast hchoose
  linarith only [hh,hsum,hb,htri,hC]

-- A band of shifted moduli costs its width, even when some of its moduli have many divisors.
theorem chen_shifted_divisor_band (L N z y D R U t : ℕ) (x : ℚ) (θ : ℝ)
    (ht : 0<t) (ht5 : t^5≤L) (hU : U*t^2≤L) (hlo : t^2*R≤x.den) (hhi : x.den*R≤U)
    (hθ : |θ-(x:ℝ)|≤1/(U:ℝ)^2) (hpow : 2≤(L:ℝ)^(2/5:ℝ)) (hlog : 1≤Real.log L)
    (hRN : R≤N) (hcut : N < (z+1)^11) :
    let a (r : ℕ) : ℂ := if D<r then (shiftDiv (chenDivisorInput N z y) r:ℂ) else 0
    ‖∑ m ∈ Finset.Ioc 0 L, (ArithmeticFunction.vonMangoldt m:ℂ)*arithPhase (θ*m)*
      divisorPrefix R a (m+2)‖*(t:ℝ) ≤ 5880600*((R-D:ℕ):ℝ)*(Real.log L)^4*L := by
  intro a
  have hR : (∑ r ∈ Finset.Icc 1 R, ‖a r‖) ≤ ((R-D:ℕ):ℝ)*121 := by
    have hf (r : ℕ) (hr : r ∈ Finset.Icc 1 R) : ‖a r‖ ≤ if D<r then (121:ℝ) else 0 := by
      by_cases hd : D<r
      · simpa only [a,hd,↓reduceIte,Complex.norm_real,Real.norm_eq_abs] using
          chen_coefficient_bounded N z y r (Finset.mem_Icc.mp hr).1 ((Finset.mem_Icc.mp hr).2.trans hRN) hcut
      · simp [a,hd]
    refine (Finset.sum_le_sum hf).trans_eq ?_
    rw [←Finset.sum_filter]
    have he : (Finset.Icc 1 R).filter (fun r => D<r) = Finset.Ioc D R := by
      ext r; simp only [Finset.mem_filter,Finset.mem_Icc,Finset.mem_Ioc]; omega
    rw [he,Finset.sum_const,Nat.card_Ioc,nsmul_eq_mul]
  have ht2 : 0<t^2 := pow_pos ht _
  have hU' := (Nat.le_mul_of_pos_right U ht2).trans hU
  have hf := vaughan_shifted_divisors L R (t^2) U x θ a ht2 hlo hhi hU' hθ hpow hlog
  have h := mul_le_mul_of_nonneg_right (hf.trans (mul_le_mul_of_nonneg_right hR (fullLambdaBudget_nonneg ..))) (Nat.cast_nonneg t (α:=ℝ))
  have hs := fullLambdaBudget_scale L U t ht ht5 hU
  linarith only [h,mul_le_mul_of_nonneg_left hs (show (0:ℝ)≤((R-D:ℕ):ℝ)*121 by positivity)]

section
open OAI.Problem337

private noncomputable def rowCap (B : ℕ) (θ : ℝ) (l : ℕ) : ℝ :=
  RationalPhaseSpacing.truncatedInv ((B:ℝ)/l) (RationalPhaseSpacing.intDistance (θ*l)) + 1

private theorem rowCap_nonneg (B : ℕ) (θ : ℝ) (l : ℕ) : 0 ≤ rowCap B θ l := by
  exact add_nonneg (RationalPhaseSpacing.truncatedInv_nonneg (by positivity) (RationalPhaseSpacing.intDistance_nonneg _)) zero_le_one

private theorem effective_cell (A B d r : ℕ) (hd : 0<d) (hr : 0<r) (θ : ℝ) :
    ‖∑ i ∈ Finset.range B, divisorPhase d r (RealPhase.phase θ) (A+i)‖ ≤
      if d.gcd r ∣ 2 then rowCap B θ (d.lcm r) else 0 := by
  by_cases hc : d.gcd r ∣ 2
  · simp only [hc,↓reduceIte]
    apply (divisor_pair_fourier A B d r hd hr _ (RealPhase.norm_phase θ)).trans
    apply add_le_add_left
    let l := d.lcm r
    have he (j : ℕ) : ((RealPhase.phase θ)^l)^j = RealPhase.phase ((j:ℝ)*(θ*l)) := by
      rw [←RealPhase.phase_nat_mul,←RealPhase.phase_nat_mul]
      congr 1
      ring
    change ‖∑ j ∈ Finset.range (B/l), ((RealPhase.phase θ)^l)^j‖ ≤ RationalPhaseSpacing.truncatedInv ((B:ℝ)/l) (RationalPhaseSpacing.intDistance (θ*l))
    simp_rw [he]
    exact (RealPhase.norm_sum_phase_le_envelope _ _).trans
      (RealTypeI.geometric_envelope_le_truncated_real _ _ _ Nat.cast_div_le)
  · have hnone (i : ℕ) : ¬(d ∣ A+i ∧ r ∣ A+i+2) := by
      rintro ⟨h₁,h₂⟩
      exact hc ((Nat.dvd_add_right ((Nat.gcd_dvd_left d r).trans h₁)).mp ((Nat.gcd_dvd_right d r).trans h₂))
    simp [divisorPhase,hnone,hc]

-- For each fixed d, at most two compatible r lead to the same lcm, since their gcd divides two.
private theorem sum_compatible_rows (d R M : ℕ) (hd : 0<d) (hM : d*R≤M)
    (C : ℕ → ℝ) (hC : ∀ l, 0≤C l) :
    (∑ r ∈ Finset.Icc 1 R, if d.gcd r ∣ 2 then C (d.lcm r) else 0) ≤
      2*∑ l ∈ Finset.Ioc 0 M, C l := by
  classical
  let S := (Finset.Icc 1 R).filter (fun r => d.gcd r ∣ 2)
  let f (r : ℕ) := (d.gcd r,d.lcm r)
  have hi : Set.InjOn f (S:Set ℕ) := by
    intro i _ j _ h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change d.gcd i=d.gcd j at h₁
    change d.lcm i=d.lcm j at h₂
    exact Nat.eq_of_mul_eq_mul_left hd ((Nat.gcd_mul_lcm d i).symm.trans ((congrArg₂ (·*·) h₁ h₂).trans (Nat.gcd_mul_lcm d j)))
  have hin : S.image f ⊆ (Finset.Icc 1 2) ×ˢ (Finset.Ioc 0 M) := by
    apply Finset.image_subset_iff.mpr
    intro r hr
    obtain ⟨hr,hg⟩ := Finset.mem_filter.mp hr
    obtain ⟨hr₀,hrR⟩ := Finset.mem_Icc.mp hr
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left r hd,Nat.le_of_dvd (by decide) hg⟩,
      Finset.mem_Ioc.mpr ⟨Nat.lcm_pos hd hr₀,(Nat.lcm_le_mul hd hr₀).trans ((Nat.mul_le_mul_left d hrR).trans hM)⟩⟩
  rw [←Finset.sum_filter]
  change (∑ r ∈ S, C (f r).2) ≤ _
  rw [←Finset.sum_image (f := fun p : ℕ × ℕ => C p.2) hi]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hin (fun l _ _ => hC l.2)).trans_eq ?_
  rw [Finset.sum_product]
  simp [Nat.card_Icc]

private theorem rowCap_sum (B M q : ℕ) (θ : ℝ) (a : ℤ) (hq : 0<q) (hqB : q≤B) (hM : M≤B)
    (ha : IsCoprime a (q:ℤ)) (hθ : |θ-(a:ℝ)/q|≤1/(q:ℝ)^2) :
    (∑ l ∈ Finset.Ioc 0 M, rowCap B θ l) ≤
      8*((B:ℝ)/q+M+q)*(1+Real.log (2*(B:ℝ)))+M := by
  simp only [rowCap,Finset.sum_add_distrib,Finset.sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul,mul_one]
  apply add_le_add_left
  apply (VaughanHyperbolic.sum_variable_reciprocal_Ioc_le θ a q hq ha hθ B M).trans
  simpa only [min_eq_left hM] using VaughanHyperbolic.hyperbolicCost_min_le B M q (hq.trans_le hqB) hq hqB

private theorem rowCap_mono {k B : ℕ} (hk : k≤B) (θ : ℝ) (l : ℕ) :
    rowCap k θ l ≤ rowCap B θ l := by
  have h := div_le_div_of_nonneg_right (show (k:ℝ)≤B by exact_mod_cast hk) (Nat.cast_nonneg l (α:=ℝ))
  unfold rowCap RationalPhaseSpacing.truncatedInv
  split
  · exact add_le_add_left h 1
  · exact add_le_add_left (min_le_min_right _ h) 1

private noncomputable def cellBudget (B D R q : ℕ) : ℝ :=
  8*((B:ℝ)/q+(D*R:ℕ)+q)*(1+Real.log (2*(B:ℝ)))+(D*R:ℕ)

private theorem broad_divisor_sum (A k B D R q : ℕ) (a b : ℕ → ℂ) (θ : ℝ) (u : ℤ)
    (hk : k≤B) (hsize : D*R≤B) (hq : 0<q) (hqB : q≤B) (hu : IsCoprime u (q:ℤ))
    (hθ : |θ-(u:ℝ)/q|≤1/(q:ℝ)^2) (V : ℝ) (hV : 0≤V) (hb : ∀ r ∈ Finset.Icc 1 R, ‖b r‖≤V) :
    ‖∑ i ∈ Finset.range k, (RealPhase.phase θ)^(A+i)*divisorPrefix D a (A+i)*divisorPrefix R b (A+i+2)‖ ≤
    (∑ d ∈ Finset.Icc 1 D, ‖a d‖)*(V*(2*cellBudget B D R q)) := by
  let ξ := RealPhase.phase θ
  let F (d r : ℕ) := ∑ i ∈ Finset.range k, divisorPhase d r ξ (A+i)
  have hr (d : ℕ) (hd : d ∈ Finset.Icc 1 D) :
      (∑ r ∈ Finset.Icc 1 R, ‖b r‖*‖F d r‖) ≤ V*(2*cellBudget B D R q) := by
    let C := rowCap B θ
    have hsum := sum_compatible_rows d R (D*R) (Finset.mem_Icc.mp hd).1
      (Nat.mul_le_mul_right _ (Finset.mem_Icc.mp hd).2) C (rowCap_nonneg B θ)
    have hbudget := rowCap_sum B (D*R) q θ u hq hqB hsize hu hθ
    have hbound (r : ℕ) (hr : r ∈ Finset.Icc 1 R) : ‖F d r‖ ≤ if d.gcd r ∣ 2 then C (d.lcm r) else 0 := by
      refine (effective_cell A k d r (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hr).1 θ).trans ?_
      split
      · exact rowCap_mono hk _ _
      · rfl
    have hs := Finset.sum_le_sum (fun r hr => mul_le_mul (hb r hr) (hbound r hr) (norm_nonneg _) hV)
    rw [←Finset.mul_sum] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_left hbudget (by norm_num))) hV)
  rw [divisor_fourier_expansion]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro d hd
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,mul_assoc]
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hr d hd) (norm_nonneg _)

-- The length B sets the error even when the summands start much farther out.
theorem chen_wide_shift_box (A B N z y D R q : ℕ) (θ : ℝ) (u : ℤ)
    (hA : 2≤A) (hsize : D*R≤B) (hq : 0<q) (hqB : q≤B) (hu : IsCoprime u (q:ℤ))
    (hθ : |θ-(u:ℝ)/q|≤1/(q:ℝ)^2) (hRN : R≤N) (hcut : N<(z+1)^11) :
    ‖∑ i ∈ Finset.range B, (RealPhase.phase θ)^(A+i)*analyticPrefix D R (A+i) N z y‖ ≤
      (Real.log (A:ℝ))⁻¹*((D:ℝ)*Real.log D)*(242*cellBudget B D R q) := by
  let ξ := RealPhase.phase θ
  let a := fun d => (lambdaDiv D d:ℂ)
  let b := fun r => (shiftDiv (chenDivisorInput N z y) r:ℂ)
  let f := fun i : ℕ => ξ^(A+i)*divisorPrefix D a (A+i)*divisorPrefix R b (A+i+2)
  let v := fun i : ℕ => (Real.log ((A+i:ℕ):ℝ))⁻¹
  have hb (r : ℕ) (hr : r ∈ Finset.Icc 1 R) : ‖b r‖≤121 := by
    simpa only [b,Complex.norm_real,Real.norm_eq_abs] using
      chen_coefficient_bounded N z y r (Finset.mem_Icc.mp hr).1 ((Finset.mem_Icc.mp hr).2.trans hRN) hcut
  have hC : 0≤cellBudget B D R q := by
    have hB₁ : (1:ℝ)≤B := by exact_mod_cast hq.trans_le hqB
    have hle : (1:ℝ)≤2*(B:ℝ) := by linarith only [hB₁]
    have hlog := Real.log_nonneg hle
    unfold cellBudget; positivity
  have hpre (k : ℕ) (hk : k≤B) : ‖∑ i ∈ Finset.range k, f i‖ ≤ ((D:ℝ)*Real.log D)*(242*cellBudget B D R q) := by
    have h := broad_divisor_sum A k B D R q a b θ u hk hsize hq hqB hu hθ 121 (by norm_num) hb
    have hd : (∑ d ∈ Finset.Icc 1 D, ‖a d‖) ≤ (D:ℝ)*Real.log D := by
      simpa only [a,Complex.norm_real,Real.norm_eq_abs] using norm_lambdaDiv_bank D
    refine h.trans ?_
    rw [show 121*(2*cellBudget B D R q)=242*cellBudget B D R q by ring]
    exact mul_le_mul_of_nonneg_right hd (by positivity)
  have hlog (i : ℕ) : 0<Real.log ((A+i:ℕ):ℝ) := Real.log_pos (by exact_mod_cast (show 1<A+i by omega))
  have h := abel_prefix f v _ B hpre (fun i => inv_nonneg.mpr (hlog i).le)
    (fun i => inv_anti₀ (hlog i) (Real.log_le_log (by positivity) (by exact_mod_cast (show A+i≤A+(i+1) by omega))))
  have he (i : ℕ) : (RealPhase.phase θ)^(A+i)*analyticPrefix D R (A+i) N z y = (v i:ℂ)*f i := by
    dsimp only [analyticPrefix,v,f,a,b,ξ]; ring
  simp_rw [he]
  simpa only [v,Nat.add_zero,mul_assoc] using h

-- Here r can run up to B divided by the cube of s when the prime divisor cutoff is s.
theorem chen_wide_shift_saving (A B N z y D R q s : ℕ) (θ : ℝ) (u : ℤ)
    (hA : 2≤A) (hs : 0< s) (hD : D≤ s) (hDA : D≤A) (hscale : D*R*s^2≤B)
    (hq₁ : s^2≤q) (hq₂ : q*s^2≤B) (hu : IsCoprime u (q:ℤ)) (hθ : |θ-(u:ℝ)/q|≤1/(q:ℝ)^2)
    (hRN : R≤N) (hcut : N<(z+1)^11) :
    ‖∑ i ∈ Finset.range B, (RealPhase.phase θ)^(A+i)*analyticPrefix D R (A+i) N z y‖*(s:ℝ) ≤
      6050*(B:ℝ)*(1+Real.log (2*(B:ℝ))) := by
  have hs2 : 0< s^2 := pow_pos hs _
  have hsize := (Nat.le_mul_of_pos_right (D*R) hs2).trans hscale
  have hqB := (Nat.le_mul_of_pos_right q hs2).trans hq₂
  have hq := hs2.trans_le hq₁
  have h := chen_wide_shift_box A B N z y D R q θ u hA hsize hq hqB hu hθ hRN hcut
  let L := 1+Real.log (2*(B:ℝ))
  let M := ((D*R:ℕ):ℝ)
  have hL : 1≤L := by
    have hb : (1:ℝ)≤B := by exact_mod_cast hq.trans_le hqB
    exact le_add_of_nonneg_right (Real.log_nonneg (by linarith))
  have hlogA : 0<Real.log (A:ℝ) := Real.log_pos (by exact_mod_cast (show 1<A by omega))
  have hDa : Real.log (D:ℝ) ≤ Real.log A := by
    by_cases hd : D=0
    · simp [hd,hlogA.le]
    · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hd) (by exact_mod_cast hDA)
  have hweight : (Real.log (A:ℝ))⁻¹*((D:ℝ)*Real.log D) ≤ s := by
    calc
      _ ≤ (Real.log (A:ℝ))⁻¹*((D:ℝ)*Real.log A) := by gcongr
      _ = D := by field_simp [hlogA.ne']
      _ ≤ s := by exact_mod_cast hD
  have hM : M*(s:ℝ)^2 ≤ B := by dsimp only [M]; exact_mod_cast hscale
  have hq₂' : (q:ℝ)*(s:ℝ)^2 ≤ B := by exact_mod_cast hq₂
  have hq₁' : (s:ℝ)^2 ≤ (q:ℝ) := by exact_mod_cast hq₁
  have hfrac : ((B:ℝ)/q)*(s:ℝ)^2 ≤ B := by
    calc
      _ ≤ ((B:ℝ)/q)*q := mul_le_mul_of_nonneg_left hq₁' (by positivity)
      _ = B := div_mul_cancel₀ _ (by exact_mod_cast hq.ne')
  have hsum : ((B:ℝ)/q+M+q)*(s:ℝ)^2 ≤ 3*B := by linarith only [hfrac,hM,hq₂']
  have hC : 0≤cellBudget B D R q := by
    change 0≤8*((B:ℝ)/q+M+q)*L+M
    have hl : 0≤L := zero_le_one.trans hL
    dsimp only [M]; positivity
  have hbudget : cellBudget B D R q * (s:ℝ)^2 ≤ 25*(B:ℝ)*L := by
    change (8*((B:ℝ)/q+M+q)*L+M)*(s:ℝ)^2 ≤ _
    linarith only [mul_le_mul_of_nonneg_right hsum (show 0≤8*L by linarith only [hL]),hM,
      mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg B)]
  have hmain := h.trans (mul_le_mul_of_nonneg_right hweight (show 0≤242*cellBudget B D R q by positivity))
  linarith only [mul_le_mul_of_nonneg_right hmain (Nat.cast_nonneg s),hbudget]

private theorem grid_phase {J : ℕ} [NeZero J] (k : ZMod J) :
    ZMod.stdAddChar k = RealPhase.phase ((k.val:ℝ)/J) := by
  rw [ZMod.stdAddChar_apply,ZMod.toCircle_apply]
  unfold RealPhase.phase
  congr 1
  push_cast
  ring

private theorem phase_close_integer (x : ℝ) (a : ℤ) :
    ‖RealPhase.phase x-1‖ ≤ (2*Real.pi)*|x-(a:ℝ)| := by
  have hi : RealPhase.phase (a:ℝ)=1 := by
    unfold RealPhase.phase
    convert Complex.exp_int_mul_two_pi_mul_I a using 2
    push_cast
    ring
  have he : RealPhase.phase x = RealPhase.phase (x-a) := by
    calc
      _ = RealPhase.phase ((x-a)+a) := by rw [sub_add_cancel]
      _ = _ := by rw [RealPhase.phase_add,hi,mul_one]
  rw [he]
  apply (Real.norm_exp_I_mul_ofReal_sub_one_le (x := (2*Real.pi)*(x-a))).trans
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]

private theorem dirichlet_grid_minor (J s T : ℕ) [NeZero J] (hT : 0<T) (k : ZMod J)
    (hk : k ∈ minorGrid J s s (2*T)) :
    let θ := ((-k).val:ℝ)/J
    ∃ q : ℕ, ∃ u : ℤ, s^2 < q ∧ q≤16*T ∧ IsCoprime u (q:ℤ) ∧ |θ-u/(q:ℝ)| ≤ 1/(q:ℝ)^2 := by
  intro θ
  let M := 16*T
  have hM : 0<M := by dsimp [M]; omega
  obtain ⟨x,hx,hq⟩ := Real.exists_rat_abs_sub_le_and_den_le θ hM
  have hq₀ : (0:ℝ)<x.den := by exact_mod_cast x.den_pos
  have hM' : (0:ℝ)<(M:ℝ)+1 := by positivity
  have hh : |θ*x.den-x.num| ≤ 1/((M:ℝ)+1) := by
    have he : θ*x.den-x.num = (θ-(x:ℝ))*x.den := by rw [Rat.cast_def x,sub_mul,div_mul_cancel₀ _ hq₀.ne']
    rw [he,abs_mul,abs_of_pos hq₀]
    apply (mul_le_mul_of_nonneg_right hx hq₀.le).trans_eq
    field_simp
  have hlarge : s^2 < x.den := by
    by_contra! hle
    have hmem : x.den ∈ Finset.Icc 1 (s*s) := Finset.mem_Icc.mpr ⟨x.den_pos,by simpa only [sq] using hle⟩
    have hsep := grid_separation hk x.den hmem
    rw [grid_phase,←RealPhase.phase_nat_mul] at hsep
    change (((2*T:ℕ):ℝ))⁻¹ ≤ ‖RealPhase.phase ((x.den:ℝ)*θ)-1‖ at hsep
    rw [mul_comm (x.den:ℝ) θ] at hsep
    have hclose := (phase_close_integer (θ*x.den) x.num).trans (mul_le_mul_of_nonneg_left hh (by positivity))
    have hT' : (0:ℝ)<T := by exact_mod_cast hT
    have hsmall : (2*Real.pi)*(1/((M:ℝ)+1)) < (((2*T:ℕ):ℝ))⁻¹ := by
      push_cast
      rw [mul_one_div,inv_eq_one_div,div_lt_div_iff₀ hM' (by positivity)]
      dsimp [M]; push_cast
      nlinarith only [mul_lt_mul_of_pos_right Real.pi_lt_four hT',hT']
    exact (not_lt_of_ge (hsep.trans hclose)) hsmall
  refine ⟨x.den,x.num,hlarge,hq,x.isCoprime_num_den,?_⟩
  rw [←Rat.cast_def x]
  refine hx.trans (one_div_le_one_div_of_le (by positivity) ?_)
  rw [sq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hq.trans (Nat.le_succ M)) hq₀.le

private def targetConvolution {J : ℕ} [NeZero J] (u v : ZMod J → ℂ) (m : ZMod J) : ℂ :=
  ∑ a, u a*v (m-a)

private theorem target_dft {J : ℕ} [NeZero J] (u v : ZMod J → ℂ) (k : ZMod J) :
    ZMod.dft (targetConvolution u v) k = ZMod.dft u k*ZMod.dft v k := by
  classical
  simp only [ZMod.dft_apply,smul_eq_mul,targetConvolution]
  calc
    _ = ∑ a, ∑ m : ZMod J, ZMod.stdAddChar (-(m*k))*(u a*v (m-a)) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = ∑ a, ∑ b : ZMod J, (ZMod.stdAddChar (-(a*k))*u a)*(ZMod.stdAddChar (-(b*k))*v b) := by
      apply Finset.sum_congr rfl
      intro a _
      let H (m : ZMod J) := ZMod.stdAddChar (-(m*k))*(u a*v (m-a))
      change (∑ m, H m)=_
      rw [←Equiv.sum_comp (Equiv.addLeft a) H]
      apply Finset.sum_congr rfl
      intro b _
      change ZMod.stdAddChar (-((a+b)*k))*(u a*v (a+b-a)) = _
      simp only [add_sub_cancel_left,add_mul,neg_add_rev,AddChar.map_add_eq_mul]
      ring
    _ = _ := by simp only [Finset.sum_mul,Finset.mul_sum]; rw [Finset.sum_comm]

private theorem minor_target_energy {J : ℕ} [NeZero J] (K : Finset (ZMod J)) (u v : ZMod J → ℂ)
    (s T : ℝ) (hhat : ∀ k ∈ K, ‖ZMod.dft u k‖*s^2≤T) :
    let F := targetConvolution (freqPart K u) v
    (∑ n, ‖F n‖^2)*s^4 ≤ T^2*∑ n, ‖v n‖^2 := by
  classical
  intro F
  have he (k : ZMod J) : ‖ZMod.dft F k‖^2*s^4 ≤ T^2*‖ZMod.dft v k‖^2 := by
    change ‖ZMod.dft (targetConvolution (freqPart K u) v) k‖^2*_ ≤ _
    rw [target_dft]
    have hf : ZMod.dft (freqPart K u) k = if k∈K then ZMod.dft u k else 0 :=
      congrFun (ZMod.dft.apply_symm_apply _) k
    rw [hf]
    by_cases hk : k∈K
    · simp only [hk,↓reduceIte,norm_mul]
      have hsq := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (sq_nonneg s)) (hhat k hk) 2
      linarith only [mul_le_mul_of_nonneg_right hsq (sq_nonneg ‖ZMod.dft v k‖)]
    · simp only [hk,↓reduceIte,zero_mul,norm_zero,zero_pow (by decide : 2≠0)]
      exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun k _ => he k)
  rw [←Finset.sum_mul,←Finset.mul_sum,cycle_parseval,cycle_parseval] at hsum
  apply le_of_mul_le_mul_left (a:=(J:ℝ)) _ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne J))
  linarith only [hsum]

private theorem minor_target_count {J : ℕ} [NeZero J] (K : Finset (ZMod J)) (u v : ZMod J → ℂ)
    (s T : ℝ) (hs : 0< s) (hT : 0<T) (hhat : ∀ k ∈ K, ‖ZMod.dft u k‖*s^2≤T) :
    let F := targetConvolution (freqPart K u) v
    let bad := Finset.univ.filter (fun m => T<‖F m‖*s)
    (bad.card:ℝ)*s^2 ≤ ∑ n, ‖v n‖^2 := by
  classical
  intro F bad
  have hE := minor_target_energy K u v s T hhat
  change (∑ n, ‖F n‖^2)*s^4 ≤ T^2*∑ n, ‖v n‖^2 at hE
  have hlarge (m : ZMod J) (hm : m∈bad) : T^2 ≤ ‖F m‖^2*s^2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ hT.le (Finset.mem_filter.mp hm).2.le 2
  have hc := Finset.sum_le_sum hlarge
  simp only [Finset.sum_const,nsmul_eq_mul,←Finset.sum_mul] at hc
  have hsub := Finset.sum_le_univ_sum_of_nonneg (s := bad) (fun m : ZMod J => sq_nonneg ‖F m‖)
  apply le_of_mul_le_mul_left (a:=T^2) _ (sq_pos_of_pos hT)
  linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg s),mul_le_mul_of_nonneg_right hsub (show 0≤ s^4 by positivity),hE]

-- On every translated box the broad truncated sum has a power-saving exceptional
-- set after its major frequencies have been removed, even with an arbitrary companion.
theorem chen_minor_target_exceptions (J A B N z y D R t : ℕ) [NeZero J] (v : ZMod J → ℂ)
    (hA : 2≤A) (ht : 0<t) (hD : D≤t^2) (hDA : D≤A) (hscale : D*R*(t^2)^2≤B) (hwidth : 64*(t^2)^5≤B)
    (hBJ : B≤J) (hRN : R≤N) (hcut : N<(z+1)^11) (hv : (∑ n, ‖v n‖^2)≤B) :
    let s := t^2
    let K := minorGrid J s s (2*(4*s^3))
    let w := boxOnCycle J A B (fun m => analyticPrefix D R m N z y)
    let full := boxOnCycle J A B (fun m => ((normalizedLambda m*shiftedChenWeight N z y m:ℝ):ℂ))
    let residual (n : ZMod J) := full n-w n+freqPart Kᶜ w n
    let F (m : ZMod J) := targetConvolution full v m-targetConvolution residual v m
    let bad := Finset.univ.filter (fun m => 6050*(B:ℝ)*(1+Real.log (2*(B:ℝ)))<‖F m‖*(t:ℝ))
    (Kᶜ.card:ℝ)*(s:ℝ) ≤ J ∧ (bad.card:ℝ)*(t:ℝ)^2 ≤ B := by
  classical
  intro s K w full residual F bad
  let T := 4*s^3
  let C := 6050*(B:ℝ)*(1+Real.log (2*(B:ℝ)))
  have hs : 0< s := pow_pos ht 2
  have hT : 0<T := by dsimp [T]; positivity
  have hB : 0<B := (show 0<64*s^5 by positivity).trans_le hwidth
  have hwidth' : s*s*T≤J := by
    have h : s*s*T = 4*s^5 := by dsimp [T]; ring
    rw [h]; exact (Nat.mul_le_mul_right _ (by decide : 4≤64)).trans (hwidth.trans hBJ)
  have hK := major_grid_count J s s T hT hwidth'
  have hcard : (Kᶜ.card:ℝ)*s ≤ J := by
    change (Kᶜ.card:ℝ)*(T:ℝ)≤4*(s*s:ℕ)*(J:ℝ) at hK
    dsimp only [T] at hK
    push_cast at hK
    apply le_of_mul_le_mul_left (a:=4*(s:ℝ)^2) _ (by positivity)
    linarith only [hK]
  have hhat (k : ZMod J) (hk : k∈K) : ‖ZMod.dft w k‖*(t:ℝ)^2 ≤ C := by
    obtain ⟨q,u,hq,hq',hu,hθ⟩ := dirichlet_grid_minor J s T hT k hk
    have huu : q*s^2≤B := by
      have hh := Nat.mul_le_mul_right (s^2) hq'
      exact hh.trans ((show 16*T*s^2=64*s^5 by dsimp [T]; ring).le.trans hwidth)
    have h := chen_wide_shift_saving A B N z y D R q s (((-k).val:ℝ)/J) u
      hA hs hD hDA hscale hq.le huu hu hθ hRN hcut
    change ‖ZMod.dft (boxOnCycle J A B _) k‖*(t:ℝ)^2 ≤ C
    rw [box_dft,grid_phase]
    simpa only [s,Nat.cast_pow,C] using h
  have hC : 0<C := by
    have hB' : (1:ℝ)≤B := by exact_mod_cast hB
    have hlog := Real.log_nonneg (by linarith only [hB'] : 1≤2*(B:ℝ))
    dsimp [C]; positivity
  have hF : F = targetConvolution (freqPart K w) v := by
    funext m
    dsimp only [F,targetConvolution]
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    have hh := congrFun (freqPart_add_compl K w) n
    change freqPart K w n+freqPart Kᶜ w n=w n at hh
    dsimp only [residual]
    rw [←hh]
    ring
  refine ⟨hcard,?_⟩
  change ((Finset.univ.filter (fun m => C<‖F m‖*(t:ℝ))).card:ℝ)*(t:ℝ)^2 ≤ B
  rw [hF]
  exact (minor_target_count K w v t C (by exact_mod_cast ht) hC hhat).trans hv

-- Group compatible shifted divisors by their joint period, even when both divisors are large.
private def periodPairs (M : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M)).filter fun p => p.1.lcm p.2 ≤ M ∧ p.1.gcd p.2 ∣ 2

private theorem period_fiber (M l : ℕ) (hl : 0 < l) :
    ((periodPairs M).filter fun p => p.1.lcm p.2=l).card ≤ 2*l.divisors.card := by
  classical
  let S := (periodPairs M).filter fun p => p.1.lcm p.2=l
  let f (p : ℕ×ℕ) := (p.1,p.1.gcd p.2)
  have hm (p : ℕ×ℕ) (hp : p∈S) : 0 < p.1 ∧ p.1.gcd p.2 ∣ 2 ∧ p.1.lcm p.2=l := by
    obtain ⟨h,he⟩ := Finset.mem_filter.mp hp
    obtain ⟨h,hg⟩ := Finset.mem_filter.mp h
    exact ⟨(Finset.mem_Icc.mp (Finset.mem_product.mp h).1).1,hg.2,he⟩
  have hi : Set.InjOn f (S:Set (ℕ×ℕ)) := by
    rintro ⟨d,r⟩ h₁ ⟨e,s⟩ h₂ h
    obtain ⟨hd,hg,hL⟩ := hm _ h₁
    have hf := congrArg Prod.fst h
    change d=e at hf
    subst e
    have hgs := congrArg Prod.snd h
    have hls := hL.trans (hm _ h₂).2.2.symm
    obtain rfl : r=s := Nat.eq_of_mul_eq_mul_left hd ((Nat.gcd_mul_lcm d r).symm.trans
      ((congrArg₂ (·*·) hgs hls).trans (Nat.gcd_mul_lcm d s)))
    rfl
  have hs : S.image f ⊆ l.divisors ×ˢ Finset.Icc 1 2 := by
    apply Finset.image_subset_iff.mpr
    intro p hp
    obtain ⟨hd,hg,hL⟩ := hm _ hp
    exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hL ▸ Nat.dvd_lcm_left p.1 p.2,hl.ne'⟩,
      Finset.mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left p.2 hd,Nat.le_of_dvd (by decide) hg⟩⟩
  change S.card ≤ _
  rw [←Finset.card_image_of_injOn hi]
  exact (Finset.card_le_card hs).trans_eq (by simp [Nat.card_Icc,mul_comm])

private theorem period_sum (M : ℕ) (C : ℕ → ℝ) (hC : ∀ l, 0 ≤ C l) (T : ℝ)
    (hτ : ∀ l ∈ Finset.Ioc 0 M, (l.divisors.card:ℝ) ≤ T) :
    (∑ p ∈ periodPairs M, C (p.1.lcm p.2)) ≤ (2*T)*∑ l ∈ Finset.Ioc 0 M, C l := by
  classical
  let f (p : ℕ×ℕ) := p.1.lcm p.2
  have maps (p : ℕ×ℕ) (hp : p∈periodPairs M) : f p∈Finset.Ioc 0 M := by
    obtain ⟨hi,h⟩ := Finset.mem_filter.mp hp
    obtain ⟨hd,hr⟩ := Finset.mem_product.mp hi
    exact Finset.mem_Ioc.mpr ⟨Nat.lcm_pos (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hr).1,h.1⟩
  change (∑ p ∈ periodPairs M, C (f p)) ≤ _
  rw [←Finset.sum_fiberwise_of_maps_to maps,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l hl
  have he := Finset.sum_congr (s₁ :=  (periodPairs M).filter (fun p => f p=l)) rfl
    (fun p hp => congrArg C (Finset.mem_filter.mp hp).2)
  rw [he,Finset.sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hC l)
  have h : (((periodPairs M).filter fun p => f p=l).card:ℝ) ≤ 2*(l.divisors.card:ℝ) := by
    exact_mod_cast period_fiber M l (Finset.mem_Ioc.mp hl).1
  linarith only [h,hτ l hl]

private noncomputable def periodSum (M : ℕ) (a b : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ p ∈ periodPairs M, if p.1 ∣ n ∧ p.2 ∣ n+2 then a p.1*b p.2 else 0

private theorem period_fourier (A k B M q : ℕ) (a b : ℕ → ℂ) (θ : ℝ) (u : ℤ)
    (hk : k ≤ B) (hM : M ≤ B) (hq : 0 < q) (hqB : q ≤ B) (hu : IsCoprime u (q:ℤ))
    (hθ : |θ-(u:ℝ)/q| ≤ 1/(q:ℝ)^2) (T W : ℝ) (hW : 0 ≤ W)
    (hτ : ∀ l ∈ Finset.Ioc 0 M, (l.divisors.card:ℝ) ≤ T)
    (hw : ∀ p ∈ periodPairs M, ‖a p.1*b p.2‖ ≤ W) (hT : 0 ≤ T) :
    ‖∑ i ∈ Finset.range k, (RealPhase.phase θ)^(A+i)*periodSum M a b (A+i)‖ ≤
      W*(2*T)*cellBudget B 1 M q := by
  let ξ := RealPhase.phase θ
  have he : (∑ i ∈ Finset.range k, ξ^(A+i)*periodSum M a b (A+i)) =
      ∑ p ∈ periodPairs M, (a p.1*b p.2)*∑ i ∈ Finset.range k, divisorPhase p.1 p.2 ξ (A+i) := by
    simp only [periodSum,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : p.1 ∣ A+i ∧ p.2 ∣ A+i+2 <;> simp [divisorPhase,h,mul_comm]
  have hb (p : ℕ×ℕ) (hp : p∈periodPairs M) :
      ‖(a p.1*b p.2)*∑ i ∈ Finset.range k, divisorPhase p.1 p.2 ξ (A+i)‖ ≤ W*rowCap B θ (p.1.lcm p.2) := by
    obtain ⟨hi,hg⟩ := Finset.mem_filter.mp hp
    obtain ⟨hd,hr⟩ := Finset.mem_product.mp hi
    have hh := effective_cell A k p.1 p.2 (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hr).1 θ
    simp only [hg.2,↓reduceIte] at hh
    rw [norm_mul]
    exact mul_le_mul (hw p hp) (hh.trans (rowCap_mono hk _ _)) (norm_nonneg _) hW
  change ‖∑ i ∈ Finset.range k, ξ^(A+i)*periodSum M a b (A+i)‖ ≤ _
  rw [he]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hb).trans ?_)
  rw [←Finset.mul_sum,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hW
  refine (period_sum M _ (rowCap_nonneg B θ) T hτ).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [cellBudget,one_mul] using rowCap_sum B M q θ u hq hqB hM hu hθ

private noncomputable def periodChen (A M N z y n : ℕ) : ℂ :=
  (↑((Real.log (n:ℝ))⁻¹):ℂ)*periodSum M (fun d => (lambdaDiv A d:ℂ))
    (fun r => (shiftDiv (chenDivisorInput N z y) r:ℂ)) n

private theorem chen_period_pair_coefficient (A M N z y : ℕ) (hA : 2≤A) (hMA : M≤A)
    (hN : M≤N) (hcut : N<(z+1)^11) :
    ∀ p ∈ periodPairs M, ‖(lambdaDiv A p.1:ℂ)*(shiftDiv (chenDivisorInput N z y) p.2:ℂ)‖ ≤
      Real.log A*121 := by
  let a (d : ℕ) := (lambdaDiv A d:ℂ)
  let b (r : ℕ) := (shiftDiv (chenDivisorInput N z y) r:ℂ)
  have ha : 0 < Real.log (A:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < A by omega))
  have hw (p : ℕ×ℕ) (hp : p∈periodPairs M) : ‖a p.1*b p.2‖ ≤ Real.log A*121 := by
    obtain ⟨hi,_⟩ := Finset.mem_filter.mp hp
    obtain ⟨hd,hr⟩ := Finset.mem_product.mp hi
    obtain ⟨hd₁,hdM⟩ := Finset.mem_Icc.mp hd
    obtain ⟨hr₁,hrM⟩ := Finset.mem_Icc.mp hr
    have hda := Real.log_le_log (by exact_mod_cast hd₁ : (0:ℝ) < p.1) (by exact_mod_cast hdM.trans hMA : (p.1:ℝ) ≤ A)
    have hlog := Real.log_natCast_nonneg p.1
    have hμ : |(ArithmeticFunction.moebius p.1:ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=p.1)
    have h₁ : ‖a p.1‖ ≤ Real.log A := by
      rw [show a p.1=(lambdaDiv A p.1:ℂ) by rfl,Complex.norm_real,Real.norm_eq_abs,lambdaDiv,abs_mul,abs_of_nonneg (sub_nonneg.mpr hda)]
      exact (mul_le_of_le_one_left (sub_nonneg.mpr hda) hμ).trans (sub_le_self _ hlog)
    have h₂ : ‖b p.2‖ ≤ 121 := by
      simpa only [b,Complex.norm_real,Real.norm_eq_abs] using chen_coefficient_bounded N z y p.2 hr₁ (hrM.trans hN) hcut
    rw [norm_mul]
    exact mul_le_mul h₁ h₂ (norm_nonneg _) ha.le
  exact hw

private theorem normalized_period_bound (A B M N z y q : ℕ) (θ : ℝ) (u : ℤ) (T : ℝ)
    (hT : 0 ≤ T) (hτ : ∀ l ∈ Finset.Ioc 0 M, (l.divisors.card:ℝ) ≤ T)
    (hA : 2 ≤ A) (hMA : M ≤ A) (hM : M ≤ B) (hN : M ≤ N) (hcut : N < (z+1)^11)
    (hq : 0 < q) (hqB : q ≤ B) (hu : IsCoprime u (q:ℤ)) (hθ : |θ-(u:ℝ)/q| ≤ 1/(q:ℝ)^2) :
    ‖∑ i ∈ Finset.range B, (RealPhase.phase θ)^(A+i)*periodChen A M N z y (A+i)‖ ≤
      242*T*cellBudget B 1 M q := by
  let a (d : ℕ) := (lambdaDiv A d:ℂ)
  let b (r : ℕ) := (shiftDiv (chenDivisorInput N z y) r:ℂ)
  let f (i : ℕ) := (RealPhase.phase θ)^(A+i)*periodSum M a b (A+i)
  let v (i : ℕ) := (Real.log ((A+i:ℕ):ℝ))⁻¹
  have ha : 0 < Real.log (A:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < A by omega))
  have hw := chen_period_pair_coefficient A M N z y hA hMA hN hcut
  have hpre (k : ℕ) (hk : k ≤ B) := period_fourier A k B M q a b θ u hk hM hq hqB hu hθ T
    (Real.log A*121) (by positivity) hτ hw hT
  have hlog (i : ℕ) : 0 < Real.log ((A+i:ℕ):ℝ) := Real.log_pos (by exact_mod_cast (show 1 < A+i by omega))
  have h := abel_prefix f v _ B hpre (fun i => inv_nonneg.mpr (hlog i).le)
    (fun i => inv_anti₀ (hlog i) (Real.log_le_log (by positivity) (by exact_mod_cast (show A+i ≤ A+(i+1) by omega))))
  have he (i : ℕ) : (RealPhase.phase θ)^(A+i)*periodChen A M N z y (A+i)=(v i:ℂ)*f i := by
    dsimp only [v,f,a,b,periodChen]; ring
  simp_rw [he]
  refine h.trans_eq ?_
  dsimp only [v,Nat.add_zero]
  field_simp [ha.ne']
  ring

-- Lambda can be centered at the start of the summand box without changing the full weight.
private theorem lambda_fixed_sum (A n : ℕ) (hn : 2 ≤ n) :
    (∑ d ∈ n.divisors, lambdaDiv A d) = ArithmeticFunction.vonMangoldt n := by
  have hz : (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d:ℝ))=0 := by
    change (∑ d ∈ n.divisors, (ArithmeticFunction.moebius : ArithmeticFunction ℝ) d)=0
    rw [←ArithmeticFunction.coe_mul_zeta_apply,ArithmeticFunction.coe_moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply_ne (by omega)]
  rw [←sum_lambdaDiv n]
  simp only [lambdaDiv,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,hz,zero_mul]

private def divisorPairs (n : ℕ) := n.divisors ×ˢ (n+2).divisors

private theorem small_period_exact (M n : ℕ) (hn : 0 < n) (a b : ℕ → ℂ) :
    periodSum M a b n = ∑ p ∈ (divisorPairs n).filter (fun p => p.1.lcm p.2 ≤ M), a p.1*b p.2 := by
  classical
  have he : (periodPairs M).filter (fun p => p.1 ∣ n ∧ p.2 ∣ n+2) =
      (divisorPairs n).filter (fun p => p.1.lcm p.2 ≤ M) := by
    ext p
    simp only [periodPairs,divisorPairs,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc,Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_,hL,_⟩,hd,hr⟩
      exact ⟨⟨⟨hd,hn.ne'⟩,⟨hr,by omega⟩⟩,hL⟩
    · rintro ⟨⟨⟨hd,_⟩,⟨hr,_⟩⟩,hL⟩
      have hd₀ := Nat.pos_of_dvd_of_pos hd hn
      have hr₀ := Nat.pos_of_dvd_of_pos hr (show 0 < n+2 by omega)
      have hl := Nat.lcm_pos hd₀ hr₀
      have hg := (Nat.dvd_add_right ((Nat.gcd_dvd_left p.1 p.2).trans hd)).mp ((Nat.gcd_dvd_right p.1 p.2).trans hr)
      exact ⟨⟨⟨⟨hd₀,(Nat.le_of_dvd hl (Nat.dvd_lcm_left _ _)).trans hL⟩,
        ⟨hr₀,(Nat.le_of_dvd hl (Nat.dvd_lcm_right _ _)).trans hL⟩⟩,hL,hg⟩,hd,hr⟩
  simp only [periodSum,←Finset.sum_filter,he]

-- After the joint-period cutoff the remainder consists exactly of longer true divisor periods.
theorem chen_joint_period_tail (A M N z y n : ℕ) (hn : 2 ≤ n) :
    ((normalizedLambda n*shiftedChenWeight N z y n:ℝ):ℂ)-periodChen A M N z y n =
      (↑((Real.log (n:ℝ))⁻¹):ℂ)*∑ p ∈ (divisorPairs n).filter (fun p => M < p.1.lcm p.2),
        (lambdaDiv A p.1:ℂ)*(shiftDiv (chenDivisorInput N z y) p.2:ℂ) := by
  let g := chenDivisorInput N z y
  let a (d : ℕ) := (lambdaDiv A d:ℂ)
  let b (r : ℕ) := (shiftDiv g r:ℂ)
  have hsum : (∑ p ∈ divisorPairs n, a p.1*b p.2) =
      (ArithmeticFunction.vonMangoldt n:ℂ)*(shiftedChenWeight N z y n:ℂ) := by
    rw [divisorPairs,Finset.sum_product]
    simp only [←Finset.mul_sum,←Finset.sum_mul,a,b,←Complex.ofReal_sum,lambda_fixed_sum A n hn,sum_shiftDiv,g,chenDivisorInput_add_two]
  have hsplit := Finset.sum_filter_add_sum_filter_not (divisorPairs n) (fun p => p.1.lcm p.2 ≤ M) (fun p => a p.1*b p.2)
  simp only [not_le] at hsplit
  rw [hsum,←small_period_exact M n (by omega) a b] at hsplit
  have hfull : ((normalizedLambda n*shiftedChenWeight N z y n:ℝ):ℂ) =
      (↑((Real.log (n:ℝ))⁻¹):ℂ)*((ArithmeticFunction.vonMangoldt n:ℂ)*(shiftedChenWeight N z y n:ℂ)) := by
    simp only [normalizedLambda,div_eq_mul_inv,Complex.ofReal_mul]; ring
  rw [hfull,←hsplit]
  change _ - (↑((Real.log (n:ℝ))⁻¹):ℂ)*periodSum M a b n = _
  ring

-- Through M the loss from grouping both divisors is smaller than any fixed power of B.
theorem chen_joint_period_fourier (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ A B M N z y q : ℕ, ∀ θ : ℝ, ∀ u : ℤ,
    2 ≤ A → M ≤ A → M ≤ B → M ≤ N → N < (z+1)^11 → 0 < q → q ≤ B →
    IsCoprime u (q:ℤ) → |θ-(u:ℝ)/q| ≤ 1/(q:ℝ)^2 →
    ‖∑ i ∈ Finset.range B, (RealPhase.phase θ)^(A+i)*periodChen A M N z y (A+i)‖ ≤
      C*(B:ℝ)^ε*cellBudget B 1 M q := by
  obtain ⟨K,hK,hdiv⟩ := MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.divisors_completion_loss hε
  refine ⟨242*K,by positivity,?_⟩
  intro A B M N z y q θ u hA hMA hMB hMN hcut hq hqB hu hθ
  have hτ (l : ℕ) (hl : l∈Finset.Ioc 0 M) : (l.divisors.card:ℝ) ≤ K*(B:ℝ)^ε := by
    have hl₀ := (Finset.mem_Ioc.mp hl).1
    calc
      _ ≤ (l.divisors.card:ℝ)*(3+2*Real.log l) := le_mul_of_one_le_right (by positivity)
        (by linarith only [Real.log_natCast_nonneg l])
      _ ≤ K*(l:ℝ)^ε := hdiv l hl₀
      _ ≤ K*(B:ℝ)^ε := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast (Finset.mem_Ioc.mp hl).2.trans hMB) hε.le) hK.le
  simpa only [mul_assoc] using normalized_period_bound A B M N z y q θ u (K*(B:ℝ)^ε)
    (by positivity) hτ hA hMA hMB hMN hcut hq hqB hu hθ

private theorem single_budget_saving (B M q s : ℕ) (hs : 0 < s) (hM : M*s^2 ≤ B)
    (h₁ : s^2 ≤ q) (h₂ : q*s^2 ≤ B) :
    cellBudget B 1 M q*(s:ℝ)^2 ≤ 25*(B:ℝ)*(1+Real.log (2*(B:ℝ))) := by
  have hq := (pow_pos hs 2).trans_le h₁
  have hB := hq.trans_le ((Nat.le_mul_of_pos_right q (pow_pos hs 2)).trans h₂)
  let L := 1+Real.log (2*(B:ℝ))
  have hL : 1 ≤ L := by
    have h : (1:ℝ) ≤ B := by exact_mod_cast hB
    exact le_add_of_nonneg_right (Real.log_nonneg (by linarith))
  have hfrac : ((B:ℝ)/q)*(s:ℝ)^2 ≤ B := calc
    _ ≤ ((B:ℝ)/q)*q := mul_le_mul_of_nonneg_left (by exact_mod_cast h₁) (by positivity)
    _ = B := div_mul_cancel₀ _ (by exact_mod_cast hq.ne')
  have hm : (M:ℝ)*(s:ℝ)^2 ≤ B := by exact_mod_cast hM
  have hq' : (q:ℝ)*(s:ℝ)^2 ≤ B := by exact_mod_cast h₂
  have hsum : ((B:ℝ)/q+M+q)*(s:ℝ)^2 ≤ 3*B := by linarith only [hm,hq',hfrac]
  simp only [cellBudget,one_mul]
  change (8*((B:ℝ)/q+M+q)*L+M)*(s:ℝ)^2 ≤ 25*(B:ℝ)*L
  linarith only [mul_le_mul_of_nonneg_right hsum (show 0 ≤ 8*L by linarith only [hL]),hm,
    mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg B)]

private theorem joint_period_grid_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ J A B M N z y t : ℕ, ∀ [NeZero J],
    2 ≤ A → 0 < t → M ≤ A → M ≤ N → M*(t^2)^2 ≤ B → 64*(t^2)^5 ≤ B → B ≤ J → N < (z+1)^11 →
    let K := minorGrid J (t^2) (t^2) (2*(4*(t^2)^3))
    let w := boxOnCycle J A B (periodChen A M N z y)
    ∀ k ∈ K, ‖ZMod.dft w k‖*((t:ℝ)^2)^2 ≤ C*(B:ℝ)^ε*B*(1+Real.log (2*(B:ℝ))) := by
  obtain ⟨C,hC,hfour⟩ := chen_joint_period_fourier ε hε
  refine ⟨25*C,by positivity,?_⟩
  intro J A B M N z y t inst hA ht hMA hMN hM hwidth hBJ hcut K w
  let s := t^2
  let T := 4*s^3
  let L := 1+Real.log (2*(B:ℝ))
  let V := 25*C*(B:ℝ)^ε*B*L
  have hs : 0 < s := pow_pos ht _
  have hT : 0 < T := by dsimp [T]; positivity
  have hh (k : ZMod J) (hk : k∈K) : ‖ZMod.dft w k‖*(s:ℝ)^2 ≤ V := by
    obtain ⟨q,u,hq,hq',hu,hθ⟩ := dirichlet_grid_minor J s T hT k hk
    have hqq : q*s^2 ≤ B := (Nat.mul_le_mul_right (s^2) hq').trans
      ((show 16*T*s^2=64*s^5 by dsimp [T]; ring).le.trans hwidth)
    have hMB := (Nat.le_mul_of_pos_right M (pow_pos hs 2)).trans hM
    have hqB := (Nat.le_mul_of_pos_right q (pow_pos hs 2)).trans hqq
    have h := hfour A B M N z y q (((-k).val:ℝ)/J) u hA hMA hMB hMN hcut
      ((pow_pos hs 2).trans hq) hqB hu hθ
    change ‖ZMod.dft (boxOnCycle J A B _) k‖*(s:ℝ)^2 ≤ V
    rw [box_dft,grid_phase]
    refine (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans ?_
    have hb := single_budget_saving B M q s hs hM hq.le hqq
    dsimp only [V,L]
    linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ C*(B:ℝ)^ε by positivity)]
  simpa only [s,Nat.cast_pow,V,L] using hh

-- The complete joint-period contribution through B divided by t to the fourth can be removed
-- from the true weight on minor frequencies with at most B divided by t to the fourth exceptional targets.
theorem chen_joint_period_target_exceptions (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ J A B M N z y t : ℕ, ∀ [NeZero J], ∀ v : ZMod J → ℂ,
    2 ≤ A → 0 < t → M ≤ A → M ≤ N → M*(t^2)^2 ≤ B → 64*(t^2)^5 ≤ B → B ≤ J → N < (z+1)^11 →
    (∑ n, ‖v n‖^2) ≤ B →
    let K := minorGrid J (t^2) (t^2) (2*(4*(t^2)^3))
    let w := boxOnCycle J A B (periodChen A M N z y)
    let bad := Finset.univ.filter (fun m => C*(B:ℝ)^ε*B*(1+Real.log (2*(B:ℝ))) < ‖targetConvolution (freqPart K w) v m‖*(t:ℝ)^2)
    (bad.card:ℝ)*((t:ℝ)^2)^2 ≤ B := by
  obtain ⟨C,hC,hgrid⟩ := joint_period_grid_bound ε hε
  refine ⟨C,hC,?_⟩
  intro J A B M N z y t inst v hA ht hMA hMN hM hwidth hBJ hcut hv K w bad
  let V := C*(B:ℝ)^ε*B*(1+Real.log (2*(B:ℝ)))
  have hB : 0<B := (show 0 < 64*(t^2)^5 by positivity).trans_le hwidth
  have hL : 0 ≤ Real.log (2*(B:ℝ)) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*B by omega))
  have hV : 0<V := by dsimp [V]; positivity
  exact (minor_target_count K w v ((t:ℝ)^2) V (by positivity) hV
    (hgrid J A B M N z y t hA ht hMA hMN hM hwidth hBJ hcut)).trans hv

-- The first possible switched divisor of a rough number has one factor above z and two at least y.
private theorem switched_size {m z y : ℕ} (hm : 0 < m) (hz : z < m.minFac)
    (hn : triplePenalty y m.primeFactorsList ≠ 0) : (z+1)*y^2 ≤ m := by
  obtain ⟨a,b,c,h⟩ : ∃ a b c, m.primeFactorsList=[a,b,c] := by
    have hh := triplePenalty_ne_zero_length y _ hn
    cases he : m.primeFactorsList with
    | nil => simp [he] at hh
    | cons a l =>
      cases l with
      | nil => simp [he] at hh
      | cons b l =>
        cases l with
        | nil => simp [he] at hh
        | cons c l =>
          cases l with
          | nil => exact ⟨a,b,c,rfl⟩
          | cons d l => simp [he] at hh
  have hb : y ≤ b := by by_contra h'; simp [h,triplePenalty,h'] at hn
  have hsort := (Nat.primeFactorsList_sorted m).pairwise
  rw [h] at hsort
  have hbc : b ≤ c := (List.pairwise_cons.mp (List.pairwise_cons.mp hsort).2).1 _ (by simp)
  have ha := Nat.mem_primeFactorsList'.mp (show a∈m.primeFactorsList by simp [h])
  have hza := hz.trans_le (Nat.minFac_le_of_dvd ha.1.two_le ha.2.1)
  have he := Nat.prod_primeFactorsList hm.ne'
  rw [h] at he
  simpa only [sq,List.prod_cons,List.prod_nil,mul_one,mul_assoc,←he] using
    Nat.mul_le_mul (show z+1 ≤ a by omega) (Nat.mul_le_mul hb (hb.trans hbc))

private theorem rough_prefix_sum (m N z y M : ℕ) (hm : 0 < m) (hmN : m ≤ N) (hz : z < m.minFac)
    (hM : 1 ≤ M) (hy : y ≤ M) (hcut : M < (z+1)*y^2) :
    2*(∑ r ∈ m.divisors.filter (fun r => r ≤ M), shiftDiv (chenDivisorInput N z y) r) =
      2-(smallPrimeCount y m:ℝ) := by
  let S := m.divisors.filter (fun r => r ≤ M)
  have hpoint (r : ℕ) (hr : r∈S) : 2*shiftDiv (chenDivisorInput N z y) r =
      (if r=1 then (2:ℝ) else 0)-bandAtom y r := by
    obtain ⟨hd,hR⟩ := Finset.mem_filter.mp hr
    obtain ⟨hdv,_⟩ := Nat.mem_divisors.mp hd
    have hr₀ := Nat.pos_of_dvd_of_pos hdv hm
    by_cases he : r=1
    · subst r
      have hc : shiftDiv (chenDivisorInput N z y) 1 = 1 := by
        rw [shiftDiv,ArithmeticFunction.mul_apply_one]
        simp [chenDivisorInput,ArithmeticFunction.intCoe_apply]
      simp [hc,bandAtom,Nat.not_prime_one]
    have hrough := hz.trans_le (Nat.minFac_le_of_dvd (Nat.minFac_prime he).two_le ((Nat.minFac_dvd r).trans hdv))
    rw [chen_rough_coefficient N z y r (by omega) ((Nat.le_of_dvd hm hdv).trans hmN) hrough]
    have hzero : shiftDiv (switchedTriple y) r=0 := by
      rw [shiftDiv_sum_mul]; apply Finset.sum_eq_zero
      intro d hd'
      have hdvr := (Nat.mem_divisors.mp hd').1
      have hd₀ := Nat.pos_of_dvd_of_pos hdvr hr₀
      by_cases he₁ : d=1
      · simp [switchedTriple,he₁,triplePenalty]
      have hdrough := hrough.trans_le (Nat.minFac_le_of_dvd (Nat.minFac_prime he₁).two_le ((Nat.minFac_dvd d).trans hdvr))
      have hn : triplePenalty y d.primeFactorsList=0 := by
        by_contra hn
        exact (not_lt_of_ge ((switched_size hd₀ hdrough hn).trans ((Nat.le_of_dvd hr₀ hdvr).trans hR))) hcut
      simp [switchedTriple,hn]
    simp [hzero,he]
  have h1 : 1∈S := Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hm.ne',hM⟩
  have hband : (∑ r ∈ S, bandAtom y r) = smallPrimeCount y m := by
    have hsub : S ⊆ m.divisors := Finset.filter_subset _ _
    rw [Finset.sum_subset hsub]
    · rw [←ArithmeticFunction.coe_mul_zeta_apply,bandAtom_sum]
    · intro r hr hnr
      have hlarge : ¬r ≤ M := fun hh => hnr (Finset.mem_filter.mpr ⟨hr,hh⟩)
      simp [bandAtom,show ¬r < y by omega]
  change 2*(∑ r ∈ S, _) = _
  rw [Finset.mul_sum,Finset.sum_congr rfl hpoint,Finset.sum_sub_distrib,hband]
  simp [h1]

private theorem prime_period_basis (A M p : ℕ) (hp : p.Prime) (hMp : M < p) (b : ℕ → ℂ) :
    periodSum M (fun d => (lambdaDiv A d:ℂ)) b p =
      (Real.log (A:ℝ):ℂ)*∑ r ∈ (p+2).divisors.filter (fun r => r ≤ M), b r := by
  rw [small_period_exact M p hp.pos,Finset.sum_filter,divisorPairs,Finset.sum_product,hp.divisors]
  rw [Finset.sum_insert (by simpa using hp.ne_one.symm),Finset.sum_singleton]
  have hzero (r : ℕ) (hr : r∈(p+2).divisors) : ¬p.lcm r ≤ M := by
    have hL := Nat.lcm_pos hp.pos (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hr).1 (by omega : 0 < p+2))
    exact not_le.mpr (hMp.trans_le (Nat.le_of_dvd hL (Nat.dvd_lcm_left _ _)))
  have hh := Finset.sum_eq_zero (s := (p+2).divisors) (fun r hr =>
    show (if p.lcm r ≤ M then (lambdaDiv A p:ℂ)*b r else 0)=0 by simp [hzero r hr])
  simp only [Nat.lcm_one_left,hh,add_zero,Finset.mul_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hr : r ≤ M <;> simp [hr,lambdaDiv]

-- On rough shifted primes the entire long-period correction reduces to the actual switched triple
-- and the change in the logarithm across the summand interval.
theorem chen_joint_period_at_prime (A M N z y p : ℕ) (hp : p.Prime) (hMp : M < p) (hM : 1 ≤ M)
    (hpN : p+2 ≤ N) (hz : z < (p+2).minFac) (hy : y ≤ M) (hcut : M < (z+1)*y^2) :
    2*(Real.log (p:ℝ):ℂ)*periodChen A M N z y p =
      (Real.log (A:ℝ):ℂ)*(2*(shiftedChenWeight N z y p:ℂ)+(triplePenalty y (p+2).primeFactorsList:ℂ)) := by
  let b (r : ℕ) := (shiftDiv (chenDivisorInput N z y) r:ℂ)
  have he := prime_period_basis A M p hp hMp b
  have hsum := rough_prefix_sum (p+2) N z y M (by omega) hpN hz hM hy hcut
  have hc := congrArg ((↑) : ℝ → ℂ) hsum
  simp only [Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_sum,Complex.ofReal_sub,Complex.ofReal_natCast] at hc
  have hw : 2*(shiftedChenWeight N z y p:ℂ)+(triplePenalty y (p+2).primeFactorsList:ℂ) =
      2-(smallPrimeCount y (p+2):ℂ) := by
    simp only [shiftedChenWeight,hpN,hz,and_self,↓reduceIte,Complex.ofReal_sub,Complex.ofReal_one,
      Complex.ofReal_div,Complex.ofReal_ofNat,Nat.cast_add,Complex.ofReal_add,Complex.ofReal_natCast]; ring
  have hl := Real.log_pos (by exact_mod_cast hp.one_lt : 1 < (p:ℝ))
  rw [periodChen,he,hw,←hc]
  dsimp only [b]
  rw [Complex.ofReal_inv]
  have hlog : ((Real.log (p:ℝ):ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl.ne'
  field_simp [hlog]

private theorem small_prime_coefficient (N z y p d : ℕ) (hp : p.Prime) (hpz : p ≤ z) (hd : 0 < d) :
    shiftDiv (chenDivisorInput N z y) (p*d) =
      if p ∣ d then 0 else -shiftDiv (chenDivisorInput N z y) d := by
  by_cases hpd : p ∣ d
  · simp only [hpd,↓reduceIte]
    rw [shiftDiv_sum_mul]
    apply Finset.sum_eq_zero
    intro k hk
    have hdiv := (Nat.mem_divisors.mp hk).1
    have hk₀ := Nat.pos_of_dvd_of_pos hdiv (Nat.mul_pos hp.pos hd)
    by_cases hpk : p ∣ k
    · have hk₂ := hp.two_le.trans (Nat.le_of_dvd hk₀ hpk)
      have hback : k-2+2=k := by omega
      have hsmall := (Nat.minFac_le_of_dvd hp.two_le hpk).trans hpz
      simp [chenDivisorInput,show k ≠ 1 by omega,hk₂,shiftedChenWeight,hback,not_lt.mpr hsmall]
    · have hc := (hp.coprime_iff_not_dvd.mpr hpk).mul_left (hp.coprime_iff_not_dvd.mpr hpk)
      have hsq : p*p ∣ k*(p*d/k) := by
        rw [Nat.mul_div_cancel' hdiv]
        exact Nat.mul_dvd_mul_left p hpd
      have hn := ArithmeticFunction.moebius_eq_zero_of_not_squarefree
        (fun h => Nat.squarefree_iff_prime_squarefree.mp h p hp (hc.dvd_of_dvd_mul_left hsq))
      simp [hn]
  · simp only [hpd,↓reduceIte]
    rw [chen_shift_smooth_factor N z y p d hp.pos hd (hp.coprime_iff_not_dvd.mpr hpd)]
    · simp [ArithmeticFunction.moebius_apply_prime hp]
    · intro r hr
      have he := (Nat.prime_dvd_prime_iff_eq (Nat.mem_primeFactors.mp hr).1 hp).mp (Nat.mem_primeFactors.mp hr).2.1
      simpa only [he] using hpz

-- A single small prime divisor cancels every pair lying on the same side of the cutoff.
theorem chen_nonrough_boundary (N z y m M p : ℕ) (hm : 0 < m) (hp : p.Prime) (hpz : p ≤ z) (hpm : p ∣ m) :
    let C := shiftDiv (chenDivisorInput N z y)
    let S := m.divisors.filter (fun r => r ≤ M)
    (∑ r ∈ S, C r) = ∑ r ∈ S.filter (fun r => ¬p ∣ r ∧ M < p*r), C r := by
  classical
  intro C S
  let U := S.filter (fun r => ¬p ∣ r)
  let V := S.filter (fun r => p ∣ r)
  let W := U.filter (fun r => p*r ≤ M)
  let f (r : ℕ) := p*r
  have hi : Set.InjOn f (W:Set ℕ) := fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h
  have hsub : W.image f ⊆ V := by
    apply Finset.image_subset_iff.mpr
    intro r hr
    obtain ⟨hu,hM⟩ := Finset.mem_filter.mp hr
    obtain ⟨hs,hp'⟩ := Finset.mem_filter.mp hu
    have hd := (Nat.mem_divisors.mp (Finset.mem_filter.mp hs).1).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨(hp.coprime_iff_not_dvd.mpr hp').mul_dvd_of_dvd_of_dvd hpm hd,hm.ne'⟩,hM⟩,dvd_mul_right _ _⟩
  have hzero (r : ℕ) (hr : r∈V) (hnot : r∉W.image f) : C r=0 := by
    obtain ⟨hs,hdv⟩ := Finset.mem_filter.mp hr
    obtain ⟨hd,hM⟩ := Finset.mem_filter.mp hs
    have hrd := (Nat.mem_divisors.mp hd).1
    obtain ⟨d,rfl⟩ := hdv
    have hd₀ := Nat.pos_of_dvd_of_pos ((dvd_mul_left d p).trans hrd) hm
    have hpd : p ∣ d := by
      by_contra h'
      apply hnot
      apply Finset.mem_image.mpr
      refine ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_,h'⟩,hM⟩,rfl⟩
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_left d p).trans hrd,hm.ne'⟩,
        (Nat.le_mul_of_pos_left d hp.pos).trans hM⟩
    simp [C,small_prime_coefficient N z y p d hp hpz hd₀,hpd]
  have hneg : (∑ r ∈ V, C r) = -(∑ r ∈ W, C r) := by
    rw [←Finset.sum_subset hsub hzero,Finset.sum_image hi,←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    obtain ⟨hu,_⟩ := Finset.mem_filter.mp hd
    obtain ⟨hs,hp'⟩ := Finset.mem_filter.mp hu
    have hd₀ := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (Finset.mem_filter.mp hs).1).1 hm
    simp [C,f,small_prime_coefficient N z y p d hp hpz hd₀,hp']
  have hs := Finset.sum_filter_add_sum_filter_not S (fun r => p ∣ r) C
  change (∑ r ∈ V, C r)+(∑ r ∈ U, C r) = _ at hs
  have hu := Finset.sum_filter_add_sum_filter_not U (fun r => p*r ≤ M) C
  change (∑ r ∈ W, C r)+_ = _ at hu
  rw [←hs,hneg,←hu]
  simp only [U,Finset.filter_filter,not_le]
  ring

-- On every prime in the box the discarded shifted information consists of a switched triple
-- on rough shifts or a single divisor boundary on the least small-prime progression.
theorem chen_joint_period_prime_correction (A M N z y p : ℕ) (hp : p.Prime) (hMp : M < p) (hM : 1 ≤ M)
    (hpN : p+2 ≤ N) (hy : y ≤ M) (hcut : M < (z+1)*y^2) :
    let m := p+2
    let a := m.minFac
    let U := m.divisors.filter (fun r => r ≤ M)
    let e : ℂ := if z < a then (triplePenalty y m.primeFactorsList:ℂ) else
      2*∑ r ∈ U.filter (fun r => ¬a ∣ r ∧ M < a*r), (shiftDiv (chenDivisorInput N z y) r:ℂ)
    2*(Real.log (p:ℝ):ℂ)*periodChen A M N z y p =
      (Real.log (A:ℝ):ℂ)*(2*(shiftedChenWeight N z y p:ℂ)+e) := by
  classical
  intro m a U e
  by_cases hz : z < a
  · simpa only [e,hz,↓reduceIte] using chen_joint_period_at_prime A M N z y p hp hMp hM hpN hz hy hcut
  · have hm : 0 < m := by dsimp [m]; omega
    have hprime : a.Prime := Nat.minFac_prime (show m ≠ 1 by dsimp [m]; omega)
    have hbound := chen_nonrough_boundary N z y m M a hm hprime (le_of_not_gt hz) (Nat.minFac_dvd m)
    have hb := congrArg ((↑) : ℝ→ℂ) hbound
    simp only [Complex.ofReal_sum] at hb
    have hg : shiftedChenWeight N z y p=0 := by
      simp [shiftedChenWeight,show ¬z < (p+2).minFac from hz]
    have he := prime_period_basis A M p hp hMp (fun r => (shiftDiv (chenDivisorInput N z y) r:ℂ))
    have hl := Real.log_pos (by exact_mod_cast hp.one_lt : 1 < (p:ℝ))
    rw [periodChen,he,hg]
    simp only [e,hz,↓reduceIte,Complex.ofReal_zero,mul_zero,zero_add]
    rw [←hb]
    dsimp only [m,U]
    rw [Complex.ofReal_inv]
    have hlog : ((Real.log (p:ℝ):ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl.ne'
    field_simp [hlog]

-- One pair of cutoffs serves the entire target window, including its shortest admissible length.
-- The switched term vanishes and the two-divisor bound still controls the true negative weight.
theorem chen_fifth_root_window : ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ H : ℕ, X ≤ H^2 → H ≤ X →
    ∃ z w : ℕ, 4 ≤ w ∧ w ≤ z ∧ 2*X+2 < (w+1)^32600 ∧ z^2*w^4 ≤ H ∧ 64*w^10 ≤ H ∧
    (∀ A p : ℕ, p.Prime → z^2 < p → p+2 ≤ 2*X+2 → z < (p+2).minFac →
      (Real.log (p:ℝ):ℂ)*periodChen A (z^2) (2*X+2) z (z^2) p =
        (Real.log (A:ℝ):ℂ)*(shiftedChenWeight (2*X+2) z (z^2) p:ℂ)) ∧
    (∀ p : ℕ, shiftedChenWeight (2*X+2) z (z^2) p =
      if p+2 ≤ 2*X+2 ∧ z < (p+2).minFac then 1-(smallPrimeCount (z^2) (p+2):ℝ)/2 else 0) ∧
    ∀ n ∈ exceptions X H,
      4*(∑ a ∈ siftedResidues n w, negativeChen (2*X+2) z (z^2) a) ≤ ((n+2:ℕ):ℝ)*pairSieveDensity n w ∧
      ∀ (A : ℕ) (c : ℝ), A+H ≤ n → 0 ≤ c →
      let M := sieveModel w c
      let e (p : ℕ) := (if p+2 ≤ 2*X+2 ∧ z < (p+2).minFac then
        normalizedLambda p*(1-(smallPrimeCount (z^2) (p+2):ℝ)/2) else 0)-M p
      c^2*(((H+1:ℕ):ℝ)/(400000*(1+4*Real.log w)^4)) - (1+c)*(340*(H/w):ℕ) ≤
        -(boxMix n A H e chenIndicator + boxMix n A H M e) := by
  classical
  obtain ⟨Z,hZ⟩ := chen_negative_pair_budget_two
  let T := max Z (4^6520)
  refine ⟨T^5,?_⟩
  intro X hX H hH hHX
  let u := Nat.nthRoot 5 (2*X+2)
  let w := Nat.nthRoot 6520 u
  let z := u+1
  have huT : T ≤ u := (Nat.le_nthRoot_iff (by decide : 5≠0)).mpr (hX.trans (by omega))
  have hw : 4 ≤ w := (Nat.le_nthRoot_iff (by decide : 6520≠0)).mpr ((le_max_right Z _).trans huT)
  have hu5 : u^5 ≤ 2*X+2 := Nat.pow_nthRoot_le (.inl (by decide))
  have hN : 2*X+2 < z^5 := Nat.lt_pow_nthRoot_add_one (by decide) _
  have hw6 : w^6520 ≤ u := Nat.pow_nthRoot_le (n:=6520) (a:=u) (.inl (by decide : (6520:ℕ)≠0))
  have hpow {k : ℕ} (hk : k ≤ 6520) : w^k ≤ u := (Nat.pow_le_pow_right (by omega : 0 < w) hk).trans hw6
  have hwu : w ≤ u := by simpa only [pow_one] using hpow (by decide : 1 ≤ 6520)
  have hu : 4 ≤ u := hw.trans hwu
  have hZz : Z ≤ z := (le_max_left Z _).trans (huT.trans (Nat.le_succ _))
  have h64 : 64 ≤ w^3260 := calc
    64 = 4^3 := by decide
    _ ≤ w^3 := Nat.pow_le_pow_left hw _
    _ ≤ w^3260 := Nat.pow_le_pow_right (by omega) (by decide)
  have h64w : 64*w^3260 ≤ u := (Nat.mul_le_mul_right _ h64).trans
    ((show w^3260*w^3260=w^6520 by rw [←pow_add]).le.trans hw6)
  have h16 : z^4 ≤ 16*u^4 := (Nat.pow_le_pow_left (show z ≤ 2*u by dsimp [z]; omega) 4).trans_eq (by ring)
  have hs : z^4*w^3260 ≤ X := by
    have hp := Nat.mul_le_mul_right (w^3260) h16
    have hq := Nat.mul_le_mul_left (u^4) h64w
    have h4 : 4*(z^4*w^3260) ≤ u^5 := by nlinarith only [hp,hq]
    have hXp : 1 ≤ X := by nlinarith [hu5,show 4^5 ≤ u^5 from Nat.pow_le_pow_left hu 5]
    omega
  have hu2 : u^2 ≤ X := by
    have h4 : 4*u^2 ≤ u^5 := calc
      _ ≤ u^3*u^2 := Nat.mul_le_mul_right _ (hu.trans (by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < u) (by decide : 1≤3)))
      _ = _ := by ring
    have hXp : 1 ≤ X := by nlinarith [hu5,show 4^5 ≤ u^5 from Nat.pow_le_pow_left hu 5]
    omega
  have huH : u ≤ H := by_contra fun h => (not_lt_of_ge (hu2.trans hH)) (Nat.pow_lt_pow_left (by omega : H < u) (by decide))
  have hwz : w ≤ z := hwu.trans (Nat.le_succ _)
  have hz : 1 ≤ z := by dsimp [z]; omega
  have hcut : 2*X+2 < (z+1)*(z^2)^2 := hN.trans_le (by nlinarith only [Nat.zero_le (z^4)])
  have h1 : 2*X+2 < (z+1)*(z^2)^3 := hcut.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity : 0 < z^2) (by decide)))
  have h2 : 2*X+2 < (z+1)^11 := hN.trans_le ((Nat.pow_le_pow_left (Nat.le_succ z) 5).trans (Nat.pow_le_pow_right (by omega) (by decide)))
  have hL : 2*X+2 < (w+1)^32600 := by
    have h := Nat.lt_pow_nthRoot_add_one (by decide : 6520≠0) u
    change u < (w+1)^6520 at h
    have h' := Nat.pow_le_pow_left (show z ≤ (w+1)^6520 from h) 5
    exact hN.trans_le (by simpa only [←pow_mul] using h')
  have hweight (p : ℕ) : shiftedChenWeight (2*X+2) z (z^2) p =
      if p+2 ≤ 2*X+2 ∧ z < (p+2).minFac then 1-(smallPrimeCount (z^2) (p+2):ℝ)/2 else 0 := by
    by_cases h : p+2 ≤ 2*X+2 ∧ z < (p+2).minFac
    · have hzero : triplePenalty (z^2) (p+2).primeFactorsList=0 := by
        by_contra hne
        exact (not_lt_of_ge ((switched_size (by omega : 0 < p+2) h.2 hne).trans h.1)) hcut
      simp [shiftedChenWeight,h,hzero]
    · simp only [shiftedChenWeight,h,↓reduceIte]
  have hperiod : z^2*w^4 ≤ H := by
    have hs' := (Nat.mul_le_mul_left (z^4) (Nat.pow_le_pow_right (by omega : 0<w) (by decide : 8≤3260))).trans hs
    have hsq : (z^2*w^4)^2 ≤ H^2 := by
      rw [show (z^2*w^4)^2=z^4*w^8 by ring]; exact hs'.trans hH
    exact by_contra fun h => (not_lt_of_ge hsq) (Nat.pow_lt_pow_left (by omega) (by decide))
  have hwidth : 64*w^10 ≤ H := calc
    _ ≤ w^3*w^10 := Nat.mul_le_mul_right _ (by simpa using (Nat.pow_le_pow_left hw 3))
    _ = w^13 := by ring
    _ ≤ H := (hpow (by decide : 13≤6520)).trans huH
  have hprime (A p : ℕ) (hp : p.Prime) (hpM : z^2 < p) (hpN : p+2 ≤ 2*X+2) (hr : z < (p+2).minFac) :
      (Real.log (p:ℝ):ℂ)*periodChen A (z^2) (2*X+2) z (z^2) p =
        (Real.log (A:ℝ):ℂ)*(shiftedChenWeight (2*X+2) z (z^2) p:ℂ) := by
    have hm : z^2 < (z+1)*(z^2)^2 := by
      have hs₀ : 0 < (z^2)^2 := by positivity
      calc
        z^2 ≤ (z^2)^2 := by simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < z^2 by positivity) (by decide : 1≤2)
        _ < (z+1)*(z^2)^2 := by nlinarith only [Nat.mul_pos (show 0 < z by omega) hs₀]
    have h := chen_joint_period_at_prime A (z^2) (2*X+2) z (z^2) p hp hpM (one_le_pow₀ hz) hpN hr le_rfl hm
    have hzero : triplePenalty (z^2) (p+2).primeFactorsList=0 := by
      by_contra hn
      exact (not_lt_of_ge ((switched_size (by omega : 0 < p+2) hr hn).trans hpN)) hcut
    simp only [hzero,Nat.cast_zero,add_zero] at h
    linear_combination h / 2
  refine ⟨z,w,hw,hwz,hL,hperiod,hwidth,hprime,hweight,?_⟩
  intro n hn
  obtain ⟨hnI,hn6,_⟩ := Finset.mem_filter.mp hn
  have hnX := (Finset.mem_Icc.mp hnI).1
  refine ⟨hZ z hZz w n (2*X+2) hw hwz hn6 (hs.trans hnX),?_⟩
  intro A c hA hc M e
  have he (p : ℕ) : normalizedLambda p*shiftedChenWeight (2*X+2) z (z^2) p-M p = e p := by
    rw [hweight]; dsimp only [e]; split <;> simp
  have hb := exception_mangoldt_box_deficit X H n A H (2*X+2) z (z^2) w w c hn hA hw
    ((hpow (by decide : 4000≤6520)).trans (huH.trans (Nat.le_succ _))) hc (by omega) hwz
    ((hpow (by decide : 4≤6520)).trans huH) (by nlinarith only [hH,hu2,show 4^2 ≤ u^2 from Nat.pow_le_pow_left hu 2]) h1 h2
  change _ ≤ -(boxMix n A H (fun p => normalizedLambda p*shiftedChenWeight (2*X+2) z (z^2) p-M p) chenIndicator + boxMix n A H M (fun p => normalizedLambda p*shiftedChenWeight (2*X+2) z (z^2) p-M p)) at hb
  simpa only [he] using hb

-- Each companion only uses arguments that can occur in an actual sum in this target window.
private def reflectedCompanion {J : ℕ} [NeZero J] (X A B : ℕ) (g : ℕ → ℂ) (k : ZMod J) : ℂ :=
  if X < k.val+A+B ∧ k.val+A < X+B then g k.val else 0

private theorem reflected_energy {J : ℕ} [NeZero J] (X A B : ℕ) (g : ℕ → ℂ)
    (hg : ∀ q, ‖g q‖ ≤ 1) : (∑ k, ‖reflectedCompanion X A B g (k:ZMod J)‖^2) ≤ 2*(B:ℝ) := by
  classical
  let S := Finset.univ.filter (fun k : ZMod J => X < k.val+A+B ∧ k.val+A < X+B)
  have hc : S.card ≤ (Finset.range (2*B)).card := by
    apply Finset.card_le_card_of_injOn (fun k : ZMod J => k.val+A+B-X)
    · intro k hk
      have := (Finset.mem_filter.mp hk).2
      exact Finset.mem_range.mpr (show k.val+A+B-X < 2*B by omega)
    · intro k hk l hl he
      have h₁ := (Finset.mem_filter.mp hk).2
      have h₂ := (Finset.mem_filter.mp hl).2
      exact ZMod.val_injective J (by dsimp at he; omega)
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun k _ =>
    show ‖reflectedCompanion X A B g k‖^2 ≤ (if k∈S then (1:ℝ) else 0) by
      by_cases h : X < k.val+A+B ∧ k.val+A < X+B
      · simpa only [reflectedCompanion,h,↓reduceIte,S,Finset.mem_filter,Finset.mem_univ,true_and,one_pow] using
          (pow_le_pow_left₀ (norm_nonneg _) (hg k.val) 2)
      · simp [reflectedCompanion,S,h])
  have hc' : (S.card:ℝ) ≤ 2*B := by exact_mod_cast (by simpa using hc : S.card ≤ 2*B)
  simpa [S] using hb.trans (show (∑ k : ZMod J, if k∈S then (1:ℝ) else 0) ≤ 2*B by simpa using hc')

private theorem reflected_box_exact {J : ℕ} [NeZero J] (X A B n : ℕ) (f g : ℕ → ℂ)
    (hn : n ∈ Finset.Ico X (X+B)) (hJ : X+2*B ≤ J) :
    targetConvolution (boxOnCycle J A B f) (reflectedCompanion X A B g) (n:ZMod J) =
      ∑ i ∈ Finset.range B, if A+i ≤ n then f (A+i)*g (n-(A+i)) else 0 := by
  classical
  obtain ⟨hn₁,hn₂⟩ := Finset.mem_Ico.mp hn
  simp only [targetConvolution,boxOnCycle,Finset.sum_mul,ite_mul,zero_mul,Finset.sum_comm (s:=Finset.univ) (t:=Finset.range B)]
  apply Finset.sum_congr rfl
  intro i hi
  have hiB := Finset.mem_range.mp hi
  rw [Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ _)]
  by_cases ha : A+i ≤ n
  · have hnq : n-(A+i) < J := by omega
    have he : (n:ZMod J)-((A+i:ℕ):ZMod J) = ((n-(A+i):ℕ):ZMod J) := (Nat.cast_sub ha).symm
    rw [he]
    simp only [ha,reflectedCompanion,ZMod.val_natCast_of_lt hnq,show X < n-(A+i)+A+B by omega,show n-(A+i)+A < X+B by omega,and_self,↓reduceIte]
  · let k := (n:ZMod J)-((A+i:ℕ):ZMod J)
    have hnot : ¬(X < k.val+A+B ∧ k.val+A < X+B) := by
      rintro ⟨_,hsmall⟩
      have hlt : k.val+(A+i) < J := by omega
      have he : ((k.val+(A+i):ℕ):ZMod J) = (n:ZMod J) := by
        rw [Nat.cast_add,ZMod.natCast_zmod_val]; dsimp only [k]; abel
      have hnat := congrArg ZMod.val he
      rw [ZMod.val_natCast_of_lt hlt,ZMod.val_natCast_of_lt (show n<J by omega)] at hnat
      omega
    change f (A+i)*reflectedCompanion X A B g k = _
    rw [reflectedCompanion,ite_eq_right hnot,mul_zero,ite_eq_right ha]

-- The second moment is summed before discarding targets. Its bound has no loss in the
-- number of summand blocks after normalizing by their total length.
theorem chen_joint_period_full_window (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ J X B M N z y t : ℕ, ∀ [NeZero J], ∀ S : Finset ℕ, ∀ g : ℕ → ℂ,
    (∀ q, ‖g q‖≤1) → (∀ A ∈ S, 2≤A ∧ M≤A) → 0<t → M≤N → M*(t^2)^2≤B →
    64*(t^2)^5≤B → X+2*B≤J → N<(z+1)^11 →
    let K := minorGrid J (t^2) (t^2) (2*(4*(t^2)^3))
    let P A := boxOnCycle J A B (periodChen A M N z y)
    let W A := reflectedCompanion (J:=J) X A B g
    let V := C*(B:ℝ)^ε*B*(1+Real.log (2*(B:ℝ)))
    let bad := (Finset.Ico X (X+B)).filter (fun n =>
      S.card*V < ‖(∑ A ∈ S, ∑ i ∈ Finset.range B, if A+i ≤ n then periodChen A M N z y (A+i)*g (n-(A+i)) else 0) -
        ∑ A ∈ S, targetConvolution (freqPart Kᶜ (P A)) (W A) (n:ZMod J)‖*(t:ℝ)^2)
    (bad.card:ℝ)*(t:ℝ)^4 ≤ 2*(B:ℝ) := by
  classical
  obtain ⟨C,hC,hgrid⟩ := joint_period_grid_bound ε hε
  refine ⟨C,hC,?_⟩
  intro J X B M N z y t inst S g hg hS ht hMN hM hw hJ hcut K P W V bad
  let F A := targetConvolution (freqPart K (P A)) (W A)
  let s := (t:ℝ)^2
  have hB : 0<B := (show 0 < 64*(t^2)^5 by positivity).trans_le hw
  have hL : 0 ≤ Real.log (2*(B:ℝ)) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*B by omega))
  have hV : 0<V := by dsimp [V]; positivity
  have hs : 0<s := by dsimp [s]; positivity
  have hlocal (A : ℕ) (hA : A∈S) : (∑ k, ‖F A k‖^2)*s^4 ≤ V^2*(2*B) := by
    have h := minor_target_energy K (P A) (W A) s V
      (hgrid J A B M N z y t (hS A hA).1 ht (hS A hA).2 hMN hM hw (by omega) hcut)
    exact h.trans (mul_le_mul_of_nonneg_left (reflected_energy (J:=J) X A B g hg) (sq_nonneg V))
  have heq (n : ℕ) (hn : n ∈ Finset.Ico X (X+B)) :
      (∑ A ∈ S, ∑ i ∈ Finset.range B, if A+i ≤ n then periodChen A M N z y (A+i)*g (n-(A+i)) else 0) -
        (∑ A ∈ S, targetConvolution (freqPart Kᶜ (P A)) (W A) (n:ZMod J)) = ∑ A ∈ S, F A (n:ZMod J) := by
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro A _
    rw [←reflected_box_exact (J:=J) X A B n _ g hn hJ]
    change targetConvolution (P A) (W A) _ - _ = _
    have hsplit := freqPart_add_compl K (P A)
    have hlin := congrArg (fun f => targetConvolution f (W A) (n:ZMod J)) hsplit
    simp only [targetConvolution,Pi.add_apply,add_mul,Finset.sum_add_distrib] at hlin
    change _ - _ = targetConvolution (freqPart K (P A)) (W A) _
    exact sub_eq_iff_eq_add.mpr hlin.symm
  have hlarge (n : ℕ) (hn : n∈bad) :
      (S.card:ℝ)^2*V^2 ≤ ((S.card:ℝ)*∑ A ∈ S, ‖F A (n:ZMod J)‖^2)*s^2 := by
    obtain ⟨hni,hh⟩ := Finset.mem_filter.mp hn
    rw [heq n hni] at hh
    have hsum := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S (fun A => F A (n:ZMod J))) 2).trans
      (sq_sum_le_card_mul_sum_sq (s:=S) (f:=fun A => ‖F A (n:ZMod J)‖))
    have hsq : (S.card:ℝ)^2*V^2 ≤ ‖∑ A ∈ S, F A (n:ZMod J)‖^2*s^2 := by
      have hh' : (S.card:ℝ)*V ≤ ‖∑ A ∈ S, F A (n:ZMod J)‖*s := hh.le
      simpa only [mul_pow] using pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hV.le) hh' 2
    exact hsq.trans (mul_le_mul_of_nonneg_right hsum (sq_nonneg s))
  have hpair (A : ℕ) (hA : A∈S) : (∑ n ∈ bad, ‖F A (n:ZMod J)‖^2)*s^4 ≤ V^2*(2*B) := by
    have hinj : Set.InjOn (fun n : ℕ => (n:ZMod J)) (bad : Set ℕ) := by
      intro a ha b hb he
      have h₁ := (Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1).2
      have h₂ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hb).1).2
      simpa only [ZMod.val_natCast_of_lt (show a<J by omega),ZMod.val_natCast_of_lt (show b<J by omega)] using congrArg ZMod.val he
    rw [←Finset.sum_image (f:=fun k => ‖F A k‖^2) hinj]
    exact (mul_le_mul_of_nonneg_right (Finset.sum_le_univ_sum_of_nonneg (fun k : ZMod J => sq_nonneg ‖F A k‖)) (by positivity)).trans (hlocal A hA)
  by_cases hc : S.card=0
  · have hS₀ := Finset.card_eq_zero.mp hc
    simp [bad,hS₀]
  have hc₀ : 0 < (S.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hc
  have h₁ := Finset.sum_le_sum hlarge
  simp only [Finset.sum_const,nsmul_eq_mul,←Finset.sum_mul,←Finset.mul_sum] at h₁
  rw [Finset.sum_comm (s:=bad) (t:=S)] at h₁
  have h₂ := Finset.sum_le_sum hpair
  simp only [Finset.sum_const,nsmul_eq_mul,←Finset.sum_mul] at h₂
  have h := mul_le_mul_of_nonneg_right h₁ (sq_nonneg s)
  rw [show (t:ℝ)^4=s^2 by dsimp [s]; ring]
  apply le_of_mul_le_mul_left (a:=(S.card:ℝ)^2*V^2) _ (by positivity)
  change _*((bad.card:ℝ)*s^2) ≤ _
  linarith only [h,mul_le_mul_of_nonneg_left h₂ hc₀.le]

-- The normalized second von Mangoldt function stays between zero and one.
private noncomputable def secondMangoldt (m : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt m * Real.log m +
    ∑ d ∈ m.divisors, ArithmeticFunction.vonMangoldt d * ArithmeticFunction.vonMangoldt (m/d)

private theorem second_bounds {m : ℕ} (hm : 0 < m) :
    0 ≤ secondMangoldt m ∧ secondMangoldt m ≤ (Real.log m)^2 := by
  let L := ArithmeticFunction.vonMangoldt
  have hp (d : ℕ) : 0 ≤ L d := ArithmeticFunction.vonMangoldt_nonneg
  have hlog := Real.log_natCast_nonneg m
  have hmD := Nat.mem_divisors_self m hm.ne'
  have hs := Finset.add_sum_erase m.divisors (fun d => L d*L (m/d)) hmD
  have ht := Finset.add_sum_erase m.divisors (fun d => L d*Real.log m) hmD
  have hpoint (d : ℕ) (hd : d ∈ m.divisors.erase m) : L d*L (m/d) ≤ L d*Real.log m := by
    have hdv := (Nat.mem_divisors.mp (Finset.mem_erase.mp hd).2).1
    have hd₀ := Nat.pos_of_dvd_of_pos hdv hm
    have hq := Nat.div_pos (Nat.le_of_dvd hm hdv) hd₀
    exact mul_le_mul_of_nonneg_left (ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast hq) (by exact_mod_cast Nat.div_le_self m d))) (hp d)
  have hzero : L (m/m)=0 := by simp [L,Nat.div_self hm]
  rw [hzero,mul_zero,zero_add] at hs
  have htotal : (∑ d ∈ m.divisors, L d*Real.log m)=(Real.log m)^2 := by
    rw [←Finset.sum_mul,ArithmeticFunction.vonMangoldt_sum,sq]
  change 0 ≤ L m*Real.log m + ∑ d ∈ m.divisors, L d*L (m/d) ∧ _
  refine ⟨add_nonneg (mul_nonneg (hp m) hlog) (Finset.sum_nonneg fun d _ => mul_nonneg (hp d) (hp _)),?_⟩
  change L m*Real.log m + ∑ d ∈ m.divisors, L d*L (m/d) ≤ _
  rw [←hs,←htotal,←ht]
  exact add_le_add le_rfl (Finset.sum_le_sum hpoint)

private theorem second_detects {m : ℕ} (hs : Squarefree m)
    (hpos : 0 < secondMangoldt m) : m.primeFactorsList.length ≤ 2 := by
  by_cases hpr : IsPrimePow m
  · have hp := Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hs,hpr⟩
    simp [Nat.primeFactorsList_prime hp]
  have he := ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpr
  simp only [secondMangoldt,he,zero_mul,zero_add] at hpos
  obtain ⟨d,hd,hp⟩ := (Finset.sum_pos_iff_of_nonneg (fun d _ => mul_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n:=d)) (ArithmeticFunction.vonMangoldt_nonneg (n:=m/d)))).mp hpos
  have hdf := (Nat.mem_divisors.mp hd).1
  have hd₀ := pos_of_mul_pos_left hp (ArithmeticFunction.vonMangoldt_nonneg (n:=m/d))
  have hq₀ := pos_of_mul_pos_right hp (ArithmeticFunction.vonMangoldt_nonneg (n:=d))
  have hdpr := Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hs.squarefree_of_dvd hdf,ArithmeticFunction.vonMangoldt_pos_iff.mp hd₀⟩
  have hqpr := Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hs.squarefree_of_dvd (Nat.div_dvd_of_dvd hdf),ArithmeticFunction.vonMangoldt_pos_iff.mp hq₀⟩
  have h := (Nat.perm_primeFactorsList_mul hdpr.ne_zero hqpr.ne_zero).length_eq
  rw [Nat.mul_div_cancel' hdf,Nat.primeFactorsList_prime hdpr,Nat.primeFactorsList_prime hqpr] at h
  exact (show m.primeFactorsList.length=2 from h).le

-- The positive shifted weight has an exact divisor expansion; it needs no choice of a sieve cutoff.
private noncomputable def logTwist (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => f n*Real.log n,by simp⟩

private theorem logTwist_mul (f g : ArithmeticFunction ℝ) :
    logTwist (f*g) = logTwist f*g + f*logTwist g := by
  ext n
  change (∑ v ∈ n.divisorsAntidiagonal, f v.1*g v.2)*Real.log n =
    (∑ v ∈ n.divisorsAntidiagonal, (f v.1*Real.log v.1)*g v.2) +
      ∑ v ∈ n.divisorsAntidiagonal, f v.1*(g v.2*Real.log v.2)
  rw [Finset.sum_mul,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v hv
  obtain ⟨he,hn⟩ := Nat.mem_divisorsAntidiagonal.mp hv
  have h₀ : v.1*v.2≠0 := he ▸ hn
  have hl : Real.log (n:ℝ) = Real.log v.1+Real.log v.2 := by
    rw [←he,Nat.cast_mul,Real.log_mul (by exact_mod_cast left_ne_zero_of_mul h₀) (by exact_mod_cast right_ne_zero_of_mul h₀)]
  rw [hl]
  ring

open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius in
theorem second_mangoldt_divisors (m : ℕ) :
    secondMangoldt m = ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d:ℝ)*(Real.log ((m/d:ℕ):ℝ))^2 := by
  let L := ArithmeticFunction.vonMangoldt
  have hz : logTwist (ζ : ArithmeticFunction ℝ)=ArithmeticFunction.log := by
    ext n
    by_cases h : n=0
    · subst n; simp
    · change ((ζ n:ℕ):ℝ)*Real.log n=Real.log n
      simp [ArithmeticFunction.zeta_apply_ne h]
  have h := congrArg logTwist ArithmeticFunction.vonMangoldt_mul_zeta
  rw [logTwist_mul,hz] at h
  have he : (logTwist L+L*L)*(ζ : ArithmeticFunction ℝ)=logTwist ArithmeticFunction.log := by
    rw [add_mul,mul_assoc,show L*(ζ : ArithmeticFunction ℝ)=ArithmeticFunction.log from ArithmeticFunction.vonMangoldt_mul_zeta]
    exact h
  have hμ := congrArg (fun v : ArithmeticFunction ℝ => v*(μ : ArithmeticFunction ℝ)) he
  change (logTwist L+L*L)*(ζ : ArithmeticFunction ℝ)*(μ : ArithmeticFunction ℝ) = _ at hμ
  rw [mul_assoc,ArithmeticFunction.coe_zeta_mul_coe_moebius,mul_one,mul_comm (logTwist ArithmeticFunction.log)] at hμ
  have h₁ : secondMangoldt m = (logTwist L+L*L) m := by
    change _ = L m*Real.log m + (L*L) m
    rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun i j => L i*L j)]
    rfl
  rw [h₁,hμ,ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun i j => ((μ : ArithmeticFunction ℝ) i) * logTwist ArithmeticFunction.log j)]
  apply Finset.sum_congr rfl
  intro d _
  change _ * (Real.log ((m/d:ℕ):ℝ)*Real.log ((m/d:ℕ):ℝ)) = _
  simp only [sq,ArithmeticFunction.intCoe_apply]

private def squarefreeOrPrimeSquare (m : ℕ) : Prop := Squarefree m ∨ ∃ q : ℕ, q.Prime ∧ q*q=m

private theorem short_shape {m : ℕ} (hm : 1 < m) (hl : m.primeFactorsList.length ≤ 2) :
    m.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a*b=m := by
  have he := Nat.prod_primeFactorsList (by omega : m ≠ 0)
  cases h : m.primeFactorsList with
  | nil => simp [h] at he; omega
  | cons a l =>
    have ha := Nat.prime_of_mem_primeFactorsList (show a∈m.primeFactorsList by simp [h])
    cases l with
    | nil =>
      have eq : a=m := by simpa [h] using he
      exact Or.inl (eq ▸ ha)
    | cons b l =>
      have hb := Nat.prime_of_mem_primeFactorsList (show b∈m.primeFactorsList by simp [h])
      cases l with
      | nil => exact Or.inr ⟨a,b,ha,hb,by simpa [h] using he⟩
      | cons c s => simp [h] at hl

private noncomputable def selbergChen (N p : ℕ) : ℝ := by
  classical
  exact if p+2 ≤ N ∧ squarefreeOrPrimeSquare (p+2) then
    normalizedLambda p * (secondMangoldt (p+2) / (Real.log ((p+2:ℕ):ℝ))^2) else 0

private theorem selbergChen_bounds (N p : ℕ) : 0 ≤ selbergChen N p ∧ selbergChen N p ≤ 1 := by
  unfold selbergChen
  split
  · have hl := Real.log_pos (by exact_mod_cast (show 1 < p+2 by omega) : 1 < ((p+2:ℕ):ℝ))
    have hb := second_bounds (m:=p+2) (by omega)
    exact ⟨mul_nonneg (normalizedLambda_bounds p).1 (div_nonneg hb.1 (sq_nonneg _)),
      (mul_le_of_le_one_right (normalizedLambda_bounds p).1 ((div_le_one (sq_pos_of_pos hl)).mpr hb.2)).trans (normalizedLambda_bounds p).2⟩
  · norm_num

private noncomputable def powerError (N p : ℕ) : ℝ := by
  classical
  exact if p ≤ N ∧ IsPrimePow p ∧ ¬p.Prime then 1 else 0

private theorem selbergChen_support {N p : ℕ} (hp : ¬chen p) : selbergChen N p ≤ powerError N p := by
  classical
  have hf : 0 ≤ powerError N p := by unfold powerError; split <;> norm_num
  by_cases h : p+2 ≤ N ∧ squarefreeOrPrimeSquare (p+2)
  · by_cases hpr : p.Prime
    · have hlen : ¬(p+2).primeFactorsList.length ≤ 2 := fun hh => hp ⟨hpr,hh⟩
      obtain hs | ⟨q,hq,he⟩ := h.2
      · have hle := le_of_not_gt (fun hh => hlen (second_detects hs hh))
        have hzero := le_antisymm hle (second_bounds (m:=p+2) (by omega)).1
        simpa only [selbergChen,ite_eq_left h,hzero,zero_div,mul_zero] using hf
      · have hq' := (Nat.perm_primeFactorsList_mul hq.ne_zero hq.ne_zero).length_eq
        rw [he,Nat.primeFactorsList_prime hq] at hq'
        exact (hlen (show (p+2).primeFactorsList.length=2 from hq').le).elim
    · by_cases hpw : IsPrimePow p
      · have htrue : p ≤ N ∧ IsPrimePow p ∧ ¬p.Prime := ⟨by omega,hpw,hpr⟩
        rw [powerError,ite_eq_left htrue]
        exact (selbergChen_bounds _ _).2
      · simpa only [selbergChen,ite_eq_left h,normalizedLambda,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpw,zero_div,zero_mul] using hf
  · simpa only [selbergChen,ite_eq_right h] using hf

-- On an actual Chen prime the second Mangoldt weight is positive even if its shift
-- is a prime square or has a small prime factor.
private theorem chen_selberg_rough_floor {N p z : ℕ} (hp : chen p) (hN : p+2 ≤ N) (hz : 0<z)
    (hr : ∀ a ∈ (p+2).primeFactors, z≤a) :
    (Real.log (z:ℝ))^2 ≤ selbergChen N p*(Real.log ((p+2:ℕ):ℝ))^2 := by
  let m := p+2
  let L := ArithmeticFunction.vonMangoldt
  have hm : 1 < m := by dsimp [m]; omega
  have hzr : (0:ℝ)<z := by exact_mod_cast hz
  have hzlog : 0≤Real.log (z:ℝ) := Real.log_natCast_nonneg _
  have hfactor {a : ℕ} (ha : a.Prime) (hd : a ∣ m) : Real.log (z:ℝ) ≤ Real.log (a:ℝ) :=
    Real.log_le_log hzr (by exact_mod_cast hr a (Nat.mem_primeFactors.mpr ⟨ha,hd,by omega⟩))
  have hshape := short_shape hm hp.2
  have hboth : squarefreeOrPrimeSquare m ∧ (Real.log (z:ℝ))^2 ≤ secondMangoldt m := by
    rcases hshape with hpr | ⟨a,b,ha,hb,he⟩
    · refine ⟨Or.inl hpr.squarefree,?_⟩
      have hlog := pow_le_pow_left₀ hzlog (hfactor hpr (dvd_refl _)) 2
      unfold secondMangoldt
      rw [ArithmeticFunction.vonMangoldt_apply_prime hpr,←sq]
      exact hlog.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg))
    · constructor
      · by_cases h : a=b
        · exact Or.inr ⟨a,ha,by simpa only [←h] using he⟩
        · exact Or.inl (he ▸ (Nat.squarefree_mul ((Nat.coprime_primes ha hb).mpr h)).mpr ⟨ha.squarefree,hb.squarefree⟩)
      · have hd : a∈m.divisors := Nat.mem_divisors.mpr ⟨he ▸ dvd_mul_right a b,by omega⟩
        have hq : m/a=b := by rw [←he,Nat.mul_div_right _ ha.pos]
        have hone := Finset.single_le_sum (f:=fun d => L d*L (m/d)) (fun _ _ =>
          mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg) hd
        rw [hq,show L a=Real.log a from ArithmeticFunction.vonMangoldt_apply_prime ha,
          show L b=Real.log b from ArithmeticFunction.vonMangoldt_apply_prime hb] at hone
        change _ ≤ L m*Real.log m + _
        rw [sq]
        exact ((mul_le_mul (hfactor ha (he ▸ dvd_mul_right a b))
          (hfactor hb (he ▸ dvd_mul_left b a)) hzlog (Real.log_natCast_nonneg _)).trans hone).trans
          (le_add_of_nonneg_left (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.log_natCast_nonneg _)))
  have h1 : normalizedLambda p=1 := by
    simp [normalizedLambda,ArithmeticFunction.vonMangoldt_apply_prime hp.1,
      (Real.log_pos (by exact_mod_cast hp.1.one_lt : 1 < (p:ℝ))).ne']
  have hlog := Real.log_pos (by exact_mod_cast hm : 1 < (m:ℝ))
  change (Real.log (z:ℝ))^2 ≤ selbergChen N p*(Real.log (m:ℝ))^2
  rw [selbergChen,ite_eq_left ⟨hN,hboth.1⟩,h1,one_mul]
  change (Real.log (z:ℝ))^2 ≤ secondMangoldt m/(Real.log (m:ℝ))^2*(Real.log (m:ℝ))^2
  rw [div_mul_cancel₀ _ (sq_pos_of_pos hlog).ne']
  exact hboth.2

theorem chen_selberg_floor {N p : ℕ} (hp : chen p) (hN : p+2 ≤ N) :
    (Real.log 2)^2 ≤ selbergChen N p*(Real.log ((p+2:ℕ):ℝ))^2 := by
  exact chen_selberg_rough_floor (z:=2) hp hN (by decide)
    (fun _ h => (Nat.mem_primeFactors.mp h).1.two_le)

private theorem selberg_le_power_errors {N a b : ℕ} (hab : ¬(chen a ∧ chen b)) :
    selbergChen N a*selbergChen N b ≤ powerError N a+powerError N b := by
  have he (p : ℕ) : 0 ≤ powerError N p := by unfold powerError; split <;> norm_num
  by_cases ha : chen a
  · have hb : ¬chen b := fun h => hab ⟨ha,h⟩
    exact ((mul_le_of_le_one_left (selbergChen_bounds N b).1 (selbergChen_bounds N a).2).trans
      (selbergChen_support hb)).trans (le_add_of_nonneg_left (he a))
  · exact ((mul_le_of_le_one_right (selbergChen_bounds N a).1 (selbergChen_bounds N b).2).trans
      (selbergChen_support ha)).trans (le_add_of_nonneg_right (he b))

-- An exceptional target has little convolution even when both prime weights are replaced
-- by their nonnegative Selberg expressions. The bound applies separately at every target.
theorem chen_exception_selberg_box {X H n : ℕ} (hn : n∈exceptions X H) (A B N t : ℕ)
    (hA : A+B ≤ n) (ht : 0 < t) (hB : t^4 ≤ B) (hN : N ≤ 4*B^2) :
    boxMix n A B (selbergChen N) (selbergChen N) ≤ (116*(B/t):ℕ) := by
  classical
  let I := Finset.range (B+1)
  let F := selbergChen N
  let E := powerError N
  have hnrep := (Finset.mem_filter.mp hn).2.2
  have hpoint (i : ℕ) (hi : i∈I) : F (A+i)*F (n-(A+i)) ≤ E (A+i)+E (n-(A+i)) := by
    have hi' : i ≤ B := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    exact selberg_le_power_errors (fun hh => hnrep ⟨_,_,hh.1,hh.2,by omega⟩)
  have herr (a : ℕ) (f : ℕ → ℕ) (hf : ∀ i ∈ I, f i ∈ Finset.Icc a (a+B))
      (hi : Set.InjOn f (I : Set ℕ)) : (∑ i ∈ I, E (f i)) ≤ (58*(B/t):ℕ) := by
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hf)
      (f:=powerError N) (fun p _ _ => by unfold powerError; split <;> norm_num)
    have hP := composite_powers_in_box a B N t ht hB hN
    have hpow : (∑ i ∈ I, powerError N (f i)) ≤ (58*(B/t):ℕ) := by
      rw [←Finset.sum_image (f:=powerError N) hi]
      refine hsub.trans ?_
      simpa only [powerError,Finset.sum_boole] using (show (((Finset.Icc a (a+B)).filter (fun p => p ≤ N ∧ IsPrimePow p ∧ ¬p.Prime)).card:ℝ) ≤ (58*(B/t):ℕ) by exact_mod_cast hP)
    exact hpow
  have h₁ := herr A (fun i => A+i) (fun i hi => by
    have := Finset.mem_range.mp hi; exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
    (fun _ _ _ _ h => Nat.add_left_cancel h)
  have h₂ := herr (n-(A+B)) (fun i => n-(A+i)) (fun i hi => by
    have := Finset.mem_range.mp hi; exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
    (by intro i hi j hj he; have := Finset.mem_range.mp hi; have := Finset.mem_range.mp hj; dsimp at he; omega)
  have h := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib] at h
  change (∑ i ∈ I, F (A+i)*F (n-(A+i))) ≤ _
  push_cast at h₁ h₂ ⊢
  linarith only [h,h₁,h₂]

theorem chen_selberg_window {X H n : ℕ} (hX : 1 ≤ X) (hH : X ≤ H^2) (hn : n∈exceptions X H) :
    let t := Nat.nthRoot 4 H
    ∀ A : ℕ, A+H ≤ n → boxMix n A H (selbergChen (2*X+2)) (selbergChen (2*X+2)) ≤ (116*(H/t):ℕ) := by
  intro t A hA
  have hHp : 1 ≤ H := by
    by_contra! hh
    have hz : H=0 := by omega
    simp [hz] at hH
    omega
  have ht : 1 ≤ t := (Nat.le_nthRoot_iff (by decide : 4≠0)).mpr (by simpa using hHp)
  have hB : t^4 ≤ H := Nat.pow_nthRoot_le (.inl (by decide))
  exact chen_exception_selberg_box hn A H (2*X+2) t hA ht hB (by omega)
-- On the entire summand range, both errors are confined to the proper prime powers up to n.
theorem chen_selberg_full {X H n : ℕ} (hn : n∈exceptions X H) (N : ℕ) :
    pairWeight (selbergChen N) n ≤ (2*n.sqrt*Nat.log 2 n : ℕ) := by
  classical
  let I := Finset.range (n+1)
  let S := I.filter (fun a => a ≤ N ∧ IsPrimePow a ∧ ¬a.Prime)
  let T := (Finset.Icc 1 n.sqrt) ×ˢ (Finset.Icc 1 (Nat.log 2 n))
  have hsub : S ⊆ T.image (fun x => x.1^x.2) := by
    intro a ha
    obtain ⟨hI,_,hpow,hnot⟩ := Finset.mem_filter.mp ha
    have han := Nat.le_of_lt_succ (Finset.mem_range.mp hI)
    obtain ⟨p,k,hp,hk,he⟩ := (isPrimePow_nat_iff a).mp hpow
    have hk₂ : 2 ≤ k := by
      by_contra! h
      have hone : k=1 := by omega
      have hpa : p=a := by simpa only [hone,pow_one] using he
      exact hnot (hpa ▸ hp)
    have hpn := Nat.le_sqrt'.mpr (((Nat.pow_le_pow_right hp.pos hk₂).trans_eq he).trans han)
    have hkn := Nat.le_log_of_pow_le (by decide : 1 < 2) (((Nat.pow_le_pow_left hp.two_le k).trans_eq he).trans han)
    exact Finset.mem_image.mpr ⟨(p,k),Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos,hpn⟩,Finset.mem_Icc.mpr ⟨hk,hkn⟩⟩,he⟩
  have hT : S.card ≤ n.sqrt*Nat.log 2 n := (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans (by simp [T,Nat.card_Icc]))
  have hsum : ∑ a ∈ I, powerError N a = (S.card:ℝ) := by simp [S,powerError]
  have hr : ∑ a ∈ I, powerError N (n-a) = (S.card:ℝ) := by
    exact (by simpa only [Nat.add_sub_cancel] using Finset.sum_range_reflect (powerError N) (n+1) : (∑ a ∈ I, powerError N (n-a))=∑ a ∈ I, powerError N a).trans hsum
  have h := Finset.sum_le_sum (s:=I) (fun a ha =>
    selberg_le_power_errors (N:=N) (a:=a) (b:=n-a) (fun hh => (Finset.mem_filter.mp hn).2.2 ⟨a,n-a,hh.1,hh.2,by have := Finset.mem_range.mp ha; omega⟩))
  rw [Finset.sum_add_distrib,hsum,hr] at h
  have hc : (S.card:ℝ) ≤ (n.sqrt:ℝ)*(Nat.log 2 n:ℝ) := by exact_mod_cast hT
  change (∑ a ∈ I, selbergChen N a*selbergChen N (n-a)) ≤ _
  push_cast
  linarith only [h,hc]

-- Modulating by a short sum of characters localizes Parseval to the target window.
private noncomputable def windowMask {J : ℕ} [NeZero J] (K X : ℕ) (n : ZMod J) : ℂ :=
  ∑ r ∈ Finset.range K, ZMod.stdAddChar ((n-(X:ZMod J))*(r:ZMod J))

private theorem windowMask_lower {J K X H n : ℕ} [NeZero J] (hw : 16*H*K ≤ J)
    (hn : n ∈ Finset.Icc X (X+H)) : (K:ℝ) ≤ 2*‖windowMask K X (n:ZMod J)‖ := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hn
  have hJ : 0 < (J:ℝ) := by exact_mod_cast NeZero.pos J
  have hpoint (r : ℕ) (hr : r∈Finset.range K) :
      ‖ZMod.stdAddChar (((n:ZMod J)-(X:ZMod J))*(r:ZMod J))-1‖ ≤ (1/2:ℝ) := by
    let a := (n-X)*r
    have ha : 16*a ≤ J := by
      exact (Nat.mul_le_mul_left 16 (Nat.mul_le_mul (by omega : n-X ≤ H)
        (Nat.le_of_lt (Finset.mem_range.mp hr)))).trans (by simpa [Nat.mul_assoc] using hw)
    have hcast : ((n:ZMod J)-(X:ZMod J))*(r:ZMod J) = ((a:ℤ):ZMod J) := by simp [a,Nat.cast_sub hl]
    rw [hcast,ZMod.stdAddChar_coe]
    let θ : ℝ := 2*Real.pi*a/J
    have he : 2*(Real.pi:ℂ)*Complex.I*((a:ℤ):ℂ)/J = Complex.I*(θ:ℂ) := by
      dsimp [θ]; push_cast; ring
    rw [he]
    have hθ : 0 ≤ θ := by dsimp [θ]; positivity
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=θ)).trans ?_
    rw [Real.norm_eq_abs,abs_of_nonneg hθ]
    apply (div_le_iff₀ hJ).2
    have ha' : 16*(a:ℝ) ≤ J := by exact_mod_cast ha
    nlinarith only [ha',mul_le_mul_of_nonneg_right Real.pi_lt_four.le (Nat.cast_nonneg a)]
  have hdiff : ‖windowMask K X (n:ZMod J)-(K:ℂ)‖ ≤ K*(1/2:ℝ) := by
    calc
      _ = ‖∑ r ∈ Finset.range K, (ZMod.stdAddChar (((n:ZMod J)-(X:ZMod J))*(r:ZMod J))-1)‖ := by
        simp [windowMask, Finset.sum_sub_distrib]
      _ ≤ _ := (norm_sum_le _ _).trans (Finset.sum_le_sum hpoint)
      _ = _ := by simp
  have h := norm_sub_norm_le (K:ℂ) (windowMask K X (n:ZMod J))
  rw [norm_sub_rev,Complex.norm_natCast] at h
  linarith

private theorem windowMask_dft {J : ℕ} [NeZero J] (K X : ℕ) (f : ZMod J → ℂ) (k : ZMod J) :
    ZMod.dft (fun n => windowMask K X n * f n) k =
      ∑ r ∈ Finset.range K, ZMod.stdAddChar (-((X:ZMod J)*(r:ZMod J))) * ZMod.dft f (k-(r:ZMod J)) := by
  classical
  simp only [ZMod.dft_apply,smul_eq_mul,windowMask,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro n _
  rw [←mul_assoc,←mul_assoc,←AddChar.map_add_eq_mul,←AddChar.map_add_eq_mul]
  congr 2
  ring

private theorem local_spectral_energy {J K X H : ℕ} [NeZero J]
    (hw : 16*H*K ≤ J) (hX : X+H < J) (f : ZMod J → ℂ) (L : ℝ)
    (hloc : ∀ k : ZMod J, (∑ r ∈ Finset.range K, ‖ZMod.dft f (k-(r:ZMod J))‖) ≤ L) :
    ((∑ n ∈ Finset.Icc X (X+H), ‖f (n:ZMod J)‖^2)*(K:ℝ)^2)*(J:ℝ) ≤
      4*L*(K:ℝ)*∑ k, ‖ZMod.dft f k‖ := by
  classical
  let v (n : ZMod J) := windowMask K X n * f n
  let B (k : ZMod J) := ∑ r ∈ Finset.range K, ‖ZMod.dft f (k-(r:ZMod J))‖
  have hpt (k : ZMod J) : ‖ZMod.dft v k‖^2 ≤ L*B k := by
    have hb : 0 ≤ B k := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have h : ‖ZMod.dft v k‖ ≤ B k := by
      rw [show ZMod.dft v k = _ from windowMask_dft K X f k]
      exact (norm_sum_le _ _).trans_eq (by simp [B,ZMod.stdAddChar_apply])
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
      (by simpa only [sq] using mul_le_mul_of_nonneg_right (hloc k) hb)
  have hsum : (∑ k, B k) = (K:ℝ)*∑ k, ‖ZMod.dft f k‖ := by
    dsimp only [B]
    rw [Finset.sum_comm]
    have hs (r : ℕ) : (∑ k : ZMod J, ‖ZMod.dft f (k-(r:ZMod J))‖) = ∑ k, ‖ZMod.dft f k‖ :=
      Equiv.sum_comp (Equiv.subRight (r:ZMod J)) (fun k => ‖ZMod.dft f k‖)
    simp only [hs,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have he := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => hpt k)
  rw [cycle_parseval,←Finset.mul_sum,hsum] at he
  have hpoint (n : ℕ) (hn : n∈Finset.Icc X (X+H)) :
      ‖f (n:ZMod J)‖^2*(K:ℝ)^2 ≤ 4*‖v (n:ZMod J)‖^2 := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg K) (windowMask_lower (J:=J) hw hn) 2
    calc
      _ ≤ ‖f (n:ZMod J)‖^2*(2*‖windowMask K X (n:ZMod J)‖)^2 := by gcongr
      _ = _ := by simp only [v,norm_mul]; ring
  have hinj : Set.InjOn (fun n : ℕ => (n:ZMod J)) (Finset.Icc X (X+H) : Finset ℕ) := by
    intro a ha b hb heq
    simpa only [ZMod.val_natCast_of_lt ((Finset.mem_Icc.mp ha).2.trans_lt hX),
      ZMod.val_natCast_of_lt ((Finset.mem_Icc.mp hb).2.trans_lt hX)] using congrArg ZMod.val heq
  have hsub : (∑ n ∈ Finset.Icc X (X+H), ‖v (n:ZMod J)‖^2) ≤ ∑ k, ‖v k‖^2 := by
    rw [←Finset.sum_image (f:=fun k => ‖v k‖^2) hinj]
    exact Finset.sum_le_univ_sum_of_nonneg fun k => sq_nonneg ‖v k‖
  have hwin := Finset.sum_le_sum hpoint
  rw [←Finset.sum_mul,←Finset.mul_sum] at hwin
  have hfinal := mul_le_mul_of_nonneg_right (hwin.trans (mul_le_mul_of_nonneg_left hsub (by norm_num))) (Nat.cast_nonneg J)
  linarith only [hfinal,he]

-- Each added band removes more than L of the remaining spectral mass, even if
-- it overlaps a previously chosen band.
private theorem select_spectral_bands {α β : Type*} [DecidableEq α] [DecidableEq β]
    (I : β → Finset α) (w : α → ℝ) (L : ℝ) (hL : 0 < L)
    (R : Finset α) :
    ∃ S : Finset β,
      (S.card:ℝ)*L + ∑ a ∈ R \ S.biUnion I, w a ≤ ∑ a ∈ R, w a ∧
      ∀ b, (∑ a ∈ (R \ S.biUnion I) ∩ I b, w a) ≤ L := by
  classical
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    by_cases h : ∀ b, (∑ a ∈ R ∩ I b, w a) ≤ L
    · exact ⟨∅,by simp,by simpa using h⟩
    push Not at h
    obtain ⟨b,hb⟩ := h
    have hne : (R ∩ I b).Nonempty := by
      by_contra! hnone
      simp [hnone] at hb
      linarith
    have hss : R \ I b ⊂ R := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset,?_⟩
      intro he
      obtain ⟨a,ha⟩ := hne
      have hm : a∈R \ I b := by rw [he]; exact (Finset.mem_inter.mp ha).1
      exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_inter.mp ha).2
    obtain ⟨S,hS,hquiet⟩ := ih _ hss
    have hrem : R \ (insert b S).biUnion I = (R \ I b) \ S.biUnion I := by
      ext a
      simp only [Finset.mem_sdiff,Finset.biUnion_insert,Finset.mem_union,not_or]
      tauto
    refine ⟨insert b S,?_,by simpa only [hrem] using hquiet⟩
    rw [hrem]
    have hcard : ((insert b S).card:ℝ) ≤ (S.card:ℝ)+1 := by exact_mod_cast Finset.card_insert_le b S
    have hsplit : (∑ a ∈ R \ I b, w a) + ∑ a ∈ R ∩ I b, w a = ∑ a ∈ R, w a := by
      rw [←Finset.sum_union]
      · congr 1; ext a; simp
      · exact Finset.disjoint_left.mpr fun a ha haz => (Finset.mem_sdiff.mp ha).2 (Finset.mem_inter.mp haz).2
    linarith only [mul_le_mul_of_nonneg_right hcard hL.le,hS,hb,hsplit]

private def frequencyBand {J : ℕ} (K : ℕ) (b : ZMod J) :=
  (Finset.range K).image (fun r : ℕ => b-(r:ZMod J))

private theorem square_spectral_bands {J : ℕ} [NeZero J] (K : ℕ) (hK : 0<K) (hKJ : K≤J) (keep : Finset (ZMod J))
    (f : ZMod J → ℂ) (hf : ∀ k, ‖f k‖ ≤ 1) (s : ℝ) (hs : 0<s) :
    ∃ S : Finset (ZMod J), (S.card:ℝ) ≤ s^4 ∧ ∀ X H : ℕ, 16*H*K ≤ J → X+H<J →
    let F := targetConvolution f f
    let P := freqPart (S.biUnion (frequencyBand K) ∪ keep) F
    let bad := (Finset.Icc X (X+H)).filter (fun n : ℕ => (J:ℝ) < ‖F (n:ZMod J)-P (n:ZMod J)‖*s)
    (bad.card:ℝ)*K*s^2 ≤ 4*J := by
  classical
  let w (k : ZMod J) := ‖ZMod.dft f k‖^2
  let L := (J:ℝ)^2/s^4
  have hJ : 0 < (J:ℝ) := by exact_mod_cast NeZero.pos J
  have hKr : 0 < (K:ℝ) := by exact_mod_cast hK
  have hL : 0<L := by dsimp [L]; positivity
  have hmass : (∑ k, w k) ≤ (J:ℝ)^2 := by
    dsimp only [w]
    rw [cycle_parseval,sq]
    apply mul_le_mul_of_nonneg_left _ hJ.le
    simpa only [one_pow,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,mul_one] using
      Finset.sum_le_sum (s:=Finset.univ) (fun k _ => pow_le_pow_left₀ (norm_nonneg _) (hf k) 2)
  obtain ⟨S,hcard,hquiet⟩ := select_spectral_bands (frequencyBand (J:=J) K) w
    L hL Finset.univ
  have hc : (S.card:ℝ)*L ≤ (J:ℝ)^2 :=
    (le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => sq_nonneg _)).trans (hcard.trans hmass)
  refine ⟨S,?_,?_⟩
  · apply le_of_mul_le_mul_right (a:=L) _ hL
    exact hc.trans_eq (by dsimp [L]; field_simp)
  intro X H hw hX F P bad
  let A := S.biUnion (frequencyBand K) ∪ keep
  let g := freqPart Aᶜ F
  have hg (k : ZMod J) : ‖ZMod.dft g k‖ = if k∈A then 0 else w k := by
    change ‖ZMod.dft (ZMod.dft.symm _) k‖ = _
    rw [LinearEquiv.apply_symm_apply]
    by_cases hk : k ∈ A <;> simp [hk,F,w,target_dft,sq]
  have hq (k : ZMod J) : (∑ r ∈ Finset.range K, ‖ZMod.dft g (k-(r:ZMod J))‖) ≤ L := by
    have hinj : Set.InjOn (fun r : ℕ => k-(r:ZMod J)) (Finset.range K : Finset ℕ) := by
      intro a ha b hb he
      have e : (a:ZMod J) = (b:ZMod J) := sub_right_inj.mp he
      simpa only [ZMod.val_natCast_of_lt ((Finset.mem_range.mp ha).trans_le hKJ),
        ZMod.val_natCast_of_lt ((Finset.mem_range.mp hb).trans_le hKJ)] using congrArg ZMod.val e
    rw [←Finset.sum_image (f:=fun b => ‖ZMod.dft g b‖) hinj]
    change (∑ b ∈ frequencyBand K k, ‖ZMod.dft g b‖) ≤ L
    simp_rw [hg]
    have he : (Finset.univ \ A) ∩ frequencyBand K k = (frequencyBand K k).filter (fun b => b∉A) := by
      ext b; simp [and_comm]
    have hsub : (Finset.univ \ A) ∩ frequencyBand K k ⊆
        (Finset.univ \ S.biUnion (frequencyBand K)) ∩ frequencyBand K k := by
      intro a ha
      obtain ⟨ho,hi⟩ := Finset.mem_inter.mp ha
      exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        fun hm => (Finset.mem_sdiff.mp ho).2 (Finset.mem_union_left _ hm)⟩,hi⟩
    have hj := (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f:=w) (fun a _ _ => sq_nonneg _)).trans (hquiet k)
    rw [he,Finset.sum_filter] at hj
    simpa only [ite_not] using hj
  have htot : (∑ k, ‖ZMod.dft g k‖) ≤ (J:ℝ)^2 := by
    apply le_trans (Finset.sum_le_sum (g:=w) (fun k _ => ?_)) hmass
    rw [hg]; split <;> simp [w]
  have hbound := local_spectral_energy hw hX g L hq
  have hlarge (n : ℕ) (hn : n∈bad) : (J:ℝ)^2 ≤ ‖g (n:ZMod J)‖^2*s^2 := by
    have he := congrFun (freqPart_add_compl A F) (n:ZMod J)
    have eq : F (n:ZMod J)-P (n:ZMod J)=g (n:ZMod J) := by
      change P (n:ZMod J)+g (n:ZMod J)=F (n:ZMod J) at he
      rw [←he]; abel
    have h := (Finset.mem_filter.mp hn).2
    rw [eq] at h
    simpa only [mul_pow] using pow_le_pow_left₀ hJ.le h.le 2
  have hsum := Finset.sum_le_sum hlarge
  simp only [Finset.sum_const,nsmul_eq_mul,←Finset.sum_mul] at hsum
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg (show bad ⊆ Finset.Icc X (X+H) from Finset.filter_subset _ _)
    (f:=fun n : ℕ => ‖g (n:ZMod J)‖^2) (fun _ _ _ => sq_nonneg _)
  have htotal := hsum.trans (mul_le_mul_of_nonneg_right hsub (sq_nonneg s))
  have hh := hbound.trans (mul_le_mul_of_nonneg_left htot (by positivity))
  have h2 := mul_le_mul_of_nonneg_right hh (sq_nonneg s)
  dsimp only [L] at h2
  field_simp [hs.ne'] at h2
  apply le_of_mul_le_mul_right (a:=(J:ℝ)^2) _ (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_right htotal (show 0≤(K:ℝ)*s^2 by positivity),h2]

private noncomputable def selbergCycle (J U N : ℕ) [NeZero J] (k : ZMod J) : ℂ :=
  if k.val ≤ U then (selbergChen N k.val:ℂ) else 0

private theorem selbergCycle_exact {J U n : ℕ} [NeZero J] (hJ : 2*U<J) (hn : n≤U) (N : ℕ) :
    targetConvolution (selbergCycle J U N) (selbergCycle J U N) (n:ZMod J) =
      (pairWeight (selbergChen N) n : ℂ) := by
  classical
  let f := selbergCycle J U N
  let D := (Finset.range (n+1)).image (fun a : ℕ => (a:ZMod J))
  have hval (k : ZMod J) (hk : f k≠0) : k.val≤U := by
    by_contra hy
    exact hk (by simp [f,selbergCycle,hy])
  have hzero (k : ZMod J) (_ : k∈Finset.univ) (hk : k∉D) : f k*f ((n:ZMod J)-k)=0 := by
    by_contra h
    have h₁ := hval k (left_ne_zero_of_mul h)
    have h₂ := hval _ (right_ne_zero_of_mul h)
    have he : ((k.val+((n:ZMod J)-k).val : ℕ):ZMod J) = n := by
      simp only [Nat.cast_add,ZMod.natCast_zmod_val]; abel
    have hsum := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at hsum
    exact hk (Finset.mem_image.mpr ⟨k.val,Finset.mem_range.mpr (by omega),ZMod.natCast_zmod_val _⟩)
  have hinj : Set.InjOn (fun a : ℕ => (a:ZMod J)) (Finset.range (n+1) : Finset ℕ) := by
    intro a ha b hb he
    have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    simpa only [ZMod.val_natCast_of_lt (show a<J by omega),ZMod.val_natCast_of_lt (show b<J by omega)] using congrArg ZMod.val he
  change (∑ k, f k*f ((n:ZMod J)-k)) = _
  rw [←Finset.sum_subset (Finset.subset_univ D) hzero]
  dsimp only [D]
  rw [Finset.sum_image hinj]
  simp only [pairWeight,Complex.ofReal_sum,Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro a ha
  have h := Finset.mem_range.mp ha
  have he : (n:ZMod J)-(a:ZMod J) = ((n-a:ℕ):ZMod J) := (Nat.cast_sub (by omega)).symm
  simp only [he,f,selbergCycle,ZMod.val_natCast_of_lt (show a<J by omega),
    ZMod.val_natCast_of_lt (show n-a<J by omega),ite_eq_left (show a≤U by omega),ite_eq_left (show n-a≤U by omega)]

-- Retain the six congruence harmonics and at most s^4 further bands of width
-- comparable to 1/H, selected from the spectrum of the actual summand weight.
theorem chen_selberg_spectral_window (X H : ℕ) (hH : 0<H) (s : ℝ) (hs : 0<s) :
    let U := X+H
    let J := 96*(U+1)
    let K := U/H+1
    letI : NeZero J := ⟨by dsimp [J]; omega⟩
    let f := selbergCycle J U (U+2)
    let keep := Finset.univ.image (fun b : ZMod 6 => ((J/6*b.val:ℕ):ZMod J))
    ∃ S : Finset (ZMod J), (S.card:ℝ) ≤ s^4 ∧
      let P := freqPart (S.biUnion (frequencyBand K) ∪ keep) (targetConvolution f f)
      let bad := (exceptions X H).filter (fun n : ℕ =>
        (2*n.sqrt*Nat.log 2 n:ℕ) + (J:ℝ)/s < ‖P (n:ZMod J)‖)
      (bad.card:ℝ)*s^2 ≤ 384*H := by
  classical
  intro U J K f keep
  let inst : NeZero J := ⟨by dsimp [J]; omega⟩
  have hU : H≤U := by dsimp [U]; omega
  have hstep : U/H*H≤U := Nat.div_mul_le_self _ _
  have hK : 0<K := Nat.succ_pos _
  have hKH : K*H ≤ 2*U := by dsimp only [K]; rw [Nat.add_mul,Nat.one_mul]; omega
  have htop : U+1 ≤ K*H := by
    have h := Nat.mod_add_div U H
    rw [Nat.mul_comm H (U/H)] at h
    have hr := Nat.mod_lt U hH
    dsimp only [K]; rw [Nat.add_mul,Nat.one_mul]; omega
  have hJ : 2*U<J := by dsimp [J]; omega
  have hw : 16*H*K ≤ J := by rw [show 16*H*K=16*(K*H) by ring]; dsimp only [J]; omega
  have hKJ : K≤J := (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left K hH : K≤K*H).trans (hKH.trans hJ.le)
  have hf (k : ZMod J) : ‖f k‖ ≤ 1 := by
    dsimp [f,selbergCycle]; split
    · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (selbergChen_bounds _ _).1]; exact (selbergChen_bounds _ _).2
    · simp
  obtain ⟨S,hS,hwin⟩ := square_spectral_bands K hK hKJ keep f hf s hs
  refine ⟨S,hS,?_⟩
  intro P bad
  have hb := hwin X H hw (by change U<J; omega)
  dsimp only at hb
  let F := targetConvolution f f
  let D := (Finset.Icc X (X+H)).filter (fun n : ℕ => (J:ℝ)< ‖F (n:ZMod J)-P (n:ZMod J)‖*s)
  have hd : (D.card:ℝ)*K*s^2 ≤ 4*J := hb
  have hsub : bad ⊆ D := by
    intro n hn
    obtain ⟨he,hp⟩ := Finset.mem_filter.mp hn
    have hi := (Finset.mem_filter.mp he).1
    have hnu := (Finset.mem_Icc.mp hi).2
    have hcoeff := selbergCycle_exact hJ hnu (U+2)
    change F (n:ZMod J) = _ at hcoeff
    have hwgt : 0 ≤ pairWeight (selbergChen (U+2)) n := Finset.sum_nonneg fun _ _ =>
      mul_nonneg (selbergChen_bounds _ _).1 (selbergChen_bounds _ _).1
    have hnrm : ‖F (n:ZMod J)‖ ≤ (2*n.sqrt*Nat.log 2 n:ℕ) := by
      rw [hcoeff,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hwgt]; exact chen_selberg_full he _
    have hdiff := norm_sub_norm_le (P (n:ZMod J)) (F (n:ZMod J))
    rw [norm_sub_rev] at hdiff
    exact Finset.mem_filter.mpr ⟨hi,(div_lt_iff₀ hs).mp (by linarith only [hp,hdiff,hnrm])⟩
  have hc : (bad.card:ℝ) ≤ D.card := by exact_mod_cast Finset.card_le_card hsub
  have hu : (U:ℝ)+1 ≤ K*(H:ℝ) := by exact_mod_cast htop
  have hj : (J:ℝ)=96*((U:ℝ)+1) := by dsimp [J]; push_cast; ring
  apply le_of_mul_le_mul_right (a:=(K:ℝ)) _ (by exact_mod_cast hK)
  linarith only [hd,mul_le_mul_of_nonneg_right hc (show 0≤(K:ℝ)*s^2 by positivity),hu,hj]

-- At rational frequencies with a common denominator the exact Fourier main
-- term is a sum of nonnegative products of actual residue-class masses.
private noncomputable def residueMass {J q : ℕ} [NeZero J] [NeZero q]
    (f : ZMod J → ℝ) (a : ZMod q) : ℝ :=
  ∑ p, if (p.val:ZMod q)=a then f p else 0

private theorem rational_frequency {J q : ℕ} [NeZero J] [NeZero q] (hq : q ∣ J)
    (f : ZMod J → ℝ) (b : ZMod q) :
    ZMod.dft (fun p => (f p:ℂ)) ((J/q*b.val:ℕ):ZMod J) =
      ZMod.dft (fun a => (residueMass f a:ℂ)) b := by
  classical
  have hdiv := Nat.div_mul_cancel hq
  have e (p : ZMod J) :
      ZMod.stdAddChar (-(p*((J/q*b.val:ℕ):ZMod J))) =
        ZMod.stdAddChar (-((p.val:ZMod q)*b)) := by
    let d := J/q
    change ZMod.stdAddChar (-(p*((d*b.val:ℕ):ZMod J))) = _
    have h₁ : -(p*((d*b.val:ℕ):ZMod J)) = ((-((p.val:ℤ)*d*b.val):ℤ):ZMod J) := by
      push_cast; rw [ZMod.natCast_zmod_val]; ring
    have h₂ : -((p.val:ZMod q)*b) = ((-((p.val:ℤ)*b.val):ℤ):ZMod q) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [h₁,h₂,ZMod.stdAddChar_coe,ZMod.stdAddChar_coe]
    congr 1
    have hJq : (d:ℂ)*q = J := by exact_mod_cast hdiv
    have hJ : (J:ℂ)≠0 := NeZero.ne _
    have hq' : (q:ℂ)≠0 := NeZero.ne _
    push_cast
    field_simp
    rw [←hJq]; ring
  simp only [ZMod.dft_apply,smul_eq_mul,residueMass,Complex.ofReal_sum,Finset.mul_sum]
  rw [Finset.sum_comm (s:=Finset.univ (α:=ZMod q))]
  apply Finset.sum_congr rfl
  intro p _
  simp only [apply_ite,Complex.ofReal_zero,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte,e]

theorem chen_rational_main {J q : ℕ} [NeZero J] [NeZero q] (hq : q∣J)
    (U N n : ℕ) (r : ZMod q) :
    let f := fun p : ZMod J => if p.val≤U then selbergChen N p.val else 0
    let band := (∑ b : ZMod q, ZMod.stdAddChar (b*(n:ZMod q)) *
      ZMod.dft (selbergCycle J U N) ((J/q*b.val:ℕ):ZMod J)^2)/(J:ℂ)
    (q:ℝ)*residueMass f r * residueMass f ((n:ZMod q)-r) ≤ (J:ℝ)*band.re := by
  classical
  intro f band
  let B (a : ZMod q) : ℂ := (residueMass f a:ℂ)
  have hnon (a : ZMod q) : 0 ≤ residueMass f a := by
    unfold residueMass
    apply Finset.sum_nonneg
    intro p _
    by_cases h : (p.val:ZMod q)=a <;> simp only [h,↓reduceIte,le_refl]
    dsimp [f]; split <;> simp [(selbergChen_bounds _ _).1]
  have hf : (fun p => (f p:ℂ)) = selbergCycle J U N := by
    funext p; dsimp [f,selbergCycle]; split <;> rfl
  have hselect (b : ZMod q) : ZMod.dft (selbergCycle J U N) ((J/q*b.val:ℕ):ZMod J) = ZMod.dft B b := by
    rw [←hf]; exact rational_frequency hq f b
  have hinv := congrFun (ZMod.dft.symm_apply_apply (targetConvolution B B)) (n:ZMod q)
  rw [ZMod.invDFT_apply] at hinv
  simp only [smul_eq_mul,target_dft,←sq] at hinv
  have hmain : (J:ℂ)*band = (q:ℂ)*targetConvolution B B (n:ZMod q) := by
    dsimp only [band]
    rw [mul_div_cancel₀ _ (NeZero.ne (J:ℂ))]
    simp_rw [hselect]
    rw [←hinv,mul_inv_cancel_left₀ (NeZero.ne (q:ℂ))]
  have hsum : (targetConvolution B B (n:ZMod q)).re =
      ∑ a, residueMass f a*residueMass f ((n:ZMod q)-a) := by simp [targetConvolution,B,Complex.re_sum]
  have he := congrArg Complex.re hmain
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,hsum] at he
  rw [he,mul_assoc]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (s:=Finset.univ)
    (f:=fun a => residueMass f a*residueMass f ((n:ZMod q)-a))
    (fun a _ => mul_nonneg (hnon _) (hnon _)) (Finset.mem_univ r)) (Nat.cast_nonneg q)

-- The lower bound uses the Chen primes in the specified residue class, counted once each.
private noncomputable def chenResidues (U : ℕ) {q : ℕ} (r : ZMod q) : Finset ℕ := by
  classical
  exact (Finset.range (U+1)).filter (fun p : ℕ => chen p ∧ (p:ZMod q)=r)

private theorem residueMass_chen_count {J q U : ℕ} [NeZero J] [NeZero q] (hU : U<J) (r : ZMod q) :
    let C := chenResidues U r
    let f := fun k : ZMod J => if k.val≤U then selbergChen (U+2) k.val else 0
    (C.card:ℝ)*(Real.log 2)^2 ≤ residueMass f r*(Real.log ((U+2:ℕ):ℝ))^2 := by
  classical
  intro C f
  let w (k : ZMod J) := if (k.val:ZMod q)=r then f k else 0
  have hw (k : ZMod J) : 0≤w k := by
    dsimp [w,f]; split
    · split <;> simp [(selbergChen_bounds _ _).1]
    · rfl
  have hpt (p : ℕ) (hp : p∈C) : (Real.log 2)^2 ≤ w (p:ZMod J)*(Real.log ((U+2:ℕ):ℝ))^2 := by
    obtain ⟨hi,hchen,hr⟩ := Finset.mem_filter.mp hp
    have hlu : p≤U := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hN : p+2≤U+2 := by omega
    have hw' : w (p:ZMod J)=selbergChen (U+2) p := by simp only [w,f,ZMod.val_natCast_of_lt (hlu.trans_lt hU),ite_eq_left hr,ite_eq_left hlu]
    rw [hw']
    exact (chen_selberg_floor hchen hN).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.log_natCast_nonneg _) (Real.log_le_log (by positivity) (by exact_mod_cast hN)) 2)
      (selbergChen_bounds _ _).1)
  have hi : Set.InjOn (fun p : ℕ => (p:ZMod J)) (C : Set ℕ) := by
    intro a ha b hb he
    have h₁ := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have h₂ := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    simpa only [ZMod.val_natCast_of_lt (show a<J by omega),ZMod.val_natCast_of_lt (show b<J by omega)] using congrArg ZMod.val he
  have h := Finset.sum_le_sum hpt
  simp only [Finset.sum_const,nsmul_eq_mul,←Finset.sum_mul] at h
  rw [←Finset.sum_image (f:=w) hi] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Finset.sum_le_univ_sum_of_nonneg hw) (sq_nonneg _))

theorem chen_sixth_harmonics {J U n : ℕ} [NeZero J] (hJ : 6∣J) (hU : U<J)
    (hn : Nat.mod n 6=4) :
    let C := chenResidues U (5:ZMod 6)
    let band := (∑ b : ZMod 6, ZMod.stdAddChar (b*(n:ZMod 6)) *
      ZMod.dft (selbergCycle J U (U+2)) ((J/6*b.val:ℕ):ZMod J)^2)/(J:ℂ)
    6*((C.card:ℝ)*(Real.log 2)^2)^2 ≤ (J:ℝ)*band.re*(Real.log ((U+2:ℕ):ℝ))^4 := by
  classical
  intro C band
  let f := fun k : ZMod J => if k.val≤U then selbergChen (U+2) k.val else 0
  have h := chen_rational_main hJ U (U+2) n (5:ZMod 6)
  change (6:ℝ)*residueMass f 5*residueMass f ((n:ZMod 6)-5) ≤ (J:ℝ)*band.re at h
  have hn' : (n:ZMod 6)=4 := by
    apply ZMod.val_injective 6
    rw [ZMod.val_natCast]; exact hn
  rw [hn',show (4:ZMod 6)-5=5 by decide] at h
  have hcount := residueMass_chen_count (q:=6) hU 5
  change (C.card:ℝ)*(Real.log 2)^2 ≤ residueMass f 5*(Real.log ((U+2:ℕ):ℝ))^2 at hcount
  have hsq := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) hcount 2
  linarith only [hsq,mul_le_mul_of_nonneg_right h (show 0≤(Real.log ((U+2:ℕ):ℝ))^4 by positivity)]

-- On the support of the second von Mangoldt function, at most two distinct
-- primes can contribute square divisors. This makes a quadratic cutoff exact.
private theorem second_prime_support {m : ℕ} (hm : 0 < secondMangoldt m) :
    m.primeFactors.card ≤ 2 := by
  have one {k : ℕ} (h : IsPrimePow k) : k.primeFactors.card=1 := by
    obtain ⟨p,e,hp,he,rfl⟩ := (isPrimePow_nat_iff k).mp h
    simp [Nat.primeFactors_prime_pow he.ne' hp]
  by_cases h : IsPrimePow m
  · rw [one h]; decide
  simp only [secondMangoldt,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h,zero_mul,zero_add] at hm
  obtain ⟨d,hd,hpos⟩ := (Finset.sum_pos_iff_of_nonneg (fun d _ => mul_nonneg
    (ArithmeticFunction.vonMangoldt_nonneg (n:=d)) (ArithmeticFunction.vonMangoldt_nonneg (n:=m/d)))).mp hm
  obtain ⟨hdv,hm₀⟩ := Nat.mem_divisors.mp hd
  have hd₀ := Nat.pos_of_dvd_of_pos hdv (Nat.pos_of_ne_zero hm₀)
  have hq₀ := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm₀) hdv) hd₀
  have h₁ := one (ArithmeticFunction.vonMangoldt_pos_iff.mp (pos_of_mul_pos_left hpos ArithmeticFunction.vonMangoldt_nonneg))
  have h₂ := one (ArithmeticFunction.vonMangoldt_pos_iff.mp (pos_of_mul_pos_right hpos ArithmeticFunction.vonMangoldt_nonneg))
  have hu := Finset.card_union_le d.primeFactors (m/d).primeFactors
  rw [←Nat.primeFactors_mul hd₀.ne' hq₀.ne',Nat.mul_div_cancel' hdv,h₁,h₂] at hu
  exact hu

private def properSquarePrimes (R m : ℕ) : Finset ℕ :=
  (Nat.primesLE R).filter fun r => r^2 ∣ m ∧ r^2 < m

private theorem properSquarePrimes_empty {R m : ℕ} (hm : squarefreeOrPrimeSquare m) :
    properSquarePrimes R m = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro r hr
  obtain ⟨hr,hdiv,hlt⟩ := Finset.mem_filter.mp hr
  have hp := (Nat.mem_primesLE.mp hr).2
  have hdvd : r ∣ m := (dvd_pow_self r (by decide : 2≠0)).trans hdiv
  rcases hm with hs | ⟨q,hq,he⟩
  · exact Nat.squarefree_iff_prime_squarefree.mp hs r hp (by simpa only [sq] using hdiv)
  · rw [←he] at hdvd
    have hrq : r ∣ q := (hp.dvd_mul.mp hdvd).elim id id
    have heq := (Nat.prime_dvd_prime_iff_eq hp hq).mp hrq
    rw [heq,sq,he] at hlt
    exact (lt_irrefl _ hlt)

private theorem properSquarePrimes_tail {N R m : ℕ} (hm : 0 < m) (hN : m ≤ N)
    (h : ¬squarefreeOrPrimeSquare m) (he : properSquarePrimes R m=∅) : m∈largeSquares N R := by
  have hs : ¬Squarefree m := fun hs => h (Or.inl hs)
  simp only [Nat.squarefree_iff_prime_squarefree,not_forall,not_not] at hs
  obtain ⟨r,hr,hd⟩ := hs
  have hd' : r^2 ∣ m := by simpa only [sq] using hd
  have hlt : r^2 < m := lt_of_le_of_ne (Nat.le_of_dvd hm hd') (fun e => h (Or.inr ⟨r,hr,by simpa only [sq] using e⟩))
  have hrR : R < r := by
    by_contra! hh
    have hmem : r∈properSquarePrimes R m := Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hh,hr⟩,hd',hlt⟩
    simp [he] at hmem
  have hrm := Nat.le_of_dvd hm ((dvd_pow_self r (by decide : 2≠0)).trans hd')
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm,hN⟩,r,Finset.mem_Icc.mpr ⟨hrR,hrm.trans hN⟩,hd'⟩

private noncomputable def selbergSquarePolynomial (N R p : ℕ) : ℝ :=
  let m := p+2
  let c : ℝ := (properSquarePrimes R m).card
  if m ≤ N then normalizedLambda p * (secondMangoldt m / (Real.log m)^2) * ((1-c)*(2-c)/2) else 0

private theorem squarePolynomial_cut (N R p : ℕ) :
    selbergSquarePolynomial N R p = if p+2 ≤ N ∧ properSquarePrimes R (p+2)=∅ then
      normalizedLambda p * (secondMangoldt (p+2) / (Real.log ((p+2:ℕ):ℝ))^2) else 0 := by
  classical
  unfold selbergSquarePolynomial
  dsimp only
  generalize hm₀ : p+2=m
  have hm : 0 < m := by omega
  by_cases hN : m ≤ N
  · rw [ite_eq_left hN]
    by_cases he : properSquarePrimes R m=∅
    · simp [he,hN]
    · rw [ite_eq_right (fun h => he h.2)]
      by_cases hz : secondMangoldt m=0
      · simp [hz]
      · have hsub : properSquarePrimes R m ⊆ m.primeFactors := by
          intro r hr
          obtain ⟨hpr,hd,_⟩ := Finset.mem_filter.mp hr
          exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primesLE.mp hpr).2,(dvd_pow_self r (by decide : 2≠0)).trans hd,hm.ne'⟩
        have hc := (Finset.card_le_card hsub).trans (second_prime_support (lt_of_le_of_ne (second_bounds hm).1 (Ne.symm hz)))
        have hl := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
        have hval : (properSquarePrimes R m).card=1 ∨ (properSquarePrimes R m).card=2 := by omega
        rcases hval with h₁ | h₂
        · simp [h₁]
        · simp [h₂]
  · simp [hN]

-- Two Möbius divisor sums and prime-square congruences give the full weight.
theorem chen_square_polynomial_divisors (N R p : ℕ) :
    let m := p+2
    let c := ∑ r ∈ Nat.primesLE R, if r^2 ∣ m ∧ r^2 < m then (1:ℝ) else 0
    selbergSquarePolynomial N R p = if m ≤ N then
      (-(∑ d ∈ p.divisors, (ArithmeticFunction.moebius d:ℝ)*Real.log d)/Real.log p) *
      ((∑ e ∈ m.divisors, (ArithmeticFunction.moebius e:ℝ)*(Real.log ((m/e:ℕ):ℝ))^2)/(Real.log m)^2) *
      ((1-c)*(2-c)/2) else 0 := by
  classical
  intro m c
  have hlambda : -(∑ d ∈ p.divisors, (ArithmeticFunction.moebius d:ℝ)*Real.log d)=ArithmeticFunction.vonMangoldt p := by
    have h := ArithmeticFunction.sum_moebius_mul_log_eq (n:=p)
    change (∑ d ∈ p.divisors, (ArithmeticFunction.moebius d:ℝ)*Real.log d)= -ArithmeticFunction.vonMangoldt p at h
    rw [h,neg_neg]
  have hc : c=((properSquarePrimes R m).card:ℝ) := by simp only [c,Finset.sum_boole,properSquarePrimes]
  rw [hlambda,←second_mangoldt_divisors,hc]
  rfl

private theorem squarePolynomial_comparison (N R p : ℕ) :
    selbergChen N p ≤ selbergSquarePolynomial N R p ∧ selbergSquarePolynomial N R p ≤ 1 ∧
    selbergSquarePolynomial N R p ≤ selbergChen N p + squareError N R p := by
  classical
  rw [squarePolynomial_cut]
  have hE : 0 ≤ squareError N R p := by unfold squareError; split <;> norm_num
  by_cases hs : p+2 ≤ N ∧ squarefreeOrPrimeSquare (p+2)
  · rw [ite_eq_left ⟨hs.1,properSquarePrimes_empty hs.2⟩,←show selbergChen N p = _ from ite_eq_left hs]
    exact ⟨le_rfl,(selbergChen_bounds _ _).2,le_add_of_nonneg_right hE⟩
  · rw [show selbergChen N p=0 from ite_eq_right hs]
    split
    · rename_i hg
      have htail := properSquarePrimes_tail (by omega : 0 < p+2) hg.1 (fun h => hs ⟨hg.1,h⟩) hg.2
      rw [squareError,ite_eq_left htail,zero_add]
      have h := second_bounds (by omega : 0 < p+2)
      have hlog := Real.log_pos (by exact_mod_cast (show 1 < p+2 by omega) : (1:ℝ) < ((p+2:ℕ):ℝ))
      have hb := (mul_le_of_le_one_right (normalizedLambda_bounds p).1 ((div_le_one (sq_pos_of_pos hlog)).mpr h.2)).trans (normalizedLambda_bounds p).2
      exact ⟨mul_nonneg (normalizedLambda_bounds p).1 (div_nonneg h.1 (sq_nonneg _)),hb,hb⟩
    · simpa only [zero_add] using (show (0:ℝ) ≤ 0 ∧ (0:ℝ) ≤ 1 ∧ 0 ≤ squareError N R p from ⟨le_rfl,zero_le_one,hE⟩)

-- Both copies of the full divisor weight can be truncated at once. The bound
-- holds at each target, so no exceptional starting points are introduced.
theorem chen_square_polynomial_error (n N R : ℕ) (hR : 0 < R) :
    pairWeight (selbergChen N) n ≤ pairWeight (selbergSquarePolynomial N R) n ∧
    pairWeight (selbergSquarePolynomial N R) n ≤ pairWeight (selbergChen N) n + (2*(N/R):ℕ) := by
  classical
  let F := selbergChen N
  let G := selbergSquarePolynomial N R
  let E := squareError N R
  let I := Finset.range (n+1)
  have hpt (a : ℕ) : G a*G (n-a) ≤ F a*F (n-a)+E a+E (n-a) := by
    have ha := squarePolynomial_comparison N R a
    have hb := squarePolynomial_comparison N R (n-a)
    have h₁ := mul_le_mul_of_nonneg_right (show G a-F a ≤ E a by dsimp only [G,F,E]; linarith only [ha.2.2])
      ((selbergChen_bounds N (n-a)).1.trans hb.1)
    have h₂ := mul_le_of_le_one_right (show 0 ≤ E a by dsimp [E,squareError]; split <;> norm_num) hb.2.1
    have h₃ := mul_le_mul_of_nonneg_left (show G (n-a)-F (n-a) ≤ E (n-a) by dsimp only [G,F,E]; linarith only [hb.2.2]) (selbergChen_bounds N a).1
    have h₄ := mul_le_of_le_one_left (show 0 ≤ E (n-a) by dsimp [E,squareError]; split <;> norm_num) (selbergChen_bounds N a).2
    change (G a-F a)*G (n-a) ≤ _ at h₁
    change _ ≤ E a at h₂
    change F a*(G (n-a)-F (n-a)) ≤ _ at h₃
    change _ ≤ E (n-a) at h₄
    dsimp only [G,F,E] at *
    linarith only [h₁,h₂,h₃,h₄]
  have hsum := Finset.sum_le_sum (s:=I) fun a _ => hpt a
  simp only [Finset.sum_add_distrib] at hsum
  have h₁ : ∑ a ∈ I, E a ≤ ((largeSquares N R).card:ℝ) := squareError_sum id (fun _ _ _ _ h => h)
  have h₂ : ∑ a ∈ I, E (n-a) ≤ ((largeSquares N R).card:ℝ) := by
    apply squareError_sum
    intro a ha b hb he
    have := Finset.mem_range.mp ha
    have := Finset.mem_range.mp hb
    change n-a=n-b at he
    omega
  have h₃ : ((largeSquares N R).card:ℝ) ≤ ((N/R:ℕ):ℝ) := by exact_mod_cast largeSquares_card N R hR
  change pairWeight G n ≤ pairWeight F n + _ + _ at hsum
  constructor
  · exact Finset.sum_le_sum (fun a _ => mul_le_mul (squarePolynomial_comparison N R a).1
      (squarePolynomial_comparison N R (n-a)).1 (selbergChen_bounds N _).1
      ((selbergChen_bounds N _).1.trans (squarePolynomial_comparison N R a).1))
  · push_cast
    change pairWeight G n ≤ pairWeight F n + _
    linarith only [hsum,h₁,h₂,h₃]

theorem chen_square_polynomial_full {X H n : ℕ} (hn : n∈exceptions X H) (N R : ℕ) (hR : 0 < R) :
    pairWeight (selbergSquarePolynomial N R) n ≤ (2*n.sqrt*Nat.log 2 n + 2*(N/R) : ℕ) := by
  rw [Nat.cast_add]
  exact (chen_square_polynomial_error n N R hR).2.trans (add_le_add_left (chen_selberg_full hn N) _)

-- The linear sieve and Bombieri–Vinogradov input are from the verified
-- community module Conjectures.Goldbach.RoughFifthMass.
-- A fixed class modulo six and a forward divisor condition select one reduced
-- residue modulo 6d, including the case d=1.
private theorem forward_residue {d : ℕ} (hd : 0 < d) (hc : Nat.Coprime 6 d) :
    ∃ r < 6*d, r.Coprime (6*d) ∧ ∀ p : ℕ,
      (Nat.mod p 6=5 ∧ d ∣ p+2) ↔ Nat.mod p (6*d)=r := by
  let u := d-2
  let crt := Nat.chineseRemainder hc 5 u
  let r : ℕ := crt.val
  have h₆ : Nat.ModEq 6 r 5 := crt.property.1
  have hd' : Nat.ModEq d r u := crt.property.2
  have hr : r < 6*d := Nat.chineseRemainder_lt_mul hc _ _ (by decide) hd.ne'
  have huc : u.Coprime d := by
    by_cases hh : d=1
    · simp [hh]
    · exact (Nat.coprime_self_sub_left (show 2 ≤ d by omega)).mpr (hc.coprime_dvd_left (by decide : 2 ∣ 6))
  have hu : Nat.ModEq d (u+2) 0 := by
    apply Nat.modEq_zero_iff_dvd.mpr
    by_cases hh : d=1
    · simp [hh]
    · have heq : u+2=d := Nat.sub_add_cancel (by omega)
      rw [heq]
  refine ⟨r,hr,Nat.Coprime.mul_right (show r.Coprime 6 from h₆.gcd_eq.trans (by decide))
    (show r.Coprime d from hd'.gcd_eq.trans huc),?_⟩
  intro p
  have hmod : Nat.mod p (6*d)=r ↔ Nat.ModEq (6*d) p r := by
    change HMod.hMod p (6*d)=r ↔ HMod.hMod p (6*d)=HMod.hMod r (6*d)
    rw [Nat.mod_eq_of_lt hr]
  rw [hmod,←Nat.modEq_and_modEq_iff_modEq_mul hc]
  constructor
  · rintro ⟨h₁,h₂⟩
    have h₁' : Nat.ModEq 6 p 5 := h₁
    have h₂' := (Nat.modEq_zero_iff_dvd.mpr h₂).trans hu.symm
    exact ⟨h₁'.trans h₆.symm,(h₂'.add_right_cancel' 2).trans hd'.symm⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨h₁.trans h₆,Nat.modEq_zero_iff_dvd.mp (((h₂.trans hd').add_right 2).trans hu)⟩

private theorem forward_bv_endpoint (x D : ℕ) :
    let S := (Finset.Icc 1 D).filter fun d => Nat.Coprime 6 d
    (∑ d ∈ S, |(∑ p ∈ (Finset.Ioc 0 x).filter (fun p => Nat.mod p 6=5 ∧ d ∣ p+2),
      ArithmeticFunction.vonMangoldt p)-(x:ℝ)/(6*d).totient|) ≤
        ∑ q ∈ Finset.Icc 1 (6*D), (OAI.LargePrimeGaps.endpointError x q:ℝ) := by
  classical
  intro S
  let f (q : ℕ) := (OAI.LargePrimeGaps.endpointError x q:ℝ)
  have hpt (d : ℕ) (h : d∈S) : |(∑ p ∈ (Finset.Ioc 0 x).filter (fun p => Nat.mod p 6=5 ∧ d ∣ p+2),
      ArithmeticFunction.vonMangoldt p)-(x:ℝ)/(6*d).totient| ≤ f (6*d) := by
    obtain ⟨hi,hc⟩ := Finset.mem_filter.mp h
    obtain ⟨r,hr,hrc,hp⟩ := forward_residue (Finset.mem_Icc.mp hi).1 hc
    have he : (Finset.Ioc 0 x).filter (fun p => Nat.mod p 6=5 ∧ d ∣ p+2) =
        (Finset.Ioc 0 x).filter (fun p => Nat.mod p (6*d)=r) := Finset.filter_congr fun p _ => hp p
    rw [he]
    exact OAI.LargePrimeGaps.endpointClassError_le x hr hrc
  refine (Finset.sum_le_sum hpt).trans ?_
  have hi : Set.InjOn (fun d : ℕ => 6*d) (S : Set ℕ) := fun _ _ _ _ h => by dsimp at h; omega
  rw [←Finset.sum_image (f:=f) hi]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · apply Finset.image_subset_iff.mpr
    intro d hd
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  · intro q _ _; exact (OAI.LargePrimeGaps.endpointError x q).coe_nonneg

-- Below the square-root level the forward shifted prime sums can be replaced
-- simultaneously by their actual arithmetic progression means.
theorem chen_forward_divisor_distribution (σ A : ℝ) (hσ : σ < 1/2) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in Filter.atTop, ∀ D : ℕ, (6*D:ℕ) ≤ ⌊(x:ℝ)^σ⌋₊ →
      (∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime 6 d),
        |(∑ p ∈ (Finset.Ioc 0 x).filter (fun p => Nat.mod p 6=5 ∧ d ∣ p+2), ArithmeticFunction.vonMangoldt p) -
          (x:ℝ)/(6*d).totient|) ≤ C*x*(Real.log x)^(-A) := by
  obtain ⟨C,hC,hbv⟩ := OAI.LargePrimeGaps.roughFifthBVSubHalf σ A hσ hA
  refine ⟨C,hC,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hbv] with x hx
  intro D hD
  exact (forward_bv_endpoint x D).trans ((Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc_right hD) (fun q _ _ => (OAI.LargePrimeGaps.endpointError x q).coe_nonneg)).trans hx)

open GoldbachRoughFifth RoughFifthGeometry
open MathlibNt.SieveTheory.LinearSieve MathlibNt.SieveTheory.SwitchingPrinciple

private def fifthClass (x : ℕ) : Finset ℕ :=
  (Finset.Ioc 0 x).filter fun p => Nat.mod p 6=5

private noncomputable def forwardSieve (x : ℕ) (he : Even x) : BoundingSieve :=
  { centralSieve x he with
    support := (fifthClass x).image (fun p => p+2)
    weights := fun m => ArithmeticFunction.vonMangoldt (m-2)
    weights_nonneg := fun _ => ArithmeticFunction.vonMangoldt_nonneg
    totalMass := (x:ℝ)/2 }

private theorem forward_rem {x : ℕ} (he : Even x) (d : ℕ) (hd : Nat.Coprime 6 d) :
    (forwardSieve x he).rem d = (∑ p ∈ (Finset.Ioc 0 x).filter (fun p => Nat.mod p 6=5 ∧ d ∣ p+2),
      ArithmeticFunction.vonMangoldt p) - (x:ℝ)/(6*d).totient := by
  classical
  have hsum : (forwardSieve x he).multSum d = ∑ p ∈ (Finset.Ioc 0 x).filter (fun p => Nat.mod p 6=5 ∧ d ∣ p+2), ArithmeticFunction.vonMangoldt p := by
    change (∑ m ∈ (fifthClass x).image (fun p => p+2), if d ∣ m then ArithmeticFunction.vonMangoldt (m-2) else 0) = _
    rw [Finset.sum_image (fun _ _ _ _ h => Nat.add_right_cancel h)]
    simp only [Nat.add_sub_cancel,←Finset.sum_filter,fifthClass,Finset.filter_filter]
  rw [BoundingSieve.rem,hsum]
  congr 1
  change ((d.totient:ℝ))⁻¹*((x:ℝ)/2)=_
  rw [Nat.totient_mul hd,show Nat.totient 6=2 by decide,Nat.cast_mul,Nat.cast_ofNat]
  ring

private theorem forward_sifted (x : ℕ) (he : Even x) :
    (forwardSieve x he).siftedSum = ∑ p ∈ (fifthClass x).filter (fun p => (GoldbachRoughFifth.primorial x).Coprime (p+2)),
      ArithmeticFunction.vonMangoldt p := by
  classical
  change (∑ m ∈ (fifthClass x).image (fun p => p+2), if (GoldbachRoughFifth.primorial x).Coprime m then ArithmeticFunction.vonMangoldt (m-2) else 0) = _
  rw [Finset.sum_image (fun _ _ _ _ h => Nat.add_right_cancel h)]
  simp only [Nat.add_sub_cancel,Finset.sum_filter]

private theorem forward_level_cut : ∀ᶠ x : ℕ in Filter.atTop,
    6*level x ≤ ⌊(x:ℝ)^(19/40:ℝ)⌋₊ := by
  have hl := ((tendsto_rpow_atTop (by norm_num : 0 < (1/40:ℝ))).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (6:ℝ)
  filter_upwards [hl,Filter.eventually_ge_atTop (1:ℕ)] with x hx hx₁
  have hp : 0 < (x:ℝ) := by exact_mod_cast hx₁
  apply (Nat.le_floor_iff (by positivity)).mpr
  rw [Nat.cast_mul,Nat.cast_ofNat]
  calc
    6*(level x:ℝ) ≤ (x:ℝ)^(1/40:ℝ)*(x:ℝ)^(9/20:ℝ) :=
      mul_le_mul hx (Nat.floor_le (by positivity)) (Nat.cast_nonneg _) (by positivity)
    _ = _ := by rw [←Real.rpow_add hp]; norm_num

private theorem forward_rosser_main : ∃ k : ℝ, 0 < k ∧ ∀ᶠ x : ℕ in Filter.atTop, ∀ he : Even x,
    k*sieveDensity x ≤ (forwardSieve x he).mainSum (lowerRosserWeight (GoldbachRoughFifth.primorial x) (level x)) := by
  obtain ⟨K,hK,hlocal⟩ := short_interval_product_input
  obtain ⟨k,hk,D₀,hmain⟩ := RoughFifthSieve.fixedLowerDensity hK
  refine ⟨k,hk,?_⟩
  filter_upwards [tendsto_level.eventually (Filter.eventually_ge_atTop D₀),eventually_fifth_factor_cutoffs,Filter.eventually_ge_atTop (32:ℕ)] with x hD hc hx
  intro he
  let D := level x
  let z := ⌈(D:ℝ)^(1/(11/5:ℝ))⌉₊
  have hcut (p : ℕ) (hp : p∈(GoldbachRoughFifth.primorial x).primeFactors) : p < z := by
    rw [primorial_factors] at hp
    exact (hc p (Finset.mem_filter.mp hp).2.2.1).1
  have hz : 2 ≤ z := (hc 2 (by norm_num; omega)).1.le
  obtain ⟨hprod,htab⟩ := local_sieve_table x he D z hcut
  change k*sieveDensity x ≤ (centralSieve x he).mainSum _
  rw [htab,←hprod]
  exact hmain D hD (centralSieve x he) (hlocal x he) hz

-- Forward sieve mass in the residue that can supply two summands for a 4 mod 6 target.
theorem chen_forward_rough_mass : ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in Filter.atTop,
    6 ∣ x → c*(x:ℝ)/Real.log x ≤
      ∑ p ∈ (fifthClass x).filter (fun p => (GoldbachRoughFifth.primorial x).Coprime (p+2)), ArithmeticFunction.vonMangoldt p := by
  classical
  obtain ⟨k,hk,hm⟩ := forward_rosser_main
  obtain ⟨b,hb,hden⟩ := sieveDensity_invlog_lower
  obtain ⟨C,hC,hbv⟩ := chen_forward_divisor_distribution (19/40) 2 (by norm_num) (by norm_num)
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (4*C/(k*b))
  refine ⟨k*b/4,by positivity,?_⟩
  filter_upwards [hm,hbv,forward_level_cut,hlog,Filter.eventually_ge_atTop (32:ℕ),eventually_fifth_factor_cutoffs] with x hmain hdist hcut hlogx hx hc
  intro hx6
  have he : Even x := even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 6) hx6)
  let S := forwardSieve x he
  let D := level x
  let P := GoldbachRoughFifth.primorial x
  let w := lowerRosserWeight P D
  have hpos : 0 < Real.log (x:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hP : Nat.Coprime 6 P := (primorial_coprime x).symm.coprime_dvd_left hx6
  have primes (p : ℕ) (hp : p∈P.primeFactors) : p < D := by
    change p∈(GoldbachRoughFifth.primorial x).primeFactors at hp
    rw [primorial_factors] at hp
    exact (hc p (Finset.mem_filter.mp hp).2.2.1).2
  have hcert := lowerRosserWeight_certificate (primorial_squarefree x) (primorial_squarefree x).ne_zero primes
  have hL := mainSum_sub_lowerErrSum_le_siftedSum (S:=S) D w hcert (lowerRosserWeight_hasLowerLevelSupport P D)
  have herr : lowerErrSum S D w ≤ C*x*(Real.log x)^(-(2:ℝ)) := by
    let G := P.divisors.filter (fun d => d < D)
    let T := (Finset.Icc 1 D).filter fun d => Nat.Coprime 6 d
    let e (d : ℕ) := |(∑ p ∈ (Finset.Ioc 0 x).filter (fun p => Nat.mod p 6=5 ∧ d ∣ p+2), ArithmeticFunction.vonMangoldt p) - (x:ℝ)/(6*d).totient|
    have hsub : G ⊆ T := by
      intro d hd
      obtain ⟨hm,hlt⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hm,hlt.le⟩,hP.coprime_dvd_right (Nat.dvd_of_mem_divisors hm)⟩
    calc
      _ ≤ ∑ d ∈ G, e d := by
        apply Finset.sum_le_sum
        intro d hd
        have hdc := (Finset.mem_filter.mp (hsub hd)).2
        change |lowerRosserWeight P D d| * |(forwardSieve x he).rem d| ≤ _
        rw [forward_rem he d hdc]
        exact mul_le_of_le_one_left (abs_nonneg _) (abs_lowerRosserWeight_le_one P D d)
      _ ≤ ∑ d ∈ T, e d := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
      _ ≤ _ := hdist D hcut
  have hlow := mul_le_mul_of_nonneg_left (hmain he) (by positivity : 0 ≤ (x:ℝ)/2)
  have hdens := mul_le_mul_of_nonneg_left (hden x (by omega) he) (by positivity : 0 ≤ ((x:ℝ)/2)*k)
  have hsmall : C*(x:ℝ)*(Real.log x)^(-(2:ℝ)) ≤ (k*b/4)*x/Real.log x := by
    have hl := (div_le_iff₀ (mul_pos hk hb)).mp hlogx
    change 4*C ≤ Real.log (x:ℝ)*(k*b) at hl
    rw [Real.rpow_neg hpos.le,Real.rpow_two,←div_eq_mul_inv]
    apply (div_le_div_iff₀ (sq_pos_of_pos hpos) hpos).mpr
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg x)) hpos.le]
  change (x:ℝ)/2*S.mainSum w-lowerErrSum S D w ≤ S.siftedSum at hL
  rw [←forward_sifted x he]
  change _ ≤ S.siftedSum
  change (x:ℝ)/2*(k*sieveDensity x) ≤ (x:ℝ)/2*S.mainSum w at hlow
  have hex : ((x:ℝ)/2*k)*(b/Real.log x) = (k*b/4)*x/Real.log x+(k*b/4)*x/Real.log x := by ring
  rw [hex] at hdens
  linarith only [hL,herr,hlow,hdens,hsmall]

private theorem fifth_power_rough {x p j : ℕ} (hx : x=6^j) (hp : p∈fifthClass x)
    (hcop : (GoldbachRoughFifth.primorial x).Coprime (p+2)) : x < (p+2).minFac^5 := by
  let r := (p+2).minFac
  have hr : r.Prime := Nat.minFac_prime (by omega : p+2≠1)
  have hdiv : r ∣ p+2 := Nat.minFac_dvd _
  have h5 : Nat.ModEq 6 p 5 := (Finset.mem_filter.mp hp).2
  have h6 : (p+2).Coprime 6 := (h5.add_right 2).gcd_eq.trans (by decide)
  have hnd : ¬r ∣ x := by
    intro hx'
    rw [hx] at hx'
    have hh := Nat.dvd_gcd hdiv (hr.dvd_of_dvd_pow hx')
    rw [show (p+2).gcd 6=1 from h6] at hh
    exact hr.not_dvd_one hh
  by_contra! hsmall
  have hle : r ≤ x := (Nat.le_self_pow (by decide : 5≠0) r).trans hsmall
  have hs : r∈sievingPrimes x := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hr,hsmall,hnd⟩
  have hP : r ∣ GoldbachRoughFifth.primorial x := Finset.dvd_prod_of_mem id hs
  have he := Nat.dvd_gcd hP hdiv
  rw [show (GoldbachRoughFifth.primorial x).gcd (p+2)=1 from hcop] at he
  exact hr.not_dvd_one he

-- The square root contribution from prime powers can be removed uniformly.
-- On powers of six the sieve omits just the primes two and three, both already
-- excluded by the chosen residue of p+2.
theorem chen_forward_rough_primes : ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in Filter.atTop,
    (∃ j : ℕ, x=6^j) → c*x ≤
      ((((fifthClass x).filter fun p => p.Prime ∧ x < (p+2).minFac^5).card):ℝ)*(Real.log x)^2 := by
  classical
  obtain ⟨k,hk,hmain⟩ := chen_forward_rough_mass
  have hsmall := eventually_bvPrimePower_cost 1 (k/2) (by positivity)
  refine ⟨k/2,by positivity,?_⟩
  filter_upwards [hmain,hsmall,Filter.eventually_ge_atTop (6:ℕ)] with x hm hs hx
  rintro ⟨j,hj⟩
  have hdiv : 6 ∣ x := by
    cases j with
    | zero => have h := (show x=1 by simpa only [pow_zero] using hj); omega
    | succ j => rw [hj,pow_succ]; exact dvd_mul_left _ _
  have hmass := hm hdiv
  have hl : 0 < Real.log (x:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hcap := hs 1 (by simpa using (Real.one_le_rpow (by exact_mod_cast (show 1 ≤ x by omega)) (by norm_num : 0 ≤ (9/20:ℝ))))
  rw [Nat.cast_one,one_mul,Real.rpow_one] at hcap
  let S := (fifthClass x).filter (fun p => (GoldbachRoughFifth.primorial x).Coprime (p+2))
  let T := (fifthClass x).filter (fun p => p.Prime ∧ x < (p+2).minFac^5)
  have hsub : S.filter Nat.Prime ⊆ T := by
    intro p hp
    obtain ⟨hg,hp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hc,hr⟩ := Finset.mem_filter.mp hg
    exact Finset.mem_filter.mpr ⟨hc,hp,fifth_power_rough hj hc hr⟩
  have hsum : (∑ p ∈ S.filter Nat.Prime, ArithmeticFunction.vonMangoldt p) ≤ (T.card:ℝ)*Real.log x := by
    calc
      _ ≤ ∑ _p ∈ S.filter Nat.Prime, Real.log x := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hg,hp'⟩ := Finset.mem_filter.mp hp
        have hle := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).1).2
        rw [ArithmeticFunction.vonMangoldt_apply_prime hp']
        exact Real.log_le_log (by exact_mod_cast hp'.pos) (by exact_mod_cast hle)
      _ ≤ _ := by simp only [Finset.sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) hl.le
  have herr : (∑ p ∈ S.filter (fun p => ¬p.Prime), ArithmeticFunction.vonMangoldt p) ≤ Chebyshev.psi x-Chebyshev.theta x := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hs,hn⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1,hn⟩
    · exact fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hsplit := Finset.sum_filter_add_sum_filter_not S Nat.Prime ArithmeticFunction.vonMangoldt
  change k*x/Real.log x ≤ ∑ p ∈ S, ArithmeticFunction.vonMangoldt p at hmass
  rw [←hsplit] at hmass
  have htotal := hmass.trans (add_le_add hsum (herr.trans hcap))
  rw [show k*(x:ℝ)/Real.log x=k/2*x/Real.log x+k/2*x/Real.log x by ring] at htotal
  have hpp : k/2*x/Real.log x ≤ (T.card:ℝ)*Real.log x := by linarith only [htotal]
  have hg := (div_le_iff₀ hl).mp hpp
  simpa only [sq,mul_assoc] using hg

-- Pass from six-adic scales to every upper bound. At most the last two values
-- can have five factors, because their shifted product would have to exceed x.
theorem chen_forward_four_factor_floor : ∃ c : ℝ, 0 < c ∧ ∀ᶠ U : ℕ in Filter.atTop,
    c*(U:ℝ) ≤ (((Finset.Ioc 0 U).filter (fun p => Nat.mod p 6=5 ∧ p.Prime ∧
      (p+2).primeFactorsList.length ≤ 4 ∧ U < 6*(p+2).minFac^5)).card:ℝ)*(Real.log U)^2 := by
  classical
  obtain ⟨k,hk,hcount⟩ := chen_forward_rough_primes
  let x (U : ℕ) := 6^Nat.log 6 U
  have hxU (U : ℕ) : U < 6*x U := by simpa only [x,pow_succ,Nat.mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < 6) U
  have htop : Filter.Tendsto x Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop_atTop.mpr
    intro t
    exact ⟨6*t,fun U hU => by have := hxU U; omega⟩
  have habs := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : 0 < (1:ℝ))).bound (show 0 < k/4 by positivity)
  refine ⟨k/12,by positivity,?_⟩
  filter_upwards [htop.eventually hcount,htop.eventually (Filter.eventually_ge_atTop (6:ℕ)),
    htop.eventually ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually habs),Filter.eventually_ge_atTop (1:ℕ)] with U hcx hx6 herr hU
  let y := x U
  have hy : y ≤ U := Nat.pow_log_le_self _ (by omega)
  have hUy : U < 6*y := hxU U
  let T := (fifthClass y).filter (fun p => p.Prime ∧ y < (p+2).minFac^5)
  let A := (Finset.Ioc 0 U).filter (fun p => Nat.mod p 6=5 ∧ p.Prime ∧ (p+2).primeFactorsList.length ≤ 4 ∧ U < 6*(p+2).minFac^5)
  have hsub : T ⊆ A ∪ Finset.Icc (y-1) y := by
    intro p hp
    obtain ⟨h5,hpr,hr⟩ := Finset.mem_filter.mp hp
    obtain ⟨hi,hmod⟩ := Finset.mem_filter.mp h5
    obtain ⟨hp₀,hpy⟩ := Finset.mem_Ioc.mp hi
    by_cases he : p+2 ≤ y
    · have hl : (p+2).primeFactorsList.length ≤ 4 := by
        have hprod : (p+2).minFac^(p+2).primeFactorsList.length ≤ (p+2).primeFactorsList.prod := by
          apply List.pow_length_le_prod
          intro q hq
          exact Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hq).two_le (Nat.dvd_of_mem_primeFactorsList hq)
        rw [Nat.prod_primeFactorsList (by omega)] at hprod
        by_contra! hbad
        have hp5 := Nat.pow_le_pow_right (Nat.minFac_pos (p+2)) (by omega : 5 ≤ (p+2).primeFactorsList.length)
        omega
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp₀,hpy.trans hy⟩,hmod,hpr,hl,by omega⟩)
    · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega,hpy⟩)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have htwo : (Finset.Icc (y-1) y).card ≤ 2 := by rw [Nat.card_Icc]; omega
  have hdiff : (T.card:ℝ) ≤ A.card+2 := by exact_mod_cast (show T.card ≤ A.card+2 by omega)
  have hmain : k*(y:ℝ) ≤ (T.card:ℝ)*(Real.log y)^2 := hcx ⟨_,rfl⟩
  have hlog : 0 ≤ Real.log (y:ℝ) := Real.log_natCast_nonneg _
  change ‖Real.log (y:ℝ) ^ (2:ℝ)‖ ≤ k/4 * ‖(y:ℝ)^(1:ℝ)‖ at herr
  rw [Real.rpow_two,Real.rpow_one,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),abs_of_nonneg (Nat.cast_nonneg _)] at herr
  have hscale : (U:ℝ) ≤ 6*(y:ℝ) := by exact_mod_cast hUy.le
  have hlogU : (Real.log (y:ℝ))^2 ≤ (Real.log (U:ℝ))^2 := pow_le_pow_left₀ hlog (Real.log_le_log (by exact_mod_cast (show 0 < y by omega)) (by exact_mod_cast hy)) 2
  change k/12*(U:ℝ) ≤ (A.card:ℝ)*(Real.log U)^2
  linarith only [hmain,mul_le_mul_of_nonneg_right hdiff (sq_nonneg (Real.log y)),herr,
    mul_le_mul_of_nonneg_left hscale hk.le,mul_le_mul_of_nonneg_left hlogU (Nat.cast_nonneg A.card)]

-- The convolution estimate and triple factor boxes come from the verified
-- community module Conjectures.Cuts.Taske724d7d203de1af512de02c5.
-- Switching the sign of the prime shift leaves the principal character term
-- unchanged. The bound holds simultaneously for every bounded sieve weight.
private noncomputable def switchedClassMass (f : ℕ → ℝ) (Y q a : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 Y).filter (fun n => Nat.ModEq q n a), f n

theorem chen_switched_sign_distribution (A : ℝ) (hA : 0 < A) (hA' : A ≤ 100) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in Filter.atTop, ∀ M L U : ℕ, ∀ α : ℕ → ℝ,
      (∀ m, M < m → α m=0) → (∀ m, |α m| ≤ 1) → (M:ℝ)*(U:ℝ) ≤ (x:ℝ) →
      (Real.log x)^40 ≤ (M:ℝ) → (Real.log x)^40 ≤ (U:ℝ) → (x:ℝ)^(1/8:ℝ)/2 ≤ (L:ℝ) →
      (U:ℝ) ≤ (L:ℝ)*(1+(Real.log x)^(-(20:ℝ))) →
      (U:ℝ) ≤ (x:ℝ)^(1/3:ℝ)*(1+(Real.log x)^(-(20:ℝ))) →
      let z := Taske724d7d203de1af512de02c5_level x
      let β := Taske724d7d203de1af512de02c5_primeInd L U
      let f := Taske724d7d203de1af512de02c5_convSeq α β M U
      let S := (Finset.Icc 3 z).filter fun d => Nat.Coprime 2 d
      ∀ w : ℕ → ℝ, (∀ d ∈ S, |w d| ≤ 1) →
        |∑ d ∈ S, w d*(switchedClassMass f (M*U) d 2-switchedClassMass f (M*U) d (d-2))| ≤
          C*x*(Real.log x)^(-A) := by
  classical
  obtain ⟨K,hK,h⟩ := Taske724d7d203de1af512de02c5_conv_bv A hA hA'
  refine ⟨2*K,by positivity,?_⟩
  filter_upwards [h] with x hx
  intro M L U α hf ha hsize hM hU hL hLU hUX z β f S w hw
  let B (d : ℕ) := (1/(d.totient:ℝ))*∑ χ ∈ Taske724d7d203de1af512de02c5_nonprincipal d,
    ‖∑ n ∈ Finset.Icc 1 (M*U), (f n:ℂ)*χ (n:ZMod d)‖
  have hB (d : ℕ) : 0 ≤ B d := by dsimp [B]; positivity
  have hsum : ∑ d ∈ Finset.Icc 1 z, B d ≤ K*x*(Real.log x)^(-A) := hx M L U α hf ha hsize hM hU hL hLU hUX
  have hsub : S ⊆ Finset.Icc 1 z := (Finset.filter_subset _ _).trans (Finset.Icc_subset_Icc_left (by decide))
  have hpt (d : ℕ) (hd : d∈S) : |w d*(switchedClassMass f (M*U) d 2-switchedClassMass f (M*U) d (d-2))| ≤ 2*B d := by
    obtain ⟨hi,hcop⟩ := Finset.mem_filter.mp hd
    have hd3 := (Finset.mem_Icc.mp hi).1
    have hp : |Taske724d7d203de1af512de02c5_convDelta α β M U d 2| ≤ B d :=
      Taske724d7d203de1af512de02c5_conv_class_le _ _ _ _ _ _ (by omega) (by omega) hcop
    have hm : |Taske724d7d203de1af512de02c5_convDelta α β M U d (d-2)| ≤ B d :=
      Taske724d7d203de1af512de02c5_conv_class_le _ _ _ _ _ _ (by omega) (by omega)
        ((Nat.coprime_self_sub_left (by omega)).mpr hcop)
    have he : switchedClassMass f (M*U) d 2-switchedClassMass f (M*U) d (d-2) =
          Taske724d7d203de1af512de02c5_convDelta α β M U d 2 - Taske724d7d203de1af512de02c5_convDelta α β M U d (d-2) := by
      unfold Taske724d7d203de1af512de02c5_convDelta switchedClassMass Nat.ModEq
      dsimp only [f]
      rw [sub_sub_sub_cancel_right]
      congr 1
    rw [abs_mul,he]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hw d hd)).trans ((abs_sub _ _).trans
      ((add_le_add hp hm).trans_eq (two_mul _).symm))
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ S, 2*B d := Finset.sum_le_sum hpt
    _ ≤ _ := by
      rw [←Finset.mul_sum]
      have hs := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => hB d)).trans hsum
      linarith only [hs]

open Taske724d7d203de1af512de02c5_chen_triple_switch_aux

-- The cofactor weight can select an arbitrary subset of the two larger primes.
-- The progression classes may vary with the modulus and the small-prime box.
theorem chen_masked_switched_progressions : ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in Filter.atTop,
    let S := Finset.Icc 1 (Taske724d7d203de1af512de02c5_level x)
    ∀ (α : ℕ → ℕ → ℝ), (∀ j m, |α j m| ≤ TSw_alpha x j m) →
    ∀ a : ℕ → ℕ → ℕ, (∀ j d, d∈S → a j d < d ∧ (a j d).Coprime d) →
      (∑ j ∈ Finset.range (TSw_J x), ∑ d ∈ S,
        |Taske724d7d203de1af512de02c5_convDelta (α j) (TSw_beta x j)
          (TSw_M x j) (TSw_U x j) d (a j d)|) ≤ C*x*(Real.log x)^(-(39:ℝ)) := by
  classical
  obtain ⟨K,hK,hbox⟩ := Taske724d7d203de1af512de02c5_conv_bv 60 (by norm_num) (by norm_num)
  have hlo := (isLittleO_log_rpow_rpow_atTop 40 (by norm_num : 0 < (1/8:ℝ))).bound
    (show 0 < (1/2:ℝ) by norm_num)
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (1:ℝ)
  refine ⟨4*K,by positivity,?_⟩
  filter_upwards [hbox,TSw_geometry,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hlo,hlog,
    Filter.eventually_ge_atTop (1:ℕ)] with x hb hg hsmall hlog hx
  intro S α hα a ha
  have hx₁ : 1 ≤ (x:ℝ) := by exact_mod_cast hx
  have hxpos : 0 < (x:ℝ) := lt_of_lt_of_le zero_lt_one hx₁
  change 1 ≤ Real.log (x:ℝ) at hlog
  have hp : 0 < Real.log (x:ℝ) := lt_of_lt_of_le zero_lt_one hlog
  have hnon : 0 ≤ K*x*(Real.log x)^(-(60:ℝ)) := by positivity
  change ‖Real.log (x:ℝ)^(40:ℝ)‖ ≤ 1/2*‖(x:ℝ)^(1/8:ℝ)‖ at hsmall
  rw [show (40:ℝ)=(40:ℕ) by norm_num,Real.rpow_natCast,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg hp.le 40),abs_of_nonneg (Real.rpow_nonneg hxpos.le _)] at hsmall
  have hs := Real.one_le_rpow hx₁ (by norm_num : 0 ≤ (1/8:ℝ))
  have hz : (x:ℝ)^(1/8:ℝ) ≤ (Taske724d7d203de1af512de02c5_z x:ℝ) := Nat.le_ceil _
  have hz₁ : 1 ≤ Taske724d7d203de1af512de02c5_z x := by exact_mod_cast hs.trans hz
  have hδ : 0 ≤ TSw_delta x := by unfold TSw_delta; positivity
  let B (j : ℕ) := ∑ d ∈ S, |Taske724d7d203de1af512de02c5_convDelta (α j) (TSw_beta x j)
    (TSw_M x j) (TSw_U x j) d (a j d)|
  have hpt (j : ℕ) : B j ≤ K*x*(Real.log x)^(-(60:ℝ)) := by
    let L := TSw_L x j
    let U := TSw_U x j
    let M := TSw_M x j
    by_cases hlu : L ≤ U
    · have hL : (x:ℝ)^(1/8:ℝ) ≤ (L:ℝ) := hz.trans (by exact_mod_cast TSw_L_ge (x:=x) (j:=j))
      have hU := hL.trans (show (L:ℝ) ≤ (U:ℝ) by exact_mod_cast hlu)
      have hUpos : 0 < (U:ℝ) := (Real.rpow_pos_of_pos hxpos _).trans_le hU
      have hr : (U:ℝ) ≤ (x:ℝ)^(1/3:ℝ) := (show (U:ℝ) ≤ (Taske724d7d203de1af512de02c5_root x:ℝ) by exact_mod_cast TSw_U_le_root x j).trans (Nat.floor_le (by positivity))
      have hprod : (x:ℝ)^(1/8:ℝ)*(U:ℝ) ≤ x := calc
        _ ≤ (x:ℝ)^(1/8:ℝ)*(x:ℝ)^(1/3:ℝ) := mul_le_mul_of_nonneg_left hr (by positivity)
        _ = (x:ℝ)^(1/8+1/3:ℝ) := (Real.rpow_add hxpos _ _).symm
        _ ≤ (x:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num)
        _ = _ := Real.rpow_one _
      have hMreal : (x:ℝ)^(1/8:ℝ) ≤ (x:ℝ)/U := (le_div_iff₀ hUpos).mpr hprod
      have hflo : (x:ℝ)/U < (M:ℝ)+1 := Nat.lt_floor_add_one _
      have hm : (Real.log x)^40 ≤ (M:ℝ) := by linarith only [hsmall,hMreal,hflo,one_le_pow₀ hlog (n:=40)]
      have hMU : (M:ℝ)*(U:ℝ) ≤ x := (le_div_iff₀ hUpos).mp (Nat.floor_le (by positivity))
      have hcut (m : ℕ) (hm : M < m) : TSw_alpha x j m=0 := by
        obtain h|h := TSw_alpha_zero_or_one x j m
        · exact h
        · exact (Nat.not_le_of_gt hm (Nat.le_floor (TSw_alpha_spec h).2.2)).elim
      have hlast : (U:ℝ) ≤ (x:ℝ)^(1/3:ℝ)*(1+(Real.log x)^(-(20:ℝ))) := by
        exact hr.trans (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
      have hzero (m : ℕ) (hm' : M < m) : α j m=0 :=
        abs_nonpos_iff.mp ((hα j m).trans_eq (hcut m hm'))
      have hb' := hb M L U (α j) hzero (fun m => (hα j m).trans (TSw_alpha_le_one _ _ _))
        hMU hm (by linarith only [hsmall,hU,hs]) (by linarith only [hL,hs]) (TSw_U_le_L_mul hδ hz₁) hlast
      apply le_trans _ hb'
      exact Finset.sum_le_sum fun d hd =>
        Taske724d7d203de1af512de02c5_conv_class_le (α j) (TSw_beta x j) M U d (a j d)
          (Finset.mem_Icc.mp hd).1 (ha j d hd).1 (ha j d hd).2
    · have hzero (k : ℕ) : TSw_beta x j k=0 := by
        rcases TSw_beta_zero_or_one x j k with h|h
        · exact h
        · exact (hlu ((TSw_beta_spec h).1.trans (TSw_beta_spec h).2.1)).elim
      simpa only [B,Taske724d7d203de1af512de02c5_convDelta,Taske724d7d203de1af512de02c5_convSeq,
        hzero,mul_zero,ite_self,Finset.sum_const_zero,sub_zero,abs_zero] using hnon
  have hsum := Finset.sum_le_sum (s:=Finset.range (TSw_J x)) (fun j _ => hpt j)
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_range] at hsum
  have hJ := mul_le_mul_of_nonneg_right hg.1 hnon
  have hlogs : (Real.log x)^21*(Real.log x)^(-(60:ℝ)) = (Real.log x)^(-(39:ℝ)) := by
    rw [←Real.rpow_natCast,←Real.rpow_add hp]; norm_num
  change (∑ j ∈ Finset.range (TSw_J x), B j) ≤ _
  calc _ ≤ _ := hsum.trans hJ
       _ = (4*K)*x*((Real.log x)^21*(Real.log x)^(-(60:ℝ))) := by ring
       _ = _ := by rw [hlogs]


-- Apply the sign comparison to every actual factor box used for the switched
-- triples. Its first variable is the product of the two larger primes.
theorem chen_switched_triple_boxes : ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in Filter.atTop,
    let S := (Finset.Icc 3 (Taske724d7d203de1af512de02c5_level x)).filter fun d => Nat.Coprime 2 d
    ∀ w : ℕ → ℕ → ℝ, (∀ j d, d∈S → |w j d| ≤ 1) →
      (∑ j ∈ Finset.range (TSw_J x), |∑ d ∈ S, w j d *
        (switchedClassMass (TSw_seq x j) (TSw_M x j*TSw_U x j) d 2 -
         switchedClassMass (TSw_seq x j) (TSw_M x j*TSw_U x j) d (d-2))|) ≤ C*x*(Real.log x)^(-(39:ℝ)) := by
  classical
  obtain ⟨K,hK,hbox⟩ := chen_switched_sign_distribution 60 (by norm_num) (by norm_num)
  have hlo := (isLittleO_log_rpow_rpow_atTop 40 (by norm_num : 0 < (1/8:ℝ))).bound
    (show 0 < (1/2:ℝ) by norm_num)
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (1:ℝ)
  refine ⟨4*K,by positivity,?_⟩
  filter_upwards [hbox,TSw_geometry,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hlo,hlog,
    Filter.eventually_ge_atTop (1:ℕ)] with x hb hg hsmall hlog hx
  intro S w hw
  have hx₁ : 1 ≤ (x:ℝ) := by exact_mod_cast hx
  have hxpos : 0 < (x:ℝ) := lt_of_lt_of_le zero_lt_one hx₁
  change 1 ≤ Real.log (x:ℝ) at hlog
  have hp : 0 < Real.log (x:ℝ) := lt_of_lt_of_le zero_lt_one hlog
  have hnon : 0 ≤ K*x*(Real.log x)^(-(60:ℝ)) := by positivity
  change ‖Real.log (x:ℝ)^(40:ℝ)‖ ≤ 1/2*‖(x:ℝ)^(1/8:ℝ)‖ at hsmall
  rw [show (40:ℝ)=(40:ℕ) by norm_num,Real.rpow_natCast,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg hp.le 40),abs_of_nonneg (Real.rpow_nonneg hxpos.le _)] at hsmall
  have hs := Real.one_le_rpow hx₁ (by norm_num : 0 ≤ (1/8:ℝ))
  have hz : (x:ℝ)^(1/8:ℝ) ≤ (Taske724d7d203de1af512de02c5_z x:ℝ) := Nat.le_ceil _
  have hz₁ : 1 ≤ Taske724d7d203de1af512de02c5_z x := by exact_mod_cast hs.trans hz
  have hδ : 0 ≤ TSw_delta x := by unfold TSw_delta; positivity
  let B (j : ℕ) := |∑ d ∈ S, w j d*(switchedClassMass (TSw_seq x j) (TSw_M x j*TSw_U x j) d 2 -
      switchedClassMass (TSw_seq x j) (TSw_M x j*TSw_U x j) d (d-2))|
  have hpt (j : ℕ) : B j ≤ K*x*(Real.log x)^(-(60:ℝ)) := by
    let L := TSw_L x j
    let U := TSw_U x j
    let M := TSw_M x j
    by_cases hlu : L ≤ U
    · have hL : (x:ℝ)^(1/8:ℝ) ≤ (L:ℝ) := hz.trans (by exact_mod_cast TSw_L_ge (x:=x) (j:=j))
      have hU := hL.trans (show (L:ℝ) ≤ (U:ℝ) by exact_mod_cast hlu)
      have hUpos : 0 < (U:ℝ) := (Real.rpow_pos_of_pos hxpos _).trans_le hU
      have hr : (U:ℝ) ≤ (x:ℝ)^(1/3:ℝ) := (show (U:ℝ) ≤ (Taske724d7d203de1af512de02c5_root x:ℝ) by exact_mod_cast TSw_U_le_root x j).trans (Nat.floor_le (by positivity))
      have hprod : (x:ℝ)^(1/8:ℝ)*(U:ℝ) ≤ x := calc
        _ ≤ (x:ℝ)^(1/8:ℝ)*(x:ℝ)^(1/3:ℝ) := mul_le_mul_of_nonneg_left hr (by positivity)
        _ = (x:ℝ)^(1/8+1/3:ℝ) := (Real.rpow_add hxpos _ _).symm
        _ ≤ (x:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num)
        _ = _ := Real.rpow_one _
      have hMreal : (x:ℝ)^(1/8:ℝ) ≤ (x:ℝ)/U := (le_div_iff₀ hUpos).mpr hprod
      have hflo : (x:ℝ)/U < (M:ℝ)+1 := Nat.lt_floor_add_one _
      have hm : (Real.log x)^40 ≤ (M:ℝ) := by linarith only [hsmall,hMreal,hflo,one_le_pow₀ hlog (n:=40)]
      have hMU : (M:ℝ)*(U:ℝ) ≤ x := (le_div_iff₀ hUpos).mp (Nat.floor_le (by positivity))
      have hcut (m : ℕ) (hm : M < m) : TSw_alpha x j m=0 := by
        obtain h|h := TSw_alpha_zero_or_one x j m
        · exact h
        · exact (Nat.not_le_of_gt hm (Nat.le_floor (TSw_alpha_spec h).2.2)).elim
      have hlast : (U:ℝ) ≤ (x:ℝ)^(1/3:ℝ)*(1+(Real.log x)^(-(20:ℝ))) := by
        exact hr.trans (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
      exact hb M L U (TSw_alpha x j) hcut (fun m => by rw [abs_of_nonneg (TSw_alpha_nonneg _ _ _)]; exact TSw_alpha_le_one _ _ _)
        hMU hm (by linarith only [hsmall,hU,hs]) (by linarith only [hL,hs]) (TSw_U_le_L_mul hδ hz₁) hlast (w j) (hw j)
    · have hzero (n : ℕ) : TSw_seq x j n=0 := by
        apply le_antisymm _ (TSw_seq_nonneg _ _ _)
        by_contra! hh
        obtain ⟨_,k,_,_,_,_,hk⟩ := TSw_seq_pos_iff hh
        have ht := TSw_beta_spec hk
        exact hlu (ht.1.trans ht.2.1)
      simpa only [B,switchedClassMass,hzero,Finset.sum_const_zero,sub_self,mul_zero,abs_zero] using hnon
  have hsum := Finset.sum_le_sum (s:=Finset.range (TSw_J x)) (fun j _ => hpt j)
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_range] at hsum
  have hJ := mul_le_mul_of_nonneg_right hg.1 hnon
  have hlogs : (Real.log x)^21*(Real.log x)^(-(60:ℝ)) = (Real.log x)^(-(39:ℝ)) := by
    rw [←Real.rpow_natCast,←Real.rpow_add hp]; norm_num
  change (∑ j ∈ Finset.range (TSw_J x), B j) ≤ _
  calc _ ≤ _ := hsum.trans hJ
       _ = (4*K)*x*((Real.log x)^21*(Real.log x)^(-(60:ℝ))) := by ring
       _ = _ := by rw [hlogs]

open Filter
noncomputable section

private abbrev switchProduct (x : ℕ) :=
  Taske724d7d203de1af512de02c5_chen_A1_lower_aux_oddProd (Taske724d7d203de1af512de02c5_w x)

-- The translation is congruent to -2 at every divisor of the sieve product.
-- Unlike natural subtraction it preserves distinct support points at 1 and 2.
private noncomputable def forwardBoxSieve (x j : ℕ) : BoundingSieve :=
  let b := 2*switchProduct x-2
  { TSw_sieve x j with
    support := (Finset.Icc 1 (TSw_M x j*TSw_U x j)).image (fun n => n+b)
    weights := fun m => TSw_seq x j (m-b)
    weights_nonneg := fun _ => TSw_seq_nonneg _ _ _ }

private theorem forwardBox_shift {x d n : ℕ} (hd : d ∣ switchProduct x) :
    d ∣ n+(2*switchProduct x-2) ↔ Nat.ModEq d n 2 := by
  let b := 2*switchProduct x-2
  have hp := (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_oddProd_squarefree
    (Taske724d7d203de1af512de02c5_w x)).ne_zero
  change switchProduct x ≠ 0 at hp
  have he : 2+b=2*switchProduct x := by dsimp [b]; omega
  have hz : Nat.ModEq d (2+b) 0 := Nat.modEq_zero_iff_dvd.mpr (he ▸ dvd_mul_of_dvd_right hd 2)
  constructor
  · intro h
    exact Nat.ModEq.add_right_cancel' b (h.modEq_zero_nat.trans hz.symm)
  · intro h
    exact Nat.modEq_zero_iff_dvd.mp ((h.add_right b).trans hz)

private theorem forwardBox_mult (x j d : ℕ) (hd : d ∣ switchProduct x) :
    (forwardBoxSieve x j).multSum d =
      ∑ n ∈ (Finset.Icc 1 (TSw_M x j*TSw_U x j)).filter (fun n => Nat.ModEq d n 2), TSw_seq x j n := by
  classical
  unfold BoundingSieve.multSum
  simp only [forwardBoxSieve]
  rw [Finset.sum_image,Finset.sum_filter]
  · apply Finset.sum_congr rfl
    intro n _
    simp only [Nat.add_sub_cancel,forwardBox_shift hd]
  · intro a _ b _ h
    exact Nat.add_right_cancel h

private abbrev boxClassDelta (x j d : ℕ) : ℝ :=
  (∑ n ∈ (Finset.Icc 1 (TSw_M x j*TSw_U x j)).filter (fun n => Nat.ModEq d n 2), TSw_seq x j n) -
    ∑ n ∈ (Finset.Icc 1 (TSw_M x j*TSw_U x j)).filter (fun n => Nat.ModEq d n (d-2)), TSw_seq x j n

private theorem forwardBox_rem {x j d : ℕ} (hd : d ∣ switchProduct x) (h3 : 3≤d) :
    (forwardBoxSieve x j).rem d = (TSw_sieve x j).rem d + boxClassDelta x j d := by
  classical
  unfold BoundingSieve.rem
  rw [forwardBox_mult _ _ _ hd,TSw_multSum,TSw_sum_shift _ _ _ h3]
  unfold boxClassDelta
  rw [Finset.sum_filter (p:=fun n => Nat.ModEq d n (d-2))]
  change _ - _ = _ - _ + (_ - ∑ n ∈ _, if (Nat.mod n d)=(Nat.mod (d-2) d) then _ else _)
  simp only [natMod_library]
  rw [show (forwardBoxSieve x j).nu = (TSw_sieve x j).nu from rfl,
      show (forwardBoxSieve x j).totalMass = (TSw_sieve x j).totalMass from rfl]
  ring

private theorem forwardBox_rem_one (x j : ℕ) :
    (forwardBoxSieve x j).rem 1 = (TSw_sieve x j).rem 1 := by
  unfold BoundingSieve.rem
  rw [forwardBox_mult _ _ _ (one_dvd _),TSw_multSum]
  have he : ((Finset.Icc 1 (TSw_M x j*TSw_U x j)).filter fun n => Nat.ModEq 1 n 2) = Finset.Icc 1 (TSw_M x j*TSw_U x j) :=
    Finset.filter_true_of_mem (fun n _ => (Nat.mod_one n).trans (Nat.mod_one 2).symm)
  rw [he]
  simp only [one_dvd,ite_true]
  rfl


private abbrev switchModuli (x : ℕ) :=
  (Finset.Icc 3 (Taske724d7d203de1af512de02c5_level x)).filter (fun d => Nat.Coprime 2 d)

private lemma forwardBox_err (x j : ℕ) :
    let D := Taske724d7d203de1af512de02c5_level x
    let weights := upperRosserWeight (switchProduct x) D
    upperErrSum (forwardBoxSieve x j) D weights ≤
      upperErrSum (TSw_sieve x j) D weights + ∑ d ∈ switchModuli x, |boxClassDelta x j d| := by
  classical
  intro D weights
  let S := (switchProduct x).divisors.filter fun d => d<D
  let E (d : ℕ) := if d∈switchModuli x then |boxClassDelta x j d| else 0
  have hS : S.filter (fun d => d∈switchModuli x) ⊆ switchModuli x :=
    fun d h => (Finset.mem_filter.mp h).2
  have hE : ∑ d ∈ S, E d ≤ ∑ d ∈ switchModuli x, |boxClassDelta x j d| := by
    unfold E
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg hS fun d _ _ => abs_nonneg _
  have hdif (d : ℕ) (hd : d∈S) :
      |weights d| * |(forwardBoxSieve x j).rem d| ≤ |weights d| * |(TSw_sieve x j).rem d|+E d := by
    obtain ⟨hdiv,hl⟩ := Finset.mem_filter.mp hd
    obtain ⟨hdvd,hP⟩ := Nat.mem_divisors.mp hdiv
    have hpos := Nat.pos_of_mem_divisors hdiv
    by_cases h : d=1
    · subst d
      rw [forwardBox_rem_one]
      exact le_add_of_nonneg_right (by dsimp [E]; split <;> positivity)
    have h3 := TSw_d_ge_three x d hdvd (by omega)
    have hc := (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_oddProd_coprime_two
      (Taske724d7d203de1af512de02c5_w x)).of_dvd_right hdvd
    have hdS : d∈switchModuli x := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h3,hl.le⟩,hc⟩
    rw [forwardBox_rem hdvd h3]
    have hT := mul_le_mul_of_nonneg_left (abs_add_le ((TSw_sieve x j).rem d) (boxClassDelta x j d)) (abs_nonneg (weights d))
    rw [mul_add] at hT
    have hL := mul_le_mul_of_nonneg_right (abs_upperRosserWeight_le_one (switchProduct x) D d) (abs_nonneg (boxClassDelta x j d))
    simpa only [E,ite_eq_left hdS,one_mul] using hT.trans (add_le_add le_rfl hL)
  change (∑ d ∈ S, _) ≤ (∑ d ∈ S, _) + _
  exact (Finset.sum_le_sum hdif).trans ((Finset.sum_add_distrib).le.trans (add_le_add le_rfl hE))

-- Total error in sieving genuine products of three primes for primality of n-2.
theorem chen_forward_switched_sieve_error : ∃ C : ℝ, 0<C ∧ ∀ᶠ x : ℕ in atTop,
    let D := Taske724d7d203de1af512de02c5_level x
    (∑ j ∈ Finset.range (TSw_J x), upperErrSum (forwardBoxSieve x j) D
      (upperRosserWeight (switchProduct x) D)) ≤ C*x*(Real.log x)^(-(39:ℝ)) := by
  classical
  obtain ⟨K,hK,hbox⟩ := chen_switched_triple_boxes
  obtain ⟨L,hL,herr⟩ := TSw_box_error 60 (by norm_num) (by norm_num)
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (1:ℝ)
  refine ⟨4*L+K,by positivity,?_⟩
  filter_upwards [hbox,herr,TSw_geometry,hlog] with x hbox herr hg hlog
  intro D
  change 1 ≤ Real.log (x:ℝ) at hlog
  let weights := upperRosserWeight (switchProduct x) D
  let w (j d : ℕ) : ℝ := if 0 ≤ boxClassDelta x j d then 1 else -1
  have hw (j d : ℕ) : |w j d| ≤ 1 := by dsimp [w]; split <;> norm_num
  have he (j d : ℕ) : w j d * boxClassDelta x j d = |boxClassDelta x j d| := by
    dsimp only [w]; split_ifs with h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (lt_of_not_ge h)]
  have ha := hbox w (fun j d _ => hw j d)
  change (∑ j ∈ Finset.range (TSw_J x), |∑ d ∈ switchModuli x, w j d * boxClassDelta x j d|) ≤ _ at ha
  simp_rw [he, abs_of_nonneg (Finset.sum_nonneg fun d _ => abs_nonneg (boxClassDelta x _ d))] at ha
  have hb := Finset.sum_le_sum (s:=Finset.range (TSw_J x)) (fun j _ => herr j)
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_range] at hb
  have h0 : 0 ≤ L*x*(Real.log x)^(-(60:ℝ)) := by positivity
  have hlogs : (Real.log x)^21*(Real.log x)^(-(60:ℝ)) = (Real.log x)^(-(39:ℝ)) := by
    rw [←Real.rpow_natCast,←Real.rpow_add (by linarith : 0<Real.log x)]; norm_num
  have hrev : (∑ j ∈ Finset.range (TSw_J x), upperErrSum (TSw_sieve x j) D weights) ≤
      (4*L)*x*(Real.log x)^(-(39:ℝ)) := calc
    _ ≤ _ := hb.trans (mul_le_mul_of_nonneg_right hg.1 h0)
    _ = (4*L)*x*((Real.log x)^21*(Real.log x)^(-(60:ℝ))) := by ring
    _ = _ := by rw [hlogs]
  calc _ ≤ _ := Finset.sum_le_sum (s:=Finset.range (TSw_J x)) (fun j _ => forwardBox_err x j)
       _ = _ := Finset.sum_add_distrib
       _ ≤ _ := add_le_add hrev ha
       _ = _ := by ring

private theorem forwardBox_prime_upper (x j : ℕ)
    (hw : 2*(Taske724d7d203de1af512de02c5_w x+2) ≤ x) :
    (∑ n ∈ Finset.Icc 1 (TSw_M x j*TSw_U x j),
      TSw_seq x j n * (if (n-2).Prime then 1 else 0)) ≤ (forwardBoxSieve x j).siftedSum := by
  classical
  let P := switchProduct x
  let b := 2*P-2
  have he : (forwardBoxSieve x j).siftedSum =
      ∑ n ∈ Finset.Icc 1 (TSw_M x j*TSw_U x j), if Nat.Coprime P (n+b) then TSw_seq x j n else 0 := by
    unfold BoundingSieve.siftedSum
    simp only [forwardBoxSieve]
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro n _
      simp only [Nat.add_sub_cancel]
      rfl
    · exact fun _ _ _ _ h => Nat.add_right_cancel h
  rw [he]
  apply Finset.sum_le_sum
  intro n _
  by_cases h0 : TSw_seq x j n=0
  · simp [h0]
  obtain ⟨m,k,hm,hk,hmk,hα,hβ⟩ := TSw_seq_pos_iff (lt_of_le_of_ne (TSw_seq_nonneg _ _ _) (Ne.symm h0))
  have hpair : (m,k)∈TSw_pairs x j := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm,hk⟩,hα,hβ⟩
  have hsize := TSw_pair_prod_gt_half hpair
  change (x:ℝ)/2 < (k*m:ℕ) at hsize
  rw [Nat.mul_comm k m,hmk] at hsize
  have hx : x<2*n := by exact_mod_cast (by linarith : (x:ℝ)<2*(n:ℝ))
  by_cases hp : (n-2).Prime
  · have hc : Nat.Coprime P (n+b) := by
      by_contra hnc
      obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd (show Nat.gcd P (n+b) ≠ 1 from hnc)
      have hqP := hqd.trans (Nat.gcd_dvd_left P (n+b))
      have hn := (forwardBox_shift hqP).mp (hqd.trans (Nat.gcd_dvd_right P (n+b)))
      have hqdiv : q∣n-2 := by
        have h2 : 2≤n := by omega
        have h' : Nat.ModEq q ((n-2)+2) (0+2) := by simpa only [Nat.sub_add_cancel h2,Nat.zero_add] using hn
        exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' 2 h')
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqdiv
      have hmem := Nat.mem_primeFactors.mpr ⟨hq,hqP,(TSw_sieve x j).prodPrimes_ne_zero⟩
      change n-2 ∈ (switchProduct x).primeFactors at hmem
      unfold switchProduct at hmem
      rw [Taske724d7d203de1af512de02c5_chen_A1_lower_aux_oddProd_factors] at hmem
      have hlt := (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_mem_oddPrimes hmem).2.2
      omega
    rw [ite_eq_left hp,ite_eq_left hc,mul_one]
  · simp only [ite_eq_right hp,mul_zero]
    split <;> first | exact TSw_seq_nonneg _ _ _ | rfl

private lemma forwardBox_coverage {x n : ℕ} (hδ : 1 < 1+TSw_delta x)
    (hz : 0 < (Taske724d7d203de1af512de02c5_z x : ℝ))
    (hn : n∈Taske724d7d203de1af512de02c5_tripleRaw x) (hc : TSw_core x n) :
    ∃ j < TSw_J x, n∈Finset.Icc 1 (TSw_M x j*TSw_U x j) ∧ 1 ≤ TSw_seq x j n := by
  classical
  rw [TSw_triRaw_eq_image] at hn
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hn
  obtain ⟨hj,hpair,hmul⟩ := TSw_core_pair x hδ hz ht hc
  let j := TSw_idx x t.1
  let m := t.2.1*t.2.2
  let k := t.1
  have hmk : m*k=TSw_mult t := Nat.add_right_cancel hmul
  obtain ⟨hm,hk,hα,hβ⟩ := TSw_pairs_mem hpair
  have hmm := Finset.mem_Icc.mp hm
  have hkk := Finset.mem_Icc.mp hk
  refine ⟨j,hj,Finset.mem_Icc.mpr ⟨?_,?_⟩,?_⟩
  · rw [←hmk]; exact Nat.mul_pos hmm.1 hkk.1
  · rw [←hmk]; exact Nat.mul_le_mul hmm.2 hkk.2
  let term (a b : ℕ) : ℝ := if a*b=TSw_mult t then TSw_alpha x j a*TSw_beta x j b else 0
  have hterm (a b : ℕ) : 0≤term a b := by
    dsimp only [term]; split
    · exact mul_nonneg (TSw_alpha_nonneg _ _ _) (TSw_beta_nonneg _ _ _)
    · rfl
  have he : term m k=1 := by dsimp only [term]; rw [ite_eq_left hmk,hα,hβ,one_mul]
  calc 1 = term m k := he.symm
       _ ≤ ∑ b ∈ Finset.Icc 1 (TSw_U x j), term m b := Finset.single_le_sum (fun b _ => hterm m b) hk
       _ ≤ ∑ a ∈ Finset.Icc 1 (TSw_M x j), ∑ b ∈ Finset.Icc 1 (TSw_U x j), term a b :=
         Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => hterm a b) hm

private lemma forwardBox_count {x : ℕ} (hδ : 1 < 1+TSw_delta x)
    (hz : 0 < (Taske724d7d203de1af512de02c5_z x : ℝ)) :
    (((Taske724d7d203de1af512de02c5_tripleRaw x).filter (fun n => (n-2).Prime)).card : ℝ) ≤
      (∑ j ∈ Finset.range (TSw_J x), ∑ n ∈ Finset.Icc 1 (TSw_M x j*TSw_U x j),
        TSw_seq x j n*(if (n-2).Prime then 1 else 0)) + (2*x*TSw_delta x+3) := by
  classical
  let A := (Taske724d7d203de1af512de02c5_tripleRaw x).filter fun n => (n-2).Prime
  let B := A.filter fun n => TSw_core x n
  let E := (Finset.Ioc (x/2) x).filter fun n => ¬TSw_core x n
  let I (j : ℕ) := Finset.Icc 1 (TSw_M x j*TSw_U x j)
  let J := Finset.range (TSw_J x)
  let f (j n : ℕ) : ℝ := TSw_seq x j n*(if (n-2).Prime then 1 else 0)
  have hf (j n : ℕ) : 0≤f j n := mul_nonneg (TSw_seq_nonneg _ _ _) (by split <;> norm_num)
  have hcover : A ⊆ B∪E := by
    intro n hn
    obtain ⟨hraw,hp⟩ := Finset.mem_filter.mp hn
    by_cases hc : TSw_core x n
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn,hc⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hraw).1,hc⟩)
  have hcard : (A.card:ℝ) ≤ B.card + (E.card:ℝ) := by
    exact_mod_cast (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have hpoint (n : ℕ) (hn : n∈B) : 1 ≤ ∑ j ∈ J, (if n∈I j then f j n else 0) := by
    obtain ⟨hA,hc⟩ := Finset.mem_filter.mp hn
    obtain ⟨hraw,hp⟩ := Finset.mem_filter.mp hA
    obtain ⟨j,hj,hI,hv⟩ := forwardBox_coverage hδ hz hraw hc
    have hterm : 1 ≤ (if n∈I j then f j n else 0) := by simpa [f,show n∈I j from hI,hp] using hv
    exact hterm.trans (Finset.single_le_sum (f:=fun z => if n∈I z then f z n else 0) (fun j _ => by split <;> first | exact hf j n | rfl) (Finset.mem_range.mpr hj))
  have hB : (B.card:ℝ) ≤ ∑ j ∈ J, ∑ n ∈ I j, f j n := calc
    _ = ∑ _n ∈ B, (1:ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum hpoint
    _ = ∑ j ∈ J, ∑ n ∈ B, (if n∈I j then f j n else 0) := Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      rw [←Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => (Finset.mem_filter.mp hn).2) (fun n _ _ => hf j n)
  exact hcard.trans (add_le_add hB (TSw_shell_card x (by linarith)))

-- For the actual forward shift the upper linear sieve has the same leading
-- coefficient as for the reverse shift. The shell is retained explicitly.
set_option maxHeartbeats 1400000 in
theorem chen_forward_switched_triples (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ x : ℕ in atTop,
      (((Taske724d7d203de1af512de02c5_tripleRaw x).filter (fun n => (n-2).Prime)).card : ℝ) ≤
        (Taske724d7d203de1af512de02c5_b3+ε) * Taske724d7d203de1af512de02c5_V (Taske724d7d203de1af512de02c5_w x) *
        ((Taske724d7d203de1af512de02c5_tripleRaw x).card:ℝ) +
          (2*x*TSw_delta x+3) + C*x*(Real.log x)^(-(39:ℝ)) := by
  classical
  obtain ⟨C,hC,hE⟩ := chen_forward_switched_sieve_error
  obtain ⟨D₀,hmain⟩ := TSw_mainTerm hε
  have hlev := Taske724d7d203de1af512de02c5_chen_V_bounds_aux_level_atTop.eventually_ge_atTop (max 2 D₀)
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (1:ℝ)
  refine ⟨C,hC,?_⟩
  filter_upwards [hE,hlev,hlog,Filter.eventually_ge_atTop (36:ℕ)] with x herr hD hlog hx
  let D := Taske724d7d203de1af512de02c5_level x
  let w := Taske724d7d203de1af512de02c5_w x
  let J := Finset.range (TSw_J x)
  let weights := upperRosserWeight (switchProduct x) D
  let B := (Taske724d7d203de1af512de02c5_b3+ε)*Taske724d7d203de1af512de02c5_V w
  have hX : (36:ℝ)≤x := by exact_mod_cast hx
  change 1≤Real.log (x:ℝ) at hlog
  have hδ : 1 < 1+TSw_delta x := by
    exact lt_add_of_pos_right _ (Real.rpow_pos_of_pos (by linarith : 0<Real.log (x:ℝ)) _)
  have hz : 0<(Taske724d7d203de1af512de02c5_z x:ℝ) :=
    (Real.rpow_pos_of_pos (by linarith : (0:ℝ)<x) (1/8:ℝ)).trans_le (Nat.le_ceil _)
  have hD2 : 2≤D := (le_max_left _ _).trans hD
  have hD' : (1:ℝ)<D := by exact_mod_cast (by omega : 1<D)
  have hwle : w ≤ D := Nat.ceil_le.mpr (by
    calc _ ≤ (D:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hD'.le (by norm_num)
         _ = _ := Real.rpow_one _)
  have hw2 : 2≤w := Nat.lt_ceil.mpr (by simpa using Real.one_lt_rpow hD' (by norm_num : 0<(2/3:ℝ)))
  have hDs : (D:ℝ) ≤ Real.sqrt x := calc
    _ ≤ (x:ℝ)^(1/2:ℝ)/(Real.log x)^100 := Nat.floor_le (by positivity)
    _ ≤ (x:ℝ)^(1/2:ℝ) := div_le_self (by positivity) (one_le_pow₀ hlog)
    _ = _ := (Real.sqrt_eq_rpow _).symm
  have hs : (6:ℝ) ≤ Real.sqrt x := by
    have hh := Real.sqrt_le_sqrt hX
    norm_num at hh
    exact hh
  have hw : 2*(w+2)≤x := by
    have h := (show (w:ℝ)≤D by exact_mod_cast hwle).trans hDs
    have h' : 2*((w:ℝ)+2)≤x := by nlinarith [Real.sq_sqrt (Nat.cast_nonneg x),sq_nonneg (Real.sqrt (x:ℝ)-3)]
    exact_mod_cast h'
  have hcert : IsUpperRosserCertificate (switchProduct x) D := by
    refine upperRosserWeight_certificate (TSw_sieve x 0).prodPrimes_squarefree
      (TSw_sieve x 0).prodPrimes_ne_zero (by omega) ?_
    intro p hp
    change p∈(switchProduct x).primeFactors at hp
    unfold switchProduct at hp
    rw [Taske724d7d203de1af512de02c5_chen_A1_lower_aux_oddProd_factors] at hp
    exact ((Taske724d7d203de1af512de02c5_chen_A1_lower_aux_mem_oddPrimes hp).2.2).trans_le hwle
  have hB : 0≤B := by
    exact mul_nonneg (add_nonneg (by unfold Taske724d7d203de1af512de02c5_b3; positivity) hε.le)
      (Taske724d7d203de1af512de02c5_chen_V_bounds_aux_V_pos w).le
  have hper (j : ℕ) : (forwardBoxSieve x j).siftedSum ≤
      (TSw_sieve x j).totalMass*B + upperErrSum (forwardBoxSieve x j) D weights := by
    have hcertj := siftedSum_le_mainSum_add_upperErrSum_upperRosser (S:=forwardBoxSieve x j) D hcert
    have hm := hmain x ((le_max_right _ _).trans hD) hw2 j
    have hmass0 : 0 ≤ (forwardBoxSieve x j).totalMass := by
      change 0 ≤ ∑ n ∈ Finset.Icc 1 (TSw_M x j * TSw_U x j), TSw_seq x j n
      exact Finset.sum_nonneg fun n _ => TSw_seq_nonneg x j n
    exact hcertj.trans (add_le_add (mul_le_mul_of_nonneg_left hm hmass0) le_rfl)
  have hsift := Finset.sum_le_sum (s:=J) (fun j _ => (forwardBox_prime_upper x j hw).trans (hper j))
  rw [Finset.sum_add_distrib,←Finset.sum_mul] at hsift
  have hmass : (∑ j ∈ J, (TSw_sieve x j).totalMass) ≤ ((Taske724d7d203de1af512de02c5_tripleRaw x).card:ℝ) :=
    TSw_count_lower x hδ hz
  have hb := (forwardBox_count hδ hz).trans (add_le_add
    (hsift.trans (add_le_add (mul_le_mul_of_nonneg_right hmass hB) herr)) le_rfl)
  dsimp only [B,w] at hb
  linarith only [hb]

theorem chen_forward_triple_upper (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ x : ℕ in atTop,
      (((Taske724d7d203de1af512de02c5_tripleRaw x).filter (fun n => (n-2).Prime)).card : ℝ) ≤
        (Taske724d7d203de1af512de02c5_b3+ε) * Taske724d7d203de1af512de02c5_V (Taske724d7d203de1af512de02c5_w x) *
          ((Taske724d7d203de1af512de02c5_tripleRaw x).card:ℝ) := by
  obtain ⟨C,hC,h⟩ := chen_forward_switched_triples (ε/2) (half_pos hε)
  obtain ⟨c,hc,hv⟩ := TSw_V_lower
  have ht := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop
    (max 1 (128*(C+5)/(ε*c)))
  filter_upwards [h,TSw_geometry,hv,ht,Taske724d7d203de1af512de02c5_conv_bv_aux_logpow 1 5 zero_lt_one] with x hx hg hv hlog hpow
  let L := Real.log (x:ℝ)
  change max 1 (128*(C+5)/(ε*c)) ≤ L at hlog
  have hL : 1≤L := (le_max_left _ _).trans hlog
  have hp : 0<L := zero_lt_one.trans_le hL
  have hlt := (div_le_iff₀ (mul_pos hε hc)).mp ((le_max_right _ _).trans hlog)
  have hcoef : C+5 ≤ ε/2*c*L/64 := by linarith only [hlt]
  have h5 : (1:ℝ)/L^5 = L^(-(5:ℝ)) := by rw [Real.rpow_neg hp.le,show (5:ℝ)=(5:ℕ) by norm_num,Real.rpow_natCast,one_div]
  have h20 : TSw_delta x ≤ 1/L^5 := by
    rw [h5]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num : -(20:ℝ)≤ -5)
  have h39 : (Real.log x)^(-(39:ℝ)) ≤ 1/L^5 := by
    rw [h5]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num : -(39:ℝ)≤ -5)
  have hX : L^5 ≤ (x:ℝ) := by
    change L^(5:ℝ) ≤ (x:ℝ)^(1:ℝ) at hpow
    simpa only [Real.rpow_one,show (5:ℝ)=(5:ℕ) by norm_num,Real.rpow_natCast] using hpow
  have hunit : (1:ℝ) ≤ x/L^5 := (le_div_iff₀ (pow_pos hp _)).mpr (by simpa using hX)
  have herr : (2*(x:ℝ)*TSw_delta x+3)+C*x*(Real.log x)^(-(39:ℝ)) ≤ (C+5)*x/L^5 := by
    have h₁ := mul_le_mul_of_nonneg_left h20 (show 0≤2*(x:ℝ) by positivity)
    have h₂ := mul_le_mul_of_nonneg_left h39 (show 0≤C*(x:ℝ) by positivity)
    have h₃ : (3:ℝ) ≤ 3*(x/L^5) := by simpa only [mul_one] using
      (mul_le_mul_of_nonneg_left hunit (by norm_num : (0:ℝ)≤3))
    calc _ ≤ (2*x*(1/L^5)+3*(x/L^5))+C*x*(1/L^5) := add_le_add (add_le_add h₁ h₃) h₂
         _ = _ := by ring
  have hcomp : (C+5)*x/L^5 ≤ ε/2*(c/L)*((x:ℝ)/(64*L^3)) := calc
    _ ≤ (ε/2*c*L/64)*x/L^5 := by gcongr
    _ = _ := by field_simp [hp.ne']
  have hfinal := mul_le_mul_of_nonneg_left (mul_le_mul hv hg.2 (by positivity) (le_trans (div_nonneg hc.le hp.le) hv)) (half_pos hε).le
  change _ ≤ ε/2*(_*_) at hfinal
  rw [←mul_assoc] at hfinal
  linarith only [hx,herr.trans (hcomp.trans hfinal)]


open Finset Filter OAI.LargePrimeGaps GoldbachRoughFifth

-- A single prime residue may be chosen separately for every modulus. Both
-- endpoints may move in the same dyadic range; the bound is at ambient scale.
theorem chen_prime_progressions_between (A : ℝ) (hA : 0<A) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ x : ℕ in atTop, ∀ l u D : ℕ,
      x+2 ≤ 4*l → l≤u → u≤x+2 → l+4≤x+2 → (D:ℝ)≤((l+4:ℕ):ℝ)^(999/2000:ℝ) →
      ∀ (G : Finset ℕ) (a : ℕ → ℕ), G ⊆ Icc 1 D → (∀ d∈G, (a d).Coprime d) →
      (∑ d ∈ G, |bvAPMass bvPrimeWeight l u d (a d)-((u:ℝ)-l)/d.totient|) ≤
        C*((x+2:ℕ):ℝ)*(Real.log ((x+2:ℕ):ℝ))^(-A) := by
  classical
  obtain ⟨M,hM,hBV⟩ := roughFifthBVSubHalf (4999/10000) A (by norm_num) hA
  have hg := ((tendsto_rpow_atTop (by norm_num : 0 < (4/10000:ℝ))).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop ((2:ℝ)^(999/2000:ℝ))
  obtain ⟨T,hT⟩ := eventually_atTop.mp (((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hBV).and hg)
  refine ⟨2*M*2^A+1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (4*T+20),Taske724d7d203de1af512de02c5_chen_A1_lower_aux_pp_cost A hA]
    with x hx hcost
  intro l u D hlo hlu huN hlN hD G a hG hcop
  let N := x+2
  let E (y d : ℕ) := |bvAPMass ArithmeticFunction.vonMangoldt 0 y d (a d)-(y:ℝ)/d.totient|
  have hN : 1<N := by dsimp [N]; omega
  have hlog : 0<Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hend (y : ℕ) (hly : l≤y) (hyN : y≤N) :
      (∑ d ∈ G, E y d) ≤ M*N*(2^A*(Real.log (N:ℝ))^(-A)) := by
    have hyT : T≤y := by omega
    have hy4 : 4≤y := by omega
    have hNy : N≤4*y := by dsimp [N]; omega
    obtain ⟨hbv,hscale⟩ := hT y hyT
    change (2:ℝ)^(999/2000:ℝ) ≤ (y:ℝ)^(4/10000:ℝ) at hscale
    have hDy : (D:ℝ)≤(y:ℝ)^(4999/10000:ℝ) := calc
      _ ≤ _ := hD
      _ ≤ (2*(y:ℝ))^(999/2000:ℝ) := Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast (by omega : l+4≤2*y)) (by norm_num)
      _ = (2:ℝ)^(999/2000:ℝ)*(y:ℝ)^(999/2000:ℝ) := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ (y:ℝ)^(4/10000:ℝ)*(y:ℝ)^(999/2000:ℝ) := mul_le_mul_of_nonneg_right hscale (by positivity)
      _ = _ := by rw [←Real.rpow_add (by exact_mod_cast (by omega : 0<y))]; norm_num
    have hsub : G ⊆ Icc 1 ⌊(y:ℝ)^(4999/10000:ℝ)⌋₊ := hG.trans (Icc_subset_Icc_right (Nat.le_floor hDy))
    have he (d : ℕ) (hd : d∈G) : E y d ≤ (endpointError y d:ℝ) := by
      have hdpos := (mem_Icc.mp (hG hd)).1
      have hc : ((Nat.mod (a d) d)).Coprime d := by
        have hh := hcop d hd
        unfold Nat.Coprime at *
        rw [natMod_library]
        rwa [←Nat.gcd_rec,Nat.gcd_comm]
      exact endpointClassError_le y (Nat.mod_lt _ hdpos) hc
    have hf := (sum_le_sum he).trans (sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => (endpointError y d).coe_nonneg))
    apply (hf.trans hbv).trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast hyN) hM.le)
      (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_log_compare hy4 hNy hN A hA)
      (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1≤y))) _) (by positivity)
  have hDN := hD.trans (Real.rpow_le_rpow (by positivity)
    (show ((l+4:ℕ):ℝ)≤(N:ℝ) by exact_mod_cast hlN) (by norm_num))
  have hcard : G.card ≤ D := (card_le_card hG).trans_eq (by simp [Nat.card_Icc])
  have hpp := (mul_le_mul_of_nonneg_right (show (G.card:ℝ)≤D by exact_mod_cast hcard)
    (sub_nonneg.mpr (Chebyshev.theta_le_psi (N:ℝ)))).trans (hcost D hDN)
  have hs := sum_le_sum (s:=G) (fun d _ => bvAPMass_prime_error_from_prefix hlu huN d (a d) (fun y => (y:ℝ)/d.totient))
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,←sub_div] at hs
  refine hs.trans ((add_le_add (add_le_add (hend u hlu huN) (hend l le_rfl (hlu.trans huN))) hpp).trans_eq ?_)
  change _ = (2*M*2^A+1)*(N:ℝ)*(Real.log (N:ℝ))^(-A)
  rw [Real.rpow_neg hlog.le]
  ring

open Taske724d7d203de1af512de02c5_chen_triple_switch_aux
open MathlibNt.SieveTheory.LinearSieve MathlibNt.SieveTheory.SwitchingPrinciple

private noncomputable abbrev roughLevel := Taske724d7d203de1af512de02c5_chen_A1_lower_aux_D
private noncomputable abbrev roughProduct (x : ℕ) :=
  Taske724d7d203de1af512de02c5_chen_A1_lower_aux_oddProd (Taske724d7d203de1af512de02c5_z x)

private noncomputable def forwardRoughSieve (x : ℕ) : BoundingSieve :=
  { Taske724d7d203de1af512de02c5_chen_A1_lower_aux_sieve x with
    support := ((Ioc (x/2-2) (x-2)).filter Nat.Prime).image (fun p => p+2)
    weights := fun n => Real.log ((n-2:ℕ):ℝ)
    weights_nonneg := fun _ => Real.log_natCast_nonneg _ }

private noncomputable def forwardRough (x : ℕ) :=
  (Ioc (x/2) x).filter fun n => (n-2).Prime ∧ ∀ q∈n.primeFactors, Taske724d7d203de1af512de02c5_z x ≤ q

private theorem forwardRough_count (x : ℕ) (hx : 12≤x) :
    (forwardRoughSieve x).siftedSum ≤ (forwardRough x).card*Real.log (x:ℝ) := by
  classical
  let S := forwardRoughSieve x
  let T := S.support.filter (fun n => Nat.Coprime (roughProduct x) n)
  have hsub : T ⊆ forwardRough x := by
    intro n hn
    obtain ⟨hs,hc⟩ := mem_filter.mp hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
    obtain ⟨hi,hprime⟩ := mem_filter.mp hp
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,by simpa using hprime,?_⟩
    intro q hq
    obtain ⟨hqp,hdiv,_⟩ := Nat.mem_primeFactors.mp hq
    by_contra! hlt
    have hpodd := Nat.odd_iff.mp (hprime.odd_of_ne_two (by omega))
    have h3 : 3≤q := by
      by_contra! hh
      have : q=2 := by have := hqp.two_le; omega
      subst q
      have := Nat.dvd_iff_mod_eq_zero.mp hdiv
      omega
    have hin : q∈Taske724d7d203de1af512de02c5_chen_A1_lower_aux_oddPrimes (Taske724d7d203de1af512de02c5_z x) :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨h3,by omega⟩,hqp⟩
    rw [←Taske724d7d203de1af512de02c5_chen_A1_lower_aux_oddProd_factors] at hin
    exact hqp.not_dvd_one (hc ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hin) hdiv)
  have he : S.siftedSum = ∑ n ∈ T, Real.log ((n-2:ℕ):ℝ) := by
    unfold T
    rw [sum_filter]
    rfl
  change S.siftedSum ≤ _
  rw [he]
  calc _ ≤ ∑ _n ∈ T, Real.log (x:ℝ) := by
         apply sum_le_sum
         intro n hn
         have hh := mem_filter.mp (hsub hn)
         have hI := mem_Ioc.mp hh.1
         exact Real.log_le_log (by exact_mod_cast hh.2.1.pos) (by exact_mod_cast (by omega : n-2≤x))
       _ = (T.card:ℝ)*Real.log x := by simp [sum_const,nsmul_eq_mul]
       _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hsub) (Real.log_natCast_nonneg _)

private noncomputable def intervalRoughSieve (x l u : ℕ) : BoundingSieve :=
  { Taske724d7d203de1af512de02c5_chen_A1_lower_aux_sieve x with
    totalMass := (u:ℝ)-l
    support := ((Ioc l u).filter Nat.Prime).image (fun p => p+2)
    weights := fun n => Real.log ((n-2:ℕ):ℝ)
    weights_nonneg := fun _ => Real.log_natCast_nonneg _ }

private theorem intervalRough_rem {x l u d : ℕ} (hd : d∣roughProduct x) (hdpos : 0<d) :
    (intervalRoughSieve x l u).rem d =
      bvAPMass bvPrimeWeight l u d (d-2) - ((u:ℝ)-l)/d.totient := by
  classical
  have hcop := (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_oddProd_coprime_two
    (Taske724d7d203de1af512de02c5_z x)).coprime_dvd_right hd
  have hi (q : ℕ) : d∣q+2 ↔ (Nat.mod q d)=(Nat.mod (d-2) d) := by
    simp only [natMod_library]
    by_cases h : d=1
    · subst d; simp [Nat.mod_one]
    · exact TSw_shift_mod (by have := Nat.coprime_two_left.mp hcop; have := Nat.odd_iff.mp this; omega)
  simp only [natMod_library] at hi
  have hm : (intervalRoughSieve x l u).multSum d = bvAPMass bvPrimeWeight l u d (d-2) := by
    unfold BoundingSieve.multSum bvAPMass
    simp only [intervalRoughSieve]
    rw [sum_image (fun _ _ _ _ h => Nat.add_right_cancel h),sum_filter,sum_filter]
    refine sum_congr rfl fun q _ => ?_
    simp only [←hi q]
    by_cases hq : q.Prime <;> by_cases h : d∣q+2 <;> simp [bvPrimeWeight,hq,h]
  rw [BoundingSieve.rem,hm]
  change _ - ((d.totient:ℝ))⁻¹ * ((u:ℝ)-l) = _
  ring

private theorem intervalRough_siftedSum (x l u : ℕ) :
    (intervalRoughSieve x l u).siftedSum =
      ∑ p ∈ (Ioc l u).filter (fun p => p.Prime ∧ (p+2).Coprime (roughProduct x)), Real.log (p:ℝ) := by
  classical
  unfold BoundingSieve.siftedSum
  change (∑ n ∈ (((Ioc l u).filter Nat.Prime).image (fun p => p+2)),
    if (roughProduct x).Coprime n then Real.log ((n-2:ℕ):ℝ) else 0) = _
  rw [sum_image (fun _ _ _ _ h => Nat.add_right_cancel h),sum_filter,sum_filter]
  apply sum_congr rfl
  intro p _
  simp only [Nat.add_sub_cancel]
  by_cases hp : p.Prime <;> by_cases hc : (p+2).Coprime (roughProduct x) <;>
    simp [hp,hc,(@Nat.coprime_comm (roughProduct x) (p+2))]

-- The lower sieve applies to each prescribed summand interval. Its distribution
-- error may be divided by any fixed power of the ambient logarithm.
theorem chen_interval_rough_eighth_mass (ε A : ℝ) (hε : 0<ε) (hA : 0<A) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ x : ℕ in atTop,
      ∀ l u : ℕ, x/2≤l+2 → l≤u → u≤x → l+2≤x →
      (Taske724d7d203de1af512de02c5_a1-ε)*((u:ℝ)-l)*
          Taske724d7d203de1af512de02c5_V (Taske724d7d203de1af512de02c5_z x) -
        C*((x+2:ℕ):ℝ)*(Real.log ((x+2:ℕ):ℝ))^(-A) ≤
          ∑ p ∈ (Ioc l u).filter (fun p => p.Prime ∧ (p+2).Coprime (roughProduct x)), Real.log (p:ℝ) := by
  classical
  obtain ⟨C,hC,hbv⟩ := chen_prime_progressions_between A hA
  obtain ⟨K,hK,hlocal⟩ := Taske724d7d203de1af512de02c5_chen_A1_lower_aux_local
  obtain ⟨D₀,hm⟩ := Taske724d7d203de1af512de02c5_chen_A1_lower_aux_density K hK ε hε
  have hzinf : Tendsto Taske724d7d203de1af512de02c5_z atTop atTop :=
    tendsto_nat_ceil_atTop.comp ((tendsto_rpow_atTop (by norm_num : 0<(1/8:ℝ))).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  refine ⟨C,hC,?_⟩
  filter_upwards [hbv,Taske724d7d203de1af512de02c5_chen_A1_lower_aux_D_le_rpow,
    hzinf.eventually_ge_atTop D₀,eventually_ge_atTop (1000:ℕ)] with x hb hD hz0 hx
  intro l u hl hlu hu hlx
  let S := intervalRoughSieve x l u
  let S₀ := Taske724d7d203de1af512de02c5_chen_A1_lower_aux_sieve x
  let z := Taske724d7d203de1af512de02c5_z x
  let D := roughLevel x
  let P := roughProduct x
  let weights := lowerRosserWeight P D
  let G := P.divisors.filter fun d => d<D
  have hD₀ : D₀≤D := hz0.trans (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_z_le_D hx)
  have hsub : G ⊆ Icc 1 D := by
    intro d hd
    obtain ⟨h,hl⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h,hl.le⟩
  have hdiv {d : ℕ} (hd : d∈G) : d∣P := Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
  have hcop (d : ℕ) (hd : d∈G) : (d-2).Coprime d := by
    have hh := (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_oddProd_coprime_two z).coprime_dvd_right (hdiv hd)
    obtain h|h := (mem_Icc.mp (hsub hd)).1.eq_or_lt
    · simp [←h]
    · exact (Nat.coprime_self_sub_left (by omega)).mpr hh
  have heL : Taske724d7d203de1af512de02c5_chen_A1_lower_aux_l x ≤ l+4 := by
    unfold Taske724d7d203de1af512de02c5_chen_A1_lower_aux_l
    omega
  have hlim := hD.trans (Real.rpow_le_rpow (by positivity)
    (show ((Taske724d7d203de1af512de02c5_chen_A1_lower_aux_l x:ℕ):ℝ)≤((l+4:ℕ):ℝ) by exact_mod_cast heL)
    (by norm_num : (0:ℝ)≤999/2000))
  have hdRaw := hb l u D (by omega) hlu (by omega) (by omega) hlim G (fun d => d-2) hsub hcop
  have herr : lowerErrSum S D weights ≤ C*((x+2:ℕ):ℝ)*(Real.log ((x+2:ℕ):ℝ))^(-A) := by
    apply le_trans _ hdRaw
    change (∑ d ∈ G, |weights d| * |S.rem d|) ≤ _
    apply sum_le_sum
    intro d hd
    have he := intervalRough_rem (x:=x) (l:=l) (u:=u) (d:=d) (hdiv hd) (mem_Icc.mp (hsub hd)).1
    exact (mul_le_of_le_one_left (abs_nonneg (S.rem d)) (abs_lowerRosserWeight_le_one P D d)).trans_eq (congrArg abs he)
  let Z := ⌈(D:ℝ)^(1/Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0)⌉₊
  have hzZ : z≤Z := Taske724d7d203de1af512de02c5_chen_A1_lower_aux_D_cutoff hx
  have hz3 : 3≤z := (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_z_bounds hx).1
  have hden := hm D hD₀ S₀ (hlocal x) (by omega : 2≤Z)
  dsimp only at hden
  rw [Taske724d7d203de1af512de02c5_chen_A1_lower_aux_lowerFactor_eq,
    Taske724d7d203de1af512de02c5_chen_A1_lower_aux_VProduct hzZ,
    Taske724d7d203de1af512de02c5_chen_A1_lower_aux_supportedBelow hzZ] at hden
  have hmain : (Taske724d7d203de1af512de02c5_a1-ε)*Taske724d7d203de1af512de02c5_V z ≤ S.mainSum weights := by
    change _ ≤ S.mainSum (lowerRosserWeight S.prodPrimes D)
    rw [mainSum_lowerRosserWeight_eq_setDensitySum S D]
    exact hden
  have hfin := mainSum_sub_lowerErrSum_le_siftedSum (S:=S) D weights
    (lowerRosserWeight_certificate S.prodPrimes_squarefree S.prodPrimes_ne_zero
      (fun _ h => Taske724d7d203de1af512de02c5_chen_A1_lower_aux_D_gt_factors hx h))
    (lowerRosserWeight_hasLowerLevelSupport P D)
  have hmass : 0≤(u:ℝ)-l := sub_nonneg.mpr (by exact_mod_cast hlu)
  have hprod := mul_le_mul_of_nonneg_left hmain hmass
  rw [←intervalRough_siftedSum]
  change ((u:ℝ)-l)*S.mainSum weights - lowerErrSum S D weights ≤ S.siftedSum at hfin
  linarith only [hprod,hfin,herr]

-- The forward A1 count keeps the Chen lower-sieve coefficient, including
-- the exact dyadic range used for the switched triple estimate.
theorem chen_forward_rough_eighth_count (ε : ℝ) (hε : 0<ε) (hεa : ε<Taske724d7d203de1af512de02c5_a1) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ x : ℕ in atTop,
      (Taske724d7d203de1af512de02c5_a1-ε) * ((x:ℝ)/2) *
        Taske724d7d203de1af512de02c5_V (Taske724d7d203de1af512de02c5_z x) -
        C*((x+2:ℕ):ℝ)*(Real.log ((x+2:ℕ):ℝ))^(-(3:ℝ)) ≤
          ((forwardRough x).card:ℝ)*Real.log (x:ℝ) := by
  obtain ⟨C,hC,h⟩ := chen_interval_rough_eighth_mass ε 3 hε (by norm_num)
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop (12:ℕ)] with x hx hx₀
  let l := x/2-2
  let u := x-2
  have hloc := hx l u (by dsimp only [l]; omega) (by dsimp only [l,u]; omega)
    (by dsimp only [u]; omega) (by dsimp only [l]; omega)
  rw [←intervalRough_siftedSum] at hloc
  have hlen : (x:ℝ)/2≤(u:ℝ)-l := by
    dsimp only [u,l]
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    linarith only [show ((x/2:ℕ):ℝ)≤(x:ℝ)/2 from Nat.cast_div_le]
  have hprod := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hlen (sub_nonneg.mpr hεa.le))
    (Taske724d7d203de1af512de02c5_chen_V_bounds_aux_V_pos (Taske724d7d203de1af512de02c5_z x)).le
  have he : (intervalRoughSieve x l u).siftedSum = (forwardRoughSieve x).siftedSum := rfl
  rw [he] at hloc
  exact (sub_le_sub_right hprod _).trans (hloc.trans (forwardRough_count x hx₀))


open Finset GoldbachRoughFifth OAI.LargePrimeGaps
open MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve MathlibNt.SieveTheory.SwitchingPrinciple
open Taske724d7d203de1af512de02c5_chen_A2_upper_aux
open Taske724d7d203de1af512de02c5_chen_A2_upper_aux.A2PerP
open Taske724d7d203de1af512de02c5_chen_triple_switch_aux

-- The medium-prime sieve is evaluated on the prescribed prime interval.
private noncomputable def intervalMediumPrimeSet (l u p : ℕ) : Finset ℕ :=
  (Ioc l u).filter fun q => q.Prime ∧ p∣q+2

private noncomputable def intervalMediumSieve (x l u p y : ℕ) : BoundingSieve :=
  { perPSieve x p y with
    totalMass := ((u:ℝ)-l)/((p:ℝ)-1)
    support := (intervalMediumPrimeSet l u p).image (fun q => (q+2)/p)
    weights := fun m => Real.log ((p*m-2:ℕ):ℝ)
    weights_nonneg := fun _ => Real.log_natCast_nonneg _ }

private theorem intervalMedium_recover {l u p q : ℕ} (hq : q∈intervalMediumPrimeSet l u p) :
    p*((q+2)/p)=q+2 := Nat.mul_div_cancel' (mem_filter.mp hq).2.2

private theorem intervalMedium_mult {x l u p y d : ℕ} (hp : 3≤p) (hd : 0<d) :
    (intervalMediumSieve x l u p y).multSum d =
      bvAPMass bvPrimeWeight l u (p*d) (p*d-2) := by
  classical
  have hinj : Set.InjOn (fun q : ℕ => (q+2)/p) (intervalMediumPrimeSet l u p : Set ℕ) := by
    intro a ha b hb hh
    have he := congrArg (fun t => p*t) hh
    exact Nat.add_right_cancel ((intervalMedium_recover ha).symm.trans (he.trans (intervalMedium_recover hb)))
  unfold BoundingSieve.multSum bvAPMass
  simp only [intervalMediumSieve]
  rw [sum_image hinj]
  unfold intervalMediumPrimeSet
  rw [sum_filter,sum_filter]
  apply sum_congr rfl
  intro q _
  have hpd : 3≤p*d := hp.trans (Nat.le_mul_of_pos_right _ hd)
  have hmod := TSw_shift_mod (n:=q) hpd
  simp only [←hmod]
  by_cases hdp : p*d∣q+2
  · have hpq : p∣q+2 := (dvd_mul_right p d).trans hdp
    have hqd : d∣(q+2)/p := (Nat.dvd_div_iff_mul_dvd hpq).mpr (by simpa [Nat.mul_comm] using hdp)
    have he : p*((q+2)/p)=q+2 := Nat.mul_div_cancel' hpq
    by_cases hq : q.Prime <;> simp [hdp,hpq,hqd,hq,bvPrimeWeight,he]
  · by_cases hpq : p∣q+2
    · have hqd : ¬d∣(q+2)/p := fun h => hdp (by simpa [Nat.mul_comm] using (Nat.dvd_div_iff_mul_dvd hpq).mp h)
      by_cases hq : q.Prime <;> simp [hdp,hpq,hqd,hq]
    · simp [hdp,hpq]

private theorem intervalMedium_rem_eq {x l u p y d : ℕ} (hpp : p.Prime) (hp : 2<p) (hy : y≤p)
    (hd : d∣a2OddProd y) :
    (intervalMediumSieve x l u p y).rem d =
      bvAPMass bvPrimeWeight l u (p*d) (p*d-2) - ((u:ℝ)-l)/(p*d).totient := by
  have hd0 := Nat.pos_of_dvd_of_pos hd (a2OddProd_pos y)
  have hc : p.Coprime d := by
    apply hpp.coprime_iff_not_dvd.mpr
    intro hq
    have hh := Nat.mem_primeFactors.mpr ⟨hpp,hq.trans hd,(a2OddProd_squarefree y).ne_zero⟩
    rw [a2OddProd_factors] at hh
    exact (not_lt_of_ge hy) (a2_mem_oddPrimes hh).2.2
  have hφ : ((p*d).totient:ℝ) = ((p:ℝ)-1)*(d.totient:ℝ) := by
    rw [Nat.totient_mul hc,Nat.totient_prime hpp,Nat.cast_mul,Nat.cast_sub hpp.one_le,Nat.cast_one]
  rw [BoundingSieve.rem, intervalMedium_mult hp hd0,hφ]
  change _-((d.totient:ℝ))⁻¹*(((u:ℝ)-l)/((p:ℝ)-1))=_
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

private noncomputable def intervalMedium (x l u p : ℕ) : Finset ℕ := by
  classical
  exact (intervalMediumPrimeSet l u p).filter fun q => ∀ r∈(q+2).primeFactors, Taske724d7d203de1af512de02c5_z x ≤ r

private theorem mem_intervalMedium {x l u p q : ℕ} : q∈intervalMedium x l u p ↔
    q∈intervalMediumPrimeSet l u p ∧ ∀ r∈(q+2).primeFactors, Taske724d7d203de1af512de02c5_z x ≤ r := by
  simp only [intervalMedium,mem_filter]

private theorem intervalMedium_sift {x l u p y : ℕ} (hl : 0<l) (hy : y≤Taske724d7d203de1af512de02c5_z x) :
    ((intervalMedium x l u p).card:ℝ)*Real.log (l:ℝ) ≤ (intervalMediumSieve x l u p y).siftedSum := by
  classical
  let P := a2OddProd y
  let S := intervalMediumSieve x l u p y
  let f (q : ℕ) : ℝ := if P.Coprime ((q+2)/p) then Real.log (q:ℝ) else 0
  have hinj : Set.InjOn (fun q : ℕ => (q+2)/p) (intervalMediumPrimeSet l u p : Set ℕ) := by
    intro a ha b hb hh
    exact Nat.add_right_cancel ((intervalMedium_recover ha).symm.trans ((congrArg (fun t => p*t) hh).trans (intervalMedium_recover hb)))
  have he : S.siftedSum = ∑ q ∈ intervalMediumPrimeSet l u p, f q := by
    unfold BoundingSieve.siftedSum
    change (∑ m ∈ (intervalMediumPrimeSet l u p).image (fun q => (q+2)/p), if P.Coprime m then Real.log ((p*m-2:ℕ):ℝ) else 0) = _
    rw [sum_image hinj]
    refine sum_congr rfl fun q hq => ?_
    simp only [f,intervalMedium_recover hq,Nat.add_sub_cancel]
  change _ ≤ S.siftedSum
  rw [he,←nsmul_eq_mul,←sum_const]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show intervalMedium x l u p ⊆ intervalMediumPrimeSet l u p from fun _ h => (mem_intervalMedium.mp h).1)
    (f:=f) fun q _ _ => by dsimp only [f]; split <;> first | exact Real.log_natCast_nonneg _ | rfl)
  apply sum_le_sum
  intro q hq
  obtain ⟨hqp,hrough⟩ := mem_intervalMedium.mp hq
  obtain ⟨hqI,_,hdp⟩ := mem_filter.mp hqp
  have hcop : P.Coprime ((q+2)/p) := by
    by_contra hc
    obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd (show P.gcd ((q+2)/p) ≠ 1 from hc)
    have hrP := hd.trans (Nat.gcd_dvd_left P _)
    have hrq := (hd.trans (Nat.gcd_dvd_right P _)).trans (Nat.div_dvd_of_dvd hdp)
    have hrf := Nat.mem_primeFactors.mpr ⟨hr,hrq,by omega⟩
    have hPfac := Nat.mem_primeFactors.mpr ⟨hr,hrP,(a2OddProd_squarefree y).ne_zero⟩
    change r∈(a2OddProd y).primeFactors at hPfac
    rw [a2OddProd_factors] at hPfac
    exact (not_lt_of_ge (hy.trans (hrough r hrf))) (a2_mem_oddPrimes hPfac).2.2
  dsimp only [f]
  rw [ite_eq_left hcop]
  have hleft := (mem_Ioc.mp hqI).1
  exact Real.log_le_log (by exact_mod_cast hl) (by exact_mod_cast hleft.le)


theorem chen_interval_medium_prime_upper
    (ε : ℝ) (hε : 0 < ε) :
    ∃ D₀ : ℕ, ∀ x l u p D : ℕ, ∀ s : ℝ, D₀ ≤ D → 2 ≤ D → 0 < l → l≤u → p.Prime → 2 < p → Taske724d7d203de1af512de02c5_z x ≤ p →
      3 / 2 ≤ s → s ≤ 3 →
      let y := ⌈(D : ℝ) ^ (1 / s)⌉₊
      2 ≤ y → y ≤ Taske724d7d203de1af512de02c5_z x →
      ((intervalMedium x l u p).card : ℝ) * Real.log (l:ℝ) ≤
        (2 * Real.exp Real.eulerMascheroniConstant / s + ε) * Taske724d7d203de1af512de02c5_V y *
            (((u : ℝ) - (l : ℝ)) / ((p : ℝ) - 1)) +
          ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d ∣ a2OddProd y),
            |bvAPMass bvPrimeWeight l u (p*d) (p*d-2)-((u:ℝ)-l)/(p*d).totient| := by
  obtain ⟨K,hK,hlocal⟩ := A2Glue.perP_local
  obtain ⟨D₀, hgen⟩ := A2Upper.upper_general hK hε
  refine ⟨max D₀ 2, ?_⟩
  intro x l u p D s hD hD2 hl hlu hpp hp2 hpz hs1 hs2 y hy2 hyz
  have hcut : ∀ q ∈ (a2OddProd y).primeFactors, q < y := by
    intro q hq
    rw [a2OddProd_factors] at hq
    exact (a2_mem_oddPrimes hq).2.2
  have hmain : (perPSieve x p y).mainSum (upperRosserWeight (a2OddProd y) D) ≤
      (2 * Real.exp Real.eulerMascheroniConstant / s + ε) *
        suzukiVProduct (perPSieve x p y) (y : ℝ) :=
    hgen D (le_trans (le_max_left _ _) hD) (perPSieve x p y) (hlocal x p y) s hs1 hs2 hy2 hcut
  have hyD : y ≤ D := by
    have h1 : (D : ℝ) ^ (1 / s) ≤ (D : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ D))
        ((div_le_one (by linarith)).mpr (by linarith))
    rw [Real.rpow_one] at h1
    exact Nat.ceil_le.mpr h1
  have hcert : IsUpperRosserCertificate (a2OddProd y) D := by
    refine upperRosserWeight_certificate (a2OddProd_squarefree y) (a2OddProd_squarefree y).ne_zero
      (by omega) ?_
    intro q hq
    have := hcut q hq
    omega
  have hsift : (intervalMediumSieve x l u p y).siftedSum ≤
      (intervalMediumSieve x l u p y).totalMass *
          (intervalMediumSieve x l u p y).mainSum (upperRosserWeight (a2OddProd y) D) +
        upperErrSum (intervalMediumSieve x l u p y) D (upperRosserWeight (a2OddProd y) D) :=
    siftedSum_le_mainSum_add_upperErrSum_upperRosser D hcert
  have herr : upperErrSum (intervalMediumSieve x l u p y) D (upperRosserWeight (a2OddProd y) D) ≤
      ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d ∣ a2OddProd y),
        |bvAPMass bvPrimeWeight l u (p*d) (p*d-2)-((u:ℝ)-l)/(p*d).totient| := by
    unfold upperErrSum
    calc
      _ ≤ ∑ d ∈ (a2OddProd y).divisors with d < D, |(intervalMediumSieve x l u p y).rem d| := by
          apply Finset.sum_le_sum
          intro d _
          exact mul_le_of_le_one_left (abs_nonneg _) (abs_upperRosserWeight_le_one _ _ _)
      _ ≤ _ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro d hd
            obtain ⟨hd1, hd2⟩ := Finset.mem_filter.mp hd
            have hdv := Nat.mem_divisors.mp hd1
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
              ⟨Nat.pos_of_dvd_of_pos hdv.1 (a2OddProd_pos y), Nat.le_of_lt hd2⟩, hdv.1⟩
          · intro d _ _
            exact abs_nonneg _
      _ ≤ _ := by
          apply Finset.sum_le_sum
          intro d hd
          exact le_of_eq (congrArg abs (intervalMedium_rem_eq hpp hp2 (le_trans hyz hpz) (Finset.mem_filter.mp hd).2))
  have hmass : 0 ≤ (intervalMediumSieve x l u p y).totalMass := by
    change 0 ≤ ((u : ℝ) - (l : ℝ)) / ((p : ℝ) - 1)
    have hpm : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
      linarith
    have : (0 : ℝ) ≤ (u : ℝ) - (l : ℝ) := by
      rw [← Nat.cast_sub hlu]
      exact Nat.cast_nonneg _
    positivity
  have hcard := intervalMedium_sift (p:=p) (u:=u) hl hyz
  calc
    ((intervalMedium x l u p).card : ℝ) * Real.log (l:ℝ)
      ≤ (intervalMediumSieve x l u p y).siftedSum := hcard
    _ ≤ (intervalMediumSieve x l u p y).totalMass *
          (intervalMediumSieve x l u p y).mainSum (upperRosserWeight (a2OddProd y) D) +
        upperErrSum (intervalMediumSieve x l u p y) D (upperRosserWeight (a2OddProd y) D) := hsift
    _ ≤ (intervalMediumSieve x l u p y).totalMass *
          ((2 * Real.exp Real.eulerMascheroniConstant / s + ε) * Taske724d7d203de1af512de02c5_V y) +
        ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d ∣ a2OddProd y),
          |bvAPMass bvPrimeWeight l u (p*d) (p*d-2)-((u:ℝ)-l)/(p*d).totient| := by
        rw [perP_suzukiVProduct] at hmain
        exact add_le_add (mul_le_mul_of_nonneg_left hmain hmass) herr
    _ = (2 * Real.exp Real.eulerMascheroniConstant / s + ε) * Taske724d7d203de1af512de02c5_V y *
          (((u : ℝ) - (l : ℝ)) / ((p : ℝ) - 1)) +
        ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d ∣ a2OddProd y),
          |bvAPMass bvPrimeWeight l u (p*d) (p*d-2)-((u:ℝ)-l)/(p*d).totient| := by
        have hmass' : (intervalMediumSieve x l u p y).totalMass =
            ((u : ℝ) - (l : ℝ)) / ((p : ℝ) - 1) := rfl
        rw [hmass']
        ring



private noncomputable abbrev forwardMedium (x p : ℕ) := intervalMedium x (a2l x) (a2u x) p

private theorem mem_forwardMedium {x p q : ℕ} : q∈forwardMedium x p ↔
    q∈intervalMediumPrimeSet (a2l x) (a2u x) p ∧
      ∀ r∈(q+2).primeFactors, Taske724d7d203de1af512de02c5_z x ≤ r := mem_intervalMedium

theorem chen_forward_medium_prime_upper
    (ε : ℝ) (hε : 0 < ε) :
    ∃ D₀ : ℕ, ∀ x p D : ℕ, ∀ s : ℝ, D₀ ≤ D → 2 ≤ D → 4 ≤ x → p.Prime → 2 < p → Taske724d7d203de1af512de02c5_z x ≤ p →
      3 / 2 ≤ s → s ≤ 3 →
      let y := ⌈(D : ℝ) ^ (1 / s)⌉₊
      2 ≤ y → y ≤ Taske724d7d203de1af512de02c5_z x →
      ((forwardMedium x p).card : ℝ) * Real.log ((x / 2 : ℕ) : ℝ) ≤
        (2 * Real.exp Real.eulerMascheroniConstant / s + ε) * Taske724d7d203de1af512de02c5_V y *
            ((((a2u x : ℕ) : ℝ) - ((a2l x : ℕ) : ℝ)) / ((p : ℝ) - 1)) +
          ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d ∣ a2OddProd y),
            ((endpointError (a2u x : ℝ) (p * d) : ℝ) + (endpointError (a2l x : ℝ) (p * d) : ℝ) +
              (Chebyshev.psi (a2u x) - Chebyshev.theta (a2u x))) := by
  obtain ⟨D₀,h⟩ := chen_interval_medium_prime_upper ε hε
  refine ⟨D₀,?_⟩
  intro x p D s hD hD2 hx hpr hp hpz hs1 hs2 y hy2 hyz
  have hl : 0<a2l x := by unfold a2l; omega
  have hlu : a2l x≤a2u x := by unfold a2l a2u; omega
  have hlog := Real.log_le_log (by exact_mod_cast (show 0<x/2 by omega) : (0:ℝ)<((x/2:ℕ):ℝ))
    (by exact_mod_cast (show x/2≤a2l x by unfold a2l; omega) : ((x/2:ℕ):ℝ)≤(a2l x:ℝ))
  have hupper := h x (a2l x) (a2u x) p D s hD hD2 hl hlu hpr hp hpz hs1 hs2 hy2 hyz
  apply ((mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (forwardMedium x p).card)).trans hupper).trans
  apply add_le_add le_rfl
  apply sum_le_sum
  intro d hd
  obtain ⟨hI,hdiv⟩ := mem_filter.mp hd
  have hd0 := (mem_Icc.mp hI).1
  have hpd : 2≤p*d := (show 2≤p by omega).trans (Nat.le_mul_of_pos_right p hd0)
  have hodd := (Nat.coprime_two_left.mpr (hpr.odd_of_ne_two (by omega))).mul_right
    ((a2OddProd_coprime_two _).coprime_dvd_right hdiv)
  have hcop := (Nat.coprime_self_sub_left hpd).mpr hodd
  have he (v : ℕ) :
      |bvAPMass ArithmeticFunction.vonMangoldt 0 v (p*d) (p*d-2)-(v:ℝ)/(p*d).totient| ≤ (endpointError v (p*d):ℝ) :=
    endpointClassError_le _ (Nat.mod_lt _ (by omega)) ((ZMod.coprime_mod_iff_coprime _ _).mpr hcop)
  have hh := bvAPMass_prime_error_from_prefix hlu (le_refl (a2u x)) (p*d) (p*d-2) (fun v => (v:ℝ)/(p*d).totient)
  rw [←sub_div] at hh
  exact hh.trans (add_le_add (add_le_add (he _) (he _)) le_rfl)


private theorem medium_window_boundary (x p : ℕ) (hx : 8≤x) :
    (((Ioc (x/2) x).filter fun n => (n-2).Prime ∧ p∣n ∧
      ∀ r∈n.primeFactors, Taske724d7d203de1af512de02c5_z x ≤ r).card) ≤ (forwardMedium x p).card+4 := by
  classical
  let A := (Ioc (x/2) x).filter fun n => (n-2).Prime ∧ p∣n ∧
    ∀ r∈n.primeFactors, Taske724d7d203de1af512de02c5_z x ≤ r
  let T := (forwardMedium x p).image fun q => q+2
  have hs : A ⊆ T ∪ Ioc (x/2) (x/2+4) := by
    intro n hn
    obtain ⟨hi,hq,hp,hr⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    by_cases hb : n≤x/2+4
    · exact mem_union_right _ (mem_Ioc.mpr ⟨hl,hb⟩)
    have he : n-2+2=n := by omega
    apply mem_union_left
    apply mem_image.mpr
    refine ⟨n-2,mem_forwardMedium.mpr ⟨?_,by simpa only [he] using hr⟩,he⟩
    apply mem_filter.mpr
    refine ⟨mem_Ioc.mpr ⟨?_,?_⟩,hq,he ▸ hp⟩
    · unfold a2l; omega
    · unfold a2u; omega
  have hcard : (Ioc (x/2) (x/2+4)).card = 4 := by simp [Nat.card_Ioc]
  change A.card ≤ _
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le (le_of_eq hcard)))


private noncomputable abbrev mediumLimit (x : ℕ) : ℝ := (x:ℝ)^(499/1000:ℝ)
private noncomputable abbrev mediumPrimes (x : ℕ) :=
  (Icc (Taske724d7d203de1af512de02c5_z x) (Taske724d7d203de1af512de02c5_root x)).filter Nat.Prime

-- Summing the medium-prime sieve levels gives the same logarithmic integral
-- as the published Chen constant. Here the common level is exactly x^0.499.
theorem chen_medium_reciprocal_sum (η : ℝ) (hη : 0<η) : ∀ᶠ x : ℕ in Filter.atTop,
    (∑ p ∈ mediumPrimes x, (1:ℝ)/(((p:ℝ)-1)*Real.log (mediumLimit x/p))) ≤
      (1+η) * (1/Real.log (mediumLimit x)) * Real.log ((8/3:ℝ)*(3-8/1000)/(4/3-8/1000)) := by
  filter_upwards [A2B.a2b η hη,Filter.eventually_ge_atTop (8:ℕ)] with x h hx
  let Z := Taske724d7d203de1af512de02c5_z x
  let R := Taske724d7d203de1af512de02c5_root x
  let L := Real.log (x:ℝ)
  let D := mediumLimit x
  let B : ℝ := (8/3)*(3-8/1000)/(4/3-8/1000)
  have hB : 1<B := by norm_num [B]
  have hx1 : 1<(x:ℝ) := by exact_mod_cast (by omega : 1<x)
  have hL : 0<L := Real.log_pos hx1
  have hD : Real.log D=(499/1000)*L := Real.log_rpow (zero_lt_one.trans hx1) _
  have hDpos : 0<Real.log D := by rw [hD]; positivity
  have hlead : 0 ≤ (1+η)*(1/Real.log D) := by positivity
  change (∑ p ∈ mediumPrimes x, _) ≤ (1+η)*(1/Real.log D)*Real.log B
  by_cases hZR : Z≤R
  · have hZpos : (0:ℝ)<Z := (Real.rpow_pos_of_pos (zero_lt_one.trans hx1) (1/8:ℝ)).trans_le (Nat.le_ceil _)
    have hRpos := hZpos.trans_le (show (Z:ℝ)≤R by exact_mod_cast hZR)
    have hZ : L/8 ≤ Real.log (Z:ℝ) := calc
      _ = Real.log ((x:ℝ)^(1/8:ℝ)) := by rw [Real.log_rpow (zero_lt_one.trans hx1)]; dsimp only [L]; ring
      _ ≤ _ := Real.log_le_log (by positivity) (Nat.le_ceil _)
    have hR : Real.log (R:ℝ) ≤ L/3 := calc
      _ ≤ Real.log ((x:ℝ)^(1/3:ℝ)) := Real.log_le_log hRpos (Nat.floor_le (by positivity))
      _ = _ := by rw [Real.log_rpow (zero_lt_one.trans hx1)]; dsimp only [L]; ring
    have hzlog : 0<Real.log (Z:ℝ) := by linarith only [hZ,hL]
    have hlogzr := Real.log_le_log hZpos (show (Z:ℝ)≤R by exact_mod_cast hZR)
    have hsep : 0<Real.log D-Real.log (R:ℝ) := by linarith only [hD,hR,hL]
    have hn : 0<Real.log (R:ℝ)*(Real.log D-Real.log (Z:ℝ)) := mul_pos (hzlog.trans_le hlogzr) (by linarith only [hsep,hlogzr])
    have hden : 0<Real.log (Z:ℝ)*(Real.log D-Real.log (R:ℝ)) := mul_pos hzlog hsep
    have htop := mul_le_mul hR (sub_le_sub (le_refl (Real.log D)) hZ) (by linarith only [hsep,hlogzr]) (by positivity : 0≤L/3)
    have hbot := mul_le_mul hZ (sub_le_sub le_rfl hR) (by linarith only [hL,hD] : 0≤Real.log D-L/3) hzlog.le
    have hratio : Real.log (R:ℝ)*(Real.log D-Real.log (Z:ℝ))/
        (Real.log (Z:ℝ)*(Real.log D-Real.log (R:ℝ))) ≤ B := by
      apply (div_le_iff₀ hden).mpr
      apply htop.trans
      calc _ = B*(L/8*(Real.log D-L/3)) := by rw [hD]; dsimp only [B]; ring
           _ ≤ _ := mul_le_mul_of_nonneg_left hbot (zero_lt_one.trans hB).le
    have hh := h D (Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num : (9/20:ℝ)≤499/1000))
      (Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num : (499/1000:ℝ)≤1/2))
    exact hh.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hn hden) hratio) hlead)
  · have he : mediumPrimes x=∅ := by
      unfold mediumPrimes
      rw [Icc_eq_empty (by exact hZR),filter_empty]
    rw [he,sum_empty]
    exact mul_nonneg hlead (Real.log_nonneg hB.le)

private noncomputable abbrev mediumLevel (x p : ℕ) := ⌊mediumLimit x/(p:ℝ)⌋₊
private noncomputable abbrev mediumCut (x p : ℕ) := ⌈((mediumLevel x p:ℕ):ℝ)^(1/3:ℝ)⌉₊
private noncomputable abbrev mediumEndpoint (x q : ℕ) : ℝ :=
  (endpointError (a2u x:ℝ) q:ℝ)+(endpointError (a2l x:ℝ) q:ℝ)+(Chebyshev.psi (a2u x)-Chebyshev.theta (a2u x))
private noncomputable abbrev mediumError (x p : ℕ) : ℝ :=
  ∑ d ∈ (Icc 1 (mediumLevel x p)).filter (fun d => d ∣ a2OddProd (mediumCut x p)), mediumEndpoint x (p*d)

private lemma mediumCut_le_z {x p : ℕ} (hx : 1≤x) (hpz : Taske724d7d203de1af512de02c5_z x≤p) :
    mediumCut x p ≤ Taske724d7d203de1af512de02c5_z x := by
  let Z := Taske724d7d203de1af512de02c5_z x
  have hx' : (1:ℝ)≤x := by exact_mod_cast hx
  have hz : (x:ℝ)^(1/8:ℝ) ≤ (Z:ℝ) := Nat.le_ceil _
  have hz1 := (Real.one_le_rpow hx' (by norm_num : 0≤(1/8:ℝ))).trans hz
  have hzp : (Z:ℝ)≤p := by exact_mod_cast hpz
  have h4 : mediumLimit x≤(Z:ℝ)^4 := calc
    _ ≤ (x:ℝ)^(1/2:ℝ) := Real.rpow_le_rpow_of_exponent_le hx' (by norm_num)
    _ = ((x:ℝ)^(1/8:ℝ))^4 := by rw [←Real.rpow_mul_natCast (by positivity)]; norm_num
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hz 4
  have hZ3 : (mediumLevel x p:ℝ) ≤ (Z:ℝ)^3 := calc
    _ ≤ mediumLimit x/(p:ℝ) := Nat.floor_le (by unfold mediumLimit; positivity)
    _ ≤ _ := (div_le_iff₀ (by linarith only [hz1,hzp] : (0:ℝ)<p)).mpr
      (h4.trans (by calc (Z:ℝ)^4 = (Z:ℝ)^3*Z := by ring
                         _ ≤ _ := mul_le_mul_of_nonneg_left hzp (by positivity)))
  apply Nat.ceil_le.mpr
  apply (Real.rpow_le_rpow (by positivity) hZ3 (by norm_num : 0≤(1/3:ℝ))).trans_eq
  rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity)]
  norm_num [Z]

private theorem oddProduct_dvd_of_le {u v : ℕ} (huv : u≤v) : a2OddProd u ∣ a2OddProd v := by
  apply prod_dvd_prod_of_subset
  intro p hp
  obtain ⟨hi,hh⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨Icc_subset_Icc_right (Nat.sub_le_sub_right huv _) hi,hh⟩

-- In these moduli p*d, the distinguished prime p is the largest prime
-- divisor. A single progression estimate therefore controls the whole sum.
theorem chen_interval_medium_progressions (A : ℝ) (hA : 0<A) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ x : ℕ in atTop, ∀ l u : ℕ,
      x/2≤l+2 → l≤u → u≤x+2 → l+2≤x →
      (∑ p ∈ mediumPrimes x,
        ∑ d ∈ (Icc 1 (mediumLevel x p)).filter (fun d => d∣a2OddProd (mediumCut x p)),
          |bvAPMass bvPrimeWeight l u (p*d) (p*d-2)-((u:ℝ)-l)/(p*d).totient|) ≤
        C*((x+2:ℕ):ℝ)*(Real.log ((x+2:ℕ):ℝ))^(-A) := by
  classical
  obtain ⟨C,hC,h⟩ := chen_prime_progressions_between A hA
  refine ⟨C,hC,?_⟩
  filter_upwards [h,Taske724d7d203de1af512de02c5_chen_A1_lower_aux_D_le_rpow,
    eventually_ge_atTop (1000:ℕ)] with x hx hlevel hbig
  intro l u hl hlu hu hlx
  let Z := Taske724d7d203de1af512de02c5_z x
  let P := mediumPrimes x
  let G (p : ℕ) := (Icc 1 (mediumLevel x p)).filter (fun d => d∣a2OddProd (mediumCut x p))
  let S (p : ℕ) := (G p).image (fun d => p*d)
  let E (m : ℕ) := |bvAPMass bvPrimeWeight l u m (m-2)-((u:ℝ)-l)/m.totient|
  have hz : 3≤Z := (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_z_bounds hbig).1
  have hlr : Taske724d7d203de1af512de02c5_chen_A1_lower_aux_l x≤l+4 := by
    unfold Taske724d7d203de1af512de02c5_chen_A1_lower_aux_l; omega
  have hcap := hlevel.trans (Real.rpow_le_rpow (by positivity)
    (show ((Taske724d7d203de1af512de02c5_chen_A1_lower_aux_l x:ℕ):ℝ)≤((l+4:ℕ):ℝ) by exact_mod_cast hlr)
    (by norm_num : (0:ℝ)≤999/2000))
  have hLD : mediumLimit x≤(roughLevel x:ℝ) := calc
    _ = ((x:ℝ)^(1/8:ℝ))^(499/125:ℝ) := by
      rw [←Real.rpow_mul (Nat.cast_nonneg _)]; norm_num [mediumLimit]
    _ ≤ (Z:ℝ)^Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0 := by
      rw [Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0_eq]
      exact Real.rpow_le_rpow (by positivity) (Nat.le_ceil _) (by norm_num)
    _ ≤ _ := Nat.le_ceil _
  have hsub : P.biUnion S ⊆ Icc 1 (roughLevel x) := by
    intro m hm
    obtain ⟨p,hp,hmS⟩ := mem_biUnion.mp hm
    change m ∈ (G p).image (fun d => p*d) at hmS
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hmS
    have hprime := (mem_filter.mp hp).2
    have hi := mem_Icc.mp (mem_filter.mp hd).1
    refine mem_Icc.mpr ⟨Nat.mul_pos hprime.pos hi.1,?_⟩
    have hfl : (d:ℝ) ≤ mediumLimit x/p :=
      (show (d:ℝ)≤(mediumLevel x p:ℝ) by exact_mod_cast hi.2).trans (Nat.floor_le (by unfold mediumLimit; positivity))
    have hval := ((le_div_iff₀ (show (0:ℝ)<p by exact_mod_cast hprime.pos)).mp hfl).trans hLD
    rw [mul_comm] at hval
    exact_mod_cast hval
  have hcop (m : ℕ) (hm : m∈P.biUnion S) : (m-2).Coprime m := by
    obtain ⟨p,hp,hmS⟩ := mem_biUnion.mp hm
    change m ∈ (G p).image (fun d => p*d) at hmS
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hmS
    obtain ⟨hi,hp'⟩ := mem_filter.mp hp
    have hpz := (mem_Icc.mp hi).1
    have hp3 : 3≤p := hz.trans hpz
    obtain ⟨hdI,hddiv⟩ := mem_filter.mp hd
    have h3 := hp3.trans (Nat.le_mul_of_pos_right p (mem_Icc.mp hdI).1)
    exact (Nat.coprime_self_sub_left (by omega)).mpr
      ((Nat.coprime_two_left.mpr (hp'.odd_of_ne_two (by omega))).mul_right
        ((a2OddProd_coprime_two _).coprime_dvd_right hddiv))
  have hdis : Set.PairwiseDisjoint (P : Set ℕ) S := by
    intro p hp r hr hne
    refine disjoint_left.mpr fun m hm hm' => ?_
    change m ∈ (G p).image (fun d => p*d) at hm
    change m ∈ (G r).image (fun e => r*e) at hm'
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hm
    obtain ⟨e,he,heq⟩ := mem_image.mp hm'
    have hpr := (mem_filter.mp hp).2
    have hrr := (mem_filter.mp hr).2
    have hrZ : Z≤r := (mem_Icc.mp (mem_filter.mp hr).1).1
    have hpZ : Z≤p := (mem_Icc.mp (mem_filter.mp hp).1).1
    have hrd : r∣d := (hrr.dvd_mul.mp (show r∣p*d from heq ▸ dvd_mul_right r e)).resolve_left
      (fun h => hne ((Nat.prime_dvd_prime_iff_eq hrr hpr).mp h).symm)
    have hprod := hrd.trans (mem_filter.mp hd).2
    have hfac := Nat.mem_primeFactors.mpr ⟨hrr,hprod,(a2OddProd_squarefree _).ne_zero⟩
    rw [a2OddProd_factors] at hfac
    exact (not_lt_of_ge (hrZ.trans' (mediumCut_le_z (by omega) hpZ))) (a2_mem_oddPrimes hfac).2.2
  have hb := hx l u (roughLevel x) (by omega) hlu hu (by omega) hcap
    (P.biUnion S) (fun m => m-2) hsub hcop
  change (∑ p ∈ P, ∑ d ∈ G p, E (p*d)) ≤ _
  change (∑ m ∈ P.biUnion S, E m) ≤ _ at hb
  rw [sum_biUnion hdis] at hb
  apply le_trans _ hb
  apply le_of_eq
  apply sum_congr rfl
  intro p hp
  exact (sum_image (fun a _ b _ he => Nat.mul_left_cancel (mem_filter.mp hp).2.pos he)).symm

theorem chen_medium_endpoint_errors : ∃ C : ℝ, 0<C ∧ ∀ᶠ x : ℕ in Filter.atTop,
    ∑ p ∈ mediumPrimes x, mediumError x p ≤ C*x*(Real.log x)^(-(4:ℝ)) := by
  classical
  obtain ⟨C,hC,he⟩ := A2Glue.glue_error_sum
  refine ⟨C,hC,?_⟩
  filter_upwards [he,Filter.eventually_ge_atTop (1:ℕ)] with x herr hx
  let Z := Taske724d7d203de1af512de02c5_z x
  let D (p : ℕ) := ⌊(Z:ℝ)^Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0/(p:ℝ)⌋₊
  let Y (p : ℕ) := if 3/2 ≤ Real.log (D p)/Real.log Z then Z else ⌈(D p:ℝ)^(2/3:ℝ)⌉₊
  change (∑ p ∈ mediumPrimes x, ∑ d ∈ (Icc 1 (D p)).filter (fun d => d∣a2OddProd (Y p)), mediumEndpoint x (p*d)) ≤ _ at herr
  apply le_trans _ herr
  apply sum_le_sum
  intro p hp
  obtain ⟨hpr,hpp⟩ := mem_filter.mp hp
  have hz : (x:ℝ)^(1/8:ℝ) ≤ (Z:ℝ) := Nat.le_ceil _
  have hD : mediumLevel x p≤D p := by
    apply Nat.floor_le_floor
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    calc mediumLimit x = ((x:ℝ)^(1/8:ℝ))^(499/125:ℝ) := by
           rw [←Real.rpow_mul (by positivity)]; norm_num [mediumLimit]
         _ ≤ _ := by rw [Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0_eq]; exact Real.rpow_le_rpow (by positivity) hz (by norm_num)
  have hY : mediumCut x p≤Y p := by
    dsimp only [Y]
    split
    · exact mediumCut_le_z hx (mem_Icc.mp hpr).1
    · apply Nat.ceil_le_ceil
      by_cases h : D p=0
      · have h' : mediumLevel x p=0 := Nat.eq_zero_of_le_zero (h ▸ hD)
        rw [h,h']; norm_num
      · have h1 : (1:ℝ)≤ D p := by exact_mod_cast (by omega : 1≤D p)
        exact (Real.rpow_le_rpow (by positivity) (show (mediumLevel x p:ℝ)≤D p by exact_mod_cast hD)
          (by norm_num : 0≤(1/3:ℝ))).trans (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num))
  apply sum_le_sum_of_subset_of_nonneg
  · intro d hd
    obtain ⟨hi,hdiv⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨Icc_subset_Icc_right hD hi,hdiv.trans (oddProduct_dvd_of_le hY)⟩
  · intro d _ _
    exact add_nonneg (add_nonneg (endpointError _ _).coe_nonneg (endpointError _ _).coe_nonneg)
      (sub_nonneg.mpr (Chebyshev.theta_le_psi _))

-- The same Rosser parameter s=3 works for every medium prime. The rounded
-- level still has the logarithm required by the reciprocal-prime sum.
private theorem medium_level_grows (K : ℕ) (η : ℝ) (hη : 0<η) :
    ∀ᶠ x : ℕ in Filter.atTop, ∀ p ∈ mediumPrimes x,
      K≤ mediumLevel x p ∧ 2≤ mediumCut x p ∧
      0<Real.log (mediumLevel x p:ℝ) ∧ 0<Real.log (mediumLimit x/p) ∧
      Real.log (mediumLimit x/p) ≤ (1+η)*Real.log (mediumLevel x p:ℝ) := by
  let B := max (max K 8) ⌈Real.exp (Real.log 2/η)⌉₊
  have hg := ((tendsto_rpow_atTop (by norm_num : 0<(1/8:ℝ))).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (B:ℝ)
  filter_upwards [hg,Filter.eventually_ge_atTop (1:ℕ)] with x hpow hx
  intro p hp
  have hx1 : (1:ℝ)≤x := by exact_mod_cast hx
  have hpp := (mem_filter.mp hp).2
  have hp' : (0:ℝ)<p := by exact_mod_cast hpp.pos
  have hr : (p:ℝ)≤(x:ℝ)^(1/3:ℝ) :=
    (show (p:ℝ) ≤ Taske724d7d203de1af512de02c5_root x by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).2).trans (Nat.floor_le (by positivity))
  have hb : (B:ℝ)≤ mediumLimit x/p := by
    change (B:ℝ)≤(x:ℝ)^(1/8:ℝ) at hpow
    apply hpow.trans
    apply (le_div_iff₀ hp').mpr
    calc _ ≤ (x:ℝ)^(1/8:ℝ)*(x:ℝ)^(1/3:ℝ) := mul_le_mul_of_nonneg_left hr (by positivity)
         _ = (x:ℝ)^((1/8:ℝ)+1/3) := (Real.rpow_add (zero_lt_one.trans_le hx1) _ _).symm
         _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  let D := mediumLevel x p
  have hBD : B≤D := Nat.le_floor hb
  have h8 : 8≤D := ((le_max_right _ _).trans (le_max_left _ _)).trans hBD
  have hD : (1:ℝ)<D := by exact_mod_cast (by omega : 1<D)
  have he : Real.exp (Real.log 2/η) ≤ (D:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hBD)
  have hlog := (Real.log_le_log (Real.exp_pos _) he)
  rw [Real.log_exp] at hlog
  have hsave := (div_le_iff₀ hη).mp hlog
  have hsmall : (D:ℝ) ≤ mediumLimit x/p := Nat.floor_le (by unfold mediumLimit; positivity)
  have hupper : mediumLimit x/p ≤ 2*(D:ℝ) := by linarith only [Nat.lt_floor_add_one (mediumLimit x/p),hD]
  have hL := Real.log_le_log (zero_lt_one.trans (hD.trans_le hsmall)) hupper
  rw [Real.log_mul (by norm_num) (zero_lt_one.trans hD).ne'] at hL
  refine ⟨((le_max_left _ _).trans (le_max_left _ _)).trans hBD,?_,Real.log_pos hD,
    Real.log_pos (hD.trans_le hsmall),?_⟩
  · apply Nat.lt_ceil.mpr
    simpa using Real.one_lt_rpow hD (by norm_num : 0<(1/3:ℝ))
  · linarith only [hL,hsave]

private theorem mediumCut_large (Y : ℕ) {x p : ℕ} (h : Y^3≤ mediumLevel x p) : Y≤ mediumCut x p := by
  have hR : (Y:ℝ)^3≤ (mediumLevel x p:ℝ) := by exact_mod_cast h
  have hh := Real.rpow_le_rpow (by positivity) hR (by norm_num : 0≤(1/3:ℝ))
  rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity),show ((3:ℕ):ℝ)*(1/3)=1 by norm_num,Real.rpow_one] at hh
  exact_mod_cast hh.trans (Nat.le_ceil _)

-- All medium primes are summed with a fixed upper-sieve parameter three.
-- The residual term is O(x/log^4 x) after aggregation over divisors.
theorem chen_interval_medium_sum (η A : ℝ) (hη : 0<η) (hη1 : η<1) (hA : 0<A) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ x : ℕ in Filter.atTop, ∀ l u : ℕ,
      x/2≤l+2 → l≤u → u≤x+2 → l+2≤x →
      (1-η)*(∑ p ∈ mediumPrimes x, ((intervalMedium x l u p).card:ℝ))*Real.log (l:ℝ) ≤
        (1+η)^4 * (2*Real.exp Real.eulerMascheroniConstant) *
        (Taske724d7d203de1af512de02c5_V (Taske724d7d203de1af512de02c5_z x)*
         Real.log (Taske724d7d203de1af512de02c5_z x)) *
        ((u:ℝ)-l) * (1/Real.log (mediumLimit x)) *
        Real.log ((8/3:ℝ)*(3-8/1000)/(4/3-8/1000)) + C*((x+2:ℕ):ℝ)*(Real.log ((x+2:ℕ):ℝ))^(-A) := by
  classical
  let E := 2*Real.exp Real.eulerMascheroniConstant
  have hE : 0<E := by dsimp [E]; positivity
  obtain ⟨κ,hκ,hκv⟩ := A2C.V_mul_log_asymptotic
  obtain ⟨Y,hY⟩ := hκv η hη
  obtain ⟨D₀,hper⟩ := chen_interval_medium_prime_upper (η*(E/3)) (by positivity)
  obtain ⟨C,hC,herr⟩ := chen_interval_medium_progressions A hA
  have hzinf : Filter.Tendsto Taske724d7d203de1af512de02c5_z Filter.atTop Filter.atTop :=
    tendsto_nat_ceil_atTop.comp ((tendsto_rpow_atTop (by norm_num : 0<(1/8:ℝ))).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  refine ⟨C,hC,?_⟩
  filter_upwards [herr,chen_medium_reciprocal_sum η hη,medium_level_grows (max (max D₀ 2) (Y^3)) η hη,
    Filter.eventually_ge_atTop (1000:ℕ),hzinf.eventually_ge_atTop Y] with x herr hr hlevels hx hzy
  intro l u hl hlu hu hlx
  let err (p : ℕ) := ∑ d ∈ (Icc 1 (mediumLevel x p)).filter (fun d => d∣a2OddProd (mediumCut x p)),
    |bvAPMass bvPrimeWeight l u (p*d) (p*d-2)-((u:ℝ)-l)/(p*d).totient|
  have herr := herr l u hl hlu hu hlx
  let Z := Taske724d7d203de1af512de02c5_z x
  let m : ℝ := (u:ℝ)-l
  let B : ℝ := (8/3)*(3-8/1000)/(4/3-8/1000)
  let K := (1+η)^3*E*κ*m
  have hm : 0≤ m := sub_nonneg.mpr (by exact_mod_cast hlu)
  have hK : 0≤K := by dsimp [K]; positivity
  have hz3 : 3≤Z := (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_z_bounds hx).1
  have hmain (p : ℕ) (hp : p∈mediumPrimes x) :
      ((intervalMedium x l u p).card:ℝ)*Real.log (l:ℝ) ≤
        K*(1/(((p:ℝ)-1)*Real.log (mediumLimit x/p))) + err p := by
    let D := mediumLevel x p
    let y := mediumCut x p
    obtain ⟨hD,hy2,hlogD,hlogT,hT⟩ := hlevels p hp
    obtain ⟨hi,hpp⟩ := mem_filter.mp hp
    have hpz := (mem_Icc.mp hi).1
    have hyz := mediumCut_le_z (by omega : 1≤x) hpz
    have hDp := (le_max_left _ _).trans hD
    have hd2 : 2≤D := (le_max_right _ _).trans hDp
    have hyY : Y≤y := mediumCut_large Y ((le_max_right _ _).trans hD)
    have hV := (hY y hyY).2
    change Taske724d7d203de1af512de02c5_V y * Real.log (y:ℝ) ≤ (1+η)*κ at hV
    have hVpos := (Taske724d7d203de1af512de02c5_chen_V_bounds_aux_V_pos y).le
    have hDr : (0:ℝ)<D := by exact_mod_cast (by omega : 0<D)
    have hylog : Real.log (D:ℝ)≤3*Real.log (y:ℝ) := by
      have h := Real.log_le_log (Real.rpow_pos_of_pos hDr (1/3:ℝ)) (show (D:ℝ)^(1/3:ℝ) ≤ (y:ℝ) from Nat.le_ceil _)
      rw [Real.log_rpow hDr] at h
      linarith only [h]
    have hη0 : 0≤1+η := by positivity
    have hcut : Taske724d7d203de1af512de02c5_V y ≤ (3*(1+η)^2*κ)/Real.log (mediumLimit x/p) := by
      apply (le_div_iff₀ hlogT).mpr
      calc _ ≤ Taske724d7d203de1af512de02c5_V y*((1+η)*(3*Real.log (y:ℝ))) :=
             mul_le_mul_of_nonneg_left (hT.trans (mul_le_mul_of_nonneg_left hylog hη0)) hVpos
           _ = (3*(1+η))*(Taske724d7d203de1af512de02c5_V y*Real.log (y:ℝ)) := by ring
           _ ≤ (3*(1+η))*((1+η)*κ) := mul_le_mul_of_nonneg_left hV (by positivity)
           _ = _ := by ring
    have hh := hper x l u p D 3 ((le_max_left _ _).trans hDp) hd2 (by omega) hlu hpp (by omega) hpz
      (by norm_num) le_rfl hy2 hyz
    apply hh.trans
    apply add_le_add _ le_rfl
    have hp1 : (1:ℝ)<p := by exact_mod_cast hpp.one_lt
    change (E/3+η*(E/3))*Taske724d7d203de1af512de02c5_V y*(m/((p:ℝ)-1)) ≤ _
    calc _ ≤ (E/3+η*(E/3))*((3*(1+η)^2*κ)/Real.log (mediumLimit x/p))*(m/((p:ℝ)-1)) :=
           mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcut (by positivity)) (div_nonneg hm (sub_nonneg.mpr hp1.le))
         _ = _ := by dsimp only [K]; field_simp [(sub_pos.mpr hp1).ne',hlogT.ne']
  have hs := sum_le_sum hmain
  rw [←sum_mul,sum_add_distrib,←mul_sum] at hs
  have hb := hs.trans (add_le_add (mul_le_mul_of_nonneg_left hr hK) herr)
  have hv := (hY Z hzy).1
  change (1-η)*κ ≤ Taske724d7d203de1af512de02c5_V Z*Real.log (Z:ℝ) at hv
  have h0 : 0 ≤ (1+η)^4*E*m*(1/Real.log (mediumLimit x))*Real.log B := by
    have hx1 : (1:ℝ)<x := by exact_mod_cast (by omega : 1<x)
    have hlD : 0<Real.log (mediumLimit x) := Real.log_pos (Real.one_lt_rpow hx1 (by norm_num))
    have hlB : 0<Real.log B := Real.log_pos (by norm_num [B])
    positivity
  have he0 : 0≤C*((x+2:ℕ):ℝ)*(Real.log ((x+2:ℕ):ℝ))^(-A) := by positivity
  have hc := mul_le_mul_of_nonneg_right hv h0
  have hscaled := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hη1.le)
  have htail := mul_le_of_le_one_left he0 (by linarith only [hη.le] : 1-η≤1)
  dsimp only [K,E,B,m,Z] at hscaled hc
  linarith only [hscaled,hc,htail]


theorem chen_forward_medium_sum_weighted (η : ℝ) (hη : 0<η) (hη1 : η<1) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ x : ℕ in Filter.atTop,
      (1-η)*(∑ p ∈ mediumPrimes x, ((forwardMedium x p).card:ℝ))*Real.log ((x/2:ℕ):ℝ) ≤
        (1+η)^4 * (2*Real.exp Real.eulerMascheroniConstant) *
        (Taske724d7d203de1af512de02c5_V (Taske724d7d203de1af512de02c5_z x)*
         Real.log (Taske724d7d203de1af512de02c5_z x)) *
        (((a2u x:ℕ):ℝ)-((a2l x:ℕ):ℝ)) * (1/Real.log (mediumLimit x)) *
        Real.log ((8/3:ℝ)*(3-8/1000)/(4/3-8/1000)) + C*x*(Real.log x)^(-(4:ℝ)) := by
  obtain ⟨C,hC,h⟩ := chen_interval_medium_sum η 4 hη hη1 (by norm_num)
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (8:ℕ)] with x hx hbig
  have hh := hx (a2l x) (a2u x) (by unfold a2l; omega) (by unfold a2l a2u; omega)
    (by rfl) (by unfold a2l; omega)
  have hlog := Real.log_le_log (by exact_mod_cast (show 0<x/2 by omega) : (0:ℝ)<((x/2:ℕ):ℝ))
    (by exact_mod_cast (show x/2≤a2l x by unfold a2l; omega) : ((x/2:ℕ):ℝ)≤(a2l x:ℝ))
  have hcoef : 0 ≤ (1-η)*(∑ p ∈ mediumPrimes x, ((forwardMedium x p).card:ℝ)) :=
    mul_nonneg (sub_nonneg.mpr hη1.le) (sum_nonneg (fun _ _ => Nat.cast_nonneg _))
  apply ((mul_le_mul_of_nonneg_left hlog hcoef).trans hh).trans
  apply add_le_add le_rfl
  have hx0 : (0:ℝ)<x := by exact_mod_cast (show 0<x by omega)
  have hl : 0<Real.log (x:ℝ) := Real.log_pos (by exact_mod_cast (show 1<x by omega))
  have hle := Real.log_le_log hx0 (show (x:ℝ)≤((x+2:ℕ):ℝ) by exact_mod_cast (Nat.le_add_right x 2))
  calc _ ≤ (C*(2*x))*(Real.log (x:ℝ))^(-(4:ℝ)) :=
         mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast (show x+2≤2*x by omega)) hC.le)
           (Real.rpow_le_rpow_of_nonpos hl hle (by norm_num)) (by positivity) (by positivity)
       _ = _ := by ring


-- Convert the summed sieve to the Chen coefficient on the original scale.
set_option maxHeartbeats 1200000 in
theorem chen_forward_medium_count :
    ∀ᶠ x : ℕ in Filter.atTop,
      (∑ p ∈ mediumPrimes x, ((forwardMedium x p).card:ℝ)) ≤
        (1+Taske724d7d203de1af512de02c5_slack)*Taske724d7d203de1af512de02c5_a2*
          ((x:ℝ)/2)*Taske724d7d203de1af512de02c5_V (Taske724d7d203de1af512de02c5_z x)/Real.log (x:ℝ) := by
  let η : ℝ := 1/100000
  let a := Taske724d7d203de1af512de02c5_a2
  let B : ℝ := (8/3)*(3-8/1000)/(4/3-8/1000)
  let E := 2*Real.exp Real.eulerMascheroniConstant
  have hη : 0<η := by norm_num [η]
  have hη1 : η<1 := by norm_num [η]
  have hE : 0<E := by dsimp only [E]; positivity
  have hB : 0<Real.log B := Real.log_pos (by norm_num [B])
  have ha : a=E*Real.log B/(8*(499/1000)) := by
    norm_num [a,E,B,Taske724d7d203de1af512de02c5_a2,Taske724d7d203de1af512de02c5_slack]
  have ha0 : 0<a := by rw [ha]; positivity
  obtain ⟨C,hC,hW⟩ := chen_forward_medium_sum_weighted η hη hη1
  obtain ⟨c,hc,hV⟩ := Taske724d7d203de1af512de02c5_chen_A1_lower_aux_V_lower
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hz := (Taske724d7d203de1af512de02c5_chen_V_bounds_aux_z_ratio.eventually_lt_const
    (show (1/8:ℝ)<(1+η)/8 by linarith))
  filter_upwards [hW,hz,Filter.eventually_ge_atTop (200000:ℕ),
    hlog.eventually_ge_atTop (max 1 (max (Real.log 3/η) (2*C/(η*a*c))))] with x hw hz hx hL0
  let Z := Taske724d7d203de1af512de02c5_z x
  let V := Taske724d7d203de1af512de02c5_V Z
  let L := Real.log (x:ℝ)
  let M := a*((x:ℝ)/2)*V
  let S := ∑ p ∈ mediumPrimes x, ((forwardMedium x p).card:ℝ)
  have hx0 : (0:ℝ)<x := by exact_mod_cast (by omega : 0<x)
  change max 1 _ ≤ L at hL0
  have hL1 : 1≤L := (le_max_left _ _).trans hL0
  have hL : 0<L := zero_lt_one.trans_le hL1
  have hz3 : 3≤Z := (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_z_bounds (by omega : 1000≤x)).1
  have hzpos : 0<Real.log (Z:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1<Z))
  have hzL : Real.log (Z:ℝ) ≤ (1+η)/8*L := (div_le_iff₀ hL).mp hz.le
  have hVL : c/L ≤ V := (div_le_div_of_nonneg_left hc.le hzpos
    (hzL.trans (mul_le_of_le_one_left hL.le (by norm_num [η])))).trans (hV Z hz3)
  have hV0 : 0≤V := (div_pos hc hL).le.trans hVL
  have hM : 0≤M := by dsimp only [M]; positivity
  have hlow : η*a*c*L ≥ 2*C := (div_le_iff₀ (by positivity)).mp
    ((le_max_right _ _).trans ((le_max_right _ _).trans hL0)) |> fun h => by linarith only [h]
  have hL3 : L≤L^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hL1) (by positivity : 0≤L*(L+1))]
  have herr : C*x*L^(-(4:ℝ)) ≤ η*M := by
    rw [Real.rpow_neg hL.le,show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    have h3 := mul_le_mul_of_nonneg_left hL3 (by positivity : 0≤η*a*c)
    calc C*x*(L^4)⁻¹ ≤ η*a*((x:ℝ)/2)*(c/L) := by
           field_simp [hL.ne']
           convert hlow.trans h3 using 1 <;> ring
         _ ≤ η*M := by
           calc _ ≤ η*a*((x:ℝ)/2)*V := mul_le_mul_of_nonneg_left hVL (by positivity)
                _ = _ := by dsimp only [M]; ring
  have hF : (0:ℝ)<(x/2:ℕ) := by exact_mod_cast (by omega : 0<x/2)
  have hfl : (1-η)*L ≤ Real.log ((x/2:ℕ):ℝ) := by
    have hh : (x:ℝ) ≤ 3*((x/2:ℕ):ℝ) := by exact_mod_cast (by omega : x≤3*(x/2))
    have h := Real.log_le_log hx0 hh
    rw [Real.log_mul (by norm_num) hF.ne'] at h
    have h3 := (div_le_iff₀ hη).mp ((le_max_left _ _).trans ((le_max_right _ _).trans hL0))
    change L ≤ Real.log 3 + Real.log ((x/2:ℕ):ℝ) at h
    rw [mul_comm] at h3
    rw [sub_mul,one_mul]
    exact (sub_le_iff_le_add).mpr (h.trans (by simpa only [add_comm] using add_le_add_right h3 (Real.log ((x/2:ℕ):ℝ))))
  let m : ℝ := ((a2u x:ℕ):ℝ)-((a2l x:ℕ):ℝ)
  have hm : 0 ≤ m := sub_nonneg.mpr (by exact_mod_cast (show a2l x ≤ a2u x by unfold a2l a2u; omega))
  have hm' : m≤(1+η)*((x:ℝ)/2) := by
    have hhalf : (x:ℝ)≤2*((x/2:ℕ):ℝ)+1 := by exact_mod_cast (by omega : x≤2*(x/2)+1)
    dsimp [m,a2u,a2l,η]; push_cast
    have hxx : (200000:ℝ)≤x := by exact_mod_cast hx
    linarith only [hxx,hhalf]
  have hd : Real.log (mediumLimit x)=(499/1000)*L := Real.log_rpow hx0 _
  change (1-η)*S*Real.log ((x/2:ℕ):ℝ) ≤ (1+η)^4*E*(V*Real.log (Z:ℝ))*m*(1/Real.log (mediumLimit x))*Real.log B+C*x*L^(-(4:ℝ)) at hw
  rw [hd] at hw
  have hmain : (1+η)^4*E*(V*Real.log (Z:ℝ))*m*(1/((499/1000)*L))*Real.log B ≤ (1+η)^6*M := by
    calc _ ≤ (1+η)^4*E*(V*((1+η)/8*L))*((1+η)*((x:ℝ)/2))*(1/((499/1000)*L))*Real.log B := by gcongr
         _ = _ := by dsimp only [M]; rw [ha]; field_simp [hL.ne']
  have hS : 0≤S := by exact sum_nonneg (fun p _ => Nat.cast_nonneg _)
  have hleft := mul_le_mul_of_nonneg_left hfl (mul_nonneg (sub_nonneg.mpr hη1.le) hS)
  have hout := hleft.trans (hw.trans (add_le_add hmain herr))
  have hcst : (1+η)^6+η ≤ (1+Taske724d7d203de1af512de02c5_slack)*(1-η)^2 := by norm_num [η,Taske724d7d203de1af512de02c5_slack]
  have hcomp := mul_le_mul_of_nonneg_right hcst hM
  apply (le_div_iff₀ hL).mpr
  change S*L ≤ (1+Taske724d7d203de1af512de02c5_slack)*a*((x:ℝ)/2)*V
  apply le_of_mul_le_mul_left (a:=(1-η)^2) _ (sq_pos_of_pos (sub_pos.mpr hη1))
  dsimp only [M] at hout hcomp
  linarith only [hout,hcomp]

-- The following double count adapts the verified Chen weight argument in
-- Conjectures.Cuts.Taske724d7d203de1af512de02c5 to the prime n - 2.
-- Removing the first four integers makes the medium-prime translate inject
-- into the actual upper-sieve support for every divisor simultaneously.
private noncomputable def coreRough (x : ℕ) : Finset ℕ :=
  (Ioc (x/2) x).filter fun n => (n-2).Prime ∧
    (∀ p ∈ n.primeFactors, Taske724d7d203de1af512de02c5_z x ≤ p) ∧ x/2+4<n
private noncomputable def coreGood (x : ℕ) : Finset ℕ := by
  classical
  exact (coreRough x).filter fun n => n.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n=p*q
private noncomputable def coreShifted (x p : ℕ) : Finset ℕ := (coreRough x).filter (fun n => p ∣ n)
private noncomputable def forwardTriple (x : ℕ) : Finset ℕ :=
  (Taske724d7d203de1af512de02c5_tripleRaw x).filter (fun n => (n-2).Prime)
private theorem core_weight_pointwise (x n : ℕ) (hx : 2 ≤ x)
    (hn : n ∈ coreRough x)
    (hng : n ∉ coreGood x)
    (hnsq : ¬ ∃ p, Nat.Prime p ∧ Taske724d7d203de1af512de02c5_z x ≤ p ∧ p ^ 2 ∣ n) :
    2 ≤ (((Finset.Icc (Taske724d7d203de1af512de02c5_z x)
        (Taske724d7d203de1af512de02c5_root x)).filter Nat.Prime).filter
        (fun p => p ∣ n)).card +
      (if n ∈ forwardTriple x then 1 else 0) := by
  classical
  have hmem := Finset.mem_filter.mp hn
  have hnIoc : n ∈ Finset.Ioc (x / 2) x := hmem.1
  have hnle : n ≤ x := (Finset.mem_Ioc.mp hnIoc).2
  have hnP2 : (n - 2).Prime := hmem.2.1
  have hrough : ∀ p ∈ n.primeFactors, Taske724d7d203de1af512de02c5_z x ≤ p := hmem.2.2.1
  have hng' : ¬ (n.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p * q) := by
    intro h
    exact hng (Finset.mem_filter.mpr ⟨hn, h⟩)
  have hnnp : ¬ n.Prime := fun h => hng' (Or.inl h)
  have hn2 : 2 ≤ n := by
    have h1 : x / 2 < n := (Finset.mem_Ioc.mp hnIoc).1
    omega
  have hn1 : n ≠ 1 := by omega
  have hn0 : n ≠ 0 := by omega
  set p1 := n.minFac with hp1eq
  have hp1 : p1.Prime := Nat.minFac_prime hn1
  have hp1d : p1 ∣ n := Nat.minFac_dvd n
  have hp1z : Taske724d7d203de1af512de02c5_z x ≤ p1 :=
    hrough p1 (Nat.mem_primeFactors.mpr ⟨hp1, hp1d, hn0⟩)
  set m := n / p1 with hmeq
  have hnm : n = p1 * m := (Nat.mul_div_cancel' hp1d).symm
  have hm1 : m ≠ 1 := by
    intro h
    apply hnnp
    rw [hnm, h, mul_one]
    exact hp1
  have hm2 : 2 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · rw [h0, mul_zero] at hnm
      omega
    · rcases Nat.eq_or_lt_of_le hpos with h1 | h1
      · exact absurd h1.symm hm1
      · exact h1
  have hp1ndvdm : ¬ p1 ∣ m := by
    intro h
    apply hnsq
    refine ⟨p1, hp1, hp1z, ?_⟩
    rw [hnm, sq]
    exact Nat.mul_dvd_mul_left p1 h
  set p2 := m.minFac with hp2eq
  have hp2 : p2.Prime := Nat.minFac_prime (by omega)
  have hp2dm : p2 ∣ m := Nat.minFac_dvd m
  have hp2dn : p2 ∣ n := by
    rw [hnm]
    exact dvd_mul_of_dvd_right hp2dm p1
  have hp2z : Taske724d7d203de1af512de02c5_z x ≤ p2 :=
    hrough p2 (Nat.mem_primeFactors.mpr ⟨hp2, hp2dn, hn0⟩)
  have hne12 : p1 ≠ p2 := by
    intro h
    exact hp1ndvdm (h.symm ▸ hp2dm)
  have hp1le2 : p1 ≤ p2 := Nat.minFac_le_of_dvd hp2.two_le hp2dn
  set k := m / p2 with hkeq
  have hmk : m = p2 * k := (Nat.mul_div_cancel' hp2dm).symm
  have hk1 : k ≠ 1 := by
    intro h
    apply hng'
    refine Or.inr ⟨p1, p2, hp1, hp2, hne12, ?_⟩
    rw [hnm, hmk, h, mul_one]
  have hk2 : 2 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0, mul_zero] at hmk
      omega
    · rcases Nat.eq_or_lt_of_le hpos with h1 | h1
      · exact absurd h1.symm hk1
      · exact h1
  set p3 := k.minFac with hp3eq
  have hp3 : p3.Prime := Nat.minFac_prime hk1
  have hp3dk : p3 ∣ k := Nat.minFac_dvd k
  have hp3dm : p3 ∣ m := by
    rw [hmk]
    exact dvd_mul_of_dvd_right hp3dk p2
  have hp3dn : p3 ∣ n := by
    rw [hnm]
    exact dvd_mul_of_dvd_right hp3dm p1
  have hp3z : Taske724d7d203de1af512de02c5_z x ≤ p3 :=
    hrough p3 (Nat.mem_primeFactors.mpr ⟨hp3, hp3dn, hn0⟩)
  have hp2le3 : p2 ≤ p3 := Nat.minFac_le_of_dvd hp3.two_le hp3dm
  have hp1le3 : p1 ≤ p3 := le_trans hp1le2 hp2le3
  have hp3lek : p3 ≤ k := Nat.minFac_le_of_dvd hk2 (dvd_refl k)
  have hnfact : n = p1 * p2 * k := by rw [hnm, hmk]; ring
  have hp1cube : p1 ^ 3 ≤ n := by
    have h1 : p1 * p2 * p3 ≤ n := by
      calc p1 * p2 * p3 ≤ p1 * p2 * k := Nat.mul_le_mul_left (p1 * p2) hp3lek
        _ = n := hnfact.symm
    calc p1 ^ 3 = p1 * (p1 * p1) := by ring
      _ ≤ p1 * (p2 * p3) := Nat.mul_le_mul (le_refl p1) (Nat.mul_le_mul hp1le2 hp1le3)
      _ = p1 * p2 * p3 := by ring
      _ ≤ n := h1
  have hp1r : p1 ≤ Taske724d7d203de1af512de02c5_root x := by
    unfold Taske724d7d203de1af512de02c5_root
    apply Nat.le_floor
    have h1 : (p1 : ℝ) ^ 3 ≤ (x : ℝ) := by exact_mod_cast (hp1cube.trans hnle)
    have h2 : ((p1 : ℝ) ^ 3) ^ (1 / 3 : ℝ) = (p1 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [← h2]
    exact Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  by_cases hcase : p2 ≤ Taske724d7d203de1af512de02c5_root x
  · have hsub : ({p1, p2} : Finset ℕ) ⊆
        ((Finset.Icc (Taske724d7d203de1af512de02c5_z x)
          (Taske724d7d203de1af512de02c5_root x)).filter Nat.Prime).filter (fun p => p ∣ n) := by
      intro q hq
      rw [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · rw [Finset.mem_filter]
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp1z, hp1r⟩, hp1⟩, hp1d⟩
      · rw [Finset.mem_filter]
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp2z, hcase⟩, hp2⟩, hp2dn⟩
    have h2 : 2 ≤ (((Finset.Icc (Taske724d7d203de1af512de02c5_z x)
        (Taske724d7d203de1af512de02c5_root x)).filter Nat.Prime).filter
        (fun p => p ∣ n)).card := by
      calc 2 = ({p1, p2} : Finset ℕ).card := (Finset.card_pair hne12).symm
        _ ≤ _ := Finset.card_le_card hsub
    have h3 : 0 ≤ (if n ∈ forwardTriple x then 1 else 0) := by
      split_ifs <;> omega
    omega
  · have hcase' : Taske724d7d203de1af512de02c5_root x < p2 := Nat.not_le.mp hcase
    have hp2gt : (x : ℝ) ^ (1 / 3 : ℝ) < (p2 : ℝ) := by
      have h2 : (x : ℝ) ^ (1 / 3 : ℝ) <
          ((Taske724d7d203de1af512de02c5_root x : ℕ) : ℝ) + 1 := by
        unfold Taske724d7d203de1af512de02c5_root
        exact Nat.lt_floor_add_one _
      have h3 : ((Taske724d7d203de1af512de02c5_root x : ℕ) : ℝ) + 1 ≤ (p2 : ℝ) := by
        exact_mod_cast hcase'
      linarith
    have hk3 : k = p3 := by
      by_contra hne
      have hgt : p3 < k := lt_of_le_of_ne hp3lek (Ne.symm hne)
      have hnpk : ¬ Nat.Prime k := Nat.not_prime_of_dvd_of_lt hp3dk hp3.two_le hgt
      have hk0 : k ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 2) hk2)
      have hsq : p3 ^ 2 ≤ k := Nat.minFac_sq_le_self (Nat.pos_of_ne_zero hk0) hnpk
      have hn3 : p2 ^ 3 ≤ n := by
        calc p2 ^ 3 = p2 * p2 ^ 2 := by ring
          _ ≤ p2 * p3 ^ 2 := Nat.mul_le_mul (le_refl p2) (Nat.pow_le_pow_left hp2le3 2)
          _ ≤ (p1 * p2) * k :=
            Nat.mul_le_mul (Nat.le_mul_of_pos_left p2 hp1.pos) hsq
          _ = n := hnfact.symm
      have hn3R : (p2 : ℝ) ^ 3 ≤ (n : ℝ) := by exact_mod_cast hn3
      have hp2cub : (x : ℝ) < (p2 : ℝ) ^ 3 := by
        have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
        have h1 : ((x : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = (x : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
          norm_num
        have h2 : ((x : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) < (p2 : ℝ) ^ (3 : ℕ) :=
          pow_lt_pow_left₀ hp2gt (by positivity) (by decide)
        linarith
      have hnleR : (n : ℝ) ≤ (x : ℝ) := by exact_mod_cast hnle
      linarith
    have hn123 : n = p1 * p2 * p3 := by rw [hnfact, hk3]
    have htripleRaw : n ∈ Taske724d7d203de1af512de02c5_tripleRaw x := by
      unfold Taske724d7d203de1af512de02c5_tripleRaw
      rw [Finset.mem_filter]
      exact ⟨hnIoc, p1, p2, p3, hp1, hp2, hp3, hp1z, hp1r, hcase', hp2le3, hn123⟩
    have htriple : n ∈ forwardTriple x := by
      unfold forwardTriple
      rw [Finset.mem_filter]
      exact ⟨htripleRaw, hnP2⟩
    have h1 : 1 ≤ (((Finset.Icc (Taske724d7d203de1af512de02c5_z x)
        (Taske724d7d203de1af512de02c5_root x)).filter Nat.Prime).filter
        (fun p => p ∣ n)).card := by
      calc 1 = ({p1} : Finset ℕ).card := by simp
        _ ≤ _ := Finset.card_le_card (by
          intro q hq
          rw [Finset.mem_singleton] at hq
          subst hq
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp1z, hp1r⟩, hp1⟩, hp1d⟩)
    rw [ite_eq_left_iff.mpr (fun h => absurd htriple h)]
    omega
private theorem chen_weight_on (x : ℕ) (hx : 2≤x) (I : Finset ℕ) :
    2*(I∩coreRough x).card ≤ 2*(I∩coreGood x).card +
      (∑ p ∈ mediumPrimes x, (I∩coreShifted x p).card) + (I∩forwardTriple x).card +
      2*(I∩largeSquares x (Taske724d7d203de1af512de02c5_z x-1)).card := by
  classical
  let P := mediumPrimes x
  let D := largeSquares x (Taske724d7d203de1af512de02c5_z x-1)
  let v (T : Finset ℕ) (n : ℕ) : ℕ := if n∈T then 1 else 0
  have hcard (T : Finset ℕ) : (∑ n ∈ I, v T n)=(I∩T).card := by
    rw [←filter_mem_eq_inter,card_filter]
  have hpt (n : ℕ) : 2*v (coreRough x) n ≤ 2*v (coreGood x) n +
      (∑ p ∈ P, v (coreShifted x p) n) + v (forwardTriple x) n + 2*v D n := by
    by_cases hR : n∈coreRough x
    · have hM : (∑ p ∈ P, v (coreShifted x p) n)=(P.filter (fun p => p∣n)).card := by
        simp only [v,coreShifted,mem_filter,hR,true_and,card_filter]
      rw [hM]
      by_cases hG : n∈coreGood x
      · simp only [v,hR,hG,if_true]; omega
      by_cases hD : n∈D
      · simp only [v,hR,hD,if_true]; omega
      have hn := mem_Ioc.mp (mem_filter.mp hR).1
      have hn0 : 0<n := by omega
      have hs (p : ℕ) (hp : p.Prime) (hpz : Taske724d7d203de1af512de02c5_z x ≤ p) (hd : p^2∣n) : False := by
        have hpn := (dvd_pow_self p (by decide : 2≠0)).trans hd
        apply hD
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hn0,hn.2⟩,p,mem_Icc.mpr
          ⟨by have := hp.two_le; omega,(Nat.le_of_dvd hn0 hpn).trans hn.2⟩,hd⟩
      have h := core_weight_pointwise x n hx hR hG (by rintro ⟨p,hp,hz,hd⟩; exact hs p hp hz hd)
      simpa only [v,hR,hG,hD,if_true,if_false,mul_one,mul_zero,zero_add,add_zero,P,mediumPrimes] using h
    · simp [v,hR]
  have hsum := sum_le_sum (s:=I) (fun n _ => hpt n)
  have hex : (∑ n ∈ I, ∑ p ∈ P, v (coreShifted x p) n) =
      ∑ p ∈ P, (I∩coreShifted x p).card := by
    rw [sum_comm]; simp only [hcard]
  simpa only [sum_add_distrib,←mul_sum,hex,hcard,P,D] using hsum

-- Localized Chen's inequality. The square-divisor error is controlled by
-- the length H even in an individual square-root interval.
theorem chen_interval_weight_sum (x A H t : ℕ) (hx : 2≤x) (ht : 0<t)
    (hz : t<Taske724d7d203de1af512de02c5_z x) (hpow : t^4≤H) (hsize : x≤4*H^2) :
    let I := Icc A (A+H)
    2*(I∩coreRough x).card ≤ 2*(I∩coreGood x).card +
      (∑ p ∈ mediumPrimes x, (I∩coreShifted x p).card) + (I∩forwardTriple x).card +
      100*(H/t) := by
  let I := Icc A (A+H)
  have h := chen_weight_on x hx I
  have htail := square_tail_short A H x (Taske724d7d203de1af512de02c5_z x-1) t ht (by omega) hpow hsize
  exact h.trans (Nat.add_le_add_left ((Nat.mul_le_mul_left 2 htail).trans_eq (by ring)) _)

theorem chen_forward_weight_sum :
    ∀ᶠ x : ℕ in Filter.atTop,
      ((coreGood x).card : ℝ) ≥ ((coreRough x).card : ℝ) -
        (1 / 2) * (∑ p ∈ (Finset.Icc (Taske724d7d203de1af512de02c5_z x) (Taske724d7d203de1af512de02c5_root x)).filter Nat.Prime,
          ((coreShifted x p).card : ℝ)) -
        (1 / 2) * ((forwardTriple x).card : ℝ) - 2 * (x : ℝ) ^ (7 / 8 : ℝ) := by
  classical
  filter_upwards [Filter.eventually_ge_atTop (256 : ℕ)] with x hx
  have hxR : (256 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hxpos : (0 : ℝ) < (x : ℝ) := by linarith
  have hr8 : (2 : ℝ) ≤ (x : ℝ) ^ (1 / 8 : ℝ) := by
    have h1 : (2 : ℝ) = (256 : ℝ) ^ (1 / 8 : ℝ) := by
      have h2 : (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by norm_num
      rw [h2, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h1]
    exact Real.rpow_le_rpow (by norm_num) hxR (by norm_num)
  have hzle : (x : ℝ) ^ (1 / 8 : ℝ) ≤
      ((Taske724d7d203de1af512de02c5_z x : ℕ) : ℝ) := by
    unfold Taske724d7d203de1af512de02c5_z
    exact Nat.le_ceil _
  have hz2 : 2 ≤ Taske724d7d203de1af512de02c5_z x := by
    exact_mod_cast (hr8.trans hzle)
  have hzhalf : (x : ℝ) ^ (1 / 8 : ℝ) / 2 ≤
      ((Taske724d7d203de1af512de02c5_z x : ℕ) : ℝ) - 1 := by linarith
  have hErr : (x : ℝ) / (((Taske724d7d203de1af512de02c5_z x : ℕ) : ℝ) - 1) ≤
      2 * (x : ℝ) ^ (7 / 8 : ℝ) := by
    have hstep : (x : ℝ) / (((Taske724d7d203de1af512de02c5_z x : ℕ) : ℝ) - 1) ≤
        (x : ℝ) / ((x : ℝ) ^ (1 / 8 : ℝ) / 2) :=
      div_le_div_of_nonneg_left hxpos.le (by positivity) hzhalf
    have hxpow : (x : ℝ) = (x : ℝ) ^ (1 / 8 : ℝ) * (x : ℝ) ^ (7 / 8 : ℝ) := by
      rw [← Real.rpow_add hxpos]
      norm_num
    have heq : (x : ℝ) / ((x : ℝ) ^ (1 / 8 : ℝ) / 2) = 2 * (x : ℝ) ^ (7 / 8 : ℝ) := by
      rw [div_eq_iff (by positivity)]
      calc (x : ℝ) = (x : ℝ) ^ (1 / 8 : ℝ) * (x : ℝ) ^ (7 / 8 : ℝ) := hxpow
        _ = 2 * (x : ℝ) ^ (7 / 8 : ℝ) * ((x : ℝ) ^ (1 / 8 : ℝ) / 2) := by ring
    linarith
  let S := coreRough x
  have h := chen_weight_on x (by omega) S
  have hgood : S∩coreGood x=coreGood x := inter_eq_right.mpr (filter_subset _ _)
  have hrough : S∩coreRough x=S := inter_self _
  rw [hgood,hrough] at h
  have hshift := sum_le_sum (s:=mediumPrimes x) (fun p _ => card_le_card (inter_subset_right : S∩coreShifted x p ⊆ coreShifted x p))
  have hnat := h.trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hshift _)
    (card_le_card inter_subset_right)) (Nat.mul_le_mul_left 2 (card_le_card inter_subset_right)))
  have hzpos : 0<Taske724d7d203de1af512de02c5_z x-1 := by omega
  have hsq : ((largeSquares x (Taske724d7d203de1af512de02c5_z x-1)).card:ℝ) ≤ 2*(x:ℝ)^(7/8:ℝ) := by
    have hh := (show ((largeSquares x (Taske724d7d203de1af512de02c5_z x-1)).card:ℝ) ≤
      ((x/(Taske724d7d203de1af512de02c5_z x-1):ℕ):ℝ) by exact_mod_cast largeSquares_card x _ hzpos).trans Nat.cast_div_le
    rw [Nat.cast_sub (by omega),Nat.cast_one] at hh
    exact hh.trans hErr
  have hreal : 2*((coreRough x).card:ℝ) ≤ 2*((coreGood x).card:ℝ) +
      (∑ p ∈ mediumPrimes x, ((coreShifted x p).card:ℝ)) + ((forwardTriple x).card:ℝ) +
      2*((largeSquares x (Taske724d7d203de1af512de02c5_z x-1)).card:ℝ) := by exact_mod_cast hnat
  change _ ≥ _ - 1/2*(∑ p ∈ mediumPrimes x, ((coreShifted x p).card:ℝ)) - _ - _
  linarith only [hreal,hsq]


private theorem coreShifted_le_medium (x p : ℕ) (hx : 8≤x) :
    (coreShifted x p).card ≤ (forwardMedium x p).card := by
  classical
  apply card_le_card_of_injOn (fun n => n-2)
  · intro n hn
    obtain ⟨hn, hp⟩ := mem_filter.mp hn
    obtain ⟨hi, hprime, hr, hfloor⟩ := mem_filter.mp hn
    have hk : n-2+2=n := by omega
    apply mem_forwardMedium.mpr
    refine ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,hprime,hk ▸ hp⟩,by simpa only [hk] using hr⟩
    · change x/2+2 < n-2; omega
    · have hu := (mem_Ioc.mp hi).2
      change n-2 ≤ x+2; omega
  · intro a ha b hb he
    have ha' := (mem_filter.mp (mem_filter.mp ha).1).2.2.2
    have hb' := (mem_filter.mp (mem_filter.mp hb).1).2.2.2
    dsimp at he; omega

private theorem rough_le_core (x : ℕ) : (forwardRough x).card ≤ (coreRough x).card+4 := by
  classical
  have hs : forwardRough x ⊆ coreRough x ∪ Ioc (x/2) (x/2+4) := by
    intro n hn
    obtain ⟨hi,hp,hr⟩ := mem_filter.mp hn
    by_cases h : x/2+4<n
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,hp,hr,h⟩)
    · exact mem_union_right _ (mem_Ioc.mpr ⟨(mem_Ioc.mp hi).1,by omega⟩)
  simpa [Nat.card_Ioc] using (card_le_card hs).trans (card_union_le _ _)

private theorem chen_core_lower :
    ∀ᶠ x : ℕ in Filter.atTop,
      (1-Taske724d7d203de1af512de02c5_slack)*Taske724d7d203de1af512de02c5_a1*
        ((x:ℝ)/2)*Taske724d7d203de1af512de02c5_V (Taske724d7d203de1af512de02c5_z x)/Real.log x ≤
        ((coreRough x).card:ℝ) := by
  let a := Taske724d7d203de1af512de02c5_a1
  let s := Taske724d7d203de1af512de02c5_slack
  have hs : 0<s := by norm_num [s,Taske724d7d203de1af512de02c5_slack]
  have hsl : s<1 := by norm_num [s,Taske724d7d203de1af512de02c5_slack]
  have ha : 0<a := by
    unfold a Taske724d7d203de1af512de02c5_a1 Taske724d7d203de1af512de02c5_slack
    apply div_pos (mul_pos (by positivity) (Real.log_pos (by norm_num))) (by norm_num)
  let e := s*a/2
  have he : 0<e := by dsimp only [e]; positivity
  have hea : e<a := by dsimp only [e]; nlinarith only [mul_lt_mul_of_pos_right hsl ha,ha]
  obtain ⟨C,hC,h⟩ := chen_forward_rough_eighth_count e he hea
  obtain ⟨κ,hκ,hV⟩ := Taske724d7d203de1af512de02c5_chen_V_bounds
  let c := (1-s)*8*κ
  have hc : 0<c := by dsimp only [c]; positivity
  have hl := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop
    (max 1 (2*(2*C+4)/(e*c)))
  filter_upwards [h,hV,hl,Taske724d7d203de1af512de02c5_conv_bv_aux_logpow 1 4 zero_lt_one,
    Filter.eventually_ge_atTop (8:ℕ)] with x h hV hl hpow hx
  let L := Real.log (x:ℝ)
  let V := Taske724d7d203de1af512de02c5_V (Taske724d7d203de1af512de02c5_z x)
  change max 1 _ ≤ L at hl
  have hL1 : 1≤L := (le_max_left _ _).trans hl
  have hL : 0<L := zero_lt_one.trans_le hL1
  have hx0 : (0:ℝ)<x := by exact_mod_cast (by omega : 0<x)
  have hv : c/L≤V := hV.1
  have hgate := (div_le_iff₀ (mul_pos he hc)).mp ((le_max_right _ _).trans hl)
  have hgate2 : 2*(2*C+4) ≤ e*c*L^2 := by
    nlinarith only [hgate,mul_le_mul_of_nonneg_left (show L≤L^2 by nlinarith only [mul_nonneg hL.le (sub_nonneg.mpr hL1)]) (mul_pos he hc).le]
  have herr : (2*C+4)*(x:ℝ)/L^3 ≤ e*((x:ℝ)/2)*V := by
    calc _ ≤ e*((x:ℝ)/2)*(c/L) := by
           field_simp [hL.ne']; convert hgate2 using 1; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hv (by positivity)
  have hplus : Real.log (x:ℝ) ≤ Real.log ((x+2:ℕ):ℝ) :=
    Real.log_le_log hx0 (by exact_mod_cast (show x≤x+2 by omega))
  have htail : C*((x+2:ℕ):ℝ)*(Real.log ((x+2:ℕ):ℝ))^(-(3:ℝ)) ≤ 2*C*x/L^3 := by
    have h' := Real.rpow_le_rpow_of_nonpos hL hplus (by norm_num : -(3:ℝ)≤0)
    have hc' : C*((x+2:ℕ):ℝ) ≤ 2*C*x := by
      have hx' : ((x+2:ℕ):ℝ) ≤ 2*x := by exact_mod_cast (show x+2≤2*x by omega)
      linarith only [mul_le_mul_of_nonneg_left hx' hC.le]
    calc _ ≤ (2*C*x)*L^(-(3:ℝ)) := mul_le_mul hc' h' (Real.rpow_nonneg (hL.le.trans hplus) _) (by positivity)
         _ = _ := by rw [Real.rpow_neg hL.le]; norm_num [div_eq_mul_inv]
  have hLpow : L^4≤(x:ℝ) := by simpa [L] using hpow
  have hsmall : 4*L ≤ 4*(x:ℝ)/L^3 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith only [hLpow]
  have hcard : ((forwardRough x).card:ℝ) ≤ (coreRough x).card+4 := by exact_mod_cast rough_le_core x
  have hd := mul_le_mul_of_nonneg_right hcard hL.le
  change (a-e)*((x:ℝ)/2)*V - _ ≤ ((forwardRough x).card:ℝ)*L at h
  apply (div_le_iff₀ hL).mpr
  change (1-s)*a*((x:ℝ)/2)*V ≤ ((coreRough x).card:ℝ)*L
  have heall := (add_le_add htail hsmall).trans
    ((le_of_eq (by ring : 2*C*x/L^3+4*x/L^3=(2*C+4)*x/L^3)).trans herr)
  calc (1-s)*a*((x:ℝ)/2)*V = (a-e)*((x:ℝ)/2)*V-e*((x:ℝ)/2)*V := by dsimp only [e]; ring
       _ ≤ (a-e)*((x:ℝ)/2)*V-(C*((x+2:ℕ):ℝ)*(Real.log ((x+2:ℕ):ℝ))^(-(3:ℝ))+4*L) := sub_le_sub_left heall _
       _ ≤ _ := by linarith only [h,hd]
open Filter

-- The following scalar inequalities are from the verified Chen switching module.
private theorem core_triple_bound
    (s cB3 cC κ L X2 Vz Vw T3 R3 : ℝ)
    (hs1 : 0 < 1 - s) (hs2 : 0 < 1 - 2 * s) (hs3 : 0 ≤ 1 + s) (hb3 : 0 ≤ cB3)
    (hC0 : 0 ≤ cC) (hL : 0 < L) (hX2 : 0 ≤ X2) (_hVz0 : 0 ≤ Vz) (hVw0 : 0 ≤ Vw)
    (hT1 : R3 ≤ (1 + s) * cC * X2 / L) (hT2 : T3 ≤ (1 + s) * cB3 * Vw * R3)
    (hVx1 : (1 - s) * 8 * κ / L ≤ Vz) (hVx2 : Vw ≤ (1 + s) * κ * 3 / ((1 - 2 * s) * L)) :
    T3 ≤ (1 + s) ^ 3 * cB3 * cC * 3 / (8 * (1 - s) * (1 - 2 * s)) * (X2 * Vz / L) := by
  have e1 : T3 ≤ (1 + s) * cB3 * Vw * ((1 + s) * cC * X2 / L) := by
    calc T3 ≤ (1 + s) * cB3 * Vw * R3 := hT2
      _ ≤ (1 + s) * cB3 * Vw * ((1 + s) * cC * X2 / L) :=
        mul_le_mul_of_nonneg_left hT1 (mul_nonneg (mul_nonneg hs3 hb3) hVw0)
  have e2 : (1 + s) * cB3 * Vw * ((1 + s) * cC * X2 / L) ≤
      (1 + s) * cB3 * ((1 + s) * κ * 3 / ((1 - 2 * s) * L)) *
        ((1 + s) * cC * X2 / L) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVx2 (mul_nonneg hs3 hb3))
      (by positivity)
  have hVz' : 8 * (1 - s) * κ * X2 ≤ X2 * Vz * L := by
    have h := mul_le_mul_of_nonneg_left hVx1 (mul_nonneg hX2 hL.le)
    calc 8 * (1 - s) * κ * X2 = X2 * L * ((1 - s) * 8 * κ / L) := by field_simp
      _ ≤ X2 * L * Vz := h
      _ = X2 * Vz * L := by ring
  have hkey : κ * X2 / L ^ 2 ≤ X2 * Vz / (8 * (1 - s) * L) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h := mul_le_mul_of_nonneg_right hVz' hL.le
    linarith
  have e3 : (1 + s) * cB3 * ((1 + s) * κ * 3 / ((1 - 2 * s) * L)) *
        ((1 + s) * cC * X2 / L) ≤
      (1 + s) ^ 3 * cB3 * cC * 3 / (8 * (1 - s) * (1 - 2 * s)) * (X2 * Vz / L) := by
    have hQ : 0 ≤ (1 + s) ^ 3 * cB3 * cC * 3 / (1 - 2 * s) := by positivity
    calc (1 + s) * cB3 * ((1 + s) * κ * 3 / ((1 - 2 * s) * L)) *
          ((1 + s) * cC * X2 / L)
        = ((1 + s) ^ 3 * cB3 * cC * 3 / (1 - 2 * s)) * (κ * X2 / L ^ 2) := by field_simp
      _ ≤ ((1 + s) ^ 3 * cB3 * cC * 3 / (1 - 2 * s)) *
          (X2 * Vz / (8 * (1 - s) * L)) := mul_le_mul_of_nonneg_left hkey hQ
      _ = (1 + s) ^ 3 * cB3 * cC * 3 / (8 * (1 - s) * (1 - 2 * s)) * (X2 * Vz / L) := by
          field_simp
  exact e1.trans (e2.trans e3)

private theorem core_bracket
    (s cA1 cA2 cB3 cC : ℝ)
    (hs0 : 0 ≤ s) (hs1 : 0 < 1 - s) (hs1le : 1 - s ≤ 1) (hs2 : 0 < 1 - 2 * s)
    (hs3 : 0 ≤ 1 + s) (ha2 : 0 ≤ cA2) (hb3 : 0 ≤ cB3) (hC0 : 0 ≤ cC)
    (hC1 : cC ≤ 3631 / 10000)
    (hNum : 8 * (1 - s) ^ 3 * cA1 - 4 * (1 + s) ^ 2 * cA2 -
      (3 / 2) * (1 + s) ^ 3 * cB3 * (3631 / 10000) / (1 - 2 * s) ≥ 1 / 100) :
    8 * (1 - s) ^ 2 * ((1 - s) * cA1 - (1 + s) * cA2 / 2 -
      ((1 + s) ^ 3 * cB3 * cC * 3 / (8 * (1 - s) * (1 - 2 * s))) / 2) ≥ 1 / 100 := by
  set K3 := (1 + s) ^ 3 * cB3 * cC * 3 / (8 * (1 - s) * (1 - 2 * s))
  have hK : 4 * (1 - s) ^ 2 * K3 =
      (3 / 2) * (1 - s) * (1 + s) ^ 3 * cB3 * cC / (1 - 2 * s) := by
    dsimp [K3]; field_simp; ring
  have hC' : (3 / 2) * (1 - s) * (1 + s) ^ 3 * cB3 * cC / (1 - 2 * s) ≤
      (3 / 2) * (1 + s) ^ 3 * cB3 * (3631 / 10000) / (1 - 2 * s) := by
    have h1 : (1 - s) * cC ≤ 3631 / 10000 := by
      calc (1 - s) * cC ≤ 1 * cC := mul_le_mul_of_nonneg_right hs1le hC0
        _ ≤ 3631 / 10000 := by linarith
    have h2 : 0 ≤ (3 / 2) * (1 + s) ^ 3 * cB3 / (1 - 2 * s) := by positivity
    calc (3 / 2) * (1 - s) * (1 + s) ^ 3 * cB3 * cC / (1 - 2 * s)
        = ((1 - s) * cC) * ((3 / 2) * (1 + s) ^ 3 * cB3 / (1 - 2 * s)) := by ring
      _ ≤ (3631 / 10000) * ((3 / 2) * (1 + s) ^ 3 * cB3 / (1 - 2 * s)) :=
        mul_le_mul_of_nonneg_right h1 h2
      _ = (3 / 2) * (1 + s) ^ 3 * cB3 * (3631 / 10000) / (1 - 2 * s) := by ring
  have ha2' : 4 * (1 - s) ^ 2 * (1 + s) * cA2 ≤ 4 * (1 + s) ^ 2 * cA2 := by
    have hsq : (1 - s) ^ 2 ≤ 1 := by nlinarith [hs1, hs1le]
    have h1 : (1 - s) ^ 2 * (1 + s) ≤ 1 * (1 + s) :=
      mul_le_mul_of_nonneg_right hsq hs3
    have h2 : 1 * (1 + s) ≤ (1 + s) ^ 2 := by nlinarith [hs0]
    calc 4 * (1 - s) ^ 2 * (1 + s) * cA2 = 4 * ((1 - s) ^ 2 * (1 + s)) * cA2 := by ring
      _ ≤ 4 * (1 * (1 + s)) * cA2 := by gcongr
      _ ≤ 4 * (1 + s) ^ 2 * cA2 := by
        have h3 := mul_le_mul_of_nonneg_left h2 ha2
        linarith
  have hBr' : 8 * (1 - s) ^ 2 * ((1 - s) * cA1 - (1 + s) * cA2 / 2 - K3 / 2) =
      8 * (1 - s) ^ 3 * cA1 - 4 * (1 - s) ^ 2 * (1 + s) * cA2 -
        4 * (1 - s) ^ 2 * K3 := by ring
  linarith [hNum, hBr', hK, hC', ha2']

private theorem core_combine
    (s cA1 cA2 cB3 cC κ L X2 Vz P S T3 G : ℝ)
    (hκ : 0 < κ) (hL : 0 < L) (hX2 : 0 ≤ X2) (hVz0 : 0 ≤ Vz)
    (hs1 : 0 < 1 - s) (hs1le : 1 - s ≤ 1)
    (hA1 : (1 - s) * cA1 * X2 * Vz / L ≤ P) (hA2 : S ≤ (1 + s) * cA2 * X2 * Vz / L)
    (hT3 : T3 ≤ (1 + s) ^ 3 * cB3 * cC * 3 / (8 * (1 - s) * (1 - 2 * s)) * (X2 * Vz / L))
    (hW : G ≥ P - (1 / 2) * S - (1 / 2) * T3 - 2 * (2 * X2) ^ (7 / 8 : ℝ))
    (hBr : 8 * (1 - s) ^ 2 * ((1 - s) * cA1 - (1 + s) * cA2 / 2 -
      ((1 + s) ^ 3 * cB3 * cC * 3 / (8 * (1 - s) * (1 - 2 * s))) / 2) ≥ 1 / 100)
    (hVx1 : (1 - s) * 8 * κ / L ≤ Vz)
    (hE : 2 * (2 * X2) ^ (7 / 8 : ℝ) * L ^ 2 ≤ κ * (2 * X2) / 400) :
    κ / 400 * (2 * X2) ≤ G * L ^ 2 := by
  set M := X2 * Vz / L
  set K3 := (1 + s) ^ 3 * cB3 * cC * 3 / (8 * (1 - s) * (1 - 2 * s))
  set Br := (1 - s) * cA1 - (1 + s) * cA2 / 2 - K3 / 2
  have hM0 : 0 ≤ M := div_nonneg (mul_nonneg hX2 hVz0) hL.le
  have hBrM : M / (800 * (1 - s) ^ 2) ≤ Br * M := by
    have h := mul_le_mul_of_nonneg_right hBr hM0
    have hpos : 0 < 800 * (1 - s) ^ 2 := by positivity
    rw [div_le_iff₀ hpos]
    nlinarith [h]
  have hMlow : M ≥ X2 * (8 * (1 - s) * κ) / L ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hVx1 (div_nonneg hX2 hL.le)
    calc M = X2 * Vz / L := rfl
      _ = X2 / L * Vz := by ring
      _ ≥ X2 / L * ((1 - s) * 8 * κ / L) := h
      _ = X2 * (8 * (1 - s) * κ) / L ^ 2 := by ring
  have hC2 : Br * M ≥ κ * (2 * X2) / (200 * L ^ 2) := by
    calc Br * M ≥ M / (800 * (1 - s) ^ 2) := hBrM
      _ ≥ X2 * (8 * (1 - s) * κ) / L ^ 2 / (800 * (1 - s) ^ 2) :=
        div_le_div_of_nonneg_right hMlow (by positivity)
      _ = κ * (2 * X2) / (200 * (1 - s) * L ^ 2) := by field_simp; ring
      _ ≥ κ * (2 * X2) / (200 * L ^ 2) := by
        rw [ge_iff_le, div_le_div_iff₀ (by positivity) (by positivity)]
        have hA : 0 ≤ κ * (2 * X2) * (200 * L ^ 2) := by positivity
        have hB : (1 - s) * (κ * (2 * X2) * (200 * L ^ 2)) ≤
            1 * (κ * (2 * X2) * (200 * L ^ 2)) :=
          mul_le_mul_of_nonneg_right hs1le hA
        linarith [hB]
  have hG : G ≥ Br * M - 2 * (2 * X2) ^ (7 / 8 : ℝ) := by
    have hM1 : (1 - s) * cA1 * X2 * Vz / L = (1 - s) * cA1 * M := by dsimp [M]; ring
    have hM2 : (1 + s) * cA2 * X2 * Vz / L = (1 + s) * cA2 * M := by dsimp [M]; ring
    have h1 : P ≥ (1 - s) * cA1 * M := by linarith [hA1, hM1]
    have h2 : S ≤ (1 + s) * cA2 * M := by linarith [hA2, hM2]
    have h3 : T3 ≤ K3 * M := hT3
    have h4 : Br * M = (1 - s) * cA1 * M - (1 + s) * cA2 * M / 2 - K3 * M / 2 := by
      dsimp [Br]; ring
    linarith [hW, h1, h2, h3, h4]
  have hGfinal : G ≥ κ * (2 * X2) / (200 * L ^ 2) - 2 * (2 * X2) ^ (7 / 8 : ℝ) := by
    linarith [hG, hC2]
  calc κ / 400 * (2 * X2) = κ * (2 * X2) / 200 - κ * (2 * X2) / 400 := by ring
    _ ≤ κ * (2 * X2) / 200 - 2 * (2 * X2) ^ (7 / 8 : ℝ) * L ^ 2 := by linarith [hE]
    _ = (κ * (2 * X2) / (200 * L ^ 2) - 2 * (2 * X2) ^ (7 / 8 : ℝ)) * L ^ 2 := by
      field_simp
    _ ≤ G * L ^ 2 := mul_le_mul_of_nonneg_right hGfinal (by positivity)


-- The scalar comparison is the one in the verified reverse Chen proof.
-- All three inputs below count the forward prime n - 2.
private theorem core_count : ∃ c : ℝ, 0<c ∧ ∀ᶠ x : ℕ in Filter.atTop,
    c*x ≤ ((coreGood x).card:ℝ)*(Real.log (x:ℝ))^2 := by
  let s := Taske724d7d203de1af512de02c5_slack
  let b := Taske724d7d203de1af512de02c5_b3
  have hs0 : 0 ≤ s := by norm_num [s,Taske724d7d203de1af512de02c5_slack]
  have hs1 : 0<1-s := by norm_num [s,Taske724d7d203de1af512de02c5_slack]
  have hs1le : 1-s≤1 := by linarith only [hs0]
  have hs2 : 0<1-2*s := by norm_num [s,Taske724d7d203de1af512de02c5_slack]
  have hs3 : 0≤1+s := by linarith only [hs0]
  have hb : 0<b := by dsimp only [b,Taske724d7d203de1af512de02c5_b3]; positivity
  have hb3 := hb.le
  have ha2 : 0≤Taske724d7d203de1af512de02c5_a2 := by
    unfold Taske724d7d203de1af512de02c5_a2 Taske724d7d203de1af512de02c5_slack
    exact div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))) (by norm_num)
  have htriple := chen_forward_triple_upper (s*b) (mul_pos (by norm_num [s,Taske724d7d203de1af512de02c5_slack]) hb)
  have heq : Taske724d7d203de1af512de02c5_b3+s*b=(1+s)*b := by dsimp only [b]; ring
  simp only [heq] at htriple
  have hmedium : ∀ᶠ x : ℕ in Filter.atTop,
      (∑ p ∈ mediumPrimes x, ((coreShifted x p).card:ℝ)) ≤
        (1+s)*Taske724d7d203de1af512de02c5_a2*((x:ℝ)/2)*
          Taske724d7d203de1af512de02c5_V (Taske724d7d203de1af512de02c5_z x)/Real.log (x:ℝ) := by
    filter_upwards [chen_forward_medium_count,Filter.eventually_ge_atTop (8:ℕ)] with x h hx
    exact le_trans (sum_le_sum fun p _ => by exact_mod_cast coreShifted_le_medium x p hx) h
  obtain ⟨κ, hκ, hV⟩ := Taske724d7d203de1af512de02c5_chen_V_bounds
  have hC0 : 0 ≤ Taske724d7d203de1af512de02c5_C :=
    Taske724d7d203de1af512de02c5_chen_numeric.1
  have hC1 : Taske724d7d203de1af512de02c5_C ≤ 3631 / 10000 :=
    Taske724d7d203de1af512de02c5_chen_numeric.2.1
  have hNum := Taske724d7d203de1af512de02c5_chen_numeric.2.2

  have hErr : ∀ᶠ x : ℕ in atTop,
      2 * (x : ℝ) ^ (7 / 8 : ℝ) * (Real.log (x : ℝ)) ^ 2 ≤ κ * (x : ℝ) / 400 := by
    have h1 : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ (2 : ℝ) ≤ x ^ (1 / 16 : ℝ) :=
      OAI.LargePrimeGaps.eventually_log_rpow_le_rpow 2 (by norm_num)
    have h2 : ∀ᶠ x : ℝ in atTop, 800 * x ^ (1 / 16 : ℝ) ≤ κ * x ^ (1 / 8 : ℝ) := by
      have h3 : ∀ᶠ x : ℝ in atTop, 800 / κ ≤ x ^ (1 / 16 : ℝ) :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).eventually_ge_atTop
          (800 / κ)
      filter_upwards [h3, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
      have h16 : 0 < x ^ (1 / 16 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
      have h4 : 800 ≤ κ * x ^ (1 / 16 : ℝ) := by
        have := (div_le_iff₀ hκ).mp hx
        linarith
      have h5 : x ^ (1 / 16 : ℝ) * x ^ (1 / 16 : ℝ) = x ^ (1 / 8 : ℝ) := by
        rw [← Real.rpow_add (by linarith : (0 : ℝ) < x)]
        norm_num
      calc 800 * x ^ (1 / 16 : ℝ) ≤ κ * x ^ (1 / 16 : ℝ) * x ^ (1 / 16 : ℝ) :=
          mul_le_mul_of_nonneg_right h4 h16.le
        _ = κ * x ^ (1 / 8 : ℝ) := by rw [mul_assoc, h5]
    have h5 : ∀ᶠ x : ℝ in atTop,
        800 * (Real.log x) ^ 2 ≤ κ * x ^ (1 / 8 : ℝ) := by
      filter_upwards [h1, h2] with x hx1 hx2
      have hx1' : (Real.log x) ^ 2 ≤ x ^ (1 / 16 : ℝ) := by
        rwa [Real.rpow_two] at hx1
      calc 800 * (Real.log x) ^ 2 ≤ 800 * x ^ (1 / 16 : ℝ) := by gcongr
        _ ≤ κ * x ^ (1 / 8 : ℝ) := hx2
    have h6 : ∀ᶠ x : ℝ in atTop,
        800 * x ^ (7 / 8 : ℝ) * (Real.log x) ^ 2 ≤ κ * x := by
      filter_upwards [h5, Filter.eventually_ge_atTop (1 : ℝ)] with x hx5 hx0
      have h8 : x ^ (7 / 8 : ℝ) * x ^ (1 / 8 : ℝ) = x := by
        rw [← Real.rpow_add (by linarith : (0 : ℝ) < x)]
        norm_num
      calc 800 * x ^ (7 / 8 : ℝ) * (Real.log x) ^ 2
          = x ^ (7 / 8 : ℝ) * (800 * (Real.log x) ^ 2) := by ring
        _ ≤ x ^ (7 / 8 : ℝ) * (κ * x ^ (1 / 8 : ℝ)) :=
          mul_le_mul_of_nonneg_left hx5 (Real.rpow_nonneg (by linarith) _)
        _ = κ * (x ^ (7 / 8 : ℝ) * x ^ (1 / 8 : ℝ)) := by ring
        _ = κ * x := by rw [h8]
    have h7 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h6
    filter_upwards [h7] with x hx
    linarith
  have hGood : ∀ᶠ x : ℕ in atTop,
      κ / 400 * (x : ℝ) ≤ ((coreGood x).card : ℝ) *
        (Real.log (x : ℝ)) ^ 2 := by
    filter_upwards [hV, chen_core_lower,
      hmedium,
      Taske724d7d203de1af512de02c5_chen_triple_size,
      htriple,
      chen_forward_weight_sum, hErr,
      Filter.eventually_ge_atTop (3 : ℕ)] with x hVx hA1 hA2 hT1 hT2 hW hE hx3
    have hL : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
    have hxr : (x : ℝ) = 2 * ((x : ℝ) / 2) := by ring
    have hW' : ((coreGood x).card : ℝ) ≥
        ((coreRough x).card : ℝ) -
      (1 / 2) * (∑ p ∈ (Finset.Icc (Taske724d7d203de1af512de02c5_z x)
        (Taske724d7d203de1af512de02c5_root x)).filter Nat.Prime,
        ((coreShifted x p).card : ℝ)) -
      (1 / 2) * ((forwardTriple x).card : ℝ) -
      2 * (2 * ((x : ℝ) / 2)) ^ (7 / 8 : ℝ) := by
      rw [← hxr]; exact hW
    have hE' : 2 * (2 * ((x : ℝ) / 2)) ^ (7 / 8 : ℝ) * (Real.log (x : ℝ)) ^ 2 ≤
        κ * (2 * ((x : ℝ) / 2)) / 400 := by
      rw [← hxr]; exact hE
    have hT3 := core_triple_bound
      Taske724d7d203de1af512de02c5_slack Taske724d7d203de1af512de02c5_b3
      Taske724d7d203de1af512de02c5_C κ (Real.log (x : ℝ)) ((x : ℝ) / 2)
      (Taske724d7d203de1af512de02c5_V (Taske724d7d203de1af512de02c5_z x))
      (Taske724d7d203de1af512de02c5_V (Taske724d7d203de1af512de02c5_w x))
      ((forwardTriple x).card : ℝ)
      ((Taske724d7d203de1af512de02c5_tripleRaw x).card : ℝ)
      hs1 hs2 hs3 hb3 hC0 hL (by positivity)
      ((Taske724d7d203de1af512de02c5_chen_V_bounds_aux_V_pos _).le)
      ((Taske724d7d203de1af512de02c5_chen_V_bounds_aux_V_pos _).le) hT1 hT2 hVx.1 hVx.2
    have hBr := core_bracket
      Taske724d7d203de1af512de02c5_slack Taske724d7d203de1af512de02c5_a1
      Taske724d7d203de1af512de02c5_a2 Taske724d7d203de1af512de02c5_b3
      Taske724d7d203de1af512de02c5_C hs0 hs1 hs1le hs2 hs3 ha2 hb3 hC0 hC1 hNum
    have hfin := core_combine
      Taske724d7d203de1af512de02c5_slack Taske724d7d203de1af512de02c5_a1
      Taske724d7d203de1af512de02c5_a2 Taske724d7d203de1af512de02c5_b3
      Taske724d7d203de1af512de02c5_C κ (Real.log (x : ℝ)) ((x : ℝ) / 2)
      (Taske724d7d203de1af512de02c5_V (Taske724d7d203de1af512de02c5_z x))
      ((coreRough x).card : ℝ)
      (∑ p ∈ (Finset.Icc (Taske724d7d203de1af512de02c5_z x)
        (Taske724d7d203de1af512de02c5_root x)).filter Nat.Prime,
        ((coreShifted x p).card : ℝ))
      ((forwardTriple x).card : ℝ)
      ((coreGood x).card : ℝ)
      hκ hL (by positivity) ((Taske724d7d203de1af512de02c5_chen_V_bounds_aux_V_pos _).le)
      hs1 hs1le hA1 hA2 hT3 hW' hBr hVx.1 hE'
    calc κ / 400 * (x : ℝ) = κ / 400 * (2 * ((x : ℝ) / 2)) := by ring
      _ ≤ ((coreGood x).card : ℝ) *
          (Real.log (x : ℝ)) ^ 2 := hfin
  exact ⟨κ/400,by positivity,hGood⟩

-- These are the genuine Chen primes in the target's residue class, with both
-- factors of a semiprime shift at least the eighth-root cutoff.
noncomputable def roughChenPrimes (x : ℕ) : Finset ℕ := by
  classical
  exact (Ioc (x/2) x).filter (fun p => Nat.mod p 6=5 ∧ chen p ∧
    ∀ r ∈ (p+2).primeFactors, Taske724d7d203de1af512de02c5_z x ≤ r)

private theorem mem_roughChenPrimes {x p : ℕ} : p∈roughChenPrimes x ↔
    p∈Ioc (x/2) x ∧ Nat.mod p 6=5 ∧ chen p ∧
      ∀ r ∈ (p+2).primeFactors, Taske724d7d203de1af512de02c5_z x ≤ r := by
  simp only [roughChenPrimes,mem_filter]

private theorem coreGood_to_prime {x n : ℕ} (hz : 4≤Taske724d7d203de1af512de02c5_z x) (hx : 20≤x) (hn : n∈coreGood x) : n-2∈roughChenPrimes x := by
  classical
  obtain ⟨hr,hs⟩ := mem_filter.mp hn
  obtain ⟨hi,hp,hrough,hl⟩ := mem_filter.mp hr
  obtain ⟨_,hu⟩ := mem_Ioc.mp hi
  have he : n-2+2=n := by omega
  have hnd (a : ℕ) (ha : Nat.Prime a) (ha3 : a≤3) : ¬a ∣ n := by
    intro hd
    have := hrough a (Nat.mem_primeFactors.mpr ⟨ha,hd,by omega⟩)
    omega
  have hnd2 := hnd 2 Nat.prime_two (by decide)
  have hnd3 := hnd 3 Nat.prime_three (by decide)
  have hpd : ¬ 3∣n-2 := fun hd => (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd |> fun heq => by omega
  have hmod : Nat.mod (n-2) 6=5 := by
    change (Nat.mod (n-2) 6)=5
    let k := (n-2)/6
    let r := (Nat.mod (n-2) 6)
    have hform : r+6*k=n-2 := Nat.mod_add_div _ _
    have hlt : r<6 := Nat.mod_lt _ (by decide)
    by_contra hn5
    have hc : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 := by change r≠5 at hn5; omega
    rcases hc with h|h|h|h|h
    · exact hnd2 ⟨3*k+1,by omega⟩
    · exact hnd3 ⟨2*k+1,by omega⟩
    · exact hnd2 ⟨3*k+2,by omega⟩
    · exact hpd ⟨2*k+1,by omega⟩
    · exact hnd2 ⟨3*k+3,by omega⟩
  change n-2 ∈ roughChenPrimes x
  apply mem_roughChenPrimes.mpr
  refine ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,hmod,⟨hp,?_⟩,by simpa only [he] using hrough⟩
  rw [he]
  rcases hs with hp' | ⟨a,b,ha,hb,_,rfl⟩
  · simp [Nat.primeFactorsList_prime hp']
  · have hh := (Nat.perm_primeFactorsList_mul ha.ne_zero hb.ne_zero).length_eq
    simpa [Nat.primeFactorsList_prime ha,Nat.primeFactorsList_prime hb] using hh.le

theorem chen_forward_dyadic_count : ∃ c : ℝ, 0<c ∧ ∀ᶠ x : ℕ in Filter.atTop,
    c*x ≤ ((roughChenPrimes x).card:ℝ)*
      (Real.log (x:ℝ))^2 := by
  classical
  obtain ⟨c,hc,h⟩ := core_count
  have hzinf : Filter.Tendsto Taske724d7d203de1af512de02c5_z Filter.atTop Filter.atTop :=
    tendsto_nat_ceil_atTop.comp ((tendsto_rpow_atTop (by norm_num : 0<(1/8:ℝ))).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  refine ⟨c,hc,?_⟩
  filter_upwards [h,hzinf.eventually_ge_atTop 4,Filter.eventually_ge_atTop (20:ℕ)] with x h hz hx
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun n => n-2)
  · exact fun _ hn => coreGood_to_prime hz hx hn
  · intro a ha b hb he
    have ha' := (mem_filter.mp (mem_filter.mp ha).1).2.2.2
    have hb' := (mem_filter.mp (mem_filter.mp hb).1).2.2.2
    dsimp at he; omega

-- Each rough Chen prime used in the count carries an absolute Selberg weight.
-- This avoids losing two logarithms in each Fourier factor.
private theorem dyadic_selberg_weight {x p : ℕ} (hx : 2≤x) (hp : chen p) (hpx : p≤x)
    (hr : ∀ a ∈ (p+2).primeFactors, Taske724d7d203de1af512de02c5_z x ≤ a) :
    (1/256:ℝ) ≤ selbergChen (x+2) p := by
  let z := Taske724d7d203de1af512de02c5_z x
  have hx0 : (0:ℝ)<x := by exact_mod_cast (by omega : 0<x)
  have hmp : (0:ℝ)<((p+2:ℕ):ℝ) := by positivity
  have hroot := Real.log_le_log (Real.rpow_pos_of_pos hx0 (1/8:ℝ))
    (show (x:ℝ)^(1/8:ℝ)≤(z:ℝ) from Nat.le_ceil _)
  rw [Real.log_rpow hx0] at hroot
  have hcut : (0:ℝ)<z := (Real.rpow_pos_of_pos hx0 (1/8:ℝ)).trans_le (Nat.le_ceil _)
  have hcap : ((p+2:ℕ):ℝ)≤(x:ℝ)^2 := by
    exact_mod_cast (show p+2≤x^2 by nlinarith only [hpx,Nat.mul_le_mul_right x hx,hx])
  have hlog := Real.log_le_log hmp hcap
  rw [Real.log_pow] at hlog
  change Real.log ((p+2:ℕ):ℝ) ≤ (2:ℝ)*Real.log (x:ℝ) at hlog
  have hnon : 0≤Real.log ((p+2:ℕ):ℝ) := Real.log_natCast_nonneg _
  have hcomp := pow_le_pow_left₀ hnon
    (show Real.log ((p+2:ℕ):ℝ)≤16*Real.log (z:ℝ) by linarith only [hlog,hroot]) 2
  have h := chen_selberg_rough_floor (z:=z) hp (Nat.add_le_add_right hpx 2)
    (by exact_mod_cast hcut) hr
  apply le_of_mul_le_mul_right (a:=(Real.log ((p+2:ℕ):ℝ))^2) _
    (sq_pos_of_pos (Real.log_pos (by exact_mod_cast (show 1<p+2 by omega))))
  linarith only [h,hcomp]

theorem chen_dyadic_sixth_harmonics : ∃ c : ℝ, 0<c ∧ ∀ᶠ U : ℕ in Filter.atTop,
    ∀ (J n : ℕ) [NeZero J], 6∣J → U<J → Nat.mod n 6=4 →
      let band := (∑ b : ZMod 6, ZMod.stdAddChar (b*(n:ZMod 6)) *
        ZMod.dft (selbergCycle J U (U+2)) ((J/6*b.val:ℕ):ZMod J)^2)/(J:ℂ)
      c*(U:ℝ)^2 ≤ (J:ℝ)*band.re*(Real.log (U:ℝ))^4 := by
  classical
  obtain ⟨c,hc,h⟩ := chen_forward_dyadic_count
  refine ⟨6*(c/256)^2,by positivity,?_⟩
  filter_upwards [h,Filter.eventually_ge_atTop (3:ℕ)] with U hcnt hx
  intro J n inst h6 hU hn band
  let T := roughChenPrimes U
  let f (k : ZMod J) := if k.val≤U then selbergChen (U+2) k.val else 0
  let w (k : ZMod J) := if (k.val:ZMod 6)=5 then f k else 0
  have hnon (k : ZMod J) : 0≤w k := by
    dsimp only [w,f]; split
    · split <;> simp [(selbergChen_bounds _ _).1]
    · rfl
  have hi : Set.InjOn (fun p : ℕ => (p:ZMod J)) (T : Set ℕ) := by
    intro a ha b hb he
    have ha' := (mem_Ioc.mp (mem_roughChenPrimes.mp ha).1).2
    have hb' := (mem_Ioc.mp (mem_roughChenPrimes.mp hb).1).2
    simpa only [ZMod.val_natCast_of_lt (ha'.trans_lt hU),ZMod.val_natCast_of_lt (hb'.trans_lt hU)]
      using congrArg ZMod.val he
  have hpt (p : ℕ) (hp : p∈T) : (1/256:ℝ)≤w (p:ZMod J) := by
    obtain ⟨hi,hmod,hch,hr⟩ := mem_roughChenPrimes.mp hp
    have hu := (mem_Ioc.mp hi).2
    have he : (p:ZMod 6)=5 := by apply ZMod.val_injective 6; rw [ZMod.val_natCast]; exact hmod
    simpa only [w,f,ZMod.val_natCast_of_lt (hu.trans_lt hU),ite_eq_left he,ite_eq_left hu]
      using dyadic_selberg_weight (by omega : 2≤U) hch hu hr
  have hs := sum_le_sum hpt
  rw [←sum_image (f:=w) hi] at hs
  have htotal := hs.trans (sum_le_univ_sum_of_nonneg hnon)
  simp only [sum_const,nsmul_eq_mul] at htotal
  change (T.card:ℝ)*(1/256)≤residueMass f (5:ZMod 6) at htotal
  change c*U≤(T.card:ℝ)*(Real.log (U:ℝ))^2 at hcnt
  have hmain := chen_rational_main h6 U (U+2) n (5:ZMod 6)
  change (6:ℝ)*residueMass f 5*residueMass f ((n:ZMod 6)-5) ≤ (J:ℝ)*band.re at hmain
  have hn' : (n:ZMod 6)=4 := by apply ZMod.val_injective 6; rw [ZMod.val_natCast]; exact hn
  rw [hn',show (4:ZMod 6)-5=5 by decide] at hmain
  have hmass : (c/256)*(U:ℝ) ≤ residueMass f (5:ZMod 6)*(Real.log (U:ℝ))^2 := by
    linarith only [hcnt,mul_le_mul_of_nonneg_right htotal (sq_nonneg (Real.log (U:ℝ)))]
  have hsq := pow_le_pow_left₀ (by positivity : 0≤(c/256)*(U:ℝ)) hmass 2
  linarith only [hsq,mul_le_mul_of_nonneg_right hmain (show 0≤(Real.log (U:ℝ))^4 by positivity)]

private noncomputable def sixthTerm (J U n : ℕ) [NeZero J] : ℂ :=
  (∑ b : ZMod 6, ZMod.stdAddChar (b*(n:ZMod 6)) *
     ZMod.dft (selbergCycle J U (U+2)) ((J/6*b.val:ℕ):ZMod J)^2)/(J:ℂ)


private theorem sixthProjection {J : ℕ} [NeZero J] (h6 : 6∣J) (f : ZMod J → ℂ) (n : ℕ) :
    let idx := fun b : ZMod 6 => ((J/6*b.val:ℕ):ZMod J)
    freqPart (univ.image idx) (targetConvolution f f) (n:ZMod J) =
      (∑ b : ZMod 6,ZMod.stdAddChar (b*(n:ZMod 6))*ZMod.dft f (idx b)^2)/(J:ℂ) := by
  classical
  intro idx
  let d := J/6
  have hj : d*6=J := Nat.div_mul_cancel h6
  have hd : 0<d := by have := NeZero.pos J; omega
  have hlt (b : ZMod 6) : d*b.val<J := hj ▸ Nat.mul_lt_mul_of_pos_left b.val_lt hd
  have hinj : Set.InjOn idx ((univ : Finset (ZMod 6)) : Set (ZMod 6)) := by
    intro b _ c _ h
    have he := congrArg ZMod.val h
    change (((d*b.val:ℕ):ZMod J)).val = (((d*c.val:ℕ):ZMod J)).val at he
    rw [ZMod.val_natCast_of_lt (hlt b),ZMod.val_natCast_of_lt (hlt c)] at he
    exact ZMod.val_injective 6 (Nat.eq_of_mul_eq_mul_left hd he)
  have hchar (b : ZMod 6) : ZMod.stdAddChar (idx b*(n:ZMod J)) = ZMod.stdAddChar (b*(n:ZMod 6)) := by
    have h₁ : idx b*(n:ZMod J) = (((d:ℤ)*b.val*n:ℤ):ZMod J) := by
      change ((d*b.val:ℕ):ZMod J)*(n:ZMod J) = _
      push_cast
      ring
    have h₂ : b*(n:ZMod 6) = (((b.val:ℤ)*n:ℤ):ZMod 6) := by push_cast; rw [ZMod.natCast_zmod_val]
    rw [h₁,h₂,ZMod.stdAddChar_coe,ZMod.stdAddChar_coe]
    congr 1
    have he : (d:ℂ)*6=J := by exact_mod_cast hj
    have hj0 : (J:ℂ) ≠ 0 := NeZero.ne _
    push_cast
    field_simp [hj0]
    rw [←he]; ring
  let F := targetConvolution f f
  let A := univ.image idx
  have hsum : (∑ k : ZMod J, ZMod.stdAddChar (k*(n:ZMod J))*
        (if k∈A then ZMod.dft F k else 0)) =
      ∑ b : ZMod 6, ZMod.stdAddChar (b*(n:ZMod 6))*ZMod.dft f (idx b)^2 := by
    simp only [mul_ite,mul_zero,←sum_filter,filter_mem_eq_inter,univ_inter]
    dsimp only [A]
    rw [sum_image hinj]
    apply sum_congr rfl
    intro b _
    rw [hchar,target_dft,←sq]
  change freqPart A F (n:ZMod J) = _
  rw [freqPart,ZMod.invDFT_apply]
  simp only [smul_eq_mul,hsum]
  rw [div_eq_inv_mul]

private theorem sixthTerm_exact {J : ℕ} [NeZero J] (h6 : 6∣J) (U n : ℕ) :
    let f := selbergCycle J U (U+2)
    let idx := fun b : ZMod 6 => ((J/6*b.val:ℕ):ZMod J)
    freqPart (univ.image idx) (targetConvolution f f) (n:ZMod J) = sixthTerm J U n := by
  exact sixthProjection h6 (selbergCycle J U (U+2)) n

private theorem freqPart_union_sub {J : ℕ} [NeZero J] (A B : Finset (ZMod J)) (F : ZMod J → ℂ) :
    freqPart (A∪B) F - freqPart B F = freqPart (A \ B) F := by
  classical
  apply ZMod.dft.injective
  rw [map_sub]
  funext k
  simp only [freqPart,LinearEquiv.apply_symm_apply,Pi.sub_apply,mem_union]
  by_cases ha : k∈A <;> by_cases hb : k∈B <;> simp [ha,hb]

private theorem sixth_error_small (a : ℝ) (ha : 0<a) : ∀ᶠ U : ℕ in Filter.atTop,
    ∀ n≤U, ((2*n.sqrt*Nat.log 2 n:ℕ)+(96*((U:ℝ)+1))/(U:ℝ)^(1/16:ℝ))*
      (Real.log (U:ℝ))^4*(U:ℝ)^(1/64:ℝ) ≤ a*U := by
  let C := 2/Real.log 2+192
  have h2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0<C := by dsimp only [C]; positivity
  have hgate := ((tendsto_rpow_atTop (by norm_num : 0<(1/64:ℝ))).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (C/a)
  filter_upwards [hgate,Filter.eventually_ge_atTop (2:ℕ),
    Taske724d7d203de1af512de02c5_conv_bv_aux_logpow (1/32) 4 (by norm_num),
    Taske724d7d203de1af512de02c5_conv_bv_aux_logpow (1/8) 1 (by norm_num)] with U hg hu hl4 hl1
  intro n hn
  let X : ℝ := U
  have hx1 : 1≤X := by dsimp only [X]; exact_mod_cast (by omega : 1≤U)
  have hx : 0<X := zero_lt_one.trans_le hx1
  change C/a ≤ X^(1/64:ℝ) at hg
  have hc := (div_le_iff₀ ha).mp hg
  have hs : (n.sqrt:ℝ) ≤ X^(1/2:ℝ) := calc
    _ ≤ Real.sqrt (n:ℝ) := Real.nat_sqrt_le_real_sqrt
    _ ≤ Real.sqrt X := Real.sqrt_le_sqrt (by dsimp only [X]; exact_mod_cast hn)
    _ = _ := Real.sqrt_eq_rpow _
  have hln : ((Nat.log 2 n):ℝ) ≤ X^(1/8:ℝ)/Real.log 2 := by
    apply (le_div_iff₀ h2).mpr
    have hnlog : 2^(Nat.log 2 n) ≤ U := by
      by_cases h : n=0
      · simpa [h] using (show 1≤U by omega)
      · exact (Nat.pow_log_le_self _ h).trans hn
    have h := Real.log_le_log (by positivity : 0<(2:ℝ)^(Nat.log 2 n))
      (show (2:ℝ)^(Nat.log 2 n) ≤ X by dsimp only [X]; exact_mod_cast hnlog)
    rw [Real.log_pow] at h
    exact h.trans (by simpa only [Real.rpow_one] using hl1)
  have htop : ((2*n.sqrt*Nat.log 2 n:ℕ):ℝ) ≤ (2/Real.log 2)*X^(15/16:ℝ) := by
    push_cast
    calc _ ≤ 2*X^(1/2:ℝ)*(X^(1/8:ℝ)/Real.log 2) := by gcongr
         _ = (2/Real.log 2)*X^((1/2:ℝ)+1/8) := by rw [Real.rpow_add hx]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)) (by positivity)
  have htail : 96*(X+1)/X^(1/16:ℝ) ≤ 192*X^(15/16:ℝ) := by
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hx _)).mpr
    rw [mul_assoc,←Real.rpow_add hx,show (15/16:ℝ)+1/16=1 by norm_num,Real.rpow_one]
    linarith only [hx1]
  have hcost : ((2*n.sqrt*Nat.log 2 n:ℕ):ℝ)+96*(X+1)/X^(1/16:ℝ) ≤ C*X^(15/16:ℝ) := by
    dsimp only [C]; linarith only [htop,htail]
  have hL : (Real.log X)^4≤X^(1/32:ℝ) := by simpa [X] using hl4
  calc _ ≤ (C*X^(15/16:ℝ))*X^(1/32:ℝ)*X^(1/64:ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hcost hL (by positivity) (by positivity)) (by positivity)
       _ ≤ (X^(1/64:ℝ)*a)*X^(15/16:ℝ)*X^(1/32:ℝ)*X^(1/64:ℝ) := by gcongr
       _ = a*U := by
         calc _ = a*(X^(1/64:ℝ)*X^(15/16:ℝ)*X^(1/32:ℝ)*X^(1/64:ℝ)) := by ring
              _ = _ := by rw [←Real.rpow_add hx,←Real.rpow_add hx,←Real.rpow_add hx,
                           show (1/64:ℝ)+15/16+1/32+1/64=1 by norm_num,Real.rpow_one]

-- On all but at most 384 H / U^(1/8) exceptions, the extra bands cancel
-- the six rational modes to within a fraction U^(-1/64) of their true mass.
set_option maxHeartbeats 1000000 in
theorem chen_short_window_spectral_deficit : ∃ T : ℕ, ∀ X H : ℕ,
    T≤X → 0<H →
    let U := X+H
    let J := 96*(U+1)
    let K := U/H+1
    letI : NeZero J := ⟨by dsimp only [J]; omega⟩
    let f := selbergCycle J U (U+2)
    let keep := univ.image (fun b : ZMod 6 => ((J/6*b.val:ℕ):ZMod J))
    ∃ S : Finset (ZMod J), (S.card:ℝ) ≤ (U:ℝ)^(1/4:ℝ) ∧
      let off := freqPart (S.biUnion (frequencyBand K) \ keep) (targetConvolution f f)
      let E := (exceptions X H).filter (fun n : ℕ =>
        (sixthTerm J U n).re < ‖sixthTerm J U n+off (n:ZMod J)‖*(U:ℝ)^(1/64:ℝ))
      (E.card:ℝ)*(U:ℝ)^(1/8:ℝ) ≤ 384*H := by
  classical
  obtain ⟨c,hc,h⟩ := chen_dyadic_sixth_harmonics
  let a := c/384
  have ha : 0<a := by dsimp only [a]; positivity
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.mp ((h.and (sixth_error_small a ha)).and
    (Filter.eventually_ge_atTop (2:ℕ)))
  refine ⟨T,?_⟩
  intro X H hX hH U J K f keep
  let inst : NeZero J := ⟨by dsimp only [J]; omega⟩
  obtain ⟨⟨hband,hcost⟩,hU⟩ := hT U (hX.trans (Nat.le_add_right _ _))
  have hup : (0:ℝ)<U := by exact_mod_cast (by omega : 0<U)
  let s := (U:ℝ)^(1/16:ℝ)
  have hs : 0<s := Real.rpow_pos_of_pos hup _
  obtain ⟨S,hS,ht⟩ := chen_selberg_spectral_window X H hH s hs
  have h4 : s^4 = (U:ℝ)^(1/4:ℝ) := by dsimp only [s]; rw [←Real.rpow_natCast,←Real.rpow_mul hup.le]; norm_num
  have h2 : s^2 = (U:ℝ)^(1/8:ℝ) := by dsimp only [s]; rw [←Real.rpow_natCast,←Real.rpow_mul hup.le]; norm_num
  refine ⟨S,hS.trans_eq h4,?_⟩
  intro off E
  let P := freqPart (S.biUnion (frequencyBand K) ∪ keep) (targetConvolution f f)
  let B := (exceptions X H).filter (fun n : ℕ => (2*n.sqrt*Nat.log 2 n:ℕ)+(J:ℝ)/s < ‖P (n:ZMod J)‖)
  have hb : (B.card:ℝ)*s^2 ≤ 384*H := ht
  have hJ : (J:ℝ) ≤ 192*(U:ℝ) := by
    dsimp only [J]; push_cast
    have h' : (1:ℝ)≤U := by exact_mod_cast (by omega : 1≤U)
    linarith
  have h6 : 6∣J := by exact ⟨16*(U+1),by dsimp only [J]; ring⟩
  have hsub : E ⊆ B := by
    intro n hn
    obtain ⟨hex,hdef⟩ := mem_filter.mp hn
    obtain ⟨hi,hmod,_⟩ := mem_filter.mp hex
    have hnu := (mem_Icc.mp hi).2
    have hbase := hband J n h6 (by dsimp only [J]; omega) hmod
    let L := (Real.log (U:ℝ))^4
    change c*U^2≤(J:ℝ)*(sixthTerm J U n).re*L at hbase
    have hpos : 0 ≤ (sixthTerm J U n).re*L := by
      by_contra! hneg
      have hjp : (0:ℝ)<J := by exact_mod_cast (NeZero.pos J)
      have hh := mul_neg_of_pos_of_neg hjp hneg
      rw [←mul_assoc] at hh
      exact hh.not_ge ((mul_nonneg hc.le (sq_nonneg (U:ℝ))).trans hbase)
    have hlarge : 2*a*U ≤ (sixthTerm J U n).re*L := by
      have hu := mul_le_mul_of_nonneg_right hJ hpos
      apply le_of_mul_le_mul_left (a:=(192:ℝ)*U) _ (by positivity)
      dsimp only [a]
      linarith only [hbase,hu]
    apply mem_filter.mpr
    refine ⟨hex,?_⟩
    by_contra! hbound
    have herr := hcost n hnu
    change ((2*n.sqrt*Nat.log 2 n:ℕ)+(96*((U:ℝ)+1))/s)*L*(U:ℝ)^(1/64:ℝ) ≤ a*U at herr
    have hj : (J:ℝ)=96*((U:ℝ)+1) := by dsimp only [J]; push_cast; rfl
    have hoff : P (n:ZMod J)-sixthTerm J U n=off (n:ZMod J) := by
      rw [←sixthTerm_exact h6 U n]
      exact congrFun (freqPart_union_sub (S.biUnion (frequencyBand K)) keep (targetConvolution f f)) (n:ZMod J)
    change (sixthTerm J U n).re < ‖sixthTerm J U n+off (n:ZMod J)‖*(U:ℝ)^(1/64:ℝ) at hdef
    have hclean (r t : ℂ) : r+(t-r)=t := by ring
    rw [←hoff,hclean] at hdef
    have hLpos : 0<L := by dsimp only [L]; exact pow_pos (Real.log_pos (by exact_mod_cast (show 1<U by omega))) _
    have hv := mul_le_mul_of_nonneg_right hbound
      (show 0≤L*(U:ℝ)^(1/64:ℝ) by positivity)
    rw [hj] at hv
    linarith only [mul_lt_mul_of_pos_right hdef hLpos,hlarge,hv,herr,mul_pos ha hup]
  rw [←h2]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hsub) (sq_nonneg s)).trans hb

-- Ordered pairs of actual Chen primes from the same dyadic interval.
noncomputable def dyadicChenPairs (x n : ℕ) : Finset (ℕ × ℕ) :=
  ((roughChenPrimes x) ×ˢ (roughChenPrimes x)).filter (fun t => t.1+t.2=n)

private theorem chen_pair_mass (x : ℕ) :
    (roughChenPrimes x).card^2 = ∑ n ∈ Icc x (2*x), (dyadicChenPairs x n).card := by
  have hh : Set.MapsTo (fun t : ℕ × ℕ => t.1+t.2)
      (((roughChenPrimes x) ×ˢ (roughChenPrimes x) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) (Icc x (2*x)) := by
    rintro ⟨p,q⟩ ht
    obtain ⟨hp,hq⟩ := mem_product.mp ht
    have hpi := mem_Ioc.mp (mem_roughChenPrimes.mp hp).1
    have hqi := mem_Ioc.mp (mem_roughChenPrimes.mp hq).1
    apply mem_Icc.mpr; dsimp only; omega
  simpa only [dyadicChenPairs,card_product,sq] using card_eq_sum_card_fiberwise hh

private theorem chen_pair_cap (x n : ℕ) : (dyadicChenPairs x n).card ≤ (roughChenPrimes x).card := by
  apply card_le_card_of_injOn Prod.fst
  · intro t ht
    exact (mem_product.mp (mem_filter.mp ht).1).1
  · rintro ⟨a,b⟩ hab ⟨a',b'⟩ hab' h
    have hh := (mem_filter.mp hab).2
    have hh' := (mem_filter.mp hab').2
    dsimp only at h hh hh'
    exact Prod.ext h (by omega)

-- At least half the single-prime count is attained by distinct targets
-- that each contain a positive proportion of the mean number of ordered pairs.
private theorem dyadic_rich_targets (x : ℕ) (hx : 1≤x) :
    let D : ℝ := (roughChenPrimes x).card
    let rich := (Icc x (2*x)).filter (fun n => D^2/(4*x) ≤ ((dyadicChenPairs x n).card:ℝ))
    D ≤ 2*(rich.card:ℝ) := by
  classical
  intro D rich
  let I := Icc x (2*x)
  let F (n : ℕ) : ℝ := (dyadicChenPairs x n).card
  let t := D^2/(4*(x:ℝ))
  have hD : 0≤D := Nat.cast_nonneg _
  have ht : 0≤t := by dsimp only [t]; positivity
  have hx0 : (0:ℝ)<x := by exact_mod_cast (by omega : 0<x)
  have hmass : D^2=∑ n ∈ I,F n := by dsimp only [D,I,F]; exact_mod_cast chen_pair_mass x
  have hcap (n : ℕ) : F n ≤ D := by dsimp only [D,F]; exact_mod_cast chen_pair_cap x n
  have htop : (I.card:ℝ)≤2*x := by
    exact_mod_cast (show I.card≤2*x by dsimp only [I]; rw [Nat.card_Icc]; omega)
  have hb (n : ℕ) (hn : n ∈ I) : F n ≤ (if t≤F n then D else 0)+t := by
    split_ifs with h
    · exact (hcap n).trans (le_add_of_nonneg_right ht)
    · simpa using (le_of_not_ge h)
  have hsum := Finset.sum_le_sum hb
  rw [sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hsum
  change (∑ n ∈ I, F n) ≤ rich.card*D+(I.card:ℝ)*t at hsum
  have he : 2*(x:ℝ)*t = D^2/2 := by dsimp only [t]; field_simp [hx0.ne']; ring
  have hfin := hmass.le.trans (hsum.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right htop ht)))
  rw [he] at hfin
  by_cases hp : 0<D
  · apply le_of_mul_le_mul_right (a:=D) _ hp
    linarith only [hfin]
  · linarith only [hD,le_of_not_gt hp,Nat.cast_nonneg rich.card (α:=ℝ)]

-- The disjoint windows partition the rich targets, including the last
-- window if its right edge lies beyond 2x.
private theorem rich_target_blocks (x H : ℕ) (hH : 0<H) (hHx : H≤x)
    (rich : Finset ℕ) (hs : rich ⊆ Icc x (2*x)) (D : ℝ) (hD : 0≤D) (hRich : D≤2*(rich.card:ℝ)) :
    let windows := (range (x/H+1)).filter (fun j =>
      D*H/(8*x) ≤ ((rich.filter (fun n => x+j*H≤n ∧ n<x+(j+1)*H)).card:ℝ))
    D ≤ 4*(windows.card:ℝ)*H := by
  classical
  intro windows
  let W := range (x/H+1)
  let t := D*(H:ℝ)/(8*(x:ℝ))
  let F (j : ℕ) := (rich.filter (fun n => x+j*H≤n ∧ n<x+(j+1)*H)).card
  have hx := hH.trans_le hHx
  have hhr : (0:ℝ)<H := by exact_mod_cast hH
  have hxr : (0:ℝ)<x := by exact_mod_cast hx
  have ht : 0≤t := by dsimp only [t]; positivity
  let b (n : ℕ) := (n-x)/H
  have hmap : Set.MapsTo b (rich:Set ℕ) (W:Set ℕ) := by
    intro n hn
    have hi := mem_Icc.mp (hs hn)
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : n-x≤x)))
  have hmass : rich.card = ∑ j ∈ W, F j := by
    apply (card_eq_sum_card_fiberwise hmap).trans
    apply sum_congr rfl
    intro j _
    apply congrArg card
    ext n
    simp only [mem_filter]
    refine and_congr_right fun hn => ?_
    have hi := mem_Icc.mp (hs hn)
    dsimp only [b]
    have hlow := Nat.le_div_iff_mul_le hH (x:=j) (y:=n-x)
    have hhigh := Nat.div_lt_iff_lt_mul hH (x:=n-x) (y:=j+1)
    rw [Nat.add_mul,Nat.one_mul] at hhigh ⊢
    omega
  have hcap (j : ℕ) : F j ≤ H := by
    have hh : rich.filter (fun n => x+j*H≤n ∧ n<x+(j+1)*H) ⊆ Ico (x+j*H) (x+(j+1)*H) :=
      fun n hn => mem_Ico.mpr (mem_filter.mp hn).2
    have h := card_le_card hh
    have he : (Ico (x+j*H) (x+(j+1)*H)).card=H := by rw [Nat.card_Ico,Nat.add_mul,Nat.one_mul]; omega
    exact h.trans_eq he
  have hb (j : ℕ) (_ : j∈W) : (F j:ℝ) ≤ (if t≤(F j:ℝ) then (H:ℝ) else 0)+t := by
    split_ifs with h
    · exact (show (F j:ℝ)≤H by exact_mod_cast hcap j).trans (le_add_of_nonneg_right ht)
    · simpa using le_of_not_ge h
  have hs := sum_le_sum hb
  rw [sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hs
  have hsm : (rich.card:ℝ)=∑ j ∈ W,(F j:ℝ) := by exact_mod_cast hmass
  change (∑ j ∈ W,(F j:ℝ)) ≤ windows.card*H+(W.card:ℝ)*t at hs
  have hWH : W.card*H≤2*x := by
    dsimp only [W]; rw [card_range,Nat.add_mul,Nat.one_mul]
    have := Nat.div_mul_le_self x H
    omega
  have htail : (W.card:ℝ)*t≤D/4 := by
    have h' : (W.card:ℝ)*H≤2*x := by exact_mod_cast hWH
    dsimp only [t]
    field_simp [hxr.ne']
    nlinarith only [mul_le_mul_of_nonneg_right h' hD]
  linarith only [hRich,hsm,hs,htail]

theorem chen_rich_windows (x H : ℕ) (hH : 0<H) (hHx : H≤x) :
    let D : ℝ := (roughChenPrimes x).card
    let rich := (Icc x (2*x)).filter (fun n => D^2/(4*x) ≤ ((dyadicChenPairs x n).card:ℝ))
    let windows := (range (x/H+1)).filter (fun j =>
      D*H/(8*x) ≤ ((rich.filter (fun n => x+j*H ≤ n ∧ n < x+(j+1)*H)).card:ℝ))
    D ≤ 4*(windows.card:ℝ)*H := by
  intro D rich
  exact rich_target_blocks x H hH hHx rich (filter_subset _ _) D (Nat.cast_nonneg _) (dyadic_rich_targets x (hH.trans_le hHx))

theorem chen_pair_sound {x n : ℕ} (h : 0<(dyadicChenPairs x n).card) :
    Nat.mod n 6 = 4 ∧ ∃ p q : ℕ, chen p ∧ chen q ∧ p+q=n := by
  obtain ⟨⟨p,q⟩,hpq⟩ := card_pos.mp h
  obtain ⟨ht,he⟩ := mem_filter.mp hpq
  obtain ⟨hp,hq⟩ := mem_product.mp ht
  obtain ⟨_,hp5,hcp,_⟩ := mem_roughChenPrimes.mp hp
  obtain ⟨_,hq5,hcq,_⟩ := mem_roughChenPrimes.mp hq
  change p+q=n at he
  refine ⟨?_,p,q,hcp,hcq,he⟩
  simp only [natMod_library] at hp5 hq5 ⊢
  rw [←he,Nat.add_mod,hp5,hq5]

-- This holds for every window length. It quantifies the number of distinct
-- windows which are forced by the dyadic prime-count lower bound alone.
theorem chen_many_rich_windows : ∃ c : ℝ, 0<c ∧ ∀ᶠ x : ℕ in Filter.atTop,
    ∀ H : ℕ, 0<H → H≤x →
      let L := Real.log (x:ℝ)
      let rich := (Icc x (2*x)).filter (fun n => c^2*x/(4*L^4) ≤ ((dyadicChenPairs x n).card:ℝ))
      let windows := (range (x/H+1)).filter (fun j =>
        c*H/(8*L^2) ≤ ((rich.filter (fun n => x+j*H≤n ∧ n<x+(j+1)*H)).card:ℝ))
      c*x ≤ 4*(windows.card:ℝ)*H*L^2 := by
  classical
  obtain ⟨c,hc,hcnt⟩ := chen_forward_dyadic_count
  refine ⟨c,hc,?_⟩
  filter_upwards [hcnt,Filter.eventually_ge_atTop (3:ℕ)] with x hcnt hx
  intro H hH hHx L rich windows
  let D : ℝ := (roughChenPrimes x).card
  let R := (Icc x (2*x)).filter (fun n => D^2/(4*x) ≤ ((dyadicChenPairs x n).card:ℝ))
  let W := (range (x/H+1)).filter (fun j =>
    D*H/(8*x) ≤ ((R.filter (fun n => x+j*H≤n ∧ n<x+(j+1)*H)).card:ℝ))
  have hL : 0<L := Real.log_pos (by exact_mod_cast (show 1<x by omega))
  have hx' : (0:ℝ)<x := by exact_mod_cast (by omega : 0<x)
  have hH' : (0:ℝ)<H := by exact_mod_cast hH
  change c*x≤D*L^2 at hcnt
  have hfloor := (div_le_iff₀ (sq_pos_of_pos hL)).mpr hcnt
  have hRt : c^2*x/(4*L^4) ≤ D^2/(4*x) := by
    calc c^2*x/(4*L^4) = (c*x/L^2)^2/(4*x) := by field_simp [hL.ne',hx'.ne']
         _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hfloor 2) (by positivity)
  have hWt : c*H/(8*L^2) ≤ D*H/(8*x) := by
    calc c*H/(8*L^2) = (c*x/L^2)*H/(8*x) := by field_simp [hL.ne',hx'.ne']
         _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hfloor hH'.le) (by positivity)
  have hsub : R ⊆ rich := fun n hn => mem_filter.mpr ⟨(mem_filter.mp hn).1,hRt.trans (mem_filter.mp hn).2⟩
  have hWsub : W ⊆ windows := by
    intro j hj
    obtain ⟨hi,hb⟩ := mem_filter.mp hj
    apply mem_filter.mpr
    refine ⟨hi,hWt.trans (hb.trans ?_)⟩
    exact_mod_cast card_le_card (filter_subset_filter _ hsub)
  have hW : D≤4*(W.card:ℝ)*H := chen_rich_windows x H hH hHx
  exact hcnt.trans (mul_le_mul_of_nonneg_right
    (hW.trans (by gcongr)) (sq_nonneg L))

-- The collision factors of the four sieve residues involve n, n+2, n+4.
-- Their fixed moments stay bounded on average even in square-root windows.
noncomputable def primeFactorWeight (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors, (1+(p:ℝ)⁻¹)

private theorem collision_increment (k : ℕ) {t : ℝ} (ht : 0≤t) (ht1 : t≤1) :
    (1+t)^k ≤ 1+(2^k-1)*t := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hcap : (1+t)^k ≤ (2:ℝ)^k :=
      pow_le_pow_left₀ (by linarith only [ht]) (by linarith only [ht1]) _
    have hh := add_le_add ih (mul_le_mul_of_nonneg_right hcap ht)
    rw [pow_succ,pow_succ]
    linarith only [hh]

private theorem window_multiples (A H d : ℕ) (hd : 0<d) :
    (((Icc A (A+H)).filter (d∣·)).card:ℝ) ≤ (H:ℝ)/d+2 := by
  let S := (Icc A (A+H)).filter (d∣·)
  have hcard : S.card ≤ (Icc (A/d) ((A+H)/d)).card := by
    apply card_le_card_of_injOn (fun n : ℕ => n/d)
    · intro n hn
      have hi := mem_Icc.mp (mem_filter.mp hn).1
      exact mem_Icc.mpr ⟨Nat.div_le_div_right hi.1,Nat.div_le_div_right hi.2⟩
    · intro n hn m hm he
      have hh := congrArg (·*d) he
      simpa only [Nat.div_mul_cancel (mem_filter.mp hn).2,Nat.div_mul_cancel (mem_filter.mp hm).2] using hh
  rw [Nat.card_Icc] at hcard
  have hle : A/d ≤ (A+H)/d := Nat.div_le_div_right (Nat.le_add_right _ _)
  have hc : S.card + A/d ≤ (A+H)/d+1 := by omega
  have he := Nat.mul_le_mul_right d hc
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul] at he
  have hfloor := Nat.div_mul_le_self (A+H) d
  have hA := Nat.mod_add_div A d
  rw [Nat.mul_comm d (A/d)] at hA
  have hmod := Nat.mod_lt A hd
  have h : S.card*d ≤ H+2*d := by omega
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have hc' : (S.card:ℝ)*d ≤ H+2*d := by exact_mod_cast h
  have hmul := (div_mul_cancel₀ (H:ℝ) hd'.ne')
  exact (le_of_mul_le_mul_right (a:=(d:ℝ)) (by rw [add_mul,hmul]; exact hc') hd')

private theorem factor_weight_expansion (k M n : ℕ) (hn : n≤M) :
    let a := fun p : ℕ => (1+(p:ℝ)⁻¹)^k-1
    primeFactorWeight n ^ k ≤ ∑ t ∈ (Nat.primesLE M).powerset,
      if (∏ p ∈ t,p) ∣ n then ∏ p ∈ t, a p else 0 := by
  classical
  intro a
  have ha (p : ℕ) : 0≤a p := sub_nonneg.mpr
    (one_le_pow₀ (le_add_of_nonneg_right (by positivity : 0≤(p:ℝ)⁻¹)))
  have hsub : n.primeFactors ⊆ Nat.primesLE M := fun p hp => Nat.mem_primesLE.mpr
    ⟨(Nat.le_of_mem_primeFactors hp).trans hn,Nat.prime_of_mem_primeFactors hp⟩
  have hdiv (t : Finset ℕ) (ht : t∈n.primeFactors.powerset) : (∏ p ∈ t,p)∣n :=
    (Finset.prod_dvd_prod_of_subset t n.primeFactors id (mem_powerset.mp ht)).trans n.prod_primeFactors_dvd
  calc _ = ∏ p ∈ n.primeFactors, (1+a p) := by
         rw [primeFactorWeight,←Finset.prod_pow]
         apply prod_congr rfl
         intro p _
         dsimp only [a]; ring
       _ = ∑ t ∈ n.primeFactors.powerset, ∏ p ∈ t,a p := prod_one_add _
       _ = ∑ t ∈ n.primeFactors.powerset, if (∏ p ∈ t,p) ∣ n then ∏ p ∈ t,a p else 0 :=
         sum_congr rfl (fun t ht => (ite_eq_left (hdiv t ht)).symm)
       _ ≤ _ := sum_le_sum_of_subset_of_nonneg
         (fun t ht => mem_powerset.mpr ((mem_powerset.mp ht).trans hsub))
         (fun t _ _ => by split <;> first | exact prod_nonneg (fun p _ => ha p) | rfl)

private theorem window_factor_sum (k A H : ℕ) :
    let P := Nat.primesLE (A+H)
    let a := fun p : ℕ => (1+(p:ℝ)⁻¹)^k-1
    (∑ n ∈ Icc A (A+H), primeFactorWeight n^k) ≤
      H*(∏ p ∈ P, (1+a p/(p:ℝ))) + 2*(∏ p ∈ P, (1+(p:ℝ)⁻¹))^k := by
  classical
  intro P a
  have ha (p : ℕ) : 0≤a p := sub_nonneg.mpr
    (one_le_pow₀ (le_add_of_nonneg_right (by positivity : 0≤(p:ℝ)⁻¹)))
  have hs := sum_le_sum (fun n (hn : n∈Icc A (A+H)) => factor_weight_expansion k _ n (mem_Icc.mp hn).2)
  change _ ≤ ∑ n ∈ Icc A (A+H), ∑ t ∈ P.powerset, if (∏ p ∈ t,p)∣n then ∏ p ∈ t,a p else 0 at hs
  rw [sum_comm] at hs
  have ht (t : Finset ℕ) (h : t∈P.powerset) :
      (∑ n ∈ Icc A (A+H), if (∏ p ∈ t,p)∣n then ∏ p ∈ t,a p else 0) ≤
      (H:ℝ)*(∏ p ∈ t, a p/(p:ℝ))+2*(∏ p ∈ t,a p) := by
    let d := ∏ p ∈ t,p
    have hd : 0<d := prod_pos fun p hp => (Nat.mem_primesLE.mp (mem_powerset.mp h hp)).2.pos
    have hh := mul_le_mul_of_nonneg_right (window_multiples A H d hd) (prod_nonneg (s:=t) (f:=a) (fun p _ => ha p))
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    refine hh.trans_eq ?_
    dsimp only [d]
    rw [prod_div_distrib,Nat.cast_prod]
    ring
  refine (hs.trans (sum_le_sum ht)).trans_eq ?_
  rw [sum_add_distrib,←mul_sum,←mul_sum,←prod_one_add,←prod_one_add,←prod_pow]
  congr 2
  apply prod_congr rfl
  intro p _
  dsimp only [a]
  ring

private theorem finite_factor_main (k M : ℕ) :
    (∏ p ∈ Nat.primesLE M, (1+((1+(p:ℝ)⁻¹)^k-1)/(p:ℝ))) ≤
      Real.exp ((2^k-1)*∑' j : ℕ, ((j:ℝ)^2)⁻¹) := by
  let C : ℝ := 2^k-1
  have hC : 0≤C := sub_nonneg.mpr (one_le_pow₀ (by norm_num : (1:ℝ)≤2))
  have hs := (Real.summable_nat_pow_inv.mpr (by decide : 1<(2:ℕ))).sum_le_tsum
    (Nat.primesLE M) (fun j _ => by positivity)
  have hloc (p : ℕ) (hp : p∈Nat.primesLE M) :
      1+((1+(p:ℝ)⁻¹)^k-1)/(p:ℝ) ≤ Real.exp (C*((p:ℝ)^2)⁻¹) := by
    have hp1 : (1:ℝ)≤p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos
    have hi := collision_increment k (by positivity : 0≤(p:ℝ)⁻¹) (inv_le_one_of_one_le₀ hp1)
    have hb := mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr (by linarith only [hi]) :
      (1+(p:ℝ)⁻¹)^k-1 ≤ C*(p:ℝ)⁻¹) (show 0≤(p:ℝ)⁻¹ by positivity)
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [div_eq_mul_inv,←inv_pow]
    linarith only [hb]
  calc _ ≤ ∏ p ∈ Nat.primesLE M, Real.exp (C*((p:ℝ)^2)⁻¹) := by
         apply prod_le_prod₀ _ hloc
         intro p _
         have hh : 1≤(1+(p:ℝ)⁻¹)^k := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
         exact add_nonneg zero_le_one (div_nonneg (sub_nonneg.mpr hh) (Nat.cast_nonneg _))
       _ ≤ _ := by rw [←Real.exp_sum,←mul_sum]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs hC)

theorem prime_factor_moment_in_window (k : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ᶠ M : ℕ in Filter.atTop, ∀ A H : ℕ, A+H=M → M≤4*H^2 →
      (∑ n ∈ Icc A M, primeFactorWeight n^k) ≤ C*H := by
  let B := Real.exp ((2^k-1)*∑' j : ℕ, ((j:ℝ)^2)⁻¹)
  refine ⟨B+4*10^k,by dsimp only [B]; positivity,?_⟩
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1
  filter_upwards [hlog,Filter.eventually_ge_atTop (2:ℕ),
    Taske724d7d203de1af512de02c5_conv_bv_aux_logpow (1/2) k (by norm_num)] with M hl hM hpow
  rw [Real.rpow_natCast] at hpow
  intro A H he hH
  have hP := prime_plus_product M hM (Nat.primesLE M)
    (fun p hp => ⟨(Nat.mem_primesLE.mp hp).2,(Nat.mem_primesLE.mp hp).1⟩)
  change 1≤Real.log (M:ℝ) at hl
  have hbase : (∏ p ∈ Nat.primesLE M, (1+(p:ℝ)⁻¹)) ≤ 10*Real.log (M:ℝ) :=
    hP.trans (by linarith only [hl])
  have hsqrt : (M:ℝ)^(1/2:ℝ) ≤ 2*H := by
    rw [←Real.sqrt_eq_rpow]
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    exact_mod_cast (show M≤(2*H)^2 by nlinarith only [hH])
  have htail : (∏ p ∈ Nat.primesLE M, (1+(p:ℝ)⁻¹))^k ≤ 10^k*(2*H) := calc
    _ ≤ (10*Real.log (M:ℝ))^k := pow_le_pow_left₀ (prod_nonneg fun p _ => by positivity) hbase k
    _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left (hpow.trans hsqrt) (by positivity)
  have hwin := window_factor_sum k A H
  rw [he] at hwin
  exact hwin.trans (by linarith only [htail,mul_le_mul_of_nonneg_left (finite_factor_main k M) (Nat.cast_nonneg H)])

private theorem regular_four_roots {p n : ℕ} (hp : p.Prime)
    (h : ¬p∣2*n*(n+2)*(n+4)) : (forbidden n p).card=4 := by
  classical
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have h2 : (2:ZMod p)≠0 := by
    intro he
    have hd : p∣2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using he)
    exact h (((hd.mul_right n).mul_right (n+2)).mul_right (n+4))
  have hn : (n:ZMod p)≠0 := by
    intro he
    have hd := (ZMod.natCast_eq_zero_iff n p).mp he
    exact h (((hd.mul_left 2).mul_right (n+2)).mul_right (n+4))
  have hn2 : (n:ZMod p)+2≠0 := by
    intro he
    have hd := (ZMod.natCast_eq_zero_iff (n+2) p).mp (by push_cast; exact he)
    exact h ((hd.mul_left (2*n)).mul_right (n+4))
  have hn4 : (n:ZMod p)+4≠0 := by
    intro he
    have hd := (ZMod.natCast_eq_zero_iff (n+4) p).mp (by push_cast; exact he)
    exact h (hd.mul_left (2*n*(n+2)))
  let F : Finset (ZMod p) := {0,-2,(n:ZMod p),(n:ZMod p)+2}
  have hF : F.card=4 := by
    have h01 : (0:ZMod p)≠ -2 := by simpa using h2
    have h12 : -(2:ZMod p) ≠ n := fun h => hn2 (by linear_combination -h)
    have h13 : -(2:ZMod p) ≠ (n:ZMod p)+2 := fun h => hn4 (by linear_combination -h)
    have h23 : (n:ZMod p) ≠ (n:ZMod p)+2 := fun h => h2 (by linear_combination -h)
    have h0 : (0:ZMod p) ∉ ({-2,(n:ZMod p),(n:ZMod p)+2} : Finset (ZMod p)) := by
      simp only [mem_insert,mem_singleton,not_or]; exact ⟨h01,hn.symm,hn2.symm⟩
    have h1 : -(2:ZMod p) ∉ ({(n:ZMod p),(n:ZMod p)+2} : Finset (ZMod p)) := by
      simp only [mem_insert,mem_singleton,not_or]; exact ⟨h12,h13⟩
    have h2' : (n:ZMod p) ∉ ({(n:ZMod p)+2} : Finset (ZMod p)) := by simpa only [mem_singleton] using h23
    simp only [F,card_insert_of_notMem h0,card_insert_of_notMem h1,card_insert_of_notMem h2',card_singleton]
  have hsubset : F.image ZMod.val ⊆ forbidden n p := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    apply Finset.mem_sdiff.mpr
    refine ⟨mem_range.mpr b.val_lt,?_⟩
    intro good
    have hg := (Finset.mem_sdiff.mp good).2
    apply hg
    simp only [F,mem_insert,mem_singleton] at hb
    rcases hb with rfl|rfl|rfl|rfl
    · simp
    · simp
    · simp [ZMod.val_natCast,natMod_library]
    · apply mem_insert_of_mem; apply mem_insert_of_mem; apply mem_insert_of_mem
      apply mem_singleton.mpr
      simp only [natMod_library,←ZMod.val_natCast,Nat.cast_add,Nat.cast_ofNat]
  have hc := card_le_card hsubset
  rw [card_image_of_injective _ (ZMod.val_injective p),hF] at hc
  exact le_antisymm (forbidden_four n p) hc

private theorem factor_weight_one (m : ℕ) : 1≤primeFactorWeight m :=
  Finset.one_le_prod₀ fun p _ => le_add_of_nonneg_right (by positivity)

private theorem factor_weight_mul {a b : ℕ} (ha : 0<a) (hb : 0<b) :
    primeFactorWeight (a*b) ≤ primeFactorWeight a*primeFactorWeight b := by
  unfold primeFactorWeight
  rw [Nat.primeFactors_mul ha.ne' hb.ne']
  rw [←Finset.prod_union_inter]
  apply le_mul_of_one_le_right (prod_nonneg fun _ _ => by positivity)
  exact Finset.one_le_prod₀ fun p _ => le_add_of_nonneg_right (by positivity)

private theorem collision_local_bound {n p : ℕ} (hp : p.Prime) :
    let t := (p:ℝ)⁻¹
    1-((forbidden n p).card:ℝ)/p ≤ (1-t)^4 *
      (if p∣2*n*(n+2)*(n+4) then (1+t)^8 else 1) := by
  intro t
  have hp2 : (2:ℝ)≤p := by exact_mod_cast hp.two_le
  have ht : 0≤t := by dsimp only [t]; positivity
  have ht2 : t≤1/2 := by dsimp only [t]; rw [←one_div]; exact one_div_le_one_div_of_le (by norm_num) hp2
  split_ifs with h
  · have hsq := mul_le_mul_of_nonneg_left ht2 ht
    have hbase : 1≤(1-t)*(1+t)^2 := by
      nlinarith only [ht,hsq,mul_le_mul_of_nonneg_left hsq ht]
    have hpow := pow_le_pow_left₀ zero_le_one hbase 4
    have hcap : 1-((forbidden n p).card:ℝ)/p ≤ 1 := sub_le_self _ (by positivity)
    exact hcap.trans (by simpa only [mul_pow,←pow_mul,one_pow] using hpow)
  · rw [regular_four_roots hp h,mul_one]
    push_cast
    have hh := one_add_mul_le_pow (a:= -t) (by linarith only [ht2]) 4
    dsimp only [t] at *
    simpa only [Nat.cast_ofNat,mul_neg,←sub_eq_add_neg,div_eq_mul_inv] using hh

private theorem four_root_euler_upper {n z : ℕ} (hn : 0<n) (h6 : Nat.mod n 6=4) :
    let V := ∏ p ∈ Nat.primesLE z, (1-(p:ℝ)⁻¹)
    (∏ p ∈ Nat.primesLE z, (1-((forbidden n p).card:ℝ)/p)) ≤
      V^4*(primeFactorWeight (2*n*(n+2)*(n+4)))^8 := by
  classical
  intro V
  let m := 2*n*(n+2)*(n+4)
  let P := Nat.primesLE z
  have hm : m≠0 := by dsimp only [m]; positivity
  have hsub : P.filter (·∣m) ⊆ m.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2,hm⟩
  have hprod : (∏ p ∈ P, if p∣m then (1+(p:ℝ)⁻¹)^8 else 1) ≤ (primeFactorWeight m)^8 := by
    rw [←prod_filter,prod_pow]
    apply pow_le_pow_left₀ (prod_nonneg fun _ _ => by positivity)
    exact Finset.prod_le_prod_of_subset_of_one_le₀ hsub (fun p _ => by positivity) (fun p _ _ => le_add_of_nonneg_right (by positivity))
  have hlocal (p : ℕ) (hp : p∈P) : 0 ≤ 1-((forbidden n p).card:ℝ)/p := by
    have hcard := forbidden_fraction h6 (Nat.mem_primesLE.mp hp).2
    exact sub_nonneg.mpr ((div_le_one (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos)).mpr
      (by exact_mod_cast (show (forbidden n p).card≤p by omega)))
  have hest := Finset.prod_le_prod₀ hlocal (fun p hp => collision_local_bound (n:=n) (Nat.mem_primesLE.mp hp).2)
  rw [prod_mul_distrib,prod_pow] at hest
  exact hest.trans (mul_le_mul_of_nonneg_left hprod (by positivity))

private theorem four_factor_to_shifts {n : ℕ} (hn : 0<n) :
    let w := primeFactorWeight
    (w (2*n*(n+2)*(n+4)))^16 ≤ (w 2)^16 * ((w n)^48+(w (n+2))^48+(w (n+4))^48) := by
  intro w
  have hw (m : ℕ) : 0≤w m := zero_le_one.trans (factor_weight_one m)
  have hf : w (2*n*(n+2)*(n+4)) ≤ w 2*w n*w (n+2)*w (n+4) := calc
    _ ≤ w (2*n*(n+2))*w (n+4) := factor_weight_mul (by positivity) (by positivity)
    _ ≤ (w (2*n)*w (n+2))*w (n+4) := mul_le_mul_of_nonneg_right
      (factor_weight_mul (by positivity) (by positivity)) (hw _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (factor_weight_mul (by decide) hn) (hw _)) (hw _)
  let L := max (w n) (max (w (n+2)) (w (n+4)))
  have hL : 0≤L := (hw n).trans (le_max_left ..)
  have hprod : w 2*w n*w (n+2)*w (n+4) ≤ w 2*L^3 := by
    have h₁ : w n≤L := le_max_left ..
    have h₂ : w (n+2)≤L := (le_max_left ..).trans (le_max_right ..)
    have h₃ : w (n+4)≤L := (le_max_right ..).trans (le_max_right ..)
    rw [pow_succ,pow_two,←mul_assoc,←mul_assoc]
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (hw 2)) h₂ (hw _) (mul_nonneg (hw _) hL)) h₃ (hw _) (mul_nonneg (mul_nonneg (hw _) hL) hL)
  have h48 : L^48 ≤ (w n)^48+(w (n+2))^48+(w (n+4))^48 := by
    dsimp only [L]
    rcases le_total (w (n+2)) (w (n+4)) with h | h
    · rw [max_eq_right h]
      rcases le_total (w n) (w (n+4)) with h' | h'
      · rw [max_eq_right h']; linarith only [pow_nonneg (hw n) 48,pow_nonneg (hw (n+2)) 48,pow_nonneg (hw (n+4)) 48]
      · rw [max_eq_left h']; linarith only [pow_nonneg (hw n) 48,pow_nonneg (hw (n+2)) 48,pow_nonneg (hw (n+4)) 48]
    · rw [max_eq_left h]
      rcases le_total (w n) (w (n+2)) with h' | h'
      · rw [max_eq_right h']; linarith only [pow_nonneg (hw n) 48,pow_nonneg (hw (n+2)) 48,pow_nonneg (hw (n+4)) 48]
      · rw [max_eq_left h']; linarith only [pow_nonneg (hw n) 48,pow_nonneg (hw (n+2)) 48,pow_nonneg (hw (n+4)) 48]
  have h := pow_le_pow_left₀ (hw _) (hf.trans hprod) 16
  rw [mul_pow,←pow_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left h48 (pow_nonneg (hw _) _))

private def fourFormFiber (n z : ℕ) : Finset ℕ :=
  (range (n+1)).filter (fun a => ∀ p∈Nat.primesLE z, Nat.mod a p ∉ forbidden n p)

private theorem rough_dyadic_avoids {x z : ℕ} (hzx : z≤x/2)
    (hcut : z<Taske724d7d203de1af512de02c5_z x) {t l : ℕ} (ht : t∈roughChenPrimes x) (hl : l∈Nat.primesLE z) :
    ¬l∣t ∧ ¬l∣t+2 := by
  obtain ⟨hi,_,hprime,hr⟩ := mem_roughChenPrimes.mp ht
  have hlt := (mem_Ioc.mp hi).1
  obtain ⟨hlz,hlp⟩ := Nat.mem_primesLE.mp hl
  constructor
  · intro hd
    have he := (Nat.prime_dvd_prime_iff_eq hlp hprime.1).mp hd
    omega
  · intro hd
    have hlmem := Nat.mem_primeFactors.mpr ⟨hlp,hd,(by omega : t+2≠0)⟩
    have := hr l hlmem
    omega

private theorem rough_pair_mem_four_form {a b n z : ℕ} (he : a+b=n)
    (ha : ∀ l∈Nat.primesLE z, ¬l∣a ∧ ¬l∣a+2)
    (hb : ∀ l∈Nat.primesLE z, ¬l∣b ∧ ¬l∣b+2) : a∈fourFormFiber n z := by
  refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
  intro l hl hf
  let _ : NeZero l := ⟨(Nat.mem_primesLE.mp hl).2.ne_zero⟩
  obtain ⟨hta,hta'⟩ := ha l hl
  obtain ⟨htb,htb'⟩ := hb l hl
  apply (Finset.mem_sdiff.mp hf).2
  refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hf).1,?_⟩
  simp only [mem_insert,mem_singleton]
  rintro (h|h|h|h)
  · exact hta (Nat.dvd_of_mod_eq_zero h)
  · have hh : (a:ZMod l) = -2 := ZMod.val_injective l
      (by simpa only [ZMod.val_natCast,natMod_library] using h)
    apply hta'
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast; rw [hh]; exact neg_add_cancel _
  · have hh : (a:ZMod l)=(n:ZMod l) := ZMod.val_injective l
      (by simpa only [ZMod.val_natCast,natMod_library] using h)
    rw [←he,Nat.cast_add] at hh
    exact htb ((ZMod.natCast_eq_zero_iff _ _).mp (by linear_combination -hh))
  · have hh : (a:ZMod l)=((n+2:ℕ):ZMod l) := ZMod.val_injective l
      (by simpa only [ZMod.val_natCast,natMod_library] using h)
    rw [←he] at hh
    push_cast at hh
    exact htb' ((ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; linear_combination -hh))

private theorem four_form_sieve_upper {n z : ℕ} (hz : 2≤z) (h6 : Nat.mod n 6=4) :
    ((fourFormFiber n z).card:ℝ) ≤ ((n+1:ℕ):ℝ)*
      (∏ p ∈ Nat.primesLE z, (1-((forbidden n p).card:ℝ)/p))*Real.exp (brunLoss 200) +
        ((z:ℝ)^1616)^2 := by
  classical
  have h := (brun_four_residues_bounds z (n+1) 200 hz (forbidden n)
    (fun _ => Finset.sdiff_subset) (forbidden_four n)
    (fun l hl => forbidden_fraction h6 (Nat.mem_primesLE.mp hl).2)).2
  simpa only [Nat.reduceAdd,Nat.reduceMul,Nat.cast_pow,fourFormFiber] using h


private theorem prime_euler_upper : ∃ C : ℝ, 0<C ∧ ∀ᶠ z : ℕ in Filter.atTop,
    (∏ p ∈ Nat.primesLE z, (1-(p:ℝ)⁻¹))*Real.log z ≤ C := by
  obtain ⟨C,hC,hM⟩ := ErdosStraus.PrimeEstimates.Mertens.mertensSecond
  let b := ErdosStraus.PrimeEstimates.Mertens.mertensSecondConstant
  refine ⟨Real.exp (C-b),Real.exp_pos _,?_⟩
  have hl := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1
  filter_upwards [hl,Filter.eventually_ge_atTop (2:ℕ)] with z hl hz
  change 1≤Real.log (z:ℝ) at hl
  have hM' := (abs_le.mp (hM z (by exact_mod_cast hz))).1
  rw [Nat.floor_natCast] at hM'
  have hset : ErdosStraus.PrimeEstimates.Mertens.primesUpTo z = Nat.primesLE z := by
    ext p; rw [ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo,Nat.mem_primesLE,and_comm]
  rw [ErdosStraus.PrimeEstimates.Mertens.primeReciprocalSum,hset] at hM'
  simp only [one_div] at hM'
  have hc := div_le_self hC.le hl
  have hsum : -(∑ p ∈ Nat.primesLE z, (p:ℝ)⁻¹)+Real.log (Real.log z) ≤ C-b := by
    dsimp only [b]; linarith only [hM',hc]
  have hlocal (p : ℕ) (hp : p∈Nat.primesLE z) : 0≤1-(p:ℝ)⁻¹ := sub_nonneg.mpr
    (inv_le_one_of_one_le₀ (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos))
  have hprod := Finset.prod_le_prod₀ hlocal (fun p _ =>
    (show 1-(p:ℝ)⁻¹ ≤ Real.exp (-(p:ℝ)⁻¹) by linarith only [Real.add_one_le_exp (-(p:ℝ)⁻¹)]))
  rw [←Real.exp_sum,sum_neg_distrib] at hprod
  calc _ ≤ Real.exp (-(∑ p ∈ Nat.primesLE z,(p:ℝ)⁻¹))*Real.log z :=
         mul_le_mul_of_nonneg_right hprod (by linarith only [hl])
       _ = Real.exp (-(∑ p ∈ Nat.primesLE z,(p:ℝ)⁻¹)+Real.log (Real.log z)) := by
         rw [Real.exp_add,Real.exp_log (by linarith only [hl])]
       _ ≤ _ := Real.exp_le_exp.mpr hsum

private theorem four_form_at_power_cutoff : ∃ C : ℝ, 0<C ∧ ∀ᶠ x : ℕ in Filter.atTop,
    let z := Nat.nthRoot 8192 x
    2≤z ∧ z≤x/2 ∧ z<Taske724d7d203de1af512de02c5_z x ∧
      ∀ Y : ℕ, x≤Y → ∀ n≤2*Y, Nat.mod n 6=4 →
        ((fourFormFiber n z).card:ℝ)*(Real.log (x:ℝ))^4 ≤
          C*Y*(primeFactorWeight (2*n*(n+2)*(n+4)))^8 := by
  obtain ⟨B,hB,hV⟩ := prime_euler_upper
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.mp hV
  let C := 3*(16384*B)^4*Real.exp (brunLoss 200)+1
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  filter_upwards [Filter.eventually_ge_atTop ((max 2 T)^8192),
    Filter.eventually_ge_atTop (2:ℕ),
    Taske724d7d203de1af512de02c5_conv_bv_aux_logpow (1/2) 4 (by norm_num)] with x hth hx hpow
  let z := Nat.nthRoot 8192 x
  have hzT : max 2 T≤z := (Nat.le_nthRoot_iff (by decide : 8192≠0)).mpr hth
  have hz : 2≤z := (le_max_left ..).trans hzT
  have hzp : 1≤z := by omega
  have hzx : z^8192≤x := Nat.pow_nthRoot_le (n:=8192) (a:=x) (.inl (by decide : (8192:ℕ)≠0))
  have hpowz {d : ℕ} (hd : d≤8192) : z^d≤x := (Nat.pow_le_pow_right (by omega) hd).trans hzx
  have hzsq : 2*z≤z^2 := by simpa only [pow_two] using Nat.mul_le_mul_right z hz
  have hzhalf : z≤x/2 := by have := hzsq.trans (hpowz (by decide : 2≤8192)); omega
  have hx0 : (0:ℝ)<x := by exact_mod_cast (by omega : 0<x)
  have hcut : z<Taske724d7d203de1af512de02c5_z x := by
    by_contra! he
    have hr := (Nat.le_ceil ((x:ℝ)^(1/8:ℝ))).trans (show ((Taske724d7d203de1af512de02c5_z x:ℕ):ℝ)≤z by exact_mod_cast he)
    have hh := pow_le_pow_left₀ (Real.rpow_nonneg hx0.le _) hr 8
    rw [←Real.rpow_natCast,←Real.rpow_mul hx0.le,show (1/8:ℝ)*(8:ℕ)=1 by norm_num,Real.rpow_one] at hh
    have hlt := (Nat.pow_lt_pow_right (a:=z) (by omega : 1<z) (by decide : 8<8192)).trans_le hzx
    exact (not_le_of_gt hlt) (by exact_mod_cast hh)
  have hxl : (x:ℝ)≤(z:ℝ)^16384 := by
    have hh := Nat.lt_pow_nthRoot_add_one (by decide : 8192≠0) x
    have hz' : z+1≤z^2 := by omega
    have he := Nat.pow_le_pow_left hz' 8192
    rw [←pow_mul] at he
    exact_mod_cast (hh.le.trans he)
  have hlog := Real.log_le_log hx0 hxl
  rw [Real.log_pow] at hlog
  change Real.log (x:ℝ)≤16384*Real.log (z:ℝ) at hlog
  let V := ∏ p ∈ Nat.primesLE z, (1-(p:ℝ)⁻¹)
  have hV0 : 0≤V := prod_nonneg fun p hp => sub_nonneg.mpr (inv_le_one_of_one_le₀
    (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos))
  have hVL : V*Real.log (x:ℝ)≤16384*B := by
    have h := hT z ((le_max_right ..).trans hzT)
    change V*Real.log (z:ℝ)≤B at h
    linarith only [h,mul_le_mul_of_nonneg_left hlog hV0]
  have hL : 0≤Real.log (x:ℝ) := Real.log_natCast_nonneg _
  have hmain := pow_le_pow_left₀ (mul_nonneg hV0 hL) hVL 4
  rw [mul_pow] at hmain
  have herr : ((z:ℝ)^1616)^2*(Real.log (x:ℝ))^4 ≤ x := by
    have hsq : (((z:ℝ)^1616)^2)^2≤x := by
      rw [←pow_mul,←pow_mul]; exact_mod_cast hpowz (by decide : 1616*2*2≤8192)
    have hs : ((z:ℝ)^1616)^2 ≤ Real.sqrt x := (Real.le_sqrt (by positivity) hx0.le).mpr hsq
    change (Real.log (x:ℝ))^(4:ℝ) ≤ (x:ℝ)^(1/2:ℝ) at hpow
    rw [show (4:ℝ)=(4:ℕ) by norm_num, Real.rpow_natCast,←Real.sqrt_eq_rpow] at hpow
    exact (mul_le_mul hs hpow (by positivity) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hx0.le)
  refine ⟨hz,hzhalf,hcut,?_⟩
  intro Y hY n hn h6
  let W := primeFactorWeight (2*n*(n+2)*(n+4))
  have hW : 1≤W^8 := one_le_pow₀ (factor_weight_one _)
  have hW0 : 0≤W^8 := zero_le_one.trans hW
  have hn0 : 0<n := by rw [natMod_library] at h6; omega
  have h₁ := four_form_sieve_upper hz h6
  have h₂ := four_root_euler_upper (z:=z) hn0 h6
  change _ ≤ V^4*W^8 at h₂
  have hnx : ((n+1:ℕ):ℝ)≤3*Y := by exact_mod_cast (show n+1≤3*Y by omega)
  let L := (Real.log (x:ℝ))^4
  let G := Real.exp (brunLoss 200)
  have hComb : ((n+1:ℕ):ℝ)*(V^4*W^8)*G*L ≤ 3*Y*(16384*B)^4*G*W^8 := calc
    _ = ((n+1:ℕ):ℝ)*(V^4*L)*G*W^8 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul hnx hmain (mul_nonneg (pow_nonneg hV0 _) (by dsimp only [L]; positivity)) (by positivity))
      (Real.exp_pos _).le) hW0
  have hu := mul_le_mul_of_nonneg_right h₂ (show 0≤((n+1:ℕ):ℝ)*G*L by
    dsimp only [G,L]; positivity)
  have h₃ := mul_le_mul_of_nonneg_right h₁ (show 0≤L by dsimp only [L]; positivity)
  change _ ≤ (((n+1:ℕ):ℝ)*_*G+_)*L at h₃
  change _*L≤x at herr
  change _*L≤C*Y*W^8
  dsimp only [C]
  change _ ≤ (3*(16384*B)^4*G+1)*Y*W^8
  linarith only [h₃,hu,hComb,herr,show (x:ℝ)≤Y by exact_mod_cast hY,mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg Y)]

theorem chen_pair_pointwise : ∃ C : ℝ, 0<C ∧ ∀ᶠ x : ℕ in Filter.atTop,
    ∀ n≤2*x, ((dyadicChenPairs x n).card:ℝ)*(Real.log (x:ℝ))^4 ≤
      C*x*(primeFactorWeight (2*n*(n+2)*(n+4)))^8 := by
  classical
  obtain ⟨C,hC,h⟩ := four_form_at_power_cutoff
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with x hx
  intro n hn
  let z := Nat.nthRoot 8192 x
  obtain ⟨_,hzx,hcut,hcap⟩ := hx
  by_cases hp : 0<(dyadicChenPairs x n).card
  · have h6 := (chen_pair_sound hp).1
    have hsub : (dyadicChenPairs x n).card≤(fourFormFiber n z).card := by
      apply card_le_card_of_injOn Prod.fst
      · rintro ⟨a,b⟩ hab
        obtain ⟨ht,he⟩ := mem_filter.mp hab
        obtain ⟨ha,hb⟩ := mem_product.mp ht
        exact rough_pair_mem_four_form he (fun _ hl => rough_dyadic_avoids hzx hcut ha hl)
          (fun _ hl => rough_dyadic_avoids hzx hcut hb hl)
      · rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd hac
        have h₁ := (mem_filter.mp hab).2
        have h₂ := (mem_filter.mp hcd).2
        dsimp only at h₁ h₂ hac
        exact Prod.ext hac (by omega)
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsub) (by positivity)).trans (hcap x le_rfl n hn h6)
  · rw [Nat.eq_zero_of_not_pos hp,Nat.cast_zero,zero_mul]
    exact mul_nonneg (mul_nonneg hC.le (Nat.cast_nonneg _)) (pow_nonneg (zero_le_one.trans (factor_weight_one _)) _)


-- A uniform second moment for the actual representation counts.
-- Both shifts p+2 are sifted. Each target window may start independently.
theorem chen_pair_short_second_moment : ∃ K : ℝ, 0<K ∧ ∀ᶠ x : ℕ in Filter.atTop,
    ∀ A H : ℕ, x≤A → A≤2*x → x≤H^2 → H≤x →
      (∑ n ∈ Icc A (A+H), (((dyadicChenPairs x n).card:ℝ)*(Real.log (x:ℝ))^4)^2) ≤
        K*H*(x:ℝ)^2 := by
  classical
  obtain ⟨C,hC,hbound⟩ := chen_pair_pointwise
  obtain ⟨D,hD,hfactor⟩ := prime_factor_moment_in_window 48
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.mp hfactor
  let w := primeFactorWeight
  have hw (m : ℕ) : 0<w m := zero_lt_one.trans_le (factor_weight_one m)
  refine ⟨3*D*C^2*(w 2)^16,by have := hw 2; positivity,?_⟩
  filter_upwards [hbound,Filter.eventually_ge_atTop (max T 4)] with x hbound hx
  intro A H hxA hAx hxH hHx
  let I := Icc A (A+H)
  have hshift (u : ℕ) (hu : u≤4) : (∑ n ∈ I, (w (n+u))^48) ≤ D*H := by
    have hsu : T≤A+H+u := by omega
    have hsize : A+H+u≤4*H^2 := by omega
    have h := hT (A+H+u) hsu (A+u) H (by omega) hsize
    dsimp only [I]
    rw [←image_add_right_Icc A (A+H) u, sum_image
      (fun a _ b _ hh => Nat.add_right_cancel hh)] at h
    exact h
  have hpt (n : ℕ) (hn : n∈I) :
      (((dyadicChenPairs x n).card:ℝ)*(Real.log (x:ℝ))^4)^2 ≤
      ((C*x)^2*(w 2)^16)*((w n)^48+(w (n+2))^48+(w (n+4))^48) := by
    have hni := mem_Icc.mp hn
    have hn0 : 0<n := by omega
    by_cases hn' : n≤2*x
    · have h := pow_le_pow_left₀ (by positivity) (hbound n hn') 2
      rw [mul_pow (C*(x:ℝ)) _,←pow_mul (primeFactorWeight _) 8 2] at h
      have hsh := mul_le_mul_of_nonneg_left (four_factor_to_shifts hn0) (sq_nonneg (C*x))
      change _ ≤ (C*x)^2*((w 2)^16*_) at hsh
      exact (h.trans hsh).trans_eq (by ring)
    · have hz : (dyadicChenPairs x n).card=0 := by
        by_contra! h
        obtain ⟨⟨a,b⟩,hab⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
        obtain ⟨ht,he⟩ := mem_filter.mp hab
        obtain ⟨ha,hb⟩ := mem_product.mp ht
        have h₁ := (mem_Ioc.mp (mem_roughChenPrimes.mp ha).1).2
        have h₂ := (mem_Ioc.mp (mem_roughChenPrimes.mp hb).1).2
        change a+b=n at he
        omega
      rw [hz,Nat.cast_zero,zero_mul,zero_pow (by decide)]
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (hw _).le _))
        (add_nonneg (add_nonneg (pow_nonneg (hw _).le _) (pow_nonneg (hw _).le _)) (pow_nonneg (hw _).le _))
  have hsum := sum_le_sum hpt
  rw [←mul_sum,sum_add_distrib,sum_add_distrib] at hsum
  have h0 := hshift 0 (by decide)
  simp only [Nat.add_zero] at h0
  have haug := add_le_add (add_le_add h0 (hshift 2 (by decide))) (hshift 4 (by decide))
  have hcoef : 0≤(C*(x:ℝ))^2*(w 2)^16 := mul_nonneg (sq_nonneg _) (pow_nonneg (hw _).le _)
  exact hsum.trans ((mul_le_mul_of_nonneg_left haug hcoef).trans_eq (by ring))

-- A local second moment and the dyadic Chen count force a positive proportion
-- of targets with the expected order of magnitude of genuine representations.
theorem chen_positive_rich_density : ∃ c d : ℝ, 0<c ∧ 0<d ∧ ∀ᶠ x : ℕ in Filter.atTop,
    c*x ≤ (((Icc x (2*x)).filter (fun n =>
      d*x ≤ ((dyadicChenPairs x n).card:ℝ)*(Real.log (x:ℝ))^4)).card:ℝ) := by
  classical
  obtain ⟨a,ha,hpr⟩ := chen_forward_dyadic_count
  obtain ⟨K,hK,henergy⟩ := chen_pair_short_second_moment
  let d := a^2/4
  let c := (a^2/2)^2/K
  have hcp : 0<c := by dsimp only [c]; positivity
  have hdp : 0<d := by dsimp only [d]; positivity
  refine ⟨c,d,hcp,hdp,?_⟩
  filter_upwards [hpr,henergy,Filter.eventually_ge_atTop (2:ℕ)] with x hpr henergy hx
  have hx0 : (0:ℝ)<x := by exact_mod_cast (by omega : 0<x)
  let I := Icc x (2*x)
  let L := (Real.log (x:ℝ))^4
  let F (n : ℕ) := ((dyadicChenPairs x n).card:ℝ)*L
  let R := I.filter (fun n => d*x ≤ F n)
  have hF (n : ℕ) : 0≤F n := mul_nonneg (Nat.cast_nonneg _) (by dsimp only [L]; positivity)
  have hmass : (a*x)^2 ≤ ∑ n ∈ I, F n := by
    have hsq := pow_le_pow_left₀ (mul_nonneg ha.le hx0.le) hpr 2
    have hnat : ((roughChenPrimes x).card:ℝ)^2=∑ n ∈ I, ((dyadicChenPairs x n).card:ℝ) := by
      dsimp only [I]; exact_mod_cast chen_pair_mass x
    rw [mul_pow ((roughChenPrimes x).card:ℝ) _,hnat,←pow_mul (Real.log (x:ℝ)) 2 2] at hsq
    dsimp only [F]; rw [←sum_mul]
    exact hsq
  have hhigh := henergy x x le_rfl (by omega) (by nlinarith only [hx,Nat.mul_le_mul_right x hx]) le_rfl
  rw [show x+x=2*x by omega] at hhigh
  change (∑ n ∈ I, F n^2) ≤ K*x*(x:ℝ)^2 at hhigh
  have hsize : (I.card:ℝ)≤2*x := by exact_mod_cast (show I.card≤2*x by dsimp only [I]; rw [Nat.card_Icc]; omega)
  let B := I.filter (fun n => ¬d*x≤F n)
  have hb : (∑ n ∈ B,F n) ≤ (2*(x:ℝ))*(d*x) := calc
    _ ≤ ∑ _ ∈ B, d*(x:ℝ) := sum_le_sum fun n hn => le_of_not_ge (mem_filter.mp hn).2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ((show (B.card:ℝ)≤I.card by exact_mod_cast card_filter_le ..).trans hsize)
        (mul_nonneg hdp.le hx0.le)
  have hsplit : (∑ n ∈ R,F n)+(∑ n ∈ B,F n)=∑ n ∈ I,F n := sum_filter_add_sum_filter_not _ _ _
  have hlow : a^2/2*(x:ℝ)^2 ≤ ∑ n ∈ R,F n := by
    dsimp only [d] at hb; linarith only [hmass,hb,hsplit]
  have hCs := sq_sum_le_card_mul_sum_sq (s:=R) (f:=F)
  have hE := (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => sq_nonneg (F n)) :
    (∑ n ∈ R,F n^2) ≤ ∑ n ∈ I,F n^2).trans hhigh
  have hh := (pow_le_pow_left₀ (by positivity) hlow 2).trans
    (hCs.trans (mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg R.card)))
  change c*x≤(R.card:ℝ)
  have hcK : c*K=(a^2/2)^2 := div_mul_cancel₀ _ hK.ne'
  apply le_of_mul_le_mul_right (a:=K*(x:ℝ)^3) _ (by positivity)
  calc c*x*(K*(x:ℝ)^3) = c*K*(x:ℝ)^4 := by ring
       _ = _ := by rw [hcK]; ring
       _ ≤ _ := hh
       _ = _ := by ring

theorem chen_positive_fraction_windows : ∃ a d : ℝ, 0<a ∧ 0<d ∧ ∀ᶠ x : ℕ in Filter.atTop,
    ∀ H : ℕ, 0<H → H≤x →
      let rich := (Icc x (2*x)).filter (fun n =>
        d*x ≤ ((dyadicChenPairs x n).card:ℝ)*(Real.log (x:ℝ))^4)
      let windows := (range (x/H+1)).filter fun j =>
        a*H ≤ ((rich.filter (fun n => x+j*H≤n ∧ n<x+(j+1)*H)).card:ℝ)
      a*x ≤ (windows.card:ℝ)*H := by
  classical
  obtain ⟨c,d,hc,hd,hdense⟩ := chen_positive_rich_density
  refine ⟨c/8,d,by positivity,hd,?_⟩
  filter_upwards [hdense] with x hx
  intro H hH hHx rich windows
  have hxp : (0:ℝ)<x := by exact_mod_cast hH.trans_le hHx
  have hh := rich_target_blocks x H hH hHx rich (filter_subset _ _) (c*x)
    (mul_nonneg hc.le hxp.le) (by change c*x≤(rich.card:ℝ) at hx; linarith only [hx,Nat.cast_nonneg rich.card (α:=ℝ)])
  have he : c*x*H/(8*x)=c/8*H := by field_simp [hxp.ne']
  rw [he] at hh
  change c*x≤4*(windows.card:ℝ)*H at hh
  linarith only [hh,mul_nonneg (Nat.cast_nonneg windows.card (α:=ℝ)) (Nat.cast_nonneg H)]

-- The centered dyadic interval leaves room for both summands at every target.
private theorem balanced_overlap {X H n : ℕ} (hH : H≤X/4) (hn : n∈Icc X (X+H)) :
    let d := 3*X/4
    X/4-2 ≤ (((Ioc (d/2) d).filter (fun p => p≤n ∧ n-p∈Ioc (d/2) d)).card) := by
  intro d
  obtain ⟨hl,hu⟩ := mem_Icc.mp hn
  let I := Icc (max (d/2+1) (n-d)) (min d (n-(d/2+1)))
  have hs : I ⊆ (Ioc (d/2) d).filter (fun p => p≤n ∧ n-p∈Ioc (d/2) d) := by
    intro p hp
    obtain ⟨hlo,hup⟩ := mem_Icc.mp hp
    rw [max_le_iff] at hlo; rw [le_min_iff] at hup
    apply mem_filter.mpr
    exact ⟨mem_Ioc.mpr ⟨by omega,hup.1⟩,by dsimp only [d] at *; omega,mem_Ioc.mpr ⟨by dsimp only [d] at *; omega,by omega⟩⟩
  apply le_trans _ (card_le_card hs)
  dsimp only [I,d]
  rw [Nat.card_Icc]
  omega

private def dyadicClasses (J d : ℕ) : Finset (ZMod J) := by
  classical exact (roughChenPrimes d).image (fun p : ℕ => (p:ZMod J))

private noncomputable def dyadicCycle (J d : ℕ) (k : ZMod J) : ℂ :=
  if k∈dyadicClasses J d then 1 else 0

private theorem dyadicClasses_spec {J d : ℕ} [NeZero J] (hd : d<J) (k : ZMod J) :
    k∈dyadicClasses J d ↔ k.val∈roughChenPrimes d := by
  constructor
  · rintro hk
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
    have h := (mem_Ioc.mp (mem_roughChenPrimes.mp hp).1).2.trans_lt hd
    rwa [ZMod.val_natCast_of_lt h]
  · intro h
    exact mem_image.mpr ⟨k.val,h,ZMod.natCast_zmod_val k⟩

private theorem dyadicClasses_card {J d : ℕ} [NeZero J] (hd : d<J) :
    (dyadicClasses J d).card = (roughChenPrimes d).card := by
  apply Finset.card_image_iff.mpr
  intro a ha b hb he
  have h₁ := (mem_Ioc.mp (mem_roughChenPrimes.mp ha).1).2.trans_lt hd
  have h₂ := (mem_Ioc.mp (mem_roughChenPrimes.mp hb).1).2.trans_lt hd
  simpa only [ZMod.val_natCast_of_lt h₁,ZMod.val_natCast_of_lt h₂] using congrArg ZMod.val he

private theorem dyadicCycle_exact {J d n : ℕ} [NeZero J] (hd : 2*d<J) (hn : n<J) :
    targetConvolution (dyadicCycle J d) (dyadicCycle J d) (n:ZMod J) =
      ((dyadicChenPairs d n).card:ℂ) := by
  classical
  let C := dyadicClasses J d
  let Q := (univ : Finset (ZMod J)).filter (fun k => k∈C ∧ (n:ZMod J)-k∈C)
  have hcard : Q.card=(dyadicChenPairs d n).card := by
    apply Finset.card_nbij' (fun k : ZMod J => (k.val,((n:ZMod J)-k).val)) (fun t : ℕ×ℕ => (t.1:ZMod J))
    · intro k hk
      obtain ⟨ha,hb⟩ := (mem_filter.mp hk).2
      have hap := (dyadicClasses_spec (by omega : d<J) k).mp ha
      have hbp := (dyadicClasses_spec (by omega : d<J) _).mp hb
      have h₁ := (mem_Ioc.mp (mem_roughChenPrimes.mp hap).1).2
      have h₂ := (mem_Ioc.mp (mem_roughChenPrimes.mp hbp).1).2
      have he : ((k.val+((n:ZMod J)-k).val:ℕ):ZMod J)=(n:ZMod J) := by
        push_cast; simp
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hap,hbp⟩,by
        simpa only [ZMod.val_natCast_of_lt (by omega : k.val+((n:ZMod J)-k).val<J),ZMod.val_natCast_of_lt hn] using congrArg ZMod.val he⟩
    · rintro ⟨a,b⟩ hab
      obtain ⟨ht,he⟩ := mem_filter.mp hab
      obtain ⟨ha,hb⟩ := mem_product.mp ht
      change a+b=n at he
      have hh : (n:ZMod J)-(a:ZMod J)=(b:ZMod J) := by rw [←he,Nat.cast_add]; abel
      exact mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨a,ha,rfl⟩,hh ▸ mem_image.mpr ⟨b,hb,rfl⟩⟩
    · intro k _
      exact ZMod.natCast_zmod_val k
    · rintro ⟨a,b⟩ hab
      obtain ⟨ht,he⟩ := mem_filter.mp hab
      obtain ⟨ha,hb⟩ := mem_product.mp ht
      have h₁ := (mem_Ioc.mp (mem_roughChenPrimes.mp ha).1).2
      have h₂ := (mem_Ioc.mp (mem_roughChenPrimes.mp hb).1).2
      change a+b=n at he
      have hh : (n:ZMod J)-(a:ZMod J)=(b:ZMod J) := by rw [←he,Nat.cast_add]; abel
      exact Prod.ext (ZMod.val_natCast_of_lt (by omega)) (by dsimp; rw [hh,ZMod.val_natCast_of_lt (by omega)])
  have hsum : targetConvolution (dyadicCycle J d) (dyadicCycle J d) (n:ZMod J) = (Q.card:ℂ) := by
    change (∑ k : ZMod J,(if k∈C then (1:ℂ) else 0)*(if (n:ZMod J)-k∈C then 1 else 0))=_
    rw [←Finset.sum_boole]
    apply sum_congr rfl
    intro k _
    split_ifs <;> simp_all
  rw [hsum,hcard]

private theorem dyadic_rational_mass {J d : ℕ} [NeZero J] (hd : d<J) (a : ZMod 6) :
    residueMass (fun k : ZMod J => if k∈dyadicClasses J d then 1 else 0) a =
      if a=5 then ((roughChenPrimes d).card:ℝ) else 0 := by
  classical
  let C := dyadicClasses J d
  have hmod {k : ZMod J} (hk : k∈C) : (k.val:ZMod 6)=5 := by
    apply ZMod.val_injective 6
    rw [ZMod.val_natCast]
    exact (mem_roughChenPrimes.mp ((dyadicClasses_spec hd k).mp hk)).2.1
  let f (k : ZMod J) : ℝ := if k∈C then 1 else 0
  have hpt (k : ZMod J) :
      (if (k.val:ZMod 6)=a then f k else (0:ℝ)) = if a=5 then f k else 0 := by
    by_cases hk : k∈C
    · rw [hmod hk]
      by_cases ha : a=5
      · subst a; rfl
      · simp only [ha,Ne.symm ha,↓reduceIte]
    · simp [f,hk]
  change (∑ k : ZMod J, if (k.val:ZMod 6)=a then f k else 0)=_
  simp_rw [hpt]
  by_cases h : a=5
  · simp only [h,↓reduceIte,f,Finset.sum_boole,filter_mem_eq_inter,univ_inter,C,dyadicClasses_card hd]
  · simp [h]

private theorem dyadic_sixth_exact {J d n : ℕ} [NeZero J] (h6 : 6∣J) (hd : d<J)
    (hn : Nat.mod n 6=4) :
    let f := dyadicCycle J d
    let keep := univ.image (fun b : ZMod 6 => ((J/6*b.val:ℕ):ZMod J))
    freqPart keep (targetConvolution f f) (n:ZMod J) = 6*((roughChenPrimes d).card:ℂ)^2/(J:ℂ) := by
  classical
  intro f keep
  let g (k : ZMod J) : ℝ := if k∈dyadicClasses J d then 1 else 0
  let B (a : ZMod 6) : ℂ := (residueMass g a:ℂ)
  have hf : (fun k => (g k:ℂ))=f := by
    funext k; dsimp only [g,f,dyadicCycle]; split <;> norm_num
  have hB (a : ZMod 6) : B a=if a=5 then ((roughChenPrimes d).card:ℂ) else 0 := by
    dsimp only [B,g]; rw [dyadic_rational_mass hd]; split <;> norm_num
  have hF (b : ZMod 6) : ZMod.dft f ((J/6*b.val:ℕ):ZMod J)=ZMod.dft B b := by
    rw [←hf]; exact rational_frequency h6 g b
  have hinv := congrFun (ZMod.dft.symm_apply_apply (targetConvolution B B)) (n:ZMod 6)
  rw [ZMod.invDFT_apply] at hinv
  simp only [smul_eq_mul,target_dft,←sq] at hinv
  have hn' : (n:ZMod 6)=4 := by apply ZMod.val_injective 6; rw [ZMod.val_natCast]; exact hn
  have hc : targetConvolution B B (n:ZMod 6)=((roughChenPrimes d).card:ℂ)^2 := by
    rw [hn',targetConvolution]
    rw [Finset.sum_eq_single (5:ZMod 6)]
    · rw [show (4:ZMod 6)-5=5 by decide,hB]
      simp [sq]
    · intro b _ hb
      simp only [hB b,hb,↓reduceIte,zero_mul]
    · simp
  rw [sixthProjection h6 f n]
  simp_rw [hF]
  rw [←hc,←hinv]
  push_cast
  ring

-- At this scale the six rational modes have exactly the same value for every
-- permitted target, and their mass comes from summands in a centered interval.
private theorem centered_main_floor : ∃ c : ℝ, 0<c ∧ ∀ᶠ X : ℕ in Filter.atTop,
    ∀ H : ℕ, H≤X/4 →
      let d := 3*X/4
      let J := 96*(X+H+1)
      let M := 6*((roughChenPrimes d).card:ℝ)^2/(J:ℝ)
      c*X ≤ M*(Real.log (X:ℝ))^4 := by
  obtain ⟨a,ha,hcnt⟩ := chen_forward_dyadic_count
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.mp hcnt
  refine ⟨a^2/128,by positivity,?_⟩
  filter_upwards [Filter.eventually_ge_atTop (2*T+8)] with X hx
  intro H hH d J M
  have hd : T≤d := by dsimp only [d]; omega
  have hcnt := hT d hd
  have hd2 : 2≤d := by dsimp only [d]; omega
  have hdx : d≤X := by dsimp only [d]; omega
  have hxd : (X:ℝ)≤2*d := by exact_mod_cast (show X≤2*d by dsimp only [d]; omega)
  have hJp : (0:ℝ)<J := by exact_mod_cast (show 0<J by dsimp only [J]; omega)
  have hJ : (J:ℝ)≤192*X := by exact_mod_cast (show J≤192*X by dsimp only [J]; omega)
  let P : ℝ := (roughChenPrimes d).card
  have hdxr : (d:ℝ)≤(X:ℝ) := by exact_mod_cast hdx
  have hL := pow_le_pow_left₀ (Real.log_natCast_nonneg d)
    (Real.log_le_log (by exact_mod_cast (show 0<d by omega)) hdxr) 2
  have hP : a/2*X ≤ P*(Real.log (X:ℝ))^2 := calc
    _ ≤ a*d := by linarith only [mul_le_mul_of_nonneg_left hxd ha.le]
    _ ≤ _ := hcnt.trans (mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg _))
  have hsq := pow_le_pow_left₀ (by positivity) hP 2
  change a^2/128*X ≤ (6*P^2/J)*(Real.log (X:ℝ))^4
  conv_rhs => rw [div_mul_eq_mul_div]
  rw [le_div_iff₀ hJp]
  have hu := mul_le_mul_of_nonneg_left hJ (show 0≤a^2/128*(X:ℝ) by positivity)
  linarith only [hu,hsq]

private theorem centered_pair_energy : ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in Filter.atTop,
    ∀ H : ℕ, X≤H^2 → H≤X/4 →
      let d := 3*X/4
      (∑ n ∈ Icc X (X+H), (((dyadicChenPairs d n).card:ℝ)*(Real.log (X:ℝ))^4)^2) ≤ C*H*(X:ℝ)^2 := by
  obtain ⟨K,hK,hwin⟩ := chen_pair_short_second_moment
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.mp hwin
  refine ⟨256*K,by positivity,?_⟩
  filter_upwards [Filter.eventually_ge_atTop (2*T+8)] with X hx
  intro H hH hHx d
  have htd : T≤d := by dsimp only [d]; omega
  have hd : 2≤d := by dsimp only [d]; omega
  have hdx : d≤X := by dsimp only [d]; omega
  have hxd : X≤2*d := by dsimp only [d]; omega
  have hmass := hT d htd X H hdx hxd (hdx.trans hH) (by dsimp only [d]; omega)
  have hsq : (X:ℝ)≤(d:ℝ)^2 := by exact_mod_cast (show X≤d^2 by nlinarith only [hxd,Nat.mul_le_mul_right d hd])
  have hlog := Real.log_le_log (by exact_mod_cast (show 0<X by omega)) hsq
  rw [Real.log_pow] at hlog
  change Real.log (X:ℝ)≤2*Real.log (d:ℝ) at hlog
  have h8 := pow_le_pow_left₀ (Real.log_natCast_nonneg X) hlog 8
  rw [mul_pow] at h8
  have hp (n : ℕ) : (((dyadicChenPairs d n).card:ℝ)*(Real.log (X:ℝ))^4)^2 ≤
      256*(((dyadicChenPairs d n).card:ℝ)*(Real.log (d:ℝ))^4)^2 := by
    linarith only [mul_le_mul_of_nonneg_left h8 (sq_nonneg ((dyadicChenPairs d n).card:ℝ))]
  have hh := Finset.sum_le_sum (s:=Icc X (X+H)) (fun n _ => hp n)
  rw [←Finset.mul_sum] at hh
  have hr := pow_le_pow_left₀ (Nat.cast_nonneg d (α:=ℝ)) (show (d:ℝ)≤X by exact_mod_cast hdx) 2
  exact hh.trans (by linarith only [hmass,mul_le_mul_of_nonneg_left hr (mul_nonneg hK.le (Nat.cast_nonneg H))])

theorem chen_centered_window_spectrum : ∃ a C : ℝ, 0<a ∧ 0<C ∧ ∀ᶠ X : ℕ in Filter.atTop,
    ∀ H : ℕ, X≤H^2 → H≤X/4 →
      let U := X+H
      let d := 3*X/4
      let J := 96*(U+1)
      let K := U/H+1
      letI : NeZero J := ⟨by dsimp only [J]; omega⟩
      let f := dyadicCycle J d
      let M := 6*((roughChenPrimes d).card:ℝ)^2/(J:ℝ)
      let keep := univ.image (fun b : ZMod 6 => ((J/6*b.val:ℕ):ZMod J))
      a*X ≤ M*(Real.log (X:ℝ))^4 ∧
      (∑ n ∈ Icc X U, (((dyadicChenPairs d n).card:ℝ)*(Real.log (X:ℝ))^4)^2) ≤ C*H*(X:ℝ)^2 ∧
      (∀ n ∈ Icc X U, X/4-2 ≤ (((Ioc (d/2) d).filter (fun p => p≤n ∧ n-p∈Ioc (d/2) d)).card)) ∧
      ∃ S : Finset (ZMod J), (S.card:ℝ) ≤ (U:ℝ)^(1/4:ℝ) ∧
        let off := freqPart (S.biUnion (frequencyBand K) \ keep) (targetConvolution f f)
        let bad := (Icc X U).filter (fun n : ℕ => Nat.mod n 6=4 ∧ (J:ℝ) <
          ‖((dyadicChenPairs d n).card:ℂ)-((M:ℂ)+off (n:ZMod J))‖*(U:ℝ)^(1/16:ℝ))
        (bad.card:ℝ)*(U:ℝ)^(1/8:ℝ) ≤ 384*H := by
  classical
  obtain ⟨a,ha,hmain⟩ := centered_main_floor
  obtain ⟨C,hC,henergy⟩ := centered_pair_energy
  refine ⟨a,C,ha,hC,?_⟩
  filter_upwards [hmain,henergy,Filter.eventually_ge_atTop (8:ℕ)] with X hmain henergy hx
  intro H hsq hHx U d J K f M keep
  let inst : NeZero J := ⟨by dsimp only [J]; omega⟩
  have hH : 0<H := by
    by_contra! hh
    have he : H=0 := by omega
    have hz : X≤0 := by simpa only [he,zero_pow (by decide : (2:ℕ)≠0)] using hsq
    omega
  have hd : d≤X := by dsimp only [d]; omega
  have hU : U<J := by dsimp only [J]; omega
  have hJd : 2*d<J := by dsimp only [J,U]; omega
  have h6 : 6∣J := ⟨16*(U+1),by dsimp only [J]; ring⟩
  have hu : 0<(U:ℝ) := by exact_mod_cast (show 0<U by dsimp only [U]; omega)
  let s := (U:ℝ)^(1/16:ℝ)
  have hs : 0<s := Real.rpow_pos_of_pos hu _
  have hK : 0<K := Nat.succ_pos _
  have hKH : K*H≤2*U := by
    have h := Nat.div_mul_le_self U H
    have hle : H≤U := by dsimp only [U]; omega
    dsimp only [K]; rw [Nat.add_mul,Nat.one_mul]; omega
  have htop : U+1≤K*H := by
    have h := Nat.mod_add_div U H
    rw [Nat.mul_comm H (U/H)] at h
    have hr := Nat.mod_lt U hH
    dsimp only [K]; rw [Nat.add_mul,Nat.one_mul]; omega
  have hKJ : K≤J := (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left K hH : K≤K*H).trans (by dsimp only [J]; omega)
  have hw : 16*H*K≤J := by rw [show 16*H*K=16*(K*H) by ring]; dsimp only [J]; omega
  have hf (k : ZMod J) : ‖f k‖≤1 := by dsimp only [f,dyadicCycle]; split <;> simp
  obtain ⟨S,hS,h⟩ := square_spectral_bands K hK hKJ keep f hf s hs
  have h4 : s^4=(U:ℝ)^(1/4:ℝ) := by dsimp only [s]; rw [←Real.rpow_natCast,←Real.rpow_mul hu.le]; norm_num
  have h2 : s^2=(U:ℝ)^(1/8:ℝ) := by dsimp only [s]; rw [←Real.rpow_natCast,←Real.rpow_mul hu.le]; norm_num
  refine ⟨hmain H hHx,henergy H hsq hHx,fun n hn => balanced_overlap hHx hn,S,hS.trans_eq h4,?_⟩
  intro off bad
  let F := targetConvolution f f
  let P := freqPart (S.biUnion (frequencyBand K) ∪ keep) F
  let B := (Icc X U).filter (fun n : ℕ => (J:ℝ)<‖F (n:ZMod J)-P (n:ZMod J)‖*s)
  have hb : (B.card:ℝ)*K*s^2 ≤ 4*J := h X H hw hU
  have hsub : bad ⊆ B := by
    intro n hn
    obtain ⟨hi,hm,hbound⟩ := mem_filter.mp hn
    have hnJ := (mem_Icc.mp hi).2.trans_lt hU
    have hex : F (n:ZMod J)=((dyadicChenPairs d n).card:ℂ) := dyadicCycle_exact hJd hnJ
    have hbase : freqPart keep F (n:ZMod J)=(M:ℂ) := by
      rw [dyadic_sixth_exact h6 (by omega : d<J) hm]
      dsimp only [M]; push_cast; rfl
    have hoff : P (n:ZMod J)-freqPart keep F (n:ZMod J)=off (n:ZMod J) :=
      congrFun (freqPart_union_sub (S.biUnion (frequencyBand K)) keep F) (n:ZMod J)
    have hval : P (n:ZMod J)=(M:ℂ)+off (n:ZMod J) := by rw [hbase] at hoff; linear_combination hoff
    exact mem_filter.mpr ⟨hi,by rw [hex,hval]; exact hbound⟩
  have hcnt : (bad.card:ℝ) ≤ B.card := by exact_mod_cast card_le_card hsub
  have hscale : (U:ℝ)+1≤K*(H:ℝ) := by exact_mod_cast htop
  have hj : (J:ℝ)=96*((U:ℝ)+1) := by dsimp only [J]; push_cast; rfl
  rw [←h2]
  apply le_of_mul_le_mul_right (a:=(K:ℝ)) _ (by exact_mod_cast hK)
  linarith only [hb,mul_le_mul_of_nonneg_right hcnt (show 0≤(K:ℝ)*s^2 by positivity),hscale,hj]

-- The scale of the second summand depends on the first summand. This keeps all
-- the pairs inside the given target interval whenever 3 H exceeds X.
private def rowScale (X H b : ℕ) := 2*(X-H)+8*b

noncomputable def windowChenRows (X H b n : ℕ) : Finset ℕ := by
  classical
  exact (roughChenPrimes (rowScale X H b)).filter fun q =>
    q≤n ∧ n-q∈roughChenPrimes (X+H-q)

private theorem row_geometry {X H b q : ℕ} (hH : H≤X) (hsl : X+16*b≤3*H)
    (hq : q∈roughChenPrimes (rowScale X H b)) :
    let e := X+H-q
    8*b≤e ∧ e≤2*X ∧ q≤X+H ∧
      ∀ p∈roughChenPrimes e, q+p∈Icc X (X+H) := by
  have hi := mem_Ioc.mp (mem_roughChenPrimes.mp hq).1
  dsimp only [rowScale] at hi
  intro e
  refine ⟨by dsimp only [e]; omega,by dsimp only [e]; omega,by omega,?_⟩
  intro p hp
  have hj := mem_Ioc.mp (mem_roughChenPrimes.mp hp).1
  dsimp only [e] at hj
  exact mem_Icc.mpr ⟨by omega,by omega⟩

private theorem row_mass {X H b : ℕ} (hH : H≤X) (hsl : X+16*b≤3*H) :
    (∑ n ∈ Icc X (X+H), ((windowChenRows X H b n).card:ℝ)) =
      ∑ q ∈ roughChenPrimes (rowScale X H b), ((roughChenPrimes (X+H-q)).card:ℝ) := by
  classical
  let I := Icc X (X+H)
  let Q := roughChenPrimes (rowScale X H b)
  have hf (q : ℕ) (hq : q∈Q) :
      (I.filter (fun n => q≤n ∧ n-q∈roughChenPrimes (X+H-q))).card =
        (roughChenPrimes (X+H-q)).card := by
    apply card_nbij' (fun n => n-q) (fun p => q+p)
    · intro n hn
      exact (mem_filter.mp hn).2.2
    · intro p hp
      exact mem_filter.mpr ⟨(row_geometry hH hsl hq).2.2.2 p hp,Nat.le_add_right q p,by simpa using hp⟩
    · intro n hn
      have hle := (mem_filter.mp hn).2.1
      change q+(n-q)=n
      omega
    · intro p _
      exact Nat.add_sub_cancel_left q p
  change (∑ n ∈ I, ((Q.filter (fun q => q≤n ∧ n-q∈roughChenPrimes (X+H-q))).card:ℝ)) = _
  simp_rw [card_filter,Nat.cast_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro q hq
  have h := congrArg (Nat.cast (R:=ℝ)) (hf q hq)
  simpa only [card_filter,Nat.cast_sum] using h

private theorem row_sound {X H b n q : ℕ} (hq : q∈windowChenRows X H b n) :
    Nat.mod n 6=4 ∧ ∃ p r : ℕ, chen p ∧ chen r ∧ p+r=n := by
  obtain ⟨ha,hle,hp⟩ := mem_filter.mp hq
  obtain ⟨_,ha6,hac,_⟩ := mem_roughChenPrimes.mp ha
  obtain ⟨_,hp6,hpc,_⟩ := mem_roughChenPrimes.mp hp
  have he : q+(n-q)=n := by omega
  refine ⟨?_,q,n-q,hac,hpc,he⟩
  simp only [natMod_library] at ha6 hp6 ⊢
  omega

theorem chen_wide_window_pair_mass : ∃ a : ℝ, 0<a ∧ ∀ᶠ b : ℕ in Filter.atTop,
    ∀ X H : ℕ, H≤X → X+16*b≤3*H →
      (a*b)^2 ≤ (∑ n ∈ Icc X (X+H), ((windowChenRows X H b n).card:ℝ)) *
        (Real.log ((2*X:ℕ):ℝ))^4 := by
  classical
  obtain ⟨a,ha,hpr⟩ := chen_forward_dyadic_count
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.mp hpr
  refine ⟨a,ha,?_⟩
  filter_upwards [Filter.eventually_ge_atTop (max 2 T)] with b hb
  intro X H hH hsl
  let d := rowScale X H b
  let Q := roughChenPrimes d
  let L := (Real.log ((2*X:ℕ):ℝ))^2
  have hL : 0≤L := sq_nonneg _
  have hbd : b≤d := by dsimp only [d,rowScale]; omega
  have hdx : d≤2*X := by dsimp only [d,rowScale]; omega
  have hcount (v : ℕ) (hv : b≤v) (hvx : v≤2*X) :
      a*b ≤ ((roughChenPrimes v).card:ℝ)*L := by
    have hp := hT v (by omega)
    have hv0 : (0:ℝ)<v := by exact_mod_cast (show 0<v by omega)
    have hl := Real.log_le_log hv0 (show (v:ℝ)≤((2*X:ℕ):ℝ) by exact_mod_cast hvx)
    exact (mul_le_mul_of_nonneg_left (show (b:ℝ)≤v by exact_mod_cast hv) ha.le).trans
      (hp.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_natCast_nonneg _) hl 2) (Nat.cast_nonneg _)))
  have hq (q : ℕ) (hq : q∈Q) := row_geometry hH hsl hq
  have hrow := sum_le_sum (s:=Q) (fun q h => hcount (X+H-q) (by have := (hq q h).1; omega) (hq q h).2.1)
  rw [sum_const,nsmul_eq_mul,←sum_mul] at hrow
  have hd := hcount d hbd hdx
  change a*b≤(Q.card:ℝ)*L at hd
  rw [row_mass hH hsl]
  calc (a*b)^2 = (a*b)*(a*b) := sq _
       _ ≤ (Q.card:ℝ)*L*(a*b) := mul_le_mul_of_nonneg_right hd (by positivity)
       _ = ((Q.card:ℝ)*(a*b))*L := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right hrow hL
       _ = _ := by dsimp only [Q,d,L]; ring

private theorem four_root_moment : ∃ D : ℝ, 0<D ∧ ∀ᶠ X : ℕ in atTop,
    ∀ H : ℕ, X≤H^2 → H≤X →
      (∑ n ∈ Icc X (X+H), (primeFactorWeight (2*n*(n+2)*(n+4)))^16) ≤ D*H := by
  classical
  obtain ⟨D,hD,hwin⟩ := prime_factor_moment_in_window 48
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.mp hwin
  let w := primeFactorWeight
  have hw : 0<w 2 := zero_lt_one.trans_le (factor_weight_one 2)
  refine ⟨3*D*(w 2)^16,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (max T 4)] with X hx
  intro H hsq hH
  let I := Icc X (X+H)
  have hshift (u : ℕ) (hu : u≤4) : (∑ n ∈ I, (w (n+u))^48) ≤ D*H := by
    have h := hT (X+H+u) (by omega) (X+u) H (by omega) (by omega)
    rw [←image_add_right_Icc X (X+H) u, sum_image
      (fun a _ b _ hh => Nat.add_right_cancel hh)] at h
    exact h
  have hsum := sum_le_sum (s:=I) (fun n hn =>
    four_factor_to_shifts (show 0<n by have := (mem_Icc.mp hn).1; omega))
  change (∑ n ∈ I, (w (2*n*(n+2)*(n+4)))^16) ≤
    ∑ n ∈ I, (w 2)^16*((w n)^48+(w (n+2))^48+(w (n+4))^48) at hsum
  rw [←mul_sum,sum_add_distrib,sum_add_distrib] at hsum
  have h0 := hshift 0 (by decide)
  simp only [Nat.add_zero] at h0
  have h := add_le_add (add_le_add h0 (hshift 2 (by decide))) (hshift 4 (by decide))
  exact hsum.trans ((mul_le_mul_of_nonneg_left h (pow_nonneg hw.le 16)).trans_eq (by ring))

private theorem row_mem_four_form {b X H n z q : ℕ} (hH : H≤X) (hsl : X+16*b≤3*H)
    (hzx : z≤b/2) (hcut : z<Taske724d7d203de1af512de02c5_z b)
    (hq : q∈windowChenRows X H b n) : q∈fourFormFiber n z := by
  obtain ⟨ha,hle,hp⟩ := mem_filter.mp hq
  have hbq : b≤rowScale X H b := by dsimp only [rowScale]; omega
  have hbp : b≤X+H-q := by have := (row_geometry hH hsl ha).1; omega
  have hz (v : ℕ) (hv : b≤v) : z<Taske724d7d203de1af512de02c5_z v := by
    apply hcut.trans_le
    exact Nat.ceil_mono (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hv) (by norm_num))
  exact rough_pair_mem_four_form (by omega : q+(n-q)=n)
    (fun _ hl => rough_dyadic_avoids (by omega) (hz _ hbq) ha hl)
    (fun _ hl => rough_dyadic_avoids (by omega) (hz _ hbp) hp hl)

theorem chen_wide_window_pair_energy : ∃ K : ℝ, 0<K ∧ ∀ᶠ b : ℕ in atTop,
    ∀ X H : ℕ, H≤X → X+16*b≤3*H →
      (∑ n ∈ Icc X (X+H), (((windowChenRows X H b n).card:ℝ)*(Real.log (b:ℝ))^4)^2)
        ≤ K*H*(X:ℝ)^2 := by
  classical
  obtain ⟨C,hC,hcut⟩ := four_form_at_power_cutoff
  obtain ⟨D,hD,hm⟩ := four_root_moment
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.mp hm
  refine ⟨D*C^2,by positivity,?_⟩
  filter_upwards [hcut,eventually_ge_atTop (max T 4)] with b hcut hb
  intro X H hH hsl
  obtain ⟨_,hzx,hz,hcap⟩ := hcut
  have hB : b≤X := by omega
  have hsq : X≤H^2 := (show X≤3*H by omega).trans
    (by simpa only [sq] using Nat.mul_le_mul_right H (show 3≤H by omega))
  have hmean := hT X (by omega) H hsq hH
  let I := Icc X (X+H)
  let W (n : ℕ) := primeFactorWeight (2*n*(n+2)*(n+4))
  let R (n : ℕ) := ((windowChenRows X H b n).card:ℝ)*(Real.log (b:ℝ))^4
  have hpt (n : ℕ) (hn : n∈I) : R n^2 ≤ (C*X)^2*(W n)^16 := by
    by_cases hp : 0<(windowChenRows X H b n).card
    · obtain ⟨q,hq⟩ := Finset.card_pos.mp hp
      have hn6 := (row_sound hq).1
      have hnx : n≤2*X := by have := (mem_Icc.mp hn).2; omega
      have hsub := card_le_card (fun q h => row_mem_four_form hH hsl hzx hz h : windowChenRows X H b n ⊆ _)
      have hc := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsub) (show 0≤(Real.log (b:ℝ))^4 by positivity)).trans (hcap X hB n hnx hn6)
      have hh := pow_le_pow_left₀ (by positivity) hc 2
      simpa only [mul_pow (C*(X:ℝ)) _,←pow_mul, Nat.reduceMul] using hh
    · have he := Nat.eq_zero_of_not_pos hp
      dsimp only [R]; rw [he,Nat.cast_zero,zero_mul,zero_pow (by decide)]
      exact mul_nonneg (sq_nonneg _) (pow_nonneg (zero_le_one.trans (factor_weight_one _)) _)
  have hsum := sum_le_sum hpt
  rw [←mul_sum] at hsum
  exact hsum.trans ((mul_le_mul_of_nonneg_left hmean (sq_nonneg _)).trans_eq (by ring))

open scoped Classical

private theorem row_positive_proportion (m : ℕ) (hm : 0 < m) : ∃ c : ℝ, 0<c ∧ ∀ᶠ b : ℕ in atTop,
    ∀ X H : ℕ, X ≤ m*b → H≤X → X+16*b≤3*H →
      c*X ≤ (((Icc X (X+H)).filter (fun n => Nat.mod n 6=4 ∧
        ∃ p q : ℕ, chen p ∧ chen q ∧ p+q=n)).card:ℝ) := by
  classical
  obtain ⟨a,ha,hM⟩ := chen_wide_window_pair_mass
  obtain ⟨K,hK,hE⟩ := chen_wide_window_pair_energy
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  let c := a^4/(256*K*(m:ℝ)^4)
  refine ⟨c,by dsimp only [c]; positivity,?_⟩
  filter_upwards [hM,hE,eventually_ge_atTop (2*m+2)] with b hmass hen hb
  intro X H hXm hH hsl
  have hbX : b≤X := by omega
  have hx : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
  have h2X : 2*X≤b^2 := calc
    _ ≤ (2*m)*b := by nlinarith only [hXm]
    _ ≤ _ := by simpa only [sq] using Nat.mul_le_mul_right b (show 2*m≤b by omega)
  have hlog := Real.log_le_log (by exact_mod_cast (show 0<2*X by omega) : (0:ℝ)<((2*X:ℕ):ℝ))
    (show ((2*X:ℕ):ℝ)≤(b:ℝ)^2 by exact_mod_cast h2X)
  rw [Real.log_pow] at hlog
  change Real.log ((2*X:ℕ):ℝ)≤2*Real.log (b:ℝ) at hlog
  let I := Icc X (X+H)
  let G := I.filter (fun n => Nat.mod n 6=4 ∧ ∃ p q : ℕ, chen p ∧ chen q ∧ p+q=n)
  let F (n : ℕ) := ((windowChenRows X H b n).card:ℝ)*(Real.log ((2*X:ℕ):ℝ))^4
  have h8 := pow_le_pow_left₀ (Real.log_natCast_nonneg _) hlog 8
  rw [mul_pow] at h8
  have henergy (n : ℕ) : F n^2 ≤ 256*(((windowChenRows X H b n).card:ℝ)*(Real.log (b:ℝ))^4)^2 := by
    dsimp only [F]
    linarith only [mul_le_mul_of_nonneg_left h8 (sq_nonneg ((windowChenRows X H b n).card:ℝ))]
  have hs := sum_le_sum (s:=I) (fun n _ => henergy n)
  rw [←mul_sum] at hs
  have hsup (n : ℕ) (hi : n∈I) (hn : n∉G) : F n=0 := by
    dsimp only [F]
    by_cases h : (windowChenRows X H b n).card=0
    · rw [h,Nat.cast_zero,zero_mul]
    · obtain ⟨q,hq⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
      exact (hn (mem_filter.mpr ⟨hi,row_sound hq⟩)).elim
  have hsum : (∑ n ∈ G, F n) = ∑ n ∈ I, F n := sum_subset (filter_subset _ _) hsup
  have hmass' : (a*b)^2 ≤ ∑ n ∈ G,F n := by
    rw [hsum]; dsimp only [F,I]; rw [←sum_mul]; exact hmass X H hH hsl
  have hcoef := (hen X H hH hsl).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (show (H:ℝ)≤X by exact_mod_cast hH) hK.le) (sq_nonneg _))
  have hE' := (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => sq_nonneg (F n)) :
    (∑ n ∈ G,F n^2) ≤ ∑ n ∈ I,F n^2).trans (hs.trans (mul_le_mul_of_nonneg_left hcoef (by norm_num)))
  have hcs := (sq_sum_le_card_mul_sum_sq (s:=G) (f:=F)).trans
    (mul_le_mul_of_nonneg_left hE' (Nat.cast_nonneg G.card))
  have hlow := (pow_le_pow_left₀ (sq_nonneg _) hmass' 2).trans hcs
  have hscale : (X:ℝ) ≤ m*(b:ℝ) := by exact_mod_cast hXm
  have hfour := pow_le_pow_left₀ (Nat.cast_nonneg X (α:=ℝ)) hscale 4
  have hprod := mul_le_mul_of_nonneg_left hfour (pow_nonneg ha.le 4)
  have hhigh := mul_le_mul_of_nonneg_left hlow (pow_nonneg hm'.le 4)
  have hc : c*(256*K*(m:ℝ)^4)=a^4 := div_mul_cancel₀ _ (by positivity)
  change c*X≤(G.card:ℝ)
  apply le_of_mul_le_mul_right (a:=(256*K*(m:ℝ)^4)*(X:ℝ)^3) _ (by positivity)
  calc c*X*((256*K*(m:ℝ)^4)*(X:ℝ)^3) = c*(256*K*(m:ℝ)^4)*(X:ℝ)^4 := by ring
       _ = a^4*(X:ℝ)^4 := by rw [hc]
       _ ≤ _ := hprod
       _ = (m:ℝ)^4*((a*b)^2)^2 := by ring
       _ ≤ _ := hhigh
       _ = _ := by ring

-- Every starting point is allowed. The coefficient (1+1/k)/3 can approach 1/3.
theorem chen_proportion_above_one_third (k : ℕ) (hk : 0<k) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ X : ℕ in atTop, ∀ H : ℕ, H≤X → (k+1)*X ≤ 3*k*H →
      c*X ≤ (((Icc X (X+H)).filter (fun n => Nat.mod n 6=4 ∧
        ∃ p q : ℕ, chen p ∧ chen q ∧ p+q=n)).card:ℝ) := by
  obtain ⟨c,hc,h⟩ := row_positive_proportion (32*k) (by positivity)
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.mp h
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_ge_atTop (32*k*(T+1))] with X hx
  intro H hH hgap
  let m := 32*k
  have hm : 0 < m := by dsimp only [m]; positivity
  let b := X/m+1
  have hTb : T≤b := by
    have h' : T+1≤X/m := (Nat.le_div_iff_mul_le hm).mpr (by simpa only [m,Nat.mul_comm] using hx)
    dsimp only [b]; omega
  have hprod : m*b≤X+m := by
    dsimp only [b]; rw [Nat.mul_add,Nat.mul_one,mul_comm m (X/m)]
    exact Nat.add_le_add_right (Nat.div_mul_le_self X m) _
  have hge : X ≤ m*b := by
    have hh := Nat.mod_add_div X m
    have hh' := Nat.mod_lt X hm
    dsimp only [b]; rw [Nat.mul_add,Nat.mul_one]; omega
  have hmx : m≤X := by dsimp only [m]; nlinarith only [hx,Nat.zero_le (32*k*T)]
  have h16 : k*(16*b)≤X := by dsimp only [m] at hprod hmx; nlinarith only [hprod,hmx]
  have hsl : X+16*b≤3*H := by
    apply Nat.le_of_mul_le_mul_left (c:=k) _ hk
    nlinarith only [hgap,h16]
  exact hT b hTb X H hge hH hsl

theorem chen_wide_window_exceptions (k : ℕ) (hk : 0<k) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ X : ℕ in atTop, ∀ H : ℕ, H≤X → (k+1)*X≤3*k*H →
      ((exceptions X H).card:ℝ)+c*X ≤ (H:ℝ)/6+2 := by
  classical
  obtain ⟨c,hc,h⟩ := chen_proportion_above_one_third k hk
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with X hx
  intro H hH hgap
  let I := Icc X (X+H)
  let E := I.filter (fun n => Nat.mod n 6=4)
  let P (n : ℕ) := ∃ p q : ℕ, chen p ∧ chen q ∧ p+q=n
  let G := I.filter (fun n => Nat.mod n 6=4 ∧ P n)
  have hcard : G.card+(exceptions X H).card=E.card := by
    have hu : G∪exceptions X H=E := by
      ext n
      simp only [G,E,exceptions,mem_union,mem_filter]
      change (n∈I ∧ Nat.mod n 6=4 ∧ P n) ∨ (n∈I ∧ Nat.mod n 6=4 ∧ ¬P n) ↔ n∈I ∧ Nat.mod n 6=4
      by_cases hP : P n <;> simp [hP]
    have hd : Disjoint G (exceptions X H) := disjoint_left.mpr fun n hg he =>
      (mem_filter.mp he).2.2 (mem_filter.mp hg).2.2
    rw [←card_union_of_disjoint hd,hu]
  have hbound : E.card ≤ (Icc (X/6) ((X+H)/6)).card := by
    apply card_le_card_of_injOn (fun n : ℕ => n/6)
    · intro n hn
      have hi := mem_Icc.mp (mem_filter.mp hn).1
      exact mem_Icc.mpr ⟨Nat.div_le_div_right hi.1,Nat.div_le_div_right hi.2⟩
    · intro a ha b hb he
      have h₁ := (mem_filter.mp ha).2
      have h₂ := (mem_filter.mp hb).2
      change a/6=b/6 at he
      change Nat.mod a 6=4 at h₁
      change Nat.mod b 6=4 at h₂
      simp only [natMod_library] at h₁ h₂
      omega
  rw [Nat.card_Icc] at hbound
  have hval : 6*(E.card:ℝ)≤(H:ℝ)+12 := by exact_mod_cast (show 6*E.card≤H+12 by omega)
  have hg := hx H hH hgap
  change c*X≤(G.card:ℝ) at hg
  have hsplit : (G.card:ℝ)+(exceptions X H).card=E.card := by exact_mod_cast hcard
  linarith only [hval,hg,hsplit]

-- Synthesis on an arbitrary translate costs the length of the target window.
set_option maxHeartbeats 800000 in
private theorem rational_window_synthesis (s : Finset ℚ) {Q : ℕ} (hQ : 0 < Q)
    (hs : ∀ r ∈ s, 0 ≤ r ∧ r < 1 ∧ r.den ≤ Q) (H : ℕ) (c : ℚ → ℂ) :
    (∑ n : Fin H, ‖∑ r ∈ s, c r * bvExp (-((n:ℕ):ℝ)*(r:ℝ))‖^2) ≤
      ((H:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ)) * ∑ r ∈ s, ‖c r‖^2 := by
  classical
  let v (r : ℚ) := bvExponentialVector H (r:ℝ)
  have hr (r : ℚ) (hr : r ∈ s) :
      (∑ t ∈ s, ‖inner ℂ (v r) (v t)‖) ≤ (H:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ) := by
    simp only [v, inner_bvExponentialVector]
    have hh := exponential_kernel_row_bound s (fun i : ℚ => -(i:ℝ)) (pow_pos hQ 2)
      (fun j hj k hk hjk m => by
        have h := rational_frequency_separation ⟨(hs j hj).1,(hs j hj).2.1⟩
          ⟨(hs k hk).1,(hs k hk).2.1⟩ hjk (hs j hj).2.2 (hs k hk).2.2 (-m)
        have he : -(j:ℝ) - -(k:ℝ) - (m:ℝ) = -((j:ℝ)-(k:ℝ)-(-m:ℤ)) := by push_cast; ring
        rw [he,abs_neg]
        exact h) H hr
    simpa only [Nat.cast_pow,neg_sub_neg] using hh
  have h := norm_sum_smul_sq_le_gram s v c
  rw [EuclideanSpace.norm_sq_eq] at h
  calc
    _ ≤ _ := by
      simpa only [v, WithLp.ofLp_sum, WithLp.ofLp_smul, bvExponentialVector,
        WithLp.ofLp_toLp, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
    _ ≤ ∑ r ∈ s, ‖c r‖^2 * ((H:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ)) :=
      sum_le_sum fun r hr' => mul_le_mul_of_nonneg_left (hr r hr') (sq_nonneg _)
    _ = _ := by rw [←sum_mul,mul_comm]

-- Convolve a rational Fourier block with the actual summand sequence before
-- measuring its mean square over the prescribed target window.
theorem chen_window_frequency_block (s : Finset ℚ) {Q : ℕ} (hQ : 0 < Q)
    (hs : ∀ r ∈ s, 0 ≤ r ∧ r < 1 ∧ r.den ≤ Q) (A H N : ℕ)
    (c : ℚ → ℂ) (g : Fin N → ℂ) (B : ℝ) (hc : ∀ r ∈ s, ‖c r‖ ≤ B) :
    (∑ n : Fin H, ‖∑ r ∈ s,
        c r * (∑ m : Fin N, g m * bvExp (((m:ℕ):ℝ)*(r:ℝ))) *
          bvExp (-((A:ℝ)+(n:ℕ))*(r:ℝ))‖^2) ≤
      ((H:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ)) *
        (B^2 * (((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ)) * ∑ m : Fin N, ‖g m‖^2)) := by
  let G (r : ℚ) := ∑ m : Fin N, g m * bvExp (((m:ℕ):ℝ)*(r:ℝ))
  let C (r : ℚ) := c r * G r * bvExp (-(A:ℝ)*(r:ℝ))
  have hphase (r : ℚ) (n : Fin H) : c r * G r * bvExp (-((A:ℝ)+(n:ℕ))*(r:ℝ)) =
      C r * bvExp (-((n:ℕ):ℝ)*(r:ℝ)) := by
    unfold C
    rw [mul_assoc (c r * G r), ←bvExp_add]
    congr 2
    ring
  change (∑ n : Fin H, ‖∑ r ∈ s, c r * G r * _‖^2) ≤ _
  simp_rw [hphase]
  apply (rational_window_synthesis s hQ hs H C).trans
  have hh : 0 ≤ (harmonic (Q^2):ℝ) := by
    rw [harmonic_eq_sum_Icc,Rat.cast_sum]
    exact sum_nonneg (fun _ _ => by simp only [Rat.cast_inv,Rat.cast_natCast]; positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ r ∈ s, B^2 * ‖G r‖^2 := by
      apply sum_le_sum
      intro r hr
      simp only [C, norm_mul, norm_bvExp, mul_one, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc r hr) 2) (sq_nonneg _)
    _ ≤ _ := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (rational_additive_large_sieve s hQ hs N g) (sq_nonneg B)

private noncomputable def cellGrid (L : ℕ) : Finset ℚ :=
  if h : L=0 then ∅ else
    haveI : NeZero L := ⟨h⟩
    univ.image fun k : ZMod L => (k.val:ℚ)/L

private theorem cellGrid_mem {L : ℕ} [NeZero L] {θ : ℚ} (hθ : θ ∈ cellGrid L) :
    0≤θ ∧ θ<1 ∧ θ.den ∣ L := by
  classical
  simp only [cellGrid, dif_neg (NeZero.ne L), mem_image, mem_univ, true_and] at hθ
  obtain ⟨k,rfl⟩ := hθ
  have hL : (0:ℚ)<L := by exact_mod_cast NeZero.pos L
  refine ⟨by positivity,(div_lt_one hL).mpr (by exact_mod_cast k.val_lt),?_⟩
  have hh := Rat.den_dvd (k.val:ℤ) (L:ℤ)
  rw [Rat.divInt_eq_div] at hh
  simpa only [Int.cast_natCast, Int.natCast_dvd_natCast] using hh

private theorem cellGrid_kernel (L t n : ℕ) [NeZero L] :
    (∑ θ ∈ cellGrid L, bvExp ((t:ℝ)*(θ:ℝ))*bvExp (-(n:ℝ)*(θ:ℝ))) =
      if (t:ZMod L)=(n:ZMod L) then (L:ℂ) else 0 := by
  classical
  have hinj : Function.Injective (fun k : ZMod L => (k.val:ℚ)/L) := by
    intro j k h
    exact ZMod.val_injective L (by
      have h' := (div_left_inj' (by exact_mod_cast NeZero.ne L : (L:ℚ)≠0)).mp h
      exact_mod_cast h')
  simp only [cellGrid,dif_neg (NeZero.ne L)]
  rw [sum_image (fun _ _ _ _ h => hinj h)]
  have hphase (j : ℕ) (k : ZMod L) :
      bvExp ((j:ℝ)*(((k.val:ℚ)/L:ℚ):ℝ)) = ZMod.stdAddChar ((j:ZMod L)*k) := by
    have he : (((j*k.val:ℕ):ZMod L))=(j:ZMod L)*k := by simp
    rw [←he]
    have hh := ZMod.stdAddChar_coe (N:=L) ((j*k.val:ℕ):ℤ)
    simp only [Int.cast_natCast] at hh
    rw [hh]
    unfold bvExp
    push_cast
    congr 1
    ring
  have he (k : ZMod L) :
      bvExp ((t:ℝ)*(((k.val:ℚ)/L:ℚ):ℝ))*bvExp (-(n:ℝ)*(((k.val:ℚ)/L:ℚ):ℝ)) =
        ZMod.stdAddChar (((t:ZMod L)-(n:ZMod L))*k) := by
    rw [neg_mul,←conj_bvExp,hphase,hphase,conj_stdAddChar,←AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [he]
  by_cases h : (t:ZMod L)=(n:ZMod L)
  · simp [h,ZMod.card]
  · rw [if_neg h]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar L (sub_ne_zero.mpr h))

private def cellRoots (d r : ℕ) :=
  (range (d.lcm r)).filter fun t => d∣t ∧ r∣t+2

private noncomputable def cellCoefficient (d r : ℕ) (θ : ℚ) : ℂ :=
  if θ ∈ cellGrid (d.lcm r) then
    (∑ t ∈ cellRoots d r, bvExp ((t:ℝ)*(θ:ℝ))) / (d.lcm r:ℕ)
  else 0

private theorem cellCoefficient_norm (d r : ℕ) (θ : ℚ) :
    ‖cellCoefficient d r θ‖ ≤ if θ.den ∣ d.lcm r then (1:ℝ)/(d.lcm r:ℕ) else 0 := by
  classical
  by_cases hL : d.lcm r=0
  · simp [cellCoefficient,cellGrid,hL]
  letI : NeZero (d.lcm r) := ⟨hL⟩
  unfold cellCoefficient
  by_cases hθ : θ ∈ cellGrid (d.lcm r)
  · rw [if_pos hθ,if_pos (cellGrid_mem hθ).2.2,norm_div,Complex.norm_natCast]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply (norm_sum_le _ _).trans
    simp only [norm_bvExp,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast (show (cellRoots d r).card≤1 by
      simpa only [cellRoots,zero_add] using divisor_block_one 0 d r (d.lcm r) le_rfl)
  · rw [if_neg hθ,norm_zero]
    split <;> positivity

private theorem cellCoefficient_invert {d r : ℕ} (hd : 0<d) (hr : 0<r) (n : ℕ) :
    (∑ θ ∈ cellGrid (d.lcm r), cellCoefficient d r θ * bvExp (-(n:ℝ)*(θ:ℝ))) =
      if d∣n ∧ r∣n+2 then (1:ℂ) else 0 := by
  classical
  let L := d.lcm r
  have hL : 0<L := Nat.lcm_pos hd hr
  letI : NeZero L := ⟨hL.ne'⟩
  have hLc : (L:ℂ)≠0 := by exact_mod_cast hL.ne'
  have he (θ : ℚ) (hθ : θ ∈ cellGrid L) :
      cellCoefficient d r θ * bvExp (-(n:ℝ)*(θ:ℝ)) =
        (∑ t ∈ cellRoots d r, bvExp ((t:ℝ)*(θ:ℝ))*bvExp (-(n:ℝ)*(θ:ℝ))) / L := by
    simp only [cellCoefficient,show θ ∈ cellGrid (d.lcm r) from hθ,if_true,←sum_mul,L]
    ring
  change (∑ θ ∈ cellGrid L, _) = _
  rw [sum_congr rfl he,←sum_div,sum_comm]
  simp_rw [cellGrid_kernel L]
  have heq (t : ℕ) (ht : t ∈ cellRoots d r) : ((t:ZMod L)=(n:ZMod L)) ↔ t=(Nat.mod n L) := by
    rw [natMod_library,ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp ht).1)]
  have hsum : (∑ t ∈ cellRoots d r, if (t:ZMod L)=(n:ZMod L) then (L:ℂ) else 0) =
      if (Nat.mod n L) ∈ cellRoots d r then (L:ℂ) else 0 := by
    calc _ = ∑ t ∈ cellRoots d r, if t=(Nat.mod n L) then (L:ℂ) else 0 := by
                apply sum_congr rfl
                intro t ht
                simp only [heq t ht]
         _ = _ := by simp
  rw [hsum]
  have hmod : (Nat.mod n L) ≡ n [MOD L] := Nat.mod_modEq _ _
  have hh : (Nat.mod n L) ∈ cellRoots d r ↔ d∣n ∧ r∣n+2 := by
    have h₁ := hmod.of_dvd (Nat.dvd_lcm_left d r)
    have h₂ := (hmod.of_dvd (Nat.dvd_lcm_right d r)).add_right 2
    simp only [cellRoots,mem_filter,mem_range,show (Nat.mod n L)<d.lcm r from Nat.mod_lt n hL,true_and]
    exact and_congr (h₁.dvd_iff dvd_rfl) (h₂.dvd_iff dvd_rfl)
  simp only [hh]
  split <;> simp [hLc]


private noncomputable def jointGrid (M : ℕ) : Finset ℚ :=
  (periodPairs M).biUnion fun p => cellGrid (p.1.lcm p.2)

private noncomputable def jointCoefficient (M : ℕ) (a b : ℕ → ℂ) (θ : ℚ) : ℂ :=
  ∑ p ∈ periodPairs M, a p.1*b p.2*cellCoefficient p.1 p.2 θ

private theorem jointCoefficient_invert (M n : ℕ) (a b : ℕ → ℂ) :
    (∑ θ ∈ jointGrid M, jointCoefficient M a b θ*bvExp (-(n:ℝ)*(θ:ℝ))) =
      periodSum M a b n := by
  classical
  unfold jointCoefficient periodSum
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  have hi := mem_product.mp (mem_filter.mp hp).1
  have hd := (mem_Icc.mp hi.1).1
  have hr := (mem_Icc.mp hi.2).1
  simp_rw [mul_assoc (a p.1*b p.2)]
  rw [←mul_sum]
  have hsub : cellGrid (p.1.lcm p.2) ⊆ jointGrid M := subset_biUnion_of_mem (fun q : ℕ×ℕ => cellGrid (q.1.lcm q.2)) hp
  rw [←sum_subset hsub (fun θ _ hθ => by simp [cellCoefficient,hθ]), cellCoefficient_invert hd hr]
  split <;> simp

private theorem sum_multiples_reciprocal (M q : ℕ) (hq : 0<q) :
    (∑ l ∈ Ioc 0 M, (if q∣l then 1/(l:ℝ) else 0)) ≤ (harmonic M:ℝ)/q := by
  classical
  let S := (Ioc 0 M).filter (fun l => q∣l)
  have hidx (l : ℕ) (hl : l ∈ S) : l/q ∈ Icc 1 M := by
    obtain ⟨hi,hd⟩ := mem_filter.mp hl
    have hlo := (mem_Ioc.mp hi).1
    have hq' := Nat.le_of_dvd hlo hd
    exact mem_Icc.mpr ⟨(Nat.one_le_div_iff hq).mpr hq',(Nat.div_le_self l q).trans (mem_Ioc.mp hi).2⟩
  have hinj : Set.InjOn (fun l : ℕ => l/q) (S : Set ℕ) := by
    intro l hl k hk he
    simpa only [Nat.div_mul_cancel (mem_filter.mp hl).2, Nat.div_mul_cancel (mem_filter.mp hk).2] using
      congrArg (fun t : ℕ => t*q) he
  have he (l : ℕ) (hl : l ∈ S) : 1/(l:ℝ)=(1/((l/q:ℕ):ℝ))/(q:ℝ) := by
    conv_lhs => rw [←Nat.div_mul_cancel (mem_filter.mp hl).2]
    push_cast
    ring
  rw [←sum_filter]
  change (∑ l ∈ S, 1/(l:ℝ)) ≤ _
  rw [sum_congr rfl he,←sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc _ = ∑ k ∈ S.image (fun l => l/q), 1/(k:ℝ) := (sum_image hinj).symm
       _ ≤ ∑ k ∈ Icc 1 M, 1/(k:ℝ) := sum_le_sum_of_subset_of_nonneg
         (image_subset_iff.mpr hidx) (fun _ _ _ => by positivity)
       _ = _ := by simp [harmonic_eq_sum_Icc]

private theorem jointCoefficient_bound (M : ℕ) (a b : ℕ → ℂ) (T W : ℝ)
    (hT : 0≤T) (hW : 0≤W) (hτ : ∀ l ∈ Ioc 0 M, (l.divisors.card:ℝ) ≤ T)
    (hw : ∀ p ∈ periodPairs M, ‖a p.1*b p.2‖ ≤ W) (θ : ℚ) :
    ‖jointCoefficient M a b θ‖ ≤ W*(2*T)*(harmonic M:ℝ)/(θ.den:ℝ) := by
  classical
  let C (l : ℕ) : ℝ := if θ.den ∣ l then 1/(l:ℝ) else 0
  have hC (l : ℕ) : 0≤C l := by unfold C; split <;> positivity
  apply (norm_sum_le _ _).trans
  calc _ ≤ ∑ p ∈ periodPairs M, W*C (p.1.lcm p.2) := by
             apply sum_le_sum
             intro p hp
             rw [norm_mul]
             exact mul_le_mul (hw p hp) (cellCoefficient_norm p.1 p.2 θ) (norm_nonneg _) hW
       _ = W*(∑ p ∈ periodPairs M, C (p.1.lcm p.2)) := (mul_sum _ _ _).symm
       _ ≤ W*((2*T)*(∑ l ∈ Ioc 0 M, C l)) := mul_le_mul_of_nonneg_left (period_sum M C hC T hτ) hW
       _ ≤ W*((2*T)*((harmonic M:ℝ)/θ.den)) := mul_le_mul_of_nonneg_left
         (mul_le_mul_of_nonneg_left (sum_multiples_reciprocal M θ.den θ.den_pos) (by positivity)) hW
       _ = _ := by ring

-- Keep both window lengths in the large-sieve product. With N on the ambient
-- scale, the last constraint permits Q up to sqrt(H*N)/s.
private theorem block_scale_budget {H N Q R s L : ℝ} (hH : 0 ≤ H) (hN : 0 ≤ N)
    (hQ : 0 ≤ Q) (hR : 0 < R) (hs : 0 ≤ s) (hL : 0 ≤ L)
    (hsR : s ≤ R) (hQR : Q ≤ 2*R) (hsH : s^2 ≤ H) (hsN : s^2 ≤ N) (hmax : Q^2*s^2 ≤ H*N) :
    s^2*(H+Q^2*L)*(N+Q^2*L) ≤ 4*R^2*H*N*(1+L)^2 := by
  have h₀ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hsR 2) (mul_nonneg hH hN)
  have hq : Q^2 ≤ 4*R^2 := (pow_le_pow_left₀ hQ hQR 2).trans_eq (by ring)
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul hq hsH (sq_nonneg s) (by positivity)) (mul_nonneg hN hL)
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul hq hsN (sq_nonneg s) (by positivity)) (mul_nonneg hH hL)
  have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul hq hmax (by positivity) (by positivity)) (sq_nonneg L)
  nlinarith only [h₀,h₁,h₂,h₃,mul_nonneg (sq_nonneg R) (mul_nonneg hH hN)]

-- The conclusion counts target offsets, including for a window chosen in advance.
private theorem block_exception_budget (S : Finset ℚ) {Q : ℕ} (hQ : 0 < Q)
    (hS : ∀ r ∈ S, 0 ≤ r ∧ r < 1 ∧ r.den ≤ Q) (A H N : ℕ) (c : ℚ→ℂ) (g : Fin N→ℂ)
    {B R s levelCut : ℝ} (hB : 0 ≤ B) (hR : 0 < R) (hs : 0 ≤ s) (hlevel : 0 ≤ levelCut)
    (hc : ∀ r ∈ S, ‖c r‖ ≤ B/R) (hg : ∀ m, ‖g m‖ ≤ 1)
    (hsR : s ≤ R) (hQR : (Q:ℝ) ≤ 2*R) (hsH : s^2 ≤ H) (hsN : s^2 ≤ N)
    (hmax : (Q:ℝ)^2*s^2 ≤ (H:ℝ)*N) :
    let F (n : Fin H) := ∑ r ∈ S, c r * (∑ m : Fin N, g m*bvExp (((m:ℕ):ℝ)*(r:ℝ))) *
        bvExp (-((A:ℝ)+(n:ℕ))*(r:ℝ))
    (((univ : Finset (Fin H)).filter (fun n => levelCut ≤ ‖F n‖)).card:ℝ)*levelCut^2*s^2 ≤ 4*(H:ℝ)*(B*(1+(harmonic (Q^2):ℝ))*(N:ℝ))^2 := by
  classical
  intro F
  let E := univ.filter (fun n : Fin H => levelCut ≤ ‖F n‖)
  have hmark : (E.card:ℝ)*levelCut^2 ≤ ∑ n : Fin H, ‖F n‖^2 := calc
    _ = ∑ _n ∈ E, levelCut^2 := by simp
    _ ≤ ∑ n ∈ E, ‖F n‖^2 := sum_le_sum fun n hn => pow_le_pow_left₀ hlevel (mem_filter.mp hn).2 2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hg' : (∑ m : Fin N, ‖g m‖^2) ≤ (N:ℝ) := calc
    _ ≤ ∑ _m : Fin N, (1:ℝ)^2 := sum_le_sum fun m _ => pow_le_pow_left₀ (norm_nonneg _) (hg m) 2
    _ = _ := by simp
  let L : ℝ := harmonic (Q^2)
  have hL : 0 ≤ L := by
    dsimp only [L]
    rw [harmonic_eq_sum_Icc,Rat.cast_sum]
    exact sum_nonneg (fun _ _ => by simp only [Rat.cast_inv,Rat.cast_natCast]; positivity)
  have he := chen_window_frequency_block S hQ hS A H N c g (B/R) hc
  have hbud := block_scale_budget (Nat.cast_nonneg H) (Nat.cast_nonneg N) (Nat.cast_nonneg Q)
    hR hs hL hsR hQR hsH hsN hmax
  have hbound := mul_le_mul_of_nonneg_right (hmark.trans he) (sq_nonneg s)
  apply hbound.trans
  change ((H:ℝ)+(Q:ℝ)^2*L)*((B/R)^2*(((N:ℝ)+(Q:ℝ)^2*L)*_))*s^2 ≤ 4*(H:ℝ)*(B*(1+L)*(N:ℝ))^2
  calc
    _ ≤ ((H:ℝ)+(Q:ℝ)^2*L)*((B/R)^2*(((N:ℝ)+(Q:ℝ)^2*L)*N))*s^2 := by gcongr
    _ = (s^2*((H:ℝ)+(Q:ℝ)^2*L)*((N:ℝ)+(Q:ℝ)^2*L))*((B/R)^2*N) := by ring
    _ ≤ (4*R^2*H*N*(1+L)^2)*((B/R)^2*N) := mul_le_mul_of_nonneg_right hbud (by positivity)
    _ = _ := by field_simp <;> ring
private def jointBand (M R Q : ℕ) : Finset ℚ :=
  (jointGrid M).filter fun r => R ≤ r.den ∧ r.den ≤ Q

private noncomputable def jointProjection (S : Finset ℚ) (M : ℕ) (a b : ℕ→ℂ) (n : ℕ) : ℂ :=
  ∑ r ∈ S, jointCoefficient M a b r*bvExp (-(n:ℝ)*(r:ℝ))

private theorem reflected_projection_sum (S : Finset ℚ) (M : ℕ) (a b : ℕ→ℂ)
    (A N : ℕ) (P : Finset ℕ) (hP : P ⊆ range N) (hn : ∀ m ∈ P, m ≤ A) :
    (∑ m ∈ P, jointProjection S M a b (A-m)) =
      ∑ r ∈ S, jointCoefficient M a b r *
        (∑ m : Fin N, (if (m:ℕ) ∈ P then (1:ℂ) else 0) * bvExp (((m:ℕ):ℝ)*(r:ℝ))) *
        bvExp (-(A:ℝ)*(r:ℝ)) := by
  classical
  unfold jointProjection
  rw [sum_comm]
  apply sum_congr rfl
  intro r hr
  rw [Fin.sum_univ_eq_sum_range (fun m : ℕ => (if m ∈ P then (1:ℂ) else 0)*bvExp ((m:ℝ)*(r:ℝ))) N]
  have hsum : (∑ m ∈ range N, (if m ∈ P then (1:ℂ) else 0)*bvExp ((m:ℝ)*(r:ℝ))) =
      ∑ m ∈ P, bvExp ((m:ℝ)*(r:ℝ)) := by
    rw [←sum_subset hP (fun m _ hm => by simp [hm])]
    apply sum_congr rfl
    intro m hm
    simp [hm]
  rw [hsum,mul_sum,sum_mul]
  apply sum_congr rfl
  intro m hm
  rw [mul_assoc,←bvExp_add,Nat.cast_sub (hn m hm)]
  congr 2
  ring

private theorem weighted_joint_band_window (A H d M R Q : ℕ) (a b : ℕ→ℂ) (W T s levelCut : ℝ)
    (hd : d≤A) (hR : 0<R) (hQ : 0<Q) (hW : 0≤W) (hT : 0≤T)
    (hτ : ∀ l ∈ Ioc 0 M, (l.divisors.card:ℝ)≤T)
    (hw : ∀ p ∈ periodPairs M, ‖a p.1*b p.2‖≤W)
    (hs : 0 ≤ s) (hlevel : 0≤levelCut) (hsR : s≤R) (hQR : (Q:ℝ)≤2*R)
    (hsH : s^2≤H) (hsN : s^2≤(d+1:ℕ)) (hmax : (Q:ℝ)^2*s^2≤(H:ℝ)*(d+1:ℕ)) :
    let F (k : Fin H) := ∑ m ∈ roughChenPrimes d, jointProjection (jointBand M R Q) M a b (A+k-m)
    let B := W*(2*T)*(harmonic M:ℝ)
    (((univ : Finset (Fin H)).filter (fun k => levelCut≤‖F k‖)).card:ℝ)*levelCut^2*s^2 ≤
      4*(H:ℝ)*(B*(1+(harmonic (Q^2):ℝ))*((d+1:ℕ):ℝ))^2 := by
  classical
  intro F B
  let S := jointBand M R Q
  let P := roughChenPrimes d
  let g (m : Fin (d+1)) : ℂ := if (m:ℕ) ∈ P then 1 else 0
  have hPm (m : ℕ) (hm : m ∈ P) : m ≤ d := (mem_Ioc.mp (mem_roughChenPrimes.mp hm).1).2
  have hP : P ⊆ range (d+1) := fun m hm => mem_range.mpr (Nat.lt_succ_of_le (hPm m hm))
  have hh : 0 ≤ (harmonic M:ℝ) := by
    rw [harmonic_eq_sum_Icc,Rat.cast_sum]
    exact sum_nonneg (fun _ _ => by simp only [Rat.cast_inv,Rat.cast_natCast]; positivity)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hS (r : ℚ) (hr : r ∈ S) : 0 ≤ r ∧ r < 1 ∧ r.den ≤ Q := by
    obtain ⟨hgrid,hband⟩ := mem_filter.mp hr
    obtain ⟨p,hp,hθ⟩ := mem_biUnion.mp hgrid
    have hi := mem_product.mp (mem_filter.mp hp).1
    letI : NeZero (p.1.lcm p.2) := ⟨(Nat.lcm_pos (mem_Icc.mp hi.1).1 (mem_Icc.mp hi.2).1).ne'⟩
    exact ⟨(cellGrid_mem hθ).1,(cellGrid_mem hθ).2.1,hband.2⟩
  have hc (r : ℚ) (hr : r ∈ S) : ‖jointCoefficient M a b r‖ ≤ B/(R:ℝ) :=
    (jointCoefficient_bound M a b T W hT hW hτ hw r).trans
      (div_le_div_of_nonneg_left hB (by exact_mod_cast hR) (by exact_mod_cast (mem_filter.mp hr).2.1))
  have he := block_exception_budget S hQ hS A H (d+1) (jointCoefficient M a b) g hB
    (by exact_mod_cast hR) hs hlevel hc (fun m => by dsimp only [g]; split <;> simp)
    hsR hQR hsH hsN hmax
  have hF (k : Fin H) : F k =
      ∑ r ∈ S, jointCoefficient M a b r * (∑ m : Fin (d+1), g m*bvExp (((m:ℕ):ℝ)*(r:ℝ))) *
        bvExp (-((A:ℝ)+(k:ℕ))*(r:ℝ)) := by
    simpa only [Nat.cast_add,F,g,S,P] using reflected_projection_sum S M a b (A+k) (d+1) P hP
      (fun m hm => (hPm m hm).trans (hd.trans (Nat.le_add_right _ _)))
  simpa only [hF] using he

-- The other factor here is a set of genuine Chen primes. The Fourier block
-- on the first factor belongs to the exact expansion of its joint-period sum.
theorem chen_joint_band_window (A H d M R Q N z y : ℕ) (T s levelCut : ℝ)
    (hA : 2 ≤ A) (hMd : M ≤ A) (hMN : M ≤ N) (hcut : N < (z+1)^11)
    (hd : d ≤ A) (hR : 0 < R) (hQ : 0 < Q) (hT : 0 ≤ T)
    (hτ : ∀ l ∈ Ioc 0 M, (l.divisors.card:ℝ) ≤ T)
    (hs : 0 ≤ s) (hlevel : 0 ≤ levelCut) (hsR : s ≤ R) (hQR : (Q:ℝ) ≤ 2*R)
    (hsH : s^2 ≤ H) (hsN : s^2 ≤ (d+1:ℕ)) (hmax : (Q:ℝ)^2*s^2 ≤ (H:ℝ)*(d+1:ℕ)) :
    let a (i : ℕ) := (lambdaDiv A i:ℂ)
    let b (i : ℕ) := (shiftDiv (chenDivisorInput N z y) i:ℂ)
    let F (k : Fin H) := ∑ m ∈ roughChenPrimes d, jointProjection (jointBand M R Q) M a b (A+k-m)
    let B := (Real.log A*121)*(2*T)*(harmonic M:ℝ)
    (((univ : Finset (Fin H)).filter (fun k => levelCut ≤ ‖F k‖)).card:ℝ)*levelCut^2*s^2 ≤ 4*(H:ℝ)*(B*(1+(harmonic (Q^2):ℝ))*((d+1:ℕ):ℝ))^2 := by
  let a (i : ℕ) := (lambdaDiv A i:ℂ)
  let b (i : ℕ) := (shiftDiv (chenDivisorInput N z y) i:ℂ)
  have hlog := Real.log_natCast_nonneg A
  exact weighted_joint_band_window A H d M R Q a b (Real.log A*121) T s levelCut hd hR hQ
    (by positivity) hT hτ (chen_period_pair_coefficient A M N z y hA hMd hMN hcut) hs hlevel hsR hQR hsH hsN hmax

private theorem jointGrid_den {M : ℕ} {r : ℚ} (hr : r∈jointGrid M) : r.den≤M := by
  obtain ⟨p,hp,hθ⟩ := mem_biUnion.mp hr
  obtain ⟨hi,hl⟩ := mem_filter.mp hp
  have hpair := mem_product.mp hi
  have hpos := Nat.lcm_pos (mem_Icc.mp hpair.1).1 (mem_Icc.mp hpair.2).1
  letI : NeZero (p.1.lcm p.2) := ⟨hpos.ne'⟩
  exact (Nat.le_of_dvd hpos (cellGrid_mem hθ).2.2).trans hl.1

private theorem jointBand_log (M j : ℕ) :
    jointBand M (2^j) (min M (2^(j+1)-1)) =
      (jointGrid M).filter (fun r => Nat.log 2 r.den = j) := by
  classical
  ext r
  simp only [jointBand,mem_filter]
  constructor
  · rintro ⟨hr,hl,hu⟩
    have h₁ := (Nat.le_log_iff_pow_le (by decide : 1<2) r.den_nz).mpr hl
    have h₂ : Nat.log 2 r.den < j+1 := (Nat.log_lt_iff_lt_pow (by decide) r.den_nz).mpr (by
      have hbound := hu.trans (min_le_right _ _)
      have hpos : 0<2^(j+1) := by positivity
      omega)
    exact ⟨hr,by omega⟩
  · rintro ⟨hr,rfl⟩
    have h₁ := Nat.pow_log_le_self 2 r.den_nz
    have h₂ := Nat.lt_pow_succ_log_self (by decide : 1<2) r.den
    exact ⟨hr,h₁,le_min (jointGrid_den hr) (by omega)⟩

private theorem jointProjection_middle (M P b n : ℕ) (a c : ℕ→ℂ) :
    jointProjection ((jointGrid M).filter (fun r => 2^b≤r.den ∧ r.den≤P)) M a c n =
      ∑ j ∈ Icc b (Nat.log 2 P), jointProjection (jointBand M (2^j) (min P (2^(j+1)-1))) M a c n := by
  classical
  let S := jointGrid M
  let hi := S.filter (fun r => 2^b≤r.den ∧ r.den≤P)
  let h (r : ℚ) := jointCoefficient M a c r*bvExp (-(n:ℝ)*(r:ℝ))
  have hm : Set.MapsTo (fun r : ℚ => Nat.log 2 r.den) (hi:Set ℚ) (Icc b (Nat.log 2 P):Finset ℕ) := by
    intro r hr
    obtain ⟨_,hlo,hhi⟩ := mem_filter.mp hr
    exact mem_Icc.mpr ⟨(Nat.le_log_iff_pow_le (by decide : 1<2) r.den_nz).mpr hlo,
      Nat.log_mono_right hhi⟩
  have he (j : ℕ) (hj : j ∈ Icc b (Nat.log 2 P)) :
      hi.filter (fun r => Nat.log 2 r.den=j) = jointBand M (2^j) (min P (2^(j+1)-1)) := by
    ext r
    simp only [hi,S,jointBand,mem_filter,le_min_iff]
    have h₀ := r.den_pos
    have h₁ : j≤Nat.log 2 r.den ↔ 2^j≤r.den := Nat.le_log_iff_pow_le (by decide) r.den_nz
    have h₂ : Nat.log 2 r.den<j+1 ↔ r.den<2^(j+1) := Nat.log_lt_iff_lt_pow (by decide) r.den_nz
    have h₃ : b≤Nat.log 2 r.den ↔ 2^b≤r.den := Nat.le_log_iff_pow_le (by decide) r.den_nz
    have hbj := (mem_Icc.mp hj).1
    have hp : 0<2^(j+1) := by positivity
    constructor
    · rintro ⟨⟨hg,_,hu⟩,he⟩
      have hlow := h₁.mp he.ge
      have hhigh := h₂.mp (by omega)
      exact ⟨hg,hlow,hu,by omega⟩
    · rintro ⟨hg,hlo,hu,hhi⟩
      have hjlo := h₁.mpr hlo
      have hjhi := h₂.mpr (by omega)
      exact ⟨⟨hg,h₃.mp (hbj.trans hjlo),hu⟩,by omega⟩
  exact (sum_fiberwise_of_maps_to hm h).symm.trans (sum_congr rfl fun j hj => by rw [he j hj]; rfl)

private theorem jointProjection_split (M b n : ℕ) (a c : ℕ→ℂ) :
    periodSum M a c n -
      jointProjection ((jointGrid M).filter (fun r => r.den<2^b)) M a c n =
      ∑ j ∈ Icc b (Nat.log 2 M), jointProjection (jointBand M (2^j) (min M (2^(j+1)-1))) M a c n := by
  classical
  let S := jointGrid M
  let hi := S.filter fun r => 2^b≤r.den
  let h (r : ℚ) := jointCoefficient M a c r*bvExp (-(n:ℝ)*(r:ℝ))
  have hfull : ∑ r ∈ S, h r = periodSum M a c n := jointCoefficient_invert M n a c
  have hpart := sum_filter_add_sum_filter_not S (fun r => r.den<2^b) h
  simp only [not_lt] at hpart
  have hm : Set.MapsTo (fun r : ℚ => Nat.log 2 r.den) (hi:Set ℚ) (Icc b (Nat.log 2 M):Finset ℕ) := by
    intro r hr
    obtain ⟨hgrid,hsize⟩ := mem_filter.mp hr
    exact mem_Icc.mpr ⟨(Nat.le_log_iff_pow_le (by decide : 1<2) r.den_nz).mpr hsize,
      Nat.log_mono_right (jointGrid_den hgrid)⟩
  have hf := sum_fiberwise_of_maps_to hm h
  have he (j : ℕ) (hj : j ∈ Icc b (Nat.log 2 M)) :
      hi.filter (fun r => Nat.log 2 r.den=j) = jointBand M (2^j) (min M (2^(j+1)-1)) := by
    rw [jointBand_log]
    ext r
    simp only [hi,S,mem_filter]
    constructor
    · rintro ⟨⟨hx,_⟩,he⟩; exact ⟨hx,he⟩
    · rintro ⟨hx,he⟩
      exact ⟨⟨hx,(Nat.le_log_iff_pow_le (by decide : 1<2) r.den_nz).mp (he ▸ (mem_Icc.mp hj).1)⟩,he⟩
  calc _ = ∑ r ∈ hi, h r := by
         rw [←hfull,←hpart]; change _ - (∑ r ∈ S.filter _,h r) = _; abel
       _ = _ := hf.symm.trans (sum_congr rfl fun j hj => by rw [he j hj]; rfl)


private theorem weighted_joint_middle_window (A H d M P b : ℕ) (a c : ℕ→ℂ) (W T s levelCut : ℝ)
    (hP : 0<P) (hd : d≤A) (hW : 0≤W) (hT : 0≤T)
    (hτ : ∀ l ∈ Ioc 0 M, (l.divisors.card:ℝ)≤T)
    (hw : ∀ p ∈ periodPairs M, ‖a p.1*c p.2‖≤W)
    (hs : 0 ≤ s) (hlevel : 0≤levelCut) (hsR : s≤(2:ℝ)^b)
    (hsH : s^2≤H) (hsN : s^2≤(d+1:ℕ)) (hmax : (P:ℝ)^2*s^2≤(H:ℝ)*(d+1:ℕ)) :
    let S := (jointGrid M).filter (fun r => 2^b≤r.den ∧ r.den≤P)
    let F (k : Fin H) := ∑ m ∈ roughChenPrimes d, jointProjection S M a c (A+k-m)
    let J := Icc b (Nat.log 2 P)
    let B := W*(2*T)*(harmonic M:ℝ)
    (((univ : Finset (Fin H)).filter (fun k => (J.card:ℝ)*levelCut < ‖F k‖)).card:ℝ) *
      levelCut^2*s^2 ≤ 4*(J.card:ℝ)*(H:ℝ)*(B*(1+(harmonic (P^2):ℝ))*((d+1:ℕ):ℝ))^2 := by
  classical
  intro aS F J B
  let R (j : ℕ) := 2^j
  let Q (j : ℕ) := min P (2^(j+1)-1)
  let f (j : ℕ) (k : Fin H) := ∑ m ∈ roughChenPrimes d,
    jointProjection (jointBand M (R j) (Q j)) M a c (A+k-m)
  let E (j : ℕ) := univ.filter (fun k : Fin H => levelCut≤‖f j k‖)
  let bad := univ.filter (fun k : Fin H => (J.card:ℝ)*levelCut < ‖F k‖)
  have hF (k : Fin H) : F k=∑ j ∈ J, f j k := by
    dsimp only [F,aS]
    simp_rw [jointProjection_middle]
    exact sum_comm
  have hsub : bad ⊆ J.biUnion E := by
    intro k hk
    by_contra hn
    have hsmall (j : ℕ) (hj : j∈J) : ‖f j k‖≤levelCut := by
      by_contra! hh
      exact hn (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_univ _,hh.le⟩⟩)
    have hl := (norm_sum_le J (fun j => f j k)).trans (sum_le_sum hsmall)
    simp only [sum_const,nsmul_eq_mul] at hl
    exact (not_lt_of_ge (hF k ▸ hl)) (mem_filter.mp hk).2
  have hnon (q : ℕ) : 0≤(harmonic q:ℝ) := by
    rw [harmonic_eq_sum_Icc,Rat.cast_sum]
    exact sum_nonneg (fun _ _ => by simp only [Rat.cast_inv,Rat.cast_natCast]; positivity)
  have hB : 0≤B := by
    have hnonM := hnon M
    dsimp only [B]; positivity
  have hcard (j : ℕ) (hj : j∈J) :
      ((E j).card:ℝ)*levelCut^2*s^2 ≤ 4*(H:ℝ)*(B*(1+(harmonic (P^2):ℝ))*((d+1:ℕ):ℝ))^2 := by
    have hR : 0<R j := pow_pos (by decide) _
    have hQM : Q j ≤ P := min_le_left _ _
    have hQ : 0 < Q j := by
      dsimp only [Q]; apply lt_min hP
      have hpos := pow_pos (by decide : 0<2) j
      rw [pow_succ]; omega
    have hR' : (2:ℝ)^b≤(R j:ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0<2) (mem_Icc.mp hj).1
    have hQ' : (Q j:ℝ)≤2*(R j:ℝ) := by
      have h := (min_le_right P (2^(j+1)-1)).trans (Nat.sub_le _ _)
      exact_mod_cast (show Q j≤2*R j by simpa only [Q,R,pow_succ,mul_comm] using h)
    have hmax' := (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg (Q j) (α:=ℝ)) (show (Q j:ℝ)≤P by exact_mod_cast hQM) 2) (sq_nonneg s)).trans hmax
    have hb := weighted_joint_band_window A H d M (R j) (Q j) a c W T s levelCut hd hR hQ
      hW hT hτ hw hs hlevel (hsR.trans hR') hQ' hsH hsN hmax'
    have hhm : (harmonic ((Q j)^2):ℝ)≤harmonic (P^2) := by
      simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
      exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.pow_le_pow_left hQM 2))
        (fun _ _ _ => by positivity)
    have hqnon := hnon ((Q j)^2)
    change ((E j).card:ℝ)*levelCut^2*s^2 ≤ 4*(H:ℝ)*(B*(1+(harmonic ((Q j)^2):ℝ))*((d+1:ℕ):ℝ))^2 at hb
    apply hb.trans
    gcongr
  have hcnt : (bad.card:ℝ) ≤ ∑ j ∈ J, ((E j).card:ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_biUnion_le)
  change (bad.card:ℝ)*levelCut^2*s^2 ≤ _
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcnt (sq_nonneg levelCut)) (sq_nonneg s)).trans
  rw [sum_mul,sum_mul]
  exact (sum_le_sum hcard).trans_eq (by simp [sum_const,nsmul_eq_mul]; ring)

-- Discard all intermediate denominators at once; only the small denominators
-- are retained. The cutoff M is imposed on the joint period, not separately on
-- the two divisors.
theorem chen_joint_window_small_denominators (A H d M b N z y : ℕ) (T s levelCut : ℝ)
    (hM : 0 < M) (hA : 2≤A) (hMA : M≤A) (hMN : M≤N) (hcut : N<(z+1)^11) (hd : d≤A)
    (hT : 0≤T) (hτ : ∀ l ∈ Ioc 0 M, (l.divisors.card:ℝ)≤T)
    (hs : 0≤ s) (hlevel : 0≤levelCut) (hsR : s≤(2:ℝ)^b)
    (hsH : s^2≤H) (hsN : s^2≤(d+1:ℕ)) (hmax : (M:ℝ)^2*s^2≤(H:ℝ)*(d+1:ℕ)) :
    let a (i : ℕ) := (lambdaDiv A i:ℂ)
    let c (i : ℕ) := (shiftDiv (chenDivisorInput N z y) i:ℂ)
    let low := (jointGrid M).filter (fun r => r.den<2^b)
    let F (k : Fin H) := ∑ m ∈ roughChenPrimes d,
      (periodSum M a c (A+k-m) - jointProjection low M a c (A+k-m))
    let J := Icc b (Nat.log 2 M)
    let B := (Real.log A*121)*(2*T)*(harmonic M:ℝ)
    (((univ : Finset (Fin H)).filter (fun k => (J.card:ℝ)*levelCut < ‖F k‖)).card:ℝ) *
      levelCut^2*s^2 ≤ 4*(J.card:ℝ)*(H:ℝ)*(B*(1+(harmonic (M^2):ℝ))*((d+1:ℕ):ℝ))^2 := by
  classical
  intro a c low F J B
  let S := (jointGrid M).filter (fun r => 2^b≤r.den ∧ r.den≤M)
  have hlog := Real.log_natCast_nonneg A
  have hb := weighted_joint_middle_window A H d M M b a c (Real.log A*121) T s levelCut
    hM hd (by positivity) hT hτ (chen_period_pair_coefficient A M N z y hA hMA hMN hcut)
    hs hlevel hsR hsH hsN hmax
  have he (n : ℕ) : periodSum M a c n-jointProjection low M a c n = jointProjection S M a c n :=
    (jointProjection_split M b n a c).trans (jointProjection_middle M M b n a c).symm
  have hF (k : Fin H) : F k=∑ m ∈ roughChenPrimes d, jointProjection S M a c (A+k-m) := by
    dsimp only [F]; simp_rw [he]
  simpa only [hF] using hb

private noncomputable def clippedLambda (U i : ℕ) : ℂ :=
  if i≤U then (lambdaDiv U i:ℂ) else 0

private noncomputable def clippedShift (U N z y i : ℕ) : ℂ :=
  if i≤U then (shiftDiv (chenDivisorInput N z y) i:ℂ) else 0

private theorem clipped_pair_bound (U N z y : ℕ) (hUN : U≤N) (hcut : N<(z+1)^11)
    (p : ℕ×ℕ) (hp : p∈periodPairs (U^2)) :
    ‖clippedLambda U p.1*clippedShift U N z y p.2‖≤Real.log U*121 := by
  have hi := mem_product.mp (mem_filter.mp hp).1
  have hd := (mem_Icc.mp hi.1).1
  have hr := (mem_Icc.mp hi.2).1
  have hlog := Real.log_natCast_nonneg U
  unfold clippedLambda clippedShift
  split_ifs with h₁ h₂ h₂
  · have hμ : |(ArithmeticFunction.moebius p.1:ℝ)|≤1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=p.1)
    have hsub := sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast hd : (0:ℝ)<p.1) (by exact_mod_cast h₁ : (p.1:ℝ)≤U))
    have ha : |lambdaDiv U p.1|≤Real.log U := by
      rw [lambdaDiv,abs_mul,abs_of_nonneg hsub]
      exact (mul_le_of_le_one_left hsub hμ).trans (sub_le_self _ (Real.log_natCast_nonneg _))
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul ha (chen_coefficient_bounded N z y p.2 hr (h₂.trans hUN) hcut) (abs_nonneg _) hlog
  all_goals simp only [mul_zero,zero_mul,norm_zero]; positivity

private theorem clipped_period_exact (U N z y n : ℕ) (hn : 2≤n) (hU : n+2≤U) :
    periodSum (U^2) (clippedLambda U) (clippedShift U N z y) n =
      (ArithmeticFunction.vonMangoldt n:ℂ)*(shiftedChenWeight N z y n:ℂ) := by
  classical
  have hbounds (p : ℕ×ℕ) (hp : p∈divisorPairs n) : 0<p.1 ∧ p.1≤U ∧ 0<p.2 ∧ p.2≤U := by
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    have hd := Nat.le_of_dvd (by omega : 0<n) (Nat.mem_divisors.mp h₁).1
    have hr := Nat.le_of_dvd (by omega : 0<n+2) (Nat.mem_divisors.mp h₂).1
    exact ⟨Nat.pos_of_mem_divisors h₁,by omega,Nat.pos_of_mem_divisors h₂,by omega⟩
  rw [small_period_exact _ _ (by omega),filter_eq_self.mpr (fun p hp => by
    obtain ⟨h₁,h₁u,h₂,h₂u⟩ := hbounds p hp
    exact (Nat.le_of_dvd (Nat.mul_pos h₁ h₂) (Nat.lcm_dvd_mul p.1 p.2)).trans
      ((Nat.mul_le_mul h₁u h₂u).trans_eq (sq U).symm))]
  calc _ = ∑ p ∈ divisorPairs n, (lambdaDiv U p.1:ℂ)*(shiftDiv (chenDivisorInput N z y) p.2:ℂ) := by
             apply sum_congr rfl
             intro p hp
             simp only [clippedLambda,clippedShift,(hbounds p hp).2.1,(hbounds p hp).2.2.2,ite_true]
       _ = _ := by
         rw [divisorPairs,sum_product]
         simp only [←mul_sum,←sum_mul,←Complex.ofReal_sum,lambda_fixed_sum U n hn,sum_shiftDiv,chenDivisorInput_add_two]

-- This expansion uses the full Mangoldt weight times the signed shifted Chen
-- weight. Both tails are frequency tails of that very sequence.
private theorem full_weight_middle_window (A H d P b N z y : ℕ) (T s levelCut : ℝ)
    (hP : 0<P) (hd : d+2≤A) (hUN : A+H+2≤N) (hcut : N<(z+1)^11)
    (hT : 0≤T) (hτ : ∀ l ∈ Ioc 0 ((A+H+2)^2), (l.divisors.card:ℝ)≤T)
    (hs : 0 ≤ s) (hlevel : 0≤levelCut) (hsR : s≤(2:ℝ)^b) (hsH : s^2≤H)
    (hsN : s^2≤(d+1:ℕ)) (hmax : (P:ℝ)^2*s^2≤(H:ℝ)*(d+1:ℕ)) :
    let U := A+H+2
    let M := U^2
    let keep := (jointGrid M).filter (fun r => ¬ (2^b≤r.den ∧ r.den≤P))
    let F (k : Fin H) := ∑ m ∈ roughChenPrimes d, let n := A+k-m
      (ArithmeticFunction.vonMangoldt n:ℂ)*(shiftedChenWeight N z y n:ℂ) -
        jointProjection keep M (clippedLambda U) (clippedShift U N z y) n
    let J := Icc b (Nat.log 2 P)
    let B := (Real.log U*121)*(2*T)*(harmonic M:ℝ)
    (((univ : Finset (Fin H)).filter (fun k => (J.card:ℝ)*levelCut < ‖F k‖)).card:ℝ) *
      levelCut^2*s^2 ≤ 4*(J.card:ℝ)*(H:ℝ)*(B*(1+(harmonic (P^2):ℝ))*((d+1:ℕ):ℝ))^2 := by
  classical
  intro U M keep F J B
  let a := clippedLambda U
  let c := clippedShift U N z y
  let mid := (jointGrid M).filter (fun r => 2^b≤r.den ∧ r.den≤P)
  have hlog := Real.log_natCast_nonneg U
  have h := weighted_joint_middle_window A H d M P b a c (Real.log U*121) T s levelCut hP
    (by omega) (by positivity) hT hτ (clipped_pair_bound U N z y hUN hcut) hs hlevel hsR hsH hsN hmax
  have hF (k : Fin H) : F k=∑ m ∈ roughChenPrimes d, jointProjection mid M a c (A+k-m) := by
    apply sum_congr rfl
    intro m hm
    have hmd := (mem_Ioc.mp (mem_roughChenPrimes.mp hm).1).2
    let n := A+k-m
    have hn : 2≤n := by dsimp only [n]; omega
    have hnU : n+2≤U := by dsimp only [n,U]; have := k.isLt; omega
    have he := sum_filter_add_sum_filter_not (jointGrid M) (fun r => 2^b≤r.den ∧ r.den≤P)
      (fun r => jointCoefficient M a c r*bvExp (-(n:ℝ)*(r:ℝ)))
    change jointProjection mid M a c n+jointProjection keep M a c n=_ at he
    rw [jointCoefficient_invert] at he
    rw [show periodSum M a c n=_ from clipped_period_exact U N z y n hn hnU] at he
    exact sub_eq_iff_eq_add.mpr he.symm
  simpa only [hF] using h

-- At the square-root window scale the joint-period cutoff reaches A^(7/10).
-- k supplies room for all divisor counts, harmonic sums and dyadic blocks.
private theorem joint_scale_constants : ∀ᶠ k : ℕ in atTop,
    2≤k ∧ 300000*Real.log (k:ℝ)+10≤k ∧
    (∀ l ∈ Ioc 0 (k^2100), 2*(l.divisors.card:ℝ)≤k) := by
  obtain ⟨C,hC,hτ⟩ :=
    MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.divisors_completion_loss
      (by norm_num : (0:ℝ)<1/4200)
  have hl := (isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0:ℝ)<1)).bound
    (by norm_num : 0<(1/600000:ℝ))
  have hroot := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (2*C)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hl,hroot,eventually_ge_atTop (20:ℕ)]
    with k hk hroot hk0
  have hkR : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  change ‖(Real.log (k:ℝ))^(1:ℝ)‖ ≤ 1/600000*‖(k:ℝ)^(1:ℝ)‖ at hk
  rw [Real.rpow_one,Real.rpow_one,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.log_natCast_nonneg _),
    abs_of_pos hkR] at hk
  refine ⟨by omega,by linarith only [hk,show (20:ℝ)≤k by exact_mod_cast hk0],?_⟩
  intro l hl
  have hlo := (mem_Ioc.mp hl).1
  have hhi := (mem_Ioc.mp hl).2
  have hd : (l.divisors.card:ℝ) ≤ C*(l:ℝ)^(1/4200:ℝ) :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith only [Real.log_natCast_nonneg l] :
      (1:ℝ)≤3+2*Real.log l)).trans (hτ l hlo)
  have hpower : (l:ℝ)^(1/4200:ℝ)≤(k:ℝ)^(1/2:ℝ) := calc
    _ ≤ ((k:ℝ)^2100)^(1/4200:ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg _)
      (by exact_mod_cast hhi) (by norm_num)
    _ = _ := by rw [←Real.rpow_natCast,←Real.rpow_mul hkR.le]; norm_num
  change 2*C≤(k:ℝ)^(1/2:ℝ) at hroot
  calc 2*(l.divisors.card:ℝ) ≤ (2*C)*(k:ℝ)^(1/2:ℝ) := by
         linarith only [hd,mul_le_mul_of_nonneg_left hpower hC.le]
       _ ≤ (k:ℝ)^(1/2:ℝ)*(k:ℝ)^(1/2:ℝ) := mul_le_mul_of_nonneg_right hroot (by positivity)
       _ = _ := by rw [←Real.rpow_add hkR]; norm_num

-- In every admissible window the middle frequencies of the complete mixed
-- convolution have a power-saving exceptional set.
theorem chen_square_window_full_weight : ∀ᶠ k : ℕ in atTop, ∀ A H N z y : ℕ,
    k^1024≤A → A≤k^1040 → A≤H^2 → H≤A → A+H+2≤N → N<(z+1)^11 →
    let d := A/2
    let U := A+H+2
    let M := U^2
    let P := k^728
    let b := Nat.clog 2 (k^32)
    let keep := (jointGrid M).filter (fun r => ¬ (2^b≤r.den ∧ r.den≤P))
    let F (i : Fin H) := ∑ m ∈ roughChenPrimes d, let n := A+i-m
      (ArithmeticFunction.vonMangoldt n:ℂ)*(shiftedChenWeight N z y n:ℂ) -
        jointProjection keep M (clippedLambda U) (clippedShift U N z y) n
    (((univ : Finset (Fin H)).filter (fun i => ((d+1:ℕ):ℝ)/(k:ℝ)^8 < ‖F i‖)).card:ℝ) *
      (k:ℝ)^16 ≤ H := by
  classical
  filter_upwards [joint_scale_constants] with k hconst
  obtain ⟨hk,hlogk,hdiv⟩ := hconst
  intro A H N z y hlo hhi hH hHA hN hcut d U M P b keep F
  let T := (k:ℝ)/2
  let s := (k:ℝ)^32
  let L := ((d+1:ℕ):ℝ)/(k:ℝ)^16
  let J := Icc b (Nat.log 2 P)
  have hkp : 0<k := by omega
  have hkR : (0:ℝ)<k := by exact_mod_cast hkp
  have hk1 : 1≤k := by omega
  have hP : 0<P := pow_pos hkp _
  have hd : d≤A := Nat.div_le_self _ _
  have hd2 : A≤2*(d+1) := by dsimp only [d]; omega
  have hA : 2≤A := by
    have h := Nat.pow_le_pow_right hkp (by decide : 1≤1024)
    rw [pow_one] at h
    omega
  have hB : k^512≤H := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    rw [←pow_mul]
    exact hlo.trans hH
  have hbig : k^1023≤d+1 := by
    apply Nat.le_of_mul_le_mul_left (c:=2) _ (by decide)
    exact (Nat.mul_le_mul_right _ hk).trans ((show k*k^1023=k^1024 by ring).le.trans (hlo.trans hd2))
  have hH' : s^2≤(H:ℝ) := by
    dsimp only [s]; rw [←pow_mul]
    exact_mod_cast (Nat.pow_le_pow_right hkp (by decide : 32*2≤512)).trans hB
  have hN' : s^2≤((d+1:ℕ):ℝ) := by
    dsimp only [s]; rw [←pow_mul]
    exact_mod_cast (Nat.pow_le_pow_right hkp (by decide : 32*2≤1023)).trans hbig
  have hmax : (P:ℝ)^2*s^2≤(H:ℝ)*((d+1:ℕ):ℝ) := by
    have h' : (k^728)^2*(k^32)^2≤H*(d+1) := calc
      _ = k^1520 := by ring
      _ ≤ k^(512+1023) := Nat.pow_le_pow_right hkp (by decide)
      _ = k^512*k^1023 := pow_add _ _ _
      _ ≤ _ := Nat.mul_le_mul hB hbig
    dsimp only [P,s]
    exact_mod_cast h'
  have hA4 : 4≤A := by
    have h₁ := Nat.pow_le_pow_left hk 2
    have h₂ := Nat.pow_le_pow_right hkp (by decide : 2≤1024)
    omega
  have hdA : d+2≤A := by dsimp only [d]; omega
  have hU : U≤k^1042 := calc
    _ ≤ 4*A := by dsimp only [U]; omega
    _ ≤ k^2*k^1040 := Nat.mul_le_mul (show 4≤k^2 from Nat.pow_le_pow_left hk 2) hhi
    _ = _ := by rw [←pow_add]
  have hM : M≤k^2100 := (Nat.pow_le_pow_left hU 2).trans (by
    rw [←pow_mul]; exact Nat.pow_le_pow_right hkp (by decide : 1042*2≤2100))
  have hτ (l : ℕ) (hl : l∈Ioc 0 M) : (l.divisors.card:ℝ)≤T := by
    have h := hdiv l ((Ioc_subset_Ioc_right hM) hl)
    dsimp only [T]; linarith only [h]
  have hsR : s≤(2:ℝ)^b := by
    dsimp only [s,b]
    exact_mod_cast Nat.le_pow_clog (by decide : 1<2) (k^32)
  have he := full_weight_middle_window A H d P b N z y T s L hP hdA hN hcut
    (by dsimp [T]; positivity) hτ (by dsimp [s]; positivity) (by dsimp [L]; positivity) hsR hH' hN' hmax
  have hlogU := Real.log_le_log (by dsimp only [U]; positivity : (0:ℝ)<U)
    (show (U:ℝ)≤(k:ℝ)^1042 by exact_mod_cast hU)
  rw [Real.log_pow] at hlogU
  change Real.log (U:ℝ)≤1042*Real.log (k:ℝ) at hlogU
  have hlogM : Real.log (M:ℝ)≤2084*Real.log (k:ℝ) := by
    dsimp only [M]; rw [Nat.cast_pow,Real.log_pow]
    change 2*Real.log (U:ℝ) ≤ _
    linarith only [hlogU]
  have hlogP : Real.log (P:ℝ)=728*Real.log (k:ℝ) := by simp [P,Real.log_pow]
  have hhm : (harmonic M:ℝ)≤k := (harmonic_le_one_add_log M).trans (by
    linarith only [hlogM,hlogk,Real.log_natCast_nonneg k])
  have hh2 : 1+(harmonic (P^2):ℝ)≤k := by
    have hh := harmonic_le_one_add_log (P^2)
    rw [Nat.cast_pow,Real.log_pow,hlogP] at hh
    change (harmonic (P^2):ℝ)≤1+2*(728*Real.log (k:ℝ)) at hh
    linarith only [hh,hlogk,Real.log_natCast_nonneg k]
  have hlog2 : 1/2≤Real.log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at hh ⊢
    exact hh
  have hJ : (J.card:ℝ)≤k := by
    have hh := Real.log_le_log (by positivity : (0:ℝ)<2^(Nat.log 2 P))
      (show (2:ℝ)^(Nat.log 2 P)≤P by exact_mod_cast Nat.pow_log_le_self 2 hP.ne')
    rw [Real.log_pow,hlogP] at hh
    have hcard : J.card≤Nat.log 2 P+1 := by dsimp only [J]; rw [Nat.card_Icc]; omega
    linarith only [show (J.card:ℝ)≤(Nat.log 2 P:ℝ)+1 by exact_mod_cast hcard,hh,
      mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (Nat.log 2 P) (α:=ℝ)),hlogk,Real.log_natCast_nonneg k]
  let B := (Real.log U*121)*(2*T)*(harmonic M:ℝ)
  have hhn (m : ℕ) : 0≤(harmonic m:ℝ) := by
    rw [harmonic_eq_sum_Icc,Rat.cast_sum]
    exact sum_nonneg (fun _ _ => by simp only [Rat.cast_inv,Rat.cast_natCast]; positivity)
  have h0 := Real.log_natCast_nonneg U
  have hB0 : 0≤B := by dsimp only [B,T]; have := hhn M; positivity
  have hprod : 2*(B*(1+(harmonic (P^2):ℝ)))≤(k:ℝ)^4 := calc
    _ = (242*Real.log U)*(2*T)*(harmonic M:ℝ)*(1+(harmonic (P^2):ℝ)) := by dsimp only [B]; ring
    _ ≤ (k:ℝ)*k*k*k := by
      have h₁ : 242*Real.log U≤k := by linarith only [hlogU,hlogk,Real.log_natCast_nonneg k]
      have h₂ : 2*T≤(k:ℝ) := by dsimp only [T]; linarith
      have h₃ := hhn M
      have h₄ := hhn (P^2)
      gcongr
    _ = _ := by ring
  have hpow := pow_le_pow_left₀ (show 0≤2*(B*(1+(harmonic (P^2):ℝ))) by have := hhn (P^2); positivity) hprod 2
  have hJ' : (J.card:ℝ)≤(k:ℝ)^8 := hJ.trans (by exact_mod_cast (show k≤k^8 by
    simpa only [pow_one] using Nat.pow_le_pow_right hkp (by decide : 1≤8)))
  let E := univ.filter (fun i : Fin H => (J.card:ℝ)*L < ‖F i‖)
  let G := univ.filter (fun i : Fin H => ((d+1:ℕ):ℝ)/(k:ℝ)^8 < ‖F i‖)
  have hsub : G⊆E := by
    intro i hi
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    apply lt_of_le_of_lt _ (mem_filter.mp hi).2
    calc (J.card:ℝ)*L ≤ (k:ℝ)^8*L := mul_le_mul_of_nonneg_right hJ' (by dsimp [L]; positivity)
         _ = _ := by dsimp only [L]; field_simp <;> ring
  change (E.card:ℝ)*L^2*s^2 ≤ 4*(J.card:ℝ)*(H:ℝ)*(B*(1+(harmonic (P^2):ℝ))*((d+1:ℕ):ℝ))^2 at he
  have hRH : 4*(J.card:ℝ)*(H:ℝ)*(B*(1+(harmonic (P^2):ℝ))*((d+1:ℕ):ℝ))^2 ≤
      (H:ℝ)*((d+1:ℕ):ℝ)^2*(k:ℝ)^16 := calc
    _ = (H:ℝ)*((d+1:ℕ):ℝ)^2*((J.card:ℝ)*(2*(B*(1+(harmonic (P^2):ℝ))))^2) := by ring
    _ ≤ (H:ℝ)*((d+1:ℕ):ℝ)^2*((k:ℝ)^8*((k:ℝ)^4)^2) := by gcongr
    _ = _ := by ring
  have heq : L^2*s^2 = ((d+1:ℕ):ℝ)^2*(k:ℝ)^32 := by dsimp only [L,s]; field_simp <;> ring
  have hdpos : (0:ℝ)<((d+1:ℕ):ℝ) := by positivity
  change (G.card:ℝ)*(k:ℝ)^16≤H
  apply le_of_mul_le_mul_right (a:=((d+1:ℕ):ℝ)^2*(k:ℝ)^16) _ (by positivity)
  have hcard : (G.card:ℝ)≤(E.card:ℝ) := by exact_mod_cast card_le_card hsub
  rw [mul_assoc (E.card:ℝ),heq] at he
  calc _ = (G.card:ℝ)*(((d+1:ℕ):ℝ)^2*(k:ℝ)^32) := by ring
       _ ≤ (E.card:ℝ)*(((d+1:ℕ):ℝ)^2*(k:ℝ)^32) := mul_le_mul_of_nonneg_right hcard (by positivity)
       _ ≤ _ := (he.trans hRH).trans_eq (by ring)

private theorem scale_all_starts (T : ℕ) : ∀ᶠ A : ℕ in atTop, ∃ j : ℕ,
    let k := 2^j
    T≤k ∧ 2≤k ∧ k^1024≤A ∧ A≤k^1040 := by
  let t := max 64 T
  filter_upwards [eventually_ge_atTop (2^(1024*t))] with A hA
  have hpos : 0<A := (pow_pos (by decide : 0<2) _).trans_le hA
  let u := Nat.log 2 A
  let j := u/1024
  let k := 2^j
  have ht : t≤j := (Nat.le_div_iff_mul_le (by decide : 0<1024)).mpr (by
    rw [mul_comm]; exact (Nat.le_log_iff_pow_le (by decide : 1<2) hpos.ne').mpr hA)
  have hj : 64≤j := (le_max_left _ _).trans ht
  have hk : T≤k := ((le_max_right _ _).trans ht).trans j.lt_two_pow_self.le
  have hk64 : 2^64≤k := Nat.pow_le_pow_right (by decide) hj
  have hmax : u+1≤1024+j*1024 := by dsimp only [j]; omega
  have hfac : 2^1024≤k^16 := by
    calc _ = (2^64)^16 := (pow_mul (2:ℕ) 64 16)
         _ ≤ _ := Nat.pow_le_pow_left hk64 16
  refine ⟨j,hk,by change 2≤k; exact (show 2≤2^64 by decide).trans hk64,?_,?_⟩
  · change (2^j)^1024≤A
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self u 1024)).trans (Nat.pow_log_le_self 2 hpos.ne')
  · calc A ≤ 2^(u+1) := (Nat.lt_pow_succ_log_self (by decide : 1<2) A).le
         _ ≤ 2^(1024+j*1024) := Nat.pow_le_pow_right (by decide) hmax
         _ = 2^1024*k^1024 := by rw [pow_add,pow_mul]
         _ ≤ k^16*k^1024 := Nat.mul_le_mul_right _ hfac
         _ = k^1040 := (pow_add k 16 1024).symm

-- At every admissible start, for the actual mixed convolution only rational
-- frequencies below A^(1/32) or above A^(7/10) remain to be estimated.
theorem chen_mixed_window_frequency_tails : ∀ᶠ A : ℕ in atTop,
    ∃ b P : ℕ, (2:ℝ)^b≤(A:ℝ)^(1/32:ℝ) ∧ (A:ℝ)^(7/10:ℝ)≤P ∧
      (P:ℝ)≤(A:ℝ)^(91/128:ℝ) ∧ ∀ H N z y : ℕ,
      A≤H^2 → H≤A → A+H+2≤N → N<(z+1)^11 →
      let d := A/2
      let U := A+H+2
      let M := U^2
      let keep := (jointGrid M).filter (fun r => ¬(2^b≤r.den ∧ r.den≤P))
      let F (i : Fin H) := ∑ m ∈ roughChenPrimes d, let n := A+i-m
        (ArithmeticFunction.vonMangoldt n:ℂ)*(shiftedChenWeight N z y n:ℂ) -
          jointProjection keep M (clippedLambda U) (clippedShift U N z y) n
      (((univ : Finset (Fin H)).filter (fun i => (A:ℝ)^(1-1/130:ℝ) < ‖F i‖)).card:ℝ)
        ≤ (H:ℝ)^(1-1/65:ℝ) := by
  classical
  obtain ⟨T,hT⟩ := eventually_atTop.mp chen_square_window_full_weight
  filter_upwards [scale_all_starts T,eventually_ge_atTop (4:ℕ)] with A hA hA4
  obtain ⟨j,hkT,hk2,hlo,hhi⟩ := hA
  let k := 2^j
  let b := Nat.clog 2 (k^32)
  let P := k^728
  have hx : (0:ℝ)<A := by exact_mod_cast (show 0<A by omega)
  have hk : (0:ℝ)<k := by exact_mod_cast (pow_pos (by decide : 0<2) j)
  have hlow (a : ℕ) (v : ℝ) (hv : 0≤v) (eqn : (1024:ℝ)*v=a) :
      (k:ℝ)^a≤(A:ℝ)^v := by
    have h := Real.rpow_le_rpow (by positivity : (0:ℝ)≤(k:ℝ)^1024)
      (by exact_mod_cast hlo : (k:ℝ)^1024≤A) hv
    rw [←Real.rpow_natCast,←Real.rpow_mul hk.le] at h
    change (k:ℝ)^((1024:ℝ)*v)≤_ at h
    rwa [eqn,Real.rpow_natCast] at h
  have hhigh (a : ℕ) (v : ℝ) (hv : 0≤v) (eqn : (1040:ℝ)*v=a) :
      (A:ℝ)^v≤(k:ℝ)^a := by
    have h := Real.rpow_le_rpow hx.le (by exact_mod_cast hhi : (A:ℝ)≤(k:ℝ)^1040) hv
    rw [←Real.rpow_natCast,←Real.rpow_mul hk.le] at h
    change _≤(k:ℝ)^((1040:ℝ)*v) at h
    rwa [eqn,Real.rpow_natCast] at h
  have hb : (2:ℝ)^b=(k:ℝ)^32 := by
    dsimp only [b,k]
    rw [←pow_mul,Nat.clog_pow 2 _ (by decide)]
    push_cast
    rw [pow_mul]
  refine ⟨b,P,hb.trans_le (hlow 32 _ (by norm_num) (by norm_num)),?_,?_,?_⟩
  · dsimp only [P]; rw [Nat.cast_pow]; exact hhigh _ _ (by norm_num) (by norm_num)
  · dsimp only [P]; rw [Nat.cast_pow]; exact hlow _ _ (by norm_num) (by norm_num)
  intro H N z y hH hHA hN hcut d U M keep F
  have hHpos : (0:ℝ)<H := by
    have hpos : 0<H := by
      by_contra! h
      have hzero : H=0 := by omega
      rw [hzero] at hH
      norm_num at hH
      omega
    exact_mod_cast hpos
  have he := hT k hkT A H N z y hlo hhi hH hHA hN hcut
  let E := univ.filter (fun i : Fin H => ((d+1:ℕ):ℝ)/(k:ℝ)^8 < ‖F i‖)
  let G := univ.filter (fun i : Fin H => (A:ℝ)^(1-1/130:ℝ) < ‖F i‖)
  have hbound : ((d+1:ℕ):ℝ)/(k:ℝ)^8 ≤ (A:ℝ)^(1-1/130:ℝ) := by
    rw [Real.rpow_sub hx,Real.rpow_one]
    apply div_le_div₀ (by positivity) (by exact_mod_cast (show d+1≤A by dsimp only [d]; omega))
      (Real.rpow_pos_of_pos hx _) (hhigh 8 _ (by norm_num) (by norm_num))
  have hsub : G⊆E := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,hbound.trans_lt (mem_filter.mp hi).2⟩
  change (E.card:ℝ)*(k:ℝ)^16≤H at he
  change (G.card:ℝ)≤(H:ℝ)^(1-1/65:ℝ)
  rw [Real.rpow_sub hHpos,Real.rpow_one,le_div_iff₀ (Real.rpow_pos_of_pos hHpos _)]
  have hHk := (Real.rpow_le_rpow hHpos.le (show (H:ℝ)≤A by exact_mod_cast hHA) (by norm_num : (0:ℝ)≤1/65)).trans
    (hhigh 16 _ (by norm_num) (by norm_num))
  exact (mul_le_mul (by exact_mod_cast card_le_card hsub) hHk (Real.rpow_nonneg hHpos.le _) (Nat.cast_nonneg _)).trans he

-- On an exceptional target the mixed von Mangoldt sum receives positive
-- leakage only from prime powers and repeated large factors of the shift.
theorem chen_mixed_exception_upper (X H n d U N z y t : ℕ) (hn : n∈exceptions X H)
    (hd : d+2≤X) (hnU : n≤U) (hz : 0<z) (ht : 0<t) (hpow : t^4≤U) (hsize : N≤4*U^2)
    (hcut : N<(z+1)^11) (hw : N<(z+1)*y^3) :
    (∑ m ∈ roughChenPrimes d, let p := n-m
        (ArithmeticFunction.vonMangoldt p:ℝ)*shiftedChenWeight N z y p) ≤
      Real.log (U:ℝ)*(5*((58*(U/t):ℕ):ℝ)+((N/z:ℕ):ℝ)) := by
  classical
  let P := roughChenPrimes d
  let I := Icc 0 U
  let f (p : ℕ) := normalizedLambda p*shiftedChenWeight N z y p
  let e (p : ℕ) := |f p-chenMinorant N z y p|+squareError N z p
  have hnon (p : ℕ) : 0≤e p := by
    have hsq : 0≤ squareError N z p := by unfold squareError; split <;> norm_num
    exact add_nonneg (abs_nonneg _) hsq
  have hb := mem_filter.mp hn
  have hx := (mem_Icc.mp hb.1).1
  have hm (m : ℕ) (hm : m∈P) : m≤d := (mem_Ioc.mp (mem_roughChenPrimes.mp hm).1).2
  have hp (m : ℕ) (hm' : m∈P) : ¬chen (n-m) := by
    intro h
    exact hb.2.2 ⟨n-m,m,h,(mem_roughChenPrimes.mp hm').2.2.1,Nat.sub_add_cancel (by have := hm m hm'; omega)⟩
  have hpoint (m : ℕ) (hm' : m∈P) :
      (ArithmeticFunction.vonMangoldt (n-m):ℝ)*shiftedChenWeight N z y (n-m) ≤ Real.log U*e (n-m) := by
    let p := n-m
    have hp0 : 2≤p := by dsimp only [p]; have := hm m hm'; omega
    have hpu : p≤U := (Nat.sub_le n m).trans hnU
    have hl : 0<Real.log (p:ℝ) := Real.log_pos (by exact_mod_cast (show 1<p by omega))
    have hlog := Real.log_le_log (by exact_mod_cast (show 0<p by omega) : (0:ℝ)<p)
      (by exact_mod_cast hpu : (p:ℝ)≤U)
    have hmin : chenMinorant N z y p≤ squareError N z p := by
      simpa only [chenIndicator,show ¬chen p from hp m hm',ite_false,zero_add] using chenMinorant_le N z y p hw
    have hf : f p≤e p := by dsimp only [e]; linarith only [le_abs_self (f p-chenMinorant N z y p),hmin]
    change ArithmeticFunction.vonMangoldt p*shiftedChenWeight N z y p≤_
    calc _ = Real.log p * f p := by dsimp only [f,normalizedLambda]; field_simp [hl.ne'] <;> ring
         _ ≤ Real.log p*e p := mul_le_mul_of_nonneg_left hf hl.le
         _ ≤ _ := mul_le_mul_of_nonneg_right hlog (hnon p)
  have hmap : P.image (fun m => n-m) ⊆ I := by
    apply image_subset_iff.mpr
    exact fun m _ => mem_Icc.mpr ⟨Nat.zero_le _,(Nat.sub_le n m).trans hnU⟩
  have hinj : Set.InjOn (fun m => n-m) (P:Set ℕ) := by
    intro m h₁ k h₂ he
    change n-m=n-k at he
    have := hm m h₁
    have := hm k h₂
    omega
  have hcorr := chen_mangoldt_box_error 0 U N z y t ht hpow hsize hcut
  have herr : ∑ p ∈ I, |f p-chenMinorant N z y p|≤5*((58*(U/t):ℕ):ℝ) := by
    simpa only [f,I,zero_add] using hcorr
  have hI : I=range (U+1) := by ext p; simp [I]
  have hsq : ∑ p ∈ I,squareError N z p≤((N/z:ℕ):ℝ) := by
    rw [hI]
    exact (squareError_sum (fun p => p) (fun _ _ _ _ h => h)).trans (by exact_mod_cast largeSquares_card N z hz)
  have hs : (∑ m ∈ P,e (n-m))≤5*((58*(U/t):ℕ):ℝ)+((N/z:ℕ):ℝ) := calc
    _ = ∑ p ∈ P.image (fun m => n-m),e p := (sum_image hinj).symm
    _ ≤ ∑ p ∈ I,e p := sum_le_sum_of_subset_of_nonneg hmap (fun p _ _ => hnon p)
    _ ≤ _ := by dsimp only [e]; rw [sum_add_distrib]; exact add_le_add herr hsq
  apply (sum_le_sum hpoint).trans
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left hs (Real.log_natCast_nonneg U)

-- Natural sieve cutoffs give a power saving for the exceptional-target leakage.
private theorem mixed_cutoffs : ∀ᶠ A : ℕ in atTop, ∃ z y : ℕ, ∀ H : ℕ, H≤A →
    let U := A+H+2
    0<z ∧ z^4≤U ∧ U<(z+1)^11 ∧ U<(z+1)*y^3 ∧
      Real.log U*(5*((58*(U/z):ℕ):ℝ)+((U/z:ℕ):ℝ)) ≤ (A:ℝ)^(1-1/130:ℝ) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp joint_scale_constants
  filter_upwards [scale_all_starts T,eventually_ge_atTop (4:ℕ)] with A hA hA4
  obtain ⟨j,hTj,hk2,hlo,hhi⟩ := hA
  let k := 2^j
  let z := k^128
  let y := k^347
  have hk2' : 2≤k := hk2
  have hkpos : 0<k := by omega
  have hkr : (0:ℝ)<k := by exact_mod_cast hkpos
  have hz : 0<z := pow_pos hkpos _
  have hap : (0:ℝ)<A := by exact_mod_cast (show 0<A by omega)
  obtain ⟨_,hlog,_⟩ := hT k hTj
  have hmono {a b : ℕ} (h : a≤b) : k^a≤k^b := Nat.pow_le_pow_right hkpos h
  refine ⟨z,y,?_⟩
  intro H hHA U
  have hu : U≤3*A := by dsimp only [U]; omega
  have hku : U≤k^1042 := calc
    _ ≤ 3*A := hu
    _ ≤ k^2*k^1040 := Nat.mul_le_mul (show 3≤k^2 from (by norm_num : 3≤2^2).trans (Nat.pow_le_pow_left hk2' 2)) hhi
    _ = _ := (pow_add k 2 1040).symm
  have hz4 : z^4≤U := by
    dsimp only [z]; rw [←pow_mul]; exact ((hmono (by decide : 128*4≤1024)).trans hlo).trans (by dsimp [U]; omega)
  have hstrict : k^1042<k^1043 := Nat.pow_lt_pow_right hk2' (by decide)
  have huc : U < (z+1)^11 := calc
    _ < k^1043 := hku.trans_lt hstrict
    _ ≤ k^(128*11) := hmono (by decide : 1043≤128*11)
    _ = z^11 := pow_mul k 128 11
    _ ≤ _ := Nat.pow_le_pow_left (Nat.le_succ _) _
  have hwy : U < (z+1)*y^3 := calc
    _ < k^1043 := hku.trans_lt hstrict
    _ ≤ k^(128+347*3) := hmono (by decide : 1043≤128+347*3)
    _ = z*y^3 := by rw [pow_add, pow_mul k 347 3]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)
  refine ⟨hz,hz4,huc,hwy,?_⟩
  have hlu := Real.log_le_log (by dsimp only [U]; positivity : (0:ℝ)<U)
    (show (U:ℝ)≤(k:ℝ)^1042 by exact_mod_cast hku)
  rw [Real.log_pow] at hlu
  change Real.log (U:ℝ)≤1042*Real.log (k:ℝ) at hlu
  have hl : Real.log (U:ℝ)≤k := by linarith only [hlu,hlog,Real.log_natCast_nonneg k]
  have h9 : 873*k^9≤z := calc
    _ ≤ k^119*k^9 := Nat.mul_le_mul_right _ ((by decide : 873≤2^10).trans
      ((Nat.pow_le_pow_left hk2' 10).trans (hmono (by decide))))
    _ = _ := (pow_add k 119 9).symm
  let B := U/z
  have hq : B*z≤3*A := (Nat.div_mul_le_self U z).trans hu
  have hb : 291*B*k^9≤A := by
    have ht := (Nat.mul_le_mul_left B h9).trans hq
    nlinarith only [ht]
  have hpow := Real.rpow_le_rpow hap.le (by exact_mod_cast hhi : (A:ℝ)≤(k:ℝ)^1040) (by norm_num : (0:ℝ)≤1/130)
  rw [←Real.rpow_natCast,←Real.rpow_mul hkr.le] at hpow
  change (A:ℝ)^(1/130:ℝ)≤(k:ℝ)^((1040:ℝ)*(1/130)) at hpow
  norm_num at hpow
  rw [Real.rpow_sub hap,Real.rpow_one,le_div_iff₀ (Real.rpow_pos_of_pos hap _)]
  change Real.log (U:ℝ)*(5*(((58*B:ℕ):ℝ))+(B:ℝ))*_≤A
  push_cast
  calc _ ≤ (k:ℝ)*(5*(58*(B:ℝ))+B)*(k:ℝ)^8 := by gcongr
       _ = 291*(B:ℝ)*(k:ℝ)^9 := by ring
       _ ≤ _ := by exact_mod_cast hb

theorem chen_retained_exception_count : ∀ᶠ A : ℕ in atTop, ∃ b P z y : ℕ,
    (2:ℝ)^b≤(A:ℝ)^(1/32:ℝ) ∧ (A:ℝ)^(7/10:ℝ)≤P ∧ (P:ℝ)≤(A:ℝ)^(91/128:ℝ) ∧
    ∀ H : ℕ, A≤H^2 → H≤A →
    let U := A+H+2
    let keep := (jointGrid (U^2)).filter (fun r => ¬(2^b≤r.den ∧ r.den≤P))
    let R (i : Fin H) := (∑ m ∈ roughChenPrimes (A/2),
      jointProjection keep (U^2) (clippedLambda U) (clippedShift U U z y) (A+i-m)).re
    ((exceptions A H).card:ℝ) ≤ 1+(H:ℝ)^(1-1/65:ℝ) +
      (((univ : Finset (Fin H)).filter (fun i => (Nat.mod (A+i.val) 6)=4 ∧ R i≤2*(A:ℝ)^(1-1/130:ℝ))).card:ℝ) := by
  classical
  filter_upwards [chen_mixed_window_frequency_tails,mixed_cutoffs,eventually_ge_atTop (4:ℕ)] with A hfreq hcut hA
  obtain ⟨b,P,hb,hP,hP',hmain⟩ := hfreq
  obtain ⟨z,y,hzy⟩ := hcut
  refine ⟨b,P,z,y,hb,hP,hP',?_⟩
  intro H hH hHA U keep R
  obtain ⟨hz,hz4,hzc,hw,hnum⟩ := hzy H hHA
  let L := (A:ℝ)^(1-1/130:ℝ)
  let E := (univ : Finset (Fin H)).filter fun i => A+i.val∈exceptions A H
  let S := (univ : Finset (Fin H)).filter fun i => (Nat.mod (A+i.val) 6)=4 ∧ R i≤2*L
  let F (i : Fin H) := ∑ m ∈ roughChenPrimes (A/2), let p := A+i-m
    (ArithmeticFunction.vonMangoldt p:ℂ)*(shiftedChenWeight U z y p:ℂ) -
      jointProjection keep (U^2) (clippedLambda U) (clippedShift U U z y) p
  let B := univ.filter (fun i : Fin H => L < ‖F i‖)
  have he : (B.card:ℝ)≤(H:ℝ)^(1-1/65:ℝ) := hmain H U z y hH hHA le_rfl hzc
  have hsum : E⊆B∪S := by
    intro i hi
    have hn := (mem_filter.mp hi).2
    have hmod : (Nat.mod (A+i.val) 6)=4 := (mem_filter.mp hn).2.1
    by_cases hg : R i≤2*L
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hmod,hg⟩)
    have hm := chen_mixed_exception_upper A H (A+i) (A/2) U U z y z hn (by omega)
      (by dsimp only [U]; have := i.isLt; omega) hz hz hz4 (by dsimp only [U]; nlinarith) hzc hw
    have hre : (F i).re =
        (∑ m ∈ roughChenPrimes (A/2), ArithmeticFunction.vonMangoldt (A+i-m)*shiftedChenWeight U z y (A+i-m))-R i := by
      simp only [F,R,sum_sub_distrib,Complex.sub_re,Complex.re_sum,←Complex.ofReal_mul,Complex.ofReal_re]
    apply mem_union_left _ (mem_filter.mpr ⟨mem_univ _,?_⟩)
    have hnorm := (neg_le_neg (Complex.abs_re_le_norm (F i))).trans (neg_abs_le (F i).re)
    rw [hre] at hnorm
    have hmass := hm.trans hnum
    change _≤L at hmass
    dsimp only at hmass
    linarith only [hmass,hnorm,hg]
  have hES : (E.card:ℝ)≤(B.card:ℝ)+S.card := by exact_mod_cast (card_le_card hsum).trans (card_union_le _ _)
  have hcover : exceptions A H ⊆ insert (A+H) (E.image (fun i => A+i.val)) := by
    intro n hn
    obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp hn).1
    by_cases h : n=A+H
    · exact mem_insert.mpr (Or.inl h)
    let i : Fin H := ⟨n-A,by omega⟩
    have hi : A+i.val=n := by dsimp only [i]; omega
    exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi ▸ hn⟩,hi⟩))
  have hc : (exceptions A H).card≤E.card+1 := (card_le_card hcover).trans
    ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1))
  change ((exceptions A H).card:ℝ)≤1+_+S.card
  linarith only [show ((exceptions A H).card:ℝ)≤(E.card:ℝ)+1 by exact_mod_cast hc,hES,he]

-- The local switched boxes and the last-prime integral use the verified
-- community module Conjectures.Cuts.Taske724d7d203de1af512de02c5.
private noncomputable abbrev maskedSeq (x j : ℕ) (α : ℕ→ℝ) :=
  Taske724d7d203de1af512de02c5_convSeq α (TSw_beta x j) (TSw_M x j) (TSw_U x j)

private theorem maskedSeq_bounds (x j : ℕ) (α : ℕ→ℝ) (hα : ∀ m, 0≤α m ∧ α m≤TSw_alpha x j m) (n : ℕ) :
    0≤ maskedSeq x j α n ∧ maskedSeq x j α n≤TSw_seq x j n := by
  classical
  unfold maskedSeq TSw_seq Taske724d7d203de1af512de02c5_convSeq
  constructor
  · exact sum_nonneg fun m _ => sum_nonneg fun k _ => by
      split <;> first | exact mul_nonneg (hα m).1 (TSw_beta_nonneg _ _ _) | rfl
  · exact sum_le_sum fun m _ => sum_le_sum fun k _ => by
      split <;> first | exact mul_le_mul_of_nonneg_right (hα m).2 (TSw_beta_nonneg _ _ _) | rfl

private noncomputable def maskedBoxSieve (x j : ℕ) (α : ℕ→ℝ) (hα : ∀ m, 0≤α m ∧ α m≤TSw_alpha x j m) :
    BoundingSieve :=
  let b := 2*switchProduct x-2
  { forwardBoxSieve x j with
    weights := fun m => maskedSeq x j α (m-b)
    weights_nonneg := fun m => (maskedSeq_bounds _ _ _ hα _).1
    totalMass := ∑ n ∈ Icc 1 (TSw_M x j*TSw_U x j), maskedSeq x j α n }

private theorem maskedBox_mult (x j d : ℕ) (α : ℕ→ℝ) (hα : ∀ m, 0≤α m ∧ α m≤TSw_alpha x j m)
    (hd : d∣switchProduct x) :
    (maskedBoxSieve x j α hα).multSum d =
      switchedClassMass (maskedSeq x j α) (TSw_M x j*TSw_U x j) d 2 := by
  classical
  unfold BoundingSieve.multSum switchedClassMass
  simp only [maskedBoxSieve,forwardBoxSieve]
  rw [Finset.sum_image,Finset.sum_filter]
  · apply sum_congr rfl
    intro n _
    simp only [Nat.add_sub_cancel,forwardBox_shift hd]
  · exact fun _ _ _ _ h => Nat.add_right_cancel h

-- The loss from replacing the coprime mass by the total mass is monotone in
-- the nonnegative cofactor weight. Bound it once using the genuine unmasked box.
private theorem maskedBox_rem (x j d : ℕ) (α : ℕ→ℝ) (hα : ∀ m, 0≤α m ∧ α m≤TSw_alpha x j m)
    (hd : d∣switchProduct x) :
    let Δ (a : ℕ→ℝ) := Taske724d7d203de1af512de02c5_convDelta a (TSw_beta x j)
      (TSw_M x j) (TSw_U x j) d 2
    |(maskedBoxSieve x j α hα).rem d| ≤ |(forwardBoxSieve x j).rem d|+|Δ α|+|Δ (TSw_alpha x j)| := by
  classical
  intro Δ
  let I := Icc 1 (TSw_M x j*TSw_U x j)
  let k : ℝ := (d.totient:ℝ)⁻¹
  let B (a : ℕ→ℝ) := k*(∑ n ∈ I.filter (fun n => ¬n.Coprime d), maskedSeq x j a n)
  have hk : 0≤k := by dsimp only [k]; positivity
  have hB : 0≤B α := mul_nonneg hk (sum_nonneg fun n _ => (maskedSeq_bounds _ _ _ hα n).1)
  have hB' : B α≤B (TSw_alpha x j) := mul_le_mul_of_nonneg_left (sum_le_sum
    fun n _ => (maskedSeq_bounds _ _ _ hα n).2) hk
  have he (a : ℕ→ℝ) :
      switchedClassMass (maskedSeq x j a) (TSw_M x j*TSw_U x j) d 2 -
        k*(∑ n ∈ I, maskedSeq x j a n) = Δ a-B a := by
    have hsplit := sum_filter_add_sum_filter_not I (fun n => n.Coprime d) (maskedSeq x j a)
    rw [←hsplit]
    dsimp only [Δ,B,Taske724d7d203de1af512de02c5_convDelta,switchedClassMass,Nat.ModEq,
      maskedSeq,k,I,one_div]
    rw [mul_add,sub_add_eq_sub_sub,one_div]
    first | rfl | rfl' | congr!
  have hf : (maskedBoxSieve x j α hα).rem d=Δ α-B α := by
    unfold BoundingSieve.rem
    rw [maskedBox_mult _ _ _ _ _ hd]
    exact he α
  have hg : (forwardBoxSieve x j).rem d=Δ (TSw_alpha x j)-B (TSw_alpha x j) := by
    unfold BoundingSieve.rem
    rw [forwardBox_mult _ _ _ hd]
    exact he (TSw_alpha x j)
  rw [hf,hg]
  have hab := abs_sub (Δ α) (B α)
  rw [abs_of_nonneg hB] at hab
  linarith only [hab,hB',le_abs_self (Δ (TSw_alpha x j)),neg_abs_le (Δ (TSw_alpha x j)-B (TSw_alpha x j))]


theorem chen_masked_switched_sieve_error : ∃ C : ℝ, 0<C ∧ ∀ᶠ x : ℕ in atTop,
    ∀ (α : ℕ→ℕ→ℝ) (hα : ∀ j m, 0≤α j m ∧ α j m≤TSw_alpha x j m),
    let D := Taske724d7d203de1af512de02c5_level x
    (∑ j ∈ range (TSw_J x), upperErrSum (maskedBoxSieve x j (α j) (hα j)) D
      (upperRosserWeight (switchProduct x) D)) ≤ C*x*(Real.log x)^(-(39:ℝ)) := by
  classical
  obtain ⟨C,hC,h⟩ := chen_masked_switched_progressions
  obtain ⟨K,hK,hfull⟩ := chen_forward_switched_sieve_error
  refine ⟨K+2*C,by positivity,?_⟩
  filter_upwards [h,hfull] with x hx hbase
  intro α hα D
  let w := upperRosserWeight (switchProduct x) D
  let I := Icc 1 D
  let S := (switchProduct x).divisors.filter (fun d => d<D)
  let J := range (TSw_J x)
  let a (d : ℕ) := if (2:ℕ).Coprime d then (Nat.mod 2 d) else (Nat.mod 1 d)
  have ha (j d : ℕ) (hd : d∈I) : a d<d ∧ (a d).Coprime d := by
    have hd0 := (mem_Icc.mp hd).1
    dsimp only [a]; split <;> rename_i h
    · exact ⟨Nat.mod_lt _ hd0,(ZMod.coprime_mod_iff_coprime _ _).mpr h⟩
    · exact ⟨Nat.mod_lt _ hd0,(ZMod.coprime_mod_iff_coprime _ _).mpr (Nat.coprime_one_left _)⟩
  let err (g : ℕ→ℕ→ℝ) (j d : ℕ) := |Taske724d7d203de1af512de02c5_convDelta (g j) (TSw_beta x j)
    (TSw_M x j) (TSw_U x j) d (a d)|
  have hs : S ⊆ I := by
    intro d hd
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp hd).1,(mem_filter.mp hd).2.le⟩
  have hsum (g : ℕ→ℕ→ℝ) (hg : ∀ j m, |g j m|≤TSw_alpha x j m) :
      (∑ j ∈ J, ∑ d ∈ S, err g j d)≤C*x*(Real.log x)^(-(39:ℝ)) := by
    exact (sum_le_sum (s:=J) (fun j _ => sum_le_sum_of_subset_of_nonneg hs
      (fun d _ _ => abs_nonneg _))).trans (hx g hg (fun _ d => a d) ha)
  have he₁ := hsum α (fun j m => by rw [abs_of_nonneg (hα j m).1]; exact (hα j m).2)
  have he₂ := hsum (TSw_alpha x) (fun j m => (abs_of_nonneg (TSw_alpha_nonneg x j m)).le)
  have hmask (j : ℕ) : upperErrSum (maskedBoxSieve x j (α j) (hα j)) D w ≤
      upperErrSum (forwardBoxSieve x j) D w+(∑ d ∈ S,err α j d)+∑ d ∈ S,err (TSw_alpha x) j d := by
    change (∑ d ∈ S, |w d| *_) ≤ (∑ d ∈ S, |w d| *_)+_+_
    rw [←sum_add_distrib,←sum_add_distrib]
    apply sum_le_sum
    intro d hd
    have hdvd := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
    have hc := (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_oddProd_coprime_two
      (Taske724d7d203de1af512de02c5_w x)).of_dvd_right hdvd
    have hwt := abs_upperRosserWeight_le_one (switchProduct x) D d
    have hrem := maskedBox_rem x j d (α j) (hα j) hdvd
    have hval (g : ℕ→ℕ→ℝ) : err g j d =
        |Taske724d7d203de1af512de02c5_convDelta (g j) (TSw_beta x j) (TSw_M x j) (TSw_U x j) d 2| := by
      have ha' : a d=(Nat.mod 2 d) := if_pos hc
      dsimp only [err]
      rw [ha']
      simp only [Taske724d7d203de1af512de02c5_convDelta,natMod_library,Nat.mod_mod]
    dsimp only at hrem
    rw [←hval α,←hval (TSw_alpha x)] at hrem
    have hh := mul_le_mul_of_nonneg_left hrem (abs_nonneg (w d))
    rw [mul_add,mul_add] at hh
    exact hh.trans (add_le_add (add_le_add le_rfl
      (mul_le_of_le_one_left (abs_nonneg _) hwt)) (mul_le_of_le_one_left (abs_nonneg _) hwt))
  have ht := sum_le_sum (s:=J) (fun j _ => hmask j)
  simp only [sum_add_distrib] at ht
  change (∑ j ∈ J,upperErrSum (forwardBoxSieve x j) D w)≤_ at hbase
  exact ht.trans ((add_le_add (add_le_add hbase he₁) he₂).trans_eq (by ring))

private theorem masked_prime_upper (x j : ℕ) (α : ℕ→ℝ) (hα : ∀ m, 0≤α m ∧ α m≤TSw_alpha x j m)
    (hw : 2*(Taske724d7d203de1af512de02c5_w x+2) ≤ x) :
    (∑ n ∈ Finset.Icc 1 (TSw_M x j*TSw_U x j),
      maskedSeq x j α n * (if (n-2).Prime then 1 else 0)) ≤ (maskedBoxSieve x j α hα).siftedSum := by
  classical
  let P := switchProduct x
  let b := 2*P-2
  have he : (maskedBoxSieve x j α hα).siftedSum =
      ∑ n ∈ Finset.Icc 1 (TSw_M x j*TSw_U x j), if Nat.Coprime P (n+b) then maskedSeq x j α n else 0 := by
    unfold BoundingSieve.siftedSum
    simp only [maskedBoxSieve,forwardBoxSieve]
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro n _
      simp only [Nat.add_sub_cancel]
      rfl
    · exact fun _ _ _ _ h => Nat.add_right_cancel h
  rw [he]
  apply Finset.sum_le_sum
  intro n _
  by_cases h0 : maskedSeq x j α n=0
  · simp [h0]
  have hpos := (lt_of_le_of_ne (maskedSeq_bounds x j α hα n).1 (Ne.symm h0)).trans_le (maskedSeq_bounds x j α hα n).2
  obtain ⟨m,k,hm,hk,hmk,hαm,hβ⟩ := TSw_seq_pos_iff hpos
  have hpair : (m,k)∈TSw_pairs x j := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm,hk⟩,hαm,hβ⟩
  have hsize := TSw_pair_prod_gt_half hpair
  change (x:ℝ)/2 < (k*m:ℕ) at hsize
  rw [Nat.mul_comm k m,hmk] at hsize
  have hx : x<2*n := by exact_mod_cast (by linarith : (x:ℝ)<2*(n:ℝ))
  by_cases hp : (n-2).Prime
  · have hc : Nat.Coprime P (n+b) := by
      by_contra hnc
      obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd (show Nat.gcd P (n+b) ≠ 1 from hnc)
      have hqP := hqd.trans (Nat.gcd_dvd_left P (n+b))
      have hn := (forwardBox_shift hqP).mp (hqd.trans (Nat.gcd_dvd_right P (n+b)))
      have hqdiv : q∣n-2 := by
        have h2 : 2≤n := by omega
        have h' : Nat.ModEq q ((n-2)+2) (0+2) := by simpa only [Nat.sub_add_cancel h2,Nat.zero_add] using hn
        exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' 2 h')
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqdiv
      have hmem := Nat.mem_primeFactors.mpr ⟨hq,hqP,(TSw_sieve x j).prodPrimes_ne_zero⟩
      change n-2 ∈ (switchProduct x).primeFactors at hmem
      unfold switchProduct at hmem
      rw [Taske724d7d203de1af512de02c5_chen_A1_lower_aux_oddProd_factors] at hmem
      have hlt := (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_mem_oddPrimes hmem).2.2
      omega
    rw [ite_eq_left hp,ite_eq_left hc,mul_one]
  · simp only [ite_eq_right hp,mul_zero]
    split <;> first | exact (maskedSeq_bounds _ _ _ hα n).1 | rfl

set_option maxHeartbeats 1400000 in
theorem chen_masked_switched_upper (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ x : ℕ in atTop,
      ∀ (α : ℕ→ℕ→ℝ) (hα : ∀ j m, 0≤α j m ∧ α j m≤TSw_alpha x j m),
        (∑ j ∈ Finset.range (TSw_J x), ∑ n ∈ Finset.Icc 1 (TSw_M x j * TSw_U x j),
          maskedSeq x j (α j) n*(if (n-2).Prime then 1 else 0)) ≤
        (∑ j ∈ Finset.range (TSw_J x),(maskedBoxSieve x j (α j) (hα j)).totalMass)*
          ((Taske724d7d203de1af512de02c5_b3+ε)*Taske724d7d203de1af512de02c5_V (Taske724d7d203de1af512de02c5_w x))+
          C*x*(Real.log x)^(-(39:ℝ)) := by
  classical
  obtain ⟨C,hC,hE⟩ := chen_masked_switched_sieve_error
  obtain ⟨D₀,hmain⟩ := TSw_mainTerm hε
  have hlev := Taske724d7d203de1af512de02c5_chen_V_bounds_aux_level_atTop.eventually_ge_atTop (max 2 D₀)
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (1:ℝ)
  refine ⟨C,hC,?_⟩
  filter_upwards [hE,hlev,hlog,Filter.eventually_ge_atTop (36:ℕ)] with x herr hD hlog hx
  intro α hα
  let D := Taske724d7d203de1af512de02c5_level x
  let w := Taske724d7d203de1af512de02c5_w x
  let J := Finset.range (TSw_J x)
  let weights := upperRosserWeight (switchProduct x) D
  let B := (Taske724d7d203de1af512de02c5_b3+ε)*Taske724d7d203de1af512de02c5_V w
  have hX : (36:ℝ)≤x := by exact_mod_cast hx
  change 1≤Real.log (x:ℝ) at hlog
  have hδ : 1 < 1+TSw_delta x := by
    exact lt_add_of_pos_right _ (Real.rpow_pos_of_pos (by linarith : 0<Real.log (x:ℝ)) _)
  have hz : 0<(Taske724d7d203de1af512de02c5_z x:ℝ) :=
    (Real.rpow_pos_of_pos (by linarith : (0:ℝ)<x) (1/8:ℝ)).trans_le (Nat.le_ceil _)
  have hD2 : 2≤D := (le_max_left _ _).trans hD
  have hD' : (1:ℝ)<D := by exact_mod_cast (by omega : 1<D)
  have hwle : w ≤ D := Nat.ceil_le.mpr (by
    calc _ ≤ (D:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hD'.le (by norm_num)
         _ = _ := Real.rpow_one _)
  have hw2 : 2≤w := Nat.lt_ceil.mpr (by simpa using Real.one_lt_rpow hD' (by norm_num : 0<(2/3:ℝ)))
  have hDs : (D:ℝ) ≤ Real.sqrt x := calc
    _ ≤ (x:ℝ)^(1/2:ℝ)/(Real.log x)^100 := Nat.floor_le (by positivity)
    _ ≤ (x:ℝ)^(1/2:ℝ) := div_le_self (by positivity) (one_le_pow₀ hlog)
    _ = _ := (Real.sqrt_eq_rpow _).symm
  have hs : (6:ℝ) ≤ Real.sqrt x := by
    have hh := Real.sqrt_le_sqrt hX
    norm_num at hh
    exact hh
  have hw : 2*(w+2)≤x := by
    have h := (show (w:ℝ)≤D by exact_mod_cast hwle).trans hDs
    have h' : 2*((w:ℝ)+2)≤x := by nlinarith [Real.sq_sqrt (Nat.cast_nonneg x),sq_nonneg (Real.sqrt (x:ℝ)-3)]
    exact_mod_cast h'
  have hcert : IsUpperRosserCertificate (switchProduct x) D := by
    refine upperRosserWeight_certificate (TSw_sieve x 0).prodPrimes_squarefree
      (TSw_sieve x 0).prodPrimes_ne_zero (by omega) ?_
    intro p hp
    change p∈(switchProduct x).primeFactors at hp
    unfold switchProduct at hp
    rw [Taske724d7d203de1af512de02c5_chen_A1_lower_aux_oddProd_factors] at hp
    exact ((Taske724d7d203de1af512de02c5_chen_A1_lower_aux_mem_oddPrimes hp).2.2).trans_le hwle
  have hB : 0≤B := by
    exact mul_nonneg (add_nonneg (by unfold Taske724d7d203de1af512de02c5_b3; positivity) hε.le)
      (Taske724d7d203de1af512de02c5_chen_V_bounds_aux_V_pos w).le
  have hper (j : ℕ) : (maskedBoxSieve x j (α j) (hα j)).siftedSum ≤
      (maskedBoxSieve x j (α j) (hα j)).totalMass*B + upperErrSum (maskedBoxSieve x j (α j) (hα j)) D weights := by
    have hcertj := siftedSum_le_mainSum_add_upperErrSum_upperRosser (S:=maskedBoxSieve x j (α j) (hα j)) D hcert
    have hm := hmain x ((le_max_right _ _).trans hD) hw2 j
    have hmass0 : 0 ≤ (maskedBoxSieve x j (α j) (hα j)).totalMass := by
      change 0 ≤ ∑ n ∈ Finset.Icc 1 (TSw_M x j * TSw_U x j), maskedSeq x j (α j) n
      exact Finset.sum_nonneg fun n _ => (maskedSeq_bounds x j (α j) (hα j) n).1
    exact hcertj.trans (add_le_add (mul_le_mul_of_nonneg_left hm hmass0) le_rfl)
  have hsift := Finset.sum_le_sum (s:=J) (fun j _ => (masked_prime_upper x j (α j) (hα j) hw).trans (hper j))
  rw [Finset.sum_add_distrib,←Finset.sum_mul] at hsift
  exact hsift.trans (add_le_add le_rfl (herr α hα))


private def intervalAlpha (x j l u m : ℕ) : ℝ :=
  if l < m*TSw_U x j ∧ m*TSw_L x j ≤ u then TSw_alpha x j m else 0

private theorem intervalAlpha_bounds (x j l u m : ℕ) :
    0≤ intervalAlpha x j l u m ∧ intervalAlpha x j l u m≤TSw_alpha x j m := by
  unfold intervalAlpha
  split <;> simp [TSw_alpha_nonneg]

private noncomputable def intervalPairs (x j l u : ℕ) :=
  (TSw_pairs x j).filter fun p => l < p.1*TSw_U x j ∧ p.1*TSw_L x j ≤ u

private theorem intervalPairs_mass (x j l u : ℕ) :
    ((intervalPairs x j l u).card : ℝ) = ∑ n ∈ Finset.Icc 1 (TSw_M x j * TSw_U x j), maskedSeq x j (intervalAlpha x j l u) n := by
  have hsplit : ∑ n ∈ Finset.Icc 1 (TSw_M x j * TSw_U x j), maskedSeq x j (intervalAlpha x j l u) n =
      ∑ p ∈ (Finset.Icc 1 (TSw_M x j) ×ˢ Finset.Icc 1 (TSw_U x j)),
        intervalAlpha x j l u p.1 * TSw_beta x j p.2 := by
    calc ∑ n ∈ Finset.Icc 1 (TSw_M x j * TSw_U x j), maskedSeq x j (intervalAlpha x j l u) n
        = ∑ n ∈ Finset.Icc 1 (TSw_M x j * TSw_U x j),
            ∑ p ∈ (Finset.Icc 1 (TSw_M x j) ×ˢ Finset.Icc 1 (TSw_U x j)),
              if p.1 * p.2 = n then intervalAlpha x j l u p.1 * TSw_beta x j p.2 else 0 := by
          refine Finset.sum_congr rfl fun n _ => ?_
          unfold maskedSeq Taske724d7d203de1af512de02c5_convSeq
          rw [Finset.sum_product]
      _ = ∑ p ∈ (Finset.Icc 1 (TSw_M x j) ×ˢ Finset.Icc 1 (TSw_U x j)),
            ∑ n ∈ Finset.Icc 1 (TSw_M x j * TSw_U x j),
              if p.1 * p.2 = n then intervalAlpha x j l u p.1 * TSw_beta x j p.2 else 0 :=
          Finset.sum_comm
      _ = ∑ p ∈ (Finset.Icc 1 (TSw_M x j) ×ˢ Finset.Icc 1 (TSw_U x j)),
            intervalAlpha x j l u p.1 * TSw_beta x j p.2 := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hm := (Finset.mem_product.mp hp).1
          have hk := (Finset.mem_product.mp hp).2
          have hm1 := (Finset.mem_Icc.mp hm).1
          have hk1 := (Finset.mem_Icc.mp hk).1
          have hmem : p.1 * p.2 ∈ Finset.Icc 1 (TSw_M x j * TSw_U x j) :=
            Finset.mem_Icc.mpr ⟨by calc 1 = 1 * 1 := rfl
                _ ≤ p.1 * p.2 := Nat.mul_le_mul hm1 hk1,
              Nat.mul_le_mul (Finset.mem_Icc.mp hm).2 (Finset.mem_Icc.mp hk).2⟩
          rw [Finset.sum_eq_single (p.1 * p.2)]
          · rw [if_pos rfl]
          · intro n _ hn
            rw [if_neg (fun h => hn h.symm)]
          · intro h
            exact absurd hmem h
  rw [hsplit]
  unfold intervalPairs TSw_pairs
  rw [filter_filter,card_filter,Nat.cast_sum]
  refine sum_congr rfl fun p _ => ?_
  rcases TSw_alpha_zero_or_one x j p.1 with ha|ha <;>
    rcases TSw_beta_zero_or_one x j p.2 with hb|hb <;>
    by_cases h : l < p.1*TSw_U x j ∧ p.1*TSw_L x j≤u <;> simp [intervalAlpha,ha,hb,h]

private theorem switched_products_injective (x : ℕ) : Set.InjOn (fun p : ℕ × ℕ => p.2 * p.1)
      (↑((Finset.range (TSw_J x)).biUnion (TSw_pairs x))) := by
    intro p hp q hq heq
    obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨j', hj', hqj⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hm, hk, hα, hβ⟩ := TSw_pairs_mem hpj
    obtain ⟨hm', hk', hα', hβ'⟩ := TSw_pairs_mem hqj
    obtain ⟨hL, hU, hkP⟩ := TSw_beta_spec hβ
    obtain ⟨hL', hU', hkP'⟩ := TSw_beta_spec hβ'
    dsimp only at heq
    have hdiv : q.2 ∣ p.2 * p.1 := ⟨q.1, heq⟩
    rcases TSw_pair_prime_factor hpj hkP' hdiv with h | h
    · have hkq : q.2 = p.2 := h
      have hmq : p.1 = q.1 := by
        have hstep : p.2 * p.1 = p.2 * q.1 := by
          calc p.2 * p.1 = q.2 * q.1 := heq
            _ = p.2 * q.1 := by rw [hkq]
        exact mul_left_cancel₀ hkP.ne_zero hstep
      exact Prod.ext hmq hkq.symm
    · exact absurd h (by have := le_trans hU' (TSw_U_le_root x j'); omega)


private theorem interval_mass (x l u : ℕ) (hδ : 1<1+TSw_delta x)
    (hz : 1≤Taske724d7d203de1af512de02c5_z x) :
    (∑ j ∈ range (TSw_J x), (maskedBoxSieve x j (intervalAlpha x j l u)
      (intervalAlpha_bounds x j l u)).totalMass) ≤
      (((Taske724d7d203de1af512de02c5_tripleRaw x).filter fun (n : ℕ) =>
        (l:ℝ)<(n:ℝ)*(1+TSw_delta x) ∧ (n:ℝ)≤(u:ℝ)*(1+TSw_delta x)).card:ℝ) := by
  classical
  let J := range (TSw_J x)
  let S (j : ℕ) := intervalPairs x j l u
  let R := (Taske724d7d203de1af512de02c5_tripleRaw x).filter fun (n : ℕ) =>
    (l:ℝ)<(n:ℝ)*(1+TSw_delta x) ∧ (n:ℝ)≤(u:ℝ)*(1+TSw_delta x)
  have hz' : 0<(Taske724d7d203de1af512de02c5_z x:ℝ) := by exact_mod_cast hz
  have hsub (j : ℕ) : S j⊆TSw_pairs x j := filter_subset _ _
  have hd : (J:Set ℕ).PairwiseDisjoint S := by
    intro j _ k _ hne
    exact (TSw_pairs_disjoint x hδ hz' hne).mono (hsub j) (hsub k)
  have hm : Set.MapsTo (fun p : ℕ×ℕ => p.2*p.1) (J.biUnion S:Set (ℕ×ℕ)) (R:Set ℕ) := by
    intro p hp
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hp
    obtain ⟨hpair,hlo,hhi⟩ := mem_filter.mp hj
    have hb := TSw_beta_spec (TSw_pairs_mem hpair).2.2.2
    have hr := TSw_U_le_L_mul (j:=j) (by linarith : 0≤TSw_delta x) hz
    have hL : (TSw_L x j:ℝ)≤p.2 := by exact_mod_cast hb.1
    have hU : (p.2:ℝ)≤TSw_U x j := by exact_mod_cast hb.2.1
    have hl : (l:ℝ)<(p.1:ℝ)*(TSw_U x j:ℝ) := by exact_mod_cast hlo
    have hu : (p.1:ℝ)*(TSw_L x j:ℝ)≤u := by exact_mod_cast hhi
    have hδ' : 0≤1+TSw_delta x := by linarith
    apply mem_filter.mpr
    refine ⟨TSw_pair_prod_mem hpair,?_,?_⟩ <;> push_cast
    · calc _ < (p.1:ℝ)*(TSw_U x j:ℝ) := hl
           _ ≤ (p.1:ℝ)*((p.2:ℝ)*(1+TSw_delta x)) := mul_le_mul_of_nonneg_left (hr.trans (mul_le_mul_of_nonneg_right hL hδ')) (Nat.cast_nonneg _)
           _ = _ := by ring
    · calc _ ≤ (TSw_U x j:ℝ)*p.1 := by gcongr
           _ ≤ ((TSw_L x j:ℝ)*(1+TSw_delta x))*p.1 := by gcongr
           _ = ((p.1:ℝ)*TSw_L x j)*(1+TSw_delta x) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_right hu hδ'
  have hi := (switched_products_injective x).mono (show (J.biUnion S:Set (ℕ×ℕ))⊆J.biUnion (TSw_pairs x) by
    intro p hp
    obtain ⟨j,hj,hp'⟩ := mem_biUnion.mp hp
    exact mem_biUnion.mpr ⟨j,hj,hsub j hp'⟩)
  calc _ = ∑ j ∈ J, ((S j).card:ℝ) := sum_congr rfl fun j _ => (intervalPairs_mass x j l u).symm
       _ = ((J.biUnion S).card:ℝ) := by rw [card_biUnion hd,Nat.cast_sum]
       _ ≤ (R.card:ℝ) := by exact_mod_cast card_le_card_of_injOn _ hm hi

private theorem maskedSeq_on_interval (x j l u n : ℕ) (hl : l<n) (hu : n≤u) :
    maskedSeq x j (intervalAlpha x j l u) n=TSw_seq x j n := by
  unfold maskedSeq TSw_seq Taske724d7d203de1af512de02c5_convSeq
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro k _
  by_cases he : m*k=n
  · rcases TSw_beta_zero_or_one x j k with h|h
    · simp [h]
    · obtain ⟨hL,hU,_⟩ := TSw_beta_spec h
      have hgate : l < m*TSw_U x j ∧ m*TSw_L x j≤u :=
        ⟨hl.trans_le (he ▸ Nat.mul_le_mul_left m hU),(Nat.mul_le_mul_left m hL).trans (he.symm ▸ hu)⟩
      simp [intervalAlpha,hgate]
  · simp [he]

private lemma interval_prime_count (l u : ℕ) {x : ℕ} (hδ : 1 < 1+TSw_delta x)
    (hz : 0 < (Taske724d7d203de1af512de02c5_z x : ℝ)) :
    (((Taske724d7d203de1af512de02c5_tripleRaw x).filter (fun n => n∈Ioc l u ∧ (n-2).Prime)).card : ℝ) ≤
      (∑ j ∈ Finset.range (TSw_J x), ∑ n ∈ Finset.Icc 1 (TSw_M x j*TSw_U x j),
        maskedSeq x j (intervalAlpha x j l u) n*(if (n-2).Prime then 1 else 0)) + (2*x*TSw_delta x+3) := by
  classical
  let A := (Taske724d7d203de1af512de02c5_tripleRaw x).filter fun n => n∈Ioc l u ∧ (n-2).Prime
  let B := A.filter fun n => TSw_core x n
  let E := (Finset.Ioc (x/2) x).filter fun n => ¬TSw_core x n
  let I (j : ℕ) := Finset.Icc 1 (TSw_M x j*TSw_U x j)
  let J := Finset.range (TSw_J x)
  let f (j n : ℕ) : ℝ := maskedSeq x j (intervalAlpha x j l u) n*(if (n-2).Prime then 1 else 0)
  have hf (j n : ℕ) : 0≤f j n := mul_nonneg (maskedSeq_bounds x j _ (intervalAlpha_bounds x j l u) n).1 (by split <;> norm_num)
  have hcover : A ⊆ B∪E := by
    intro n hn
    obtain ⟨hraw,hIlu,hp⟩ := Finset.mem_filter.mp hn
    by_cases hc : TSw_core x n
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn,hc⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hraw).1,hc⟩)
  have hcard : (A.card:ℝ) ≤ B.card + (E.card:ℝ) := by
    exact_mod_cast (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have hpoint (n : ℕ) (hn : n∈B) : 1 ≤ ∑ j ∈ J, (if n∈I j then f j n else 0) := by
    obtain ⟨hA,hc⟩ := Finset.mem_filter.mp hn
    obtain ⟨hraw,hIlu,hp⟩ := Finset.mem_filter.mp hA
    obtain ⟨j,hj,hI,hv⟩ := forwardBox_coverage hδ hz hraw hc
    rw [←maskedSeq_on_interval x j l u n (mem_Ioc.mp hIlu).1 (mem_Ioc.mp hIlu).2] at hv
    have hterm : 1 ≤ (if n∈I j then f j n else 0) := by simpa [f,show n∈I j from hI,hp] using hv
    exact hterm.trans (Finset.single_le_sum (f:=fun z => if n∈I z then f z n else 0) (fun j _ => by split <;> first | exact hf j n | rfl) (Finset.mem_range.mpr hj))
  have hB : (B.card:ℝ) ≤ ∑ j ∈ J, ∑ n ∈ I j, f j n := calc
    _ = ∑ _n ∈ B, (1:ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum hpoint
    _ = ∑ j ∈ J, ∑ n ∈ B, (if n∈I j then f j n else 0) := Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      rw [←Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => (Finset.mem_filter.mp hn).2) (fun n _ _ => hf j n)
  exact hcard.trans (add_le_add hB (TSw_shell_card x (by linarith)))


theorem chen_interval_switched_triples (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ x : ℕ in atTop, ∀ l u : ℕ,
      (((Taske724d7d203de1af512de02c5_tripleRaw x).filter (fun n => n∈Ioc l u ∧ (n-2).Prime)).card:ℝ) ≤
        ((Taske724d7d203de1af512de02c5_b3+ε)*Taske724d7d203de1af512de02c5_V (Taske724d7d203de1af512de02c5_w x)) *
          (((Taske724d7d203de1af512de02c5_tripleRaw x).filter fun (n : ℕ) =>
            (l:ℝ)<(n:ℝ)*(1+TSw_delta x) ∧ (n:ℝ)≤(u:ℝ)*(1+TSw_delta x)).card:ℝ) +
          (2*x*TSw_delta x+3) + C*x*(Real.log x)^(-(39:ℝ)) := by
  classical
  obtain ⟨C,hC,hs⟩ := chen_masked_switched_upper ε hε
  refine ⟨C,hC,?_⟩
  filter_upwards [hs,eventually_ge_atTop (2:ℕ)] with x hx hx2
  intro l u
  have hp : (1:ℝ)<x := by exact_mod_cast hx2
  have hz : 1≤Taske724d7d203de1af512de02c5_z x := by
    apply Nat.succ_le_iff.mpr
    exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by linarith : (0:ℝ)<x) _)
  have hz' : 0<(Taske724d7d203de1af512de02c5_z x:ℝ) := by exact_mod_cast hz
  have hδ : 1<1+TSw_delta x := lt_add_of_pos_right _ (Real.rpow_pos_of_pos (Real.log_pos hp) _)
  have hB : 0≤(Taske724d7d203de1af512de02c5_b3+ε)*Taske724d7d203de1af512de02c5_V (Taske724d7d203de1af512de02c5_w x) :=
    mul_nonneg (add_nonneg (by unfold Taske724d7d203de1af512de02c5_b3; positivity) hε.le)
      (Taske724d7d203de1af512de02c5_chen_V_bounds_aux_V_pos _).le
  have hrow := hx (fun j => intervalAlpha x j l u) (fun j => intervalAlpha_bounds x j l u)
  have h := (interval_prime_count l u hδ hz').trans (add_le_add (hrow.trans (add_le_add
    (mul_le_mul_of_nonneg_right (interval_mass x l u hδ hz) hB) le_rfl)) le_rfl)
  linarith only [h]

private theorem switched_last_prime_interval :
    ∃ K A₀ : ℝ, 0<K ∧ 4≤A₀ ∧ ∀ A l u : ℝ, A₀≤A → A/2≤l → l≤u → u≤A →
      (((Ioc ⌊l⌋₊ ⌊u⌋₊).filter Nat.Prime).card:ℝ) ≤ (u-l)/Real.log A+K*A/(Real.log A)^2 := by
  classical
  obtain ⟨M,Y,hM,hY,hP⟩ := Taske724d7d203de1af512de02c5_chen_triple_size_aux_pnt
  refine ⟨Real.log 2+9*M+18*M*Real.log 2,max (2*Y) 4,by positivity,le_max_right _ _,?_⟩
  intro A l u hA hl hu hmax
  have hA4 := (le_max_right _ _).trans hA
  have hYA : 2*Y≤A := (le_max_left _ _).trans hA
  have hlogA : 1 ≤ Real.log A := by
    have h1 : (1 : ℝ) ≤ Real.log 4 := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 4) hA4]
  have hlogh : 0 < Real.log (A / 2) := Real.log_pos (by linarith)
  have hlogh2 : Real.log A / 2 ≤ Real.log (A / 2) := by
    have h1 : Real.log (A / 2) = Real.log A - Real.log 2 := by
      rw [Real.log_div (by linarith) (by norm_num)]
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      have h : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h, Real.log_pow]
      push_cast
      ring
    have h2 : Real.log 4 ≤ Real.log A := Real.log_le_log (by norm_num) hA4
    linarith
  set n1 := ⌊l⌋₊
  set n2 := ⌊u⌋₊
  have hn1 : (n1 : ℝ) ≤ l := Nat.floor_le (by linarith)
  have hn2 : (n2 : ℝ) ≤ u := Nat.floor_le (by linarith)
  have hcard : (((Finset.Ioc n1 n2).filter Nat.Prime).card : ℝ) * Real.log (A / 2) ≤
      ∑ p ∈ (Finset.Ioc n1 n2).filter Nat.Prime, Real.log (p : ℝ) := by
    have h1 : (((Finset.Ioc n1 n2).filter Nat.Prime).card : ℝ) * Real.log (A / 2) =
        ∑ p ∈ (Finset.Ioc n1 n2).filter Nat.Prime, Real.log (A / 2) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [h1]
    refine Finset.sum_le_sum fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2.two_le
    refine Real.log_le_log (by linarith) ?_
    have h1 : (n1 : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hp.1.1
    have h2 : l < (n1 : ℝ) + 1 := by
      have := Nat.lt_floor_add_one l
      simpa [n1] using this
    linarith
  have hpsi : (∑ p ∈ (Finset.Ioc n1 n2).filter Nat.Prime, Real.log (p : ℝ)) ≤
      ∑ n ∈ Finset.Ioc n1 n2, (ArithmeticFunction.vonMangoldt n : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun n hn => ?_
    by_cases hpr : n.Prime
    · rw [if_pos hpr, ArithmeticFunction.vonMangoldt_apply_prime hpr]
    · rw [if_neg hpr]
      exact ArithmeticFunction.vonMangoldt_nonneg
  have hdiff : (∑ n ∈ Finset.Ioc n1 n2, (ArithmeticFunction.vonMangoldt n : ℝ)) =
      (∑ n ∈ Finset.Ioc 0 n2, (ArithmeticFunction.vonMangoldt n : ℝ)) -
        (∑ n ∈ Finset.Ioc 0 n1, (ArithmeticFunction.vonMangoldt n : ℝ)) :=
    Taske724d7d203de1af512de02c5_chen_triple_size_aux_sum_Ioc_sub _ (Nat.floor_mono (by linarith))
  have hb (v : ℝ) (hmin : l≤v) (hmax' : v≤A) :
      |(∑ n ∈ Ioc 0 ⌊v⌋₊, ArithmeticFunction.vonMangoldt n)-v|≤4*M*A/(Real.log A)^2 := by
    have hv : 0<v := by linarith
    have hvlog := Real.log_le_log (by linarith : 0<A/2) (hl.trans hmin)
    have h := hP v (by linarith)
    rw [Real.rpow_neg (by linarith),Real.rpow_two,←one_div,mul_one_div] at h
    have hvl : 0<Real.log v := hlogh.trans_le hvlog
    have hal : 0<Real.log A := by linarith
    apply h.trans
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq := pow_le_pow_left₀ (a:=Real.log A/2) (b:=Real.log v) (by linarith) (hlogh2.trans hvlog) 2
    have hs : (Real.log A)^2≤4*(Real.log v)^2 := by linarith only [hsq]
    calc M*v*(Real.log A)^2 ≤ M*A*(4*(Real.log v)^2) := by gcongr
         _ = _ := by ring
  have hb1 := (abs_le.mp (hb l le_rfl (hu.trans hmax))).1
  have hb2 := (abs_le.mp (hb u hu hmax)).2
  let c := (((Ioc n1 n2).filter Nat.Prime).card:ℝ)
  have hc : c≤((u-l)+9*M*A/(Real.log A)^2)/Real.log (A/2) := by
    apply (le_div_iff₀ hlogh).mpr
    have hnon : 0≤M*A/(Real.log A)^2 := by positivity
    dsimp only [c]
    change -(4*M*A/(Real.log A)^2)≤(∑ n ∈ Ioc 0 n1,ArithmeticFunction.vonMangoldt n)-l at hb1
    change (∑ n ∈ Ioc 0 n2,ArithmeticFunction.vonMangoldt n)-u≤4*M*A/(Real.log A)^2 at hb2
    have ht := hcard.trans (hpsi.trans_eq hdiff)
    simp only [div_eq_mul_inv] at ht hb1 hb2 hnon ⊢
    linarith only [ht,hb1,hb2,hnon]
  have hs := Taske724d7d203de1af512de02c5_chen_triple_size_aux_dyadic_calc (3*M) A
    (by positivity) hA4 hlogA hlogh hlogh2
  have hlogle := Real.log_le_log (by linarith : 0<A/2) (by linarith : A/2≤A)
  have hdiff' := div_le_div_of_nonneg_left (a:=A/2-(u-l)) (by linarith) hlogh hlogle
  change c≤_
  simp only [div_eq_mul_inv] at hc hs hdiff' ⊢
  linarith only [hc,hs,hdiff']

private theorem switched_raw_interval_count (x : ℕ) (l u : ℝ) (hl : 0≤l) :
    (((Taske724d7d203de1af512de02c5_tripleRaw x).filter fun n : ℕ => l<(n:ℝ) ∧ (n:ℝ)≤u).card : ℝ) ≤
      ∑ p1 ∈ (Finset.Icc (Taske724d7d203de1af512de02c5_z x)
          (Taske724d7d203de1af512de02c5_root x)).filter Nat.Prime,
        ∑ p2 ∈ (Finset.Ioc (Taske724d7d203de1af512de02c5_root x)
            ⌊((x : ℝ) / (p1 : ℝ)) ^ (1 / 2 : ℝ)⌋₊).filter Nat.Prime,
          (((Finset.Ioc ⌊l / ((p1 : ℝ) * (p2 : ℝ))⌋₊
              ⌊u / ((p1 : ℝ) * (p2 : ℝ))⌋₊).filter Nat.Prime).card : ℝ) := by
  classical
  set P1 := (Finset.Icc (Taske724d7d203de1af512de02c5_z x)
      (Taske724d7d203de1af512de02c5_root x)).filter Nat.Prime
  set P2 : ℕ → Finset ℕ := fun p1 =>
    (Finset.Ioc (Taske724d7d203de1af512de02c5_root x)
      ⌊((x : ℝ) / (p1 : ℝ)) ^ (1 / 2 : ℝ)⌋₊).filter Nat.Prime
  set N3 : ℕ → ℕ → Finset ℕ := fun p1 p2 =>
    (Finset.Ioc ⌊l / ((p1 : ℝ) * (p2 : ℝ))⌋₊
      ⌊u / ((p1 : ℝ) * (p2 : ℝ))⌋₊).filter Nat.Prime
  set S := P1.sigma (fun p1 => (P2 p1).sigma (fun p2 => N3 p1 p2))
  have hS : (S.card : ℝ) = ∑ p1 ∈ P1, ∑ p2 ∈ P2 p1, ((N3 p1 p2).card : ℝ) := by
    simp [S, Finset.card_sigma, Nat.cast_sum]
  rw [← hS]
  have hmem : ∀ n ∈ ((Taske724d7d203de1af512de02c5_tripleRaw x).filter fun n : ℕ => l<(n:ℝ) ∧ (n:ℝ)≤u),
      ∃ t ∈ S, t.1 * t.2.1 * t.2.2 = n := by
    intro n hn
    obtain ⟨hn,hnl,hnu⟩ := mem_filter.mp hn
    simp only [Taske724d7d203de1af512de02c5_tripleRaw, Finset.mem_filter, Finset.mem_Ioc] at hn
    rcases hn with ⟨⟨hn1, hn2⟩, p1, p2, p3, hp1, hp2, hp3, hz, hr1, hr2, h23, rfl⟩
    refine ⟨⟨p1, ⟨p2, p3⟩⟩, ?_, rfl⟩
    have hxle : (p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hn2
    have hp23 : (p2 : ℝ) ≤ (p3 : ℝ) := by exact_mod_cast h23
    have hp1pos : (0 : ℝ) < (p1 : ℝ) := by exact_mod_cast hp1.pos
    have hp2pos : (0 : ℝ) < (p2 : ℝ) := by exact_mod_cast hp2.pos
    have hsq : (p2 : ℝ) ^ 2 ≤ (x : ℝ) / (p1 : ℝ) := by
      rw [le_div_iff₀ hp1pos]
      nlinarith
    have hp2le : (p2 : ℝ) ≤ ((x : ℝ) / (p1 : ℝ)) ^ (1 / 2 : ℝ) := by
      have h1 : (p2 : ℝ) ≤ Real.sqrt ((x : ℝ) / (p1 : ℝ)) := Real.le_sqrt_of_sq_le hsq
      rwa [Real.sqrt_eq_rpow] at h1
    have hP := mul_pos hp1pos hp2pos
    have hlo : l/((p1:ℝ)*p2)<p3 := (div_lt_iff₀ hP).mpr (by push_cast at hnl; linarith only [hnl])
    have hhi : (p3:ℝ)≤u/((p1:ℝ)*p2) := (le_div_iff₀ hP).mpr (by push_cast at hnu; linarith only [hnu])
    refine Finset.mem_sigma.mpr ⟨?_, Finset.mem_sigma.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hz, hr1⟩, hp1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hr2, Nat.le_floor hp2le⟩, hp2⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨Nat.floor_lt (by positivity) |>.mpr hlo,
        Nat.le_floor hhi⟩, hp3⟩
  have hcard : ((Taske724d7d203de1af512de02c5_tripleRaw x).filter fun n : ℕ => l<(n:ℝ) ∧ (n:ℝ)≤u).card ≤ S.card := by
    refine Finset.card_le_card_of_injOn
      (fun n => if h : n ∈ ((Taske724d7d203de1af512de02c5_tripleRaw x).filter fun n : ℕ => l<(n:ℝ) ∧ (n:ℝ)≤u) then
        Classical.choose (hmem n h) else ⟨0, ⟨0, 0⟩⟩) ?_ ?_
    · intro n hn
      have hn' : n ∈ ((Taske724d7d203de1af512de02c5_tripleRaw x).filter fun n : ℕ => l<(n:ℝ) ∧ (n:ℝ)≤u) := hn
      simp only [hn', ↓reduceDIte]
      exact (Classical.choose_spec (hmem n hn')).1
    · intro a ha b hb hab
      have ha' : a ∈ ((Taske724d7d203de1af512de02c5_tripleRaw x).filter fun n : ℕ => l<(n:ℝ) ∧ (n:ℝ)≤u) := ha
      have hb' : b ∈ ((Taske724d7d203de1af512de02c5_tripleRaw x).filter fun n : ℕ => l<(n:ℝ) ∧ (n:ℝ)≤u) := hb
      simp only [ha', hb', ↓reduceDIte] at hab
      have h1 := (Classical.choose_spec (hmem a ha')).2
      have h2 := (Classical.choose_spec (hmem b hb')).2
      rw [hab] at h1
      linarith
  exact_mod_cast hcard

private theorem switched_raw_interval_mass : ∃ E : ℝ, 0≤E ∧ ∀ᶠ x : ℕ in atTop, ∀ l u : ℝ,
    (x:ℝ)/2≤l → l≤u → u≤x →
    (((Taske724d7d203de1af512de02c5_tripleRaw x).filter fun n : ℕ => l<(n:ℝ) ∧ (n:ℝ)≤u).card:ℝ) ≤ (u-l)*(Taske724d7d203de1af512de02c5_C / Real.log x)+(x:ℝ)/(Real.log x)^2*E := by
  obtain ⟨c, hcpos, hM⟩ := Taske724d7d203de1af512de02c5_chen_triple_size_aux_mertens
  obtain ⟨K, A0, hKpos, hA0, hdy⟩ := switched_last_prime_interval
  have hc : 0 ≤ c := hcpos.le
  set S0 := Real.log 4 + 2 * c / Real.log 2
  set E := (54 * c + 10) / 2 + S0 * (36 * c + 6) / 2 + 9 * K * S0 ^ 2
  have hSpos : 0≤S0 := by dsimp only [S0]; positivity
  refine ⟨E, by dsimp only [E]; positivity,?_⟩
  have hlogt : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hR : Tendsto (fun x : ℕ => (x : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hA0ev : ∀ᶠ x : ℕ in atTop, A0 ≤ (x : ℝ) ^ (1 / 3 : ℝ) :=
    hR.eventually_ge_atTop _
  filter_upwards [Taske724d7d203de1af512de02c5_chen_triple_size_aux_facts,
    Taske724d7d203de1af512de02c5_chen_triple_size_aux_inner c _ hc hM,
    Taske724d7d203de1af512de02c5_chen_triple_size_aux_outer c _ hc hM, hA0ev]
    with x hx hinter houter hA0x
  intro l u hl hu hmax
  let V := u-l
  have hV : 0≤V := sub_nonneg.mpr hu
  have hVhi : V≤(x:ℝ)/2 := by dsimp only [V]; linarith
  obtain ⟨hxpos, hL, hroot4, hz4, hrootle, hzle, hrootlog, hzlog, hzr⟩ := hx
  set L := Real.log (x : ℝ)
  have hLpos : 0 < L := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set P1 := (Finset.Icc (Taske724d7d203de1af512de02c5_z x)
      (Taske724d7d203de1af512de02c5_root x)).filter Nat.Prime
  set P2 : ℕ → Finset ℕ := fun p1 =>
    (Finset.Ioc (Taske724d7d203de1af512de02c5_root x)
      ⌊((x : ℝ) / (p1 : ℝ)) ^ (1 / 2 : ℝ)⌋₊).filter Nat.Prime
  set N3 : ℕ → ℕ → Finset ℕ := fun p1 p2 =>
    (Finset.Ioc ⌊l / ((p1 : ℝ) * (p2 : ℝ))⌋₊
      ⌊u / ((p1 : ℝ) * (p2 : ℝ))⌋₊).filter Nat.Prime
  set M : ℕ → ℕ → ℝ := fun p1 p2 =>
    (V / ((p1 : ℝ) * (p2 : ℝ))) / Real.log ((x : ℝ) / ((p1 : ℝ) * (p2 : ℝ)))
  set N : ℕ → ℕ → ℝ := fun p1 p2 =>
    K * ((x : ℝ) / ((p1 : ℝ) * (p2 : ℝ))) /
      (Real.log ((x : ℝ) / ((p1 : ℝ) * (p2 : ℝ)))) ^ 2
  have hcount : (((Taske724d7d203de1af512de02c5_tripleRaw x).filter fun n : ℕ => l<(n:ℝ) ∧ (n:ℝ)≤u).card : ℝ) ≤
      ∑ p1 ∈ P1, ∑ p2 ∈ P2 p1, ((N3 p1 p2).card : ℝ) :=
    switched_raw_interval_count x l u (by linarith)
  have hp1facts : ∀ p1 ∈ P1, Taske724d7d203de1af512de02c5_z x ≤ p1 ∧
      p1 ≤ Taske724d7d203de1af512de02c5_root x ∧ p1.Prime := by
    intro p1 hp1
    have h1 : p1 ∈ (Finset.Icc (Taske724d7d203de1af512de02c5_z x)
        (Taske724d7d203de1af512de02c5_root x)).filter Nat.Prime := hp1
    rcases Finset.mem_filter.mp h1 with ⟨h2, h3⟩
    rcases Finset.mem_Icc.mp h2 with ⟨h4, h5⟩
    exact ⟨h4, h5, h3⟩
  have hp2facts : ∀ p1 : ℕ, ∀ p2 ∈ P2 p1, Taske724d7d203de1af512de02c5_root x < p2 ∧
      p2 ≤ ⌊((x : ℝ) / (p1 : ℝ)) ^ (1 / 2 : ℝ)⌋₊ ∧ p2.Prime := by
    intro p1 p2 hp2
    have h1 : p2 ∈ (Finset.Ioc (Taske724d7d203de1af512de02c5_root x)
        ⌊((x : ℝ) / (p1 : ℝ)) ^ (1 / 2 : ℝ)⌋₊).filter Nat.Prime := hp2
    rcases Finset.mem_filter.mp h1 with ⟨h2, h3⟩
    rcases Finset.mem_Ioc.mp h2 with ⟨h4, h5⟩
    exact ⟨h4, h5, h3⟩
  have hkey : ∀ p1 ∈ P1, ∀ p2 ∈ P2 p1,
      (1 / 3 : ℝ) * L ≤ Real.log ((x : ℝ) / ((p1 : ℝ) * (p2 : ℝ))) := by
    intro p1 hp1 p2 hp2
    obtain ⟨hz1, hr1, hpr1⟩ := hp1facts p1 hp1
    obtain ⟨hr2, hb2, hpr2⟩ := hp2facts p1 p2 hp2
    have hp1pos : (0 : ℝ) < (p1 : ℝ) := by exact_mod_cast hpr1.pos
    have hp2pos : (0 : ℝ) < (p2 : ℝ) := by exact_mod_cast hpr2.pos
    have hp1le : (p1 : ℝ) ≤ (x : ℝ) ^ (1 / 3 : ℝ) := le_trans (by exact_mod_cast hr1) hrootle
    have hlogp1 : Real.log (p1 : ℝ) ≤ L / 3 := by
      have h1 : Real.log (p1 : ℝ) ≤ Real.log ((x : ℝ) ^ (1 / 3 : ℝ)) :=
        Real.log_le_log hp1pos hp1le
      have h2 : Real.log ((x : ℝ) ^ (1 / 3 : ℝ)) = (1 / 3 : ℝ) * L := Real.log_rpow hxpos _
      linarith
    have hp2le : (p2 : ℝ) ≤ ((x : ℝ) / (p1 : ℝ)) ^ (1 / 2 : ℝ) := by
      have h1 : (p2 : ℝ) ≤ ((⌊((x : ℝ) / (p1 : ℝ)) ^ (1 / 2 : ℝ)⌋₊ : ℕ) : ℝ) := by
        exact_mod_cast hb2
      have h2 : ((⌊((x : ℝ) / (p1 : ℝ)) ^ (1 / 2 : ℝ)⌋₊ : ℕ) : ℝ) ≤
          ((x : ℝ) / (p1 : ℝ)) ^ (1 / 2 : ℝ) := Nat.floor_le (by positivity)
      linarith
    have hlogp2 : Real.log (p2 : ℝ) ≤ (1 / 2 : ℝ) * (L - Real.log (p1 : ℝ)) := by
      have h1 : Real.log (p2 : ℝ) ≤ Real.log (((x : ℝ) / (p1 : ℝ)) ^ (1 / 2 : ℝ)) :=
        Real.log_le_log hp2pos hp2le
      have h2 : Real.log (((x : ℝ) / (p1 : ℝ)) ^ (1 / 2 : ℝ)) =
          (1 / 2 : ℝ) * Real.log ((x : ℝ) / (p1 : ℝ)) :=
        Real.log_rpow (div_pos hxpos hp1pos) _
      have h3 : Real.log ((x : ℝ) / (p1 : ℝ)) = L - Real.log (p1 : ℝ) := by
        rw [Real.log_div hxpos.ne' hp1pos.ne']
      linarith
    have hlogA : Real.log ((x : ℝ) / ((p1 : ℝ) * (p2 : ℝ))) =
        L - Real.log (p1 : ℝ) - Real.log (p2 : ℝ) := by
      rw [Real.log_div hxpos.ne' (mul_ne_zero hp1pos.ne' hp2pos.ne'),
        Real.log_mul hp1pos.ne' hp2pos.ne']
      dsimp only [L]
      ring
    linarith
  have hA_ge : ∀ p1 ∈ P1, ∀ p2 ∈ P2 p1,
      (x : ℝ) ^ (1 / 3 : ℝ) ≤ (x : ℝ) / ((p1 : ℝ) * (p2 : ℝ)) := by
    intro p1 hp1 p2 hp2
    have h1 := hkey p1 hp1 p2 hp2
    have h2 : Real.log ((x : ℝ) ^ (1 / 3 : ℝ)) = (1 / 3 : ℝ) * L := Real.log_rpow hxpos _
    have hp1pos : (0 : ℝ) < (p1 : ℝ) := by exact_mod_cast (hp1facts p1 hp1).2.2.pos
    have hp2pos : (0 : ℝ) < (p2 : ℝ) := by exact_mod_cast (hp2facts p1 p2 hp2).2.2.pos
    have hpos : (0 : ℝ) < (x : ℝ) / ((p1 : ℝ) * (p2 : ℝ)) :=
      div_pos hxpos (mul_pos hp1pos hp2pos)
    exact (Real.log_le_log_iff (Real.rpow_pos_of_pos hxpos _) hpos).mp (by linarith)
  have hpoint : ∀ p1 ∈ P1, ∀ p2 ∈ P2 p1, ((N3 p1 p2).card : ℝ) ≤ M p1 p2 + N p1 p2 := by
    intro p1 hp1 p2 hp2
    have h2 : A0 ≤ (x : ℝ) / ((p1 : ℝ) * (p2 : ℝ)) := le_trans hA0x (hA_ge p1 hp1 p2 hp2)
    let D := (p1:ℝ)*(p2:ℝ)
    have hpp := (hp1facts p1 hp1).2.2.pos
    have hpq := (hp2facts p1 p2 hp2).2.2.pos
    have hD : 0<D := by dsimp only [D]; positivity
    have ha : (x:ℝ)/D/2≤l/D := by rw [div_right_comm]; exact div_le_div_of_nonneg_right hl hD.le
    have hh := hdy ((x:ℝ)/D) (l/D) (u/D) h2 ha (div_le_div_of_nonneg_right hu hD.le)
      (div_le_div_of_nonneg_right hmax hD.le)
    simpa only [N3,M,N,V,D,sub_div] using hh
  have hNpt : ∀ p1 ∈ P1, ∀ p2 ∈ P2 p1,
      N p1 p2 ≤ (9 * K * (x : ℝ) / L ^ 2) * ((1 / (p1 : ℝ)) * (1 / (p2 : ℝ))) := by
    intro p1 hp1 p2 hp2
    have h1 := hkey p1 hp1 p2 hp2
    have hp1pos : (0 : ℝ) < (p1 : ℝ) := by exact_mod_cast (hp1facts p1 hp1).2.2.pos
    have hp2pos : (0 : ℝ) < (p2 : ℝ) := by exact_mod_cast (hp2facts p1 p2 hp2).2.2.pos
    have hlogApos : 0 < Real.log ((x : ℝ) / ((p1 : ℝ) * (p2 : ℝ))) := by linarith
    have hsq : (L / 3) ^ 2 ≤ (Real.log ((x : ℝ) / ((p1 : ℝ) * (p2 : ℝ)))) ^ 2 := by nlinarith
    have hstep : K * ((x : ℝ) / ((p1 : ℝ) * (p2 : ℝ))) /
        (Real.log ((x : ℝ) / ((p1 : ℝ) * (p2 : ℝ)))) ^ 2 ≤
        K * ((x : ℝ) / ((p1 : ℝ) * (p2 : ℝ))) / (L / 3) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
    calc N p1 p2 ≤ K * ((x : ℝ) / ((p1 : ℝ) * (p2 : ℝ))) / (L / 3) ^ 2 := hstep
      _ = (9 * K * (x : ℝ) / L ^ 2) * ((1 / (p1 : ℝ)) * (1 / (p2 : ℝ))) := by
        field_simp
        ring
  have hz1' : 1 ≤ Taske724d7d203de1af512de02c5_z x := by
    have h5 : (1 : ℝ) ≤ (Taske724d7d203de1af512de02c5_z x : ℝ) := by linarith [hz4]
    exact_mod_cast h5
  have hsumP1 : (∑ p1 ∈ P1, (1 : ℝ) / (p1 : ℝ)) ≤ S0 := by
    have h1 : P1 = (Finset.Ioc (Taske724d7d203de1af512de02c5_z x - 1)
        (Taske724d7d203de1af512de02c5_root x)).filter Nat.Prime := by
      apply Finset.ext
      intro p
      change p ∈ (Finset.Icc (Taske724d7d203de1af512de02c5_z x)
          (Taske724d7d203de1af512de02c5_root x)).filter Nat.Prime ↔
        p ∈ (Finset.Ioc (Taske724d7d203de1af512de02c5_z x - 1)
          (Taske724d7d203de1af512de02c5_root x)).filter Nat.Prime
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h2, h3⟩, hp⟩
        exact ⟨⟨by omega, h3⟩, hp⟩
      · rintro ⟨⟨h2, h3⟩, hp⟩
        exact ⟨⟨by omega, h3⟩, hp⟩
    rw [h1]
    have hza : ((Taske724d7d203de1af512de02c5_z x - 1 : ℕ) : ℝ) =
        (Taske724d7d203de1af512de02c5_z x : ℝ) - 1 := by
      rw [Nat.cast_sub hz1', Nat.cast_one]
    have hlogb : Real.log ((Taske724d7d203de1af512de02c5_root x : ℕ) : ℝ) ≤ L / 3 := by
      have h2 : Real.log ((Taske724d7d203de1af512de02c5_root x : ℕ) : ℝ) ≤
          Real.log ((x : ℝ) ^ (1 / 3 : ℝ)) := Real.log_le_log (by linarith [hroot4]) hrootle
      have h3 : Real.log ((x : ℝ) ^ (1 / 3 : ℝ)) = (1 / 3 : ℝ) * L := Real.log_rpow hxpos _
      linarith
    refine Taske724d7d203de1af512de02c5_chen_triple_size_aux_recip c _ hc hM
      (Taske724d7d203de1af512de02c5_z x - 1) (Taske724d7d203de1af512de02c5_root x) ?_ ?_ ?_
    · have h4 : (2 : ℝ) ≤ ((Taske724d7d203de1af512de02c5_z x - 1 : ℕ) : ℝ) := by
        rw [hza]; linarith [hz4]
      exact_mod_cast h4
    · omega
    · rw [hza]
      linarith [hzlog, hlogb]
  have hsumP2 : ∀ p1 ∈ P1, (∑ p2 ∈ P2 p1, (1 : ℝ) / (p2 : ℝ)) ≤ S0 := by
    intro p1 hp1
    obtain ⟨hz1, hr1, hpr1⟩ := hp1facts p1 hp1
    have hp1pos : (0 : ℝ) < (p1 : ℝ) := by exact_mod_cast hpr1.pos
    have hp1le : (p1 : ℝ) ≤ (x : ℝ) ^ (1 / 3 : ℝ) := le_trans (by exact_mod_cast hr1) hrootle
    have hcube : ((x : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (x : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
      norm_num
    have hprod : (p1 : ℝ) * ((Taske724d7d203de1af512de02c5_root x : ℕ) : ℝ) ^ 2 ≤ (x : ℝ) := by
      have h1 : (p1 : ℝ) * ((Taske724d7d203de1af512de02c5_root x : ℕ) : ℝ) ^ 2 ≤
          ((x : ℝ) ^ (1 / 3 : ℝ)) * ((x : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
        refine mul_le_mul hp1le ?_ (by positivity) (by positivity)
        exact pow_le_pow_left₀ (by linarith [hroot4]) hrootle 2
      have h2 : ((x : ℝ) ^ (1 / 3 : ℝ)) * ((x : ℝ) ^ (1 / 3 : ℝ)) ^ 2 =
          ((x : ℝ) ^ (1 / 3 : ℝ)) ^ 3 := by ring
      linarith [hcube]
    have hsq : ((Taske724d7d203de1af512de02c5_root x : ℕ) : ℝ) ^ 2 ≤ (x : ℝ) / (p1 : ℝ) := by
      rw [le_div_iff₀ hp1pos]
      linarith [hprod]
    have hrle : ((Taske724d7d203de1af512de02c5_root x : ℕ) : ℝ) ≤
        ((x : ℝ) / (p1 : ℝ)) ^ (1 / 2 : ℝ) := by
      have h1 : ((Taske724d7d203de1af512de02c5_root x : ℕ) : ℝ) ≤
          Real.sqrt ((x : ℝ) / (p1 : ℝ)) := Real.le_sqrt_of_sq_le hsq
      rwa [Real.sqrt_eq_rpow] at h1
    have hbfloor : Taske724d7d203de1af512de02c5_root x ≤
        ⌊((x : ℝ) / (p1 : ℝ)) ^ (1 / 2 : ℝ)⌋₊ := Nat.le_floor hrle
    have hroot2 : 2 ≤ Taske724d7d203de1af512de02c5_root x := by
      have h4 : (2 : ℝ) ≤ ((Taske724d7d203de1af512de02c5_root x : ℕ) : ℝ) := by linarith [hroot4]
      exact_mod_cast h4
    refine Taske724d7d203de1af512de02c5_chen_triple_size_aux_recip c _ hc hM
      (Taske724d7d203de1af512de02c5_root x) ⌊((x : ℝ) / (p1 : ℝ)) ^ (1 / 2 : ℝ)⌋₊
      hroot2 hbfloor ?_
    have hbpos : (0 : ℝ) < ((⌊((x : ℝ) / (p1 : ℝ)) ^ (1 / 2 : ℝ)⌋₊ : ℕ) : ℝ) := by
      have h4 : 0 < ⌊((x : ℝ) / (p1 : ℝ)) ^ (1 / 2 : ℝ)⌋₊ := by omega
      exact_mod_cast h4
    have h1 : Real.log ((⌊((x : ℝ) / (p1 : ℝ)) ^ (1 / 2 : ℝ)⌋₊ : ℕ) : ℝ) ≤
        Real.log (((x : ℝ) / (p1 : ℝ)) ^ (1 / 2 : ℝ)) :=
      Real.log_le_log hbpos (Nat.floor_le (by positivity))
    have h2 : Real.log (((x : ℝ) / (p1 : ℝ)) ^ (1 / 2 : ℝ)) =
        (1 / 2 : ℝ) * (L - Real.log (p1 : ℝ)) := by
      rw [Real.log_rpow (div_pos hxpos hp1pos), Real.log_div hxpos.ne' hp1pos.ne']
    have h3 : 0 ≤ Real.log (p1 : ℝ) := by
      have h4 : (1 : ℝ) ≤ (p1 : ℝ) := by
        have h5 : (1 : ℝ) ≤ (Taske724d7d203de1af512de02c5_z x : ℝ) := by linarith [hz4]
        have h6 : (Taske724d7d203de1af512de02c5_z x : ℝ) ≤ (p1 : ℝ) := by exact_mod_cast hz1
        linarith
      exact Real.log_nonneg h4
    linarith [hrootlog]
  have hM2 : (∑ p1 ∈ P1, ∑ p2 ∈ P2 p1, M p1 p2) ≤
      V * (∑ p1 ∈ P1, (1 / (L - Real.log (p1 : ℝ))) *
        Real.log ((L - Real.log (p1 : ℝ) - L / 3) / (L / 3)) / (p1 : ℝ)) +
      V * ((36 * c + 6) / L ^ 2) * S0 := by
    calc (∑ p1 ∈ P1, ∑ p2 ∈ P2 p1, M p1 p2)
        ≤ ∑ p1 ∈ P1, ∑ p2 ∈ P2 p1,
            (V / (p1 : ℝ)) *
              (1 / ((p2 : ℝ) * Real.log ((x : ℝ) / ((p1 : ℝ) * (p2 : ℝ))))) := by
          refine Finset.sum_le_sum fun p1 hp1 => Finset.sum_le_sum fun p2 hp2 => ?_
          have hk := hkey p1 hp1 p2 hp2
          have hp1pos : (0 : ℝ) < (p1 : ℝ) := by exact_mod_cast (hp1facts p1 hp1).2.2.pos
          have hp2pos : (0 : ℝ) < (p2 : ℝ) := by exact_mod_cast (hp2facts p1 p2 hp2).2.2.pos
          have hlogA : Real.log ((x : ℝ) / ((p1 : ℝ) * (p2 : ℝ))) ≠ 0 := by linarith
          refine le_of_eq ?_
          dsimp only [M]
          field_simp
      _ = ∑ p1 ∈ P1, (V / (p1 : ℝ)) *
            ∑ p2 ∈ P2 p1,
              (1 / ((p2 : ℝ) * Real.log ((x : ℝ) / ((p1 : ℝ) * (p2 : ℝ))))) := by
          refine Finset.sum_congr rfl fun p1 hp1 => ?_
          rw [Finset.mul_sum]
      _ ≤ ∑ p1 ∈ P1, (V / (p1 : ℝ)) *
            ((1 / (L - Real.log (p1 : ℝ))) *
              Real.log ((L - Real.log (p1 : ℝ) - L / 3) / (L / 3)) + (36 * c + 6) / L ^ 2) := by
          refine Finset.sum_le_sum fun p1 hp1 => ?_
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact hinter p1 (hp1facts p1 hp1).1 (hp1facts p1 hp1).2.1
      _ = V * (∑ p1 ∈ P1, (1 / (L - Real.log (p1 : ℝ))) *
            Real.log ((L - Real.log (p1 : ℝ) - L / 3) / (L / 3)) / (p1 : ℝ)) +
          V * ((36 * c + 6) / L ^ 2) * (∑ p1 ∈ P1, (1 : ℝ) / (p1 : ℝ)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p1 hp1 => ?_
          have hp1ne : (p1 : ℝ) ≠ 0 := by
            have h4 : (0 : ℝ) < (p1 : ℝ) := by exact_mod_cast (hp1facts p1 hp1).2.2.pos
            exact h4.ne'
          field_simp
      _ ≤ V * (∑ p1 ∈ P1, (1 / (L - Real.log (p1 : ℝ))) *
            Real.log ((L - Real.log (p1 : ℝ) - L / 3) / (L / 3)) / (p1 : ℝ)) +
          V * ((36 * c + 6) / L ^ 2) * S0 := by
          refine add_le_add le_rfl ?_
          exact mul_le_mul_of_nonneg_left hsumP1 (by positivity)
  have hN2 : (∑ p1 ∈ P1, ∑ p2 ∈ P2 p1, N p1 p2) ≤ 9 * K * (x : ℝ) / L ^ 2 * S0 * S0 := by
    calc (∑ p1 ∈ P1, ∑ p2 ∈ P2 p1, N p1 p2)
        ≤ ∑ p1 ∈ P1, ∑ p2 ∈ P2 p1,
            (9 * K * (x : ℝ) / L ^ 2) * ((1 / (p1 : ℝ)) * (1 / (p2 : ℝ))) := by
          refine Finset.sum_le_sum fun p1 hp1 => Finset.sum_le_sum fun p2 hp2 => ?_
          exact hNpt p1 hp1 p2 hp2
      _ = (9 * K * (x : ℝ) / L ^ 2) *
            ∑ p1 ∈ P1, ∑ p2 ∈ P2 p1, (1 / (p1 : ℝ)) * (1 / (p2 : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p1 hp1 => ?_
          rw [Finset.mul_sum]
      _ = (9 * K * (x : ℝ) / L ^ 2) *
            ∑ p1 ∈ P1, (1 / (p1 : ℝ)) * ∑ p2 ∈ P2 p1, (1 / (p2 : ℝ)) := by
          congr 1
          refine Finset.sum_congr rfl fun p1 hp1 => ?_
          rw [Finset.mul_sum]
      _ ≤ (9 * K * (x : ℝ) / L ^ 2) * ∑ p1 ∈ P1, (1 / (p1 : ℝ)) * S0 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p1 hp1 => ?_) (by positivity)
          refine mul_le_mul_of_nonneg_left (hsumP2 p1 hp1) (by positivity)
      _ = (9 * K * (x : ℝ) / L ^ 2) * ((∑ p1 ∈ P1, (1 / (p1 : ℝ))) * S0) := by
          rw [Finset.sum_mul]
      _ ≤ (9 * K * (x : ℝ) / L ^ 2) * (S0 * S0) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right hsumP1 (by positivity)
      _ = 9 * K * (x : ℝ) / L ^ 2 * S0 * S0 := by ring
  have htot : (((Taske724d7d203de1af512de02c5_tripleRaw x).filter fun n : ℕ => l<(n:ℝ) ∧ (n:ℝ)≤u).card : ℝ) ≤
      V * (Taske724d7d203de1af512de02c5_C / L) + (x : ℝ) / L ^ 2 * E := by
    calc (((Taske724d7d203de1af512de02c5_tripleRaw x).filter fun n : ℕ => l<(n:ℝ) ∧ (n:ℝ)≤u).card : ℝ)
        ≤ ∑ p1 ∈ P1, ∑ p2 ∈ P2 p1, ((N3 p1 p2).card : ℝ) := hcount
      _ ≤ ∑ p1 ∈ P1, ∑ p2 ∈ P2 p1, (M p1 p2 + N p1 p2) :=
          Finset.sum_le_sum fun p1 hp1 => Finset.sum_le_sum fun p2 hp2 => hpoint p1 hp1 p2 hp2
      _ = (∑ p1 ∈ P1, ∑ p2 ∈ P2 p1, M p1 p2) + (∑ p1 ∈ P1, ∑ p2 ∈ P2 p1, N p1 p2) := by
          simp only [Finset.sum_add_distrib]
      _ ≤ (V * (∑ p1 ∈ P1, (1 / (L - Real.log (p1 : ℝ))) *
            Real.log ((L - Real.log (p1 : ℝ) - L / 3) / (L / 3)) / (p1 : ℝ)) +
          V * ((36 * c + 6) / L ^ 2) * S0) +
          9 * K * (x : ℝ) / L ^ 2 * S0 * S0 := add_le_add hM2 hN2
      _ ≤ (V * (Taske724d7d203de1af512de02c5_C / L + (54 * c + 10) / L ^ 2) +
          V * ((36 * c + 6) / L ^ 2) * S0) +
          9 * K * (x : ℝ) / L ^ 2 * S0 * S0 := by
          refine add_le_add ?_ le_rfl
          refine add_le_add ?_ le_rfl
          exact mul_le_mul_of_nonneg_left houter (by positivity)
      _ = V*(Taske724d7d203de1af512de02c5_C/L) + V/L^2*((54*c+10)+(36*c+6)*S0) + 9*K*(x:ℝ)/L^2*S0*S0 := by ring
      _ ≤ V*(Taske724d7d203de1af512de02c5_C/L) + ((x:ℝ)/2)/L^2*((54*c+10)+(36*c+6)*S0) + 9*K*(x:ℝ)/L^2*S0*S0 := by gcongr
      _ = _ := by dsimp only [E]; ring
  exact htot

-- Cutting the cofactor enlarges the interval for the sieve main term by at
-- most 2*x*delta. The two ambient-scale errors are explicit.
private theorem interval_triple_estimate (ε : ℝ) (hε : 0<ε) :
    ∃ C E : ℝ, 0<C ∧ 0≤E ∧ ∀ᶠ x : ℕ in atTop, ∀ l u : ℕ,
    (x:ℝ)/2≤(l:ℝ) → l≤u → u≤x →
    (((Taske724d7d203de1af512de02c5_tripleRaw x).filter fun n => n∈Ioc l u ∧ (n-2).Prime).card:ℝ) ≤
      (Taske724d7d203de1af512de02c5_b3+ε)*Taske724d7d203de1af512de02c5_V (Taske724d7d203de1af512de02c5_w x)*
        ((((u:ℝ)-l)+2*x*TSw_delta x)*(Taske724d7d203de1af512de02c5_C/Real.log x)+
          (x:ℝ)/(Real.log x)^2*E)+(2*x*TSw_delta x+3)+C*x*(Real.log x)^(-(39:ℝ)) := by
  classical
  obtain ⟨C,hC,h⟩ := chen_interval_switched_triples ε hε
  obtain ⟨E,hE,hr⟩ := switched_raw_interval_mass
  refine ⟨C,E,hC,hE,?_⟩
  filter_upwards [h,hr,eventually_ge_atTop (2:ℕ)] with x hs hr hx
  intro l u hlo hlu hux
  let δ := TSw_delta x
  let L := max ((x:ℝ)/2) ((l:ℝ)/(1+δ))
  let U := min (x:ℝ) ((u:ℝ)*(1+δ))
  have hlog : 0<Real.log (x:ℝ) := Real.log_pos (by exact_mod_cast hx)
  have hd : 0≤δ := (Real.rpow_pos_of_pos hlog _).le
  have hpos : 0<1+δ := by linarith
  have hlu' : (l:ℝ)≤u := by exact_mod_cast hlu
  have hux' : (u:ℝ)≤x := by exact_mod_cast hux
  have hdl : (l:ℝ)/(1+δ)≤l := div_le_self (Nat.cast_nonneg _) (by linarith)
  have hdu : (u:ℝ)≤(u:ℝ)*(1+δ) := le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)
  have hr' := hr L U (le_max_left _ _)
    ((max_le hlo hdl).trans (hlu'.trans (le_min hux' hdu))) (min_le_left _ _)
  let S := (Taske724d7d203de1af512de02c5_tripleRaw x).filter fun n : ℕ =>
    (l:ℝ)<(n:ℝ)*(1+δ) ∧ (n:ℝ)≤(u:ℝ)*(1+δ)
  have hsub : S ⊆ (Taske724d7d203de1af512de02c5_tripleRaw x).filter fun n : ℕ => L<(n:ℝ) ∧ (n:ℝ)≤U := by
    intro n hn
    obtain ⟨hrn,hnl,hnu⟩ := mem_filter.mp hn
    obtain ⟨hn₁,hn₂⟩ := mem_Ioc.mp (mem_filter.mp hrn).1
    have hxr : (x:ℝ)<2*(n:ℝ) := by exact_mod_cast (show x<2*n by omega)
    exact mem_filter.mpr ⟨hrn,max_lt (by linarith) ((div_lt_iff₀ hpos).mpr hnl),
      le_min (by exact_mod_cast hn₂) hnu⟩
  have hb : (u:ℝ)*δ≤x*δ := mul_le_mul_of_nonneg_right hux' hd
  have hc : (l:ℝ)*δ≤x*δ := mul_le_mul_of_nonneg_right (hlu'.trans hux') hd
  have hleft : (l:ℝ)-(x:ℝ)*δ≤(l:ℝ)/(1+δ) := by
    apply (le_div_iff₀ hpos).mpr
    nlinarith only [hc,mul_nonneg (Nat.cast_nonneg x (α:=ℝ)) (sq_nonneg δ)]
  have hwidth : U-L≤((u:ℝ)-l)+2*x*δ := by
    linarith only [min_le_right (x:ℝ) ((u:ℝ)*(1+δ)),le_max_right ((x:ℝ)/2) ((l:ℝ)/(1+δ)),hleft,hb]
  have hB : 0≤(Taske724d7d203de1af512de02c5_b3+ε)*Taske724d7d203de1af512de02c5_V (Taske724d7d203de1af512de02c5_w x) :=
    mul_nonneg (add_nonneg (by unfold Taske724d7d203de1af512de02c5_b3; positivity) hε.le)
      (Taske724d7d203de1af512de02c5_chen_V_bounds_aux_V_pos _).le
  have hraw := ((Nat.cast_le (α:=ℝ)).mpr (card_le_card hsub)).trans hr'
  exact (hs l u).trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hraw.trans
    (add_le_add (mul_le_mul_of_nonneg_right hwidth (div_nonneg
      Taske724d7d203de1af512de02c5_chen_triple_size_aux_C_pos.le hlog.le)) le_rfl)) hB) le_rfl) le_rfl)

private theorem interval_rough_count (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ x : ℕ in atTop, ∀ l u : ℕ, x/2+5≤l → l≤u → u≤x →
      (Taske724d7d203de1af512de02c5_a1-ε)*((u:ℝ)-l)*Taske724d7d203de1af512de02c5_V (Taske724d7d203de1af512de02c5_z x)-
        C*((x+2:ℕ):ℝ)*(Real.log ((x+2:ℕ):ℝ))^(-(3:ℝ)) ≤
        (((Ioc l u)∩coreRough x).card:ℝ)*Real.log x := by
  classical
  obtain ⟨C,hC,h⟩ := chen_interval_rough_eighth_mass ε 3 hε (by norm_num)
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop (12:ℕ)] with x hx hx0
  intro l u hfloor hlu hux
  let T := (Ioc (l-2) (u-2)).filter fun p => p.Prime ∧ (p+2).Coprime (roughProduct x)
  have hcard : T.card≤((Ioc l u)∩coreRough x).card := by
    apply card_le_card_of_injOn (fun p => p+2)
    · intro p hp
      change p+2 ∈ (Ioc l u ∩ coreRough x)
      obtain ⟨hI,hprime,hcop⟩ := mem_filter.mp hp
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hI
      have hc := hcop.symm
      apply mem_inter.mpr
      refine ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,
        by simpa using hprime,?_,by omega⟩⟩
      intro q hq
      obtain ⟨hqp,hdiv,_⟩ := Nat.mem_primeFactors.mp hq
      by_contra! hlt
      have hpodd := Nat.odd_iff.mp (hprime.odd_of_ne_two (by omega))
      have h3 : 3≤q := by
        by_contra! hh
        have : q=2 := by have := hqp.two_le; omega
        subst q
        have := Nat.dvd_iff_mod_eq_zero.mp hdiv
        omega
      have hin : q∈Taske724d7d203de1af512de02c5_chen_A1_lower_aux_oddPrimes (Taske724d7d203de1af512de02c5_z x) :=
        mem_filter.mpr ⟨mem_Icc.mpr ⟨h3,by omega⟩,hqp⟩
      rw [←Taske724d7d203de1af512de02c5_chen_A1_lower_aux_oddProd_factors] at hin
      exact hqp.not_dvd_one (hc ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hin) hdiv)
    · exact fun _ _ _ _ he => Nat.add_right_cancel he
  have hloc := hx (l-2) (u-2) (by omega) (by omega) (by omega) (by omega)
  have he : ((u-2:ℕ):ℝ)-((l-2:ℕ):ℝ)=(u:ℝ)-l := by
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]; ring
  rw [he] at hloc
  apply hloc.trans
  calc (∑ p ∈ T,Real.log (p:ℝ)) ≤ ∑ _p ∈ T,Real.log (x:ℝ) := by
         apply sum_le_sum
         intro p hp
         obtain ⟨hI,hp',_⟩ := mem_filter.mp hp
         exact Real.log_le_log (by exact_mod_cast hp'.pos)
           (by exact_mod_cast ((mem_Ioc.mp hI).2.trans ((Nat.sub_le u 2).trans hux)) : (p:ℝ)≤x)
       _ = (T.card:ℝ)*Real.log x := by simp [sum_const,nsmul_eq_mul]
       _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.log_natCast_nonneg _)

private theorem interval_core_medium (x l u p : ℕ) (hl : 2≤l) :
    ((Ioc l u)∩coreShifted x p).card ≤ (intervalMedium x (l-2) (u-2) p).card := by
  classical
  apply card_le_card_of_injOn (fun n => n-2)
  · intro n hn
    obtain ⟨hI,hn⟩ := mem_inter.mp hn
    obtain ⟨hn,hdiv⟩ := mem_filter.mp hn
    obtain ⟨_,hprime,hr,_⟩ := mem_filter.mp hn
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hI
    have he : n-2+2=n := by omega
    change n-2 ∈ intervalMedium x (l-2) (u-2) p
    exact mem_intervalMedium.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,hprime,he ▸ hdiv⟩,he ▸ hr⟩
  · intro n hn m hm he
    have h₁ := (mem_Ioc.mp (mem_inter.mp hn).1).1
    have h₂ := (mem_Ioc.mp (mem_inter.mp hm).1).1
    change n-2=m-2 at he
    omega

private theorem interval_medium_count :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ x : ℕ in atTop, ∀ l u : ℕ, x/2+5≤l → l≤u → u≤x →
    (∑ p ∈ mediumPrimes x, (((Ioc l u)∩coreShifted x p).card:ℝ))*Real.log x ≤
      (1+Taske724d7d203de1af512de02c5_slack)*Taske724d7d203de1af512de02c5_a2*
        ((u:ℝ)-l)*Taske724d7d203de1af512de02c5_V (Taske724d7d203de1af512de02c5_z x)+
        C*((x+2:ℕ):ℝ)*(Real.log ((x+2:ℕ):ℝ))^(-(4:ℝ)) := by
  classical
  let η : ℝ := 1/100000
  let a := Taske724d7d203de1af512de02c5_a2
  let B : ℝ := (8/3)*(3-8/1000)/(4/3-8/1000)
  let E := 2*Real.exp Real.eulerMascheroniConstant
  have hη : 0<η := by norm_num [η]
  have hη1 : η<1 := by norm_num [η]
  have hE : 0<E := by dsimp only [E]; positivity
  have hB : 0<Real.log B := Real.log_pos (by norm_num [B])
  have ha : a=E*Real.log B/(8*(499/1000)) := by
    norm_num [a,E,B,Taske724d7d203de1af512de02c5_a2,Taske724d7d203de1af512de02c5_slack]
  have ha0 : 0<a := by rw [ha]; positivity
  obtain ⟨C,hC,h⟩ := chen_interval_medium_sum η 4 hη hη1 (by norm_num)
  refine ⟨C/(1-η)^2,div_pos hC (sq_pos_of_pos (sub_pos.mpr hη1)),?_⟩
  have hz := Taske724d7d203de1af512de02c5_chen_V_bounds_aux_z_ratio.eventually_lt_const
    (show (1/8:ℝ)<(1+η)/8 by linarith)
  have hl := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (Real.log 3/η)
  filter_upwards [h,hz,hl,eventually_ge_atTop (12:ℕ)] with x hx hz hl hx0
  intro l u hfloor hlu hux
  let Z := Taske724d7d203de1af512de02c5_z x
  let V := Taske724d7d203de1af512de02c5_V Z
  let L := Real.log (x:ℝ)
  let W := (u:ℝ)-l
  let S := ∑ p ∈ mediumPrimes x, ((intervalMedium x (l-2) (u-2) p).card:ℝ)
  let err := ((x+2:ℕ):ℝ)*(Real.log ((x+2:ℕ):ℝ))^(-(4:ℝ))
  have hL : 0<L := Real.log_pos (by exact_mod_cast (show 1<x by omega))
  have hW : 0≤W := sub_nonneg.mpr (by exact_mod_cast hlu)
  have hV := (Taske724d7d203de1af512de02c5_chen_V_bounds_aux_V_pos Z).le
  have hS : 0≤S := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hxpos : (0:ℝ)<x := by exact_mod_cast (show 0<x by omega)
  have hlpos : (0:ℝ)<((l-2:ℕ):ℝ) := by exact_mod_cast (show 0<l-2 by omega)
  have hfl : (1-η)*L≤Real.log ((l-2:ℕ):ℝ) := by
    have hh := Real.log_le_log hxpos (show (x:ℝ)≤3*((l-2:ℕ):ℝ) by exact_mod_cast (show x≤3*(l-2) by omega))
    rw [Real.log_mul (by norm_num) hlpos.ne'] at hh
    change Real.log 3/η≤L at hl
    linarith only [hh,(div_le_iff₀ hη).mp hl]
  have hcut := (div_le_iff₀ hL).mp hz.le
  have hZ : Real.log (Z:ℝ)≤(1+η)/8*L := hcut
  have hd : Real.log (mediumLimit x)=(499/1000)*L := Real.log_rpow hxpos _
  have hw := hx (l-2) (u-2) (by omega) (by omega) (by omega) (by omega)
  have hlen : ((u-2:ℕ):ℝ)-((l-2:ℕ):ℝ)=W := by
    dsimp only [W]; rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]; ring
  rw [hlen,hd,mul_assoc C _ _] at hw
  change (1-η)*S*Real.log ((l-2:ℕ):ℝ)≤(1+η)^4*E*(V*Real.log (Z:ℝ))*W*(1/((499/1000)*L))*Real.log B+C*err at hw
  have hmain : (1+η)^4*E*(V*Real.log (Z:ℝ))*W*(1/((499/1000)*L))*Real.log B≤(1+η)^5*(a*W*V) := by
    calc _ ≤ (1+η)^4*E*(V*((1+η)/8*L))*W*(1/((499/1000)*L))*Real.log B := by gcongr
         _ = _ := by rw [ha]; field_simp [hL.ne'] <;> ring
  have hh := (mul_le_mul_of_nonneg_left hfl (mul_nonneg (sub_nonneg.mpr hη1.le) hS)).trans
    (hw.trans (add_le_add hmain le_rfl))
  have hconst : (1+η)^5≤(1+Taske724d7d203de1af512de02c5_slack)*(1-η)^2 := by
    norm_num [η,Taske724d7d203de1af512de02c5_slack]
  have hs := sum_le_sum (s:=mediumPrimes x) fun p _ =>
    (Nat.cast_le (α:=ℝ)).mpr (interval_core_medium x l u p (by omega))
  apply (mul_le_mul_of_nonneg_right hs hL.le).trans
  rw [mul_assoc (C/(1-η)^2) _ _]
  change S*L ≤ (1+Taske724d7d203de1af512de02c5_slack)*a*W*V+C/(1-η)^2*err
  apply le_of_mul_le_mul_left (a:=(1-η)^2) _ (sq_pos_of_pos (sub_pos.mpr hη1))
  have hce : (1-η)^2*(C/(1-η)^2*err)=C*err := by field_simp [(sub_pos.mpr hη1).ne']
  rw [mul_add,hce]
  linarith only [hh,mul_le_mul_of_nonneg_right hconst (mul_nonneg (mul_nonneg ha0.le hW) hV)]

private theorem interval_core_balance {s κ L W V A B D P M T G e₁ e₂ e₃ e₄ : ℝ}
    (hs : 0<1-s) (hs1 : 1-s≤1) (hκ : 0<κ) (hL : 0<L) (hW : 0≤W)
    (hV : (1-s)*8*κ/L≤V) (hb : 1/100≤8*(1-s)^2*(A-B/2-D/2))
    (ha : A*W*V/L≤P+e₁) (hm : M≤B*W*V/L+e₂) (ht : T≤D*W*V/L+e₃)
    (hw : 2*P≤2*G+M+T+e₄) :
    (κ/100)*W/L^2≤G+e₁+(e₂+e₃+e₄)/2 := by
  let K := A-B/2-D/2
  have hK : 0≤K := by
    change 1/100≤8*(1-s)^2*K at hb
    by_contra! hn
    linarith only [hb,mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤8*(1-s)^2) hn.le]
  have hsingle : (1-s)^2≤1-s := by
    simpa only [sq,mul_one] using mul_le_mul_of_nonneg_left hs1 hs.le
  have hcoeff : 1/100≤8*(1-s)*K := hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsingle (by norm_num : (0:ℝ)≤8)) hK)
  have hnum : κ/100 * W / L^2 ≤ K*W*((1-s)*8*κ/L)/L := calc
    _ = (1/100)*(κ*W/L^2) := by ring
    _ ≤ (8*(1-s)*K)*(κ*W/L^2) := mul_le_mul_of_nonneg_right hcoeff (by positivity)
    _ = _ := by ring
  have hcomp := hnum.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hV (mul_nonneg hK hW)) hL.le)
  dsimp only [K] at hcomp
  simp only [div_eq_mul_inv] at ha hm ht hcomp ⊢
  linarith only [ha,hm,ht,hw,hcomp]

private theorem interval_sieve_error_scales : ∀ᶠ x : ℕ in atTop,
    let L := Real.log (x:ℝ)
    1≤L ∧ L^3≤(x:ℝ) ∧ TSw_delta x≤1/L^3 ∧
    (((largeSquares x (Taske724d7d203de1af512de02c5_z x-1)).card:ℝ)≤x/L^3) ∧
    (∀ n : ℕ, 3≤n → ((x+2:ℕ):ℝ)*(Real.log ((x+2:ℕ):ℝ))^(-(n:ℝ))≤2*x/L^3) ∧
    (x:ℝ)*L^(-(39:ℝ))≤x/L^3 := by
  have hl := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (1:ℝ)
  have hr := (isLittleO_log_rpow_rpow_atTop 3 (by norm_num : (0:ℝ)<1/8)).bound (by norm_num : (0:ℝ)<1/2)
  have hpow := ((tendsto_rpow_atTop (by norm_num : 0<(1/8:ℝ))).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (2:ℝ)
  filter_upwards [hl,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hr,hpow,
    Taske724d7d203de1af512de02c5_conv_bv_aux_logpow 1 3 zero_lt_one,eventually_ge_atTop (2:ℕ)] with x hL1 hr hpow h3 hx
  intro L
  change 1≤L at hL1
  have hL : 0<L := zero_lt_one.trans_le hL1
  have hxpos : (0:ℝ)<x := by exact_mod_cast (show 0<x by omega)
  have hp3 : L^3≤(x:ℝ) := by
    rw [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast,Real.rpow_one] at h3
    exact h3
  change ‖L^(3:ℝ)‖≤1/2*‖(x:ℝ)^(1/8:ℝ)‖ at hr
  rw [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)] at hr
  change 2≤(x:ℝ)^(1/8:ℝ) at hpow
  let Z := Taske724d7d203de1af512de02c5_z x
  have hz := (Nat.le_ceil ((x:ℝ)^(1/8:ℝ)))
  change (x:ℝ)^(1/8:ℝ)≤(Z:ℝ) at hz
  have hz2 : 2≤Z := by exact_mod_cast hpow.trans hz
  have hZ : L^3≤((Z-1:ℕ):ℝ) := by rw [Nat.cast_sub (by omega),Nat.cast_one]; linarith only [hr,hpow,hz]
  have hdec (n : ℕ) (hn : 3≤n) : L^(-(n:ℝ))≤1/L^3 := by
    rw [Real.rpow_neg hL.le,Real.rpow_natCast,one_div]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hL1 hn)
  refine ⟨hL1,hp3,?_,?_,?_,?_⟩
  · exact hdec 20 (by decide)
  · have hc := (Nat.cast_le (α:=ℝ)).mpr (largeSquares_card x (Z-1) (by omega))
    exact (hc.trans Nat.cast_div_le).trans (div_le_div_of_nonneg_left hxpos.le (by positivity) hZ)
  · intro n hn
    have hplus := Real.log_le_log hxpos (show (x:ℝ)≤((x+2:ℕ):ℝ) by exact_mod_cast (show x≤x+2 by omega))
    have hpow' := Real.rpow_le_rpow_of_nonpos hL hplus (neg_nonpos.mpr (Nat.cast_nonneg n))
    have hx' : ((x+2:ℕ):ℝ)≤2*x := by exact_mod_cast (show x+2≤2*x by omega)
    exact (mul_le_mul hx' (hpow'.trans (hdec n hn)) (Real.rpow_nonneg (hL.le.trans hplus) _) (by positivity)).trans_eq (by ring)
  · exact (mul_le_mul_of_nonneg_left (hdec 39 (by decide)) hxpos.le).trans_eq (by ring)

private theorem switched_interval_budget {L X W δ v K b c E R : ℝ}
    (hL : 1≤L) (hX : L^3≤X) (hW : 0≤W) (hδ : 0≤δ) (hδ' : δ≤1/L^3)
    (hv : 0≤v) (hK : 0≤K) (hv' : v≤K/L) (hb : 0≤b) (hc : 0≤c) (hE : 0≤E) :
    b*v*((W+2*X*δ)*(c/L)+X/L^2*E)+(2*X*δ+3)+R*(X/L^3) ≤
      b*v*(c*W/L)+(2*b*K*c+b*K*E+5+R)*(X/L^3) := by
  have hl : 0<L := zero_lt_one.trans_le hL
  have hx : 0≤X := (pow_nonneg hl.le 3).trans hX
  have hrate : 1≤X/L^3 := (le_div_iff₀ (by positivity)).mpr (by simpa using hX)
  have hsmall : X*δ≤X/L^3 := (mul_le_mul_of_nonneg_left hδ' hx).trans_eq (by ring)
  have hvK := hv'.trans (div_le_self hK hL)
  have h₁ : b*v*(X*δ)*(c/L) ≤ b*K*(X/L^3)*c := by
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hvK hb) hsmall
      (mul_nonneg hx hδ) (mul_nonneg hb hK)) (div_le_self hc hL) (div_nonneg hc hl.le) (by positivity)
  have h₂ : b*v*(X/L^2)*E ≤ b*K*E*(X/L^3) := calc
    _ ≤ b*(K/L)*(X/L^2)*E := by gcongr
    _ = _ := by field_simp [hl.ne'] <;> ring
  simp only [div_eq_mul_inv] at h₁ h₂ hsmall hrate ⊢
  linarith only [h₁,h₂,hsmall,hrate]

-- Uniform lower bound for the number of genuinely rough Chen shifts on a
-- subinterval of the dyadic range. The ambient error is independent of the endpoints.
theorem chen_interval_core_count : ∃ c K : ℝ, 0<c ∧ 0<K ∧ ∀ᶠ x : ℕ in atTop,
    ∀ l u : ℕ, x/2+5≤l → l≤u → u≤x →
      c*((u:ℝ)-l)/(Real.log x)^2 ≤ (((Ioc l u)∩coreGood x).card:ℝ)+K*x/(Real.log x)^3 := by
  classical
  let s := Taske724d7d203de1af512de02c5_slack
  let a := Taske724d7d203de1af512de02c5_a1
  let a₂ := Taske724d7d203de1af512de02c5_a2
  let b := Taske724d7d203de1af512de02c5_b3
  let c₃ := Taske724d7d203de1af512de02c5_C
  have hs : 0<s := by norm_num [s,Taske724d7d203de1af512de02c5_slack]
  have hs1 : 0<1-s := by norm_num [s,Taske724d7d203de1af512de02c5_slack]
  have hs2 : 0<1-2*s := by norm_num [s,Taske724d7d203de1af512de02c5_slack]
  have hs' : 1-s≤1 := by linarith only [hs]
  have hspos : 0≤1+s := by linarith only [hs]
  have ha : 0<a := by
    unfold a Taske724d7d203de1af512de02c5_a1 Taske724d7d203de1af512de02c5_slack
    apply div_pos (mul_pos (by positivity) (Real.log_pos (by norm_num))) (by norm_num)
  have ha₂ : 0≤a₂ := by
    unfold a₂ Taske724d7d203de1af512de02c5_a2 Taske724d7d203de1af512de02c5_slack
    exact div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))) (by norm_num)
  have hb : 0<b := by dsimp only [b,Taske724d7d203de1af512de02c5_b3]; positivity
  have hc₃ : 0≤c₃ := Taske724d7d203de1af512de02c5_chen_numeric.1
  obtain ⟨κ,hκ,hV⟩ := Taske724d7d203de1af512de02c5_chen_V_bounds
  obtain ⟨C₁,hC₁,hfirst⟩ := interval_rough_count (s*a) (mul_pos hs ha)
  obtain ⟨C₂,hC₂,hsecond⟩ := interval_medium_count
  obtain ⟨C₃,E,hC₃,hE,hthird⟩ := interval_triple_estimate (s*b) (mul_pos hs hb)
  let U := (1+s)*κ*3/(1-2*s)
  let B := (1+s)*b
  let D := (1+s)^3*b*c₃*3/(8*(1-s)*(1-2*s))
  let K₃ := 2*B*U*c₃+B*U*E+5+C₃
  have hU : 0≤U := by dsimp only [U]; positivity
  have hB : 0≤B := mul_nonneg hspos hb.le
  have hK₃ : 0<K₃ := by dsimp only [K₃]; positivity
  have hbr := core_bracket s a a₂ b c₃ hs.le hs1 hs' hs2 hspos ha₂ hb.le hc₃
    Taske724d7d203de1af512de02c5_chen_numeric.2.1 Taske724d7d203de1af512de02c5_chen_numeric.2.2
  refine ⟨κ/100,2*C₁+C₂+K₃/2+1,by positivity,by positivity,?_⟩
  filter_upwards [hV,hfirst,hsecond,hthird,interval_sieve_error_scales,eventually_ge_atTop (12:ℕ)] with x hv hfirst hsecond hthird herr hx
  intro l u hfloor hlu hux
  let L := Real.log (x:ℝ)
  let W := (u:ℝ)-l
  let V := Taske724d7d203de1af512de02c5_V (Taske724d7d203de1af512de02c5_z x)
  let v := Taske724d7d203de1af512de02c5_V (Taske724d7d203de1af512de02c5_w x)
  let I := Ioc l u
  let P : ℝ := (I∩coreRough x).card
  let M := ∑ p ∈ mediumPrimes x, ((I∩coreShifted x p).card:ℝ)
  let T : ℝ := (I∩forwardTriple x).card
  let G : ℝ := (I∩coreGood x).card
  let r := (x:ℝ)/L^3
  obtain ⟨hL1,hL3,hδ,hQ,hend,h39⟩ := herr
  have hL : 0<L := zero_lt_one.trans_le hL1
  have hr : 0≤r := by dsimp only [r]; positivity
  have hW : 0≤W := sub_nonneg.mpr (by exact_mod_cast hlu)
  have hV0 : 0≤V := (Taske724d7d203de1af512de02c5_chen_V_bounds_aux_V_pos _).le
  have hv0 : 0≤v := (Taske724d7d203de1af512de02c5_chen_V_bounds_aux_V_pos _).le
  have hscale (n : ℕ) (hn : 3≤n) :
      ((x+2:ℕ):ℝ)*(Real.log ((x+2:ℕ):ℝ))^(-(n:ℝ))≤2*r := (hend n hn).trans_eq (by dsimp only [r]; ring)
  have hfirst' := hfirst l u hfloor hlu hux
  change (a-s*a)*W*V-C₁*_*_≤P*L at hfirst'
  have hp : (1-s)*a*W*V/L≤P+2*C₁*r := by
    apply (div_le_iff₀ hL).mpr
    have he := mul_le_mul_of_nonneg_left (hscale 3 (by decide)) hC₁.le
    have hrL := le_mul_of_one_le_right (show 0≤2*C₁*r by positivity) hL1
    change C₁*(((x+2:ℕ):ℝ)*(Real.log ((x+2:ℕ):ℝ))^(-(3:ℝ)))≤_ at he
    linarith only [hfirst',he,hrL]
  have hsecond' := hsecond l u hfloor hlu hux
  change M*L≤(1+s)*a₂*W*V+C₂*_*_ at hsecond'
  have hm : M≤(1+s)*a₂*W*V/L+2*C₂*r := by
    apply le_of_mul_le_mul_right (a:=L) _ hL
    calc M*L ≤ (1+s)*a₂*W*V+(2*C₂*r)*L := by
           have he := mul_le_mul_of_nonneg_left (hscale 4 (by decide)) hC₂.le
           change C₂*(((x+2:ℕ):ℝ)*(Real.log ((x+2:ℕ):ℝ))^(-(4:ℝ)))≤_ at he
           linarith only [hsecond',he,le_mul_of_one_le_right (show 0≤2*C₂*r by positivity) hL1]
         _ = ((1+s)*a₂*W*V/L+2*C₂*r)*L := by field_simp [hL.ne']
  have htset : I∩forwardTriple x=(Taske724d7d203de1af512de02c5_tripleRaw x).filter fun n => n∈Ioc l u ∧ (n-2).Prime := by
    ext n; simp only [I,forwardTriple,mem_filter,mem_inter]; tauto
  have hhalf : (x:ℝ)/2≤(l:ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    exact_mod_cast (show x≤l*2 by omega)
  have ht := hthird l u hhalf hlu hux
  rw [←htset,show Taske724d7d203de1af512de02c5_b3+s*b=B by dsimp only [B,b]; ring] at ht
  have hv' : v≤U/L := hv.2.trans_eq (by dsimp only [U,L,s]; rw [div_div])
  have hδ0 : 0≤TSw_delta x := (Real.rpow_pos_of_pos hL _).le
  have hect := switched_interval_budget hL1 hL3 hW hδ0 hδ hv0 hU hv' hB hc₃ hE (R:=C₃)
  have htail := mul_le_mul_of_nonneg_left h39 hC₃.le
  have ht' : T≤B*v*(c₃*W/L)+K₃*r := by
    change T≤B*v*((W+2*x*TSw_delta x)*(c₃/L)+(x:ℝ)/L^2*E)+(2*x*TSw_delta x+3)+C₃*x*L^(-(39:ℝ)) at ht
    apply ht.trans
    apply le_trans _ hect
    linarith only [htail]
  have hle₁ : c₃*W/L≤(1+s)*c₃*W/L := by
    apply div_le_div_of_nonneg_right _ hL.le
    nlinarith only [mul_nonneg (mul_nonneg hs.le hc₃) hW]
  have hmain := core_triple_bound s b c₃ κ L W V v (B*v*(c₃*W/L)) (c₃*W/L)
    hs1 hs2 hspos hb.le hc₃ hL hW hV0 hv0 hle₁ le_rfl hv.1 hv.2
  have ht'' : T≤D*W*V/L+K₃*r := ht'.trans (add_le_add (hmain.trans_eq (by dsimp only [D]; ring)) le_rfl)
  have hsq : (((I∩largeSquares x (Taske724d7d203de1af512de02c5_z x-1)).card):ℝ)≤r :=
    ((Nat.cast_le (α:=ℝ)).mpr (card_le_card inter_subset_right)).trans hQ
  have hw := chen_weight_on x (by omega) I
  have hwr : 2*P≤2*G+M+T+2*r := by
    have hn : 2*P≤2*G+M+T+2*(((I∩largeSquares x (Taske724d7d203de1af512de02c5_z x-1)).card):ℝ) := by
      dsimp only [P,G,M,T]; exact_mod_cast hw
    linarith only [hn,hsq]
  have hh := interval_core_balance hs1 hs' hκ hL hW hv.1 hbr hp hm ht'' hwr
  apply hh.trans_eq
  dsimp only [r]; ring

theorem chen_primes_in_interval : ∃ c K : ℝ, 0<c ∧ 0<K ∧ ∀ᶠ x : ℕ in atTop,
    ∀ l u : ℕ, x/2+5≤l → l≤u → u+2≤x → K*x≤((u:ℝ)-l)*Real.log x →
    c*((u:ℝ)-l) ≤ ((Ioc l u∩roughChenPrimes x).card:ℝ)*(Real.log x)^2 := by
  classical
  obtain ⟨c,D,hc,hD,h⟩ := chen_interval_core_count
  have hzinf : Tendsto Taske724d7d203de1af512de02c5_z atTop atTop :=
    tendsto_nat_ceil_atTop.comp ((tendsto_rpow_atTop (by norm_num : 0<(1/8:ℝ))).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  refine ⟨c/2,2*D/c,by positivity,by positivity,?_⟩
  filter_upwards [h,hzinf.eventually_ge_atTop 4,eventually_ge_atTop (20:ℕ)] with x hx hz hx20
  intro l u hfloor hlu hux hsize
  let L := Real.log (x:ℝ)
  let W := (u:ℝ)-l
  have hL : 0<L := Real.log_pos (by exact_mod_cast (show 1<x by omega))
  have hmass := hx (l+2) (u+2) (by omega) (by omega) hux
  have he : ((u+2:ℕ):ℝ)-((l+2:ℕ):ℝ)=W := by dsimp only [W]; push_cast; ring
  rw [he] at hmass
  have hcnt : ((Ioc (l+2) (u+2))∩coreGood x).card≤(Ioc l u∩roughChenPrimes x).card := by
    apply card_le_card_of_injOn (fun n => n-2)
    · intro n hn
      obtain ⟨hi,hg⟩ := mem_inter.mp hn
      obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hi
      change n-2 ∈ (Ioc l u∩roughChenPrimes x)
      exact mem_inter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,coreGood_to_prime hz hx20 hg⟩
    · intro a ha b hb he
      have h₁ := (mem_Ioc.mp (mem_inter.mp ha).1).1
      have h₂ := (mem_Ioc.mp (mem_inter.mp hb).1).1
      change a-2=b-2 at he
      omega
  let G : ℝ := (Ioc l u∩roughChenPrimes x).card
  have hG : c*W/L^2≤G+D*x/L^3 := hmass.trans (add_le_add ((Nat.cast_le (α:=ℝ)).mpr hcnt) le_rfl)
  change (2*D/c)*(x:ℝ)≤W*L at hsize
  have hsmall : D*x/L^3≤(c/2)*W/L^2 := by
    have ht := mul_le_mul_of_nonneg_left hsize hc.le
    rw [show c*(2*D/c*(x:ℝ))=2*D*x by field_simp [hc.ne']] at ht
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg L)]
  change c/2*W≤G*L^2
  apply (div_le_iff₀ (sq_pos_of_pos hL)).mp
  simp only [div_eq_mul_inv] at hG hsmall ⊢
  linarith only [hG,hsmall]

private theorem interval_rows (x A H : ℕ) (Q : Finset ℕ) (hQ : Q⊆roughChenPrimes x) (hq : ∀ q∈Q,q≤A) :
    (∑ q ∈ Q, (Ioc (A-q) (A+H-q)∩roughChenPrimes x).card) ≤
      ∑ n ∈ Icc A (A+H), (dyadicChenPairs x n).card := by
  classical
  let P := roughChenPrimes x
  let I := Icc A (A+H)
  let S := (Q×ˢP).filter fun t => t.1+t.2∈I
  have hm : S.card = ∑ n∈I,(S.filter fun t => t.1+t.2=n).card :=
    card_eq_sum_card_fiberwise (fun t ht => (mem_filter.mp ht).2)
  have h₁ (q : ℕ) (h : q∈Q) :
      (Ioc (A-q) (A+H-q)∩P).card ≤ (S.filter fun t => t.1=q).card := by
    apply card_le_card_of_injOn (fun p => (q,p))
    · intro p hp
      obtain ⟨hi,hp'⟩ := mem_inter.mp hp
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
      have := hq q h
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h,hp'⟩,mem_Icc.mpr ⟨by dsimp; omega,by dsimp; omega⟩⟩,rfl⟩
    · exact fun _ _ _ _ he => Prod.mk.inj he |>.2
  have h₂ : Set.MapsTo Prod.fst (S:Set (ℕ×ℕ)) Q := fun t ht => (mem_product.mp (mem_filter.mp ht).1).1
  apply (sum_le_sum h₁).trans
  rw [←card_eq_sum_card_fiberwise h₂,hm]
  apply sum_le_sum
  intro n _
  apply card_le_card
  intro t ht
  obtain ⟨ht,hn⟩ := mem_filter.mp ht
  obtain ⟨h₃,h₄⟩ := mem_product.mp (mem_filter.mp ht).1
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hQ h₃,h₄⟩,hn⟩

private theorem interval_pair_mass : ∃ c K : ℝ, 0<c ∧ 0<K ∧ ∀ᶠ b : ℕ in atTop,
    ∀ A H : ℕ, 4*b≤A → A≤4*b+3 → H≤b/2 → 3*b≤H^2 → K*(3*b)≤(H:ℝ)*Real.log ((3*b:ℕ):ℝ) →
      c*((3*b:ℕ):ℝ)*H ≤ ∑ n ∈ Icc A (A+H), ((dyadicChenPairs (3*b) n).card:ℝ)*(Real.log ((3*b:ℕ):ℝ))^4 := by
  classical
  obtain ⟨c,K,hc,hK,hp⟩ := chen_primes_in_interval
  obtain ⟨T,hT⟩ := eventually_atTop.mp hp
  have hl := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (24*K)
  obtain ⟨T',hT'⟩ := eventually_atTop.mp hl
  refine ⟨c^2/24,K,by positivity,hK,?_⟩
  filter_upwards [eventually_ge_atTop (max 32 (max T T'))] with b hb
  intro A H hA hA' hH hH' hsize
  let x := 3*b
  let L := Real.log (x:ℝ)
  let Q := Ioc (2*b) (2*b+b/4)∩roughChenPrimes x
  let I := Icc A (A+H)
  let F (n : ℕ) := ((dyadicChenPairs x n).card:ℝ)*L^4
  have hp := hT x (by dsimp only [x]; omega)
  have hLk : 24*K≤L := hT' x (by dsimp only [x]; omega)
  have hbp : (0:ℝ)<b := by exact_mod_cast (show 0<b by omega)
  have hxp : (0:ℝ)<x := by exact_mod_cast (show 0<x by dsimp only [x]; omega)
  have hHp : (0:ℝ)<H := by
    have h : 0<H := by
      by_contra! h
      have he : H=0 := by omega
      rw [he] at hH'; norm_num at hH'; omega
    exact_mod_cast h
  have hL : 0<L := (show 0<24*K by positivity).trans_le hLk
  have hsz : K*(x:ℝ)≤(H:ℝ)*L := by simpa only [x,L,Nat.cast_mul,Nat.cast_ofNat] using hsize
  have hxq : x≤24*(b/4) := by dsimp only [x]; omega
  have hqr : (x:ℝ)≤24*((b/4:ℕ):ℝ) := by exact_mod_cast hxq
  have hqK : K*(x:ℝ)≤((b/4:ℕ):ℝ)*L := calc
    _ ≤ K*(24*((b/4:ℕ):ℝ)) := mul_le_mul_of_nonneg_left hqr hK.le
    _ = ((b/4:ℕ):ℝ)*(24*K) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hLk (Nat.cast_nonneg _)
  have hQ := hp (2*b) (2*b+b/4) (by dsimp only [x]; omega) (by omega) (by dsimp only [x]; omega)
  have heq : ((2*b+b/4:ℕ):ℝ)-((2*b:ℕ):ℝ)=((b/4:ℕ):ℝ) := by push_cast; ring
  rw [heq] at hQ
  have hQmass : c*(x:ℝ)/24≤(Q.card:ℝ)*L^2 := by
    have h := hQ hqK
    change c*((b/4:ℕ):ℝ)≤(Q.card:ℝ)*L^2 at h
    linarith only [h,mul_le_mul_of_nonneg_left hqr hc.le]
  have hq (q : ℕ) (h : q∈Q) := mem_Ioc.mp (mem_inter.mp h).1
  have hrow (q : ℕ) (h : q∈Q) :
      c*(H:ℝ)≤((Ioc (A-q) (A+H-q)∩roughChenPrimes x).card:ℝ)*L^2 := by
    obtain ⟨hlo,hhi⟩ := hq q h
    have he : ((A+H-q:ℕ):ℝ)-((A-q:ℕ):ℝ)=(H:ℝ) := by
      rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_add]; ring
    have hh := hp (A-q) (A+H-q) (by dsimp only [x]; omega) (by omega) (by dsimp only [x]; omega)
    rw [he] at hh
    exact hh hsz
  have ht := sum_le_sum (s:=Q) (fun q h => hrow q h)
  rw [sum_const,nsmul_eq_mul,←sum_mul] at ht
  have hr := interval_rows x A H Q inter_subset_right (fun q h => by obtain ⟨h₁,h₂⟩ := hq q h; omega)
  have hr' : (∑ q ∈ Q, ((Ioc (A-q) (A+H-q)∩roughChenPrimes x).card:ℝ))≤
      ∑ n ∈ I, ((dyadicChenPairs x n).card:ℝ) := by exact_mod_cast hr
  have htotal : c^2*(x:ℝ)*H/24≤∑ n ∈ I,F n := calc
    _ = (c*(x:ℝ)/24)*(c*(H:ℝ)) := by ring
    _ ≤ (Q.card:ℝ)*L^2*(c*(H:ℝ)) := mul_le_mul_of_nonneg_right hQmass (by positivity)
    _ = ((Q.card:ℝ)*(c*(H:ℝ)))*L^2 := by ring
    _ ≤ ((∑ n ∈ I,((dyadicChenPairs x n).card:ℝ))*L^2)*L^2 := by
      exact mul_le_mul_of_nonneg_right (ht.trans (mul_le_mul_of_nonneg_right hr' (sq_nonneg _))) (sq_nonneg _)
    _ = _ := by dsimp only [F]; rw [←sum_mul]; ring
  exact (by ring : (c^2/24)*(x:ℝ)*H=c^2*(x:ℝ)*H/24).le.trans htotal

private theorem interval_pairs_positive : ∃ a K : ℝ, 0<a ∧ 0<K ∧ ∀ᶠ b : ℕ in atTop,
    ∀ A H : ℕ, 4*b≤A → A≤4*b+3 → H≤b/2 → 3*b≤H^2 → K*(3*b)≤(H:ℝ)*Real.log ((3*b:ℕ):ℝ) →
      a*H≤(((Icc A (A+H)).filter (fun n => (dyadicChenPairs (3*b) n).Nonempty)).card:ℝ) := by
  classical
  obtain ⟨c,K,hc,hK,hm⟩ := interval_pair_mass
  obtain ⟨D,hD,he⟩ := chen_pair_short_second_moment
  obtain ⟨T,hT⟩ := eventually_atTop.mp he
  refine ⟨c^2/D,K,by positivity,hK,?_⟩
  filter_upwards [hm,eventually_ge_atTop (max 32 T)] with b hm hb
  intro A H hA hA' hH hH' hsize
  let x := 3*b
  let I := Icc A (A+H)
  let F (n : ℕ) := ((dyadicChenPairs x n).card:ℝ)*(Real.log (x:ℝ))^4
  let G := I.filter fun n => (dyadicChenPairs x n).Nonempty
  have hE := hT x (by dsimp only [x]; omega)
  have hxp : (0:ℝ)<x := by exact_mod_cast (show 0<x by dsimp only [x]; omega)
  have hHp : (0:ℝ)<H := by exact_mod_cast (show 0<H by
    by_contra! hz
    have h₀ : H=0 := by omega
    rw [h₀] at hH'; norm_num at hH'; omega)
  have htotal : c*(x:ℝ)*H≤∑ n∈I,F n := hm A H hA hA' hH hH' hsize
  have he : ∑ n ∈ G,F n=∑ n ∈ I,F n := by
    apply sum_subset (filter_subset _ _)
    intro n hn hnot
    have hh : ¬ (dyadicChenPairs x n).Nonempty := fun h => hnot (mem_filter.mpr ⟨hn,h⟩)
    simp only [F,not_nonempty_iff_eq_empty.mp hh,card_empty,Nat.cast_zero,zero_mul]
  rw [←he] at htotal
  have he' := hE A H (by dsimp only [x]; omega) (by dsimp only [x]; omega) hH' (by dsimp only [x]; omega)
  have hsub := (sum_le_sum_of_subset_of_nonneg (s:=G) (t:=I) (filter_subset _ _)
    (fun n _ _ => sq_nonneg (F n))).trans he'
  have hcs := (sq_sum_le_card_mul_sum_sq (s:=G) (f:=F)).trans (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _))
  have hsq := (pow_le_pow_left₀ (by positivity : 0≤c*(x:ℝ)*H) htotal 2).trans hcs
  change c^2/D*(H:ℝ)≤(G.card:ℝ)
  apply le_of_mul_le_mul_right (a:=D*H*(x:ℝ)^2) _ (by positivity)
  calc _ = (c*(x:ℝ)*H)^2 := by field_simp [hD.ne'] <;> ring
       _ ≤ _ := hsq

theorem chen_positive_in_logarithmic_windows : ∃ c K : ℝ, 0<c ∧ 0<K ∧ ∀ᶠ X : ℕ in atTop,
    ∀ H : ℕ, X≤H^2 → H≤X → K*X≤(H:ℝ)*Real.log X →
    c*H≤(((Icc X (X+H)).filter (fun n => Nat.mod n 6=4 ∧ ∃ p q : ℕ, chen p ∧ chen q ∧ p+q=n)).card:ℝ) := by
  classical
  obtain ⟨a,K,ha,hK,h⟩ := interval_pairs_positive
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  refine ⟨a/12,24*K,by positivity,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (4*(T+32))] with X hX
  intro H hH hHX hlarge
  let b := X/4
  let x := 3*b
  let h := min H (b/2)
  have hb : T+32≤b := by dsimp only [b]; omega
  have hXl : 4*b≤X := by dsimp only [b]; omega
  have hXu : X≤4*b+3 := by dsimp only [b]; omega
  have hxX : x≤X := by dsimp only [x]; omega
  have hXx : X≤2*x := by dsimp only [x]; omega
  have hx2 : 2≤x := by dsimp only [x]; omega
  have hh : H≤12*h := by dsimp only [h]; omega
  have hh' : x≤h^2 := by
    by_cases he : H≤b/2
    · dsimp only [h]; rw [min_eq_left he]; exact hxX.trans hH
    · dsimp only [h]; rw [min_eq_right (by omega : b/2≤H)]
      have ht : 8≤b/2 := by omega
      have hb' : b≤2*(b/2)+1 := by omega
      dsimp only [x]
      nlinarith only [Nat.mul_le_mul_right (b/2) ht,hb',ht]
  have hl : Real.log (X:ℝ)≤2*Real.log (x:ℝ) := by
    have h' := Real.log_le_log (by exact_mod_cast (show 0<X by omega) : (0:ℝ)<X)
      (show (X:ℝ)≤2*(x:ℝ) by exact_mod_cast hXx)
    rw [Real.log_mul (by norm_num) (by exact_mod_cast (show x≠0 by omega))] at h'
    linarith only [h',Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ)≤x by exact_mod_cast hx2)]
  have hsz : K*(x:ℝ)≤(h:ℝ)*Real.log (x:ℝ) := by
    have hbound := mul_le_mul (show (H:ℝ)≤12*(h:ℝ) by exact_mod_cast hh) hl
      (Real.log_natCast_nonneg X) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left (show (x:ℝ)≤X by exact_mod_cast hxX) hK.le,hlarge,hbound]
  have h' := hT b (by omega) X h hXl hXu (min_le_right _ _) hh' (by
    simpa only [x,Nat.cast_mul,Nat.cast_ofNat] using hsz)
  let S := (Icc X (X+h)).filter fun n => (dyadicChenPairs x n).Nonempty
  let G := (Icc X (X+H)).filter fun n => Nat.mod n 6=4 ∧ ∃ p q : ℕ, chen p ∧ chen q ∧ p+q=n
  have hs : S⊆G := by
    intro n hn
    obtain ⟨hi,hr⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨(Icc_subset_Icc_right (Nat.add_le_add_left (min_le_left _ _) X)) hi,chen_pair_sound (card_pos.mpr hr)⟩
  change a*(h:ℝ)≤(S.card:ℝ) at h'
  change a/12*H≤(G.card:ℝ)
  have hcount := h'.trans ((Nat.cast_le (α:=ℝ)).mpr (card_le_card hs))
  linarith only [hcount,mul_le_mul_of_nonneg_left (show (H:ℝ)≤12*(h:ℝ) by exact_mod_cast hh) ha.le]

-- The endpoint cost is one member of the congruence class, uniformly in X.
theorem chen_logarithmic_window_exceptions : ∃ η K : ℝ, 0<η ∧ 0<K ∧ ∀ᶠ X : ℕ in atTop,
    ∀ H : ℕ, X≤H^2 → H≤X → K*X≤(H:ℝ)*Real.log X →
      ((exceptions X H).card:ℝ)≤(1/6-η)*(H:ℝ) := by
  classical
  obtain ⟨c,K,hc,hK,h⟩ := chen_positive_in_logarithmic_windows
  obtain ⟨t,ht⟩ := exists_nat_ge (2/c)
  refine ⟨c/2,K,by positivity,hK,?_⟩
  filter_upwards [h,eventually_ge_atTop (t^2)] with X hx htX
  intro H hH hHX hsize
  let P (n : ℕ) := ∃ p q : ℕ, chen p ∧ chen q ∧ p+q=n
  let E := (Icc X (X+H)).filter fun n => Nat.mod n 6=4
  let G := E.filter P
  have hsplit : G.card+(exceptions X H).card=E.card := by
    simpa only [G,E,exceptions,filter_filter] using card_filter_add_card_filter_not (s:=E) P
  have hcap : E.card≤(range (H/6+1)).card := by
    apply card_le_card_of_injOn (fun n => (n-X)/6)
    · intro n hn
      have hi := mem_Icc.mp (mem_filter.mp hn).1
      exact mem_range.mpr (by change (n-X)/6<H/6+1; omega)
    · intro a ha b hb he
      obtain ⟨hai,ha4⟩ := mem_filter.mp ha
      obtain ⟨hbi,hb4⟩ := mem_filter.mp hb
      have haX := (mem_Icc.mp hai).1
      have hbX := (mem_Icc.mp hbi).1
      change Nat.mod a 6=4 at ha4
      change Nat.mod b 6=4 at hb4
      simp only [natMod_library] at ha4 hb4
      change (a-X)/6=(b-X)/6 at he
      omega
  rw [card_range] at hcap
  have hcard : 6*(E.card:ℝ)≤(H:ℝ)+6 := by exact_mod_cast (show 6*E.card≤H+6 by omega)
  have hg := hx H hH hHX hsize
  have hmass : c*H≤(G.card:ℝ) := by simpa only [G,E,filter_filter,P] using hg
  have hsplit' : (G.card:ℝ)+(exceptions X H).card=E.card := by exact_mod_cast hsplit
  have htH : t≤H := (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp (htX.trans hH)
  have herr : 2≤(H:ℝ)*c := (div_le_iff₀ hc).mp (ht.trans (by exact_mod_cast htH))
  linarith only [hcard,hmass,hsplit',herr]

-- For p ≥ 5 each individual summand excludes two residues. Normalize the
-- density at a fixed target by the product of the two single-summand densities.
private noncomputable def pairLocalIncrement (n p : ℕ) : ℝ :=
  ((4-((forbidden n p).card:ℝ))*(p:ℝ)-4)/((p:ℝ)-2)^2

private theorem pair_local_ratio (n p : ℕ) (hp : 5≤p) :
    1+pairLocalIncrement n p = ((allowed n p).card:ℝ)*p/((p:ℝ)-2)^2 := by
  have h : (5:ℝ)≤p := by exact_mod_cast hp
  have hc : (forbidden n p).card+(allowed n p).card=p := by
    simpa [forbidden] using (card_sdiff_add_card_eq_card (s:=allowed n p) (t:=range p) sdiff_subset)
  have hcr : ((forbidden n p).card:ℝ)+((allowed n p).card:ℝ)=p := by exact_mod_cast hc
  unfold pairLocalIncrement
  field_simp [(by linarith : (p:ℝ)-2≠0)]
  linear_combination -(p:ℝ)*hcr

private theorem pair_model_floor (n : ℕ) (P : Finset ℕ) (hp : ∀ p∈P,5≤p) :
    (3/32:ℝ)≤∏ p∈P, (1+pairLocalIncrement n p) := by
  refine (correction_floor P hp).trans (prod_le_prod₀ ?_ ?_)
  · intro p h
    have hp' : (5:ℝ)≤p := by exact_mod_cast hp p h
    unfold correction
    exact div_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity)
  · intro p h
    have hp' : (5:ℝ)≤p := by exact_mod_cast hp p h
    have hp₀ : (0:ℝ)<p := by positivity
    have h₂ : 0<(p:ℝ)-2 := by linarith
    have h₁ : 0<(p:ℝ)-1 := by linarith
    have hs : (p:ℝ)*((p:ℝ)-2)≤((p:ℝ)-1)^2 := by nlinarith
    have hs' := pow_le_pow_left₀ (mul_nonneg hp₀.le h₂.le) hs 2
    have hfour : (p:ℝ)-4≤((allowed n p).card:ℝ) := by
      have hf := four_classes n p
      have h4 : 4≤p := by have := hp p h; omega
      exact_mod_cast hf
    rw [pair_local_ratio n p (hp p h)]
    calc correction p ≤ ((p:ℝ)-4)*p/((p:ℝ)-2)^2 := by
           unfold correction
           rw [div_le_div_iff₀ (pow_pos h₁ _) (sq_pos_of_pos h₂)]
           nlinarith only [mul_le_mul_of_nonneg_left hs' (show 0≤((p:ℝ)-4)*p from mul_nonneg (by linarith) hp₀.le)]
         _ ≤ _ := by gcongr

private theorem pair_local_bounds (n p : ℕ) (h5 : 5≤p) (hp : p.Prime) :
    Real.sqrt p*|pairLocalIncrement n p|≤32 ∧
    (¬p∣2*n*(n+2)*(n+4) → Real.sqrt p*|pairLocalIncrement n p|≤16*(p:ℝ)^(-(3/2:ℝ))) := by
  have h : (5:ℝ)≤p := by exact_mod_cast h5
  have hp₀ : (0:ℝ)<p := by exact_mod_cast hp.pos
  have h₂ : 0<(p:ℝ)-2 := by linarith
  have hsq : (p:ℝ)^2≤4*((p:ℝ)-2)^2 := by
    have ht := pow_le_pow_left₀ hp₀.le (show (p:ℝ)≤2*((p:ℝ)-2) by linarith) 2
    linarith only [ht]
  have hf : ((forbidden n p).card:ℝ)≤4 := by exact_mod_cast forbidden_four n p
  have hnum : |(4-((forbidden n p).card:ℝ))*(p:ℝ)-4|≤8*p := by
    apply abs_le.mpr
    constructor
    · linarith only [mul_nonneg (sub_nonneg.mpr hf) hp₀.le,h]
    · linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (forbidden n p).card) hp₀.le,h]
  constructor
  · have hs := Real.sqrt_le_self_iff.mpr (Or.inr (show (1:ℝ)≤p by linarith))
    rw [pairLocalIncrement,abs_div,abs_of_nonneg (sq_nonneg ((p:ℝ)-2)),←mul_div_assoc,div_le_iff₀ (sq_pos_of_pos h₂)]
    linarith only [hsq,mul_le_mul hs hnum (abs_nonneg _) hp₀.le]
  · intro hreg
    rw [pairLocalIncrement,regular_four_roots hp hreg]
    simp only [Nat.cast_ofNat,sub_self,zero_mul,zero_sub,abs_div,abs_neg,abs_of_nonneg (sq_nonneg ((p:ℝ)-2)),abs_of_nonneg (by norm_num : (0:ℝ)≤4)]
    have he : (p:ℝ)^(-(3/2:ℝ))*(p:ℝ)^2=Real.sqrt p := by
      rw [←Real.rpow_two,←Real.rpow_add hp₀,Real.sqrt_eq_rpow]
      norm_num
    apply le_of_mul_le_mul_right (a:=(p:ℝ)^2) _ (sq_pos_of_pos hp₀)
    rw [mul_assoc 16,he]
    rw [←mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos h₂)]
    linarith only [mul_le_mul_of_nonneg_left hsq (show 0≤4*Real.sqrt p by positivity)]

private theorem rankin_product_error (P : Finset ℕ) (u : ℕ→ℝ) (Q : ℕ) :
    Real.sqrt Q * |(∏ p∈P, (1+u p))-
      ∑ S∈P.powerset.filter (fun S => (∏ p∈S,p)≤Q), ∏ p∈S,u p| ≤
      ∏ p∈P, (1+Real.sqrt p*|u p|) := by
  classical
  let A := P.powerset.filter (fun S => (∏ p∈S,p)≤Q)
  let B := P.powerset\A
  have he : (∏ p∈P, (1+u p))-(∑ S∈A,∏ p∈S,u p) = ∑ S∈B,∏ p∈S,u p := by
    rw [prod_one_add,sub_eq_iff_eq_add]
    exact (sum_sdiff (filter_subset _ _)).symm
  rw [he,prod_one_add]
  have hsum := norm_sum_le B (fun S => ∏ p∈S,u p)
  simp only [Real.norm_eq_abs,abs_prod] at hsum
  apply (mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg _)).trans
  rw [mul_sum]
  apply (sum_le_sum (s:=B) (g:=fun S : Finset ℕ => ∏ p∈S,Real.sqrt p*|u p|) ?_).trans
    (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun S _ _ => prod_nonneg fun _ _ => by positivity))
  intro S hS
  have hh := mem_sdiff.mp hS
  have hq : Q≤∏ p∈S,p := by
    by_contra! ho
    exact hh.2 (mem_filter.mpr ⟨hh.1,ho.le⟩)
  rw [prod_mul_distrib,←Real.sqrt_prod S (x:=fun p : ℕ => (p:ℝ)) (fun p _ => Nat.cast_nonneg _),←Nat.cast_prod]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast hq))
    (prod_nonneg fun p _ => abs_nonneg _)

-- Regular primes contribute a summable p^(-3/2) after the square-root weight.
-- At a collision prime charge a factor to the single integer 2*n*(n+2)*(n+4).
private theorem pair_rankin_budget (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ n : ℕ, 0<n → ∀ P : Finset ℕ, (∀ p∈P,5≤p ∧ p.Prime) →
    (∏ p∈P, (1+Real.sqrt p*|pairLocalIncrement n p|)) ≤ C*((2*n*(n+2)*(n+4):ℕ):ℝ)^ε := by
  classical
  obtain ⟨T,hT⟩ := eventually_atTop.mp (((tendsto_rpow_atTop hε).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (33:ℝ))
  let t (p : ℕ) := (p:ℝ)^(-(3/2:ℝ))
  let D := Real.exp (16*∑' p : ℕ,t p)
  refine ⟨D*33^T,by dsimp only [D]; positivity,?_⟩
  intro n hn P hP
  let N := 2*n*(n+2)*(n+4)
  have hN : 0<N := by dsimp only [N]; positivity
  let a (p : ℕ) := if p<T then (33:ℝ) else 1
  let b (p : ℕ) := if p∣N then (p:ℝ)^ε else 1
  have ht (p : ℕ) : 0≤t p := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have he (p : ℕ) : 1≤Real.exp (16*t p) := Real.one_le_exp (by positivity)
  have hpt (p : ℕ) (hp : p∈P) :
      1+Real.sqrt p*|pairLocalIncrement n p| ≤ Real.exp (16*t p)*a p*b p := by
    obtain ⟨h5,hpr⟩ := hP p hp
    obtain ⟨hu,hr⟩ := pair_local_bounds n p h5 hpr
    have hpow : (1:ℝ)≤(p:ℝ)^ε := Real.one_le_rpow (by exact_mod_cast (show 1≤p by omega)) hε.le
    have ha : 1≤a p := by dsimp only [a]; split <;> norm_num
    by_cases hc : p∣N
    · change _≤Real.exp _ * a p * (if p∣N then (p:ℝ)^ε else 1)
      rw [if_pos hc]
      apply (show 1+Real.sqrt p*|pairLocalIncrement n p|≤33 by linarith only [hu]).trans
      by_cases hsmall : p<T
      · rw [show a p=33 by simp [a,hsmall]]
        calc (33:ℝ) ≤ Real.exp (16*t p)*33 := by linarith only [he p]
             _ ≤ _ := le_mul_of_one_le_right (by positivity) hpow
      · exact (hT p (by omega)).trans (le_mul_of_one_le_left (zero_le_one.trans hpow)
          (one_le_mul_of_one_le_of_one_le (he p) ha))
    · rw [show b p=1 by simp [b,hc],mul_one]
      have h := hr hc
      exact (show 1+Real.sqrt p*|pairLocalIncrement n p|≤Real.exp (16*t p) by
        linarith only [h,Real.add_one_le_exp (16*t p)]).trans (le_mul_of_one_le_right (Real.exp_pos _).le ha)
  have hsum := (Real.summable_nat_rpow.mpr (by norm_num : -(3/2:ℝ) < -1)).sum_le_tsum P (fun p _ => ht p)
  have heprod : (∏ p∈P, Real.exp (16*t p))≤D := by
    rw [←Real.exp_sum,←mul_sum]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum (by norm_num))
  have haprod : (∏ p∈P, a p)≤(33:ℝ)^T := by
    change (∏ p∈P, if p<T then (33:ℝ) else 1)≤_
    rw [←prod_filter,prod_const]
    apply pow_le_pow_right₀ (by norm_num)
    simpa only [card_range] using card_le_card (show P.filter (fun p => p<T)⊆range T from fun p hp => mem_range.mpr (mem_filter.mp hp).2)
  let S := P.filter fun p => p∣N
  have hsub : S⊆N.primeFactors := fun p hp => Nat.mem_primeFactors.mpr ⟨(hP p (mem_filter.mp hp).1).2,(mem_filter.mp hp).2,hN.ne'⟩
  have hd := (Finset.prod_dvd_prod_of_subset S N.primeFactors id hsub).trans N.prod_primeFactors_dvd
  have hbprod : (∏ p∈P,b p)≤(N:ℝ)^ε := by
    change (∏ p∈P, if p∣N then (p:ℝ)^ε else 1)≤_
    rw [←prod_filter]
    change (∏ p∈S, (p:ℝ)^ε)≤_
    rw [Real.finsetProd_rpow S (fun p : ℕ => (p:ℝ)) (fun p _ => Nat.cast_nonneg _) ε,←Nat.cast_prod]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.le_of_dvd hN hd) hε.le
  have hh := prod_le_prod₀ (s:=P) (fun (p : ℕ) _ => show 0≤1+Real.sqrt p*|pairLocalIncrement n p| by positivity) hpt
  rw [prod_mul_distrib,prod_mul_distrib] at hh
  exact hh.trans (mul_le_mul (mul_le_mul heprod haprod
    (prod_nonneg fun p _ => by dsimp only [a]; split <;> norm_num) (Real.exp_pos _).le) hbprod
    (prod_nonneg fun p _ => by dsimp only [b]; split <;> positivity) (by dsimp only [D]; positivity))

theorem chen_truncated_pair_density (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ n Q : ℕ, 0<n → ∀ P : Finset ℕ, (∀ p∈P,5≤p ∧ p.Prime) →
    (3/32:ℝ)*Real.sqrt Q ≤ Real.sqrt Q*
      (∑ S∈P.powerset.filter (fun S => (∏ p∈S,p)≤Q), ∏ p∈S,pairLocalIncrement n p)
      + C*((2*n*(n+2)*(n+4):ℕ):ℝ)^ε := by
  obtain ⟨C,hC,h⟩ := pair_rankin_budget ε hε
  refine ⟨C,hC,?_⟩
  intro n Q hn P hP
  have ht := (rankin_product_error P (pairLocalIncrement n) Q).trans (h n hn P hP)
  have hf := mul_le_mul_of_nonneg_left (pair_model_floor n P (fun p hp => (hP p hp).1)) (Real.sqrt_nonneg (Q:ℝ))
  have he := mul_le_mul_of_nonneg_left (le_abs_self ((∏ p∈P, (1+pairLocalIncrement n p))-
    (∑ S∈P.powerset.filter (fun S => (∏ p∈S,p)≤Q), ∏ p∈S,pairLocalIncrement n p))) (Real.sqrt_nonneg (Q:ℝ))
  linarith only [ht,hf,he]

-- The modulus cutoff can be an arbitrarily small fixed power of the target.
theorem chen_pair_density_power_cutoff (σ : ℝ) (hσ : 0<σ) :
    ∀ᶠ n : ℕ in atTop, ∀ Q : ℕ, (n:ℝ)^σ≤Q → ∀ P : Finset ℕ, (∀ p∈P,5≤p ∧ p.Prime) →
      (3/64:ℝ)≤∑ S∈P.powerset.filter (fun S => (∏ p∈S,p)≤Q), ∏ p∈S,pairLocalIncrement n p := by
  obtain ⟨C,hC,h⟩ := chen_truncated_pair_density (σ/16) (by positivity)
  have hg := ((tendsto_rpow_atTop (show 0<σ/4 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (64*C)
  filter_upwards [hg,eventually_ge_atTop (8:ℕ)] with n hn h8
  intro Q hQ P hP
  have hn₀ : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  let v := (n:ℝ)^(σ/4)
  have hv : 0<v := Real.rpow_pos_of_pos hn₀ _
  change 64*C≤v at hn
  have hbound : 2*n*(n+2)*(n+4)≤n^4 := calc
    _ ≤ 2*n*(2*n)*(2*n) := by gcongr <;> omega
    _ = 8*n^3 := by ring
    _ ≤ n*n^3 := Nat.mul_le_mul_right _ h8
    _ = _ := by ring
  have herr : ((2*n*(n+2)*(n+4):ℕ):ℝ)^(σ/16)≤v := calc
    _ ≤ ((n:ℝ)^4)^(σ/16) := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hbound) (by positivity)
    _ = v := by rw [←Real.rpow_natCast_mul hn₀.le]; dsimp only [v]; congr 1; push_cast; ring
  have hsq : v^2≤Real.sqrt Q := calc
    v^2 = Real.sqrt ((n:ℝ)^σ) := by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul hn₀.le]
      dsimp only [v]
      rw [←Real.rpow_mul_natCast hn₀.le]
      congr 1; push_cast; ring
    _ ≤ _ := Real.sqrt_le_sqrt hQ
  have hsqrt : 0<Real.sqrt Q := (sq_pos_of_pos hv).trans_le hsq
  have hsmall : C*((2*n*(n+2)*(n+4):ℕ):ℝ)^(σ/16)≤(3/64)*Real.sqrt Q := by
    have hx := mul_le_mul_of_nonneg_right hn hv.le
    linarith only [mul_le_mul_of_nonneg_left herr hC.le,hx,hsq,sq_nonneg v]
  apply le_of_mul_le_mul_left (a:=Real.sqrt Q) _ hsqrt
  linarith only [h n Q (by omega) P hP,hsmall]

private noncomputable def localSiftMask (p : ℕ) [NeZero p] (a : ZMod p) : ℂ :=
  if a=0 ∨ a= -2 then 0 else 1

private theorem local_sift_pairs {p : ℕ} [NeZero p] (n : ℕ) :
    targetConvolution (localSiftMask p) (localSiftMask p) (n:ZMod p) = ((allowed n p).card:ℂ) := by
  classical
  let T := univ.filter fun a : ZMod p => a≠0 ∧ a≠ -2 ∧ a≠(n:ZMod p) ∧ a≠(n:ZMod p)+2
  have hT (a : ZMod p) : a∈T ↔ a≠0 ∧ a≠ -2 ∧ a≠(n:ZMod p) ∧ a≠(n:ZMod p)+2 := by simp [T]
  have he (a : ZMod p) : (n:ZMod p)-a= -2 ↔ a=(n:ZMod p)+2 := by
    constructor <;> intro h <;> linear_combination -h
  have ht (a : ZMod p) : localSiftMask p a*localSiftMask p ((n:ZMod p)-a) = if a∈T then 1 else 0 := by
    simp only [localSiftMask,hT,sub_eq_zero,he,eq_comm (a:=(n:ZMod p)) (b:=a)]
    split_ifs <;> norm_num <;> tauto
  have hmap : T.image ZMod.val=allowed n p := by
    ext r
    constructor
    · rintro hr
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hr
      obtain ⟨h0,h2,hn,hn2⟩ := (hT a).mp ha
      apply Finset.mem_sdiff.mpr
      refine ⟨mem_range.mpr a.val_lt,?_⟩
      simp only [natMod_library,mem_insert,mem_singleton,not_or]
      refine ⟨fun h => h0 (ZMod.val_injective p (by simpa using h)),
        fun h => h2 (ZMod.val_injective p h),fun h => hn (ZMod.val_injective p (by simpa only [ZMod.val_natCast] using h)),
        fun h => hn2 (ZMod.val_injective p (by simpa only [←Nat.cast_ofNat (R:=ZMod p) (n:=2),←Nat.cast_add,ZMod.val_natCast] using h))⟩
    · intro hr
      obtain ⟨hlo,hnot⟩ := mem_sdiff.mp hr
      have heq := ZMod.val_natCast_of_lt (mem_range.mp hlo)
      refine mem_image.mpr ⟨(r:ZMod p),(hT _).mpr ?_,heq⟩
      simp only [natMod_library,mem_insert,mem_singleton,not_or] at hnot
      obtain ⟨h0,h2,hn,hn2⟩ := hnot
      refine ⟨fun h => h0 (by simpa only [heq,ZMod.val_zero] using congrArg ZMod.val h),
        fun h => h2 (by simpa only [heq] using congrArg ZMod.val h),
        fun h => hn (by simpa only [heq,ZMod.val_natCast] using congrArg ZMod.val h),
        fun h => hn2 (by simpa only [←Nat.cast_ofNat (R:=ZMod p) (n:=2),←Nat.cast_add,heq,ZMod.val_natCast] using congrArg ZMod.val h)⟩
  have hcard : T.card=(allowed n p).card := by rw [←hmap,card_image_of_injective _ (ZMod.val_injective p)]
  unfold targetConvolution
  simp_rw [ht]
  rw [←sum_filter]
  simpa only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one,hcard]

private theorem local_sift_zero {p : ℕ} [NeZero p] (hp : 5≤p) :
    ZMod.dft (localSiftMask p) 0=(p:ℂ)-2 := by
  classical
  have hne : (0:ZMod p)≠ -2 := by
    intro h
    have he : (2:ZMod p)=0 := by linear_combination h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using he)
    have := Nat.le_of_dvd (by decide : 0<2) hd
    omega
  let B : Finset (ZMod p) := {0,-2}
  have hb : B.card=2 := by simp [B,hne]
  have hc : ((Bᶜ).card:ℂ)=(p:ℂ)-2 := by
    rw [card_compl,hb,ZMod.card,Nat.cast_sub (by omega)]
    norm_num
  rw [ZMod.dft_apply_zero,←hc]
  have ht (a : ZMod p) : localSiftMask p a = if a∈Bᶜ then 1 else 0 := by
    simp only [localSiftMask,B,mem_compl,mem_insert,mem_singleton]
    split_ifs <;> rfl
  simp_rw [ht]
  rw [←sum_filter]
  simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]

theorem chen_local_sift_fourier {p : ℕ} [NeZero p] (n : ℕ) (hp : 5≤p) :
    ((p:ℂ)-2)^2*(pairLocalIncrement n p:ℂ) =
      ∑ k∈(univ.erase (0:ZMod p)), ZMod.stdAddChar (k*(n:ZMod p))*(ZMod.dft (localSiftMask p) k)^2 := by
  classical
  let g := localSiftMask p
  let f (k : ZMod p) := ZMod.stdAddChar (k*(n:ZMod p))*(ZMod.dft g k)^2
  have h := congrFun (ZMod.dft.symm_apply_apply (targetConvolution g g)) (n:ZMod p)
  rw [ZMod.invDFT_apply,local_sift_pairs] at h
  simp only [smul_eq_mul,target_dft,←sq] at h
  have hall : (∑ k,f k)=(p:ℂ)*((allowed n p).card:ℂ) := by
    have h' := congrArg (fun z : ℂ => (p:ℂ)*z) h
    simpa only [mul_inv_cancel_left₀ (NeZero.ne (p:ℂ)),f,g] using h'
  have hz : f 0=((p:ℂ)-2)^2 := by simp [f,g,local_sift_zero hp]
  have hr : 1+(pairLocalIncrement n p:ℂ)=((allowed n p).card:ℂ)*(p:ℂ)/((p:ℂ)-2)^2 := by
    exact_mod_cast pair_local_ratio n p hp
  have hn : (p:ℂ)-2≠0 := sub_ne_zero.mpr (by exact_mod_cast (show p≠2 by omega))
  have ht := (eq_div_iff (pow_ne_zero 2 hn)).mp hr
  have he := sum_erase_add univ f (mem_univ (0:ZMod p))
  rw [hall,hz] at he
  change _ = ∑ k∈univ.erase 0, f k
  linear_combination ht-he

-- The mean over all short translates is taken separately at each frequency.
-- Only the first summand is twisted.
private noncomputable def shortTwist {J : ℕ} [NeZero J] (B : ℕ) (k : ZMod J)
    (f : ZMod J → ℂ) (u : ZMod J) : ℂ :=
  ∑ j∈range B, ZMod.stdAddChar (-(k*(j:ZMod J)))*f (u+(j:ZMod J))

private theorem shortTwist_transform {J : ℕ} [NeZero J] (B : ℕ) (k h : ZMod J) (f : ZMod J→ℂ) :
    ZMod.dft (shortTwist B k f) h =
      (∑ j∈range B, ZMod.stdAddChar ((h-k)*(j:ZMod J)))*ZMod.dft f h := by
  classical
  simp only [ZMod.dft_apply,smul_eq_mul,shortTwist,mul_sum,sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  let g (a : ZMod J) := ZMod.stdAddChar ((h-k)*(j:ZMod J))*(ZMod.stdAddChar (-(a*h))*f a)
  calc (∑ a : ZMod J, _) = ∑ a : ZMod J,g (a+(j:ZMod J)) := by
         apply sum_congr rfl; intro a _
         dsimp only [g]
         rw [←mul_assoc,←mul_assoc,←AddChar.map_add_eq_mul,←AddChar.map_add_eq_mul]
         congr 2; ring
       _ = _ := Equiv.sum_comp (Equiv.addRight (j:ZMod J)) g

private theorem short_mean_band {J K B : ℕ} [NeZero J] (hw : 16*K*B≤J) (hK : K≤J)
    (k : ZMod J) (f : ZMod J→ℂ) :
    (B:ℝ)^2*(∑ r∈range K, ‖ZMod.dft f (k-(r:ZMod J))‖^2) ≤
      4*(J:ℝ)*∑ u, ‖shortTwist B (k-(K:ZMod J)) f u‖^2 := by
  classical
  let g := shortTwist B (k-(K:ZMod J)) f
  have hlocal (r : ℕ) (hr : r∈range K) : (B:ℝ)^2*‖ZMod.dft f (k-(r:ZMod J))‖^2 ≤
      4*‖ZMod.dft g (k-(r:ZMod J))‖^2 := by
    have hr' : r≤K := (mem_range.mp hr).le
    have hlow := windowMask_lower (K:=B) (X:=0) (H:=K) (J:=J) hw (n:=K-r) (mem_Icc.mpr ⟨by omega,by omega⟩)
    have htw : k-(r:ZMod J)-(k-(K:ZMod J))=((K-r:ℕ):ZMod J) := by rw [Nat.cast_sub hr']; abel
    rw [show ZMod.dft g (k-(r:ZMod J))=_ from shortTwist_transform B _ _ f,htw]
    simp only [windowMask,Nat.cast_zero,sub_zero] at hlow
    rw [norm_mul,mul_pow]
    have h := pow_le_pow_left₀ (Nat.cast_nonneg B (α:=ℝ)) hlow 2
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg ‖ZMod.dft f (k-(r:ZMod J))‖)]
  have hi : Set.InjOn (fun r : ℕ => k-(r:ZMod J)) (range K) := by
    intro a ha b hb hab
    have e : (a:ZMod J)=(b:ZMod J) := by simpa using hab
    simpa only [ZMod.val_natCast_of_lt ((mem_range.mp ha).trans_le hK),ZMod.val_natCast_of_lt ((mem_range.mp hb).trans_le hK)] using congrArg ZMod.val e
  have hh : (∑ r∈range K, ‖ZMod.dft g (k-(r:ZMod J))‖^2)≤∑ w, ‖ZMod.dft g w‖^2 := by
    rw [←sum_image (f:=fun w => ‖ZMod.dft g w‖^2) hi]
    exact sum_le_univ_sum_of_nonneg fun w => sq_nonneg _
  rw [cycle_parseval] at hh
  have he := sum_le_sum hlocal
  rw [←mul_sum,←mul_sum] at he
  exact he.trans ((mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤4)).trans_eq (by ring))

private theorem short_convolution_energy {J K X H : ℕ} [NeZero J] (hw : 16*H*K≤J) (hx : X+H<J)
    (f g : ZMod J→ℂ) (L : ℝ) (hL : 0≤L)
    (hband : ∀ k : ZMod J, (∑ r∈range K, ‖ZMod.dft f (k-(r:ZMod J))‖^2)≤L) :
    (∑ n∈Icc X (X+H), ‖targetConvolution f g (n:ZMod J)‖^2)*(K:ℝ)^2 ≤
      4*L*K*∑ j, ‖g j‖^2 := by
  classical
  let v (n : ZMod J) := windowMask K X n * targetConvolution f g n
  let G (k : ZMod J) := ∑ r∈range K, ‖ZMod.dft g (k-(r:ZMod J))‖^2
  have hpt (k : ZMod J) : ‖ZMod.dft v k‖^2≤L*G k := by
    have hu : ‖ZMod.dft v k‖≤∑ r∈range K, ‖ZMod.dft f (k-(r:ZMod J))‖*‖ZMod.dft g (k-(r:ZMod J))‖ := by
      rw [show ZMod.dft v k=_ from windowMask_dft K X _ k]
      exact (norm_sum_le _ _).trans_eq (by simp [target_dft,norm_mul,ZMod.stdAddChar_apply])
    exact (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans ((sum_mul_sq_le_sq_mul_sq (range K) _ _).trans
      (mul_le_mul_of_nonneg_right (hband k) (sum_nonneg fun _ _ => sq_nonneg _)))
  have hG : (∑ k,G k)=(K:ℝ)*((J:ℝ)*∑ k, ‖g k‖^2) := by
    dsimp only [G]; rw [sum_comm]
    have hs (r : ℕ) : (∑ k : ZMod J, ‖ZMod.dft g (k-(r:ZMod J))‖^2)=∑ k, ‖ZMod.dft g k‖^2 :=
      Equiv.sum_comp (Equiv.subRight (r:ZMod J)) (fun k => ‖ZMod.dft g k‖^2)
    simp only [hs,cycle_parseval,sum_const,card_range,nsmul_eq_mul]
  have htot := sum_le_sum (s:=univ) fun k _ => hpt k
  rw [cycle_parseval,←mul_sum,hG] at htot
  have hJ : (0:ℝ)<J := by exact_mod_cast NeZero.pos J
  have hm : (∑ j, ‖v j‖^2)≤L*K*∑ j, ‖g j‖^2 := by
    apply le_of_mul_le_mul_left (a:=(J:ℝ)) _ hJ
    linarith only [htot]
  have hi : Set.InjOn (fun n : ℕ => (n:ZMod J)) (Icc X (X+H)) := by
    intro a ha b hb hab
    simpa only [ZMod.val_natCast_of_lt ((mem_Icc.mp ha).2.trans_lt hx),ZMod.val_natCast_of_lt ((mem_Icc.mp hb).2.trans_lt hx)] using congrArg ZMod.val hab
  have hsub : (∑ n∈Icc X (X+H), ‖v (n:ZMod J)‖^2)≤∑ j, ‖v j‖^2 := by
    rw [←sum_image (f:=fun j => ‖v j‖^2) hi]
    exact sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hloc (n : ℕ) (hn : n∈Icc X (X+H)) :
      ‖targetConvolution f g (n:ZMod J)‖^2*(K:ℝ)^2≤4*‖v (n:ZMod J)‖^2 := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg K (α:=ℝ)) (windowMask_lower (J:=J) hw hn) 2
    dsimp only [v]; rw [norm_mul,mul_pow]
    linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg ‖targetConvolution f g (n:ZMod J)‖)]
  have hh := sum_le_sum hloc
  rw [←sum_mul,←mul_sum] at hh
  linarith only [hh,hm,hsub]

theorem chen_window_from_twisted_means {J K H X : ℕ} [NeZero J] (hH : 0<H)
    (hK : 0<K) (hw : 16*H*K≤J) (hwidth : J≤128*H*K) (hx : X+H<J)
    (f g : ZMod J→ℂ) (T : ℝ)
    (hmean : ∀ k : ZMod J, (∑ u, ‖shortTwist H k f u‖^2)≤T*(H:ℝ)^2) :
    (∑ n∈Icc X (X+H), ‖targetConvolution f g (n:ZMod J)‖^2) ≤
      2048*H*T*∑ u, ‖g u‖^2 := by
  have hp : (0:ℝ)<H := by exact_mod_cast hH
  have hkp : (0:ℝ)<K := by exact_mod_cast hK
  have hT : 0≤T := by
    have hh := (sum_nonneg (s:=univ) (fun u _ => sq_nonneg ‖shortTwist H (0:ZMod J) f u‖)).trans (hmean 0)
    exact nonneg_of_mul_nonneg_left hh (sq_pos_of_pos hp)
  have hKJ : K≤J := (Nat.le_mul_of_pos_left K (show 0<16*H by positivity)).trans hw
  have hband (k : ZMod J) : (∑ r∈range K, ‖ZMod.dft f (k-(r:ZMod J))‖^2) ≤ 4*J*T := by
    apply le_of_mul_le_mul_left (a:=(H:ℝ)^2) _ (sq_pos_of_pos hp)
    have hh := short_mean_band (B:=H) (K:=K) (show 16*K*H≤J by simpa only [mul_assoc,Nat.mul_comm K H] using hw) hKJ k f
    exact hh.trans ((mul_le_mul_of_nonneg_left (hmean _) (by positivity)).trans_eq (by ring))
  let G := ∑ u, ‖g u‖^2
  have hG : 0≤G := sum_nonneg fun _ _ => sq_nonneg _
  have hh := short_convolution_energy hw hx f g _ (by positivity) hband
  have hJ : (J:ℝ)≤128*H*K := by exact_mod_cast hwidth
  apply le_of_mul_le_mul_right (a:=(K:ℝ)^2) _ (sq_pos_of_pos hkp)
  apply hh.trans
  change 4*(4*J*T)*K*G ≤ 2048*H*T*G*(K:ℝ)^2
  linarith only [mul_le_mul_of_nonneg_right hJ (show 0≤16*T*K*G by positivity)]

-- S can discard the neighborhoods of major frequencies. The twisted means are
-- evaluated on the full arithmetic input, only at centers outside D.
theorem chen_minor_window_from_twisted_means {J K H X : ℕ} [NeZero J] (hH : 0<H)
    (hK : 0<K) (hw : 16*H*K≤J) (hwidth : J≤128*H*K) (hx : X+H<J)
    (f g : ZMod J→ℂ) (S D : Finset (ZMod J)) (T : ℝ) (hT : 0≤T)
    (hsep : ∀ k∈S, ∀ r∈range K, k-(K:ZMod J)+(r:ZMod J)∉D)
    (hmean : ∀ k∉D, (∑ u, ‖shortTwist H k f u‖^2)≤T*(H:ℝ)^2) :
    (∑ n∈Icc X (X+H), ‖targetConvolution (freqPart S f) g (n:ZMod J)‖^2) ≤
      2048*H*T*∑ u, ‖g u‖^2 := by
  classical
  have hp : (0:ℝ)<H := by exact_mod_cast hH
  have hkp : (0:ℝ)<K := by exact_mod_cast hK
  have hKJ : K≤J := (Nat.le_mul_of_pos_left K (show 0<16*H by positivity)).trans hw
  have he : ZMod.dft (freqPart S f) = (fun k => if k ∈ S then ZMod.dft f k else 0) := ZMod.dft.apply_symm_apply _
  have hband (k : ZMod J) : (∑ r∈range K, ‖ZMod.dft (freqPart S f) (k-(r:ZMod J))‖^2) ≤ 4*J*T := by
    rw [he]
    by_cases hd : k-(K:ZMod J)∈D
    · have hzero (r : ℕ) (hr : r∈range K) : k-(r:ZMod J)∉S := by
        intro hs
        have h := hsep _ hs r hr
        exact h ((show k-(r:ZMod J)-(K:ZMod J)+(r:ZMod J)=k-(K:ZMod J) by abel) ▸ hd)
      rw [sum_eq_zero fun r hr => by simp [hzero r hr]]
      positivity
    · apply (sum_le_sum (g:=fun r : ℕ => ‖ZMod.dft f (k-(r:ZMod J))‖^2) (fun r _ => by
        by_cases h : k-(r:ZMod J)∈S <;> simp [h])).trans
      apply le_of_mul_le_mul_left (a:=(H:ℝ)^2) _ (sq_pos_of_pos hp)
      have hh := short_mean_band (B:=H) (K:=K) (show 16*K*H≤J by simpa only [mul_assoc,Nat.mul_comm K H] using hw) hKJ k f
      exact hh.trans ((mul_le_mul_of_nonneg_left (hmean _ hd) (by positivity)).trans_eq (by ring))
  let G := ∑ u, ‖g u‖^2
  have hG : 0≤G := sum_nonneg fun _ _ => sq_nonneg _
  have hh := short_convolution_energy hw hx (freqPart S f) g _ (by positivity) hband
  have hJ : (J:ℝ)≤128*H*K := by exact_mod_cast hwidth
  apply le_of_mul_le_mul_right (a:=(K:ℝ)^2) _ (sq_pos_of_pos hkp)
  apply hh.trans
  change 4*(4*J*T)*K*G ≤ 2048*H*T*G*(K:ℝ)^2
  linarith only [mul_le_mul_of_nonneg_right hJ (show 0≤16*T*K*G by positivity)]

private theorem mod_sample_count (q N : ℕ) [NeZero q] (r : ZMod q) :
    ((range N).filter (fun a : ℕ => (a:ZMod q)=r)).card ≤ N/q+1 := by
  classical
  rw [←card_range (N/q+1)]
  apply card_le_card_of_injOn (fun a => a/q)
  · intro a ha
    have hl := mem_range.mp (mem_filter.mp ha).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hl.le))
  · intro a ha b hb he
    have hz := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
    have hr := congrArg ZMod.val hz
    simp only [ZMod.val_natCast] at hr
    change a/q=b/q at he
    have h := Nat.mod_add_div a q
    rw [he,hr,Nat.mod_add_div] at h
    exact h.symm

private theorem rational_row_energy (q K L : ℕ) [NeZero q] (a : (ZMod q)ˣ) (w : ℕ→ℂ) :
    (∑ k∈range K, ‖∑ d∈range L, ZMod.stdAddChar (-((d:ZMod q)*((a:ZMod q)*(k:ZMod q))))*w d‖^2)
      ≤ ((K/q+1:ℕ):ℝ)*((L/q+1:ℕ):ℝ)*q*(∑ d∈range L, ‖w d‖^2) := by
  classical
  let F (N : ℕ) (r : ZMod q) := (range N).filter (fun d : ℕ => (d:ZMod q)=r)
  let W (r : ZMod q) := ∑ d∈F L r,w d
  have hsplit (N : ℕ) (f : ℕ→ℝ) :
      (∑ r : ZMod q, ∑ d∈F N r, f d)=∑ d∈range N, f d :=
    sum_fiberwise_of_maps_to (fun (d : ℕ) (_ : d∈range N) => mem_univ (d:ZMod q)) f
  have hrow (k : ℕ) : (∑ d∈range L, ZMod.stdAddChar (-((d:ZMod q)*((a:ZMod q)*(k:ZMod q))))*w d)=
      ZMod.dft W ((a:ZMod q)*(k:ZMod q)) := by
    simp only [ZMod.dft_apply,smul_eq_mul,W,mul_sum]
    rw [←sum_fiberwise_of_maps_to (t:=(univ : Finset (ZMod q))) (fun (d : ℕ) (_ : d∈range L) => mem_univ (d:ZMod q))]
    apply sum_congr rfl; intro r _
    apply sum_congr rfl; intro d hd
    rw [(mem_filter.mp hd).2]
  simp_rw [hrow]
  have hw (r : ZMod q) : ‖W r‖^2≤((L/q+1:ℕ):ℝ)*(∑ d∈F L r,‖w d‖^2) := by
    have h := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le (F L r) w) 2).trans (sq_sum_le_card_mul_sum_sq)
    exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast mod_sample_count q L r)
      (sum_nonneg fun _ _ => sq_nonneg _))
  have he := sum_le_sum (s:=univ) (fun r _ => hw r)
  rw [←mul_sum,hsplit] at he
  have hk (r : ZMod q) : (∑ k∈F K r, ‖ZMod.dft W ((a:ZMod q)*(k:ZMod q))‖^2)≤
      ((K/q+1:ℕ):ℝ)*‖ZMod.dft W ((a:ZMod q)*r)‖^2 := by
    calc _ = ∑ _k∈F K r, ‖ZMod.dft W ((a:ZMod q)*r)‖^2 := sum_congr rfl fun k hk => by rw [(mem_filter.mp hk).2]
         _ = ((F K r).card:ℝ)*‖ZMod.dft W ((a:ZMod q)*r)‖^2 := by simp only [sum_const,nsmul_eq_mul]
         _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast mod_sample_count q K r) (sq_nonneg _)
  have h := sum_le_sum (s:=univ) (fun r _ => hk r)
  rw [hsplit,←mul_sum] at h
  have hp : (∑ r : ZMod q, ‖ZMod.dft W ((a:ZMod q)*r)‖^2)=∑ r, ‖ZMod.dft W r‖^2 :=
    Equiv.sum_comp (Equiv.ofBijective (fun r : ZMod q => (a:ZMod q)*r) a.mulLeft_bijective) (fun r => ‖ZMod.dft W r‖^2)
  rw [hp,cycle_parseval] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg q))
    (Nat.cast_nonneg _)).trans_eq (by ring))

-- A block consists of d=j*L+s, with 0≤s < L. Anchoring each product interval
-- at j*L*k lets us sum complete Fourier rows before averaging over starts.
private def productBins (K L H D u : ℕ) := ((Ico K (2*K))×ˢ(range D)).filter
  (fun x : ℕ×ℕ => u≤x.2*L*x.1 ∧ x.2*L*x.1 < u+H)

private theorem product_bins_size {K L H V : ℕ} (hK : 0 < K) (hL : 0 < L) (hH : H≤V*(K*L)) (D u : ℕ) :
    (productBins K L H D u).card ≤ K*(V+1) := by
  classical
  let I := Ico K (2*K)
  let S := productBins K L H D u
  have hmap : Set.MapsTo Prod.fst (S:Set (ℕ×ℕ)) I := fun t ht => (mem_product.mp (mem_filter.mp ht).1).1
  have hrow (k : ℕ) (hk : k∈I) : (S.filter (fun x => x.1=k)).card ≤ V+1 := by
    let J := (range D).filter (fun j => u≤j*L*k ∧ j*L*k < u+H)
    have hin : (S.filter (fun x => x.1=k)).card≤J.card := by
      apply card_le_card_of_injOn Prod.snd
      · rintro ⟨k',j⟩ h
        obtain ⟨hs,he⟩ := mem_filter.mp h
        change k'=k at he
        subst k'
        exact mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp hs).1).2,(mem_filter.mp hs).2⟩
      · rintro ⟨k₁,j₁⟩ h₁ ⟨k₂,j₂⟩ h₂ he
        have h₁' := (mem_filter.mp h₁).2
        have h₂' := (mem_filter.mp h₂).2
        exact Prod.ext (h₁'.trans h₂'.symm) he
    apply hin.trans
    rcases J.eq_empty_or_nonempty with h | h
    · simp [h]
    let j := J.min' h
    have hj : u≤j*L*k ∧ j*L*k < u+H := (mem_filter.mp (min'_mem J h)).2
    have hsub : J⊆Icc j (j+V) := by
      intro i hi
      have hmin := min'_le J i hi
      have hi' := (mem_filter.mp hi).2.2
      have hkk := (mem_Ico.mp hk).1
      have hv : H≤V*L*k := hH.trans (by simpa only [Nat.mul_assoc,Nat.mul_comm K L] using Nat.mul_le_mul_left (V*L) hkk)
      apply mem_Icc.mpr ⟨hmin,?_⟩
      by_contra! hn
      have hdiff : (j+V)*L*k < i*L*k := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hn hL) (hK.trans_le hkk)
      rw [Nat.add_mul,Nat.add_mul] at hdiff
      omega
    have hcard := card_le_card hsub
    rw [Nat.card_Icc] at hcard
    omega
  have ht := card_eq_sum_card_fiberwise hmap
  change S.card≤K*(V+1)
  rw [ht]
  have hs := sum_le_sum hrow
  exact hs.trans_eq (by simp [I,Nat.card_Ico,Nat.mul_sub_left_distrib,two_mul])

private theorem anchored_product_energy (K L H V D U : ℕ) (hK : 0 < K) (hL : 0 < L) (hH : H≤V*(K*L))
    (z : ℕ×ℕ→ℂ) :
    (∑ u∈range U, ‖∑ t∈productBins K L H D u,z t‖^2) ≤
      ((K*(V+1):ℕ):ℝ)*(H+1)*(∑ t∈(Ico K (2*K))×ˢ(range D), ‖z t‖^2) := by
  classical
  let S := (Ico K (2*K))×ˢ(range D)
  have hpt (u : ℕ) : ‖∑ t∈productBins K L H D u,z t‖^2 ≤
      ((K*(V+1):ℕ):ℝ)*(∑ t∈S, if u≤t.2*L*t.1 ∧ t.2*L*t.1 < u+H then ‖z t‖^2 else 0) := by
    let I := productBins K L H D u
    rw [←sum_filter]
    have h := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le I z) 2).trans (sq_sum_le_card_mul_sum_sq)
    exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast product_bins_size hK hL hH D u)
      (sum_nonneg fun _ _ => sq_nonneg _))
  have hcol (t : ℕ×ℕ) : (∑ u∈range U, if u≤t.2*L*t.1 ∧ t.2*L*t.1 < u+H then ‖z t‖^2 else 0)≤
      (H+1:ℝ)*‖z t‖^2 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    let m := t.2*L*t.1
    have hi : (range U).filter (fun u => u ≤ m ∧ m < u+H)⊆Icc (m-H) m := by
      intro u hu; have h := (mem_filter.mp hu).2; exact mem_Icc.mpr ⟨by omega,h.1⟩
    have hcard := card_le_card hi
    rw [Nat.card_Icc] at hcard
    exact_mod_cast (show ((range U).filter (fun u => u ≤ m ∧ m < u+H)).card≤H+1 by omega)
  have h := sum_le_sum (s:=range U) (fun u _ => hpt u)
  rw [←mul_sum,sum_comm] at h
  have hh := sum_le_sum (s:=S) fun t _ => hcol t
  rw [←mul_sum] at hh
  exact h.trans ((mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans_eq (by ring))

private theorem product_boundary {u H j L k s : ℕ} (hL : 0 < L) (hk : 0 < k) (hs : s < L)
    (hu : ¬ ((u≤j*L*k ∧ j*L*k < u+H) ↔ (u≤(j*L+s)*k ∧ (j*L+s)*k < u+H))) :
    j∈({u/(L*k),(u+H)/(L*k)}:Finset ℕ) := by
  have hpos := Nat.mul_pos hL hk
  have hlo : j*(L*k)≤(j*L+s)*k := by rw [←Nat.mul_assoc]; gcongr; omega
  have hhi : (j*L+s)*k < (j+1)*(L*k) := by
    rw [←Nat.mul_assoc,Nat.succ_mul]
    exact Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_left hs _) hk
  have hh (v : ℕ) (ha : j*(L*k)≤v) (hb : v < (j+1)*(L*k)) : j=v/(L*k) :=
    le_antisymm ((Nat.le_div_iff_mul_le hpos).mpr ha) (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hpos).mpr hb))
  rw [Nat.mul_assoc j L k] at hu
  by_cases hc : u≤j*(L*k)
  · apply mem_insert_of_mem; apply mem_singleton.mpr; apply hh <;> omega
  · apply mem_insert.mpr (Or.inl ?_)
    apply hh <;> omega

private theorem product_cut_error (K L H D u : ℕ) (hK : 0 < K) (hL : 0 < L)
    (v : ℕ→ℕ→ℕ→ℂ) (c : ℝ) (hc₀ : 0≤c) (hv : ∀ k∈Ico K (2*K),∀ j∈range D,∀ s∈range L,‖v k j s‖≤c) :
    ‖(∑ k∈Ico K (2*K),∑ j∈range D,∑ s∈range L, if u≤(j*L+s)*k ∧ (j*L+s)*k < u+H then v k j s else 0)-
      (∑ t∈productBins K L H D u, ∑ s∈range L,v t.1 t.2 s)‖ ≤ 2*(K:ℝ)*L*c := by
  classical
  let T (k j s : ℕ) := (if u≤(j*L+s)*k ∧ (j*L+s)*k < u+H then v k j s else 0)-
    (if u≤j*L*k ∧ j*L*k < u+H then v k j s else 0)
  have hrow (k : ℕ) (hk : k∈Ico K (2*K)) : ‖∑ j∈range D, ∑ s∈range L,T k j s‖≤2*(L*c) := by
    let B : Finset ℕ := {u/(L*k),(u+H)/(L*k)}
    have hk₀ := hK.trans_le (mem_Ico.mp hk).1
    have hpt (j : ℕ) (hj : j∈range D) : ‖∑ s∈range L,T k j s‖ ≤ if j∈B then (L:ℝ)*c else 0 := by
      by_cases h : j∈B
      · rw [if_pos h]
        apply (norm_sum_le _ _).trans
        have hb := sum_le_sum (s:=range L) (f:=fun s => ‖T k j s‖) (g:=fun _ => c) fun s hs => by
          dsimp only [T]; split_ifs <;> first | simpa using hv k hk j hj s hs | simpa using hc₀
        simpa using hb
      · rw [if_neg h]
        have hz (s : ℕ) (hs : s∈range L) : T k j s=0 := by
          have he : (u≤j*L*k ∧ j*L*k < u+H) ↔ (u≤(j*L+s)*k ∧ (j*L+s)*k < u+H) :=
            Classical.byContradiction fun hnot => h (product_boundary hL hk₀ (mem_range.mp hs) hnot)
          simp [T,he]
        rw [sum_eq_zero hz,norm_zero]
    have hb := (norm_sum_le _ _).trans (sum_le_sum hpt)
    rw [←sum_filter,sum_const,nsmul_eq_mul] at hb
    have hc : ((range D).filter (fun j => j∈B)).card ≤ 2 :=
      (card_le_card (show (range D).filter (fun j => j∈B)⊆B from fun j hj => (mem_filter.mp hj).2)).trans (card_le_two ..)
    exact hb.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (mul_nonneg (Nat.cast_nonneg L) hc₀))
  have he : (∑ t∈productBins K L H D u,∑ s∈range L,v t.1 t.2 s)=
      ∑ k∈Ico K (2*K),∑ j∈range D,∑ s∈range L, if u≤j*L*k ∧ j*L*k < u+H then v k j s else 0 := by
    unfold productBins; rw [sum_filter,sum_product]
    apply sum_congr rfl; intro k hk
    apply sum_congr rfl; intro j hj
    split_ifs <;> simp_all only [ite_true,ite_false,sum_const_zero]
  rw [he,←sum_sub_distrib]
  simp_rw [←sum_sub_distrib]
  change ‖∑ k∈Ico K (2*K),∑ j∈range D,∑ s∈range L,T k j s‖≤_
  apply (norm_sum_le _ _).trans ((sum_le_sum hrow).trans_eq ?_)
  simp only [sum_const,Nat.card_Ico,nsmul_eq_mul,show 2*K-K=K by omega]
  ring

private noncomputable def bilinearPhase (q : ℕ) [NeZero q] (a : (ZMod q)ˣ) (k d : ℕ) : ℂ :=
  ZMod.stdAddChar (-((d:ZMod q)*((a:ZMod q)*(k:ZMod q))))

-- Arbitrary bounded coefficients on both multiplicative variables are allowed.
set_option maxHeartbeats 800000 in
theorem chen_bilinear_short_mean (q K L H V D U : ℕ) [NeZero q] (a : (ZMod q)ˣ)
    (hK : 0 < K) (hL : 0 < L) (hH : H≤V*(K*L)) (w : ℕ→ℂ) (b : ℕ→ℕ→ℂ)
    (hw : ∀ d,‖w d‖≤1) (hb : ∀ k j,‖b k j‖≤1) :
    let F (u : ℕ) := ∑ k∈Ico K (2*K), ∑ j∈range D, ∑ s∈range L,
      if u≤(j*L+s)*k ∧ (j*L+s)*k < u+H then b k j*w (j*L+s)*bilinearPhase q a k (j*L+s) else 0
    (∑ u∈range U, ‖F u‖^2) ≤
      2*((K*(V+1):ℕ):ℝ)*(H+1)*((2*K/q+1:ℕ):ℝ)*((L/q+1:ℕ):ℝ)*q*D*L+
        8*U*(K:ℝ)^2*(L:ℝ)^2 := by
  classical
  intro F
  let z (x : ℕ×ℕ) := ∑ s∈range L,b x.1 x.2*w (x.2*L+s)*bilinearPhase q a x.1 (x.2*L+s)
  let A (u : ℕ) := ∑ x∈productBins K L H D u,z x
  let R := ((2*K/q+1:ℕ):ℝ)*((L/q+1:ℕ):ℝ)*q
  have rn : 0≤R := by dsimp only [R]; positivity
  have hchar (k d : ℕ) : ‖bilinearPhase q a k d‖=1 := by simp [bilinearPhase,ZMod.stdAddChar_apply]
  have herror (u : ℕ) : ‖F u-A u‖≤2*K*L := by
    rw [←mul_one (2*(K:ℝ)*L)]
    apply product_cut_error K L H D u hK hL _ 1 zero_le_one
    intro k _ j _ s _
    simp only [norm_mul,hchar,mul_one]
    exact mul_le_one₀ (hb _ _) (norm_nonneg _) (hw _)
  have hfactor (k j : ℕ) : z (k,j) = (b k j*bilinearPhase q a k (j*L))*
      ∑ s∈range L,bilinearPhase q a k s*w (j*L+s) := by
    rw [mul_sum]; apply sum_congr rfl; intro s _
    simp only [bilinearPhase,Nat.cast_add,add_mul,neg_add,AddChar.map_add_eq_mul]
    ring
  have hz (j : ℕ) : (∑ k∈Ico K (2*K),‖z (k,j)‖^2)≤R*L := by
    let Y (k : ℕ) := ‖∑ s∈range L,bilinearPhase q a k s*w (j*L+s)‖^2
    have hY (k : ℕ) : ‖z (k,j)‖^2≤Y k := by
      rw [hfactor,norm_mul,norm_mul,hchar,mul_one,mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (by simpa using pow_le_pow_left₀ (norm_nonneg _) (hb k j) 2)
    have hsub : Ico K (2*K)⊆range (2*K) := fun k hk => mem_range.mpr (mem_Ico.mp hk).2
    have hrow := rational_row_energy q (2*K) L a (fun d => w (j*L+d))
    change (∑ k∈range (2*K), Y k)≤R*_ at hrow
    have hw' : (∑ s∈range L, ‖w (j*L+s)‖^2)≤(L:ℝ) := by
      have h := sum_le_sum (s:=range L) (g:=fun _ => (1:ℝ)^2) (fun s _ => pow_le_pow_left₀ (norm_nonneg _) (hw (j*L+s)) 2)
      simpa using h
    exact (sum_le_sum (fun k _ => hY k)).trans ((sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans
      (hrow.trans (mul_le_mul_of_nonneg_left hw' rn)))
  have hrows : (∑ x∈(Ico K (2*K))×ˢ(range D), ‖z x‖^2)≤D*(R*L) := by
    rw [sum_product,sum_comm]; exact (sum_le_sum (fun j _ => hz j)).trans_eq (by simp)
  have hA := (anchored_product_energy K L H V D U hK hL hH z).trans
    (mul_le_mul_of_nonneg_left hrows (by positivity))
  have hpt (u : ℕ) : ‖F u‖^2≤2*‖A u‖^2+2*(2*(K:ℝ)*L)^2 := by
    have htri : ‖F u‖≤‖F u-A u‖+‖A u‖ := by simpa only [sub_add_cancel] using norm_add_le (F u-A u) (A u)
    have hsum := pow_le_pow_left₀ (norm_nonneg _) (htri.trans (add_le_add (herror u) le_rfl)) 2
    nlinarith only [hsum,sq_nonneg (2*(K:ℝ)*L-‖A u‖)]
  have hh := sum_le_sum (s:=range U) (fun u _ => hpt u)
  rw [sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul] at hh
  change (∑ u∈range U, ‖A u‖^2)≤_*_*(D*(R*L)) at hA
  dsimp only [R] at hA
  linarith only [hh,hA]

private theorem cast_quotient_succ_le (n q : ℕ) : ((n/q+1:ℕ):ℝ)≤(n:ℝ)/q+1 := by
  rw [Nat.cast_add,Nat.cast_one]
  exact add_le_add (Nat.cast_div_le (α:=ℝ) (m:=n) (n:=q)) (le_refl (1:ℝ))

private def productWindow (K L H D u : ℕ) (v : ℕ→ℕ→ℕ→ℂ) : ℂ :=
  ∑ k∈Ico K (2*K),∑ j∈range D,∑ s∈range L,
    if u≤(j*L+s)*k ∧ (j*L+s)*k < u+H then v k j s else 0

private theorem product_window_sub (K L H D u : ℕ) (v w : ℕ→ℕ→ℕ→ℂ) :
    productWindow K L H D u v-productWindow K L H D u w =
      productWindow K L H D u (fun k j s => v k j s-w k j s) := by
  unfold productWindow
  simp_rw [←sum_sub_distrib]
  apply sum_congr rfl; intro k _
  apply sum_congr rfl; intro j _
  apply sum_congr rfl; intro s _
  split_ifs <;> simp

private theorem product_window_norm (K L H D V u : ℕ) (hK : 0<K) (hL : 0<L) (hH : H≤V*(K*L))
    (v : ℕ→ℕ→ℕ→ℂ) (c : ℝ) (hc : 0≤c) (hv : ∀ k∈Ico K (2*K),∀ j∈range D,∀ s∈range L,‖v k j s‖≤c) :
    ‖productWindow K L H D u v‖ ≤ (2*K*L+((K*(V+1):ℕ):ℝ)*L)*c := by
  let I := productBins K L H D u
  let z (x : ℕ×ℕ) := ∑ s∈range L,v x.1 x.2 s
  let A := ∑ x∈I,z x
  have he : ‖productWindow K L H D u v-A‖≤2*K*L*c := product_cut_error K L H D u hK hL v c hc hv
  have hz (x : ℕ×ℕ) (hx : x∈I) : ‖z x‖≤L*c := by
    obtain ⟨hk,hj⟩ := mem_product.mp (mem_filter.mp hx).1
    exact (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => c) (fun s hs => hv _ hk _ hj s hs)).trans_eq (by simp))
  have hA : ‖A‖≤((K*(V+1):ℕ):ℝ)*(L*c) := by
    have hh := (norm_sum_le I z).trans (sum_le_sum hz)
    rw [sum_const,nsmul_eq_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast product_bins_size hK hL hH D u) (by positivity))
  have ht := norm_add_le (productWindow K L H D u v-A) A
  rw [sub_add_cancel] at ht
  linarith only [ht,he,hA]

private theorem unit_powers_lipschitz (ξ ζ : ℂ) (hξ : ‖ξ‖=1) (hζ : ‖ζ‖=1) (m : ℕ) :
    ‖ξ^m-ζ^m‖≤(m:ℝ)*‖ξ-ζ‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have he : ξ^(m+1)-ζ^(m+1)=(ξ^m-ζ^m)*ξ+ζ^m*(ξ-ζ) := by ring
    rw [he,Nat.cast_succ,add_mul,one_mul]
    exact (norm_add_le _ _).trans (by simpa only [norm_mul,norm_pow,hξ,hζ,mul_one,one_pow,one_mul] using add_le_add ih (le_refl ‖ξ-ζ‖))

private theorem bilinear_phase_power (q : ℕ) [NeZero q] (a : (ZMod q)ˣ) (k d : ℕ) :
    bilinearPhase q a k d = (ZMod.stdAddChar (-(a:ZMod q)))^(d*k) := by
  rw [←AddChar.map_nsmul_eq_pow,nsmul_eq_mul]
  unfold bilinearPhase
  congr 1; push_cast; ring

-- A reduced congruence on the product costs no factor of the modulus.
-- The average over all Dirichlet characters is normalized by φ(r).
set_option maxHeartbeats 650000 in
private theorem product_class_mean (K L H D U r : ℕ) [NeZero r] (c : (ZMod r)ˣ)
    (phase : ℕ→ℕ→ℂ) (B : ℝ)
    (h : ∀ (b : ℕ→ℕ→ℂ) (w : ℕ→ℂ), (∀ k j,‖b k j‖≤1) → (∀ d,‖w d‖≤1) →
      (∑ u∈range U, ‖productWindow K L H D u
        (fun k j s => b k j*w (j*L+s)*phase k (j*L+s))‖^2)≤B)
    (b : ℕ→ℕ→ℂ) (w : ℕ→ℂ) (hb : ∀ k j,‖b k j‖≤1) (hw : ∀ d,‖w d‖≤1) :
    let F (u : ℕ) := productWindow K L H D u (fun k j s =>
      if (c:ZMod r)=(k:ZMod r)*((j*L+s:ℕ):ZMod r) then b k j*w (j*L+s)*phase k (j*L+s) else 0)
    (∑ u∈range U, ‖F u‖^2)≤B := by
  classical
  intro F
  let C := DirichletCharacter ℂ r
  let Y (χ : C) (u : ℕ) := productWindow K L H D u (fun k j s =>
    (χ ((c:ZMod r)⁻¹)*χ (k:ZMod r)*b k j)*(χ ((j*L+s:ℕ):ZMod r)*w (j*L+s))*phase k (j*L+s))
  have hN : Fintype.card C=r.totient := by
    rw [←Nat.card_eq_fintype_card]; exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ r
  have hp : (0:ℝ)<r.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos r)
  have hχ (χ : C) : (∑ u∈range U, ‖Y χ u‖^2)≤B := by
    apply h (fun k j => χ ((c:ZMod r)⁻¹)*χ (k:ZMod r)*b k j) (fun d => χ (d:ZMod r)*w d)
    · intro k j
      rw [norm_mul,norm_mul]
      exact mul_le_one₀ (mul_le_one₀ (χ.norm_le_one _) (norm_nonneg _) (χ.norm_le_one _)) (norm_nonneg _) (hb k j)
    · intro d; rw [norm_mul]; exact mul_le_one₀ (χ.norm_le_one _) (norm_nonneg _) (hw d)
  have he (u : ℕ) : (∑ χ : C,Y χ u)=(r.totient:ℂ)*F u := by
    unfold Y F productWindow
    rw [sum_comm,mul_sum]; apply sum_congr rfl; intro k hk
    rw [sum_comm,mul_sum]; apply sum_congr rfl; intro j hj
    rw [sum_comm,mul_sum]; apply sum_congr rfl; intro s hs
    by_cases hwin : u≤(j*L+s)*k ∧ (j*L+s)*k < u+H
    · simp only [if_pos hwin]
      let d := j*L+s
      have hh := DirichletCharacter.sum_char_inv_mul_char_eq ℂ c.isUnit ((k:ZMod r)*(d:ZMod r))
      simp only [map_mul] at hh
      calc
        _ = (∑ χ : C,χ ((c:ZMod r)⁻¹)*(χ (k:ZMod r)*χ (d:ZMod r)))*(b k j*w d*phase k d) := by
          rw [sum_mul]; exact sum_congr rfl fun χ _ => by ring
        _ = _ := by rw [hh]; split_ifs <;> simp_all [d]
    · simp [hwin]
  have hpt (u : ℕ) : (r.totient:ℝ)^2*‖F u‖^2 ≤ (r.totient:ℝ)*∑ χ : C, ‖Y χ u‖^2 := by
    have hh := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le univ (fun χ : C => Y χ u)) 2).trans (sq_sum_le_card_mul_sum_sq)
    simpa only [he,norm_mul,Complex.norm_natCast,mul_pow,card_univ,hN] using hh
  have hsum := sum_le_sum (s:=range U) fun u _ => hpt u
  simp only [←mul_sum] at hsum
  rw [sum_comm] at hsum
  have hu := sum_le_sum (s:=(univ:Finset C)) fun χ _ => hχ χ
  rw [sum_const,card_univ,nsmul_eq_mul,hN] at hu
  apply le_of_mul_le_mul_left (a:=(r.totient:ℝ)^2) _ (sq_pos_of_pos hp)
  exact hsum.trans ((mul_le_mul_of_nonneg_left hu hp.le).trans_eq (by ring))

-- The factor k may run over any dyadic interval satisfying the two scale bounds.
-- A reduced residue restriction may use any modulus independently of q.
set_option maxHeartbeats 800000 in
theorem chen_bilinear_square_progression (t q H U K L D r : ℕ) [NeZero q] [NeZero r]
    (a : (ZMod q)ˣ) (c : (ZMod r)ˣ) (ht : 2≤t) (hq : t≤q) (hq' : q≤t^4)
    (hH : H≤t^6) (hU : U≤10*t^12) (hD : D≤t^7) (hlo : t^5≤K*L)
    (hhi : K*L≤2*t^5) (hK : K≤2*t^4) (hL : L≤2*t^4)
    (b : ℕ→ℕ→ℂ) (w : ℕ→ℂ) (hb : ∀ k j,‖b k j‖≤1) (hw : ∀ d,‖w d‖≤1) :
    let F (u : ℕ) := productWindow K L H D u (fun k j s =>
      if (c:ZMod r)=(k:ZMod r)*((j*L+s:ℕ):ZMod r) then b k j*w (j*L+s)*bilinearPhase q a k (j*L+s) else 0)
    (∑ u∈range U, ‖F u‖^2)≤496*(t:ℝ)^23 := by
  refine product_class_mean K L H D U r c (bilinearPhase q a) (496*(t:ℝ)^23) ?_ b w hb hw
  intro b' w' hb' hw'
  have ht₀ : 0<t := by omega
  have hpos := (pow_pos ht₀ 5).trans_le hlo
  have hK₀ : 0<K := Nat.pos_of_ne_zero (fun h => by simp [h] at hpos)
  have hL₀ : 0<L := Nat.pos_of_ne_zero (fun h => by simp [h] at hpos)
  have hH' : H≤t*(K*L) := calc
    H ≤ t^6 := hH
    _ = t*t^5 := by ring
    _ ≤ _ := Nat.mul_le_mul_left t hlo
  have h := chen_bilinear_short_mean q K L H t D U a hK₀ hL₀ hH' w' b' hw' hb'
  apply h.trans
  have ht₁ : (1:ℝ)≤t := by exact_mod_cast (show 1≤t by omega)
  have hq₀ : (0:ℝ)<q := by exact_mod_cast ht₀.trans_le hq
  have hkl : (K:ℝ)*L≤2*(t:ℝ)^5 := by exact_mod_cast hhi
  have hk : (K:ℝ)≤2*(t:ℝ)^4 := by exact_mod_cast hK
  have hl : (L:ℝ)≤2*(t:ℝ)^4 := by exact_mod_cast hL
  have hqq : (q:ℝ)≤(t:ℝ)^4 := by exact_mod_cast hq'
  have hqt : (t:ℝ)≤q := by exact_mod_cast hq
  have hd : (D:ℝ)≤(t:ℝ)^7 := by exact_mod_cast hD
  have hu : (U:ℝ)≤10*(t:ℝ)^12 := by exact_mod_cast hU
  have hH₁ : (H:ℝ)+1≤2*(t:ℝ)^6 := by
    linarith only [show (H:ℝ)≤(t:ℝ)^6 by exact_mod_cast hH,one_le_pow₀ (n:=6) ht₁]
  have hv : (t:ℝ)+1≤2*t := by linarith only [ht₁]
  have hA : ((2*K/q+1:ℕ):ℝ)≤2*K/q+1 := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using cast_quotient_succ_le (2*K) q
  have hB : ((L/q+1:ℕ):ℝ)≤(L:ℝ)/q+1 := cast_quotient_succ_le L q
  have hdiv : 2*(K:ℝ)*L/q≤4*(t:ℝ)^4 := (div_le_iff₀ hq₀).mpr (by
    linarith only [hkl,mul_le_mul_of_nonneg_left hqt (show 0≤4*(t:ℝ)^4 by positivity)])
  let S := ((2*K/q+1:ℕ):ℝ)*((L/q+1:ℕ):ℝ)*q
  have hs : S≤11*(t:ℝ)^4 := calc
    _ ≤ (2*(K:ℝ)/q+1)*(L/q+1)*q :=
      mul_le_mul_of_nonneg_right (mul_le_mul hA hB (Nat.cast_nonneg _) (by positivity)) hq₀.le
    _ = 2*(K:ℝ)*L/q+2*K+L+q := by field_simp [hq₀.ne'] <;> ring
    _ ≤ _ := by linarith only [hdiv,hk,hl,hqq]
  have hmain : 2*((K:ℝ)*L)*(t+1)*((H:ℝ)+1)*S*D≤176*(t:ℝ)^23 := calc
    _ ≤ 2*(2*(t:ℝ)^5)*(2*t)*(2*t^6)*(11*t^4)*t^7 := by
      gcongr <;> first | exact hkl | exact hv | exact hH₁ | exact hs | exact hd | dsimp only [S]; positivity
    _ = _ := by ring
  have htail : 8*(U:ℝ)*((K:ℝ)*L)^2≤320*(t:ℝ)^23 := calc
    _ ≤ 8*(10*(t:ℝ)^12)*(2*t^5)^2 := by gcongr
    _ = 320*(t:ℝ)^22 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht₁ (show 22≤23 by decide)) (by norm_num)
  dsimp only [S] at hmain
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at hmain ⊢
  linarith only [hmain,htail]


-- Moving the phase off a rational costs only its variation within one d block.
-- The reduced residue condition is present in both the rational and perturbed sums.
set_option maxHeartbeats 650000 in
theorem chen_bilinear_progression_nearby (t q H U K L D r : ℕ) [NeZero q] [NeZero r]
    (a : (ZMod q)ˣ) (c : (ZMod r)ˣ) (ht : 2≤t) (hq : t≤q) (hq' : q≤t^4)
    (hH : H≤t^6) (hU : U≤10*t^12) (hD : D≤t^7) (hlo : t^5≤K*L)
    (hhi : K*L≤2*t^5) (hK : K≤2*t^4) (hL : L≤2*t^4)
    (ξ : ℂ) (hξ : ‖ξ‖=1) (hclose : ‖ξ-ZMod.stdAddChar (-(a:ZMod q))‖≤1/(t:ℝ)^6)
    (b : ℕ→ℕ→ℂ) (w : ℕ→ℂ) (hb : ∀ k j,‖b k j‖≤1) (hw : ∀ d,‖w d‖≤1) :
    let F (u : ℕ) := productWindow K L H D u (fun k j s =>
      if (c:ZMod r)=(k:ZMod r)*((j*L+s:ℕ):ZMod r) then b k j*w (j*L+s)*ξ^((j*L+s)*k) else 0)
    (∑ u∈range U, ‖F u‖^2)≤22000*(t:ℝ)^23 := by
  classical
  intro F
  let ζ := ZMod.stdAddChar (-(a:ZMod q))
  let b' (k j : ℕ) := b k j*(ξ/ζ)^(j*L*k)
  let R (u : ℕ) := productWindow K L H D u (fun k j s =>
    if (c:ZMod r)=(k:ZMod r)*((j*L+s:ℕ):ZMod r) then
      b' k j*w (j*L+s)*bilinearPhase q a k (j*L+s) else 0)
  have ht₀ : 0<t := by omega
  have hpos := (pow_pos ht₀ 5).trans_le hlo
  have hK₀ : 0<K := Nat.pos_of_ne_zero (fun h => by simp [h] at hpos)
  have hL₀ : 0<L := Nat.pos_of_ne_zero (fun h => by simp [h] at hpos)
  have hH' : H≤t*(K*L) := calc
    H ≤ t^6 := hH
    _ = t*t^5 := by ring
    _ ≤ _ := Nat.mul_le_mul_left t hlo
  have hT : (1:ℝ)≤t := by exact_mod_cast (show 1≤t by omega)
  have hp : 0<(t:ℝ) := by exact_mod_cast ht₀
  have hζ : ‖ζ‖=1 := by simp [ζ,ZMod.stdAddChar_apply]
  have hz : ζ≠0 := norm_ne_zero_iff.mp (hζ ▸ one_ne_zero)
  have hb' (k j : ℕ) : ‖b' k j‖≤1 := by
    simpa only [b',norm_mul,norm_pow,norm_div,hξ,hζ,div_one,one_pow,mul_one] using hb k j
  have hR : (∑ u∈range U, ‖R u‖^2)≤496*(t:ℝ)^23 :=
    chen_bilinear_square_progression t q H U K L D r a c ht hq hq' hH hU hD hlo hhi hK hL b' w hb' hw
  have he (u : ℕ) : ‖F u-R u‖≤32*(t:ℝ)^5 := by
    unfold F R
    rw [product_window_sub]
    apply (product_window_norm K L H D t u hK₀ hL₀ hH' _ (2*K*L*‖ξ-ζ‖) (by positivity) ?_).trans
    · have hkl : (K:ℝ)*L≤2*(t:ℝ)^5 := by exact_mod_cast hhi
      push_cast
      calc
        _ = ((K:ℝ)*L)*((t:ℝ)+3)*(2*((K:ℝ)*L)*‖ξ-ζ‖) := by ring
        _ ≤ (2*(t:ℝ)^5)*(4*t)*(2*(2*t^5))*(1/t^6) := by
          rw [←mul_assoc _ _ (‖ξ-ζ‖)]
          gcongr <;> first | exact hkl | exact hclose | linarith only [hT]
        _ = _ := by field_simp [hp.ne'] <;> ring
    · intro k hk j _ s hs
      by_cases h : (c:ZMod r)=(k:ZMod r)*((j*L+s:ℕ):ZMod r)
      · simp only [if_pos h]
        have heq : b k j*w (j*L+s)*ξ^((j*L+s)*k)-b' k j*w (j*L+s)*bilinearPhase q a k (j*L+s) =
            (b k j*w (j*L+s)*ξ^(j*L*k))*(ξ^(s*k)-ζ^(s*k)) := by
          simp only [b',bilinear_phase_power,div_pow,Nat.add_mul,pow_add]
          change b k j*w (j*L+s)*(ξ^(j*L*k)*ξ^(s*k))-
            b k j*(ξ^(j*L*k)/ζ^(j*L*k))*w (j*L+s)*(ζ^(j*L*k)*ζ^(s*k))=_
          field_simp [pow_ne_zero (j*L*k) hz] <;> ring
        have hcoeff : ‖b k j*w (j*L+s)*ξ^(j*L*k)‖≤1 := by
          rw [norm_mul,norm_mul,norm_pow,hξ,one_pow,mul_one]
          exact mul_le_one₀ (hb _ _) (norm_nonneg _) (hw _)
        have hsk : (s*k:ℕ)≤2*K*L := by
          rw [Nat.mul_comm s k]
          exact Nat.mul_le_mul (mem_Ico.mp hk).2.le (mem_range.mp hs).le
        rw [heq,norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) hcoeff).trans ((unit_powers_lipschitz ξ ζ hξ hζ _).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hsk) (norm_nonneg _)))
      · simp only [if_neg h,sub_self,norm_zero]; positivity
  have hpt (u : ℕ) : ‖F u‖^2≤2*‖R u‖^2+2*(32*(t:ℝ)^5)^2 := by
    have h := norm_add_le (F u-R u) (R u)
    rw [sub_add_cancel] at h
    have hs := pow_le_pow_left₀ (norm_nonneg _) (h.trans (add_le_add (he u) le_rfl)) 2
    nlinarith only [hs,sq_nonneg (32*(t:ℝ)^5-‖R u‖)]
  have h := sum_le_sum (s:=range U) fun u _ => hpt u
  rw [sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul] at h
  have hu : (U:ℝ)≤10*(t:ℝ)^12 := by exact_mod_cast hU
  have hu' := mul_le_mul_of_nonneg_right hu (show 0≤2*(32*(t:ℝ)^5)^2 by positivity)
  linarith only [h,hR,hu',pow_le_pow_right₀ hT (show 22≤23 by decide),pow_nonneg hp.le 23]

private theorem product_window_smul (K L H D u : ℕ) (c : ℂ) (v : ℕ→ℕ→ℕ→ℂ) :
    productWindow K L H D u (fun k j s => c*v k j s) = c*productWindow K L H D u v := by
  unfold productWindow
  simp_rw [mul_sum]
  apply sum_congr rfl; intro k _
  apply sum_congr rfl; intro j _
  apply sum_congr rfl; intro s _
  split_ifs <;> simp

-- Divisor and logarithmic coefficients only need estimates on the two occupied ranges.
private theorem square_progression_rescale (t q H U K L D r : ℕ) [NeZero q] [NeZero r]
    (a : (ZMod q)ˣ) (c : (ZMod r)ˣ) (ht : 2≤t) (hq : t≤q) (hq' : q≤t^4)
    (hH : H≤t^6) (hU : U≤10*t^12) (hD : D≤t^7) (hlo : t^5≤K*L)
    (hhi : K*L≤2*t^5) (hK : K≤2*t^4) (hL : L≤2*t^4)
    (ξ : ℂ) (hξ : ‖ξ‖=1) (hclose : ‖ξ-ZMod.stdAddChar (-(a:ZMod q))‖≤1/(t:ℝ)^6)
    (M N : ℝ) (hM : 0<M) (hN : 0<N) (b w : ℕ→ℂ)
    (hb : ∀ k∈Ico K (2*K),‖b k‖≤M) (hw : ∀ d<D*L,‖w d‖≤N) :
    let F (u : ℕ) := productWindow K L H D u (fun k j s =>
      if (c:ZMod r)=(k:ZMod r)*((j*L+s:ℕ):ZMod r) then b k*w (j*L+s)*ξ^((j*L+s)*k) else 0)
    (∑ u∈range U, ‖F u‖^2)≤(M*N)^2*(22000*(t:ℝ)^23) := by
  classical
  intro F
  let b' (k _j : ℕ) := if k∈Ico K (2*K) then b k/(M:ℂ) else 0
  let w' (d : ℕ) := if d<D*L then w d/(N:ℂ) else 0
  have hb' (k j : ℕ) : ‖b' k j‖≤1 := by
    by_cases h : k∈Ico K (2*K)
    · simp only [b',if_pos h,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hM]; exact (div_le_one hM).mpr (hb k h)
    · simp only [b',if_neg h,norm_zero,zero_le_one]
  have hw' (d : ℕ) : ‖w' d‖≤1 := by
    by_cases h : d<D*L
    · simpa [w',h,norm_div,abs_of_pos hN,div_le_one hN] using hw d h
    · simp [w',h]
  let v (k j s : ℕ) := if (c:ZMod r)=(k:ZMod r)*((j*L+s:ℕ):ZMod r) then
    b' k j*w' (j*L+s)*ξ^((j*L+s)*k) else 0
  let G (u : ℕ) := productWindow K L H D u v
  have hh : (∑ u∈range U, ‖G u‖^2)≤22000*(t:ℝ)^23 :=
    chen_bilinear_progression_nearby t q H U K L D r a c ht hq hq' hH hU hD hlo hhi hK hL ξ hξ hclose b' w' hb' hw'
  have hMc : (M:ℂ)≠0 := by exact_mod_cast hM.ne'
  have hNc : (N:ℂ)≠0 := by exact_mod_cast hN.ne'
  have he (u : ℕ) : F u=((M:ℂ)*N)*G u := by
    change _ = _ * productWindow K L H D u v
    rw [←product_window_smul]
    unfold F productWindow
    apply sum_congr rfl; intro k hk
    apply sum_congr rfl; intro j hj
    apply sum_congr rfl; intro s hs
    have hd : j*L+s<D*L := (Nat.add_lt_add_left (mem_range.mp hs) _).trans_le
      (by simpa only [Nat.succ_mul] using Nat.mul_le_mul_right L (mem_range.mp hj))
    dsimp only [v]
    simp only [b',w',if_pos hk,if_pos hd]
    split_ifs <;> field_simp [hMc,hNc] <;> ring
  simp_rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hM,abs_of_pos hN,mul_pow]
  simpa only [←mul_sum,mul_pow,mul_assoc] using (mul_le_mul_of_nonneg_left hh (sq_nonneg (M*N)))

private theorem vaughan_short_height : ∀ᶠ t : ℕ in atTop, ∀ m : ℕ, m≤t^12 →
    (m.divisors.card:ℝ)≤(t:ℝ)^(1/8:ℝ) ∧ Real.log m≤(t:ℝ)^(1/8:ℝ) := by
  obtain ⟨C,hC,hτ⟩ := MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.divisors_completion_loss (show (0:ℝ)<1/192 by norm_num)
  have hg := ((tendsto_rpow_atTop (show (0:ℝ)<1/16 by norm_num)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C
  filter_upwards [hg,eventually_ge_atTop (1:ℕ)] with t ht ht₁
  intro m hm
  have ht₀ : (0:ℝ)<t := by exact_mod_cast (show 0<t by omega)
  by_cases hz : m=0
  · subst m; simp only [Nat.divisors_zero,card_empty,Nat.cast_zero,Real.log_zero,and_self]; positivity
  have hm₀ : 0 < m := Nat.pos_of_ne_zero hz
  have hc : (1:ℝ) ≤ m.divisors.card := by
    exact_mod_cast (card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hz⟩)
  have hlog := Real.log_natCast_nonneg m
  have he : (m.divisors.card:ℝ)*(3+2*Real.log m)≤(t:ℝ)^(1/8:ℝ) := calc
    _ ≤ C*(m:ℝ)^(1/192:ℝ) := hτ m hm₀
    _ ≤ C*((t:ℝ)^12)^(1/192:ℝ) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
      (by exact_mod_cast hm) (by norm_num)) hC.le
    _ = C*(t:ℝ)^(1/16:ℝ) := by rw [←Real.rpow_natCast,←Real.rpow_mul ht₀.le]; norm_num
    _ ≤ (t:ℝ)^(1/16:ℝ)*(t:ℝ)^(1/16:ℝ) := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = _ := by rw [←Real.rpow_add ht₀]; norm_num
  constructor
  · exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith only [hlog])).trans he
  · have h := mul_le_mul_of_nonneg_right hc (show 0≤3+2*Real.log m by linarith only [hlog])
    linarith only [h,hlog,he]

-- This is an actual long-long term of Vaughan's identity for the von Mangoldt
-- function, with the extra divisibility r | k*d+2 from the shifted Chen sieve.
theorem chen_shifted_vaughan_short_mean : ∀ᶠ t : ℕ in atTop, ∀ q H U K L D r P V : ℕ,
    ∀ [NeZero q] [NeZero r], ∀ (a : (ZMod q)ˣ) (ξ : ℂ), ‖ξ‖=1 →
    ‖ξ-ZMod.stdAddChar (-(a:ZMod q))‖≤1/(t:ℝ)^6 → Nat.Coprime 2 r →
    t≤q → q≤t^4 → H≤t^6 → U≤10*t^12 → D≤t^7 → t^5≤K*L → K*L≤2*t^5 →
    K≤2*t^4 → L≤2*t^4 → ∀ mask : ℕ→ℂ, (∀ d, ‖mask d‖≤1) →
    let b (k : ℕ) := (OAI.Problem337.Vaughan.typeIICoefficient P k:ℂ)
    let w (d : ℕ) := mask d*(OAI.Problem337.Vaughan.longPart V ArithmeticFunction.vonMangoldt d:ℂ)
    let F (u : ℕ) := productWindow K L H D u (fun k j s =>
      if r∣k*(j*L+s)+2 then b k*w (j*L+s)*ξ^((j*L+s)*k) else 0)
    (∑ u∈range U, ‖F u‖^2)≤22000*(t:ℝ)^(47/2:ℝ) := by
  classical
  filter_upwards [vaughan_short_height,eventually_ge_atTop (2:ℕ)] with t hτ ht
  intro q H U K L D r P V _ _ a ξ hξ hclose hr hq hq' hH hU hD hlo hhi hK hL mask hmask b w F
  let c : (ZMod r)ˣ := -(ZMod.unitOfCoprime 2 hr)
  let M := (t:ℝ)^(1/8:ℝ)
  have ht₀ : 0<t := by omega
  have htR : (0:ℝ)<t := by exact_mod_cast ht₀
  have hkhi : 2*K≤t^12 := calc
    _ ≤ 2*(2*t^4) := Nat.mul_le_mul_left 2 hK
    _ ≤ t^2*t^4 := by
      rw [←Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_left ht 2)
    _ = t^6 := by ring
    _ ≤ _ := Nat.pow_le_pow_right ht₀ (by decide)
  have hdhi : D*L≤t^12 := calc
    _ ≤ t^7*(2*t^4) := Nat.mul_le_mul hD hL
    _ = 2*t^11 := by ring
    _ ≤ t*t^11 := Nat.mul_le_mul_right _ ht
    _ = _ := by ring
  have hM : 0<M := Real.rpow_pos_of_pos htR _
  have hb (k : ℕ) (hk : k∈Ico K (2*K)) : ‖b k‖≤M := by
    simp only [b,Complex.norm_real,Real.norm_eq_abs]
    exact (OAI.Problem337.Vaughan.abs_typeIICoefficient_le_divisors_card P k).trans
      (hτ k ((mem_Ico.mp hk).2.le.trans hkhi)).1
  have hw (d : ℕ) (hd : d<D*L) : ‖w d‖≤M := by
    simp only [w,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    apply (mul_le_of_le_one_left (abs_nonneg _) (hmask d)).trans
    have h := OAI.Problem337.Vaughan.abs_longPart_le V ArithmeticFunction.vonMangoldt d
    rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg] at h
    exact h.trans (ArithmeticFunction.vonMangoldt_le_log.trans (hτ d (hd.le.trans hdhi)).2)
  have hh := square_progression_rescale t q H U K L D r a c ht hq hq' hH hU hD hlo hhi hK hL ξ hξ hclose M M hM hM b w hb hw
  have he (k d : ℕ) : ((c:ZMod r)=(k:ZMod r)*(d:ZMod r)) ↔ r∣k*d+2 := by
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    simp only [c,Units.val_neg,ZMod.coe_unitOfCoprime,Nat.cast_ofNat]
    constructor <;> intro h <;> linear_combination (norm := ring) -h
  simp_rw [he] at hh
  apply hh.trans_eq
  dsimp only [M]
  rw [←Real.rpow_add htR,←Real.rpow_natCast ((t:ℝ)^(1/8+1/8:ℝ)) 2,←Real.rpow_mul htR.le]
  rw [mul_left_comm,←Real.rpow_natCast (t:ℝ) 23,←Real.rpow_add htR]
  norm_num

private theorem weighted_mean_square {ι : Type*} (S : Finset ι) (U : ℕ)
    (a : ι→ℂ) (v : ι→ℕ→ℂ) (M B : ℝ) (hM : 0≤M)
    (ha : ∀ i∈S, ‖a i‖≤M) (hv : ∀ i∈S, (∑ u∈range U, ‖v i u‖^2)≤B) :
    (∑ u∈range U, ‖∑ i∈S,a i*v i u‖^2) ≤ ((S.card:ℝ)*M)^2*B := by
  have hp (u : ℕ) : ‖∑ i∈S,a i*v i u‖^2 ≤ (S.card:ℝ)*(M^2*(∑ i∈S, ‖v i u‖^2)) := by
    have h := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S (fun i => a i*v i u)) 2).trans sq_sum_le_card_mul_sum_sq
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [mul_sum]
    exact sum_le_sum fun i hi => by
      rw [norm_mul,mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ha i hi) _) (sq_nonneg _)
  have h := sum_le_sum (s:=range U) fun u _ => hp u
  simp_rw [←mul_sum] at h
  rw [sum_comm] at h
  have hi := sum_le_sum hv
  rw [sum_const,nsmul_eq_mul] at hi
  exact h.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi (sq_nonneg M))
    (Nat.cast_nonneg _)).trans_eq (by ring))

private theorem product_window_sum {ι : Type*} (K L H D u : ℕ) (S : Finset ι)
    (v : ι→ℕ→ℕ→ℕ→ℂ) : productWindow K L H D u (fun k j s => ∑ i∈S,v i k j s) =
    ∑ i∈S, productWindow K L H D u (v i) := by
  unfold productWindow
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl; intro k _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl; intro j _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl; intro s _
  split_ifs <;> simp_all

theorem chen_vaughan_shift_band : ∀ᶠ t : ℕ in atTop, ∀ q H U K L D P V : ℕ, ∀ [NeZero q],
    ∀ (a : (ZMod q)ˣ) (ξ : ℂ), ‖ξ‖=1 → ‖ξ-ZMod.stdAddChar (-(a:ZMod q))‖≤1/(t:ℝ)^6 → t≤q → q≤t^4 → H≤t^6 → U≤10*t^12 → D≤t^7 →
    t^5≤K*L → K*L≤2*t^5 → K≤2*t^4 → L≤2*t^4 →
    ∀ mask : ℕ→ℂ, (∀ d, ‖mask d‖≤1) → ∀ S : Finset ℕ, (∀ r∈S,0<r ∧ Nat.Coprime 2 r) → ∀ coeff : ℕ→ℂ, (∀ r∈S,‖coeff r‖≤121) →
    let b (k : ℕ) := (OAI.Problem337.Vaughan.typeIICoefficient P k:ℂ)
    let w (d : ℕ) := mask d*(OAI.Problem337.Vaughan.longPart V ArithmeticFunction.vonMangoldt d:ℂ)
    let F (u : ℕ) := productWindow K L H D u (fun k j s =>
      (∑ r∈S, if r∣k*(j*L+s)+2 then coeff r else 0)*b k*w (j*L+s)*ξ^((j*L+s)*k))
    (∑ u∈range U, ‖F u‖^2)≤((S.card:ℝ)*121)^2*(22000*(t:ℝ)^(47/2:ℝ)) := by
  classical
  filter_upwards [chen_shifted_vaughan_short_mean] with t ht
  intro q H U K L D P V _ a ξ hξ hclose hq hq' hH hU hD hlo hhi hK hL mask hmask S hS coeff hcoeff b w F
  let v (r k j s : ℕ) := if r∣k*(j*L+s)+2 then b k*w (j*L+s)*ξ^((j*L+s)*k) else 0
  let G (r u : ℕ) := productWindow K L H D u (v r)
  have hG (r : ℕ) (hr : r∈S) : (∑ u∈range U, ‖G r u‖^2)≤22000*(t:ℝ)^(47/2:ℝ) := by
    letI : NeZero r := ⟨(hS r hr).1.ne'⟩
    exact ht q H U K L D r P V a ξ hξ hclose (hS r hr).2 hq hq' hH hU hD hlo hhi hK hL mask hmask
  have he (u : ℕ) : F u=∑ r∈S,coeff r*G r u := by
    simp only [G,←product_window_smul,←product_window_sum]
    unfold F
    apply congrArg (productWindow K L H D u)
    funext k j s
    simp only [v,sum_mul]
    exact sum_congr rfl fun r _ => by split_ifs <;> ring
  simpa only [he] using weighted_mean_square S U coeff G 121 _ (by norm_num) hcoeff hG

private noncomputable def productOnCircle (J K L D : ℕ) (w : ℕ→ℕ→ℕ→ℂ) (n : ZMod J) : ℂ :=
  ∑ k∈Ico K (2*K),∑ j∈range D,∑ s∈range L,
    if (((j*L+s)*k:ℕ):ZMod J)=n then w k j s else 0

private theorem circle_hit_product {J H p i : ℕ} [NeZero J] (u : ZMod J)
    (hi : i<H) (hp : H≤p) (hpJ : p<J) :
    (p:ZMod J)=u+(i:ZMod J) ↔ p=u.val+i := by
  have hiJ := hi.trans_le (hp.trans hpJ.le)
  have hv := ZMod.val_natCast_of_lt hiJ
  constructor
  · intro he
    have h := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt hpJ] at h
    by_cases hn : u.val+i<J
    · rwa [ZMod.val_add_of_lt (by simpa only [hv] using hn),hv] at h
    · have hx := ZMod.val_add_val_of_le (a:=u) (b:=(i:ZMod J)) (by simpa only [hv] using le_of_not_gt hn)
      rw [hv,←h] at hx
      have := u.val_lt
      omega
  · intro h
    rw [h,Nat.cast_add,ZMod.natCast_zmod_val]

-- Placing the arithmetic support above H prevents a cyclic wrap from introducing
-- terms into the physical interval. No restriction on the target start is needed.
theorem chen_product_short_twist {J K L H D : ℕ} [NeZero J] (ω u : ZMod J)
    (w : ℕ→ℕ→ℕ→ℂ)
    (hsupp : ∀ k∈Ico K (2*K),∀ j∈range D,∀ s∈range L,
      w k j s≠0 → H≤(j*L+s)*k ∧ (j*L+s)*k<J) :
    shortTwist H ω (productOnCircle J K L D w) u = ZMod.stdAddChar (ω*u)*
      productWindow K L H D u.val (fun k j s => w k j s*ZMod.stdAddChar (-(ω*(((j*L+s)*k:ℕ):ZMod J)))) := by
  classical
  unfold shortTwist productOnCircle productWindow
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro k hk
  rw [sum_comm]
  apply sum_congr rfl; intro j hj
  rw [sum_comm]
  apply sum_congr rfl; intro s hs
  let p := (j*L+s)*k
  by_cases hz : w k j s=0
  · simp [hz]
  obtain ⟨hp,hpJ⟩ := hsupp k hk j hj s hs hz
  change (∑ i∈range H,ZMod.stdAddChar (-(ω*(i:ZMod J)))*(if (p:ZMod J)=u+(i:ZMod J) then w k j s else 0)) =
    ZMod.stdAddChar (ω*u)*(if u.val≤p ∧ p<u.val+H then w k j s*ZMod.stdAddChar (-(ω*(p:ZMod J))) else 0)
  by_cases hin : u.val≤p ∧ p<u.val+H
  · let i := p-u.val
    have hi : i<H := by dsimp only [i]; omega
    have hp' : p=u.val+i := by dsimp only [i]; omega
    have hu := (circle_hit_product u hi hp hpJ).2 hp'
    rw [sum_eq_single i,if_pos hu,if_pos hin]
    · rw [hu]
      have he : -(ω*(i:ZMod J))=ω*u+(-(ω*(u+(i:ZMod J)))) := by ring
      rw [he,AddChar.map_add_eq_mul]; ring
    · intro l hl hli
      have h : (p:ZMod J)≠u+(l:ZMod J) := by
        intro he; have := (circle_hit_product u (mem_range.mp hl) hp hpJ).1 he; omega
      simp [h]
    · exact fun h => (h (mem_range.mpr hi)).elim
  · rw [if_neg hin,mul_zero]
    apply sum_eq_zero; intro l hl
    have h : (p:ZMod J)≠u+(l:ZMod J) := by
      intro he; have := (circle_hit_product u (mem_range.mp hl) hp hpJ).1 he; have := mem_range.mp hl; omega
    simp [h]

theorem chen_product_short_twist_energy {J K L H D : ℕ} [NeZero J] (ω : ZMod J)
    (w : ℕ→ℕ→ℕ→ℂ)
    (hsupp : ∀ k∈Ico K (2*K),∀ j∈range D,∀ s∈range L,
      w k j s≠0 → H≤(j*L+s)*k ∧ (j*L+s)*k<J) :
    (∑ u : ZMod J, ‖shortTwist H ω (productOnCircle J K L D w) u‖^2) =
    ∑ u∈range J, ‖productWindow K L H D u
      (fun k j s => w k j s*(ZMod.stdAddChar (-ω))^((j*L+s)*k))‖^2 := by
  classical
  let F (u : ℕ) := ‖productWindow K L H D u
    (fun k j s => w k j s*(ZMod.stdAddChar (-ω))^((j*L+s)*k))‖^2
  have he (u : ZMod J) : ‖shortTwist H ω (productOnCircle J K L D w) u‖^2=F u.val := by
    rw [chen_product_short_twist ω u w hsupp,norm_mul]
    have hω : ‖ZMod.stdAddChar (ω*u)‖=1 := by simp [ZMod.stdAddChar_apply]
    rw [hω,one_mul]
    have hchar (p : ℕ) : ZMod.stdAddChar (-(ω*(p:ZMod J)))=(ZMod.stdAddChar (-ω))^p := by
      rw [←AddChar.map_nsmul_eq_pow,nsmul_eq_mul]; congr 1; ring
    simp only [hchar,F]
  simp_rw [he]
  change (∑ u : ZMod J,F u.val)=∑ i∈range J,F i
  let e : ZMod J ≃ Fin J := ⟨fun u => ⟨u.val,u.val_lt⟩,fun i => (i.val:ZMod J),
    fun u => ZMod.natCast_zmod_val _,fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)⟩
  exact (Equiv.sum_comp e (fun i : Fin J => F i.val)).trans (Fin.sum_univ_eq_sum_range F J)


private def productMinorCenter (t : ℕ) {J : ℕ} [NeZero J] (k : ZMod J) : Prop :=
  ∃ q : ℕ, ∃ hq : 0<q, ∃ a : (ZMod q)ˣ,
    letI : NeZero q := ⟨hq.ne'⟩
    t≤q ∧ q≤t^4 ∧ ‖ZMod.stdAddChar (-k)-ZMod.stdAddChar (-(a:ZMod q))‖≤1/(t:ℝ)^6

private noncomputable def minorProductModes (t J B : ℕ) [NeZero J] : Finset (ZMod J) := by
  classical
  exact univ.filter fun k => ∀ e∈range B, productMinorCenter t (k-(B:ZMod J)+(e:ZMod J))

-- A dyadic block of the actual shifted Vaughan sum, paired with true Chen primes.
-- The target window can begin anywhere before the end of the padded group.
theorem chen_shifted_vaughan_target_energy : ∀ᶠ t : ℕ in atTop, ∀ J H X B K L D P V N z y d₀ d₁ : ℕ,
    ∀ [NeZero J], 0<H → 0<B → 16*H*B≤J → J≤128*H*B → X+H<J →
    H≤t^6 → J≤10*t^12 → D≤t^7 → t^5≤K*L → K*L≤2*t^5 → K≤2*t^4 → L≤2*t^4 →
    H≤K*d₀ → 2*K*d₁≤J → N<(z+1)^11 →
    ∀ S : Finset ℕ, (∀ r∈S, 0<r ∧ r≤N ∧ Nat.Coprime 2 r) →
    let b (k : ℕ) := (OAI.Problem337.Vaughan.typeIICoefficient P k:ℂ)
    let mask (d : ℕ) : ℂ := if d₀≤d ∧ d<d₁ then 1 else 0
    let w (d : ℕ) := mask d*(OAI.Problem337.Vaughan.longPart V ArithmeticFunction.vonMangoldt d:ℂ)
    let v (k j s : ℕ) := (∑ r∈S, if r∣k*(j*L+s)+2 then (shiftDiv (chenDivisorInput N z y) r:ℂ) else 0)*b k*w (j*L+s)
    let f := productOnCircle J K L D v
    let g (i : ZMod J) : ℂ := if i.val∈roughChenPrimes (X/2) then 1 else 0
    let E (n : ℕ) := targetConvolution (freqPart (minorProductModes t J B) f) g (n:ZMod J)
    (H:ℝ)*(∑ n∈Icc X (X+H), ‖E n‖^2)≤2048*(J:ℝ)*((S.card:ℝ)*121)^2*(22000*(t:ℝ)^(47/2:ℝ)) := by
  classical
  filter_upwards [chen_vaughan_shift_band] with t ht
  intro J H X B K L D P V N z y d₀ d₁ _ hH₀ hB₀ hwidth hupper hX hH hJ hD hlo hhi hK hL hstart hend hcut S hS b mask w v f g E
  let A := ((S.card:ℝ)*121)^2*(22000*(t:ℝ)^(47/2:ℝ))
  let T := A/(H:ℝ)^2
  let M := univ.filter fun ω : ZMod J => ¬productMinorCenter t ω
  have hp : (0:ℝ)<H := by exact_mod_cast hH₀
  have hT : 0≤T := by dsimp only [T,A]; positivity
  have hsupp : ∀ k∈Ico K (2*K),∀ j∈range D,∀ s∈range L, v k j s≠0 →
      H≤(j*L+s)*k ∧ (j*L+s)*k<J := by
    intro k hk j _ s _ hn
    by_cases h : d₀≤j*L+s ∧ j*L+s<d₁
    · constructor
      · exact hstart.trans (by rw [Nat.mul_comm (j*L+s) k]; exact Nat.mul_le_mul (mem_Ico.mp hk).1 h.1)
      · have hk' := (mem_Ico.mp hk).2
        calc
          _ ≤ (2*K)*(j*L+s) := by rw [Nat.mul_comm (j*L+s) k]; exact Nat.mul_le_mul_right _ hk'.le
          _ < (2*K)*d₁ := Nat.mul_lt_mul_of_pos_left h.2 (by omega)
          _ ≤ _ := hend
    · exact (hn (by simp only [v,w,mask,if_neg h,zero_mul,mul_zero])).elim
  have hm (d : ℕ) : ‖mask d‖≤1 := by dsimp only [mask]; split <;> norm_num
  have hcoeff (r : ℕ) (hr : r∈S) : ‖(shiftDiv (chenDivisorInput N z y) r:ℂ)‖≤121 := by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using chen_coefficient_bounded N z y r (hS r hr).1 (hS r hr).2.1 hcut
  have hmean (ω : ZMod J) (hω : ω∉M) : (∑ u, ‖shortTwist H ω f u‖^2)≤T*(H:ℝ)^2 := by
    have hc : productMinorCenter t ω := by simpa [M] using hω
    obtain ⟨q,hq,a,hl,hh,hclose⟩ := hc
    letI : NeZero q := ⟨hq.ne'⟩
    dsimp only [T]; rw [div_mul_cancel₀ _ (pow_ne_zero _ hp.ne')]
    rw [show f=productOnCircle J K L D v from rfl,chen_product_short_twist_energy ω v hsupp]
    exact ht q H J K L D P V a (ZMod.stdAddChar (-ω)) (by simp [ZMod.stdAddChar_apply])
      hclose hl hh hH hJ hD hlo hhi hK hL mask hm S (fun r hr => ⟨(hS r hr).1,(hS r hr).2.2⟩)
      (fun r => (shiftDiv (chenDivisorInput N z y) r:ℂ)) hcoeff
  have hsep : ∀ k∈minorProductModes t J B, ∀ e∈range B, k-(B:ZMod J)+(e:ZMod J)∉M := by
    intro k hk e he
    have hh := (mem_filter.mp hk).2 e he
    simpa [M] using hh
  have hh := chen_minor_window_from_twisted_means hH₀ hB₀ hwidth hupper hX f g _ M T hT hsep hmean
  have hg : (∑ u : ZMod J, ‖g u‖^2)≤(J:ℝ) := by
    have h := sum_le_sum (s:=(univ : Finset (ZMod J))) (f:=fun u => ‖g u‖^2) (g:=fun _ => (1:ℝ)) (fun u _ => by
      change ‖g u‖^2≤1; dsimp only [g]; split <;> norm_num)
    simpa [ZMod.card] using h
  have hbnd := hh.trans (mul_le_mul_of_nonneg_left hg (by positivity))
  calc
    (H:ℝ)*(∑ n∈Icc X (X+H), ‖E n‖^2) ≤ H*(2048*H*T*J) := mul_le_mul_of_nonneg_left hbnd hp.le
    _ = _ := by dsimp only [T,A]; field_simp [hp.ne'] <;> ring

-- Dirichlet approximation puts every untreated center on an arc of denominator
-- less than 8*t^2. The width of its arc has the extra factor 1/x.den.
theorem chen_untreated_center_arc {J t : ℕ} [NeZero J] (ht : 1≤t) (k : ZMod J)
    (hk : ¬productMinorCenter t k) : ∃ x : ℚ, x.den<8*t^2 ∧
      |((-k).val:ℝ)/J-(x:ℝ)|≤1/((x.den:ℝ)*((t:ℝ)^4+1)) := by
  let θ := ((-k).val:ℝ)/J
  obtain ⟨x,hx,hden⟩ := Real.exists_rat_abs_sub_le_and_den_le θ (pow_pos ht 4)
  have hx' : |θ-(x:ℝ)|≤1/((x.den:ℝ)*((t:ℝ)^4+1)) := by
    simpa only [Nat.cast_pow,mul_comm (x.den:ℝ)] using hx
  refine ⟨x,?_,hx'⟩
  by_contra! hbig
  letI : NeZero x.den := ⟨x.den_pos.ne'⟩
  have hunit : IsUnit (x.num:ZMod x.den) := by
    have h := x.isCoprime_num_den.map (Int.castRingHom (ZMod x.den))
    apply isCoprime_zero_right.mp; simpa using h
  let a : (ZMod x.den)ˣ := -hunit.unit
  have ha : -(a:ZMod x.den)=(x.num:ZMod x.den) := by simp [a]
  have he : ZMod.stdAddChar (-(a:ZMod x.den))=RealPhase.phase (x:ℝ) := by
    rw [ha,ZMod.stdAddChar_coe,Rat.cast_def]
    unfold RealPhase.phase
    congr 1; push_cast; ring
  have hdiff : ‖RealPhase.phase θ-RealPhase.phase (x:ℝ)‖≤2*Real.pi*|θ-(x:ℝ)| := by
    have hm : RealPhase.phase θ-RealPhase.phase (x:ℝ)=(RealPhase.phase (θ-(x:ℝ))-1)*RealPhase.phase (x:ℝ) := by
      rw [sub_mul,one_mul,←RealPhase.phase_add,sub_add_cancel]
    rw [hm,norm_mul,RealPhase.norm_phase,mul_one]
    simpa using phase_close_integer (θ-(x:ℝ)) 0
  have ht₀ : (0:ℝ)<t := by exact_mod_cast ht
  have hd₀ : (0:ℝ)<x.den := by exact_mod_cast x.den_pos
  have hb : 8*(t:ℝ)^2≤x.den := by exact_mod_cast hbig
  have hlow : t≤x.den := (show t≤8*t^2 by nlinarith only [ht,Nat.mul_le_mul_left t ht]).trans hbig
  apply hk
  refine ⟨x.den,x.den_pos,a,hlow,hden,?_⟩
  rw [grid_phase,he]
  apply hdiff.trans ((mul_le_mul_of_nonneg_left hx' (by positivity)).trans ?_)
  rw [mul_one_div,div_le_div_iff₀ (by positivity) (pow_pos ht₀ 6)]
  have h := mul_le_mul_of_nonneg_right hb (show 0≤(t:ℝ)^4+1 by positivity)
  have hπ := mul_le_mul_of_nonneg_right (le_of_lt Real.pi_lt_four) (pow_nonneg ht₀.le 6)
  nlinarith only [h,hπ,sq_nonneg (t:ℝ)]

private theorem sqrt_scale_spectrum_count {t J H X : ℕ} (ht : 1≤t) (hH : t^6≤2*H)
    (hJ : J≤10*t^12) (s : ℕ) (hs : (s:ℝ)≤(t:ℝ)^(1/16:ℝ)) (E : ℕ→ℂ)
    (henergy : (H:ℝ)*(∑ n∈Icc X (X+H), ‖E n‖^2)≤2048*(J:ℝ)*((s:ℝ)*121)^2*(22000*(t:ℝ)^(47/2:ℝ))) :
    (((Icc X (X+H)).filter (fun n => (t:ℝ)^(191/16:ℝ)≤‖E n‖)).card:ℝ)≤
      (20*2048*121^2*22000:ℝ)*(t:ℝ)^(23/4:ℝ) := by
  classical
  let S := (Icc X (X+H)).filter fun n => (t:ℝ)^(191/16:ℝ)≤‖E n‖
  have hp : (0:ℝ)<t := by exact_mod_cast ht
  have hmass : (S.card:ℝ)*((t:ℝ)^(191/16:ℝ))^2≤∑ n∈Icc X (X+H),‖E n‖^2 := by
    have h := sum_le_sum (s:=S) fun n hn => pow_le_pow_left₀ (Real.rpow_nonneg hp.le _) (mem_filter.mp hn).2 2
    rw [sum_const,nsmul_eq_mul] at h
    exact h.trans (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => sq_nonneg _))
  have hH' : (t:ℝ)^6≤2*(H:ℝ) := by exact_mod_cast hH
  have hJ' : (J:ℝ)≤10*(t:ℝ)^12 := by exact_mod_cast hJ
  let C := (20*2048*121^2*22000:ℝ)
  have hfirst : (t:ℝ)^6*((S.card:ℝ)*((t:ℝ)^(191/16:ℝ))^2) ≤
      2*(2048*(10*(t:ℝ)^12)*((t:ℝ)^(1/16:ℝ)*121)^2*(22000*(t:ℝ)^(47/2:ℝ))) := calc
    _ ≤ 2*H*((S.card:ℝ)*((t:ℝ)^(191/16:ℝ))^2) := by gcongr
    _ ≤ 2*((H:ℝ)*(∑ n∈Icc X (X+H), ‖E n‖^2)) := by rw [mul_assoc]; gcongr
    _ ≤ 2*(2048*(J:ℝ)*((s:ℝ)*121)^2*(22000*(t:ℝ)^(47/2:ℝ))) := mul_le_mul_of_nonneg_left henergy (by norm_num)
    _ ≤ _ := by gcongr
  change (S.card:ℝ)≤C*(t:ℝ)^(23/4:ℝ)
  apply le_of_mul_le_mul_right (a:=(t:ℝ)^(239/8:ℝ)) _ (Real.rpow_pos_of_pos hp _)
  have hl : (S.card:ℝ)*(t:ℝ)^(239/8:ℝ)=(t:ℝ)^6*((S.card:ℝ)*((t:ℝ)^(191/16:ℝ))^2) := by
    rw [←Real.rpow_natCast ((t:ℝ)^(191/16:ℝ)) 2,←Real.rpow_mul hp.le]
    rw [mul_left_comm,←Real.rpow_natCast (t:ℝ) 6,←Real.rpow_add hp]; norm_num
  have hr : 2*(2048*(10*(t:ℝ)^12)*((t:ℝ)^(1/16:ℝ)*121)^2*(22000*(t:ℝ)^(47/2:ℝ))) =
      C*(t:ℝ)^(23/4:ℝ)*(t:ℝ)^(239/8:ℝ) := by
    rw [mul_pow,←Real.rpow_natCast ((t:ℝ)^(1/16:ℝ)) 2,←Real.rpow_mul hp.le]
    calc
      _ = C*((t:ℝ)^12*(t:ℝ)^(1/16*(2:ℕ):ℝ)*(t:ℝ)^(47/2:ℝ)) := by dsimp only [C]; ring
      _ = _ := by
        conv_rhs => rw [mul_assoc,←Real.rpow_add hp]
        rw [←Real.rpow_natCast (t:ℝ) 12,←Real.rpow_add hp,←Real.rpow_add hp]; norm_num
  exact hl.le.trans (hfirst.trans hr.le)

-- This uses the genuine coefficients of all odd shifted divisors up to R.
theorem chen_shifted_vaughan_target_count : ∀ᶠ t : ℕ in atTop, ∀ J H X B K L D P V N z y d₀ d₁ R : ℕ,
    ∀ [NeZero J], 0<H → 0<B → 16*H*B≤J → J≤128*H*B → X+H<J →
    t^6≤2*H → H≤t^6 → J≤10*t^12 → D≤t^7 → t^5≤K*L → K*L≤2*t^5 → K≤2*t^4 → L≤2*t^4 →
    H≤K*d₀ → 2*K*d₁≤J → N<(z+1)^11 → R≤N → (R:ℝ)≤(t:ℝ)^(1/16:ℝ) →
    let S := (Icc 1 R).filter fun r => Nat.Coprime 2 r
    let b (k : ℕ) := (OAI.Problem337.Vaughan.typeIICoefficient P k:ℂ)
    let mask (d : ℕ) : ℂ := if d₀≤d ∧ d<d₁ then 1 else 0
    let w (d : ℕ) := mask d*(OAI.Problem337.Vaughan.longPart V ArithmeticFunction.vonMangoldt d:ℂ)
    let v (k j s : ℕ) := (∑ r∈S, if r∣k*(j*L+s)+2 then (shiftDiv (chenDivisorInput N z y) r:ℂ) else 0)*b k*w (j*L+s)
    let f := productOnCircle J K L D v
    let g (i : ZMod J) : ℂ := if i.val∈roughChenPrimes (X/2) then 1 else 0
    let E (n : ℕ) := targetConvolution (freqPart (minorProductModes t J B) f) g (n:ZMod J)
    (((Icc X (X+H)).filter (fun n => (t:ℝ)^(191/16:ℝ)≤‖E n‖)).card:ℝ)≤
      (20*2048*121^2*22000:ℝ)*(t:ℝ)^(23/4:ℝ) := by
  classical
  filter_upwards [chen_shifted_vaughan_target_energy,eventually_ge_atTop (1:ℕ)] with t henergy ht
  intro J H X B K L D P V N z y d₀ d₁ R _ hH₀ hB₀ hwidth hupper hX hHL hH hJ hD hlo hhi hK hL hstart hend hcut hRN hR S b mask w v f g E
  have hS (r : ℕ) (hr : r∈S) : 0<r ∧ r≤N ∧ Nat.Coprime 2 r := by
    obtain ⟨hr,hc⟩ := mem_filter.mp hr
    exact ⟨(mem_Icc.mp hr).1,((mem_Icc.mp hr).2.trans hRN),hc⟩
  have hc : S.card≤R := (card_le_card (filter_subset ..)).trans_eq (by simp [Nat.card_Icc])
  exact sqrt_scale_spectrum_count ht hHL hJ S.card ((show (S.card:ℝ)≤R by exact_mod_cast hc).trans hR) E
    (henergy J H X B K L D P V N z y d₀ d₁ hH₀ hB₀ hwidth hupper hX hH hJ hD hlo hhi hK hL hstart hend hcut S hS)

private def aboveHyperbolaCut (M n : ℕ) := n.divisorsAntidiagonal.filter fun p => M<p.1 ∧ M<p.2

private theorem sqrt_divisor_split {M n : ℕ} (hn : M^2<n) :
    n.divisors.card = 2*(n.divisors.filter (fun d => d≤M)).card+(aboveHyperbolaCut M n).card := by
  classical
  let P := n.divisorsAntidiagonal
  have hpt (p : ℕ×ℕ) (hp : p∈P) : (1:ℕ)=(if p.1≤M then 1 else 0)+(if p.2≤M then 1 else 0)+
      (if M<p.1 ∧ M<p.2 then 1 else 0) := by
    have he := (Nat.mem_divisorsAntidiagonal.mp hp).1
    have hnot : ¬(p.1≤M ∧ p.2≤M) := by
      rintro ⟨h₁,h₂⟩
      have h := Nat.mul_le_mul h₁ h₂
      nlinarith only [he,h,hn]
    split_ifs <;> omega
  have h := sum_congr rfl hpt
  have hleft : (∑ p∈P, if p.1≤M then 1 else 0)=(n.divisors.filter (fun d => d≤M)).card := by
    rw [Nat.sum_divisorsAntidiagonal (fun a _ => if a≤M then (1:ℕ) else 0),←sum_filter]; simp
  have hright : (∑ p∈P, if p.2≤M then 1 else 0)=(n.divisors.filter (fun d => d≤M)).card := by
    rw [Nat.sum_divisorsAntidiagonal' (fun _ a => if a≤M then (1:ℕ) else 0),←sum_filter]; simp
  have hcard : P.card=n.divisors.card := by
    dsimp only [P]; rw [←Nat.map_div_right_divisors,card_map]
  simp only [sum_const,smul_eq_mul,mul_one,hcard,sum_add_distrib,hleft,hright] at h
  rw [←sum_filter] at h
  simpa [aboveHyperbolaCut,P,two_mul] using h

-- Across the whole physical window, both large factors lie in an interval of length B+1.
private theorem sqrt_divisor_error_sum (u H B : ℕ) (hH : H≤B*u.sqrt) :
    (∑ n∈Ioc u (u+H), (aboveHyperbolaCut u.sqrt n).card)≤(B+1)^2 := by
  classical
  let M := u.sqrt
  let I := Ioc u (u+H)
  let P := I.biUnion (aboveHyperbolaCut M)
  have hdis : (↑I : Set ℕ).PairwiseDisjoint (aboveHyperbolaCut M) := by
    intro n hn m hm hne
    refine disjoint_left.mpr ?_
    intro p hp hp'
    exact hne ((Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp hp).1).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp hp').1).1)
  change (∑ n∈I,(aboveHyperbolaCut M n).card)≤_
  rw [←card_biUnion hdis]
  let J := Ioc M (M+B+1)
  have hu : u<(M+1)^2 := Nat.lt_succ_sqrt' u
  have hH' : H≤B*M := hH
  have hpbound (x y : ℕ) (hx : M<x) (hy : M<y) (hh : x*y≤u+H) : x≤M+B+1 := by
    by_contra! hno
    have h := Nat.mul_le_mul (show M+B+2≤x by omega) (show M+1≤y by omega)
    nlinarith only [h,hh,hH',hu]
  have hsub : P⊆J×ˢJ := by
    intro p hp
    obtain ⟨n,hn,hp⟩ := mem_biUnion.mp hp
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp hp).2
    have h := ((Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp hp).1).1.le).trans (mem_Ioc.mp hn).2
    exact mem_product.mpr ⟨mem_Ioc.mpr ⟨h₁,hpbound _ _ h₁ h₂ h⟩,
      mem_Ioc.mpr ⟨h₂,hpbound _ _ h₂ h₁ (by simpa only [Nat.mul_comm] using h)⟩⟩
  exact (card_le_card hsub).trans_eq (by simp [J,Nat.card_Ioc,show M+B+1-M=B+1 by omega,pow_two])

-- For arbitrary bounded weights, including the full signed Chen shift and any phase,
-- the moving square-root cutoff has a bounded total error when H is on square-root scale.
theorem chen_divisor_hyperbola_short (u H B : ℕ) (hH : H≤B*u.sqrt) (f : ℕ→ℂ)
    (W : ℝ) (hW : 0≤W) (hf : ∀ n∈Ioc u (u+H), ‖f n‖≤W) :
    ‖(∑ n∈Ioc u (u+H),f n*(n.divisors.card:ℂ))-
      2*(∑ n∈Ioc u (u+H),f n*((n.divisors.filter (fun d => d≤u.sqrt)).card:ℂ))‖≤W*(B+1:ℝ)^2 := by
  classical
  let S := Ioc u (u+H)
  let M := u.sqrt
  have he : (∑ n∈S,f n*(n.divisors.card:ℂ))-2*(∑ n∈S,f n*((n.divisors.filter (fun d => d≤M)).card:ℂ))=
      ∑ n∈S,f n*((aboveHyperbolaCut M n).card:ℂ) := by
    rw [mul_sum,←sum_sub_distrib]
    apply sum_congr rfl; intro n hn
    have hp := (Nat.sqrt_le' u).trans_lt (mem_Ioc.mp hn).1
    rw [sqrt_divisor_split hp,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]; ring
  change ‖(∑ n∈S,_)-2*∑ n∈S,_‖≤_
  rw [he]
  apply (norm_sum_le _ _).trans
  have h := sum_le_sum (s:=S) (fun n hn => mul_le_mul_of_nonneg_right (hf n hn) (Nat.cast_nonneg (aboveHyperbolaCut M n).card (α:=ℝ)))
  simp only [norm_mul,Complex.norm_natCast]
  apply h.trans
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ hW
  exact_mod_cast sqrt_divisor_error_sum u H B hH

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta in
private noncomputable def hbShort (y : ℕ) := OAI.Problem337.Vaughan.shortPart y (μ : ArithmeticFunction ℝ)

private theorem below_convolution (A B : ℕ) (f g : ArithmeticFunction ℝ)
    (hf : ∀ n<A, f n=0) (hg : ∀ n<B, g n=0) (n : ℕ) (hn : n<A*B) : (f*g) n=0 := by
  rw [ArithmeticFunction.mul_apply]
  apply sum_eq_zero; intro p hp
  have he := (Nat.mem_divisorsAntidiagonal.mp hp).1
  by_cases h : p.1<A
  · rw [hf _ h,zero_mul]
  · have h' : p.2<B := by
      by_contra! hh
      have := Nat.mul_le_mul (le_of_not_gt h) hh
      omega
    rw [hg _ h',mul_zero]

-- Third-order finite Heath--Brown identity, specialized to the square-root scale.
-- The support proof uses the long/short split from the verified DeepPrimeMovingDiagonal.
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta in
theorem chen_third_heath_brown (y n : ℕ) (hn : n<(y+1)^3) :
    let A := hbShort y
    let Z := (ζ : ArithmeticFunction ℝ)
    let L := ArithmeticFunction.log
    ArithmeticFunction.vonMangoldt n =
      3*(A*L) n-3*(A^2*Z*L) n+(A^3*Z^2*L) n := by
  intro A Z L
  let E : ArithmeticFunction ℝ := 1-A*Z
  let vm := ArithmeticFunction.vonMangoldt
  have heq : E=OAI.Problem337.Vaughan.longPart y (μ : ArithmeticFunction ℝ)*Z := by
    rw [OAI.Problem337.Vaughan.longPart_eq_sub_shortPart,sub_mul]
    change 1-A*Z=(μ : ArithmeticFunction ℝ)*(ζ : ArithmeticFunction ℝ)-A*Z
    rw [ArithmeticFunction.coe_moebius_mul_coe_zeta]
  have he (m : ℕ) (hm : m<y+1) : E m=0 := by
    rw [heq]
    exact OAI.Problem337.Vaughan.longPart_mul_eq_zero_of_le _ _ _ _ (by omega)
  have htwo (m : ℕ) (hm : m<(y+1)^2) : (E^2) m=0 := by
    rw [pow_two]; exact below_convolution _ _ _ _ he he m (by simpa only [pow_two] using hm)
  have hthree (m : ℕ) (hm : m<(y+1)^3) : (E^3) m=0 := by
    rw [pow_succ]; exact below_convolution _ _ _ _ htwo he m (by simpa only [pow_succ (y+1) 2] using hm)
  have hzero : (E^3*vm) n=0 := below_convolution ((y+1)^3) 1 _ _ hthree
    (fun m hm => by
      have h : m=0 := by omega
      rw [h]; exact vm.map_zero) n (by simpa using hn)
  have hlog : Z*vm=L := ArithmeticFunction.zeta_mul_vonMangoldt
  have hpoly : vm-(3 • (A*L)-3 • (A^2*Z*L)+A^3*Z^2*L)=E^3*vm := by
    rw [←hlog]; dsimp only [E]; simp only [nsmul_eq_mul]; ring
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n) hpoly
  change vm n-((3 • (A*L)-3 • (A^2*Z*L)+A^3*Z^2*L) n)=(E^3*vm) n at h
  rw [hzero] at h
  simp only [three_nsmul] at h
  change vm n-(((A*L) n+((A*L) n+(A*L) n))-((A^2*Z*L) n+((A^2*Z*L) n+(A^2*Z*L) n))+(A^3*Z^2*L) n)=0 at h
  change vm n=_
  linarith only [h]

-- For a nonzero term of ambient size at most t^12, either some group of
-- factors has product in [t,t^4], or at most two factors exceed t^4 and
-- the entire product of the remaining factors is smaller than t.
theorem chen_heath_brown_groups {ι : Type*} (S : Finset ι) (v : ι→ℕ) (t : ℕ)
    (ht : 2≤t) (hv : ∀ i∈S, 0<v i) (hsize : (∏ i∈S,v i)≤t^12) :
    (∃ I⊆S, t≤∏ i∈I,v i ∧ (∏ i∈I,v i)≤t^4) ∨
    ((∏ i∈S.filter (fun i => v i≤t^4),v i)<t ∧ (S.filter (fun i => t^4<v i)).card≤2) := by
  classical
  by_cases hex : ∃ I⊆S, t≤∏ i∈I,v i ∧ (∏ i∈I,v i)≤t^4
  · exact Or.inl hex
  refine Or.inr ⟨?_,?_⟩
  · let F := S.filter fun i => v i≤t^4
    have hind : ∀ I⊆F, (∏ i∈I,v i)<t := by
      intro I
      induction I using Finset.induction_on with
      | empty => intro _; simp; omega
      | @insert a I ha ih =>
        intro hsub
        have h := ih (fun i hi => hsub (mem_insert_of_mem hi))
        have haf := hsub (mem_insert_self a I)
        obtain ⟨has,ha₄⟩ := mem_filter.mp haf
        have hat : v a<t := by
          by_contra! hge
          exact hex ⟨{a},singleton_subset_iff.mpr has,by simpa using hge,by simpa using ha₄⟩
        rw [prod_insert ha]
        by_contra! hge
        have hhi := (Nat.mul_le_mul hat.le h.le).trans (show t*t≤t^4 by
          rw [←pow_two]; exact Nat.pow_le_pow_right (by omega) (by decide))
        exact hex ⟨insert a I,hsub.trans (filter_subset ..),by simpa only [prod_insert ha] using hge,
          by simpa only [prod_insert ha] using hhi⟩
    exact hind F (Subset.rfl)
  · let P := S.filter fun i => t^4<v i
    have hp : (t^4+1)^P.card≤∏ i∈P,v i := by
      rw [←Finset.prod_const (s:=P) (t^4+1)]
      exact prod_le_prod' (fun i hi => (mem_filter.mp hi).2)
    have hs : (∏ i∈P,v i)≤∏ i∈S,v i := prod_le_prod_of_subset_of_one_le (filter_subset ..) fun i hi _ => hv i hi
    by_contra! hlarge
    have hthree : (t^4+1)^3≤(t^4+1)^P.card := Nat.pow_le_pow_right (by positivity) hlarge
    have hlt : t^12<(t^4+1)^3 := calc
      t^12 = (t^4)^3 := by ring
      _ < _ := Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide)
    exact (not_lt_of_ge (hthree.trans (hp.trans (hs.trans hsize)))) hlt

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry in
private noncomputable def cutoffEnvelope (q : ℕ) [NeZero q] (v : ZMod q) : ℝ :=
  if v=0 then q else (q:ℝ)*((v.val:ℝ)⁻¹+((q-v.val:ℕ):ℝ)⁻¹)

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry in
private theorem cutoff_envelope_norm (q c : ℕ) [NeZero q] (h : c≤q) (m : ZMod q) :
    ‖intervalFourier q 0 c m‖≤cutoffEnvelope q m := by
  by_cases hm : m=0
  · simpa only [cutoffEnvelope,if_pos hm] using (intervalFourier_norm_le_length 0 c m).trans (show (c:ℝ)≤q by exact_mod_cast h)
  · have hpos : 0 < m.val := Nat.pos_of_ne_zero (fun he => hm (by rw [←ZMod.natCast_zmod_val m,he,Nat.cast_zero]))
    simpa only [cutoffEnvelope,if_neg hm,ZMod.natCast_zmod_val] using intervalFourier_norm_le_reciprocals 0 c m.val hpos m.val_lt

private theorem cutoff_envelope_sum (q : ℕ) [NeZero q] :
    (∑ m : ZMod q,cutoffEnvelope q m)≤q*(1+2*(harmonic q:ℝ)) := by
  let e : ZMod q ≃ Fin q := ⟨fun m => ⟨m.val,m.val_lt⟩,fun i => (i.val:ZMod q),
    fun m => ZMod.natCast_zmod_val _,fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)⟩
  have he : (∑ m : ZMod q,cutoffEnvelope q m)=∑ k∈range q,cutoffEnvelope q (k:ZMod q) := calc
    _ = ∑ i : Fin q,cutoffEnvelope q (i.val:ZMod q) := by
      have h := Equiv.sum_comp e (fun i : Fin q => cutoffEnvelope q (i.val:ZMod q))
      change (∑ m : ZMod q,cutoffEnvelope q (m.val:ZMod q))=_ at h
      simpa only [ZMod.natCast_zmod_val] using h
    _ = _ := Fin.sum_univ_eq_sum_range (fun k : ℕ => cutoffEnvelope q (k:ZMod q)) q
  rw [he,Finset.sum_range_eq_add_Ico _ (NeZero.pos q)]
  have hpos (k : ℕ) (hk : k∈Ico 1 q) : (k:ZMod q)≠0 := by
    intro h; have he := congrArg ZMod.val h
    simp only [ZMod.val_natCast_of_lt (mem_Ico.mp hk).2,ZMod.val_zero] at he
    have := (mem_Ico.mp hk).1; omega
  have hf : (∑ k∈Ico 1 q,cutoffEnvelope q (k:ZMod q))=q*(2*∑ k∈Ico 1 q,(k:ℝ)⁻¹) := calc
    _ = ∑ k∈Ico 1 q,(q:ℝ)*((k:ℝ)⁻¹+((q-k:ℕ):ℝ)⁻¹) := sum_congr rfl fun k hk => by
      simp only [cutoffEnvelope,if_neg (hpos k hk),ZMod.val_natCast_of_lt (mem_Ico.mp hk).2]
    _ = _ := by
      rw [←mul_sum,sum_add_distrib,sum_Ico_reflect (fun n : ℕ => (n:ℝ)⁻¹) 1 (m:=q) (n:=q) (by omega)]
      simp only [Nat.add_sub_cancel_left,Nat.add_sub_cancel_right]; ring
  rw [hf]
  have h : (∑ k∈Ico 1 q,(k:ℝ)⁻¹)≤(harmonic q:ℝ) := by
    rw [harmonic_eq_sum_Icc,Rat.cast_sum]
    simp only [Rat.cast_inv,Rat.cast_natCast]
    exact sum_le_sum_of_subset_of_nonneg (fun k hk => mem_Icc.mpr ⟨(mem_Ico.mp hk).1,(mem_Ico.mp hk).2.le⟩) (fun _ _ _ => by positivity)
  simp only [Nat.cast_zero,cutoffEnvelope,if_true]
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg q (α:=ℝ))]

-- The truncation in the divisor variable can depend arbitrarily on the start u.
-- Fourier completion in the divisor variable costs the square of one logarithm.
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry in
theorem chen_varying_divisor_cut (q U : ℕ) [NeZero q] (c : ℕ→ℕ) (hc : ∀ u,c u≤q)
    (Y : ℕ→ZMod q→ℂ) (B : ℝ) (hB : 0≤B)
    (hy : ∀ h : ZMod q, (∑ u∈range U, ‖ZMod.dft (Y u) h‖^2)≤B) :
    (∑ u∈range U, ‖∑ j∈range (c u),Y u (j:ZMod q)‖^2) ≤ (1+2*(harmonic q:ℝ))^2*B := by
  classical
  let L := (q:ℝ)*(1+2*(harmonic q:ℝ))
  let A := cutoffEnvelope q
  let F (u : ℕ) := ∑ j∈range (c u),Y u (j:ZMod q)
  have hA (m : ZMod q) : 0≤A m := (norm_nonneg _).trans (cutoff_envelope_norm q 0 (Nat.zero_le _) m)
  have hL := (sum_nonneg (s:=univ) (fun m _ => hA m)).trans (cutoff_envelope_sum q)
  have he (u : ℕ) : (q:ℂ)*F u=∑ m : ZMod q,intervalFourier q 0 (c u) m*ZMod.dft (Y u) m := by
    have h (j : ℕ) : (q:ℂ)*Y u (j:ZMod q)=∑ m : ZMod q,ZMod.stdAddChar (m*(j:ZMod q))*ZMod.dft (Y u) m := by
      have hh := congrFun (ZMod.dft.symm_apply_apply (Y u)) (j:ZMod q)
      simp only [ZMod.invDFT_apply,smul_eq_mul] at hh
      rw [←hh,mul_inv_cancel_left₀ (by exact_mod_cast NeZero.ne q)]
    dsimp only [F]; rw [mul_sum]; simp_rw [h]; rw [sum_comm]
    apply sum_congr rfl; intro m _
    simp only [intervalFourier,Int.cast_zero,zero_add,sum_mul]
  have hpt (u : ℕ) : (q:ℝ)^2*‖F u‖^2≤L*(∑ m : ZMod q,A m*‖ZMod.dft (Y u) m‖^2) := by
    have h := norm_sum_le (univ : Finset (ZMod q)) (fun m => intervalFourier q 0 (c u) m*ZMod.dft (Y u) m)
    rw [←he,norm_mul,Complex.norm_natCast] at h
    simp only [norm_mul] at h
    have hh := h.trans (sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (cutoff_envelope_norm q (c u) (hc _) m) (norm_nonneg _))
    have hcs := sum_mul_sq_le_sq_mul_sq (univ:Finset (ZMod q)) (fun m => Real.sqrt (A m))
      (fun m => Real.sqrt (A m)*‖ZMod.dft (Y u) m‖)
    simp only [mul_pow,Real.sq_sqrt (hA _),←mul_assoc,Real.mul_self_sqrt (hA _)] at hcs
    have hb := (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) hh 2).trans hcs
    rw [mul_pow] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (cutoff_envelope_sum q) (sum_nonneg fun m _ => mul_nonneg (hA m) (sq_nonneg _)))
  have h := sum_le_sum (s:=range U) fun u _ => hpt u
  rw [←mul_sum,←mul_sum,sum_comm] at h
  have hh := sum_le_sum (s:=(univ:Finset (ZMod q))) fun m _ => mul_le_mul_of_nonneg_left (hy m) (hA m)
  simp_rw [←mul_sum] at h
  rw [←sum_mul] at hh
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  apply le_of_mul_le_mul_left (a:=(q:ℝ)^2) _ (sq_pos_of_pos hq)
  apply h.trans ((mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_right (cutoff_envelope_sum q) hB)) hL).trans_eq ?_)
  ring

-- Raising to the small denominator kills its phase. A nontrivial q-th root
-- remains and is separated from one by at least 4/q, even for composite q.
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry in
private theorem rational_twist_gap (q : ℕ) [NeZero q] (a : (ZMod q)ˣ) (r : ℚ) (hr : r.den<q)
    (ξ : ℂ) (hξ : ‖ξ‖=1) (hclose : (q:ℝ)*r.den*‖ξ-ZMod.stdAddChar (-(a:ZMod q))‖≤1) :
    2≤(q:ℝ)*r.den*‖ξ*bvExp (r:ℝ)-1‖ := by
  let ζ := ZMod.stdAddChar (-(a:ZMod q))
  let v : ZMod q := (r.den:ZMod q)*(-(a:ZMod q))
  have hd : (r.den:ZMod q)≠0 := fun h => (Nat.not_dvd_of_pos_of_lt r.den_pos hr) ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hv : v≠0 := by
    intro h
    apply hd
    apply (Units.mul_left_eq_zero a).mp
    exact neg_eq_zero.mp (by simpa only [v,mul_neg] using h)
  have hv₁ : 1≤v.val := Nat.pos_of_ne_zero (fun h => hv (by rw [←ZMod.natCast_zmod_val v,h,Nat.cast_zero]))
  have hmin : (1:ℝ) ≤ min (v.val:ℝ) ((q:ℝ)-v.val) := le_min (by exact_mod_cast hv₁) (by
    have hh : (v.val:ℝ)+1≤q := by exact_mod_cast v.val_lt
    linarith)
  have hvnorm := stdAddChar_sub_one_lower v.val v.val_lt.le
  rw [ZMod.natCast_zmod_val] at hvnorm
  have hZ : ζ^r.den=ZMod.stdAddChar v := by
    change ZMod.stdAddChar _ ^ _ = _
    rw [←AddChar.map_nsmul_eq_pow,nsmul_eq_mul]
  have he : (bvExp (r:ℝ))^r.den=1 := by
    rw [←bvExp_nat_mul,Rat.cast_def,show (r.den:ℝ)*((r.num:ℝ)/r.den)=(r.num:ℝ) by field_simp]
    exact bvExp_int _
  have hζ : ‖ζ‖=1 := by simp [ζ,ZMod.stdAddChar_apply]
  have hunit : ‖ξ*bvExp (r:ℝ)‖=1 := by rw [norm_mul,hξ,norm_bvExp,mul_one]
  have h₁ := unit_powers_lipschitz ζ ξ hζ hξ r.den
  rw [norm_sub_rev ζ ξ] at h₁
  have h₂ := unit_powers_lipschitz (ξ*bvExp (r:ℝ)) 1 hunit norm_one r.den
  rw [mul_pow,he,mul_one,one_pow] at h₂
  have htri := norm_add_le (ζ^r.den-ξ^r.den) (ξ^r.den-1)
  rw [sub_add_sub_cancel] at htri
  have h := mul_le_mul_of_nonneg_left (htri.trans (add_le_add h₁ h₂)) (Nat.cast_nonneg q (α:=ℝ))
  rw [hZ] at h
  change (q:ℝ)*r.den*‖ξ-ζ‖≤1 at hclose
  linarith only [hmin,hvnorm,h,hclose]

private theorem power_center_twist_gap (t q : ℕ) [NeZero q] (a : (ZMod q)ˣ) (r : ℚ)
    (ht : 0<t) (hq : t≤q) (hq' : q≤t^4) (hr : r.den<t) (ξ : ℂ) (hξ : ‖ξ‖=1)
    (hclose : ‖ξ-ZMod.stdAddChar (-(a:ZMod q))‖≤1/(t:ℝ)^6) :
    2≤(q:ℝ)*r.den*‖ξ*bvExp (r:ℝ)-1‖ := by
  apply rational_twist_gap q a r (hr.trans_le hq) ξ hξ
  have hp : (0:ℝ)<t := by exact_mod_cast ht
  have ht₁ : (1:ℝ)≤t := by exact_mod_cast ht
  calc
    _ ≤ (t:ℝ)^4*(t:ℝ)^2*(1/t^6) := by
      gcongr
      · exact_mod_cast hq'
      · have h : (r.den:ℝ)≤t := by exact_mod_cast hr.le
        exact h.trans ((by simpa using pow_le_pow_right₀ ht₁ (show 1≤2 by decide)))
    _ = 1 := by field_simp [hp.ne'] <;> ring

private theorem sixth_root_window_scales (T H : ℕ) (h : (max 10 T)^6≤H) :
    let t := Nat.nthRoot 6 H+1
    T≤t ∧ H≤t^6 ∧ t^6≤2*H ∧ 0<H/4 ∧ 16*H*(H/4)≤4*H^2 ∧
      4*H^2≤128*H*(H/4) ∧ 4*H^2≤10*t^12 := by
  intro t
  let s := Nat.nthRoot 6 H
  have hs : max 10 T ≤ s := (Nat.le_nthRoot_iff (by decide : 6≠0)).2 h
  have hs₀ : 10 ≤ s := (le_max_left ..).trans hs
  have hs₁ : T ≤ s := (le_max_right ..).trans hs
  have hsH : s^6≤H := Nat.pow_nthRoot_le_iff.mpr (Or.inl (by decide))
  have hHt : H≤t^6 := (Nat.lt_pow_nthRoot_add_one (by decide : 6≠0) H).le
  have hH : 4≤H := by
    have hlo := Nat.pow_le_pow_left hs₀ 6
    norm_num at hlo
    omega
  have hpow := Nat.pow_le_pow_left (show 10*(s+1)≤11*s by omega) 6
  rw [Nat.mul_pow,Nat.mul_pow] at hpow
  norm_num only [Nat.reducePow] at hpow
  have ht : t^6≤2*H := by change (s+1)^6≤2*H; omega
  refine ⟨by change T ≤ s+1; omega,hHt,ht,by omega,?_,?_,?_⟩
  · have hb := Nat.mul_le_mul_left (4*H) (show 4*(H/4)≤H by omega)
    nlinarith only [hb]
  · have hb := Nat.mul_le_mul_left (4*H) (show H≤32*(H/4) by omega)
    nlinarith only [hb]
  · have hh := Nat.pow_le_pow_left hHt 2
    nlinarith only [hh]

private theorem available_product_block (t K : ℕ) (ht : 2≤t) (hk : t≤K) (hK : K≤2*t^4) :
    let L := t^5/K+1
    t^5≤K*L ∧ K*L≤2*t^5 ∧ L≤2*t^4 := by
  intro L
  have ht₀ : 0<t := by omega
  have hk₀ : 0<K := by omega
  have h₁ := Nat.mod_add_div (t^5) K
  have h₂ := Nat.mod_lt (t^5) hk₀
  have he : K*L=K*(t^5/K)+K := by dsimp only [L]; ring
  have hK' : K≤t^5 := hK.trans (calc 2*t^4 ≤ t*t^4 := Nat.mul_le_mul_right _ ht
                                    _ = _ := by ring)
  have hd : t^5/K≤t^4 := (Nat.div_le_div_left hk ht₀).trans_eq (by rw [show t^5=t^4*t by ring,Nat.mul_div_cancel _ ht₀])
  have hpos := pow_pos ht₀ 4
  exact ⟨by omega,by omega,by dsimp only [L]; omega⟩

private theorem absorb_square_block_constants (C : ℝ) (hC : 0≤C) : ∀ᶠ H : ℕ in atTop,
    ∀ t : ℕ, t^6≤2*H → C*(t:ℝ)^(23/4:ℝ)≤(H:ℝ)^(47/48:ℝ) := by
  have hlarge := ((tendsto_rpow_atTop (show (0:ℝ)<1/48 by norm_num)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (2*C)
  filter_upwards [hlarge,eventually_ge_atTop (1:ℕ)] with H hH hHp
  intro t ht
  have hp : (0:ℝ)<H := by exact_mod_cast hHp
  have he : (t:ℝ)^(23/4:ℝ)=((t:ℝ)^6)^(23/24:ℝ) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg t)]; norm_num
  have hm : (2:ℝ)^(23/24:ℝ)≤2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (by norm_num : (23/24:ℝ)≤1)
  calc
    _ ≤ C*(2*(H:ℝ))^(23/24:ℝ) := by rw [he]; gcongr; exact_mod_cast ht
    _ = C*(2:ℝ)^(23/24:ℝ)*(H:ℝ)^(23/24:ℝ) := by rw [Real.mul_rpow (by norm_num) hp.le,mul_assoc]
    _ ≤ (2*C)*(H:ℝ)^(23/24:ℝ) := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hm hC).trans_eq (mul_comm ..)) (by positivity)
    _ ≤ (H:ℝ)^(1/48:ℝ)*(H:ℝ)^(23/24:ℝ) := mul_le_mul_of_nonneg_right hH (by positivity)
    _ = _ := by rw [←Real.rpow_add hp]; norm_num

-- The block parameters can be chosen for every target window, including a window
-- exactly at the square-root endpoint. The right side is a bare power of H.
theorem chen_vaughan_every_window : ∀ᶠ H : ℕ in atTop, ∀ X K P V N z y d₀ d₁ R : ℕ,
    X≤H^2 → H≤X →
    let t := Nat.nthRoot 6 H+1
    let L := t^5/K+1
    let J := 4*H^2
    ∀ [NeZero J], t≤K → K≤2*t^4 → H≤K*d₀ → 2*K*d₁≤J →
    N<(z+1)^11 → R≤N → (R:ℝ)≤(t:ℝ)^(1/16:ℝ) →
    let S := (Icc 1 R).filter fun r => Nat.Coprime 2 r
    let b (k : ℕ) := (OAI.Problem337.Vaughan.typeIICoefficient P k:ℂ)
    let w (d : ℕ) := (if d₀≤d ∧ d<d₁ then (1:ℂ) else 0)*
      (OAI.Problem337.Vaughan.longPart V ArithmeticFunction.vonMangoldt d:ℂ)
    let v (k j s : ℕ) := (∑ r∈S, if r∣k*(j*L+s)+2 then (shiftDiv (chenDivisorInput N z y) r:ℂ) else 0)*b k*w (j*L+s)
    let f := productOnCircle J K L (t^7) v
    let g (i : ZMod J) : ℂ := if i.val∈roughChenPrimes (X/2) then 1 else 0
    let E (n : ℕ) := targetConvolution (freqPart (minorProductModes t J (H/4)) f) g (n:ZMod J)
    (((Icc X (X+H)).filter (fun n => (t:ℝ)^(191/16:ℝ)≤‖E n‖)).card:ℝ)≤(H:ℝ)^(47/48:ℝ) := by
  classical
  obtain ⟨T,hT⟩ := eventually_atTop.mp chen_shifted_vaughan_target_count
  let C := (20*2048*121^2*22000:ℝ)
  filter_upwards [eventually_ge_atTop ((max 10 (max 2 T))^6),absorb_square_block_constants C (by dsimp [C]; positivity)] with H hlarge hbudget
  intro X K P V N z y d₀ d₁ R hX _ t L J _ hk hK hstart hend hcut hRN hR S b w v f g E
  obtain ⟨ht,hHt,htH,hB,hwidth,hupper,hJ⟩ := sixth_root_window_scales (max 2 T) H hlarge
  have ht' : max 2 T≤t := ht
  obtain ⟨hl,hh,hL⟩ := available_product_block t K ((le_max_left ..).trans ht') hk hK
  have hHp : 0<H := by omega
  have hx : X+H<J := by
    have h := Nat.mul_le_mul_left H (show 1≤H by omega)
    dsimp only [J]
    nlinarith only [hX,hHp,h]
  exact (hT t ((le_max_right ..).trans ht') J H X (H/4) K L (t^7) P V N z y d₀ d₁ R
    hHp hB hwidth hupper hx htH hHt hJ le_rfl hl hh hK hL hstart hend hcut hRN hR).trans (hbudget t htH)


private theorem backward_projection_formula (S : Finset ℚ) (M n H : ℕ) (hH : H ≤ n+1)
    (a b : ℕ→ℂ) (ξ : ℂ) :
    (∑ i : Fin H, ξ^i.val*jointProjection S M a b (n-i.val)) =
      ∑ r∈S,jointCoefficient M a b r*(∑ i : Fin H, ξ^i.val*bvExp ((i.val:ℝ)*(r:ℝ)))*
        bvExp (-(n:ℝ)*(r:ℝ)) := by
  unfold jointProjection
  simp_rw [mul_sum]
  rw [sum_comm]; apply sum_congr rfl; intro r _
  rw [sum_mul]; apply sum_congr rfl; intro i _
  have hin : i.val ≤ n := by have := i.isLt; omega
  rw [Nat.cast_sub hin,show -((n:ℝ)-i.val)*(r:ℝ)=(i.val:ℝ)*(r:ℝ)+(-(n:ℝ)*(r:ℝ)) by ring,bvExp_add]
  ring

-- The averaging variable is the start of a summand interval. The center ξ is
-- fixed for every start and the denominator bound is measured against U*H.
private theorem backward_band_mean (A U H M R Q : ℕ) (a b : ℕ→ℂ) (ξ : ℂ) (hξ : ‖ξ‖=1)
    (hHA : H ≤ A+1) (hR : 0 < R) (hQ : 0 < Q) (W T s : ℝ) (hW : 0 ≤ W) (hT : 0 ≤ T) (hs : 0 ≤ s)
    (hτ : ∀ d∈Ioc 0 M,(d.divisors.card:ℝ) ≤ T) (hab : ∀ p∈periodPairs M, ‖a p.1*b p.2‖ ≤ W)
    (hsR : s ≤ R) (hQR : (Q:ℝ)≤2*R) (hsU : s^2 ≤ U) (hsH : s^2 ≤ H) (hsize : (Q:ℝ)^2*s^2≤(U:ℝ)*H) :
    let S := jointBand M R Q
    let C := W*(2*T)*(harmonic M:ℝ)
    (∑ u : Fin U, ‖∑ i : Fin H,ξ^i.val*jointProjection S M a b (A+u.val-i.val)‖^2)*s^2≤
      4*(U:ℝ)*(C*(1+(harmonic (Q^2):ℝ))*H)^2 := by
  classical
  intro S C
  have hS (r : ℚ) (hr : r∈S) : 0 ≤ r ∧ r<1 ∧ r.den ≤ Q := by
    obtain ⟨hgrid,hband⟩ := mem_filter.mp hr
    obtain ⟨p,hp,hr⟩ := mem_biUnion.mp hgrid
    have hi := mem_product.mp (mem_filter.mp hp).1
    letI : NeZero (p.1.lcm p.2) := ⟨(Nat.lcm_pos (mem_Icc.mp hi.1).1 (mem_Icc.mp hi.2).1).ne'⟩
    exact ⟨(cellGrid_mem hr).1,(cellGrid_mem hr).2.1,hband.2⟩
  have hC : 0 ≤ C := by dsimp only [C]; exact mul_nonneg (mul_nonneg hW (by positivity)) (harmonic_real_nonneg _)
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have hc (r : ℚ) (hr : r∈S) : ‖jointCoefficient M a b r‖ ≤ C/R :=
    (jointCoefficient_bound M a b T W hT hW hτ hab r).trans
      (div_le_div_of_nonneg_left hC hR' (by exact_mod_cast (mem_filter.mp hr).2.1))
  have he := chen_window_frequency_block S hQ hS A U H (jointCoefficient M a b) (fun i => ξ^i.val) (C/R) hc
  have heq (u : Fin U) := backward_projection_formula S M (A+u.val) H (by omega) a b ξ
  simp only [Nat.cast_add] at heq
  simp_rw [heq]
  simp only [norm_pow,hξ,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at he
  let L := (harmonic (Q^2):ℝ)
  have hb := block_scale_budget (Nat.cast_nonneg U) (Nat.cast_nonneg H) (Nat.cast_nonneg Q) hR' hs
    (harmonic_real_nonneg (Q^2)) hsR hQR hsU hsH hsize
  apply (mul_le_mul_of_nonneg_right he (sq_nonneg s)).trans
  calc
    _ = (s^2*((U:ℝ)+(Q:ℝ)^2*L)*((H:ℝ)+(Q:ℝ)^2*L))*((C/R)^2*H) := by ring
    _ ≤ (4*(R:ℝ)^2*U*H*(1+L)^2)*((C/R)^2*H) := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := by dsimp only [L]; field_simp [hR'.ne'] <;> ring

private theorem backward_low_mean (A U H M Q : ℕ) (a b : ℕ→ℂ) (S : Finset ℚ)
    (hS : ∀ r∈S,0 ≤ r ∧ r<1 ∧ r.den ≤ Q) (hHA : H ≤ A+1) (hQ : 0 < Q)
    (ξ : ℂ) (hξ : ‖ξ‖=1) (W : ℝ) (ρ : ℝ) (hρ : 0<ρ)
    (hc : ∀ r∈S,‖jointCoefficient M a b r‖ ≤ W/(r.den:ℝ))
    (haway : ∀ r∈S,ρ≤(r.den:ℝ)*‖ξ*bvExp (r:ℝ)-1‖) :
    (∑ u : Fin U, ‖∑ i : Fin H,ξ^i.val*jointProjection S M a b (A+u.val-i.val)‖^2) ≤
      ((U:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*S.card*(W*(2/ρ))^2 := by
  classical
  let G (r : ℚ) := ∑ i : Fin H, ξ^i.val*bvExp ((i.val:ℝ)*(r:ℝ))
  let c (r : ℚ) := jointCoefficient M a b r*G r*bvExp (-(A:ℝ)*(r:ℝ))
  have hp (r : ℚ) (j : ℕ) : bvExp ((j:ℝ)*(r:ℝ))=(bvExp (r:ℝ))^j := bvExp_nat_mul _ _
  have hG (r : ℚ) (hr : r∈S) : ‖G r‖≤2*r.den/ρ := by
    dsimp only [G]
    simp_rw [hp,←mul_pow]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (ξ*bvExp (r:ℝ))^i)]
    have hn : ξ*bvExp (r:ℝ)≠1 := fun h => by have := haway r hr; rw [h,sub_self,norm_zero,mul_zero] at this; linarith
    have hz : ‖ξ*bvExp (r:ℝ)‖=1 := by rw [norm_mul,hξ,norm_bvExp,mul_one]
    apply (OAI.Problem337.norm_geometric_sum_le_two_div hz hn H).trans
    rw [div_le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hn)) hρ]
    linarith only [haway r hr]
  have hcoef (r : ℚ) (hr : r∈S) : ‖c r‖ ≤ W*(2/ρ) := by
    dsimp only [c]; rw [norm_mul,norm_mul,norm_bvExp,mul_one]
    apply (mul_le_mul (hc r hr) (hG r hr) (norm_nonneg _) ((norm_nonneg _).trans (hc r hr))).trans_eq
    have hd : (r.den:ℝ)≠0 := by exact_mod_cast r.den_nz
    field_simp [hd,hρ.ne'] <;> ring
  have hrep (u : Fin U) : (∑ i : Fin H,ξ^i.val*jointProjection S M a b (A+u.val-i.val)) =
      ∑ r∈S,c r*bvExp (-(u.val:ℝ)*(r:ℝ)) := by
    rw [backward_projection_formula S M (A+u.val) H (by omega)]
    apply sum_congr rfl; intro r _
    simp only [c,Nat.cast_add,mul_assoc,←bvExp_add]
    dsimp only [G]
    congr 2 <;> ring
  simp_rw [hrep]
  apply (rational_window_synthesis S hQ hS U c).trans
  have h := sum_le_sum (s:=S) fun r hr => pow_le_pow_left₀ (norm_nonneg _) (hcoef r hr) 2
  rw [sum_const,nsmul_eq_mul] at h
  exact (mul_le_mul_of_nonneg_left h (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) (harmonic_real_nonneg _)))).trans_eq (by ring)

private theorem unit_interval_rationals_card (S : Finset ℚ) (Q : ℕ)
    (hS : ∀ r∈S, 0 ≤ r ∧ r<1 ∧ r.den ≤ Q) : S.card ≤ Q^2 := by
  classical
  let grid := range Q ×ˢ Icc 1 Q
  let f (r : ℚ) := (r.num.toNat,r.den)
  have hc : S.card ≤ grid.card := by
    apply card_le_card_of_injOn f
    · intro r hr
      obtain ⟨h₀,h₁,hd⟩ := hS r hr
      have hn := Rat.num_nonneg.mpr h₀
      have hl : r.num<(r.den:ℤ) := by simpa using (Rat.lt_iff r 1).mp h₁
      exact mem_product.mpr ⟨mem_range.mpr (by dsimp only [f]; omega),mem_Icc.mpr ⟨r.den_pos,hd⟩⟩
    · intro r hr s hs he
      have ha := congrArg Prod.fst he
      have hb := congrArg Prod.snd he
      have hr₀ := Rat.num_nonneg.mpr (hS r hr).1
      have hs₀ := Rat.num_nonneg.mpr (hS s hs).1
      exact Rat.ext (by change r.num.toNat=s.num.toNat at ha; omega) hb
  simpa [grid,card_product,Nat.card_Icc,pow_two] using hc

private theorem short_sum_l2_add {ι κ : Type*} [DecidableEq ι] (I : Finset ι) (K : Finset κ)
    (f : ι→κ→ℂ) : (∑ u∈K, ‖∑ j∈I, f j u‖^2) ≤ I.card*(∑ j∈I, ∑ u∈K, ‖f j u‖^2) := by
  have h (u : κ) : ‖∑ j∈I,f j u‖^2 ≤ I.card*(∑ j∈I,‖f j u‖^2) :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (sq_sum_le_card_mul_sum_sq ..)
  exact (sum_le_sum (fun u _ => h u)).trans_eq (by rw [←mul_sum,sum_comm])

private theorem all_large_period_bands (A U H M b : ℕ) (a c : ℕ→ℂ) (ξ : ℂ) (hξ : ‖ξ‖=1)
    (hHA : H ≤ A+1) (W T s : ℝ) (hW : 0 ≤ W) (hT : 0 ≤ T) (hs : 0 ≤ s)
    (hτ : ∀ l∈Ioc 0 M,(l.divisors.card:ℝ) ≤ T) (hw : ∀ p∈periodPairs M,‖a p.1*c p.2‖ ≤ W)
    (hsR : s≤((2^b:ℕ):ℝ)) (hsU : s^2 ≤ U) (hsH : s^2 ≤ H) (hsize : (M:ℝ)^2*s^2≤(U:ℝ)*H) :
    let S := (jointGrid M).filter fun r => r.den<2^b
    let V := (Nat.log 2 M+1:ℕ)
    let C := W*(2*T)*(harmonic M:ℝ)
    (∑ u : Fin U, ‖∑ i : Fin H, ξ^i.val*(periodSum M a c (A+u.val-i.val)-
        jointProjection S M a c (A+u.val-i.val))‖^2)*s^2 ≤
      (V:ℝ)^2*(4*(U:ℝ)*(C*(1+(harmonic (M^2):ℝ))*H)^2) := by
  classical
  intro S V C
  let I := Icc b (Nat.log 2 M)
  let Q (j : ℕ) := min M (2^(j+1)-1)
  let F (j : ℕ) (u : Fin U) := ∑ i : Fin H, ξ^i.val*jointProjection (jointBand M (2^j) (Q j)) M a c (A+u.val-i.val)
  let Z := 4*(U:ℝ)*(C*(1+(harmonic (M^2):ℝ))*H)^2
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hrep (u : Fin U) : (∑ i : Fin H, ξ^i.val*(periodSum M a c (A+u.val-i.val)-
        jointProjection S M a c (A+u.val-i.val)))=∑ j∈I,F j u := by
    simp only [S,jointProjection_split,mul_sum,F,I,Q]
    rw [sum_comm]
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg hW (by positivity)) (harmonic_real_nonneg M)
  have hband (j : ℕ) (hj : j∈I) : (∑ u : Fin U,‖F j u‖^2)*s^2 ≤ Z := by
    obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
    by_cases hM : M=0
    · have hem : jointBand M (2^j) (Q j)=∅ := by simp [hM,Q,jointBand,jointGrid,periodPairs]
      simpa [F,hem,jointProjection] using hZ
    have hQ : 0 < Q j := lt_min (Nat.pos_of_ne_zero hM) (by have hpos := pow_pos (by decide : 0<2) j; rw [pow_succ]; omega)
    have hQM : Q j ≤ M := min_le_left ..
    have hQR : Q j≤2*2^j := (min_le_right ..).trans (by rw [pow_succ]; omega)
    have hpow : s≤((2^j:ℕ):ℝ) := hsR.trans (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0<2) hj₁)
    have hsmall : (Q j:ℝ)^2*s^2≤(U:ℝ)*H := (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hQM) 2) (sq_nonneg s)).trans hsize
    have h := backward_band_mean A U H M (2^j) (Q j) a c ξ hξ hHA (by positivity) hQ W T s hW hT hs hτ hw
      hpow (by exact_mod_cast hQR) hsU hsH hsmall
    have hh : (harmonic ((Q j)^2):ℝ) ≤ harmonic (M^2) := by
      simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
      exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.pow_le_pow_left hQM 2)) (fun _ _ _ => by positivity)
    have hn := harmonic_real_nonneg ((Q j)^2)
    change _ ≤ 4*(U:ℝ)*(C*(1+(harmonic ((Q j)^2):ℝ))*H)^2 at h
    exact h.trans (by dsimp only [Z]; gcongr)
  simp_rw [hrep]
  have ha := mul_le_mul_of_nonneg_right (short_sum_l2_add I (univ : Finset (Fin U)) F) (sq_nonneg s)
  rw [mul_assoc] at ha
  have hb := sum_le_sum hband
  rw [sum_const,nsmul_eq_mul,←sum_mul] at hb
  have hc : (I.card:ℝ) ≤ V := by exact_mod_cast (show I.card ≤ V by simp only [I,V,Nat.card_Icc]; omega)
  calc
    _ ≤ _ := ha
    _ ≤ (I.card:ℝ)*(I.card*Z) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = (I.card:ℝ)^2*Z := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2) hZ

-- This estimate is for the complete sum of all compatible pairs of divisors of
-- n and n+2 with joint period at most M. No restriction on their relative sizes.
theorem chen_twisted_joint_period_mean (A U H M b q : ℕ) [NeZero q] (χ : (ZMod q)ˣ)
    (a c : ℕ→ℂ) (ξ : ℂ) (hξ : ‖ξ‖=1) (hHA : H ≤ A+1)
    (W T s : ℝ) (hW : 0 ≤ W) (hT : 0 ≤ T) (hs : 0 ≤ s)
    (hτ : ∀ l∈Ioc 0 M,(l.divisors.card:ℝ) ≤ T) (hw : ∀ p∈periodPairs M,‖a p.1*c p.2‖ ≤ W)
    (hsmall : 2^b ≤ q) (hclose : (q:ℝ)*(2:ℝ)^b*‖ξ-ZMod.stdAddChar (-(χ:ZMod q))‖≤1)
    (hsR : s≤((2^b:ℕ):ℝ)) (hsU : s^2 ≤ U) (hsH : s^2 ≤ H) (hsize : (M:ℝ)^2*s^2≤(U:ℝ)*H) :
    let C := W*(2*T)*(harmonic M:ℝ)
    let Q : ℕ := 2^b
    let V := (Nat.log 2 M+1:ℕ)
    (∑ u : Fin U, ‖∑ i : Fin H,ξ^i.val*periodSum M a c (A+u.val-i.val)‖^2)*s^2 ≤
      2*((U:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*Q^2*(C*q)^2*s^2+
      2*(V:ℝ)^2*(4*U*(C*(1+(harmonic (M^2):ℝ))*H)^2) := by
  classical
  intro C Q V
  let S := (jointGrid M).filter fun r => r.den < Q
  have hS (r : ℚ) (hr : r∈S) : 0 ≤ r ∧ r<1 ∧ r.den ≤ Q := by
    obtain ⟨hg,hd⟩ := mem_filter.mp hr
    obtain ⟨p,hp,hr⟩ := mem_biUnion.mp hg
    have hi := mem_product.mp (mem_filter.mp hp).1
    letI : NeZero (p.1.lcm p.2) := ⟨(Nat.lcm_pos (mem_Icc.mp hi.1).1 (mem_Icc.mp hi.2).1).ne'⟩
    exact ⟨(cellGrid_mem hr).1,(cellGrid_mem hr).2.1,hd.le⟩
  have hq : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have hgap (r : ℚ) (hr : r∈S) : 2/(q:ℝ)≤(r.den:ℝ)*‖ξ*bvExp (r:ℝ)-1‖ := by
    have hd : r.den < Q := (mem_filter.mp hr).2
    rw [div_le_iff₀ hq]
    have hh := rational_twist_gap q χ r (hd.trans_le hsmall) ξ hξ (calc
      _ ≤ (q:ℝ)*((Q:ℕ):ℝ)*‖ξ-ZMod.stdAddChar (-(χ:ZMod q))‖ := by gcongr
      _ ≤ 1 := by simpa only [Q,Nat.cast_pow,Nat.cast_ofNat] using hclose)
    linarith only [hh]
  let L (u : Fin U) := ∑ i : Fin H, ξ^i.val*jointProjection S M a c (A+u.val-i.val)
  let E (u : Fin U) := ∑ i : Fin H, ξ^i.val*(periodSum M a c (A+u.val-i.val)-jointProjection S M a c (A+u.val-i.val))
  have hL := backward_low_mean A U H M Q a c S hS hHA (by dsimp [Q]; positivity)
    ξ hξ C (2/(q:ℝ)) (by positivity) (fun r _ => jointCoefficient_bound M a c T W hT hW hτ hw r) hgap
  have h₀ := unit_interval_rationals_card S Q hS
  have hhh := harmonic_real_nonneg (Q^2)
  have hQ : (S.card:ℝ)≤(Q:ℝ)^2 := by exact_mod_cast h₀
  rw [show 2/(2/(q:ℝ))=(q:ℝ) by field_simp] at hL
  have hL' : (∑ u, ‖L u‖^2)≤((U:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(Q:ℝ)^2*(C*q)^2 :=
    hL.trans (by gcongr)
  have hE := all_large_period_bands A U H M b a c ξ hξ hHA W T s hW hT hs hτ hw hsR hsU hsH hsize
  have hp (u : Fin U) : ‖∑ i : Fin H,ξ^i.val*periodSum M a c (A+u.val-i.val)‖^2≤2*‖L u‖^2+2*‖E u‖^2 := by
    have he : (∑ i : Fin H, ξ^i.val*periodSum M a c (A+u.val-i.val))=L u+E u := by
      dsimp only [L,E]; simp only [mul_sub,sum_sub_distrib]; abel
    rw [he]
    have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (L u) (E u)) 2
    nlinarith only [hh,sq_nonneg (‖L u‖-‖E u‖)]
  have h := sum_le_sum (s:=(univ:Finset (Fin U))) (fun u _ => hp u)
  simp only [sum_add_distrib,←mul_sum] at h
  change (∑ u, ‖E u‖^2)*s^2≤(V:ℝ)^2*(4*U*(C*(1+(harmonic (M^2):ℝ))*H)^2) at hE
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg s),mul_le_mul_of_nonneg_right hL' (sq_nonneg s),hE]

-- All shifted periods up to v^64 = (v^96)^(2/3) are included at prime scale v^96.
theorem chen_square_joint_minor : ∀ᶠ v : ℕ in atTop, ∀ q A H M : ℕ, ∀ [NeZero q],
    ∀ χ : (ZMod q)ˣ, ∀ ξ : ℂ, ‖ξ‖=1 → ‖ξ-ZMod.stdAddChar (-(χ:ZMod q))‖≤1/(v:ℝ)^48 →
    v^8 ≤ q → q ≤ v^32 → 0 < M → M ≤ v^64 → H ≤ A+1 → v^48≤2*H → H ≤ v^48 →
    ∀ a c : ℕ→ℂ, (∀ p∈periodPairs M, ‖a p.1*c p.2‖ ≤ v) →
    (∑ u : Fin (v^96), ‖∑ i : Fin H,ξ^i.val*periodSum M a c (A+u.val-i.val)‖^2) ≤
      300000*(v:ℝ)^186 := by
  classical
  filter_upwards [joint_scale_constants] with v hv
  obtain ⟨hv₂,hvLog,hvDiv⟩ := hv
  intro q A H M _ χ ξ hξ hclose hq hq' hM₀ hM hA hlo hH a c hw
  let b := Nat.log 2 (v^8)
  let Q : ℕ := 2^b
  let s := (v:ℝ)^8/4
  let C := (v:ℝ)*(2*v)*(harmonic M:ℝ)
  let V := Nat.log 2 M+1
  have hv₀ : 0 < v := by omega
  have hr : (1:ℝ) ≤ v := by exact_mod_cast (show 1 ≤ v by omega)
  have hrv : (0:ℝ) < v := by exact_mod_cast hv₀
  have hmono (i j : ℕ) (h : i ≤ j) : v^i ≤ v^j := Nat.pow_le_pow_right hv₀ h
  have hmon (i j : ℕ) (h : i ≤ j) : (v:ℝ)^i≤(v:ℝ)^j := pow_le_pow_right₀ hr h
  have hQ : Q ≤ v^8 := Nat.pow_log_le_self 2 (pow_ne_zero _ hv₀.ne')
  have hQ₂ : v^8≤2*Q := by
    have hh := (Nat.lt_pow_succ_log_self (by decide : 1<2) (v^8)).le
    rw [pow_succ] at hh
    exact hh.trans_eq (Nat.mul_comm ..)
  have hQr : (Q:ℝ)≤(v:ℝ)^8 := by exact_mod_cast hQ
  have hm : M ≤ v^96 := hM.trans (hmono _ _ (by decide))
  have hlog (m : ℕ) (h₀ : 0 < m) (hupper : m ≤ v^96) : Real.log m ≤ v := by
    have h := Real.log_le_log (show (0:ℝ) < m by exact_mod_cast h₀) (show (m:ℝ)≤(v:ℝ)^96 by exact_mod_cast hupper)
    rw [Real.log_pow] at h
    norm_num at h
    linarith only [h,hvLog,Real.log_natCast_nonneg v]
  have hτ (l : ℕ) (hl : l∈Ioc 0 M) : (l.divisors.card:ℝ) ≤ v := by
    have h := hvDiv l (Ioc_subset_Ioc_right (hm.trans (hmono 96 2100 (by decide))) hl)
    linarith only [h,Nat.cast_nonneg l.divisors.card (α:=ℝ)]
  have hlM := hlog M hM₀ hm
  have hhM : (harmonic M:ℝ)≤2*v := (harmonic_le_one_add_log M).trans (by linarith)
  have hhM₂ : 1+(harmonic (M^2):ℝ)≤4*v := by
    have h := harmonic_le_one_add_log (M^2)
    rw [Nat.cast_pow,Real.log_pow] at h; norm_num at h; linarith only [h,hlM,hr]
  have hhQ₂ : (harmonic (Q^2):ℝ)≤2*v := (harmonic_le_one_add_log (Q^2)).trans (by
    have h₂ := Nat.pow_le_pow_left hQ 2
    have h := hlog (Q^2) (by dsimp only [Q]; positivity) (h₂.trans ((show (v^8)^2=v^16 by ring).le.trans (hmono _ _ (by decide))))
    linarith)
  have hV : (V:ℝ)≤3*v := by
    have h₂ := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    have hp : (2:ℝ)^(Nat.log 2 M) ≤ M := by exact_mod_cast Nat.pow_log_le_self 2 hM₀.ne'
    have hh := Real.log_le_log (by positivity) hp
    rw [Real.log_pow] at hh
    dsimp only [V]; push_cast
    have h₂' : (1:ℝ)/2 ≤ Real.log 2 := by norm_num at h₂ ⊢; exact h₂
    linarith only [hh,mul_le_mul_of_nonneg_left h₂' (Nat.cast_nonneg (Nat.log 2 M) (α:=ℝ)),hlM,hr]
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hsQ : s≤(Q:ℝ) := by
    have h : (v:ℝ)^8≤2*(Q:ℝ) := by exact_mod_cast hQ₂
    dsimp only [s]; linarith [Nat.cast_nonneg Q (α:=ℝ)]
  have hsq : s^2=(v:ℝ)^16/16 := by dsimp [s]; ring
  have hH' : (H:ℝ)≤(v:ℝ)^48 := by exact_mod_cast hH
  have hl : (v:ℝ)^48≤2*(H:ℝ) := by exact_mod_cast hlo
  have he := chen_twisted_joint_period_mean A (v^96) H M b q χ a c ξ hξ hA (v:ℝ) v s
    hrv.le hrv.le hs hτ hw (hQ.trans hq) (by
      have h₁ : (q:ℝ)≤(v:ℝ)^32 := by exact_mod_cast hq'
      have h₂ : (2:ℝ)^b≤(v:ℝ)^8 := by exact_mod_cast hQ
      calc _ ≤ (v:ℝ)^32*(v:ℝ)^8*(1/(v:ℝ)^48) := by gcongr
           _ ≤ 1 := by rw [mul_one_div,div_le_one (by positivity)]; exact (show (v:ℝ)^32*v^8=(v:ℝ)^40 by ring).le.trans (hmon _ _ (by decide)))
    hsQ (by rw [hsq,Nat.cast_pow]; linarith only [hmon 16 96 (by decide),pow_nonneg hrv.le 96])
    (by rw [hsq]; linarith only [hl,hmon 16 48 (by decide),pow_nonneg hrv.le 48])
    (by
      have h₁ : (M:ℝ)≤(v:ℝ)^64 := by exact_mod_cast hM
      rw [hsq,Nat.cast_pow]
      calc _ ≤ ((v:ℝ)^64)^2*((v:ℝ)^16/16) := by gcongr
           _ = (v:ℝ)^96*((v:ℝ)^48/16) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg H (α:=ℝ)]) (by positivity))
  have hC : C≤4*(v:ℝ)^3 := (mul_le_mul_of_nonneg_left hhM (show 0≤(v:ℝ)*(2*v) by positivity)).trans_eq (by ring)
  have hnC : 0 ≤ C := mul_nonneg (by positivity) (harmonic_real_nonneg _)
  have hq'R : (q:ℝ)≤(v:ℝ)^32 := by exact_mod_cast hq'
  have hL : (v:ℝ)^96+(Q:ℝ)^2*(harmonic (Q^2):ℝ)≤3*(v:ℝ)^96 := by
    have h₀ := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hQr 2) hhQ₂
      (harmonic_real_nonneg _) (by positivity)
    nlinarith only [h₀,hmon 17 96 (by decide)]
  let F := ∑ u : Fin (v^96), ‖∑ i : Fin H,ξ^i.val*periodSum M a c (A+u.val-i.val)‖^2
  change F*s^2≤2*(((v^96:ℕ):ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*Q^2*(C*q)^2*s^2+
      2*(V:ℝ)^2*(4*((v^96:ℕ):ℝ)*(C*(1+(harmonic (M^2):ℝ))*H)^2) at he
  rw [Nat.cast_pow,hsq] at he
  have hn := harmonic_real_nonneg (M^2)
  have hlow : 2*((v:ℝ)^96+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(Q:ℝ)^2*(C*q)^2*((v:ℝ)^16/16)≤
      6*(v:ℝ)^198 := calc
    _ ≤ 2*(3*(v:ℝ)^96)*((v:ℝ)^8)^2*(4*(v:ℝ)^3*(v:ℝ)^32)^2*((v:ℝ)^16/16) := by gcongr
    _ = _ := by ring
  have hhi : 2*(V:ℝ)^2*(4*(v:ℝ)^96*(C*(1+(harmonic (M^2):ℝ))*H)^2)≤18432*(v:ℝ)^202 := calc
    _ ≤ 2*(3*(v:ℝ))^2*(4*(v:ℝ)^96*(4*(v:ℝ)^3*(4*v)*(v:ℝ)^48)^2) := by gcongr
    _ = _ := by ring
  apply le_of_mul_le_mul_right (a:=(v:ℝ)^16/16) _ (by positivity)
  change F*((v:ℝ)^16/16)≤_
  apply he.trans ((add_le_add hlow hhi).trans ?_)
  nlinarith only [hmon 198 202 (by decide),pow_nonneg hrv.le 202]

-- Convolution with zeta permits the whole short-short Vaughan term to be handled
-- at once. The shifted sieve can have arbitrary signed weights up to R.
private theorem supported_joint_exact (D R M n : ℕ) (hn : 0 < n) (hM : D*R ≤ M)
    (f g : ℕ→ℂ) (hf : ∀ d,D < d → f d=0) (hg : ∀ r,R < r → g r=0) :
    periodSum M f g n=(∑ d∈n.divisors,f d)*(∑ r∈(n+2).divisors,g r) := by
  classical
  rw [small_period_exact _ _ hn,sum_mul_sum,←sum_product']
  change ∑ p∈(divisorPairs n).filter _,f p.1*g p.2=∑ p∈divisorPairs n,f p.1*g p.2
  apply sum_subset (filter_subset ..)
  intro p hp hout
  have hbad : M < p.1.lcm p.2 := by
    by_contra! h
    exact hout (mem_filter.mpr ⟨hp,h⟩)
  by_cases hd : D < p.1
  · rw [hf _ hd,zero_mul]
  have hr : R < p.2 := by
    by_contra! hr
    obtain ⟨hh₁,hh₂⟩ := mem_product.mp hp
    have h := (Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_mem_divisors hh₁) (Nat.pos_of_mem_divisors hh₂))
        (Nat.lcm_dvd_mul p.1 p.2)).trans ((Nat.mul_le_mul (le_of_not_gt hd) hr).trans hM)
    omega
  rw [hg _ hr,mul_zero]

private theorem square_short_divisor_shift : ∀ᶠ v : ℕ in atTop, ∀ q A H D R N z y : ℕ, ∀ [NeZero q],
    ∀ χ : (ZMod q)ˣ, ∀ ξ : ℂ, ‖ξ‖=1 → ‖ξ-ZMod.stdAddChar (-(χ:ZMod q))‖≤1/(v:ℝ)^48 →
    v^8 ≤ q → q ≤ v^32 → D*R ≤ v^64 → H ≤ A → v^48≤2*H → H ≤ v^48 → R ≤ N → N<(z+1)^11 →
    ∀ a : ℕ→ℂ, (∀ d,D < d → a d=0) → (∀ d∈Icc 1 (v^64),‖a d‖*121 ≤ v) →
    let F (n : ℕ) := (∑ d∈n.divisors,a d)*(∑ r∈(n+2).divisors.filter (fun r => r ≤ R), (shiftDiv (chenDivisorInput N z y) r:ℂ))
    (∑ u : Fin (v^96), ‖∑ i : Fin H,ξ^i.val*F (A+u.val-i.val)‖^2)≤300000*(v:ℝ)^186 := by
  classical
  filter_upwards [chen_square_joint_minor,eventually_ge_atTop (1:ℕ)] with v hmean hv
  intro q A H D R N z y _ χ ξ hξ hclose hq hq' hm hA hHL hH hRN hcut a ha hb F
  let c (r : ℕ) : ℂ := if r ≤ R then (shiftDiv (chenDivisorInput N z y) r:ℂ) else 0
  have hc (r : ℕ) (hr : 0 < r) : ‖c r‖≤121 := by
    by_cases hh : r ≤ R
    · simpa only [c,if_pos hh,Complex.norm_real,Real.norm_eq_abs] using chen_coefficient_bounded N z y r hr (hh.trans hRN) hcut
    · simp [c,hh]
  have hprod (p : ℕ×ℕ) (hp : p∈periodPairs (v^64)) : ‖a p.1*c p.2‖ ≤ v := by
    obtain ⟨hd,hr⟩ := mem_product.mp (mem_filter.mp hp).1
    exact (norm_mul ..).le.trans ((mul_le_mul_of_nonneg_left (hc p.2 (mem_Icc.mp hr).1) (norm_nonneg _)).trans (hb _ hd))
  have he (n : ℕ) (hn : 0 < n) : periodSum (v^64) a c n=F n := by
    rw [supported_joint_exact D R _ n hn hm a c ha (fun r hr => by simp [c,not_le.mpr hr])]
    simp only [F,c,sum_filter]
  have h := hmean q A H (v^64) χ ξ hξ hclose hq hq' (pow_pos hv _) le_rfl (by omega) hHL hH a c hprod
  have hp (u : Fin (v^96)) (i : Fin H) : 0 < A+u.val-i.val := by have := i.isLt; omega
  simpa only [he _ (hp _ _)] using h

private theorem trunc_shift_pt (R N z y n : ℕ) (hRN : R ≤ N) (hcut : N<(z+1)^11) :
    ‖∑ r∈(n+2).divisors.filter (fun r => r ≤ R), (shiftDiv (chenDivisorInput N z y) r:ℂ)‖ ≤
      ((n+2).divisors.card:ℝ)*121 := by
  apply (norm_sum_le _ _).trans
  have h (r : ℕ) (hr : r∈(n+2).divisors.filter (fun r => r ≤ R)) : ‖(shiftDiv (chenDivisorInput N z y) r:ℂ)‖≤121 := by
    obtain ⟨hd,hu⟩ := mem_filter.mp hr
    simpa only [Complex.norm_real,Real.norm_eq_abs] using chen_coefficient_bounded N z y r (Nat.pos_of_mem_divisors hd) (hu.trans hRN) hcut
  have hh := sum_le_sum h
  rw [sum_const,nsmul_eq_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (filter_subset ..)) (by norm_num))

open scoped ArithmeticFunction.zeta in
theorem chen_square_typeI_shift : ∀ᶠ v : ℕ in atTop, ∀ q A H P V R N z y : ℕ, ∀ [NeZero q],
    ∀ χ : (ZMod q)ˣ, ∀ ξ : ℂ, ‖ξ‖=1 → ‖ξ-ZMod.stdAddChar (-(χ:ZMod q))‖≤1/(v:ℝ)^48 →
    v^8 ≤ q → q ≤ v^32 → P*V*R ≤ v^64 → H ≤ A → v^48≤2*H → H ≤ v^48 → R ≤ N → N<(z+1)^11 →
    let f := OAI.Problem337.Vaughan.typeICoefficient P V*(ζ : ArithmeticFunction ℝ)
    let g (n : ℕ) := ∑ r∈(n+2).divisors.filter (fun r => r ≤ R), (shiftDiv (chenDivisorInput N z y) r:ℂ)
    (∑ u : Fin (v^96), ‖∑ i : Fin H, let n := A+u.val-i.val
      ξ^i.val*(f n:ℂ)*g n‖^2)≤300000*(v:ℝ)^186 := by
  classical
  filter_upwards [square_short_divisor_shift,joint_scale_constants] with v hmean hc
  intro q A H P V R N z y _ χ ξ hξ hclose hq hq' hm hA hHL hH hRN hcut f g
  let a (d : ℕ) := (OAI.Problem337.Vaughan.typeICoefficient P V d:ℂ)
  have hb (d : ℕ) (hd : d∈Icc 1 (v^64)) : ‖a d‖*121≤v := by
    have h₁ := OAI.Problem337.Vaughan.abs_typeICoefficient_le_log P V d
    have hlog := Real.log_le_log (show (0:ℝ)<d by exact_mod_cast (mem_Icc.mp hd).1)
      (show (d:ℝ)≤(v:ℝ)^64 by exact_mod_cast (mem_Icc.mp hd).2)
    rw [Real.log_pow] at hlog
    norm_num at hlog
    rw [show a d=(OAI.Problem337.Vaughan.typeICoefficient P V d:ℂ) by rfl,Complex.norm_real,Real.norm_eq_abs]
    linarith only [h₁,hlog,hc.2.1,Real.log_natCast_nonneg v]
  have h := hmean q A H (P*V) R N z y χ ξ hξ hclose hq hq' hm hA hHL hH hRN hcut a
    (fun d hd => by simp [a,OAI.Problem337.Vaughan.typeICoefficient_eq_zero P V d hd]) hb
  simpa only [a,f,g,ArithmeticFunction.coe_mul_zeta_apply,Complex.ofReal_sum,mul_assoc] using h

private theorem log_divisor_decomposition (a : ArithmeticFunction ℝ) (n : ℕ) (hn : 0 < n) :
    (a*ArithmeticFunction.log) n =
      Real.log n*(∑ d∈n.divisors, a d)-(∑ d∈n.divisors,a d*Real.log d) := by
  rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun m l => a m*ArithmeticFunction.log l),mul_sum,←sum_sub_distrib]
  apply sum_congr rfl; intro d hd
  have h := (Nat.mem_divisors.mp hd).1
  have hd' := Nat.pos_of_mem_divisors hd
  have hp : (0:ℝ) < d := by exact_mod_cast hd'
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [ArithmeticFunction.log_apply,Nat.cast_div h hp.ne',Real.log_div hn'.ne' hp.ne']
  ring

private theorem freeze_log_window (n H : ℕ) (hH : H < n) (ξ : ℂ) (hξ : ‖ξ‖=1) (f : ℕ→ℂ)
    (W : ℝ) (hW : 0 ≤ W) (hf : ∀ i : Fin H, ‖f (n-i.val)‖ ≤ W) :
    ‖(∑ i : Fin H, ξ^i.val*(Real.log ((n-i.val:ℕ):ℝ):ℂ)*f (n-i.val))-
      (Real.log (n:ℝ):ℂ)*(∑ i : Fin H,ξ^i.val*f (n-i.val))‖≤(H:ℝ)^2/(n-H:ℝ)*W := by
  classical
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h₀ : (0:ℝ)<(n:ℝ)-H := sub_pos.mpr (by exact_mod_cast hH)
  rw [mul_sum,←sum_sub_distrib]
  have hpt (i : Fin H) :
      ‖ξ^i.val*(Real.log ((n-i.val:ℕ):ℝ):ℂ)*f (n-i.val)-(Real.log (n:ℝ):ℂ)*(ξ^i.val*f (n-i.val))‖≤
        (H:ℝ)/(n-H:ℝ)*W := by
    let m := n-i.val
    have hi := i.isLt
    have hm : (0:ℝ) < m := by exact_mod_cast (show 0 < m by dsimp only [m]; omega)
    have hmn : (m:ℝ) ≤ n := by exact_mod_cast Nat.sub_le n i.val
    have he : (m:ℝ)=(n:ℝ)-i.val := Nat.cast_sub (by omega)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hn hm)
    rw [Real.log_div hn.ne' hm.ne'] at hlog
    have hd : |Real.log m-Real.log n|≤(H:ℝ)/(n-H:ℝ) := calc
      _ = Real.log n-Real.log m := (abs_sub_comm ..).trans (abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hm hmn)))
      _ ≤ (n:ℝ)/m-1 := hlog
      _ = (i.val:ℝ)/m := by field_simp [hm.ne']; linarith only [he]
      _ ≤ _ := by
        apply div_le_div₀ (by positivity) (by exact_mod_cast hi.le) h₀
        rw [he]; have h : (i.val:ℝ) ≤ H := by exact_mod_cast hi.le
        linarith
    have heq : ξ^i.val*(Real.log (m:ℝ):ℂ)*f m-(Real.log (n:ℝ):ℂ)*(ξ^i.val*f m)=
        ξ^i.val*((Real.log m-Real.log n:ℝ):ℂ)*f m := by push_cast; ring
    change ‖ξ^i.val*(Real.log (m:ℝ):ℂ)*f m-(Real.log (n:ℝ):ℂ)*(ξ^i.val*f m)‖≤_
    rw [heq,norm_mul,norm_mul,norm_pow,hξ,one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul hd (hf i) (norm_nonneg _) (div_nonneg (Nat.cast_nonneg _) h₀.le)
  apply (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => hpt i)).trans_eq ?_)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

private theorem log_difference_square (Y F G w : ℂ) (v e : ℝ)
    (he : ‖Y-w*F‖≤e) (hw : ‖w*F‖≤v*‖F‖) :
    ‖Y-G‖^2≤3*(v^2*‖F‖^2+‖G‖^2+e^2) := by
  have h₁ := norm_add_le (Y-w*F) (w*F)
  rw [sub_add_cancel] at h₁
  have h : ‖Y-G‖≤e+v*‖F‖+‖G‖ := by linarith only [he,hw,h₁,norm_sub_le Y G]
  have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith only [hh,sq_nonneg (e-v*‖F‖),sq_nonneg (e-‖G‖),sq_nonneg (v*‖F‖-‖G‖)]


set_option maxHeartbeats 800000 in
open scoped ArithmeticFunction.Moebius in
theorem chen_square_log_typeI_shift : ∀ᶠ v : ℕ in atTop, ∀ q A H P R N z y : ℕ, ∀ [NeZero q],
    ∀ χ : (ZMod q)ˣ, ∀ ξ : ℂ, ‖ξ‖=1 → ‖ξ-ZMod.stdAddChar (-(χ:ZMod q))‖≤1/(v:ℝ)^48 →
    v^8 ≤ q → q ≤ v^32 → P*R ≤ v^64 → v^96≤128*A → A≤2*v^96 → 2*H ≤ A → v^48≤2*H → H ≤ v^48 → R ≤ N → N<(z+1)^11 →
    let a := OAI.Problem337.Vaughan.shortPart P (μ : ArithmeticFunction ℝ)
    let g (n : ℕ) := ∑ r∈(n+2).divisors.filter (fun r => r ≤ R), (shiftDiv (chenDivisorInput N z y) r:ℂ)
    (∑ u : Fin (v^96), ‖∑ i : Fin H, let n := A+u.val-i.val
      ξ^i.val*((a*ArithmeticFunction.log) n:ℂ)*g n‖^2)≤4000000000*(v:ℝ)^188 := by
  classical
  filter_upwards [square_short_divisor_shift,joint_scale_constants,eventually_ge_atTop (121:ℕ)] with v hmean hc hv121
  intro q A H P R N z y _ χ ξ hξ hclose hq hq' hm hAl hAu hAH hHL hH hRN hcut a g
  let F (n : ℕ) := (∑ d∈n.divisors,(a d:ℂ))*g n
  let G (n : ℕ) := (∑ d∈n.divisors,(a d:ℂ)*(Real.log d:ℂ))*g n
  let S (f : ℕ→ℂ) (u : Fin (v^96)) := ∑ i : Fin H,ξ^i.val*f (A+u.val-i.val)
  have hv₀ : 0 < v := by omega
  have hv : (1:ℝ) ≤ v := by exact_mod_cast (show 1 ≤ v by omega)
  have hHp : 0 < H := by have := pow_pos hv₀ 48; omega
  have ha (d : ℕ) : ‖(a d:ℂ)‖≤1 := by
    simp only [Complex.norm_real,Real.norm_eq_abs]
    exact (OAI.Problem337.Vaughan.abs_shortPart_le ..).trans (OAI.Problem337.Vaughan.abs_real_moebius_le_one d)
  have hw (d : ℕ) (hd : d∈Icc 1 (v^64)) : ‖(a d:ℂ)*(Real.log d:ℂ)‖*121 ≤ v := by
    have hlog := Real.log_le_log (show (0:ℝ) < d by exact_mod_cast (mem_Icc.mp hd).1)
      (show (d:ℝ)≤(v:ℝ)^64 by exact_mod_cast (mem_Icc.mp hd).2)
    rw [Real.log_pow] at hlog
    norm_num at hlog
    rw [norm_mul,show ‖(Real.log d:ℂ)‖=Real.log d by simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.log_natCast_nonneg _)]]
    have hb := mul_le_of_le_one_left (Real.log_natCast_nonneg d) (ha d)
    linarith only [hb,hlog,hc.2.1,Real.log_natCast_nonneg v]
  have hz (d : ℕ) (hd : P < d) : (a d:ℂ)=0 := by simp [a,OAI.Problem337.Vaughan.shortPart,not_le.mpr hd]
  have hbound := hmean q A H P R N z y χ ξ hξ hclose hq hq' hm (by omega) hHL hH hRN hcut
  have hF : (∑ u,‖S F u‖^2)≤300000*(v:ℝ)^186 := hbound (fun d => (a d:ℂ)) hz (fun d _ => by
    have h := mul_le_mul_of_nonneg_right (ha d) (by norm_num : (0:ℝ)≤121)
    linarith only [h,show (121:ℝ) ≤ v by exact_mod_cast hv121])
  have hG : (∑ u,‖S G u‖^2)≤300000*(v:ℝ)^186 := hbound (fun d => (a d:ℂ)*(Real.log d:ℂ))
    (fun d hd => by rw [hz _ hd,zero_mul]) hw
  have hvBig : 3*v^96+2 ≤ v^98 := calc
    _ ≤ 5*v^96 := by have := pow_pos hv₀ 96; omega
    _ ≤ v^2*v^96 := Nat.mul_le_mul_right _ (by have hh:=Nat.pow_le_pow_left hv121 2; omega)
    _ = _ := by ring
  have hcap (u : Fin (v^96)) : A+u.val+2 ≤ v^98 := (by have := u.isLt; omega : A+u.val+2≤3*v^96+2).trans hvBig
  have ht (n : ℕ) (hn : 0 < n) (hn' : n ≤ v^98) : (n.divisors.card:ℝ) ≤ v := by
    have b := hc.2.2 n (mem_Ioc.mpr ⟨hn,hn'.trans (Nat.pow_le_pow_right hv₀ (by decide))⟩)
    linarith only [b,Nat.cast_nonneg n.divisors.card (α:=ℝ)]
  have hl (u : Fin (v^96)) : Real.log ((A+u.val:ℕ):ℝ) ≤ v := by
    have h := Real.log_le_log (show (0:ℝ)<((A+u.val:ℕ):ℝ) by exact_mod_cast (show 0 < A+u.val by omega))
      (show ((A+u.val:ℕ):ℝ)≤(v:ℝ)^98 by exact_mod_cast (show A+u.val ≤ v^98 by have := hcap u; omega))
    rw [Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h,hc.2.1,Real.log_natCast_nonneg v]
  have hf (u : Fin (v^96)) (i : Fin H) : ‖F (A+u.val-i.val)‖≤121*(v:ℝ)^2 := by
    let n := A+u.val-i.val
    have hn : 0 < n := by have := i.isLt; dsimp only [n]; omega
    have hn' : n+2 ≤ v^98 := by have := hcap u; dsimp only [n]; omega
    have he := (norm_sum_le n.divisors (fun d => (a d:ℂ))).trans (sum_le_sum (fun d _ => ha d))
    simp only [sum_const,nsmul_eq_mul,mul_one] at he
    have hg := trunc_shift_pt R N z y n hRN hcut
    change ‖(∑ d∈n.divisors,(a d:ℂ))*g n‖≤_
    rw [norm_mul]
    exact (mul_le_mul (he.trans (ht n hn (by omega))) (hg.trans (mul_le_mul_of_nonneg_right (ht (n+2) (by omega) hn') (by norm_num)))
      (norm_nonneg _) (Nat.cast_nonneg _)).trans_eq (by ring)
  let B (n : ℕ) := ((a*ArithmeticFunction.log) n:ℂ)*g n
  have hb (u : Fin (v^96)) : ‖S B u‖^2≤3*((v:ℝ)^2*‖S F u‖^2+‖S G u‖^2+(30976*(v:ℝ)^2)^2) := by
    let n := A+u.val
    have hn : H < n := by dsimp only [n]; omega
    have he := freeze_log_window n H hn ξ hξ F (121*(v:ℝ)^2) (by positivity) (hf u)
    let Y := ∑ i : Fin H, ξ^i.val*(Real.log ((n-i.val:ℕ):ℝ):ℂ)*F (n-i.val)
    have hden : (v:ℝ)^96≤256*((n:ℝ)-H) := by
      have h₁ : (v:ℝ)^96≤128*(A:ℝ) := by exact_mod_cast hAl
      have h₂ : 2*(H:ℝ) ≤ A := by exact_mod_cast hAH
      dsimp only [n]; push_cast; linarith [Nat.cast_nonneg u.val (α:=ℝ)]
    have hfac : (H:ℝ)^2/((n:ℝ)-H)≤256 := by
      rw [div_le_iff₀ (sub_pos.mpr (by exact_mod_cast hn))]
      have h := pow_le_pow_left₀ (Nat.cast_nonneg H (α:=ℝ)) (show (H:ℝ)≤(v:ℝ)^48 by exact_mod_cast hH) 2
      exact h.trans ((show ((v:ℝ)^48)^2=(v:ℝ)^96 by ring).le.trans hden)
    have herr : ‖Y-(Real.log n:ℂ)*S F u‖≤30976*(v:ℝ)^2 :=
      he.trans ((mul_le_mul_of_nonneg_right hfac (by positivity)).trans_eq (by ring))
    have hsplit : S B u=Y-S G u := by
      dsimp only [S,Y,B,n,F,G]; rw [←sum_sub_distrib]; apply sum_congr rfl; intro i _
      rw [log_divisor_decomposition a _ (by have := i.isLt; omega)]
      push_cast; ring
    have hmain : ‖(Real.log n:ℂ)*S F u‖≤(v:ℝ)*‖S F u‖ := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.log_natCast_nonneg n)]
      exact mul_le_mul_of_nonneg_right (hl u) (norm_nonneg _)
    rw [hsplit]
    exact log_difference_square Y (S F u) (S G u) (Real.log n:ℂ) (v:ℝ) (30976*(v:ℝ)^2) herr hmain
  calc
    _ = ∑ u, ‖S B u‖^2 := by simp only [S,B,mul_assoc]
    _ ≤ _ := sum_le_sum (fun u _ => hb u)
    _ = 3*((v:ℝ)^2*(∑ u,‖S F u‖^2)+(∑ u,‖S G u‖^2)+(v:ℝ)^96*(30976*(v:ℝ)^2)^2) := by
      simp only [←mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
    _ ≤ 3*((v:ℝ)^2*(300000*(v:ℝ)^186)+300000*(v:ℝ)^186+(v:ℝ)^96*(30976*(v:ℝ)^2)^2) := by gcongr
    _ ≤ _ := by nlinarith only [pow_le_pow_right₀ hv (show 186≤188 by decide),pow_le_pow_right₀ hv (show 100≤188 by decide),pow_nonneg (Nat.cast_nonneg v (α:=ℝ)) 188]

-- The only remaining term of the actual prime weight on this segment is the
-- long-long convolution. Both Type I terms have been estimated with their signs.
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius in
theorem chen_square_mangoldt_minus_long : ∀ᶠ v : ℕ in atTop, ∀ q A H P V R N z y : ℕ, ∀ [NeZero q],
    ∀ χ : (ZMod q)ˣ, ∀ ξ : ℂ, ‖ξ‖=1 → ‖ξ-ZMod.stdAddChar (-(χ:ZMod q))‖≤1/(v:ℝ)^48 →
    v^8≤q → q≤v^32 → 0<V → P*V*R≤v^64 → v^96≤128*A → A≤2*v^96 → 2*H≤A → V+H≤A →
    v^48≤2*H → H≤v^48 → R≤N → N<(z+1)^11 →
    let vm := ArithmeticFunction.vonMangoldt
    let long := OAI.Problem337.Vaughan.typeIICoefficient P*OAI.Problem337.Vaughan.longPart V vm
    let g (n : ℕ) := ∑ r∈(n+2).divisors.filter (fun r => r≤R), (shiftDiv (chenDivisorInput N z y) r:ℂ)
    (∑ u : Fin (v^96), ‖∑ i : Fin H, let n := A+u.val-i.val
      ξ^i.val*((vm n-long n:ℝ):ℂ)*g n‖^2)≤9000000000*(v:ℝ)^188 := by
  classical
  filter_upwards [chen_square_typeI_shift,chen_square_log_typeI_shift,eventually_ge_atTop (2:ℕ)] with v h₀ h₁ hv
  intro q A H P V R N z y _ χ ξ hξ hclose hq hq' hV hM hAl hAu hAH hVA hHL hH hRN hcut vm long g
  let a := OAI.Problem337.Vaughan.shortPart P (μ : ArithmeticFunction ℝ)
  let f := OAI.Problem337.Vaughan.typeICoefficient P V*(ζ : ArithmeticFunction ℝ)
  let B (h : ArithmeticFunction ℝ) (u : Fin (v^96)) := ∑ i : Fin H, let n := A+u.val-i.val
    ξ^i.val*(h n:ℂ)*g n
  have hPR : P*R≤v^64 := (Nat.mul_le_mul_right R (Nat.le_mul_of_pos_right P hV)).trans hM
  have hA : H≤A := by omega
  have ha : (∑ u, ‖B (a*ArithmeticFunction.log) u‖^2)≤4000000000*(v:ℝ)^188 :=
    h₁ q A H P R N z y χ ξ hξ hclose hq hq' hPR hAl hAu hAH hHL hH hRN hcut
  have hf : (∑ u, ‖B f u‖^2)≤300000*(v:ℝ)^186 :=
    h₀ q A H P V R N z y χ ξ hξ hclose hq hq' hM hA hHL hH hRN hcut
  have he (n : ℕ) (hn : V<n) : vm n-long n=(a*ArithmeticFunction.log) n-f n := by
    have h := congrArg (fun t : ArithmeticFunction ℝ => t n) (OAI.Problem337.Vaughan.vonMangoldt_identity P V)
    change vm n=OAI.Problem337.Vaughan.shortPart V vm n+(a*ArithmeticFunction.log) n-f n+long n at h
    rw [OAI.Problem337.Vaughan.shortPart_apply,if_neg (not_le.mpr hn),zero_add] at h
    linarith only [h]
  have hb (u : Fin (v^96)) : (∑ i : Fin H, let n := A+u.val-i.val
      ξ^i.val*((vm n-long n:ℝ):ℂ)*g n)=B (a*ArithmeticFunction.log) u-B f u := by
    dsimp only [B]; rw [←sum_sub_distrib]; apply sum_congr rfl; intro i _
    rw [he _ (by have := i.isLt; omega)]; push_cast; ring
  have hs (u : Fin (v^96)) : ‖B (a*ArithmeticFunction.log) u-B f u‖^2≤2*‖B (a*ArithmeticFunction.log) u‖^2+2*‖B f u‖^2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (B (a*ArithmeticFunction.log) u) (B f u)) 2
    nlinarith only [h,sq_nonneg (‖B (a*ArithmeticFunction.log) u‖-‖B f u‖)]
  simp_rw [hb]
  have hh := sum_le_sum (s:=(univ:Finset (Fin (v^96)))) (fun u _ => hs u)
  simp only [sum_add_distrib,←mul_sum] at hh
  have hpow := pow_le_pow_right₀ (show (1:ℝ)≤v by exact_mod_cast (show 1≤v by omega)) (show 186≤188 by decide)
  linarith only [hh,ha,hf,hpow,pow_nonneg (Nat.cast_nonneg v (α:=ℝ)) 188]

private noncomputable def vaughanSiftedDifference (P V R N z y n : ℕ) : ℂ :=
  let vm := ArithmeticFunction.vonMangoldt
  let long := OAI.Problem337.Vaughan.typeIICoefficient P*OAI.Problem337.Vaughan.longPart V vm
  ((vm n-long n:ℝ):ℂ)*(∑ r∈(n+2).divisors.filter (fun r => r≤R), (shiftDiv (chenDivisorInput N z y) r:ℂ))

private theorem vaughan_sifted_height : ∀ᶠ v : ℕ in atTop, ∀ P V R N z y n : ℕ, 0<n → n+2≤v^98 →
    R≤N → N<(z+1)^11 → ‖vaughanSiftedDifference P V R N z y n‖≤242*(v:ℝ)^4 := by
  classical
  filter_upwards [joint_scale_constants] with v hc
  intro P V R N z y n hn hcap hRN hcut
  have hv : 1≤v := by have := hc.1; omega
  have hp : 0<v := by omega
  have hr : (1:ℝ)≤v := by exact_mod_cast hv
  have ht (m : ℕ) (hm : 0 < m) (hm' : m≤v^98) : (m.divisors.card:ℝ)≤v := by
    have h := hc.2.2 m (mem_Ioc.mpr ⟨hm,hm'.trans (Nat.pow_le_pow_right hp (by decide))⟩)
    linarith only [h,Nat.cast_nonneg m.divisors.card (α:=ℝ)]
  have hlog (m : ℕ) (hm : 0 < m) (hm' : m≤v^98) : Real.log m≤v := by
    have h := Real.log_le_log (show (0:ℝ) < m by exact_mod_cast hm) (show (m:ℝ)≤(v:ℝ)^98 by exact_mod_cast hm')
    rw [Real.log_pow] at h; norm_num only [Nat.cast_ofNat] at h
    linarith only [hc.2.1,h,Real.log_natCast_nonneg v]
  let vm := ArithmeticFunction.vonMangoldt
  let b := OAI.Problem337.Vaughan.typeIICoefficient P
  let c := OAI.Problem337.Vaughan.longPart V vm
  have hn' : n≤v^98 := by omega
  have he (d : ℕ×ℕ) (hd : d∈n.divisorsAntidiagonal) : |b d.1*c d.2|≤(v:ℝ)^2 := by
    have hprod := (Nat.mem_divisorsAntidiagonal.mp hd).1
    have hdpos : 0 < d.1*d.2 := hprod.symm ▸ hn
    have hd₁ := pos_of_mul_pos_left hdpos (Nat.zero_le d.2)
    have hd₂ := pos_of_mul_pos_right hdpos (Nat.zero_le d.1)
    have hleft := (Nat.le_mul_of_pos_right d.1 hd₂).trans (hprod.le.trans hn')
    have hright := (Nat.le_mul_of_pos_left d.2 hd₁).trans (hprod.le.trans hn')
    have hb := (OAI.Problem337.Vaughan.abs_typeIICoefficient_le_divisors_card P d.1).trans (ht _ hd₁ hleft)
    have hc' := OAI.Problem337.Vaughan.abs_longPart_le V vm d.2
    rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg] at hc'
    rw [abs_mul,pow_two]
    exact mul_le_mul hb (hc'.trans (ArithmeticFunction.vonMangoldt_le_log.trans (hlog _ hd₂ hright))) (abs_nonneg _) (Nat.cast_nonneg _)
  have hlong : |(b*c) n|≤(v:ℝ)^3 := by
    rw [ArithmeticFunction.mul_apply]
    have h := (abs_sum_le_sum_abs _ _).trans (sum_le_sum he)
    have hcard : n.divisorsAntidiagonal.card=n.divisors.card := by rw [←Nat.map_div_right_divisors,card_map]
    rw [sum_const,nsmul_eq_mul,hcard] at h
    exact h.trans ((mul_le_mul_of_nonneg_right (ht n hn hn') (sq_nonneg _)).trans_eq (by ring))
  have hvm : |vm n|≤v := (abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg).le.trans
    (ArithmeticFunction.vonMangoldt_le_log.trans (hlog n hn hn'))
  have hdiff : |vm n-(b*c) n|≤2*(v:ℝ)^3 := by
    have h := (abs_sub (vm n) ((b*c) n)).trans (add_le_add hvm hlong)
    have hpow : (v:ℝ)≤(v:ℝ)^3 := by simpa using pow_le_pow_right₀ hr (show 1≤3 by decide)
    linarith only [h,hpow]
  have hg := (trunc_shift_pt R N z y n hRN hcut).trans (mul_le_mul_of_nonneg_right (ht _ (by omega) hcap) (by norm_num))
  rw [vaughanSiftedDifference,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul hdiff hg (norm_nonneg _) (by positivity)).trans_eq (by ring)

private noncomputable def circleSegment {J : ℕ} [NeZero J] (A P : ℕ) (f : ℕ→ℂ) (u : ZMod J) : ℂ :=
  if A≤u.val ∧ u.val<A+P then f u.val else 0

private theorem segment_forward {J : ℕ} [NeZero J] (A P H : ℕ) (hA : H≤A) (hJ : A+P≤J)
    (f : ℕ→ℂ) (ω u : ZMod J) :
    shortTwist H ω (circleSegment A P f) u =
      ∑ i∈range H, ZMod.stdAddChar (-(ω*(i:ZMod J)))*
        (if A≤u.val+i ∧ u.val+i<A+P then f (u.val+i) else 0) := by
  classical
  unfold shortTwist
  apply sum_congr rfl; intro i hi
  unfold circleSegment
  by_cases hs : A≤(u+(i:ZMod J)).val ∧ (u+(i:ZMod J)).val<A+P
  · have he := (circle_hit_product u (mem_range.mp hi) (hA.trans hs.1) (u+(i:ZMod J)).val_lt).1 (ZMod.natCast_zmod_val _)
    rw [if_pos hs,he,if_pos (he ▸ hs)]
  · rw [if_neg hs]
    have hn : ¬(A≤u.val+i ∧ u.val+i<A+P) := by
      intro hh
      have hj := hh.2.trans_le hJ
      have he : u+(i:ZMod J)=((u.val+i:ℕ):ZMod J) := by rw [Nat.cast_add,ZMod.natCast_zmod_val]
      apply hs; rwa [he,ZMod.val_natCast_of_lt hj]
    rw [if_neg hn]

private theorem reverse_arithmetic_window {J H n : ℕ} [NeZero J] (hH : 0<H) (f : ℕ→ℂ) (ω : ZMod J) :
    ‖∑ i∈range H, ZMod.stdAddChar (-(ω*(i:ZMod J)))*f (n+i)‖ =
      ‖∑ i : Fin H,(ZMod.stdAddChar ω)^i.val*f (n+H-1-i.val)‖ := by
  let T (i : Fin H) := ZMod.stdAddChar (-(ω*(i.val:ZMod J)))*f (n+i.val)
  let c := ZMod.stdAddChar (-(ω*((H-1:ℕ):ZMod J)))
  have h (i : Fin H) : T i.rev=c*((ZMod.stdAddChar ω)^i.val*f (n+H-1-i.val)) := by
    have hi := i.isLt
    have hrev : i.rev.val+i.val=H-1 := by rw [Fin.val_rev]; omega
    have he : (i.rev.val:ZMod J)=((H-1:ℕ):ZMod J)-(i.val:ZMod J) := by
      apply eq_sub_of_add_eq; simpa only [Nat.cast_add] using congrArg (fun x : ℕ => (x:ZMod J)) hrev
    have harg : n+i.rev.val=n+H-1-i.val := by omega
    dsimp only [T,c]
    rw [harg,he,←AddChar.map_nsmul_eq_pow,nsmul_eq_mul,←mul_assoc,←AddChar.map_add_eq_mul]
    congr 2; ring
  have he : (∑ i : Fin H,T i)=c*(∑ i : Fin H,(ZMod.stdAddChar ω)^i.val*f (n+H-1-i.val)) := calc
    _ = ∑ i : Fin H,T i.rev := (Equiv.sum_comp Fin.revPerm T).symm
    _ = _ := by simp_rw [h]; rw [mul_sum]
  have hh := congrArg norm he
  rw [norm_mul,show ‖c‖=1 by simp [c,ZMod.stdAddChar_apply],one_mul] at hh
  simpa only [T,Fin.sum_univ_eq_sum_range (fun i : ℕ => ZMod.stdAddChar (-(ω*(i:ZMod J)))*f (n+i))] using hh

-- Only starts meeting an endpoint of the support need a pointwise estimate.
theorem chen_segment_circle_energy {J : ℕ} [NeZero J] (A P H : ℕ) (hH : 0<H) (hA : H≤A) (hJ : A+P≤J)
    (f : ℕ→ℂ) (ω : ZMod J) (W : ℝ) (hW : 0≤W) (hf : ∀ n∈Ico A (A+P), ‖f n‖≤W) :
    (∑ u : ZMod J, ‖shortTwist H ω (circleSegment A P f) u‖^2)≤
      (∑ j : Fin P, ‖∑ i : Fin H,(ZMod.stdAddChar ω)^i.val*f (A+j.val-i.val)‖^2)+2*H*((H:ℝ)*W)^2 := by
  classical
  let Y (u : ℕ) := ∑ i∈range H,ZMod.stdAddChar (-(ω*(i:ZMod J)))*
    (if A≤u+i ∧ u+i<A+P then f (u+i) else 0)
  let F (j : ℕ) := ‖∑ i : Fin H,(ZMod.stdAddChar ω)^i.val*f (A+j-i.val)‖^2
  let I := (range J).filter fun u => A≤u ∧ u+H≤A+P
  let E := Ico (A-H) A ∪ Ico (A+P-H) (A+P)
  have hpt (u : ℕ) : ‖Y u‖≤(H:ℝ)*W := by
    dsimp only [Y]
    apply (norm_sum_le _ _).trans
    have hh := sum_le_sum (s:=range H) (f:=fun i : ℕ => ‖ZMod.stdAddChar (-(ω*(i:ZMod J)))*(if A≤u+i ∧ u+i<A+P then f (u+i) else 0)‖) (g:=fun _ => W) (fun i _ => by
      rw [norm_mul,show ‖ZMod.stdAddChar (-(ω*(i:ZMod J)))‖=1 by simp [ZMod.stdAddChar_apply],one_mul]
      split_ifs with h
      · exact hf _ (mem_Ico.mpr h)
      · simpa using hW)
    simpa using hh
  have hz (u : ℕ) (hu : u∈range J) (hi : u∉I) (he : u∉E) : Y u=0 := by
    apply sum_eq_zero; intro i h
    have hh := mem_range.mp h
    have hn : ¬(A≤u+i ∧ u+i<A+P) := by
      simp only [I,mem_filter,hu,true_and] at hi
      simp only [E,mem_union,mem_Ico] at he; omega
    simp [hn]
  have hcard : E.card≤2*H := (card_union_le ..).trans (by simp only [Nat.card_Ico]; omega)
  have hsum : (∑ u∈range J,‖Y u‖^2)≤(∑ u∈I,‖Y u‖^2)+∑ u∈E,‖Y u‖^2 := by
    have hle : (∑ u∈range J,‖Y u‖^2)≤∑ u∈I∪E,‖Y u‖^2 := by
      calc _ = ∑ u∈(range J)∩(I∪E),‖Y u‖^2 := by
                 symm; apply sum_subset (inter_subset_left ..)
                 intro u hu hh
                 have h : u∉I∪E := fun h => hh (mem_inter.mpr ⟨hu,h⟩)
                 rw [hz u hu (fun hi => h (mem_union_left _ hi)) (fun he => h (mem_union_right _ he)),norm_zero]; norm_num
           _ ≤ _ := sum_le_sum_of_subset_of_nonneg (inter_subset_right ..) (fun _ _ _ => sq_nonneg _)
    apply hle.trans
    have h := Finset.sum_union_inter (s₁:=I) (s₂:=E) (f:=fun u => ‖Y u‖^2)
    linarith only [h,sum_nonneg (s:=I∩E) (fun u _ => sq_nonneg ‖Y u‖)]
  have hgood (u : ℕ) (hu : u∈I) : ‖Y u‖^2=F (u+H-1-A) := by
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp hu).2
    have he : Y u=∑ i∈range H,ZMod.stdAddChar (-(ω*(i:ZMod J)))*f (u+i) := by
      apply sum_congr rfl; intro i hi; have hh := mem_range.mp hi
      rw [if_pos (show A≤u+i ∧ u+i<A+P by omega)]
    rw [he,reverse_arithmetic_window hH]; dsimp only [F]
    rw [show A+(u+H-1-A)=u+H-1 by omega]
  have hlow : (∑ u∈I,‖Y u‖^2)≤∑ j∈range P,F j := by
    let key (u : ℕ) := u+H-1-A
    have hk : Set.InjOn key (I:Set ℕ) := by
      intro u hu v hv he
      have h₁ := (mem_filter.mp hu).2.1; have h₂ := (mem_filter.mp hv).2.1
      dsimp only [key] at he; omega
    rw [sum_congr rfl hgood]
    change (∑ u∈I,F (key u))≤_
    rw [←sum_image hk]
    exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr (fun u hu => mem_range.mpr (by
      obtain ⟨h₁,h₂⟩ := (mem_filter.mp hu).2; dsimp only [key]; omega))) (fun _ _ _ => sq_nonneg _)
  have hedge := sum_le_sum (s:=E) (fun u _ => pow_le_pow_left₀ (norm_nonneg _) (hpt u) 2)
  rw [sum_const,nsmul_eq_mul] at hedge
  have heq : (∑ u : ZMod J,‖shortTwist H ω (circleSegment A P f) u‖^2)=∑ u∈range J,‖Y u‖^2 := by
    simp_rw [segment_forward A P H hA hJ f ω]
    let e : ZMod J ≃ Fin J := ⟨fun u => ⟨u.val,u.val_lt⟩,fun i => (i.val:ZMod J),
      fun u => ZMod.natCast_zmod_val _,fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)⟩
    exact (Equiv.sum_comp e (fun i : Fin J => ‖Y i.val‖^2)).trans (Fin.sum_univ_eq_sum_range (fun u => ‖Y u‖^2) J)
  rw [heq,Fin.sum_univ_eq_sum_range F P]
  exact hsum.trans (add_le_add hlow (hedge.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _))))

private theorem sifted_segment_energy : ∀ᶠ v : ℕ in atTop, ∀ J A H D P V R N z y : ℕ, ∀ [NeZero J],
    ∀ ω : ZMod J, productMinorCenter (v^8) ω → 0<V → P*V*R≤v^64 → v^96≤128*A → A≤2*v^96 →
    2*H≤A → V+H≤A → v^48≤2*H → H≤v^48 → R≤N → N<(z+1)^11 → D≤v^96 → A+D≤J →
    let f := circleSegment (J:=J) A D (vaughanSiftedDifference P V R N z y)
    (∑ u : ZMod J,‖shortTwist H ω f u‖^2)≤10000000000*(v:ℝ)^188 := by
  classical
  filter_upwards [chen_square_mangoldt_minus_long,vaughan_sifted_height,eventually_ge_atTop (3:ℕ)] with v hmean hpt hv
  intro J A H D P V R N z y _ ω hω hV hM hAl hAu hAH hVA hHL hH hRN hcut hD hJ f
  obtain ⟨q,hq₀,χ,hq,hq',hnear⟩ := hω
  letI : NeZero q := ⟨hq₀.ne'⟩
  let ξ := ZMod.stdAddChar ω
  have hξ : ‖ξ‖=1 := by simp [ξ,ZMod.stdAddChar_apply]
  have hclose : ‖ξ-ZMod.stdAddChar (-((-χ:(ZMod q)ˣ):ZMod q))‖≤1/(v:ℝ)^48 := by
    simp only [AddChar.map_neg_eq_conj,←map_sub] at hnear
    rw [RCLike.norm_conj] at hnear
    simpa only [ξ,Units.val_neg,neg_neg,Nat.cast_pow,←pow_mul,show 8*6=48 by decide] using hnear
  have hh := hmean q A H P V R N z y (-χ) ξ hξ hclose hq (hq'.trans_eq (by ring)) hV hM hAl hAu hAH hVA hHL hH hRN hcut
  have hv₀ : 0<v := by omega
  have hHr : (H:ℝ)≤(v:ℝ)^48 := by exact_mod_cast hH
  have hHp : 0<H := by have := pow_pos hv₀ 48; omega
  let B := vaughanSiftedDifference P V R N z y
  have hfn (n : ℕ) (hn : n∈Ico A (A+D)) : ‖B n‖≤242*(v:ℝ)^4 := by
    obtain ⟨hn₁,hn₂⟩ := mem_Ico.mp hn
    apply hpt P V R N z y n (by omega) _ hRN hcut
    have hlarge := Nat.mul_le_mul_right (v^96) (show 5≤v^2 by have := Nat.pow_le_pow_left hv 2; omega)
    have hpow := pow_pos hv₀ 96
    calc n+2 ≤ 5*v^96 := by omega
         _ ≤ v^2*v^96 := hlarge
         _ = _ := by ring
  have hseg := chen_segment_circle_energy A D H hHp (by omega) hJ B ω (242*(v:ℝ)^4) (by positivity) hfn
  let E (u : ℕ) := ‖∑ i : Fin H,ξ^i.val*B (A+u-i.val)‖^2
  have hfin : (∑ u∈range (v^96),E u)≤9000000000*(v:ℝ)^188 := by
    rw [←Fin.sum_univ_eq_sum_range E]; simpa only [E,B,vaughanSiftedDifference,mul_assoc] using hh
  have hr : (∑ u : Fin D,E u.val)≤9000000000*(v:ℝ)^188 := by
    rw [Fin.sum_univ_eq_sum_range E]
    exact (sum_le_sum_of_subset_of_nonneg (range_mono hD) (fun _ _ _ => sq_nonneg _)).trans hfin
  have hbd : 2*(H:ℝ)*((H:ℝ)*(242*(v:ℝ)^4))^2≤117128*(v:ℝ)^152 := calc
    _ ≤ 2*(v:ℝ)^48*((v:ℝ)^48*(242*(v:ℝ)^4))^2 := by gcongr
    _ = _ := by ring
  have hpow := pow_le_pow_right₀ (show (1:ℝ)≤v by exact_mod_cast (show 1≤v by omega)) (show 152≤188 by decide)
  apply hseg.trans
  change (∑ u : Fin D,E u.val)+_≤_
  linarith only [hr,hbd,hpow,pow_nonneg (Nat.cast_nonneg v (α:=ℝ)) 188]

set_option maxRecDepth 4096 in
private theorem sifted_exception_arithmetic (v H J s E : ℝ) (hv : 0 < v) (hH : 0≤H) (hs : 0 ≤ s)
    (hl : v^48≤2*H) (hj : J≤10*v^96) (hm : s*(v^95)^2≤E)
    (he : H*E≤2048*J*(10000000000*v^188)) : s≤409600000000000*v^46 := by
  have hh : 0<v^238 := pow_pos hv _
  apply le_of_mul_le_mul_right (a:=v^238) _ hh
  calc
    _ = v^48*(s*(v^95)^2) := by ring
    _ ≤ (2*H)*E := mul_le_mul hl hm (mul_nonneg hs (sq_nonneg _)) (by positivity)
    _ ≤ 2*(2048*J*(10000000000*v^188)) := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left he (by norm_num)
    _ ≤ 2*(2048*(10*v^96)*(10000000000*v^188)) := by gcongr
    _ = _ := by ring

-- Exceptional error targets for the entire residual Lambda minus its long-long
-- convolution, against genuine Chen primes. The bound is uniform in the start.
theorem chen_sifted_vaughan_residual_targets : ∀ᶠ v : ℕ in atTop, ∀ J X A H D K P V R N z y : ℕ, ∀ [NeZero J],
    0<K → 16*H*K≤J → J≤128*H*K → J≤10*v^96 → X+H<J →
    0<V → P*V*R≤v^64 → v^96≤128*A → A≤2*v^96 → 2*H≤A → V+H≤A →
    v^48≤2*H → H≤v^48 → R≤N → N<(z+1)^11 → D≤v^96 → A+D≤J →
    let f := circleSegment (J:=J) A D (vaughanSiftedDifference P V R N z y)
    let g (i : ZMod J) : ℂ := if i.val∈roughChenPrimes (X/2) then 1 else 0
    let E (n : ℕ) := targetConvolution (freqPart (minorProductModes (v^8) J K) f) g (n:ZMod J)
    (((Icc X (X+H)).filter (fun n => (v:ℝ)^95≤‖E n‖)).card:ℝ)≤409600000000000*(v:ℝ)^46 := by
  classical
  filter_upwards [sifted_segment_energy,eventually_ge_atTop (2:ℕ)] with v hseg hv
  intro J X A H D K P V R N z y _ hK hw hu hj hx hV hM hAl hAu hAH hVA hHL hH hRN hcut hD hJ f g E
  let L := 10000000000*(v:ℝ)^188
  let T := L/(H:ℝ)^2
  let M := univ.filter fun ω : ZMod J => ¬productMinorCenter (v^8) ω
  have hp : 0<H := by have := pow_pos (by omega : 0 < v) 48; omega
  have hpr : (0:ℝ)<H := by exact_mod_cast hp
  have hmean (ω : ZMod J) (hω : ω∉M) : (∑ u, ‖shortTwist H ω f u‖^2)≤T*(H:ℝ)^2 := by
    dsimp only [T]; rw [div_mul_cancel₀ _ (pow_ne_zero _ hpr.ne')]
    exact hseg J A H D P V R N z y ω (by simpa [M] using hω) hV hM hAl hAu hAH hVA hHL hH hRN hcut hD hJ
  have hsep : ∀ k∈minorProductModes (v^8) J K, ∀ e∈range K, k-(K:ZMod J)+(e:ZMod J)∉M := by
    intro k hk e he; simpa [M] using (mem_filter.mp hk).2 e he
  have hh := chen_minor_window_from_twisted_means hp hK hw hu hx f g _ M T (by dsimp only [T,L]; positivity) hsep hmean
  have hg : (∑ u : ZMod J,‖g u‖^2)≤(J:ℝ) := by
    have h := sum_le_sum (s:=(univ:Finset (ZMod J))) (g:=fun _ => (1:ℝ)) (f:=fun u => ‖g u‖^2) (fun u _ => by
      change ‖g u‖^2≤1; dsimp only [g]; split <;> norm_num)
    simpa [ZMod.card] using h
  have htot : (H:ℝ)*(∑ n∈Icc X (X+H),‖E n‖^2)≤2048*(J:ℝ)*L := calc
    _ ≤ (H:ℝ)*(2048*H*T*J) := mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left hg (by dsimp only [T,L]; positivity))) hpr.le
    _ = _ := by dsimp only [T]; field_simp [hpr.ne'] <;> ring
  let S := (Icc X (X+H)).filter (fun n => (v:ℝ)^95≤‖E n‖)
  have hmark : (S.card:ℝ)*((v:ℝ)^95)^2≤∑ n∈Icc X (X+H),‖E n‖^2 := by
    have h := sum_le_sum (s:=S) (fun n hn => pow_le_pow_left₀ (pow_nonneg (Nat.cast_nonneg v (α:=ℝ)) 95) (mem_filter.mp hn).2 2)
    rw [sum_const,nsmul_eq_mul] at h
    exact h.trans (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => sq_nonneg _))
  have hl : (v:ℝ)^48≤2*(H:ℝ) := by exact_mod_cast hHL
  have hJ' : (J:ℝ)≤10*(v:ℝ)^96 := by exact_mod_cast hj
  exact sifted_exception_arithmetic (v:ℝ) H J S.card _ (by exact_mod_cast (show 0<v by omega)) hpr.le
    (Nat.cast_nonneg _) hl hJ' hmark htot

-- Two congruences cut a row into classes modulo their least common multiple.
private theorem joint_residue_count {q r N : ℕ} [NeZero q] [NeZero r]
    (F : Finset ℕ) (hF : F⊆range N) (hq : ∀ i∈F,∀ j∈F,(i:ZMod q)=(j:ZMod q))
    (hr : ∀ i∈F,∀ j∈F,(i:ZMod r)=(j:ZMod r)) : F.card ≤ N/(q.lcm r)+1 := by
  rw [←card_range (N/(q.lcm r)+1)]
  apply card_le_card_of_injOn (fun i => i/(q.lcm r))
  · intro i hi; exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (hF hi)).le))
  · intro i hi j hj he
    have h₁ := (ZMod.natCast_eq_natCast_iff ..).mp (hq i hi j hj)
    have h₂ := (ZMod.natCast_eq_natCast_iff ..).mp (hr i hi j hj)
    have hh : (Nat.mod i (q.lcm r))=(Nat.mod j (q.lcm r)) := Nat.modEq_and_modEq_iff_modEq_lcm.mp ⟨h₁,h₂⟩
    have e := Nat.mod_add_div i (q.lcm r)
    change i/(q.lcm r)=j/(q.lcm r) at he
    simp only [natMod_library] at hh
    rw [hh,he,Nat.mod_add_div] at e
    exact e.symm

-- A matching condition between the row and column residues costs the joint
-- period in both multiplicities, including when q and r share a prime.
theorem chen_matched_rational_rows (q r K L : ℕ) [NeZero q] [NeZero r] (a : (ZMod q)ˣ)
    (P : ZMod r→ZMod r→Prop) [DecidableRel P]
    (hp : ∀ x y z,P x y → P x z → y=z) (hp' : ∀ x y z,P y x → P z x → y=z)
    (w : ℕ→ℂ) :
    (∑ k∈range K,‖∑ d∈(range L).filter (fun d : ℕ => P (k:ZMod r) (d:ZMod r)),
      ZMod.stdAddChar (-((d:ZMod q)*((a:ZMod q)*(k:ZMod q))))*w d‖^2) ≤
      ((K/(q.lcm r)+1:ℕ):ℝ)*((L/(q.lcm r)+1:ℕ):ℝ)*q*(∑ d∈range L,‖w d‖^2) := by
  classical
  let l := q.lcm r
  let I (x : ZMod r) := (range L).filter (fun d : ℕ => P x (d:ZMod r))
  let F (x : ZMod r) (h : ZMod q) := (I x).filter (fun d : ℕ => (d:ZMod q)=h)
  let W (x : ZMod r) (h : ZMod q) := ∑ d∈F x h,w d
  have hI (x : ZMod r) (h : ZMod q) : (F x h).card ≤ L/l+1 := by
    apply joint_residue_count (q:=q) (r:=r) _ ((filter_subset ..).trans (filter_subset ..))
    · intro i hi j hj; exact (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    · intro i hi j hj; exact hp x _ _ (mem_filter.mp (mem_filter.mp hi).1).2 (mem_filter.mp (mem_filter.mp hj).1).2
  have hrow (k : ℕ) : (∑ d∈I (k:ZMod r),ZMod.stdAddChar (-((d:ZMod q)*((a:ZMod q)*(k:ZMod q))))*w d)=
      ZMod.dft (W (k:ZMod r)) ((a:ZMod q)*(k:ZMod q)) := by
    simp only [ZMod.dft_apply,smul_eq_mul,W,mul_sum]
    rw [←sum_fiberwise_of_maps_to (t:=(univ:Finset (ZMod q))) (fun (d : ℕ) (_ : d∈I (k:ZMod r)) => mem_univ (d:ZMod q))]
    apply sum_congr rfl; intro x _
    apply sum_congr rfl; intro d hd
    rw [(mem_filter.mp hd).2]
  have hW (x : ZMod r) : (∑ y : ZMod q,‖W x y‖^2)≤((L/l+1:ℕ):ℝ)*∑ d∈I x,‖w d‖^2 := by
    have h (y : ZMod q) : ‖W x y‖^2≤((L/l+1:ℕ):ℝ)*(∑ d∈F x y,‖w d‖^2) := by
      have hh := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le (F x y) w) 2).trans (sq_sum_le_card_mul_sum_sq)
      exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hI x y) (sum_nonneg (fun _ _ => sq_nonneg _)))
    apply (sum_le_sum (fun y _ => h y)).trans_eq
    rw [←mul_sum]; congr 1
    exact sum_fiberwise_of_maps_to (fun (d : ℕ) (_ : d∈I x) => mem_univ (d:ZMod q)) _
  have hall : (∑ x : ZMod r, ∑ d∈I x,‖w d‖^2)≤∑ d∈range L,‖w d‖^2 := by
    simp only [I,sum_filter]; rw [sum_comm]
    apply sum_le_sum; intro d _
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    have hc : ((univ:Finset (ZMod r)).filter (fun x => P x (d:ZMod r))).card≤1 :=
      card_le_one.mpr (fun y hy z hz => hp' _ _ _ (mem_filter.mp hy).2 (mem_filter.mp hz).2)
    exact mul_le_of_le_one_left (sq_nonneg _) (by exact_mod_cast hc)
  let V (x : ZMod r × ZMod q) := ‖ZMod.dft (W x.1) ((a:ZMod q)*x.2)‖^2
  let key (k : ℕ) := ((k:ZMod r),(k:ZMod q))
  have hgrp := sum_fiberwise_of_maps_to (s:=range K) (t:=(univ:Finset (ZMod r × ZMod q)))
    (fun (k : ℕ) (_ : k∈range K) => mem_univ (key k)) (fun k => V (key k))
  have hn (x : ZMod r × ZMod q) : ((range K).filter (fun k => key k=x)).card ≤ K/l+1 := by
    apply joint_residue_count (q:=q) (r:=r) _ (filter_subset ..)
    · intro i hi j hj; exact congrArg Prod.snd ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
    · intro i hi j hj; exact congrArg Prod.fst ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have hflat (x : ZMod r × ZMod q) :
      (∑ k∈(range K).filter (fun k => key k=x),V (key k))≤((K/l+1:ℕ):ℝ)*V x := by
    rw [sum_congr rfl (fun k hk => congrArg V (mem_filter.mp hk).2),sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn x) (sq_nonneg _)
  have hspec (x : ZMod r) : (∑ h : ZMod q,V (x,h))≤(q:ℝ)*(((L/l+1:ℕ):ℝ)*∑ d∈I x,‖w d‖^2) := by
    change (∑ h : ZMod q, ‖ZMod.dft (W x) ((a:ZMod q)*h)‖^2)≤_
    rw [←show (∑ h : ZMod q,‖ZMod.dft (W x) h‖^2)=(∑ h : ZMod q,‖ZMod.dft (W x) ((a:ZMod q)*h)‖^2)
      from (Equiv.sum_comp (Equiv.ofBijective (fun h : ZMod q => (a:ZMod q)*h) a.mulLeft_bijective) (fun h => ‖ZMod.dft (W x) h‖^2)).symm,cycle_parseval]
    exact mul_le_mul_of_nonneg_left (hW x) (Nat.cast_nonneg q)
  change (∑ k∈range K,‖∑ d∈I (k:ZMod r),_‖^2)≤_
  simp_rw [hrow]
  change (∑ k∈range K,V (key k))≤_
  rw [←hgrp]
  apply (sum_le_sum (fun x _ => hflat x)).trans
  rw [←mul_sum,Fintype.sum_prod_type]
  have h := sum_le_sum (fun x (_ : x∈(univ:Finset (ZMod r))) => hspec x)
  simp only [←mul_sum] at h
  exact (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hall (by positivity)) (by positivity))) (by positivity)).trans_eq (by ring)

theorem chen_shifted_rational_rows (q r K L offset : ℕ) [NeZero q] [NeZero r] (a : (ZMod q)ˣ) (c : (ZMod r)ˣ)
    (w : ℕ→ℂ) :
    (∑ k∈range K, ‖∑ d∈(range L).filter (fun d : ℕ => (k:ZMod r)*((offset:ZMod r)+(d:ZMod r))=(c:ZMod r)),
      ZMod.stdAddChar (-((d:ZMod q)*((a:ZMod q)*(k:ZMod q))))*w d‖^2) ≤
      ((K/(q.lcm r)+1:ℕ):ℝ)*((L/(q.lcm r)+1:ℕ):ℝ)*q*(∑ d∈range L,‖w d‖^2) := by
  let P (x y : ZMod r) := x*((offset:ZMod r)+y)=(c:ZMod r)
  apply chen_matched_rational_rows q r K L a P _ _ w
  · intro x y z h₁ h₂
    change x*_=↑c at h₁ h₂
    have hx : IsUnit (x*((offset:ZMod r)+y)) := h₁.symm ▸ c.isUnit
    obtain ⟨u,heu⟩ := isUnit_of_mul_isUnit_left hx
    exact add_left_cancel (u.mulLeft_bijective.injective (by rw [heu]; exact h₁.trans h₂.symm))
  · intro x y z h₁ h₂
    change _*((offset:ZMod r)+x)=↑c at h₁ h₂
    have hx : IsUnit (y*((offset:ZMod r)+x)) := h₁.symm ▸ c.isUnit
    obtain ⟨u,heu⟩ := isUnit_of_mul_isUnit_right hx
    exact u.mulLeft_bijective.injective (by rw [heu,mul_comm _ y,mul_comm _ z]; exact h₁.trans h₂.symm)

private theorem weighted_rows_l2 {ι κ : Type*} (S : Finset ι) (I : Finset κ) (w : ι→ℝ)
    (hw : ∀ i∈S,0<w i) (B : ℝ) (z : ι→κ→ℂ)
    (hz : ∀ i∈S,(∑ j∈I,‖z i j‖^2)≤(w i)^2*B) :
    (∑ j∈I,‖∑ i∈S,z i j‖^2)≤(∑ i∈S,w i)^2*B := by
  classical
  rcases S.eq_empty_or_nonempty with hs|hs
  · simp [hs]
  have hW := sum_pos hw hs
  have hpt (j : κ) : ‖∑ i∈S,z i j‖^2≤(∑ i∈S,w i)*(∑ i∈S,‖z i j‖^2/w i) := by
    have he := (div_le_iff₀ hW).mp (sq_sum_div_le_sum_sq_div S (fun i => ‖z i j‖) hw)
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S _) 2).trans (he.trans_eq (mul_comm ..))
  have hh := sum_le_sum (fun j (_ : j∈I) => hpt j)
  rw [←mul_sum,sum_comm] at hh
  have hk (i : ι) (hi : i∈S) : (∑ j∈I,‖z i j‖^2/w i)≤w i*B := by
    rw [←sum_div,div_le_iff₀ (hw _ hi)]; exact (hz i hi).trans_eq (by ring)
  have hb := sum_le_sum hk
  rw [←sum_mul] at hb
  exact hh.trans ((mul_le_mul_of_nonneg_left hb hW.le).trans_eq (by ring))

private theorem lcm_reciprocal_sum (q R : ℕ) (hq : 0<q) :
    (∑ r∈Ioc 0 R,1/((q.lcm r:ℕ):ℝ))≤(q.divisors.card:ℝ)*(harmonic R:ℝ)/q := by
  classical
  let D := q.divisors
  have hqr : (0:ℝ)<q := by exact_mod_cast hq
  have hpoint (r : ℕ) (hr : r∈Ioc 0 R) : 1/((q.lcm r:ℕ):ℝ)≤
      1/(q:ℝ)*∑ d∈D,(if d∣r then (d:ℝ)*(1/(r:ℝ)) else 0) := by
    let g := q.gcd r
    have hg : g∈D := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,hq.ne'⟩
    have hin : g∣r := Nat.gcd_dvd_right ..
    have haux := single_le_sum (s:=D) (f:=fun d : ℕ => if d∣r then (d:ℝ)*(1/(r:ℝ)) else 0)
      (fun d _ => by split <;> positivity) hg
    rw [if_pos hin] at haux
    have hrr : (0:ℝ)<r := by exact_mod_cast (mem_Ioc.mp hr).1
    have hll : (0:ℝ)<((q.lcm r:ℕ):ℝ) := by exact_mod_cast Nat.lcm_pos hq (mem_Ioc.mp hr).1
    have he : (g:ℝ)*((q.lcm r:ℕ):ℝ)=(q:ℝ)*r := by exact_mod_cast Nat.gcd_mul_lcm q r
    calc _ = 1/(q:ℝ)*((g:ℝ)*(1/(r:ℝ))) := by field_simp [hrr.ne',hqr.ne',hll.ne']; linarith only [he]
         _ ≤ _ := mul_le_mul_of_nonneg_left haux (by positivity)
  have hd (d : ℕ) (h : d∈D) : (∑ r∈Ioc 0 R,(if d∣r then (d:ℝ)*(1/(r:ℝ)) else 0))≤(harmonic R:ℝ) := by
    have dp := Nat.pos_of_mem_divisors h
    have hh := sum_multiples_reciprocal R d dp
    have he (r : ℕ) : (if d∣r then (d:ℝ)*(1/(r:ℝ)) else 0)=(d:ℝ)*(if d∣r then 1/(r:ℝ) else 0) := by split_ifs <;> simp
    simp_rw [he]; rw [←mul_sum]
    exact (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg d)).trans_eq (by field_simp [show (d:ℝ)≠0 by exact_mod_cast dp.ne'])
  have h := sum_le_sum hpoint
  rw [←mul_sum,sum_comm] at h
  have hD := sum_le_sum hd
  rw [sum_const,nsmul_eq_mul] at hD
  exact h.trans ((mul_le_mul_of_nonneg_left hD (by positivity)).trans_eq (by dsimp only [D]; ring))

private theorem sampled_quotient_le (n l : ℕ) (hl : 0<l) (hn : l≤n) :
    ((n/l+1:ℕ):ℝ)≤2*n/(l:ℝ) := by
  have hp : (0:ℝ)<l := by exact_mod_cast hl
  have h : (1:ℝ)≤(n:ℝ)/l := (one_le_div hp).mpr (by exact_mod_cast hn)
  exact (cast_quotient_succ_le n l).trans (by linarith only [h,show 2*(n:ℝ)/l=2*((n:ℝ)/l) by ring])

-- The modulus dependence is harmonic throughout q*R ≤ min K L. Signed weights
-- and the genuine shift k*(offset+d)+2 are allowed even if a modulus divides q.
theorem chen_many_shifted_fourier_rows (q R K L offset : ℕ) [NeZero q] (a : (ZMod q)ˣ)
    (S : Finset ℕ) (hS : ∀ r∈S,0<r ∧ r≤R ∧ Nat.Coprime 2 r)
    (hK : q*R≤K) (hL : q*R≤L) (c w : ℕ→ℂ) (W : ℝ) (hW : 0≤W) (hc : ∀ r∈S,‖c r‖≤W) :
    let phase (k d : ℕ) := ZMod.stdAddChar (-((d:ZMod q)*((a:ZMod q)*(k:ZMod q))))
    let F (r k : ℕ) := ∑ d∈(range L).filter (fun d => r∣k*(offset+d)+2),phase k d*w d
    (q:ℝ)*(∑ k∈range K, ‖∑ r∈S,c r*F r k‖^2)≤
      4*(W*(q.divisors.card:ℝ)*(harmonic R:ℝ))^2*K*L*(∑ d∈range L,‖w d‖^2) := by
  classical
  intro phase F
  let E := ∑ d∈range L,‖w d‖^2
  let g (r : ℕ) := 1/((q.lcm r:ℕ):ℝ)
  let A := 4*W^2*(K:ℝ)*L*q*E
  have hnE : 0≤E := sum_nonneg (fun _ _ => sq_nonneg _)
  have hA : 0≤A := by dsimp only [A]; positivity
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hp (r : ℕ) (hr : r∈S) : 0<g r := by
    have h : (0:ℝ)<((q.lcm r:ℕ):ℝ) := by exact_mod_cast Nat.lcm_pos (NeZero.pos q) (hS r hr).1
    exact one_div_pos.mpr h
  have hrow (r : ℕ) (hr : r∈S) : (∑ k∈range K,‖c r*F r k‖^2)≤g r^2*A := by
    obtain ⟨hr₀,hrR,hrc⟩ := hS r hr
    letI : NeZero r := ⟨hr₀.ne'⟩
    let x := -(ZMod.unitOfCoprime 2 hrc)
    have heq (k d : ℕ) : r∣k*(offset+d)+2 ↔
        (k:ZMod r)*((offset:ZMod r)+(d:ZMod r))=(x:ZMod r) := by
      rw [←ZMod.natCast_eq_zero_iff]
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,x,Units.val_neg,ZMod.coe_unitOfCoprime,Nat.cast_two,eq_neg_iff_add_eq_zero]
    have h := chen_shifted_rational_rows q r K L offset a x w
    simp_rw [←heq] at h
    let l := q.lcm r
    have hl : 0<l := Nat.lcm_pos (NeZero.pos q) hr₀
    have hcap := (Nat.le_of_dvd (Nat.mul_pos (NeZero.pos q) hr₀) (Nat.lcm_dvd_mul q r)).trans (Nat.mul_le_mul_left q hrR)
    have h₁ := sampled_quotient_le K l hl (hcap.trans hK)
    have h₂ := sampled_quotient_le L l hl (hcap.trans hL)
    change (∑ k∈range K,‖F r k‖^2)≤_*_*_*E at h
    simp only [norm_mul,mul_pow,←mul_sum]
    calc _ ≤ W^2*(((K/l+1:ℕ):ℝ)*((L/l+1:ℕ):ℝ)*q*E) := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hc r hr) 2) h
                (sum_nonneg (fun _ _ => sq_nonneg _)) (sq_nonneg _)
         _ ≤ W^2*((2*K/(l:ℝ))*(2*L/(l:ℝ))*q*E) := by gcongr
         _ = _ := by dsimp only [g,A,l]; ring
  have hsum := weighted_rows_l2 S (range K) g hp A (fun r k => c r*F r k) hrow
  have hsub : S⊆Ioc 0 R := fun r hr => mem_Ioc.mpr ⟨(hS r hr).1,(hS r hr).2.1⟩
  have hmass := (sum_le_sum_of_subset_of_nonneg (f:=g) hsub (fun _ _ _ => by dsimp only [g]; positivity)).trans (lcm_reciprocal_sum q R (NeZero.pos q))
  have he := hsum.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg (fun r hr => (hp r hr).le)) hmass 2) hA)
  apply (mul_le_mul_of_nonneg_left he hq.le).trans_eq
  dsimp only [A,E]; field_simp [hq.ne'] <;> ring

private theorem shifted_divisor_block_norm (S : Finset ℕ) (c : ℕ→ℂ) (W : ℝ) (hW : 0≤W)
    (hc : ∀ r∈S,‖c r‖≤W) (n : ℕ) :
    ‖∑ r∈S, if r∣n+2 then c r else 0‖≤((n+2).divisors.card:ℝ)*W := by
  classical
  rw [←sum_filter]
  have hD : (S.filter fun r => r∣n+2)⊆(n+2).divisors := fun r hr =>
    Nat.mem_divisors.mpr ⟨(mem_filter.mp hr).2,by omega⟩
  have h := (norm_sum_le (S.filter fun r => r∣n+2) c).trans (sum_le_sum (fun r hr => hc r (mem_filter.mp hr).1))
  rw [sum_const,nsmul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hD) hW)

-- The sieve divisors are summed together before paying the two endpoint errors.
-- In the interior the least common multiple controls both Fourier multiplicities.
theorem chen_many_shifted_short_mean (q R K L H V D U : ℕ) [NeZero q] (a : (ZMod q)ˣ)
    (S : Finset ℕ) (hS : ∀ r∈S,0<r ∧ r≤R ∧ Nat.Coprime 2 r)
    (hK : 0<K) (hL : 0<L) (hH : H≤V*(K*L)) (hrK : q*R≤2*K) (hrL : q*R≤L)
    (c : ℕ→ℂ) (b : ℕ→ℕ→ℂ) (w : ℕ→ℂ) (W T : ℝ) (hW : 0≤W) (hT : 0≤T)
    (hc : ∀ r∈S,‖c r‖≤W) (hb : ∀ k j,‖b k j‖≤1) (hw : ∀ d,‖w d‖≤1)
    (hτ : ∀ k∈Ico K (2*K),∀ j∈range D,∀ s∈range L,((k*(j*L+s)+2).divisors.card:ℝ)≤T) :
    let σ (n : ℕ) := ∑ r∈S, if r∣n+2 then c r else 0
    let F (u : ℕ) := productWindow K L H D u (fun k j s => σ (k*(j*L+s))*b k j*w (j*L+s)*bilinearPhase q a k (j*L+s))
    (∑ u∈range U,‖F u‖^2)≤2*((K*(V+1):ℕ):ℝ)*(H+1)*D*
      (8*(W*(q.divisors.card:ℝ)*(harmonic R:ℝ))^2*K*L^2/q)+
      2*U*(2*(K:ℝ)*L*(T*W))^2 := by
  classical
  intro σ F
  let Z (k j : ℕ) := ∑ s∈range L,σ (k*(j*L+s))*b k j*w (j*L+s)*bilinearPhase q a k (j*L+s)
  let G (u : ℕ) := ∑ t∈productBins K L H D u,Z t.1 t.2
  let B := 8*(W*(q.divisors.card:ℝ)*(harmonic R:ℝ))^2*K*L^2/q
  have hchar (k n : ℕ) : ‖bilinearPhase q a k n‖=1 := by simp [bilinearPhase,ZMod.stdAddChar_apply]
  have hdiff (u : ℕ) : ‖F u-G u‖≤2*(K:ℝ)*L*(T*W) := by
    apply product_cut_error K L H D u hK hL _ _ (mul_nonneg hT hW)
    intro k hk j hj s hs
    simp only [norm_mul,hchar,mul_one]
    apply (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hw _)).trans
    exact (mul_le_of_le_one_right (norm_nonneg _) (hb k j)).trans
      ((shifted_divisor_block_norm S c W hW hc _).trans (mul_le_mul_of_nonneg_right (hτ k hk j hj s hs) hW))
  have hrow (j : ℕ) : (∑ k∈Ico K (2*K),‖Z k j‖^2)≤B := by
    let Y (k : ℕ) := ∑ r∈S,c r*∑ s∈(range L).filter (fun s => r∣k*(j*L+s)+2),bilinearPhase q a k s*w (j*L+s)
    have he (k : ℕ) : Z k j=(b k j*bilinearPhase q a k (j*L))*Y k := by
      dsimp only [Z,Y,σ]
      simp only [sum_filter,mul_sum,sum_mul]
      rw [sum_comm]; apply sum_congr rfl; intro r _
      apply sum_congr rfl; intro s _
      split_ifs
      · simp only [bilinearPhase,Nat.cast_add,add_mul,neg_add,AddChar.map_add_eq_mul]; ring
      · ring
    have hsub : Ico K (2*K)⊆range (2*K) := fun k hk => mem_range.mpr (mem_Ico.mp hk).2
    have hsmall (k : ℕ) : ‖Z k j‖^2≤‖Y k‖^2 := by
      rw [he,norm_mul,norm_mul,hchar,mul_one]
      exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_le_of_le_one_left (norm_nonneg _) (hb _ _)) 2
    have h := chen_many_shifted_fourier_rows q R (2*K) L (j*L) a S hS hrK hrL c (fun s => w (j*L+s)) W hW hc
    have hew := sum_le_sum (s:=range L) (g:=fun _ => (1:ℝ)^2) (fun s _ => pow_le_pow_left₀ (norm_nonneg _) (hw (j*L+s)) 2)
    simp only [one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at hew
    have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
    apply (sum_le_sum (fun k _ => hsmall k)).trans ((sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans ?_)
    dsimp only [B]; rw [le_div_iff₀ hq,mul_comm _ (q:ℝ)]
    change (q:ℝ)*(∑ k∈range (2*K),‖Y k‖^2)≤_*_*_*_ at h
    exact h.trans ((mul_le_mul_of_nonneg_left hew (by positivity)).trans_eq (by push_cast; ring))
  have hZ : (∑ t∈(Ico K (2*K))×ˢ(range D),‖Z t.1 t.2‖^2)≤D*B := by
    rw [sum_product,sum_comm]; exact (sum_le_sum (fun j _ => hrow j)).trans_eq (by simp)
  have hG := (anchored_product_energy K L H V D U hK hL hH (fun t => Z t.1 t.2)).trans
    (mul_le_mul_of_nonneg_left hZ (by positivity))
  have hpt (u : ℕ) : ‖F u‖^2≤2*‖G u‖^2+2*(2*(K:ℝ)*L*(T*W))^2 := by
    have h := norm_add_le (F u-G u) (G u)
    rw [sub_add_cancel] at h
    have h' := pow_le_pow_left₀ (norm_nonneg _) (h.trans (add_le_add (hdiff u) le_rfl)) 2
    nlinarith only [h',sq_nonneg (2*(K:ℝ)*L*(T*W)-‖G u‖)]
  have hh := sum_le_sum (s:=range U) (fun u _ => hpt u)
  rw [sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul] at hh
  change (∑ u∈range U,‖G u‖^2)≤_*_*(D*B) at hG
  change (∑ u∈range U,‖F u‖^2)≤_*_*_*_*B+_
  linarith only [hh,hG]

private theorem chen_prefix_means (Q U : ℕ) [NeZero Q] (c : ℕ→ℕ) (hc : ∀ u,c u≤Q)
    (Z : ℕ→ℕ→ℂ) (M : ℝ) (hM : 0≤M) (h : ∀ a : ℕ→ℂ, (∀ d,‖a d‖≤1) →
      (∑ u∈range U,‖∑ d∈range Q,a d*Z u d‖^2)≤M) :
    (∑ u∈range U,‖∑ d∈range (c u),Z u d‖^2)≤(1+2*(harmonic Q:ℝ))^2*M := by
  classical
  let Y (u : ℕ) (j : ZMod Q) := Z u j.val
  let e : ZMod Q ≃ Fin Q := ⟨fun j => ⟨j.val,j.val_lt⟩,fun i => (i.val:ZMod Q),
    fun j => ZMod.natCast_zmod_val j,fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)⟩
  have he (u : ℕ) (k : ZMod Q) : ZMod.dft (Y u) k=∑ d∈range Q,ZMod.stdAddChar (-((d:ZMod Q)*k))*Z u d := by
    let f (d : ℕ) := ZMod.stdAddChar (-((d:ZMod Q)*k))*Z u d
    rw [ZMod.dft_apply]
    have h₁ : (∑ j : ZMod Q, f j.val)=∑ d∈range Q,f d :=
      (Equiv.sum_comp e (fun i : Fin Q => f i.val)).trans (Fin.sum_univ_eq_sum_range f Q)
    simpa only [f,ZMod.natCast_zmod_val,Y,smul_eq_mul] using h₁
  have hh := chen_varying_divisor_cut Q U c hc Y M hM (fun k => by
    simp_rw [he]; exact h _ (fun d => by simp [ZMod.stdAddChar_apply]))
  have hrow (u : ℕ) : (∑ d∈range (c u),Y u (d:ZMod Q))=∑ d∈range (c u),Z u d :=
    sum_congr rfl (fun d hd => congrArg (Z u) (ZMod.val_natCast_of_lt ((mem_range.mp hd).trans_le (hc u))))
  simpa only [hrow] using hh

private theorem divisor_cut_switch (H Q : ℕ) (n : Fin H→ℕ) (w : Fin H→ℂ) (a : ℕ→ℂ) :
    (∑ d∈range Q,a d*(∑ i : Fin H,if d∈(n i).divisors then w i else 0))=
      ∑ i : Fin H,w i*(∑ d∈(n i).divisors,if d < Q then a d else 0) := by
  classical
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro i _
  let S := (range Q)∩(n i).divisors
  calc
    _ = ∑ d∈S,a d*w i := by
      classical
      simp only [S,←filter_mem_eq_inter,sum_filter]
      apply sum_congr rfl; intro d _
      split_ifs <;> simp
    _ = ∑ d∈(n i).divisors,w i*(if d < Q then a d else 0) := by
      rw [show S=((n i).divisors).filter (fun d => d < Q) by ext d; simp [S,and_comm],sum_filter]
      apply sum_congr rfl; intro d _
      split_ifs <;> ring

-- The divisor limit can depend on the translate, including its exact square root.
theorem chen_moving_short_divisors : ∀ᶠ v : ℕ in atTop, ∀ q A H D R N z y : ℕ, ∀ [NeZero q],
    ∀ χ : (ZMod q)ˣ, ∀ ξ : ℂ, ‖ξ‖=1 → ‖ξ-ZMod.stdAddChar (-(χ:ZMod q))‖≤1/(v:ℝ)^48 →
    v^8≤q → q≤v^32 → D*R≤v^64 → H≤A → v^48≤2*H → H≤v^48 → R≤N → N<(z+1)^11 →
    ∀ c : ℕ→ℕ, (∀ u,c u≤D) →
    let g (n : ℕ) := ∑ r∈(n+2).divisors.filter (fun r => r≤R), (shiftDiv (chenDivisorInput N z y) r:ℂ)
    (∑ u∈range (v^96),‖∑ i : Fin H, let n:=A+u-i.val
      ξ^i.val*g n*((n.divisors.filter (fun d => d≤c u)).card:ℂ)‖^2) ≤
      (1+2*(harmonic (D+1):ℝ))^2*(300000*(v:ℝ)^186) := by
  classical
  filter_upwards [square_short_divisor_shift,eventually_ge_atTop (121:ℕ)] with v hmean hv
  intro q A H D R N z y _ χ ξ hξ hclose hq hq' hDR hA hHL hH hRN hcut c hc g
  let n (u : ℕ) (i : Fin H) := A+u-i.val
  let w (u : ℕ) (i : Fin H) := ξ^i.val*g (n u i)
  let Z (u d : ℕ) := ∑ i : Fin H, if d∈(n u i).divisors then w u i else 0
  let M := 300000*(v:ℝ)^186
  have hZ (a : ℕ→ℂ) (ha : ∀ d,‖a d‖≤1) :
      (∑ u∈range (v^96),‖∑ d∈range (D+1),a d*Z u d‖^2)≤M := by
    let b (d : ℕ) := if d < D+1 then a d else 0
    have hb (d : ℕ) : ‖b d‖≤1 := by dsimp only [b]; split <;> simp [ha]
    have hz (d : ℕ) (hd : D < d) : b d=0 := if_neg (by omega)
    have hh := hmean q A H D R N z y χ ξ hξ hclose hq hq' hDR hA hHL hH hRN hcut b hz (fun d _ => by
      exact (mul_le_mul_of_nonneg_right (hb d) (by norm_num : (0:ℝ)≤121)).trans
        (by simpa using (show (121:ℝ)≤v by exact_mod_cast hv)))
    rw [←Fin.sum_univ_eq_sum_range (fun u : ℕ => ‖∑ d∈range (D+1),a d*Z u d‖^2)]
    apply (sum_le_sum (fun u _ => le_of_eq ?_)).trans hh
    rw [divisor_cut_switch H (D+1) (n u.val) (w u.val) a]
    congr 2; apply sum_congr rfl; intro i _
    dsimp only [w,n,g,b]; ring
  have hh := chen_prefix_means (D+1) (v^96) (fun u => c u+1) (fun u => by have := hc u; omega) Z M (by dsimp [M]; positivity) hZ
  have he (u : ℕ) : (∑ d∈range (c u+1),Z u d)=∑ i : Fin H,w u i*(((n u i).divisors.filter (fun d => d≤c u)).card:ℂ) := by
    have hk := divisor_cut_switch H (c u+1) (n u) (w u) (fun _ => 1)
    simpa only [one_mul,Nat.lt_succ_iff,Finset.sum_boole,Z] using hk
  simpa only [he,w,n,M] using hh

private theorem windowMask_reverse {J : ℕ} [NeZero J] (K m n : ℕ) :
    ‖windowMask (J:=J) K m (n:ZMod J)‖=‖windowMask (J:=J) K n (m:ZMod J)‖ := by
  have he : windowMask (J:=J) K m (n:ZMod J)=starRingEnd ℂ (windowMask (J:=J) K n (m:ZMod J)) := by
    simp only [windowMask,map_sum]
    apply sum_congr rfl; intro r _
    rw [←AddChar.map_neg_eq_conj]; congr 1; ring
  rw [he,RCLike.norm_conj]

private noncomputable def chenFejerMass (J B x n : ℕ) [NeZero J] : ℝ :=
  ∑ t∈(roughChenPrimes x)×ˢ(roughChenPrimes x),‖windowMask (J:=J) B n ((t.1+t.2:ℕ):ZMod J)‖^2

private theorem fejer_interval_mass {J : ℕ} [NeZero J] (A M B x n : ℕ) (hn : n∈Icc A (A+M))
    (hw : 16*M*B≤J) :
    (B:ℝ)^2*(∑ m∈Icc A (A+M),((dyadicChenPairs x m).card:ℝ))≤4*chenFejerMass J B x n := by
  classical
  let I := Icc A (A+M)
  let P := (roughChenPrimes x)×ˢ(roughChenPrimes x)
  let S := P.filter fun t => t.1+t.2∈I
  let F (t : ℕ×ℕ) := ‖windowMask (J:=J) B n ((t.1+t.2:ℕ):ZMod J)‖^2
  have he (m : ℕ) (hm : m∈I) : S.filter (fun t => t.1+t.2=m)=dyadicChenPairs x m := by
    ext t
    simp only [S,P,dyadicChenPairs,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2 ▸ hm⟩,h.2⟩⟩
  have hcount : (S.card:ℝ)=∑ m∈I,((dyadicChenPairs x m).card:ℝ) := by
    exact_mod_cast (card_eq_sum_card_fiberwise (fun t (ht : t∈S) => (mem_filter.mp ht).2)).trans
      (sum_congr rfl (fun m hm => congrArg card (he m hm)))
  have hh (t : ℕ×ℕ) (ht : t∈S) : (B:ℝ)^2≤4*F t := by
    let m := t.1+t.2
    obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp ht).2
    obtain ⟨hn₁,hn₂⟩ := mem_Icc.mp hn
    have hb : (B:ℝ)≤2*‖windowMask (J:=J) B n (m:ZMod J)‖ := by
      by_cases ho : n ≤ m
      · apply windowMask_lower hw (mem_Icc.mpr ⟨ho,?_⟩)
        dsimp only [m]; omega
      · rw [windowMask_reverse B n m]
        apply windowMask_lower hw (mem_Icc.mpr ⟨by omega,?_⟩)
        dsimp only [m]; omega
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hb 2).trans_eq (by dsimp only [F,m]; ring)
  change (B:ℝ)^2*(∑ m∈I,_)≤4*∑ t∈P,F t
  rw [←hcount]
  have h := sum_le_sum hh
  rw [sum_const,nsmul_eq_mul,←mul_sum,mul_comm (S.card:ℝ)] at h
  exact h.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun t _ _ => sq_nonneg _)) (by norm_num))

-- The convolution uses the actual indicator of the dyadic Chen primes on both sides.
-- Its positive low-frequency component involves only differences r-s with r,s<B.
theorem chen_fejer_spectrum (J B x n : ℕ) [NeZero J] :
    (chenFejerMass J B x n:ℂ)=∑ r∈range B,∑ s∈range B,
      ZMod.stdAddChar (-((n:ZMod J)*((r:ZMod J)-(s:ZMod J))))*
      (∑ p∈roughChenPrimes x,ZMod.stdAddChar ((p:ZMod J)*((r:ZMod J)-(s:ZMod J))))^2 := by
  classical
  let P := roughChenPrimes x
  let ν (r s : ℕ) := (r:ZMod J)-(s:ZMod J)
  let e (p q r s : ℕ) := ZMod.stdAddChar (-((n:ZMod J)*ν r s))*
    (ZMod.stdAddChar ((p:ZMod J)*ν r s)*ZMod.stdAddChar ((q:ZMod J)*ν r s))
  have he (p q : ℕ) : ((‖windowMask (J:=J) B n ((p+q:ℕ):ZMod J)‖^2:ℝ):ℂ)=∑ r∈range B,∑ s∈range B,e p q r s := by
    rw [Complex.ofReal_pow,←Complex.mul_conj']
    simp only [windowMask,map_sum]
    rw [sum_mul]
    simp_rw [mul_sum]
    apply sum_congr rfl; intro r _
    apply sum_congr rfl; intro s _
    simp only [e,ν,←AddChar.map_neg_eq_conj,←AddChar.map_add_eq_mul,Nat.cast_add]
    congr 1; ring
  simp only [chenFejerMass,Complex.ofReal_sum,sum_product]
  simp_rw [he]
  change (∑ p∈P,∑ q∈P,∑ r∈range B,∑ s∈range B,e p q r s)=_
  conv_lhs => enter [2,p]; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl; intro r _
  conv_lhs => enter [2,p]; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl; intro s _
  simp only [sq,e,ν,P,mul_sum,sum_mul]
  apply sum_congr rfl; intro p _
  apply sum_congr rfl; intro q _
  ring

theorem chen_true_low_frequency_floor : ∃ c K : ℝ, 0<c ∧ 0<K ∧ ∀ᶠ b : ℕ in atTop,
    ∀ J A M B : ℕ, ∀ [NeZero J], 4*b≤A → A≤4*b+3 → M≤b/2 → 3*b≤M^2 →
    K*(3*b)≤(M:ℝ)*Real.log ((3*b:ℕ):ℝ) → 16*M*B≤J → ∀ n∈Icc A (A+M),
      c*((3*b:ℕ):ℝ)*M*(B:ℝ)^2 ≤ chenFejerMass J B (3*b) n*(Real.log ((3*b:ℕ):ℝ))^4 := by
  classical
  obtain ⟨c,K,hc,hK,hm⟩ := interval_pair_mass
  refine ⟨c/4,K,by positivity,hK,?_⟩
  filter_upwards [hm] with b hb
  intro J A M B _ hA hA' hM hM' hK' hw n hn
  have h := hb A M hA hA' hM hM' hK'
  rw [←sum_mul] at h
  have h₁ := fejer_interval_mass (J:=J) A M B (3*b) n hn hw
  have h₂ := mul_le_mul_of_nonneg_right h₁ (pow_nonneg (Real.log_natCast_nonneg (3*b)) 4)
  have h₃ := mul_le_mul_of_nonneg_left h (sq_nonneg (B:ℝ))
  linarith only [h₂,h₃]


-- Several products can contribute to the same divisor d. The Fourier completion
-- is performed in their shared cutoff variable, without summing a separate error
-- for every small cofactor.
theorem chen_weighted_divisor_prefix : ∀ᶠ v : ℕ in atTop, ∀ q A H D R N z y Q : ℕ,
    ∀ [NeZero q] [NeZero Q], ∀ χ : (ZMod q)ˣ, ∀ ξ : ℂ, ‖ξ‖=1 →
    ‖ξ-ZMod.stdAddChar (-(χ:ZMod q))‖≤1/(v:ℝ)^48 → v^8≤q → q≤v^32 →
    D*R≤v^64 → H≤A → v^48≤2*H → H≤v^48 → R≤N → N<(z+1)^11 →
    ∀ c : ℕ→ℕ, (∀ u,c u≤Q) → ∀ k : ℕ→ℕ→ℂ, (∀ d j,D < d → k d j=0) →
    (∀ d∈Icc 1 (v^64),(∑ j∈range Q,‖k d j‖)*121≤v) →
    let g (n : ℕ) := ∑ r∈(n+2).divisors.filter (fun r => r≤R), (shiftDiv (chenDivisorInput N z y) r:ℂ)
    (∑ u∈range (v^96),‖∑ i : Fin H, let n := A+u-i.val
      ξ^i.val*g n*(∑ d∈n.divisors,∑ j∈range (c u),k d j)‖^2) ≤
      (1+2*(harmonic Q:ℝ))^2*(300000*(v:ℝ)^186) := by
  classical
  filter_upwards [square_short_divisor_shift] with v hm
  intro q A H D R N z y Q _ _ χ ξ hξ hclose hq hq' hDR hA hHL hH hRN hcut c hc k hz hk g
  let n (u : ℕ) (i : Fin H) := A+u-i.val
  let T (u : ℕ) (i : Fin H) := ξ^i.val*g (n u i)
  let Z (u j : ℕ) := ∑ i : Fin H,T u i*(∑ d∈(n u i).divisors,k d j)
  let M := 300000*(v:ℝ)^186
  have he (u l : ℕ) (a : ℕ→ℂ) : (∑ j∈range l,a j*Z u j)=
      ∑ i : Fin H,T u i*(∑ d∈(n u i).divisors,∑ j∈range l,a j*k d j) := by
    simp only [Z,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro i _
    rw [sum_comm]
    apply sum_congr rfl; intro d _
    apply sum_congr rfl; intro j _
    ring
  have hZ (a : ℕ→ℂ) (ha : ∀ d,‖a d‖≤1) : (∑ u∈range (v^96),‖∑ j∈range Q,a j*Z u j‖^2)≤M := by
    let b (d : ℕ) := ∑ j∈range Q,a j*k d j
    have hb (d : ℕ) (hd : d∈Icc 1 (v^64)) : ‖b d‖*121≤v := by
      have h := (norm_sum_le (range Q) (fun j => a j*k d j)).trans (sum_le_sum (fun j _ => (norm_mul ..).le.trans (mul_le_of_le_one_left (norm_nonneg _) (ha j))))
      exact (mul_le_mul_of_nonneg_right h (by norm_num : (0:ℝ)≤121)).trans (hk d hd)
    have hh := hm q A H D R N z y χ ξ hξ hclose hq hq' hDR hA hHL hH hRN hcut b
      (fun d hd => by simp [b,fun j => hz d j hd]) hb
    rw [←Fin.sum_univ_eq_sum_range (fun u : ℕ => ‖∑ j∈range Q,a j*Z u j‖^2)]
    apply (sum_le_sum (fun u _ => le_of_eq ?_)).trans hh
    rw [he]; congr 2; apply sum_congr rfl; intro i _
    dsimp only [T,n,g,b]; ring
  have hh := chen_prefix_means Q (v^96) c hc Z M (by dsimp [M]; positivity) hZ
  have hsum (u : ℕ) := he u (c u) (fun _ => 1)
  simp only [one_mul] at hsum
  simpa only [hsum,T,n,M] using hh

-- Normalize the Fejer multiplier by J*B. Its floor holds pointwise throughout a
-- square-root window while the admissible integer bandwidth increases with b.
theorem chen_square_true_main : ∃ a L : ℝ, 0<a ∧ 0<L ∧ ∀ᶠ b : ℕ in atTop,
    ∀ [NeZero (12*b)], ∀ A H B : ℕ, 4*b≤A → A≤4*b+3 → H^2≤16*b → 0<B → (32*B)^2≤b →
    L*B≤Real.log ((3*b:ℕ):ℝ) → ∀ n∈Icc A (A+H),
    a*b ≤ chenFejerMass (12*b) B (3*b) n/(((12*b:ℕ):ℝ)*B)*(Real.log ((3*b:ℕ):ℝ))^4 := by
  classical
  obtain ⟨c,K,hc,hK,h⟩ := chen_true_low_frequency_floor
  refine ⟨c/16,12*K,by positivity,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with b hb hb₀
  intro _ A H B hA hA' hH hB hb' hL n hn
  let J := 12*b
  change _ ≤ chenFejerMass J B (3*b) n/((J:ℝ)*B)*_
  let M := b/(2*B)
  have hp : 0<2*B := by omega
  have hMB : 64*B≤M := (Nat.le_div_iff_mul_le hp).mpr (by nlinarith only [hb',sq_nonneg B])
  have hM : 0<M := by omega
  have hup : M≤b/2 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr ((Nat.mul_le_mul_left M (by omega : 2≤2*B)).trans (Nat.div_mul_le_self ..))
  have hlo : b≤4*B*M := by
    have hd := Nat.mod_add_div b (2*B)
    have hr := Nat.mod_lt b hp
    have hm := Nat.le_mul_of_pos_right (2*B) hM
    change (Nat.mod b (2*B))+2*B*M=b at hd
    change (Nat.mod b (2*B)) < 2*B at hr
    nlinarith only [hd,hr,hm]
  have hsq : 16*b≤M^2 := by nlinarith only [Nat.mul_le_mul_right M hMB,Nat.mul_le_mul_left 16 hlo]
  have hpos : 0<b := by omega
  have hJM : 16*M*B≤J := by
    have h := Nat.div_mul_le_self b (2*B)
    change M*(2*B)≤b at h; dsimp only [J]; nlinarith only [h]
  have hK' : K*(3*(b:ℝ))≤(M:ℝ)*Real.log ((3*b:ℕ):ℝ) := by
    have hr : (b:ℝ)≤4*(B:ℝ)*M := by exact_mod_cast hlo
    linarith only [mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg M),
      mul_le_mul_of_nonneg_left hr (by linarith : 0≤3*K)]
  have hHM : H≤M := by nlinarith only [hH.trans hsq]
  have h₁ := hb J A M B hA hA' hup (by omega) hK' hJM n (mem_Icc.mpr ⟨(mem_Icc.mp hn).1,(mem_Icc.mp hn).2.trans (Nat.add_le_add_left hHM A)⟩)
  have hden : 0<(J:ℝ)*B := by
    have hJ : 0<J := by dsimp only [J]; positivity
    exact mul_pos (by exact_mod_cast hJ) (by exact_mod_cast hB)
  conv_rhs => rw [div_mul_eq_mul_div]
  rw [le_div_iff₀ hden]
  apply le_trans _ h₁
  have hR : (b:ℝ)≤4*(B:ℝ)*M := by exact_mod_cast hlo
  dsimp only [J]; push_cast
  nlinarith only [mul_le_mul_of_nonneg_right hR (show 0≤3*c*(b:ℝ)*B/4 by positivity)]


private noncomputable def chenPairMode (J x n : ℕ) [NeZero J] (k : ZMod J) : ℂ :=
  ZMod.stdAddChar (-((n:ZMod J)*k))*(∑ p∈roughChenPrimes x,ZMod.stdAddChar ((p:ZMod J)*k))^2

private theorem chenPairMode_expand (J x n : ℕ) [NeZero J] (k : ZMod J) :
    chenPairMode J x n k=∑ t∈(roughChenPrimes x)×ˢ(roughChenPrimes x),
      ZMod.stdAddChar (k*((t.1:ZMod J)+(t.2:ZMod J)-(n:ZMod J))) := by
  simp only [chenPairMode,sq,sum_product,mul_sum,sum_mul]
  apply sum_congr rfl; intro p _
  apply sum_congr rfl; intro q _
  rw [←AddChar.map_add_eq_mul,←AddChar.map_add_eq_mul]
  congr 1; ring

private theorem chenPairMode_total {J x n : ℕ} [NeZero J] (hx : 2*x < J) (hn : n < J) :
    (∑ k : ZMod J,chenPairMode J x n k)=(J:ℂ)*((dyadicChenPairs x n).card:ℂ) := by
  classical
  let P := (roughChenPrimes x)×ˢ(roughChenPrimes x)
  simp_rw [chenPairMode_expand]
  rw [sum_comm]
  have hpt (t : ℕ×ℕ) (ht : t∈P) :
      (∑ k : ZMod J,ZMod.stdAddChar (k*((t.1:ZMod J)+(t.2:ZMod J)-(n:ZMod J))))=
        if t.1+t.2=n then (J:ℂ) else 0 := by
    obtain ⟨ha,hb⟩ := mem_product.mp ht
    have h₁ := (mem_Ioc.mp (mem_roughChenPrimes.mp ha).1).2
    have h₂ := (mem_Ioc.mp (mem_roughChenPrimes.mp hb).1).2
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar J),ZMod.card]
    have he : (t.1:ZMod J)+(t.2:ZMod J)-(n:ZMod J)=0 ↔ t.1+t.2=n := by
      rw [sub_eq_zero,←Nat.cast_add]
      constructor
      · intro h
        simpa only [ZMod.val_natCast_of_lt (show t.1+t.2 < J by omega),ZMod.val_natCast_of_lt hn] using congrArg ZMod.val h
      · intro h; rw [h]
    by_cases ht : t.1+t.2=n <;> simp [he,ht]
  change (∑ t∈P,_) = _
  rw [sum_congr rfl hpt,←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rfl

-- The six translates of each frequency contribute identically at admissible targets.
private theorem chenPairMode_period {J : ℕ} [NeZero J] (hJ : 6∣J) (x n : ℕ) (hn : (Nat.mod n 6)=4)
    (k : ZMod J) (j : ℕ) : chenPairMode J x n (k+((J/6*j:ℕ):ZMod J))=chenPairMode J x n k := by
  simp only [chenPairMode_expand]
  apply sum_congr rfl; intro t ht
  obtain ⟨ha,hb⟩ := mem_product.mp ht
  have h₁ : (Nat.mod t.1 6)=5 := (mem_roughChenPrimes.mp ha).2.1
  have h₂ : (Nat.mod t.2 6)=5 := (mem_roughChenPrimes.mp hb).2.1
  have hmul : (J/6*6:ℕ)=J := Nat.div_mul_cancel hJ
  have hz : ((J/6:ℕ):ZMod J)*6=0 := by exact (by simpa only [Nat.cast_mul,Nat.cast_ofNat,ZMod.natCast_self] using congrArg (fun m : ℕ => (m:ZMod J)) hmul)
  have hc : (t.1:ZMod J)+(t.2:ZMod J)-(n:ZMod J)=
    6*(((t.1/6:ℕ):ZMod J)+((t.2/6:ℕ):ZMod J)+1-((n/6:ℕ):ZMod J)) := by
    have h₃ : t.1+t.2+6*(n/6)=n+6*(t.1/6+t.2/6+1) := by
      have eqn (d : ℕ) : Nat.mod d 6+6*(d/6)=d := Nat.mod_add_div d 6
      have hp := eqn t.1
      have hq := eqn t.2
      have ht := eqn n
      omega

    have hh := congrArg (fun m : ℕ => (m:ZMod J)) h₃
    push_cast at hh; linear_combination hh
  congr 1
  rw [add_mul,Nat.cast_mul,hc]
  have hh (u : ZMod J) : ((J/6:ℕ):ZMod J)*(j:ZMod J)*(6*u)=0 := by
    rw [show ((J/6:ℕ):ZMod J)*(j:ZMod J)*(6*u)=(((J/6:ℕ):ZMod J)*6)*((j:ZMod J)*u) by ring,hz,zero_mul]
  rw [hh,add_zero]

-- E is the Fourier remainder after subtracting the normalized triangular bands
-- at all six harmonics. Each genuine exception forces an error at the main scale.
theorem chen_exception_major_deficit : ∃ a L : ℝ, 0 < a ∧ 0 < L ∧ ∀ᶠ b : ℕ in atTop,
    ∀ [NeZero (12*b)], ∀ A H B : ℕ, 4*b ≤ A → A ≤ 4*b+3 → H^2 ≤ 16*b → 0 < B → (32*B)^2 ≤ b →
    L*B ≤ Real.log ((3*b:ℕ):ℝ) → ∀ n∈exceptions A H,
    let J := 12*b
    let f := chenPairMode J (3*b) n
    let M := (∑ j∈range 6,∑ r∈range B,∑ s∈range B,f (((r:ZMod J)-(s:ZMod J))+((J/6*j:ℕ):ZMod J)))/(B:ℂ)
    let E := ((∑ k : ZMod J,f k)-M)/(J:ℂ)
    a*b ≤ (-E.re)*(Real.log ((3*b:ℕ):ℝ))^4 := by
  classical
  obtain ⟨a,L,ha,hL,h⟩ := chen_square_true_main
  refine ⟨6*a,L,by positivity,hL,?_⟩
  filter_upwards [h,eventually_ge_atTop (4:ℕ)] with b hb hb₀
  intro _ A H B hA hA' hH hB hB' hL' n hn J f M E
  obtain ⟨hi,hn₄,hexc⟩ := mem_filter.mp hn
  have hpair : dyadicChenPairs (3*b) n=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨ht,he⟩ := mem_filter.mp ht
    obtain ⟨h₁,h₂⟩ := mem_product.mp ht
    exact hexc ⟨t.1,t.2,(mem_roughChenPrimes.mp h₁).2.2.1,(mem_roughChenPrimes.mp h₂).2.2.1,he⟩
  have hj : 6∣J := ⟨2*b,by dsimp only [J]; ring⟩
  have hHP : H ≤ 4*b := by
    have hbb := Nat.le_mul_of_pos_right b (show 0 < b by omega)
    by_contra! hh
    have hbad := Nat.pow_lt_pow_left hh (by decide : 2≠0)
    nlinarith only [hbb,hbad,hH]
  have hnj : n < J := by dsimp only [J]; have hhi := (mem_Icc.mp hi).2; omega
  have hall := chenPairMode_total (J:=J) (x:=3*b) (n:=n) (by dsimp only [J]; omega) hnj
  rw [hpair,card_empty,Nat.cast_zero,mul_zero] at hall
  have hmain : M=6*(chenFejerMass J B (3*b) n:ℂ)/(B:ℂ) := by
    dsimp only [M,f]
    simp_rw [chenPairMode_period hj (3*b) n hn₄]
    rw [sum_const,card_range,nsmul_eq_mul,chen_fejer_spectrum]
    push_cast; rfl
  have hz : -E.re=6*(chenFejerMass J B (3*b) n/((J:ℝ)*B)) := by
    dsimp only [E,f]; rw [hall,zero_sub,hmain]
    norm_cast; push_cast; simp only [div_eq_mul_inv,mul_inv_rev]; ring
  have hf := hb A H B hA hA' hH hB hB' hL' n hi
  rw [hz]
  linarith only [hf]

private theorem backward_interval_sum (b H : ℕ) (hb : H ≤ b) (F : ℕ→ℂ) :
    (∑ i : Fin H,F (b-i.val))=∑ n∈Ioc (b-H) b,F n := by
  classical
  apply sum_bij (fun (i : Fin H) _ => b-i.val)
  · intro i _; exact mem_Ioc.mpr ⟨by have := i.isLt; omega, Nat.sub_le ..⟩
  · intro i _ j _ hij
    exact Fin.ext (by have := i.isLt; have := j.isLt; omega)
  · intro n hn
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
    exact ⟨⟨b-n,by omega⟩,mem_univ _,by dsimp; omega⟩
  · intro _ _; rfl

private theorem sqrt_window_geometry (b H v : ℕ) (hv : 0 < v) (h : v^96 ≤ 256*(b-H))
    (hH : H ≤ v^48) : H ≤ 32*(b-H).sqrt := by
  let l := b-H
  have hv' : 0 < v^96 := pow_pos hv _
  have hl : 0 < l := by dsimp only [l]; omega
  have hs : 0 < l.sqrt := Nat.sqrt_pos.mpr hl
  have h₁ := Nat.lt_succ_sqrt' l
  have h₂ := Nat.pow_le_pow_left hH 2
  rw [←pow_mul,show 48*2=96 by decide] at h₂
  change v^96 ≤ 256*l at h
  change H ≤ 32*l.sqrt
  by_contra! hh
  have he := Nat.pow_lt_pow_left hh (by decide : 2≠0)
  have h₃ := Nat.pow_le_pow_left (show l.sqrt+1 ≤ 2*l.sqrt by omega) 2
  nlinarith only [he,h₁,h,h₂,h₃]

-- A complete balanced divisor convolution, with the signed Chen weight on n+2.
-- Uniform dyadic estimates for arbitrary translates include factors at the exact square root.
theorem chen_balanced_divisor_mean : ∀ᶠ v : ℕ in atTop, ∀ q A H R N z y : ℕ, ∀ [NeZero q],
    ∀ χ : (ZMod q)ˣ, ∀ ξ : ℂ, ‖ξ‖=1 → ‖ξ-ZMod.stdAddChar (-(χ:ZMod q))‖ ≤ 1/(v:ℝ)^48 →
    v^8 ≤ q → q ≤ v^32 → (2*v^48)*R ≤ v^64 → v^96 ≤ 128*A → A ≤ 2*v^96 → 2*H ≤ A →
    v^48 ≤ 2*H → H ≤ v^48 → R ≤ N → N < (z+1)^11 →
    let g (n : ℕ) := ∑ r∈(n+2).divisors.filter (fun r => r ≤ R), (shiftDiv (chenDivisorInput N z y) r:ℂ)
    (∑ u∈range (v^96),‖∑ i : Fin H, let n:=A+u-i.val
      ξ^i.val*g n*(n.divisors.card:ℂ)‖^2) ≤ 40000000000*(v:ℝ)^188 := by
  classical
  filter_upwards [chen_moving_short_divisors,joint_scale_constants,eventually_ge_atTop (3:ℕ)] with v hm hc hv
  intro q A H R N z y _ χ ξ hξ hclose hq hq' hDR hAl hAu hAH hHL hH hRN hcut g
  let D := 2*v^48
  let c (u : ℕ) := min (A+u-H).sqrt D
  let f (u : ℕ) (n : ℕ) := ξ^(A+u-n)*g n
  let F (u : ℕ) := ∑ i : Fin H, let n:=A+u-i.val; ξ^i.val*g n*(n.divisors.card:ℂ)
  let G (u : ℕ) := ∑ i : Fin H, let n:=A+u-i.val; ξ^i.val*g n*((n.divisors.filter (fun d => d ≤ c u)).card:ℂ)
  have hv₀ : 0 < v := by omega
  have hv₁ : (1:ℝ) ≤ v := by exact_mod_cast (show 1 ≤ v by omega)
  have hv48 := pow_pos hv₀ 48
  have hv96 := pow_pos hv₀ 96
  have hM := hm q A H D R N z y χ ξ hξ hclose hq hq' hDR (by omega) hHL hH hRN hcut c (fun _ => min_le_right ..)
  have hcap : 3*v^96+2 ≤ v^98 := calc
    _ ≤ 5*v^96 := by omega
    _ ≤ v^2*v^96 := Nat.mul_le_mul_right _ (by have := Nat.pow_le_pow_left hv 2; omega)
    _ = _ := by ring
  have hD : D+1 ≤ v^98 := by
    have h := Nat.pow_le_pow_right hv₀ (show 48 ≤ 96 by decide)
    dsimp only [D]; omega
  have hharm : 1+2*(harmonic (D+1):ℝ) ≤ v := by
    have h := Real.log_le_log (show 0 < ((D+1:ℕ):ℝ) by positivity) (show ((D+1:ℕ):ℝ) ≤ (v:ℝ)^98 by exact_mod_cast hD)
    rw [Real.log_pow] at h; norm_num only [Nat.cast_ofNat] at h
    linarith only [harmonic_le_one_add_log (D+1),h,hc.2.1,Real.log_natCast_nonneg v]
  have hG : (∑ u∈range (v^96),‖G u‖^2) ≤ 300000*(v:ℝ)^188 := by
    apply hM.trans
    have ha : 0 ≤ 1+2*(harmonic (D+1):ℝ) := by have ht := harmonic_real_nonneg (D+1); linarith
    calc _ ≤ (v:ℝ)^2*(300000*(v:ℝ)^186) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hharm 2) (by positivity)
         _ = _ := by ring
  have hdiff (u : ℕ) (hu : u∈range (v^96)) : ‖F u-2*G u‖ ≤ 131769*(v:ℝ) := by
    let m := A+u
    let l := m-H
    have hum := mem_range.mp hu
    have hm₀ : H ≤ m := by dsimp only [m]; omega
    have hl : l+H=m := Nat.sub_add_cancel hm₀
    have hsc : v^96 ≤ 256*(m-H) := by dsimp only [m]; omega
    have hs := sqrt_window_geometry m H v hv₀ hsc hH
    have hsmall : l.sqrt ≤ D := by
      have h := Nat.sqrt_le' l
      have hl₁ : l ≤ 3*v^96 := by dsimp only [l,m]; omega
      have hD₂ : D^2=4*v^96 := by dsimp only [D]; ring
      by_contra! ho
      have h' := Nat.pow_lt_pow_left ho (by decide : 2≠0)
      omega
    have hec : c u=l.sqrt := min_eq_left hsmall
    have hf (n : ℕ) (hn : n∈Ioc l (l+H)) : ‖f u n‖ ≤ 121*(v:ℝ) := by
      have hnm : n ≤ m := (mem_Ioc.mp hn).2.trans_eq hl
      have hn' : n+2 ≤ v^98 := by dsimp only [m] at hnm; omega
      have hτ := hc.2.2 (n+2) (mem_Ioc.mpr ⟨by omega,hn'.trans (Nat.pow_le_pow_right hv₀ (by decide))⟩)
      simp only [f,norm_mul,norm_pow,hξ,one_pow,one_mul]
      exact (trunc_shift_pt R N z y n hRN hcut).trans (by linarith only [hτ,Nat.cast_nonneg (n+2).divisors.card (α:=ℝ)])
    have hh := chen_divisor_hyperbola_short l H 32 hs (f u) (121*(v:ℝ)) (by positivity) hf
    rw [hl,←backward_interval_sum m H hm₀,←backward_interval_sum m H hm₀] at hh
    have hi (i : Fin H) : A+u-(m-i.val)=i.val := by dsimp only [m]; have := i.isLt; omega
    have he : 121*(v:ℝ)*(((32:ℕ):ℝ)+1)^2=131769*v := by norm_num; ring
    rw [he] at hh
    simpa only [F,G,f,hi,hec] using hh
  have hpt (u : ℕ) (hu : u∈range (v^96)) : ‖F u‖^2 ≤ 2*(131769*(v:ℝ))^2+8*‖G u‖^2 := by
    have hh := norm_add_le (F u-2*G u) (2*G u)
    rw [sub_add_cancel,norm_mul,Complex.norm_ofNat] at hh
    have h := pow_le_pow_left₀ (norm_nonneg _) (hh.trans (add_le_add (hdiff u hu) le_rfl)) 2
    nlinarith only [h,sq_nonneg (131769*(v:ℝ)-2*‖G u‖)]
  have h := sum_le_sum hpt
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,←mul_sum] at h
  have hp := pow_le_pow_right₀ hv₁ (show 98 ≤ 188 by decide)
  change (∑ u∈range (v^96),‖F u‖^2) ≤ _
  nlinarith only [h,hG,hp,pow_nonneg (Nat.cast_nonneg v (α:=ℝ)) 188]

private theorem cofactor_window_width (b H s B : ℕ) (hs : 0 < s) (hlo : s ≤ b-H)
    (hH : H ≤ B*(b-H).sqrt) : b/s-(b-H)/s ≤ (2*B+1)*((b-H)/s).sqrt := by
  let m := b-H
  let l := m/s
  have hl : 1 ≤ l := (Nat.le_div_iff_mul_le hs).mpr (by simpa only [one_mul] using hlo)
  have hl' : 1 ≤ l.sqrt := Nat.sqrt_pos.mpr hl
  have hdiv := Nat.mod_add_div m s
  have hrem := Nat.mod_lt m hs
  have hl₁ : m < s*(l+1) := by dsimp only [l]; nlinarith only [hrem,hdiv]
  have hl₂ : l < (l.sqrt+1)^2 := Nat.lt_succ_sqrt' l
  have hsq : m.sqrt ≤ s*(l.sqrt+1) := by
    by_contra! h
    have hbad := Nat.pow_lt_pow_left h (by decide : 2≠0)
    have hc := Nat.mul_le_mul_left s (show l+1 ≤ (l.sqrt+1)^2 by omega)
    have hd := Nat.le_mul_of_pos_left (s*((l.sqrt+1)^2)) hs
    nlinarith only [hbad,hl₁,hc,hd,Nat.sqrt_le' m]
  have hcap : H ≤ B*(s*(l.sqrt+1)) := hH.trans (Nat.mul_le_mul_left B hsq)
  have hHB : H ≤ b := by omega
  have hsum : m+H=b := Nat.sub_add_cancel hHB
  have hu := Nat.div_mul_le_self b s
  have hz : (b/s) ≤ l+B*(l.sqrt+1)+1 := by
    by_contra! h
    have h' := Nat.mul_le_mul_right s (show l+B*(l.sqrt+1)+2 ≤ b/s by omega)
    nlinarith only [h',hu,hsum,hl₁,hcap,hs]
  have hsmall := Nat.mul_le_mul_left B (show l.sqrt+1 ≤ 2*l.sqrt by omega)
  change b/s-l ≤ (2*B+1)*l.sqrt
  nlinarith only [Nat.sub_le_sub_right hz l,hsmall,hl',Nat.add_sub_cancel_left l (B*(l.sqrt+1)+1),
    show l+B*(l.sqrt+1)+1-l=B*(l.sqrt+1)+1 by omega]

private theorem scaled_filtered_interval (s b H : ℕ) (hs : 0 < s) (F : ℕ→ℂ) :
    (∑ n∈(Ioc (b-H) b).filter (fun n => s∣n),F n)=
      ∑ m∈Ioc ((b-H)/s) (b/s),F (s*m) := by
  classical
  symm
  refine sum_bij (fun m _ => s*m) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro m hm
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hm
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by simpa only [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hs).mp hl,
      by simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hs).mp hu⟩,dvd_mul_right ..⟩
  · intro a _ b _ h; exact Nat.eq_of_mul_eq_mul_left hs h
  · intro n hn
    obtain ⟨hn,hd⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
    obtain ⟨m,rfl⟩ := hd
    refine ⟨m,mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hs).mpr (by simpa only [Nat.mul_comm] using hl),
      (Nat.le_div_iff_mul_le hs).mpr (by simpa only [Nat.mul_comm] using hu)⟩,rfl⟩

-- For every small cofactor simultaneously, the moving cutoff is s*d^2 ≤ b-H.
-- Its boundary contribution is independent of the ambient integer b.
theorem chen_cofactor_hyperbola_window (b H s B : ℕ) (hs : 0 < s) (hlo : s ≤ b-H)
    (hH : H ≤ B*(b-H).sqrt) (f : ℕ→ℂ) (W : ℝ) (hW : 0 ≤ W)
    (hf : ∀ n∈Ioc (b-H) b,‖f n‖ ≤ W) :
    let S := (Ioc (b-H) b).filter (fun n => s∣n)
    ‖(∑ n∈S,f n*((n/s).divisors.card:ℂ))-2*(∑ n∈S,f n*(((n/s).divisors.filter
      (fun d => s*d^2 ≤ b-H)).card:ℂ))‖ ≤ W*(2*B+2:ℝ)^2 := by
  classical
  intro S
  let l := (b-H)/s
  let u := b/s
  have hlu : l ≤ u := Nat.div_le_div_right (Nat.sub_le b H)
  have hwidth := cofactor_window_width b H s B hs hlo hH
  have hf' (m : ℕ) (hm : m∈Ioc l (l+(u-l))) : ‖f (s*m)‖ ≤ W := by
    rw [Nat.add_sub_of_le hlu] at hm
    obtain ⟨hm₁,hm₂⟩ := mem_Ioc.mp hm
    apply hf
    exact mem_Ioc.mpr ⟨by simpa only [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hs).mp hm₁,
      by simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hs).mp hm₂⟩
  have h := chen_divisor_hyperbola_short l (u-l) (2*B+1) hwidth (fun m => f (s*m)) W hW hf'
  rw [Nat.add_sub_of_le hlu] at h
  have he (d : ℕ) : s*d^2 ≤ b-H ↔ d ≤ l.sqrt := by
    rw [Nat.mul_comm s,←Nat.le_div_iff_mul_le hs]
    exact Nat.le_sqrt'.symm
  dsimp only [S]
  rw [scaled_filtered_interval s b H hs,scaled_filtered_interval s b H hs]
  simpa only [Nat.mul_div_cancel_left _ hs,he,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,
    show (2*(B:ℝ)+1)+1=2*B+2 by ring] using h

private theorem nested_divisor_pairs (n : ℕ) (hn : 0 < n) (f : ℕ×ℕ→ℂ) :
    (∑ k∈n.divisors,∑ t∈k.divisorsAntidiagonal,f t)=
      ∑ s∈n.divisors,∑ d∈(n/s).divisors,f (s,d) := by
  classical
  let T := (n.divisors×ˢn.divisors).filter (fun t => t.1*t.2∣n)
  have hdis : (↑n.divisors : Set ℕ).PairwiseDisjoint (fun k : ℕ => k.divisorsAntidiagonal) := by
    intro k _ l _ hkl; apply disjoint_left.mpr; intro t hk hl
    exact hkl ((Nat.mem_divisorsAntidiagonal.mp hk).1.symm.trans (Nat.mem_divisorsAntidiagonal.mp hl).1)
  have he : n.divisors.biUnion (fun k => k.divisorsAntidiagonal)=T := by
    ext t
    constructor
    · intro h
      obtain ⟨k,hk,ht⟩ := mem_biUnion.mp h
      obtain ⟨hd,_⟩ := Nat.mem_divisors.mp hk
      obtain ⟨hm,_⟩ := Nat.mem_divisorsAntidiagonal.mp ht
      rw [←hm] at hd
      exact mem_filter.mpr ⟨mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_right ..) hd,hn.ne'⟩,
        Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_left ..) hd,hn.ne'⟩⟩,hd⟩
    · intro h
      obtain ⟨ht,hd⟩ := mem_filter.mp h
      have hs := Nat.pos_of_mem_divisors (mem_product.mp ht).1
      have hd' := Nat.pos_of_mem_divisors (mem_product.mp ht).2
      exact mem_biUnion.mpr ⟨_,Nat.mem_divisors.mpr ⟨hd,hn.ne'⟩,Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,(Nat.mul_pos hs hd').ne'⟩⟩
  rw [←sum_biUnion hdis,he]
  simp only [T,sum_filter,sum_product]
  apply sum_congr rfl; intro s hs
  have hd := (Nat.mem_divisors.mp hs).1
  have heq : n.divisors.filter (fun d => s*d∣n)=(n/s).divisors := by
    ext d
    have hp := Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_mem_divisors hs)
    simp only [mem_filter,Nat.mem_divisors,Nat.dvd_div_iff_mul_dvd hd]
    exact ⟨fun h => ⟨h.2,hp.ne'⟩,fun h => ⟨⟨dvd_trans (dvd_mul_left ..) h.1,hn.ne'⟩,h.1⟩⟩
  rw [←sum_filter,heq]

private noncomputable def cofactorKernel (C D : ℕ) (a : ℕ→ℂ) (k j : ℕ) : ℂ :=
  if k ≤ D then ∑ t∈k.divisorsAntidiagonal,if t.1 ≤ C ∧ t.1*t.2^2=j then a t.1 else 0 else 0

private theorem cofactor_kernel_lone (C D Q k : ℕ) (a : ℕ→ℂ) (W : ℝ) (hW : 0 ≤ W) (h : ∀ s ≤ C,‖a s‖ ≤ W) :
    (∑ j∈range Q,‖cofactorKernel C D a k j‖) ≤ (k.divisors.card:ℝ)*W := by
  classical
  by_cases hd : k ≤ D
  · simp only [cofactorKernel,if_pos hd]
    apply (sum_le_sum (fun j (_ : j∈range Q) => norm_sum_le k.divisorsAntidiagonal _)).trans
    rw [sum_comm]
    have hp (t : ℕ×ℕ) : (∑ j∈range Q,‖if t.1 ≤ C ∧ t.1*t.2^2=j then a t.1 else 0‖) ≤ W := by
      by_cases hs : t.1 ≤ C
      · simp only [hs,true_and,apply_ite norm,norm_zero]
        by_cases hj : t.1*t.2^2∈range Q <;> simp [hj,eq_comm,h _ hs,hW]
      · simp [hs,hW]
    have hc : k.divisorsAntidiagonal.card=k.divisors.card := by rw [←Nat.map_div_right_divisors,card_map]
    exact (sum_le_sum (fun t _ => hp t)).trans_eq (by rw [sum_const,nsmul_eq_mul,hc])
  · simp [cofactorKernel,hd,mul_nonneg (Nat.cast_nonneg _) hW]

private theorem cofactor_kernel_exact (n C D w : ℕ) (hn : 0 < n) (hsize : C*w ≤ D^2) (a : ℕ→ℂ) :
    (∑ k∈n.divisors,∑ j∈range (w+1),cofactorKernel C D a k j)=
      ∑ s∈n.divisors.filter (fun s => s ≤ C), a s*(((n/s).divisors.filter (fun d => s*d^2 ≤ w)).card:ℂ) := by
  classical
  let F (t : ℕ×ℕ) := if t.1 ≤ C ∧ t.1*t.2^2 ≤ w then a t.1 else 0
  have hfirst (k : ℕ) : (∑ j∈range (w+1),cofactorKernel C D a k j)=∑ t∈k.divisorsAntidiagonal,F t := by
    by_cases h : k ≤ D
    · simp only [cofactorKernel,if_pos h]; rw [sum_comm]
      apply sum_congr rfl; intro t _
      by_cases hs : t.1 ≤ C <;> by_cases hw : t.1*t.2^2 ≤ w <;>
        simp [F,hs,hw,eq_comm,mem_range,Nat.lt_succ_iff]
    · simp only [cofactorKernel,if_neg h,sum_const_zero]
      symm; apply sum_eq_zero; intro t ht
      dsimp only [F]; rw [if_neg]
      rintro ⟨hs,hw⟩
      have hx := Nat.mul_le_mul hs hw
      have he := (Nat.mem_divisorsAntidiagonal.mp ht).1
      have hbad := Nat.pow_lt_pow_left (lt_of_not_ge h) (by decide : 2≠0)
      rw [←he] at hbad
      nlinarith only [hx,hsize,hbad]
  simp_rw [hfirst]
  rw [nested_divisor_pairs n hn F,sum_filter]
  apply sum_congr rfl; intro s hs
  by_cases hc : s ≤ C
  · simp only [F,hc,true_and,if_pos]
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  · simp [F,hc]

private theorem divisor_prefix_reindex (C n : ℕ) (hn : 0 < n) (F : ℕ→ℂ) :
    (∑ s∈n.divisors.filter (fun s => s ≤ C),F s)=∑ s∈Ioc 0 C, if s∣n then F s else 0 := by
  classical
  rw [←sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext s
  simp only [mem_filter,mem_Ioc,Nat.mem_divisors]
  exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hn,h.2⟩,h.1.1⟩,fun h => ⟨⟨h.2,hn.ne'⟩,h.1.2⟩⟩

private noncomputable def shortCofactorDivisors (C n : ℕ) (a : ℕ→ℂ) : ℂ :=
  ∑ s∈n.divisors.filter (fun s => s ≤ C),a s*((n/s).divisors.card:ℂ)

theorem chen_cofactor_window_error (b H C D B : ℕ) (hC : C ≤ b-H) (hsize : C*(b-H) ≤ D^2)
    (hH : H ≤ B*(b-H).sqrt) (f a : ℕ→ℂ) (W : ℝ) (hW : 0 ≤ W) (hf : ∀ n∈Ioc (b-H) b,‖f n‖ ≤ W) :
    let I := Ioc (b-H) b
    let T (n : ℕ) := ∑ k∈n.divisors,∑ j∈range (b-H+1),cofactorKernel C D a k j
    ‖(∑ n∈I,f n*shortCofactorDivisors C n a)-2*(∑ n∈I,f n*T n)‖ ≤ (∑ s∈Ioc 0 C,‖a s‖)*(W*(2*B+2:ℝ)^2) := by
  classical
  intro I T
  let Z (s n : ℕ) := ((n/s).divisors.card:ℂ)
  let Y (s n : ℕ) := (((n/s).divisors.filter (fun d => s*d^2 ≤ b-H)).card:ℂ)
  let Δ (s : ℕ) := (∑ n∈I.filter (fun n => s∣n),f n*Z s n)-2*(∑ n∈I.filter (fun n => s∣n),f n*Y s n)
  have hsum (F : ℕ→ℕ→ℂ) : (∑ n∈I,f n*(∑ s∈n.divisors.filter (fun s => s ≤ C),a s*F s n))=
      ∑ s∈Ioc 0 C,a s*(∑ n∈I.filter (fun n => s∣n),f n*F s n) := by
    have hh (n : ℕ) (hn : n∈I) : (∑ s∈n.divisors.filter (fun s => s ≤ C),a s*F s n)=
        ∑ s∈Ioc 0 C, if s∣n then a s*F s n else 0 :=
      divisor_prefix_reindex C n (by have := (mem_Ioc.mp hn).1; omega) _
    rw [sum_congr rfl (fun n hn => congrArg (fun z : ℂ => f n*z) (hh n hn))]
    simp only [mul_sum,sum_filter]; rw [sum_comm]
    apply sum_congr rfl; intro s _
    apply sum_congr rfl; intro n _
    split_ifs <;> ring
  have he : (∑ n∈I,f n*shortCofactorDivisors C n a)-2*(∑ n∈I,f n*T n)=∑ s∈Ioc 0 C,a s*Δ s := by
    have ht (n : ℕ) (hn : n∈I) : T n=∑ s∈n.divisors.filter (fun s => s ≤ C),a s*Y s n :=
      cofactor_kernel_exact n C D (b-H) (by have := (mem_Ioc.mp hn).1; omega) hsize a
    rw [sum_congr rfl (fun n hn => congrArg (fun z : ℂ => f n*z) (ht n hn)),hsum Y]
    change (∑ n∈I,f n*(∑ s∈n.divisors.filter _,a s*Z s n))-_=_
    rw [hsum Z,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl; intro s _; dsimp only [Δ]; ring
  rw [he,sum_mul]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum; intro s hs
  rw [norm_mul]
  have hh := mem_Ioc.mp hs
  exact mul_le_mul_of_nonneg_left (chen_cofactor_hyperbola_window b H s B hh.1 (hh.2.trans hC) hH f W hW hf) (norm_nonneg _)


private theorem cofactor_short_height : ∀ᶠ t : ℕ in atTop, ∀ m : ℕ, m≤t^100 →
    (m.divisors.card:ℝ)≤(t:ℝ)^(1/32:ℝ) ∧ Real.log m≤(t:ℝ)^(1/32:ℝ) := by
  obtain ⟨C,hC,hτ⟩ := MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.divisors_completion_loss (show (0:ℝ)<1/6400 by norm_num)
  have hg := ((tendsto_rpow_atTop (show (0:ℝ)<1/64 by norm_num)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C
  filter_upwards [hg,eventually_ge_atTop (1:ℕ)] with t ht ht₁
  intro m hm
  have ht₀ : (0:ℝ)<t := by exact_mod_cast (show 0<t by omega)
  by_cases hz : m=0
  · subst m; simp only [Nat.divisors_zero,card_empty,Nat.cast_zero,Real.log_zero,and_self]; positivity
  have hm₀ : 0 < m := Nat.pos_of_ne_zero hz
  have hc : (1:ℝ) ≤ m.divisors.card := by
    exact_mod_cast (card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hz⟩)
  have hlog := Real.log_natCast_nonneg m
  have he : (m.divisors.card:ℝ)*(3+2*Real.log m)≤(t:ℝ)^(1/32:ℝ) := calc
    _ ≤ C*(m:ℝ)^(1/6400:ℝ) := hτ m hm₀
    _ ≤ C*((t:ℝ)^100)^(1/6400:ℝ) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
      (by exact_mod_cast hm) (by norm_num)) hC.le
    _ = C*(t:ℝ)^(1/64:ℝ) := by rw [←Real.rpow_natCast,←Real.rpow_mul ht₀.le]; norm_num
    _ ≤ (t:ℝ)^(1/64:ℝ)*(t:ℝ)^(1/64:ℝ) := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = _ := by rw [←Real.rpow_add ht₀]; norm_num
  constructor
  · exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith only [hlog])).trans he
  · have h := mul_le_mul_of_nonneg_right hc (show 0≤3+2*Real.log m by linarith only [hlog])
    linarith only [h,hlog,he]

-- A complete balanced divisor convolution, with the signed Chen weight on n+2.
-- Uniform dyadic estimates for arbitrary translates include factors at the exact square root.
theorem chen_small_cofactor_divisor_mean : ∀ᶠ v : ℕ in atTop, ∀ q A H C R N z y : ℕ, ∀ [NeZero q],
    ∀ χ : (ZMod q)ˣ, ∀ ξ : ℂ, ‖ξ‖=1 → ‖ξ-ZMod.stdAddChar (-(χ:ZMod q))‖ ≤ 1/(v:ℝ)^48 →
    v^8 ≤ q → q ≤ v^32 → (2*v^52)*R ≤ v^64 → v^96 ≤ 128*A → A ≤ 2*v^96 → 2*H ≤ A →
    v^48 ≤ 2*H → H ≤ v^48 → R ≤ N → N < (z+1)^11 →
    C≤v^8 → ∀ a : ℕ→ℂ, (∀ s≤C,‖a s‖≤(v:ℝ)^(1/4:ℝ)) →
    let g (n : ℕ) := ∑ r∈(n+2).divisors.filter (fun r => r ≤ R), (shiftDiv (chenDivisorInput N z y) r:ℂ)
    (∑ u∈range (v^96),‖∑ i : Fin H, let n:=A+u-i.val
      ξ^i.val*g n*shortCofactorDivisors C n a‖^2) ≤ 10000000000000*(v:ℝ)^188 := by
  classical
  have hc121 : ∀ᶠ v : ℕ in atTop, (121:ℝ)≤(v:ℝ)^(1/2:ℝ) := ((tendsto_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (121:ℝ)
  filter_upwards [chen_weighted_divisor_prefix,joint_scale_constants,cofactor_short_height,hc121,eventually_ge_atTop (5:ℕ)] with v hm hc henv h121 hv
  intro q A H C R N z y _ χ ξ hξ hclose hq hq' hDR hAl hAu hAH hHL hH hRN hcut hC a ha g
  let D := 2*v^52
  let Q := 4*v^96+1
  letI : NeZero Q := ⟨by dsimp only [Q]; omega⟩
  let c (u : ℕ) := min (A+u-H+1) Q
  let f (u : ℕ) (n : ℕ) := ξ^(A+u-n)*g n
  let F (u : ℕ) := ∑ i : Fin H, let n:=A+u-i.val; ξ^i.val*g n*shortCofactorDivisors C n a
  let G (u : ℕ) := ∑ i : Fin H, let n:=A+u-i.val; ξ^i.val*g n*(∑ k∈n.divisors,∑ j∈range (c u),cofactorKernel C D a k j)
  have hv₀ : 0 < v := by omega
  have hv₁ : (1:ℝ) ≤ v := by exact_mod_cast (show 1 ≤ v by omega)
  have hv48 := pow_pos hv₀ 48
  have hv96 := pow_pos hv₀ 96
  have hMk (k : ℕ) (hk : k∈Icc 1 (v^64)) : (∑ j∈range Q,‖cofactorKernel C D a k j‖)*121≤v := by
    have hh := cofactor_kernel_lone C D Q k a ((v:ℝ)^(1/4:ℝ)) (by positivity) ha
    have he := (henv k ((mem_Icc.mp hk).2.trans (Nat.pow_le_pow_right hv₀ (by decide)))).1
    have hvr : 0<(v:ℝ) := by exact_mod_cast hv₀
    calc _ ≤ ((v:ℝ)^(1/32:ℝ)*(v:ℝ)^(1/4:ℝ))*(v:ℝ)^(1/2:ℝ) := by
               apply mul_le_mul (hh.trans (mul_le_mul_of_nonneg_right he (by positivity))) h121 (by norm_num) (by positivity)
         _ = (v:ℝ)^(25/32:ℝ) := by rw [←Real.rpow_add hvr,←Real.rpow_add hvr]; norm_num
         _ ≤ (v:ℝ)^((1:ℝ)) := Real.rpow_le_rpow_of_exponent_le hv₁ (by norm_num)
         _ = _ := Real.rpow_one _
  have hM := hm q A H D R N z y Q χ ξ hξ hclose hq hq' hDR (by omega) hHL hH hRN hcut c
    (fun _ => min_le_right ..) (cofactorKernel C D a) (fun d j hd => by simp [cofactorKernel,not_le.mpr hd]) hMk
  have hcap : 3*v^96+2 ≤ v^98 := calc
    _ ≤ 5*v^96 := by omega
    _ ≤ v^2*v^96 := Nat.mul_le_mul_right _ (by have := Nat.pow_le_pow_left hv 2; omega)
    _ = _ := by ring
  have hD : Q≤v^98 := calc
    _ ≤ 5*v^96 := by dsimp only [Q]; omega
    _ ≤ v^2*v^96 := Nat.mul_le_mul_right _ (by have := Nat.pow_le_pow_left hv 2; omega)
    _ = _ := by ring
  have hharm : 1+2*(harmonic Q:ℝ) ≤ v := by
    have h := Real.log_le_log (show 0 < (Q:ℝ) by positivity) (show (Q:ℝ) ≤ (v:ℝ)^98 by exact_mod_cast hD)
    rw [Real.log_pow] at h; norm_num only [Nat.cast_ofNat] at h
    linarith only [harmonic_le_one_add_log Q,h,hc.2.1,Real.log_natCast_nonneg v]
  have hG : (∑ u∈range (v^96),‖G u‖^2) ≤ 300000*(v:ℝ)^188 := by
    apply hM.trans
    have ha : 0 ≤ 1+2*(harmonic Q:ℝ) := by have ht := harmonic_real_nonneg Q; linarith
    calc _ ≤ (v:ℝ)^2*(300000*(v:ℝ)^186) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hharm 2) (by positivity)
         _ = _ := by ring
  have hdiff (u : ℕ) (hu : u∈range (v^96)) : ‖F u-2*G u‖ ≤ 527076*(v:ℝ)^10 := by
    let m := A+u
    let l := m-H
    have hum := mem_range.mp hu
    have hm₀ : H ≤ m := by dsimp only [m]; omega
    have hl : l+H=m := Nat.sub_add_cancel hm₀
    have hsc : v^96 ≤ 256*(m-H) := by dsimp only [m]; omega
    have hs := sqrt_window_geometry m H v hv₀ hsc hH
    have hl₁ : l≤3*v^96 := by dsimp only [l,m]; omega
    have hec : c u=l+1 := min_eq_left (by dsimp only [Q]; omega)
    have hsize : C*(m-H)≤D^2 := (Nat.mul_le_mul hC hl₁).trans (by dsimp only [D]; nlinarith only [pow_nonneg (Nat.zero_le v) 104])
    have hsmall : C ≤ m-H := by
      have hpow : 256*v^8≤v^96 := calc
        _ ≤ v^88*v^8 := Nat.mul_le_mul_right _ ((show 256≤5^4 by decide).trans ((Nat.pow_le_pow_left hv 4).trans (Nat.pow_le_pow_right hv₀ (by decide))))
        _ = _ := by ring
      omega
    have hf (n : ℕ) (hn : n∈Ioc l (l+H)) : ‖f u n‖ ≤ 121*(v:ℝ) := by
      have hnm : n ≤ m := (mem_Ioc.mp hn).2.trans_eq hl
      have hn' : n+2 ≤ v^98 := by dsimp only [m] at hnm; omega
      have hτ := hc.2.2 (n+2) (mem_Ioc.mpr ⟨by omega,hn'.trans (Nat.pow_le_pow_right hv₀ (by decide))⟩)
      simp only [f,norm_mul,norm_pow,hξ,one_pow,one_mul]
      exact (trunc_shift_pt R N z y n hRN hcut).trans (by linarith only [hτ,Nat.cast_nonneg (n+2).divisors.card (α:=ℝ)])
    have ha' (s : ℕ) (hs : s∈Ioc 0 C) : ‖a s‖≤(v:ℝ) :=
      (ha s (mem_Ioc.mp hs).2).trans ((Real.rpow_le_rpow_of_exponent_le hv₁ (show (1/4:ℝ)≤1 by norm_num)).trans_eq (Real.rpow_one _))
    have hw := sum_le_sum ha'
    rw [sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul] at hw
    have hw' := hw.trans (mul_le_mul_of_nonneg_right (show (C:ℝ)≤(v:ℝ)^8 by exact_mod_cast hC) (Nat.cast_nonneg _))
    have hh := chen_cofactor_window_error m H C D 32 hsmall hsize hs (f u) a (121*(v:ℝ)) (by positivity)
      (fun n hn => hf n (by simpa only [hl] using hn))
    have hraw := hh.trans (mul_le_mul_of_nonneg_right hw' (by positivity))
    rw [←backward_interval_sum m H hm₀,←backward_interval_sum m H hm₀] at hraw
    have hi (i : Fin H) : A+u-(m-i.val)=i.val := by dsimp only [m]; have := i.isLt; omega
    have he : (v:ℝ)^8*v*(121*(v:ℝ)*(2*((32:ℕ):ℝ)+2)^2)=527076*(v:ℝ)^10 := by norm_num; ring
    have hsimp := hraw.trans_eq he
    simpa only [F,G,f,hi,hec] using hsimp
  have hpt (u : ℕ) (hu : u∈range (v^96)) : ‖F u‖^2 ≤ 2*(527076*(v:ℝ)^10)^2+8*‖G u‖^2 := by
    have hh := norm_add_le (F u-2*G u) (2*G u)
    rw [sub_add_cancel,norm_mul,Complex.norm_ofNat] at hh
    have h := pow_le_pow_left₀ (norm_nonneg _) (hh.trans (add_le_add (hdiff u hu) le_rfl)) 2
    nlinarith only [h,sq_nonneg (527076*(v:ℝ)^10-2*‖G u‖)]
  have h := sum_le_sum hpt
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,←mul_sum] at h
  have hp := pow_le_pow_right₀ hv₁ (show 116 ≤ 188 by decide)
  change (∑ u∈range (v^96),‖F u‖^2) ≤ _
  nlinarith only [h,hG,hp,pow_nonneg (Nat.cast_nonneg v (α:=ℝ)) 188]

open scoped ArithmeticFunction.zeta in
private theorem zeta_log_symmetric (m : ℕ) (hm : 0 < m) :
    2*(((ζ:ArithmeticFunction ℝ)*ArithmeticFunction.log) m)=Real.log m*(m.divisors.card:ℝ) := by
  classical
  let Z := (ζ:ArithmeticFunction ℝ)
  let L := ArithmeticFunction.log
  let I := m.divisorsAntidiagonal
  have hflip : (∑ t∈I,Real.log (t.1:ℝ))=∑ t∈I,Real.log (t.2:ℝ) := by
    rw [Nat.sum_divisorsAntidiagonal (fun s _ => Real.log (s:ℝ)),Nat.sum_divisorsAntidiagonal' (fun _ s => Real.log (s:ℝ))]
  have he (t : ℕ×ℕ) (ht : t∈I) : Real.log (t.1:ℝ)+Real.log (t.2:ℝ)=Real.log m := by
    have hp := (Nat.mem_divisorsAntidiagonal.mp ht).1
    have hn : 0 < t.1*t.2 := hp.symm ▸ hm
    have hs := pos_of_mul_pos_left hn (Nat.zero_le t.2)
    have hd := pos_of_mul_pos_right hn (Nat.zero_le t.1)
    rw [←Real.log_mul (by exact_mod_cast hs.ne') (by exact_mod_cast hd.ne'),←Nat.cast_mul,hp]
  have hconv : (Z*L) m=∑ t∈I,Real.log (t.2:ℝ) := by
    rw [ArithmeticFunction.mul_apply]
    apply sum_congr rfl; intro t ht
    have hp := (Nat.mem_divisorsAntidiagonal.mp ht).1
    have hs := (pos_of_mul_pos_left (hp.symm ▸ hm : 0 < t.1*t.2) (Nat.zero_le t.2)).ne'
    simp only [Z,L,ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply_ne hs,Nat.cast_one,ArithmeticFunction.log_apply,one_mul]
  have h := sum_congr rfl he
  rw [sum_add_distrib,hflip,sum_const,nsmul_eq_mul] at h
  have hc : I.card=m.divisors.card := by dsimp only [I]; rw [←Nat.map_div_right_divisors,card_map]
  rw [hc] at h
  change 2*((Z*L) m)=_
  rw [hconv]; linarith only [h]

open scoped ArithmeticFunction.zeta in
private theorem two_smooth_log_cofactor (C n : ℕ) (hn : 0<n) (a : ℕ→ℂ) :
    2*(∑ s∈n.divisors.filter (fun s => s≤C),a s*((((ζ:ArithmeticFunction ℝ)*ArithmeticFunction.log) (n/s):ℝ):ℂ))=
      (Real.log n:ℂ)*shortCofactorDivisors C n a-shortCofactorDivisors C n (fun s => a s*(Real.log s:ℂ)) := by
  classical
  simp only [shortCofactorDivisors,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl; intro s hs
  have hd := (Nat.mem_divisors.mp (mem_filter.mp hs).1).1
  have hs₀ := Nat.pos_of_mem_divisors (mem_filter.mp hs).1
  have hp := Nat.div_pos (Nat.le_of_dvd hn hd) hs₀
  have h := zeta_log_symmetric (n/s) hp
  rw [Nat.cast_div hd (by exact_mod_cast hs₀.ne'),Real.log_div (by exact_mod_cast hn.ne') (by exact_mod_cast hs₀.ne')] at h
  have he := congrArg (fun z : ℝ => (z:ℂ)) h
  simp only [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_ofNat,Complex.ofReal_natCast] at he
  linear_combination a s*he

private abbrev ChenArithmetic := ArithmeticFunction ℝ

open OAI.Problem337.Vaughan in
private def hbRemainder (t : ℕ) (h : ChenArithmetic) : List ChenArithmetic → ChenArithmetic
  | [] => h
  | f::fs => hbRemainder t (shortPart t (h*f)) fs

open OAI.Problem337.Vaughan in
private def hbCrossings (t : ℕ) (h : ChenArithmetic) : List ChenArithmetic → List (ChenArithmetic×ChenArithmetic)
  | [] => []
  | f::fs => (longPart t (h*f),fs.prod)::hbCrossings t (shortPart t (h*f)) fs

open OAI.Problem337.Vaughan in
private theorem hb_crossing_identity (t : ℕ) (fs : List ChenArithmetic) (h : ChenArithmetic) :
    h*fs.prod=hbRemainder t h fs+((hbCrossings t h fs).map (fun z => z.1*z.2)).sum := by
  induction fs generalizing h with
  | nil => simp [hbRemainder,hbCrossings]
  | cons f fs ih =>
    simp only [List.prod_cons,hbRemainder,hbCrossings,List.map_cons,List.sum_cons]
    have he := congrArg (fun w : ChenArithmetic => w*fs.prod) (shortPart_add_longPart t (h*f))
    rw [add_mul,ih] at he
    linear_combination -he

private theorem convolution_support_upper (f g : ChenArithmetic) (X Y : ℕ)
    (hf : ∀ n,X < n → f n=0) (hg : ∀ n,Y < n → g n=0) (n : ℕ) (hn : X*Y < n) :
    (f*g) n=0 := by
  rw [ArithmeticFunction.mul_apply]
  apply sum_eq_zero; intro t ht
  have he := (Nat.mem_divisorsAntidiagonal.mp ht).1
  by_cases h₁ : X < t.1
  · rw [hf _ h₁,zero_mul]
  · have h₂ : Y < t.2 := by
      by_contra! h
      have hh := Nat.mul_le_mul (le_of_not_gt h₁) h
      omega
    rw [hg _ h₂,mul_zero]

open OAI.Problem337.Vaughan in
private theorem hb_crossing_ranges (t : ℕ) (fs : List ChenArithmetic) (h : ChenArithmetic)
    (hs : ∀ n,t < n → h n=0) (hf : ∀ f∈fs,∀ n,t < n → f n=0) :
    (∀ n,t < n → hbRemainder t h fs n=0) ∧
    ∀ z∈hbCrossings t h fs,∀ n,n≤t ∨ t^2 < n → z.1 n=0 := by
  induction fs generalizing h with
  | nil => exact ⟨hs,fun z hz => (List.not_mem_nil hz).elim⟩
  | cons f fs ih =>
    have hshort (n : ℕ) (hn : t < n) : shortPart t (h*f) n=0 := by simp [not_le.mpr hn]
    obtain ⟨hr,hc⟩ := ih (shortPart t (h*f)) hshort (fun g hg => hf g (List.mem_cons_of_mem _ hg))
    refine ⟨hr,?_⟩
    intro z hz n hn
    rcases List.mem_cons.mp hz with he|he
    · subst z; change longPart t (h*f) n=0
      rcases hn with hn|hn
      · simp [not_lt.mpr hn]
      · simp only [longPart_apply]
        split
        · exact convolution_support_upper h f t t hs (hf f List.mem_cons_self) n (by simpa only [sq] using hn)
        · rfl
    · exact hc z he n hn

-- Splitting small factors at the first product above t produces at most one
-- bilinear sum per position; its grouped coefficient lies in (t,t squared].
theorem chen_small_factor_decomposition (t : ℕ) (ht : 0<t) (fs : List ChenArithmetic)
    (hf : ∀ f∈fs,∀ n,t < n → f n=0) :
    let h := hbRemainder t 1 fs
    let B := hbCrossings t 1 fs
    fs.prod=h+(B.map (fun z => z.1*z.2)).sum ∧
    B.length=fs.length ∧ (∀ n,t < n → h n=0) ∧
    ∀ z∈B,∀ n,n≤t ∨ t^2 < n → z.1 n=0 := by
  intro h B
  have hc := hb_crossing_ranges t fs 1 (fun n hn => ArithmeticFunction.one_apply_ne (by omega)) hf
  have hl (fs : List ChenArithmetic) (h : ChenArithmetic) : (hbCrossings t h fs).length=fs.length := by
    induction fs generalizing h with
    | nil => rfl
    | cons f fs ih => simp [hbCrossings,ih]
  exact ⟨by simpa only [one_mul] using hb_crossing_identity t fs 1,hl fs 1,hc⟩

open OAI.Problem337.Vaughan in
private def hbMiddle (t : ℕ) (f : ChenArithmetic) := longPart t (shortPart (t^4) f)

open OAI.Problem337.Vaughan in
private def hbOutside (t : ℕ) (f : ChenArithmetic) := shortPart t f+longPart (t^4) f

private theorem hb_factor_split (t : ℕ) (ht : 0<t) (f : ChenArithmetic) :
    hbMiddle t f+hbOutside t f=f := by
  ext n
  have ht₁ : t≤t^4 := by simpa using Nat.pow_le_pow_right ht (show 1≤4 by decide)
  simp only [hbMiddle,hbOutside,ArithmeticFunction.add_apply,OAI.Problem337.Vaughan.shortPart_apply,OAI.Problem337.Vaughan.longPart_apply]
  split_ifs <;> first | omega | abel

private def middleBilinearTerms (t : ℕ) (c : ChenArithmetic) : List ChenArithmetic → List (ChenArithmetic×ChenArithmetic)
  | [] => []
  | f::fs => (hbMiddle t f,c*fs.prod)::middleBilinearTerms t (c*hbOutside t f) fs

private theorem hb_middle_decomposition (t : ℕ) (ht : 0<t) (fs : List ChenArithmetic) (c : ChenArithmetic) :
    c*fs.prod=c*(fs.map (hbOutside t)).prod+
      ((middleBilinearTerms t c fs).map (fun z => z.1*z.2)).sum := by
  induction fs generalizing c with
  | nil => simp [middleBilinearTerms]
  | cons f fs ih =>
    simp only [List.prod_cons,List.map_cons,List.sum_cons,middleBilinearTerms]
    have hh := ih (c*hbOutside t f)
    calc
      c*(f*fs.prod) = hbMiddle t f*(c*fs.prod)+(c*hbOutside t f)*fs.prod := by
        conv_lhs => rw [←hb_factor_split t ht f]
        ring
      _ = _ := by rw [hh]; ring

private theorem hb_middle_ranges (t : ℕ) (fs : List ChenArithmetic) (c : ChenArithmetic) :
    (middleBilinearTerms t c fs).length=fs.length ∧
      ∀ z∈middleBilinearTerms t c fs,∀ n,n≤t ∨ t^4 < n → z.1 n=0 := by
  induction fs generalizing c with
  | nil => simp [middleBilinearTerms]
  | cons f fs ih =>
    obtain ⟨hl,hr⟩ := ih (c*hbOutside t f)
    refine ⟨by simp [middleBilinearTerms,hl],?_⟩
    intro z hz n hn
    rcases List.mem_cons.mp hz with hz|hz
    · subst z
      change hbMiddle t f n=0
      rcases hn with hn|hn
      · simp [hbMiddle,not_lt.mpr hn]
      · simp [hbMiddle,not_le.mpr hn]
    · exact hr z hz n hn

open OAI.Problem337.Vaughan in
private theorem hb_outside_moebius (t : ℕ) (ht : 0<t) :
    hbOutside t (hbShort (t^4))=hbShort t := by
  ext n
  have ht' : t≤t^4 := by simpa using Nat.pow_le_pow_right ht (show 1≤4 by decide)
  simp only [hbOutside,hbShort,shortPart_apply,longPart_apply,ArithmeticFunction.add_apply]
  split_ifs <;> first | omega | abel

-- The only factors surviving well above the middle range are the smooth zeta
-- and logarithmic factors. Three such large factors vanish below the cube cutoff.
private theorem three_large_zero (K : ℕ) (A f g h : ChenArithmetic) (n : ℕ) (hn : n≤K^3) :
    (A*OAI.Problem337.Vaughan.longPart K f*OAI.Problem337.Vaughan.longPart K g*OAI.Problem337.Vaughan.longPart K h) n=0 := by
  let L : ChenArithmetic→ChenArithmetic := OAI.Problem337.Vaughan.longPart K
  have hL (f : ChenArithmetic) (m : ℕ) (hm : m<K+1) : L f m=0 := by
    simp [L,OAI.Problem337.Vaughan.longPart_apply,show ¬ K < m by omega]
  have hA (m : ℕ) (hm : m<1) : A m=0 := by
    have he : m=0 := by omega
    simp [he]
  have h₁ := below_convolution 1 (K+1) A (L f) hA (hL f)
  have h₂ := below_convolution (1*(K+1)) (K+1) (A*L f) (L g) h₁ (hL g)
  apply below_convolution (1*(K+1)*(K+1)) (K+1) (A*L f*L g) (L h) h₂ (hL h)
  nlinarith only [hn,Nat.zero_le K,sq_nonneg K]

-- The three collections on the right are grouped bilinear convolutions with a
-- first coefficient between t and its fourth power. This identity is for Lambda itself.
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta in
theorem chen_mangoldt_middle_split (t n : ℕ) (ht : 0<t) (hn : n≤t^12) :
    let L := ArithmeticFunction.log
    let Z := (ζ : ChenArithmetic)
    let A := hbShort (t^4)
    let a := hbShort t
    let l := hbOutside t L
    let z := hbOutside t Z
    let B (fs : List ChenArithmetic) := (((middleBilinearTerms t 1 fs).map (fun p : ChenArithmetic×ChenArithmetic => p.1*p.2)).sum) n
    ArithmeticFunction.vonMangoldt n =
      3*(a*l) n-3*(a^2*z*l) n+(a^3*z^2*l) n+
        (3*B [A,L]-3*B [A,A,Z,L]+B [A,A,A,Z,Z,L]) := by
  intro L Z A a l z B
  have hy : n<(t^4+1)^3 := hn.trans_lt (by
    rw [show t^12=(t^4)^3 by ring]; exact Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide))
  have hh := chen_third_heath_brown (t^4) n hy
  have h₁ := congrArg (fun f : ChenArithmetic => f n) (hb_middle_decomposition t ht [A,L] 1)
  have h₂ := congrArg (fun f : ChenArithmetic => f n) (hb_middle_decomposition t ht [A,A,Z,L] 1)
  have h₃ := congrArg (fun f : ChenArithmetic => f n) (hb_middle_decomposition t ht [A,A,A,Z,Z,L] 1)
  have he : hbOutside t A=a := hb_outside_moebius t ht
  simp only [List.prod_cons,List.prod_nil,List.map_cons,List.map_nil,mul_one,one_mul,he,ArithmeticFunction.add_apply] at h₁ h₂ h₃
  change ArithmeticFunction.vonMangoldt n=3*(A*L) n-3*(A^2*Z*L) n+(A^3*Z^2*L) n at hh
  change (A*L) n=(a*l) n+B [A,L] at h₁
  change (A*(A*(Z*L))) n=(a*(a*(z*l))) n+B [A,A,Z,L] at h₂
  change (A*(A*(A*(Z*(Z*L))))) n=(a*(a*(a*(z*(z*l))))) n+B [A,A,A,Z,Z,L] at h₃
  simp only [pow_succ,pow_zero,one_mul,mul_assoc] at hh ⊢
  linarith only [hh,h₁,h₂,h₃]

open OAI.Problem337.Vaughan in
private theorem hb_outside_expand (t n : ℕ) (hn : n≤t^12) (a Z L : ChenArithmetic) :
    let s := shortPart t Z
    let f := shortPart t L
    let T := longPart (t^4) Z
    let G := longPart (t^4) L
    (a^3*(hbOutside t Z)^2*hbOutside t L) n =
      (a^3*s^2*f) n+(a^3*s^2*G) n+2*(a^3*s*T*f) n+
      2*(a^3*s*T*G) n+(a^3*T^2*f) n := by
  intro s f T G
  have hzero : (a^3*T*T*G) n=0 :=
    three_large_zero (t^4) (a^3) Z Z L n (by simpa only [←pow_mul,show 4*3=12 by decide] using hn)
  have he : a^3*(hbOutside t Z)^2*hbOutside t L =
      a^3*s^2*f+a^3*s^2*G+(a^3*s*T*f+a^3*s*T*f)+(a^3*s*T*G+a^3*s*T*G)+a^3*T^2*f+a^3*T*T*G := by
    change a^3*(s+T)^2*(f+G)=_
    ring
  have hh := congrArg (fun a : ChenArithmetic => a n) he
  simp only [ArithmeticFunction.add_apply,hzero,add_zero] at hh
  linarith only [hh]


private theorem block_rows_sum (D L : ℕ) (F : ℕ→ℂ) :
    (∑ j∈range D,∑ s∈range L,F (j*L+s))=∑ d∈range (D*L),F d := by
  induction D with
  | zero => simp
  | succ D ih => rw [sum_range_succ,ih,Nat.succ_mul,sum_range_add]

-- Reindex an actual block of the divisor convolution without cutting either
-- input at the ends of the translated interval.
private theorem divisor_product_window (K L D H b : ℕ) (hK : 0 < K) (hH : H≤b)
    (hcap : b < D*L*K) (F : ℕ→ℕ→ℂ) :
    (∑ i : Fin H,∑ k∈(b-i.val).divisors.filter (fun k => k∈Ico K (2*K)),
      F k ((b-i.val)/k)) =
    productWindow K L H D (b+1-H) (fun k j s => F k (j*L+s)) := by
  classical
  let I := Ioc (b-H) b
  let B := Ico K (2*K)
  have hlo : b+1-H=b-H+1 := by omega
  have hhi : b+1-H+H=b+1 := by omega
  have hswap (n : ℕ) (hn : n∈I) : (∑ k∈n.divisors.filter (fun k => k∈B),F k (n/k))=
      ∑ k∈B,if k∣n then F k (n/k) else 0 := by
    have hn₀ := (mem_Ioc.mp hn).1
    rw [←sum_filter]
    congr 1
    ext k
    simp only [mem_filter,Nat.mem_divisors]
    have hp : n≠0 := by omega
    tauto
  rw [backward_interval_sum b H hH (fun n => ∑ k∈n.divisors.filter (fun k => k∈B),F k (n/k))]
  change (∑ n∈I,_) = _
  rw [sum_congr rfl hswap,sum_comm]
  unfold productWindow
  apply sum_congr rfl
  intro k hk
  have hk₁ := (mem_Ico.mp hk).1
  have hk₀ : 0 < k := by omega
  rw [block_rows_sum D L (fun d => if b+1-H≤d*k ∧ d*k<b+1-H+H then F k d else 0),←sum_filter,←sum_filter]
  apply sum_bij (fun (n : ℕ) _ => n/k)
  · intro n hn
    obtain ⟨hi,hd⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    have he := Nat.div_mul_cancel hd
    have hlarge := Nat.mul_le_mul_left (D*L) hk₁
    have hb' : n/k < D*L := by
      apply (Nat.div_lt_iff_lt_mul hk₀).mpr
      omega
    exact mem_filter.mpr ⟨mem_range.mpr hb',by rw [he,hhi,hlo]; omega⟩
  · intro n hn m hm he
    have hh := congrArg (fun x : ℕ => x*k) he
    simpa only [Nat.div_mul_cancel (mem_filter.mp hn).2,Nat.div_mul_cancel (mem_filter.mp hm).2] using hh
  · intro d hd
    obtain ⟨_,hlo',hhi'⟩ := mem_filter.mp hd
    exact ⟨d*k,mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,dvd_mul_left ..⟩,Nat.mul_div_cancel _ hk₀⟩
  · intro n _; rfl

private theorem backward_block_norm (K L D H b : ℕ) (hK : 0 < K) (hH : H≤b)
    (hcap : b < D*L*K) (ξ : ℂ) (hξ : ‖ξ‖=1) (f : ℕ→ℕ→ℂ) :
    ‖∑ i : Fin H,ξ^i.val*(∑ k∈(b-i.val).divisors.filter (fun k => k∈Ico K (2*K)),f k ((b-i.val)/k))‖ =
    ‖productWindow K L H D (b+1-H) (fun k j s => f k (j*L+s)*(ξ⁻¹)^((j*L+s)*k))‖ := by
  classical
  let F (k d : ℕ) := f k d*(ξ⁻¹)^(d*k)
  have he (i : Fin H) : ξ^i.val*(∑ k∈(b-i.val).divisors.filter (fun k => k∈Ico K (2*K)),f k ((b-i.val)/k))=
      ξ^b*(∑ k∈(b-i.val).divisors.filter (fun k => k∈Ico K (2*K)),F k ((b-i.val)/k)) := by
    simp only [mul_sum,F]
    apply sum_congr rfl
    intro k hk
    have hd := (Nat.mem_divisors.mp (mem_filter.mp hk).1).1
    have hi : i.val≤b := by have := i.isLt; omega
    have hx : ξ≠0 := norm_ne_zero_iff.mp (hξ ▸ one_ne_zero)
    rw [Nat.div_mul_cancel hd,inv_pow,←mul_assoc,show ξ^b=ξ^i.val*ξ^(b-i.val) by rw [←pow_add,Nat.add_sub_of_le hi]]
    field_simp
  rw [sum_congr rfl (fun i _ => he i),←mul_sum,divisor_product_window K L D H b hK hH hcap F,
    norm_mul,norm_pow,hξ,one_pow,one_mul]

-- Summing over the shifted congruences acts on the entire divisor block.
-- M and N bound the actual two coefficient sequences on the occupied ranges.
private theorem divisor_block_shift_mean (t q A U H K : ℕ) [NeZero q]
    (χ : (ZMod q)ˣ) (ξ : ℂ) (hξ : ‖ξ‖=1) (hclose : ‖ξ⁻¹-ZMod.stdAddChar (-(χ:ZMod q))‖≤1/(t:ℝ)^6)
    (ht : 2≤t) (hq : t≤q) (hq' : q≤t^4) (hH : H≤t^6) (hA : H≤A) (hU : A+U≤t^12)
    (hK₀ : t≤K) (hK : K≤2*t^4) (S : Finset ℕ) (hS : ∀ r∈S,0<r ∧ Nat.Coprime 2 r)
    (c : ℕ→ℂ) (W M N : ℝ) (hW : 0≤W) (hM : 0<M) (hN : 0<N) (hc : ∀ r∈S,‖c r‖≤W)
    (a w : ℕ→ℂ) (ha : ∀ k∈Ico K (2*K),‖a k‖≤M) (hw : ∀ d<t^7*(t^5/K+1),‖w d‖≤N) :
    let g (n : ℕ) := ∑ r∈S,if r∣n+2 then c r else 0
    (∑ u∈range U,‖∑ i : Fin H, let n:=A+u-i.val
      ξ^i.val*(∑ k∈n.divisors.filter (fun k => k∈Ico K (2*K)),g n*a k*w (n/k))‖^2)≤
      ((S.card:ℝ)*W)^2*((M*N)^2*(22000*(t:ℝ)^23)) := by
  classical
  intro g
  let L := t^5/K+1
  let D := t^7
  let T := A+U+1
  let key (u : ℕ) := A+u+1-H
  let v (r k j s : ℕ) := if r∣k*(j*L+s)+2 then a k*w (j*L+s)*(ξ⁻¹)^((j*L+s)*k) else 0
  let G (r z : ℕ) := productWindow K L H D z (v r)
  have ht₀ : 0<t := by omega
  have hk₀ : 0<K := by omega
  have ht12 := pow_pos ht₀ 12
  have hT : T≤10*t^12 := by dsimp only [T]; omega
  obtain ⟨hlo,hhi,hL⟩ := available_product_block t K ht hK₀ hK
  have hcap : t^12 ≤ D*L*K := calc
    _ = D*t^5 := by dsimp only [D]; ring
    _ ≤ D*(K*L) := Nat.mul_le_mul_left _ hlo
    _ = _ := by ring
  have hg (r : ℕ) (hr : r∈S) : (∑ z∈range T,‖G r z‖^2) ≤ (M*N)^2*(22000*(t:ℝ)^23) := by
    letI : NeZero r := ⟨(hS r hr).1.ne'⟩
    let x := -(ZMod.unitOfCoprime 2 (hS r hr).2)
    have h := square_progression_rescale t q H T K L D r χ x ht hq hq' hH hT le_rfl hlo hhi hK hL
      (ξ⁻¹) (by simp only [norm_inv,hξ,inv_one]) hclose M N hM hN a w ha hw
    have he (k d : ℕ) : ((x:ZMod r)=(k:ZMod r)*(d:ZMod r)) ↔ r∣k*d+2 := by
      rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
      simp only [x,Units.val_neg,ZMod.coe_unitOfCoprime,Nat.cast_ofNat]
      constructor <;> intro hh <;> linear_combination (norm := ring) -hh
    simpa only [G,v,he] using h
  have hmean := weighted_mean_square S T c G W _ hW hc hg
  let F (k d : ℕ) := g (d*k)*a k*w d
  have hpoint (u : ℕ) (hu : u∈range U) :
      ‖∑ i : Fin H, let n:=A+u-i.val
        ξ^i.val*(∑ k∈n.divisors.filter (fun k => k∈Ico K (2*K)),g n*a k*w (n/k))‖ =
      ‖∑ r∈S,c r*G r (key u)‖ := by
    have he (n : ℕ) : (∑ k∈n.divisors.filter (fun k => k∈Ico K (2*K)),g n*a k*w (n/k))=
        ∑ k∈n.divisors.filter (fun k => k∈Ico K (2*K)),F k (n/k) := by
      apply sum_congr rfl; intro k hk
      dsimp only [F]; rw [Nat.div_mul_cancel (Nat.mem_divisors.mp (mem_filter.mp hk).1).1]
    simp_rw [he]
    rw [backward_block_norm K L D H (A+u) hk₀ (by omega) (by have := mem_range.mp hu; omega) ξ hξ F]
    simp only [G,←product_window_smul,←product_window_sum]
    apply congrArg norm
    apply congrArg (productWindow K L H D (key u))
    funext k j s
    simp only [v,F,g,sum_mul,mul_comm (j*L+s) k]
    apply sum_congr rfl; intro r _
    split_ifs <;> ring
  rw [sum_congr rfl (fun u hu => congrArg (fun z : ℝ => z^2) (hpoint u hu))]
  have hinj : Set.InjOn key ((range U):Set ℕ) := by intro i _ j _ he; dsimp only [key] at he; omega
  rw [←sum_image (f:=fun z => ‖∑ r∈S,c r*G r z‖^2) hinj]
  apply (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)).trans hmean
  apply image_subset_iff.mpr; intro u hu
  exact mem_range.mpr (by have := mem_range.mp hu; dsimp only [key,T]; omega)

private theorem index_middle_block (t k j : ℕ) (ht : 0<t) (hk : t≤k) :
    (k∈Ico (t*2^j) (2*(t*2^j))) ↔ Nat.log 2 (k/t)=j := by
  have hd : 0 < k/t := Nat.div_pos hk ht
  rw [Nat.log_eq_iff (Or.inr ⟨by decide,hd.ne'⟩),mem_Ico,Nat.le_div_iff_mul_le ht,Nat.div_lt_iff_lt_mul ht,pow_succ]
  simp only [mul_comm (2^j) t,show (2^j*2)*t=2*(t*2^j) by ring]

private theorem sum_middle_blocks (t n : ℕ) (ht : 0<t)
    (f : ℕ→ℂ) (hf : ∀ k,k<t ∨ t^4<k → f k=0) :
    (∑ k∈n.divisors,f k)=
      ∑ j∈range (Nat.log 2 (t^3)+1),∑ k∈n.divisors.filter (fun k => k∈Ico (t*2^j) (2*(t*2^j))),f k := by
  classical
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl; intro k _
  by_cases hk : t≤k ∧ k≤t^4
  · have hd : k/t≤t^3 := calc
      _ ≤ t^4/t := Nat.div_le_div_right hk.2
      _ = _ := by rw [show t^4=t^3*t by ring,Nat.mul_div_cancel _ ht]
    have hj : Nat.log 2 (k/t)∈range (Nat.log 2 (t^3)+1) :=
      mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hd))
    simp_rw [index_middle_block t k _ ht hk.1]
    rw [sum_eq_single_of_mem (Nat.log 2 (k/t)) hj (fun j _ hne => if_neg (Ne.symm hne)),if_pos rfl]
  · have hh := hf k (by omega)
    simp [hh]

-- The same estimate holds for every middle divisor simultaneously. Only the
-- number of dyadic intervals enters the loss.
theorem chen_middle_convolution_mean (t q A U H : ℕ) [NeZero q]
    (χ : (ZMod q)ˣ) (ξ : ℂ) (hξ : ‖ξ‖=1) (hclose : ‖ξ⁻¹-ZMod.stdAddChar (-(χ:ZMod q))‖≤1/(t:ℝ)^6)
    (ht : 2≤t) (hq : t≤q) (hq' : q≤t^4) (hH : H≤t^6) (hA : H≤A) (hU : A+U≤t^12)
    (S : Finset ℕ) (hS : ∀ r∈S,0<r ∧ Nat.Coprime 2 r)
    (c : ℕ→ℂ) (W M N : ℝ) (hW : 0≤W) (hM : 0<M) (hN : 0<N) (hc : ∀ r∈S,‖c r‖≤W)
    (a w : ℕ→ℂ) (hr : ∀ k,k<t ∨ t^4<k → a k=0) (ha : ∀ k,‖a k‖≤M) (hw : ∀ d≤t^12,‖w d‖≤N) :
    let g (n : ℕ) := ∑ r∈S,if r∣n+2 then c r else 0
    let F (n : ℕ) := g n*(∑ k∈n.divisors,a k*w (n/k))
    (∑ u∈range U,‖∑ i : Fin H,ξ^i.val*F (A+u-i.val)‖^2)≤
      ((Nat.log 2 (t^3)+1:ℕ):ℝ)^2*(((S.card:ℝ)*W)^2*((M*N)^2*(22000*(t:ℝ)^23))) := by
  classical
  intro g F
  let I := range (Nat.log 2 (t^3)+1)
  let K (j : ℕ) := t*2^j
  let V (j n : ℕ) := ∑ k∈n.divisors.filter (fun k => k∈Ico (K j) (2*K j)),g n*a k*w (n/k)
  let G (j u : ℕ) := ∑ i : Fin H,ξ^i.val*V j (A+u-i.val)
  have ht₀ : 0<t := by omega
  have hG (j : ℕ) (hj : j∈I) : (∑ u∈range U,‖G j u‖^2)≤((S.card:ℝ)*W)^2*((M*N)^2*(22000*(t:ℝ)^23)) := by
    have hlo : t≤K j := Nat.le_mul_of_pos_right t (pow_pos (by decide) _)
    have hpow : 2^j≤t^3 := Nat.pow_le_of_le_log (pow_pos ht₀ 3).ne' (Nat.le_of_lt_succ (mem_range.mp hj))
    have hhi : K j≤2*t^4 := (Nat.mul_le_mul_left t hpow).trans (by have hp := pow_pos ht₀ 4; nlinarith only [hp])
    have hL := (available_product_block t (K j) ht hlo hhi).2.2
    have hd : t^7*(t^5/(K j)+1)≤t^12 := calc
      _ ≤ t^7*(2*t^4) := Nat.mul_le_mul_left _ hL
      _ = 2*t^11 := by ring
      _ ≤ t*t^11 := Nat.mul_le_mul_right _ ht
      _ = _ := by ring
    exact divisor_block_shift_mean t q A U H (K j) χ ξ hξ hclose ht hq hq' hH hA hU hlo hhi S hS c W M N hW hM hN hc a w
      (fun k _ => ha k) (fun d h => hw d (h.le.trans hd))
  have hf (n : ℕ) : F n=∑ j∈I,V j n := by
    simp only [F,mul_sum]
    simpa only [V,I,K,mul_assoc] using sum_middle_blocks t n ht₀ (fun k => g n*a k*w (n/k)) (fun k hk => by rw [hr _ hk,mul_zero,zero_mul])
  have he (u : ℕ) : (∑ i : Fin H,ξ^i.val*F (A+u-i.val))=∑ j∈I,(1:ℂ)*G j u := by
    simp_rw [hf,mul_sum]
    rw [sum_comm]
    simp only [G,one_mul]
  have h := weighted_mean_square I U (fun _ => (1:ℂ)) G 1 _ (by norm_num) (fun _ _ => by simp) hG
  simpa only [he,I,card_range,mul_one] using h

end

end

end Conjectures.Goldbach.ChenWindow
