import Conjectures.Goldbach.ChenShortTargetUnbalanced
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-!
# Sums of two Chen primes in moving target windows

The hypothesis `chenWuShortIntervalInput` is the single-Chen counting estimate from J. Wu,
*Chen’s double sieve, Goldbach’s conjecture and the twin prime problem*, Theorem 5,
with the roughness retained in the proof of Lemma 9.1 and Remark 3 of Section 9.
The short window parameters are specified at the end of Section 10.
The article appeared in *Acta Arithmetica* 114 (2004), 215–273, DOI 10.4064/aa114-3-2.
-/

namespace Conjectures.Goldbach.ChenWindow

open Finset Filter
open scoped BigOperators Classical

/-- Consecutive short windows of variable length can leave at most one block uncovered. -/
theorem chen_greedy_window_mass (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (len : ℕ → ℕ)
    {a b : ℕ} (hab : a ≤ b) {c M : ℝ} (hc : 0 ≤ c)
    (hwidth : ∀ t ∈ Icc a b, 0 < len t ∧ (len t : ℝ) ≤ M)
    (hblock : ∀ t ∈ Icc a b, t + len t ≤ b → c * (len t : ℝ) ≤
      ∑ n ∈ Ioc t (t + len t), f n) :
    c * ((b : ℝ) - a - M) ≤ ∑ n ∈ Ioc a b, f n := by
  classical
  let S := (Icc a b).filter (fun t : ℕ => c * ((t : ℝ) - a) ≤ ∑ n ∈ Ioc a t, f n)
  have haS : a ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hab⟩, by simp⟩
  let t := S.max' ⟨a, haS⟩
  obtain ⟨htI, ht⟩ := mem_filter.mp (show t ∈ S from S.max'_mem _)
  obtain ⟨hat, htb⟩ := mem_Icc.mp htI
  obtain ⟨hlen, hM⟩ := hwidth t htI
  have hstop : b < t + len t := by
    by_contra! h
    have hnext : t + len t ∈ S := by
      apply mem_filter.mpr
      refine ⟨mem_Icc.mpr ⟨by omega, h⟩, ?_⟩
      rw [← sum_Ioc_consecutive f hat (Nat.le_add_right t (len t))]
      push_cast
      calc c * ((t : ℝ) + len t - a) = c * ((t : ℝ) - a) + c * (len t : ℝ) := by ring
           _ ≤ _ := add_le_add ht (hblock t htI h)
    have : t + len t ≤ t := S.le_max' _ hnext
    omega
  have hreal : (b : ℝ) < (t : ℝ) + len t := by exact_mod_cast hstop
  calc
    c * ((b : ℝ) - a - M) ≤ c * ((t : ℝ) - a) := mul_le_mul_of_nonneg_left (by linarith) hc
    _ ≤ _ := ht
    _ ≤ ∑ n ∈ Ioc a b, f n := sum_le_sum_of_subset_of_nonneg
      (fun n hn => mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1, (mem_Ioc.mp hn).2.trans htb⟩)
      (fun n _ _ => hf n)

/-- For small reflected starts, begin at y+H/8. Fixed and positive block mass is only
needed from that start onwards; widths of at most 4H/5 leave a positive fraction. -/
theorem chen_reflected_short_window_mass (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (len : ℕ → ℕ)
    (y H : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (hwidth : ∀ t ∈ Icc (y + H / 8) (y + H), 0 < len t ∧ (len t : ℝ) ≤ 4*(H:ℝ)/5)
    (hblock : ∀ t ∈ Icc (y + H / 8) (y + H), t + len t ≤ y + H →
      c * (len t : ℝ) ≤ ∑ n ∈ Ioc t (t + len t), f n) :
    c * ((H : ℝ)/16) ≤ ∑ n ∈ Ioc y (y + H), f n := by
  have h := chen_greedy_window_mass f hf len (by omega : y+H/8≤y+H) hc hwidth hblock
  have hdivN : 8*(H/8)≤H := by omega
  have hdiv : (8:ℝ)*(H/8:ℕ)≤H := by exact_mod_cast hdivN
  push_cast at h
  calc
    c * ((H : ℝ)/16) ≤ c * ((y + H : ℝ) - (y + (H/8:ℕ)) - 4*H/5) :=
      mul_le_mul_of_nonneg_left (by linarith [show 0≤(H:ℝ) by positivity]) hc
    _ ≤ _ := h
    _ ≤ ∑ n ∈ Ioc y (y + H), f n := sum_le_sum_of_subset_of_nonneg
      (fun n hn => mem_Ioc.mpr ⟨by have := (mem_Ioc.mp hn).1; omega, (mem_Ioc.mp hn).2⟩)
      (fun n _ _ => hf n)

noncomputable def chenWuLength (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (971/1000 : ℝ)⌋₊

theorem chen_wu_endpoint_reflected_mass (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (B y : ℕ) (hy : y ≤ B) (hlarge : 16 ≤ chenWuLength B)
    (hnarrow : 16 * chenWuLength B ≤ B) {c : ℝ} (hc : 0 ≤ c)
    (hlocal : ∀ t ∈ Icc (chenWuLength B/8) B, c * (chenWuLength t : ℝ) ≤
      ∑ n ∈ Ioc t (t + chenWuLength t), f n) :
    c * ((chenWuLength B : ℝ)/16) ≤ ∑ n ∈ Ioc y (y + chenWuLength B), f n := by
  let H := chenWuLength B
  change 16 ≤ H at hlarge
  change 16 * H ≤ B at hnarrow
  change c*((H:ℝ)/16) ≤ ∑ n ∈ Ioc y (y+H), f n
  have hHreal : (16:ℝ) ≤ H := by exact_mod_cast hlarge
  have hBfloor : (B : ℝ) ^ (971/1000 : ℝ) < (H : ℝ) + 1 := Nat.lt_floor_add_one _
  have hBfloor' : (H:ℝ) ≤ (B:ℝ)^(971/1000:ℝ) := Nat.floor_le (by positivity)
  by_cases hlow : 2*y ≤ B
  · apply chen_reflected_short_window_mass f hf chenWuLength y H hc
    · intro t ht
      obtain ⟨htl,htu⟩ := mem_Icc.mp ht
      have ht1 : 1 ≤ t := by omega
      have htr : (0:ℝ) ≤ t := Nat.cast_nonneg _
      have htb : 16*t ≤ 9*B := by omega
      have htR : (t:ℝ) ≤ (9/16:ℝ)*B := by
        have h : (16:ℝ)*t ≤ 9*B := by exact_mod_cast htb
        linarith
      have hs : (9/16:ℝ)^(971/1000:ℝ) ≤ 3/4 := by
        apply (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num : (1/2:ℝ)≤971/1000)).trans
        rw [← Real.sqrt_eq_rpow]
        nlinarith [Real.sq_sqrt (show (0:ℝ)≤9/16 by norm_num), Real.sqrt_nonneg (9/16:ℝ)]
      constructor
      · apply Nat.le_floor
        simpa using (Real.rpow_le_rpow (by norm_num : (0:ℝ)≤1) (by exact_mod_cast ht1) (by norm_num : (0:ℝ)≤971/1000))
      · calc (chenWuLength t : ℝ) ≤ (t:ℝ)^(971/1000:ℝ) := Nat.floor_le (by positivity)
             _ ≤ ((9/16:ℝ)*B)^(971/1000:ℝ) := Real.rpow_le_rpow htr htR (by norm_num)
             _ = (9/16:ℝ)^(971/1000:ℝ)*(B:ℝ)^(971/1000:ℝ) := Real.mul_rpow (by norm_num) (by positivity)
             _ ≤ (3/4:ℝ)*(B:ℝ)^(971/1000:ℝ) := mul_le_mul_of_nonneg_right hs (by positivity)
             _ ≤ 4*(H:ℝ)/5 := by linarith
    · intro t ht _
      obtain ⟨htl,htu⟩ := mem_Icc.mp ht
      apply hlocal t (mem_Icc.mpr ⟨by omega, by omega⟩)
  · have hyR : (B:ℝ) ≤ 2*y := by exact_mod_cast (by omega : B≤2*y)
    have htwo : (2:ℝ)^(971/1000:ℝ) ≤ 2 := by
      simpa using (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (by norm_num : (971/1000:ℝ)≤1))
    have hp : (B:ℝ)^(971/1000:ℝ) ≤ 2*(y:ℝ)^(971/1000:ℝ) := by
      calc (B:ℝ)^(971/1000:ℝ) ≤ ((2:ℝ)*y)^(971/1000:ℝ) := Real.rpow_le_rpow (by positivity) hyR (by norm_num)
           _ = _ := Real.mul_rpow (by norm_num) (by positivity)
           _ ≤ _ := mul_le_mul_of_nonneg_right htwo (by positivity)
    have hyfloor : (y:ℝ)^(971/1000:ℝ) < (chenWuLength y:ℝ)+1 := Nat.lt_floor_add_one _
    have hylen : chenWuLength y ≤ H := Nat.floor_mono (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hy) (by norm_num))
    calc c*((H:ℝ)/16) ≤ c*(chenWuLength y:ℝ) := mul_le_mul_of_nonneg_left (by linarith) hc
         _ ≤ _ := hlocal y (mem_Icc.mpr ⟨by omega, hy⟩)
         _ ≤ ∑ n ∈ Ioc y (y+H), f n := sum_le_sum_of_subset_of_nonneg
           (fun n hn => mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1, by have := (mem_Ioc.mp hn).2; omega⟩)
           (fun n _ _ => hf n)

/-- Size conditions for the reflected blocks, including a common sieve power for all starts. -/
theorem chen_wu_reflected_scales_strict (T : ℕ) : ∀ᶠ B : ℕ in atTop,
    16 ≤ chenWuLength B ∧ 16*chenWuLength B ≤ B ∧ T ≤ chenWuLength B/8 ∧
    ∀ t : ℕ, chenWuLength B/8 ≤ t →
      (2*(B:ℝ))^(1/8192:ℝ) < (t:ℝ)^(1/20:ℝ) := by
  have hp (a : ℝ) (ha : 0<a) (K:ℝ) : ∀ᶠ B : ℕ in atTop, K ≤ (B:ℝ)^a :=
    ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop K
  filter_upwards [eventually_ge_atTop (4:ℕ), hp _ (by norm_num : (0:ℝ)<29/1000) 16,
    hp _ (by norm_num : (0:ℝ)<471/1000) 16,
    hp _ (by norm_num : (0:ℝ)<971/1000) (8*(T:ℝ)+40)] with B hB hsmall hmid hscale
  have hBR : (4:ℝ)≤B := by exact_mod_cast hB
  have hpos : (0:ℝ)<B := by linarith
  have hlo : (chenWuLength B:ℝ) ≤ (B:ℝ)^(971/1000:ℝ) := Nat.floor_le (by positivity)
  have hhi : (B:ℝ)^(971/1000:ℝ) < (chenWuLength B:ℝ)+1 := Nat.lt_floor_add_one _
  have hmanyR : (8:ℝ)*T+32≤chenWuLength B := by linarith
  have hmany : 8*T+32 ≤ chenWuLength B := by exact_mod_cast hmanyR
  have hshrink : (16:ℝ)*(chenWuLength B:ℝ) ≤ B := by
    calc (16:ℝ)*(chenWuLength B:ℝ) ≤ (B:ℝ)^(29/1000:ℝ)*(B:ℝ)^(971/1000:ℝ) :=
           mul_le_mul hsmall hlo (by positivity) (by positivity)
         _ = _ := by rw [←Real.rpow_add hpos]; norm_num
  refine ⟨by omega, by exact_mod_cast hshrink, by omega, ?_⟩
  intro t ht
  have htn : 8*t+7≥chenWuLength B := by omega
  have htR : (chenWuLength B:ℝ) ≤ 8*t+7 := by exact_mod_cast htn
  have ht2 : (2:ℝ)≤t := by exact_mod_cast (by omega : 2≤t)
  have hroot : (16:ℝ)*Real.sqrt B ≤ (B:ℝ)^(971/1000:ℝ) := by
    rw [Real.sqrt_eq_rpow]
    calc (16:ℝ)*(B:ℝ)^(1/2:ℝ) ≤ (B:ℝ)^(471/1000:ℝ)*(B:ℝ)^(1/2:ℝ) :=
           mul_le_mul_of_nonneg_right hmid (by positivity)
         _ = _ := by rw [←Real.rpow_add hpos]; norm_num
  have hrt1 : (1:ℝ)≤Real.sqrt B := by nlinarith [Real.sq_sqrt hpos.le, Real.sqrt_nonneg (B:ℝ)]
  have hrt : Real.sqrt B ≤ (t:ℝ) := by linarith
  have hBs : (B:ℝ)≤(t:ℝ)^2 := by
    nlinarith [sq_le_sq' (a := Real.sqrt B) (b := (t:ℝ)) (by linarith) hrt, Real.sq_sqrt hpos.le]
  have hcube : (2:ℝ)*B≤(t:ℝ)^3 := by
    calc (2:ℝ)*B ≤ (t:ℝ)*(t:ℝ)^2 := mul_le_mul ht2 hBs (by positivity) (by positivity)
         _ = _ := by ring
  calc
    (2*(B:ℝ))^(1/8192:ℝ) ≤ ((t:ℝ)^3)^(1/8192:ℝ) := Real.rpow_le_rpow (by positivity) hcube (by norm_num)
    _ = (t:ℝ)^(3*(1/8192):ℝ) := (Real.rpow_natCast_mul (by positivity) 3 (1/8192:ℝ)).symm
    _ < (t:ℝ)^(1/20:ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)

theorem chen_wu_reflected_scales (T : ℕ) : ∀ᶠ B : ℕ in atTop,
    16 ≤ chenWuLength B ∧ 16*chenWuLength B ≤ B ∧ T ≤ chenWuLength B/8 ∧
    ∀ t : ℕ, chenWuLength B/8 ≤ t →
      (2*(B:ℝ))^(1/8192:ℝ) ≤ (t:ℝ)^(1/20:ℝ) := by
  filter_upwards [chen_wu_reflected_scales_strict T] with B h
  exact ⟨h.1,h.2.1,h.2.2.1,fun t ht => (h.2.2.2 t ht).le⟩

/-- The moving-start single-Chen theorem needed from Wu, with a smaller roughness exponent
than his 0.0785. This is a proposition serving as a hypothesis. -/
def chenWuPrime (z : ℝ) (p : ℕ) : Prop := p.Prime ∧ (p+2).primeFactorsList.length ≤ 2 ∧
  p % 6 = 5 ∧ ∀ l ∈ (p+2).primeFactorsList, z ≤ (l:ℝ)

noncomputable def chenWuCount (z : ℝ) (a b : ℕ) : ℕ := by
  classical
  exact ((Ioc a b).filter (chenWuPrime z)).card

def chenWuShortIntervalInput : Prop := ∃ c : ℝ, 0<c ∧ ∀ᶠ t : ℕ in atTop,
  c * (chenWuLength t : ℝ) ≤ (chenWuCount ((t:ℝ)^(1/20:ℝ)) t (t+chenWuLength t) : ℝ)*
    (Real.log (t:ℝ))^2

def chenWuSiftedPrime (z : ℝ) (p : ℕ) : Prop := p.Prime ∧ (p+2).primeFactorsList.length ≤ 2 ∧
  p % 6 = 5 ∧ z < (p:ℝ) ∧ ∀ l ∈ (p+2).primeFactorsList, z < (l:ℝ)

noncomputable def chenWuSiftedCount (z : ℝ) (a b : ℕ) : ℕ := by
  classical
  exact ((Ioc a b).filter (chenWuSiftedPrime z)).card

/-- The natural-number iterates fit the exact real exponent with an absolute density loss. -/
theorem chen_wu_iterated_endpoint (X : ℕ) (h : 1 ≤ chenWuLength (chenWuLength X)) :
    chenWuLength (chenWuLength X) ≤ ⌊(X:ℝ)^(942841/1000000:ℝ)⌋₊ ∧
    ⌊(X:ℝ)^(942841/1000000:ℝ)⌋₊ ≤ 4 * chenWuLength (chenWuLength X) := by
  let B := chenWuLength X
  let H := chenWuLength B
  change 1≤H at h
  have hr : (X:ℝ)^(942841/1000000:ℝ) = ((X:ℝ)^(971/1000:ℝ))^(971/1000:ℝ) := by
    rw [← Real.rpow_mul (by positivity)]; norm_num
  rw [hr]
  have hBL : (B:ℝ)≤(X:ℝ)^(971/1000:ℝ) := Nat.floor_le (by positivity)
  have hBU : (X:ℝ)^(971/1000:ℝ) < (B:ℝ)+1 := Nat.lt_floor_add_one _
  have hHU : (B:ℝ)^(971/1000:ℝ) < (H:ℝ)+1 := Nat.lt_floor_add_one _
  have hB : 1≤B := by
    by_contra! h0
    have : B=0 := by omega
    change 1≤chenWuLength B at h
    rw [this] at h
    norm_num [chenWuLength] at h
  constructor
  · exact Nat.floor_mono (Real.rpow_le_rpow (by positivity) hBL (by norm_num))
  · have hB1 : (1:ℝ)≤B := by exact_mod_cast hB
    have ht : (2:ℝ)^(971/1000:ℝ) ≤ 2 := by
      simpa using (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (by norm_num : (971/1000:ℝ)≤1))
    have hH1 : (1:ℝ)≤H := by exact_mod_cast h
    have hp : (((⌊((X:ℝ)^(971/1000:ℝ))^(971/1000:ℝ)⌋₊:ℕ):ℝ)) ≤ 4*H := calc
      _ ≤ ((X:ℝ)^(971/1000:ℝ))^(971/1000:ℝ) := Nat.floor_le (by positivity)
      _ ≤ (2*(B:ℝ))^(971/1000:ℝ) := Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ = (2:ℝ)^(971/1000:ℝ)*(B:ℝ)^(971/1000:ℝ) := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 2*(B:ℝ)^(971/1000:ℝ) := mul_le_mul_of_nonneg_right ht (by positivity)
      _ ≤ 4*H := by linarith
    exact_mod_cast hp

/-- The true reflected count is uniform even for y=0 or y=B. -/
theorem chen_wu_genuine_reflected_strict (hWu : chenWuShortIntervalInput) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ B : ℕ in atTop, ∀ y ≤ B,
      c*(chenWuLength B:ℝ) ≤
      (chenWuSiftedCount ((2*(B:ℝ))^(1/8192:ℝ)) y (y+chenWuLength B):ℝ)*(Real.log (2*(B:ℝ)))^2 := by
  classical
  obtain ⟨c,hc,hlocal⟩ := hWu
  obtain ⟨T,hT⟩ := eventually_atTop.mp hlocal
  refine ⟨c/16,by positivity,?_⟩
  filter_upwards [chen_wu_reflected_scales_strict T, eventually_ge_atTop (2:ℕ)] with B hscale hB
  obtain ⟨hL,hn,hstart,hcut⟩ := hscale
  let z := (2*(B:ℝ))^(1/8192:ℝ)
  let W := (Real.log (2*(B:ℝ)))^2
  let f (n : ℕ) : ℝ := if chenWuSiftedPrime z n then W else 0
  have hmass (a b : ℕ) : ∑ n ∈ Ioc a b, f n = (chenWuSiftedCount z a b:ℝ)*W := by
    simp only [f, chenWuSiftedCount, ←sum_filter, sum_const, nsmul_eq_mul]
  intro y hy
  have hb := chen_wu_endpoint_reflected_mass f (fun n => by dsimp [f,W]; split <;> positivity)
    B y hy hL hn hc.le (by
      intro t ht
      obtain ⟨hmin,hmax⟩ := mem_Icc.mp ht
      have ht1 : 1≤t := by omega
      have htR : (1:ℝ)≤t := by exact_mod_cast ht1
      have hpw : (t:ℝ)^(1/20:ℝ) ≤ t := by
        simpa using (Real.rpow_le_rpow_of_exponent_le htR (by norm_num : (1/20:ℝ)≤1))
      have hcnt : chenWuCount ((t:ℝ)^(1/20:ℝ)) t (t+chenWuLength t) ≤ chenWuSiftedCount z t (t+chenWuLength t) := by
        apply card_le_card
        intro n hn
        obtain ⟨hi,hp,hΩ,hmod,hrough⟩ := mem_filter.mp hn
        have htn : (t:ℝ) < n := by exact_mod_cast (mem_Ioc.mp hi).1
        exact mem_filter.mpr ⟨hi,hp,hΩ,hmod,((hcut t hmin).trans_le hpw).trans htn,
          fun l hl => (hcut t hmin).trans_le (hrough l hl)⟩
      have hlog : Real.log (t:ℝ) ≤ Real.log (2*(B:ℝ)) :=
        Real.log_le_log (by linarith) (by exact_mod_cast (by omega : t≤2*B))
      rw [hmass]
      exact (hT t (hstart.trans hmin)).trans (mul_le_mul (by exact_mod_cast hcnt)
        (pow_le_pow_left₀ (Real.log_nonneg htR) hlog 2) (by positivity) (by positivity)))
  rw [hmass] at hb
  linarith

theorem chen_wu_genuine_reflected (hWu : chenWuShortIntervalInput) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ B : ℕ in atTop, ∀ y ≤ B,
      c*(chenWuLength B:ℝ) ≤
      (chenWuCount ((2*(B:ℝ))^(1/8192:ℝ)) y (y+chenWuLength B):ℝ)*(Real.log (2*(B:ℝ)))^2 := by
  classical
  obtain ⟨c,hc,h⟩ := chen_wu_genuine_reflected_strict hWu
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with B hb
  intro y hy
  have hcnt (z : ℝ) (a b : ℕ) : chenWuSiftedCount z a b ≤ chenWuCount z a b := by
    apply card_le_card
    intro n hn
    obtain ⟨hi,hp,hΩ,hmod,_,hr⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hi,hp,hΩ,hmod,fun l hl => (hr l hl).le⟩
  exact (hb y hy).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcnt _ _ _) (by positivity))

/-- Genuine Chen primes in the first window, with the cutoff needed for the small summand. -/
noncomputable def chenWuOuterPrimes (X : ℕ) : Finset ℕ := by
  classical
  let B := chenWuLength X
  exact (Ioc (X-B) X).filter (chenWuSiftedPrime ((2*(B:ℝ))^(1/8192:ℝ)))

theorem chen_wu_nthRoot_floor (n Y : ℕ) (hn : n≠0) :
    Nat.nthRoot n Y = ⌊(Y:ℝ)^(1/(n:ℝ))⌋₊ := by
  apply eq_of_forall_le_iff
  intro k
  rw [Nat.le_nthRoot_iff hn, Nat.le_floor_iff (by positivity), one_div,
    Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by exact_mod_cast (Nat.pos_of_ne_zero hn)),
    Real.rpow_natCast]
  norm_cast

theorem chen_wu_sifted_avoids {z : ℝ} (hz : 0 ≤ z) {p : ℕ} (hp : chenWuSiftedPrime z p)
    {l : ℕ} (hl : l.Prime) (hlz : l ≤ ⌊z⌋₊) : ¬l∣p ∧ ¬l∣p+2 := by
  obtain ⟨hp,_,_,hsize,hf⟩ := hp
  have hle : (l:ℝ) ≤ z := (Nat.cast_le.mpr hlz).trans (Nat.floor_le hz)
  constructor
  · intro hd
    have he := (Nat.prime_dvd_prime_iff_eq hl hp).mp hd
    subst l
    linarith
  · intro hd
    exact (lt_irrefl z) ((hf l ((Nat.mem_primeFactorsList_iff_dvd (by omega) hl).mpr hd)).trans_le hle)

theorem chen_wu_outer_support {p X : ℕ} (hp : p ∈ chenWuOuterPrimes X) :
    p ≤ X ∧ X-p ≤ chenWuLength X ∧ p.Prime ∧ (p+2).primeFactorsList.length ≤ 2 ∧
    p % 6 = 5 ∧ ∀ l : ℕ, l.Prime → l ≤ ⌊(2*(chenWuLength X:ℝ))^(1/8192:ℝ)⌋₊ →
      ¬l∣p ∧ ¬l∣p+2 := by
  classical
  obtain ⟨hi,hp⟩ := mem_filter.mp hp
  obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hi
  exact ⟨hhi, by omega,hp.1,hp.2.1,hp.2.2.1,fun _ hl hz => chen_wu_sifted_avoids (by positivity) hp hl hz⟩

/-- Wu's first window at t=X−B supplies an outer set of mass ≫(2B)/log²(2B). -/
theorem chen_wu_outer_mass (hWu : chenWuShortIntervalInput) :
    ∃ u : ℝ, 0<u ∧ ∀ᶠ X : ℕ in atTop, u*(2*(chenWuLength X:ℝ)) ≤
      ((chenWuOuterPrimes X).card:ℝ)*(Real.log (2*(chenWuLength X:ℝ)))^2 := by
  classical
  obtain ⟨c,hc,hlocal⟩ := hWu
  obtain ⟨T,hT⟩ := eventually_atTop.mp hlocal
  refine ⟨c/32,by positivity,?_⟩
  filter_upwards [chen_wu_reflected_scales_strict T] with X hscale
  let B := chenWuLength X
  let t := X-B
  change 16≤B ∧ 16*B≤X ∧ T≤B/8 ∧ ∀ n : ℕ, B/8≤n → _ at hscale
  obtain ⟨hB,hBX,hstart,hcut⟩ := hscale
  have hB16 : (16:ℝ)≤B := by exact_mod_cast hB
  have htX : t≤X := by dsimp [t]; omega
  have htlarge : B≤t := by dsimp [t]; omega
  have ht1 : (1:ℝ)≤t := by exact_mod_cast (by omega : 1≤t)
  have htmin : B/8≤t := by omega
  have hX1 : (1:ℝ)≤X := by exact_mod_cast (by omega : 1≤X)
  have hBL : (B:ℝ)≤(X:ℝ)^(971/1000:ℝ) := Nat.floor_le (by positivity)
  have hBU : (X:ℝ)^(971/1000:ℝ) < (B:ℝ)+1 := Nat.lt_floor_add_one _
  have htU : (t:ℝ)^(971/1000:ℝ) < (chenWuLength t:ℝ)+1 := Nat.lt_floor_add_one _
  have htwo : (2:ℝ)^(971/1000:ℝ)≤2 := by
    simpa using (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (by norm_num : (971/1000:ℝ)≤1))
  have hcomp : (X:ℝ)^(971/1000:ℝ) ≤ 2*(t:ℝ)^(971/1000:ℝ) := calc
    _ ≤ (2*(t:ℝ))^(971/1000:ℝ) := Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast (by dsimp [t]; omega : X≤2*t)) (by norm_num)
    _ = (2:ℝ)^(971/1000:ℝ)*(t:ℝ)^(971/1000:ℝ) := Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right htwo (by positivity)
  have hfour : (B:ℝ)/4 ≤ chenWuLength t := by linarith
  have hlens : chenWuLength t ≤ B := Nat.floor_mono
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast htX) (by norm_num))
  have hcut' : (2*(B:ℝ))^(1/8192:ℝ) < (t:ℝ)^(1/20:ℝ) :=
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : 2*B≤2*X)) (by norm_num)).trans_lt (hcut t htmin)
  have hpw : (t:ℝ)^(1/20:ℝ) ≤ t := by
    simpa using (Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num : (1/20:ℝ)≤1))
  have hcnt : chenWuCount ((t:ℝ)^(1/20:ℝ)) t (t+chenWuLength t) ≤ (chenWuOuterPrimes X).card := by
    apply card_le_card
    intro n hn
    obtain ⟨hi,hp,hΩ,hmod,hrough⟩ := mem_filter.mp hn
    obtain ⟨htn,hnu⟩ := mem_Ioc.mp hi
    have htnR : (t:ℝ)<n := by exact_mod_cast htn
    apply mem_filter.mpr
    refine ⟨mem_Ioc.mpr ⟨htn,?_⟩,hp,hΩ,hmod,(hcut'.trans_le hpw).trans htnR,fun l hl => hcut'.trans_le (hrough l hl)⟩
    have htB : t+B=X := by dsimp [t]; omega
    omega
  have hsqrt : Real.sqrt X ≤ (X:ℝ)^(971/1000:ℝ) := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  have hroot : Real.sqrt X ≤ 2*(B:ℝ) := by linarith
  have hxsql : (X:ℝ) ≤ (2*(B:ℝ))^2 := by
    nlinarith [sq_le_sq' (a := Real.sqrt X) (b := 2*(B:ℝ)) (by linarith [Real.sqrt_nonneg (X:ℝ)]) hroot,
      Real.sq_sqrt (show (0:ℝ)≤X by positivity)]
  have hlog : Real.log (t:ℝ) ≤ 2*Real.log (2*(B:ℝ)) := by
    calc Real.log (t:ℝ) ≤ Real.log ((2*(B:ℝ))^2) :=
           Real.log_le_log (by linarith) ((by exact_mod_cast htX : (t:ℝ)≤X).trans hxsql)
         _ = _ := by rw [Real.log_pow]; norm_num
  have hmass := hT t (hstart.trans htmin)
  have hupper := mul_le_mul (Nat.cast_le (α:=ℝ).mpr hcnt)
    (pow_le_pow_left₀ (Real.log_nonneg ht1) hlog 2) (sq_nonneg _) (Nat.cast_nonneg _)
  change c/32*(2*(B:ℝ)) ≤ ((chenWuOuterPrimes X).card:ℝ)*(Real.log (2*(B:ℝ)))^2
  have h1 := mul_le_mul_of_nonneg_left hfour hc.le
  nlinarith only [h1, hmass.trans hupper]

private theorem wu_length_atTop : Tendsto chenWuLength atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<971/1000)).comp
    tendsto_natCast_atTop_atTop)

private theorem wu_length_mono : Monotone chenWuLength := fun _ _ h =>
  Nat.floor_mono (Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by norm_num))

private theorem wu_endpoint_admissible : ∀ᶠ X : ℕ in atTop,
    X ≤ (chenWuLength (chenWuLength X))^2 := by
  have hlim := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<442841/1000000)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop 8
  filter_upwards [hlim, (wu_length_atTop.comp wu_length_atTop).eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℕ)] with X hx hH hX
  let H := chenWuLength (chenWuLength X)
  have hf := (chen_wu_iterated_endpoint X hH).2
  have hfR : (⌊(X:ℝ)^(942841/1000000:ℝ)⌋₊ : ℝ) ≤ 4*(H:ℝ) := by exact_mod_cast hf
  have hhi := Nat.lt_floor_add_one ((X:ℝ)^(942841/1000000:ℝ))
  have hroot : (8:ℝ)*Real.sqrt X ≤ (X:ℝ)^(942841/1000000:ℝ) := by
    rw [Real.sqrt_eq_rpow]
    calc (8:ℝ)*(X:ℝ)^(1/2:ℝ) ≤ (X:ℝ)^(442841/1000000:ℝ)*(X:ℝ)^(1/2:ℝ) :=
           mul_le_mul_of_nonneg_right hx (by positivity)
         _ = _ := by rw [←Real.rpow_add (show (0:ℝ)<X by exact_mod_cast hX)]; norm_num
  have hHr : (1:ℝ)≤H := by exact_mod_cast hH
  have hrs : Real.sqrt X ≤ (H:ℝ) := by linarith
  have : (X:ℝ)≤(H:ℝ)^2 := by
    nlinarith [sq_le_sq' (a:=Real.sqrt X) (b:=(H:ℝ)) (by linarith [Real.sqrt_nonneg (X:ℝ)]) hrs,
      Real.sq_sqrt (show (0:ℝ)≤X by positivity)]
  exact_mod_cast this

private def wuRepresented (n : ℕ) : Prop := Nat.mod n 6=4 ∧ ∃ p q : ℕ, chen p ∧ chen q ∧ p+q=n

private noncomputable def wuIndicator (n : ℕ) : ℝ := by
  classical
  exact if wuRepresented n then 1 else 0

private theorem wuIndicator_nonneg (n : ℕ) : 0≤wuIndicator n := by
  classical
  simp only [wuIndicator]; split <;> norm_num

private theorem wuIndicator_sum (s : Finset ℕ) : (∑ n ∈ s, wuIndicator n) =
    ((s.filter (fun n => Nat.mod n 6=4 ∧ ∃p q : ℕ, chen p ∧ chen q ∧ p+q=n)).card:ℝ) := by
  classical
  calc
    ∑ n ∈ s, wuIndicator n = ∑ n ∈ s, if wuRepresented n then (1:ℝ) else 0 := by
      apply sum_congr rfl
      intro n _
      by_cases h : wuRepresented n <;> simp [wuIndicator, h]
    _ = ((s.filter wuRepresented).card:ℝ) := Finset.sum_boole wuRepresented s
    _ = _ := by congr 2; ext n; simp [wuRepresented]

/-- Positive mass at the exact integer length obtained from the two Chen windows. -/
private theorem wu_positive_at_endpoint (hWu : chenWuShortIntervalInput) : ∃ a : ℝ, 0<a ∧
    ∀ᶠ X : ℕ in atTop, a*(chenWuLength (chenWuLength X):ℝ) ≤
    ∑ n ∈ Icc X (X+chenWuLength (chenWuLength X)), wuIndicator n := by
  classical
  obtain ⟨C,hC,hrows⟩ := chen_two_scale_distinct_of_single_counts
  obtain ⟨u,hu,hP⟩ := chen_wu_outer_mass hWu
  obtain ⟨v,hv,hQ⟩ := chen_wu_genuine_reflected_strict hWu
  obtain ⟨T,hT⟩ := eventually_atTop.mp hrows
  refine ⟨(u*v)^2/C,by positivity,?_⟩
  filter_upwards [hP,wu_length_atTop.eventually hQ, wu_length_atTop.eventually_ge_atTop T,
    chen_wu_reflected_scales 0, wu_length_atTop.eventually (chen_wu_reflected_scales 0),
    wu_endpoint_admissible] with X hpMass hqMass hTsize hscale hscale' hadm
  let B := chenWuLength X
  let H := chenWuLength B
  let Y := 2*B
  let z := (2*(B:ℝ))^(1/8192:ℝ)
  let Q (p : ℕ) := (Ioc (X-p) (X-p+H)).filter (chenWuSiftedPrime z)
  change 16 ≤ B ∧ 16*B ≤ X ∧ _ at hscale
  change 16 ≤ H ∧ 16*H ≤ B ∧ _ at hscale'
  have hYX : Y≤X := by dsimp [Y]; omega
  have hHX : H≤X := by omega
  have hY : T≤Y := by dsimp [B,Y]; omega
  have hroot : Nat.nthRoot 8192 Y=⌊z⌋₊ := by
    simpa [Y,z] using chen_wu_nthRoot_floor 8192 Y (by decide)
  rw [wuIndicator_sum]
  apply hT Y hY X H hYX hadm hHX (chenWuOuterPrimes X) Q ?_ u v hu hv ?_ ?_
  · intro p hp q hq
    obtain ⟨hpX,hy,hpp,hpΩ,hp6,hpavoid⟩ := chen_wu_outer_support hp
    obtain ⟨hit,hqs⟩ := mem_filter.mp hq
    obtain ⟨hql,hqu⟩ := mem_Ioc.mp hit
    obtain ⟨hqp,hqΩ,hq6,_,_⟩ := hqs
    have hrep : p+q-q=p := by omega
    have hqY : q≤Y := by dsimp [Y]; change X-p≤B at hy; omega
    refine ⟨mem_Icc.mpr ⟨by omega,by omega⟩, hqY, by omega, ?_, ⟨hqp,hqΩ⟩,
      by simpa only [hrep] using (show chen p from ⟨hpp,hpΩ⟩), ?_⟩
    · change (p+q)%6=4
      omega
    · intro l hl
      obtain ⟨hlY,hlprime⟩ := Nat.mem_primesLE.mp hl
      rw [hroot] at hlY
      exact ⟨chen_wu_sifted_avoids (by dsimp [z]; positivity) (mem_filter.mp hq).2 hlprime hlY,
        by simpa only [hrep] using hpavoid l hlprime hlY⟩
  · simpa [Y,B] using hpMass
  · intro p hp
    simpa [Q, Y, z, chenWuSiftedCount] using hqMass (X-p) (chen_wu_outer_support hp).2.1

private theorem wu_length_scaled {x y k : ℕ} (hx : 1≤chenWuLength x) (hk : 1≤k)
    (hy : y≤k*x) : chenWuLength y ≤ 2*k*chenWuLength x := by
  have hkR : (1:ℝ)≤k := by exact_mod_cast hk
  have hxR : (1:ℝ)≤chenWuLength x := by exact_mod_cast hx
  have hxl := Nat.lt_floor_add_one ((x:ℝ)^(971/1000:ℝ))
  change (x:ℝ)^(971/1000:ℝ)<(chenWuLength x:ℝ)+1 at hxl
  have hkpow : (k:ℝ)^(971/1000:ℝ)≤k := by
    simpa using (Real.rpow_le_rpow_of_exponent_le hkR (by norm_num : (971/1000:ℝ)≤1))
  have hb : (chenWuLength y:ℝ) ≤ 2*(k:ℝ)*(chenWuLength x:ℝ) := calc
    _ ≤ (y:ℝ)^(971/1000:ℝ) := Nat.floor_le (by positivity)
    _ ≤ ((k:ℝ)*x)^(971/1000:ℝ) := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hy) (by norm_num)
    _ = (k:ℝ)^(971/1000:ℝ)*(x:ℝ)^(971/1000:ℝ) := Real.mul_rpow (by positivity) (by positivity)
    _ ≤ (k:ℝ)*(2*(chenWuLength x:ℝ)) := mul_le_mul hkpow (by linarith) (by positivity) (by positivity)
    _ = _ := by ring
  exact_mod_cast hb

/-- Consecutive moving windows give a uniform proportion at every larger length. -/
theorem chen_wu_positive_in_power_windows (hWu : chenWuShortIntervalInput) :
    ∃ a : ℝ, 0<a ∧ ∀ᶠ X : ℕ in atTop, ∀ H : ℕ, ⌊(X:ℝ)^(942841/1000000:ℝ)⌋₊≤H → H≤X →
    a*(H:ℝ) ≤ (((Icc X (X+H)).filter (fun n=>Nat.mod n 6=4 ∧ ∃p q : ℕ, chen p ∧ chen q ∧ p+q=n)).card:ℝ) := by
  classical
  obtain ⟨a,ha,he⟩ := wu_positive_at_endpoint hWu
  obtain ⟨T,hT⟩ := eventually_atTop.mp he
  refine ⟨a/32,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (max T 1), wu_length_atTop.eventually_ge_atTop 1,
    (wu_length_atTop.comp wu_length_atTop).eventually_ge_atTop 1] with X hXT hB hL
  intro H hmin hHX
  let L := chenWuLength (chenWuLength X)
  have hXL : L≤H := (chen_wu_iterated_endpoint X hL).1.trans hmin
  have hsX : 1≤X := (le_max_right T 1).trans hXT
  have hTX := (le_max_left T 1).trans hXT
  have hL1 : 1≤L := hL
  rw [←wuIndicator_sum]
  by_cases hn : H≤32*L
  · have hR : (H:ℝ)≤32*(L:ℝ) := by exact_mod_cast hn
    calc a/32*(H:ℝ) ≤ a*(L:ℝ) := by nlinarith [mul_nonneg (sub_nonneg.mpr hR) ha.le]
         _ ≤ ∑n ∈ Icc X (X+L), wuIndicator n := hT X hTX
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg
           (fun n hn => mem_Icc.mpr ⟨(mem_Icc.mp hn).1, by have := (mem_Icc.mp hn).2; omega⟩)
           (fun n _ _ => wuIndicator_nonneg n)
  · let len (t : ℕ) := 1+chenWuLength (chenWuLength (t+1))
    have hwidth (t : ℕ) (ht : t∈Icc X (X+H)) : 0<len t ∧ (len t:ℝ)≤(H:ℝ)/2 := by
      obtain ⟨_,htu⟩ := mem_Icc.mp ht
      have h6 := wu_length_scaled hB (by decide : 1≤3) (by omega : t+1≤3*X)
      have h12 := wu_length_scaled hL (by decide : 1≤6) (show chenWuLength (t+1)≤6*chenWuLength X by simpa using h6)
      change chenWuLength (chenWuLength (t+1)) ≤ 2*6*L at h12
      have hb : 2*len t≤H := by dsimp [len]; omega
      refine ⟨by dsimp [len]; omega,?_⟩
      have h : (2:ℝ)*(len t:ℝ)≤H := by exact_mod_cast hb
      linarith
    have hblock (t : ℕ) (ht : t∈Icc X (X+H)) (_ : t+len t≤X+H) :
        a/2*(len t:ℝ)≤∑n ∈ Ioc t (t+len t), wuIndicator n := by
      have htX := (mem_Icc.mp ht).1
      have hlt : X ≤ t+1 := by omega
      have hmono : 1 ≤ chenWuLength (chenWuLength (t+1)) := hL.trans (wu_length_mono (wu_length_mono hlt))
      have hr : (1:ℝ) ≤ chenWuLength (chenWuLength (t+1)) := by exact_mod_cast hmono
      have hi : Ioc t (t+len t)=Icc (t+1) (t+1+chenWuLength (chenWuLength (t+1))) := by
        ext n; simp only [mem_Ioc,mem_Icc,len]; omega
      rw [hi]
      calc a/2*(len t:ℝ) ≤ a*(chenWuLength (chenWuLength (t+1)):ℝ) := by
             dsimp [len]; push_cast; nlinarith [mul_nonneg (sub_nonneg.mpr hr) ha.le]
           _ ≤ _ := hT (t+1) (hTX.trans hlt)
    have hb := chen_greedy_window_mass wuIndicator wuIndicator_nonneg len (by omega : X≤X+H)
      (show 0≤a/2 by positivity) hwidth hblock
    push_cast at hb
    calc a/32*(H:ℝ) ≤ a/2*((X:ℝ)+H-X-(H:ℝ)/2) := by nlinarith [mul_nonneg ha.le (Nat.cast_nonneg (α:=ℝ) H)]
         _ ≤ _ := hb
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg
           (fun n hn => mem_Icc.mpr ⟨(mem_Ioc.mp hn).1.le,(mem_Ioc.mp hn).2⟩) (fun n _ _ => wuIndicator_nonneg n)

/-- Under Wu's published single-prime input, every window of length at least
`X^(0.971²)` contains a positive proportion of sums of two genuine Chen primes. -/
theorem chen_wu_power_window_exceptions (hWu : chenWuShortIntervalInput) :
    ∃ η : ℝ, 0<η ∧ ∀ᶠ X : ℕ in atTop, ∀ H : ℕ,
      (X:ℝ)^(942841/1000000:ℝ)≤H → H≤X →
      ((exceptions X H).card:ℝ)≤(1/6-η)*(H:ℝ) := by
  classical
  obtain ⟨a,ha,hpos⟩ := chen_wu_positive_in_power_windows hWu
  obtain ⟨t,ht⟩ := exists_nat_ge (2/a)
  refine ⟨a/2, by positivity, ?_⟩
  filter_upwards [hpos,(wu_length_atTop.comp wu_length_atTop).eventually_ge_atTop (max t 1)] with X hX hsize
  intro H hH hHX
  have hf : ⌊(X:ℝ)^(942841/1000000:ℝ)⌋₊ ≤ H := Nat.cast_le.mp ((Nat.floor_le (by positivity)).trans hH)
  have hE := hX H hf hHX
  have hHnat : t≤H := (le_max_left t 1).trans (hsize.trans ((chen_wu_iterated_endpoint X
    ((le_max_right t 1).trans hsize)).1.trans hf))
  have hHc : 2≤(H:ℝ)*a := (div_le_iff₀ ha).mp (ht.trans (by exact_mod_cast hHnat))
  let P (n:ℕ) := ∃p q : ℕ, chen p ∧ chen q ∧ p+q=n
  let E := (Icc X (X+H)).filter (fun n => Nat.mod n 6=4)
  have hsplit : (E.filter P).card + (exceptions X H).card = E.card := by
    simpa only [E,exceptions,P,filter_filter] using card_filter_add_card_filter_not (s:=E) P
  have hcard : E.card ≤ (range (H/6+1)).card := by
    apply card_le_card_of_injOn (fun n => (n-X)/6)
    · intro n hn
      obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp hn).1
      exact mem_range.mpr (by change (n-X)/6<H/6+1; omega)
    · intro i hi j hj hij
      obtain ⟨hi,hi4⟩ := mem_filter.mp hi
      obtain ⟨hj,hj4⟩ := mem_filter.mp hj
      change i%6=4 at hi4; change j%6=4 at hj4
      have hil := (mem_Icc.mp hi).1
      have hjl := (mem_Icc.mp hj).1
      change (i-X)/6=(j-X)/6 at hij
      omega
  rw [card_range] at hcard
  have hER : 6*(E.card:ℝ) ≤ (H:ℝ)+6 := by exact_mod_cast (by omega : 6*E.card≤H+6)
  have hposR : a*(H:ℝ)≤((E.filter P).card:ℝ) := by simpa only [E,P,filter_filter] using hE
  have hsplitR : ((E.filter P).card:ℝ)+(exceptions X H).card=E.card := by exact_mod_cast hsplit
  linarith only [hHc,hER,hposR,hsplitR]

end Conjectures.Goldbach.ChenWindow
