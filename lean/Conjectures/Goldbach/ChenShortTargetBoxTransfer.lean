import Conjectures.Goldbach.ChenCoprimeShiftProducts
import Batteries.Tactic.OpenPrivate

open private weakBox roughWeight roughCutoff threshold_eventually roughChenPairs
  coprime_pair_of_dyadic_count properPowers roughWeight_le weightedThreshold compare_box_scales
  from Conjectures.Goldbach.ChenCoprimeShiftProducts

namespace Conjectures.Goldbach.ChenBoxTransfer
open Finset Filter
open scoped Classical

/-- Local counting hypothesis on the published dyadic Chen boxes. -/
def WeakBoxWindowBound (δ C : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop,∀ s B : ℕ,N≤B^2 → B≤2*N →
    (((weakBox N)∩Icc s (s+B)).card:ℝ)≤C*(B:ℝ)*(N:ℝ)^(-δ)

noncomputable def coprimeExceptions (X H : ℕ) : Finset ℕ :=
  (Icc X (X+H)).filter fun n=>n%6=4 ∧ ¬∃p q : ℕ,
    (p.Prime ∧ (p+2).primeFactorsList.length≤2) ∧ (q.Prime ∧ (q+2).primeFactorsList.length≤2) ∧
      p+q=n ∧ (p+2).Coprime (q+2)

private theorem exception_weight_small : ∀ᶠ X : ℕ in atTop,∀ H n : ℕ,H≤X → n∈coprimeExceptions X H →
    roughWeight n (roughCutoff X)≤(2*(X:ℝ)+5)^(21/22:ℝ) := by
  obtain ⟨K,hK,hp⟩ := Conjectures.TwinPrimes.PowerCount
  filter_upwards [threshold_eventually K hK,eventually_ge_atTop (2:ℕ)] with X hbound hX
  intro H n hH hn
  obtain ⟨hnI,_,hno⟩ := mem_filter.mp hn
  have hi := (mem_Icc.mp hnI).2
  have hnX : n≤2*X := by omega
  have hm : ((roughChenPairs n (roughCutoff X)).card:ℝ)≤10*(2*(X:ℝ)+5)^(10/11:ℝ) :=
    le_of_not_gt (fun h=>hno (coprime_pair_of_dyadic_count hnX h))
  have hpp := hp (2*X) (by omega)
  change ((properPowers (2*X)).card:ℝ)≤_ at hpp
  push_cast at hpp
  apply (roughWeight_le hnX _).trans
  apply le_trans _ hbound
  unfold weightedThreshold
  exact mul_le_mul_of_nonneg_left (by linarith only [hm,hpp]) (sq_nonneg _)

/-- The shortest target windows fit in a single box centered at three fourths of X. -/
theorem single_box_inclusion : ∀ᶠ X : ℕ in atTop,∀ H : ℕ,H≤X/8 →
    coprimeExceptions X H⊆weakBox (3*(X/4))∩Icc X (X+H) := by
  obtain ⟨S,hS⟩ := eventually_atTop.mp compare_box_scales
  filter_upwards [exception_weight_small,eventually_ge_atTop (16*(S+10))] with X he hx
  intro H hh n hn
  obtain ⟨hi,h6,_⟩ := mem_filter.mp hn
  obtain ⟨hl,hu⟩ := mem_Icc.mp hi
  refine mem_inter.mpr ⟨mem_filter.mpr ⟨?_,h6,?_⟩,hi⟩
  · change n∈Icc ((5*(3*(X/4))+3)/4) (7*(3*(X/4))/4)
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · exact hS _ (by omega) X n (by omega) (he H n (by omega) hn)

/-- Three proportional boxes retain the original target interval with a common enlargement
of at most a factor of two, including when H is the least permitted integer. -/
theorem coprime_window_of_weak_boxes {δ C : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hC : 0≤C)
    (hbox : WeakBoxWindowBound δ C) : ∀ᶠ X : ℕ in atTop,∀ H : ℕ,X≤H^2 → H≤X →
      ((coprimeExceptions X H).card:ℝ)≤12*C*(H:ℝ)*(X:ℝ)^(-δ) := by
  classical
  obtain ⟨T,hT⟩ := eventually_atTop.mp hbox
  obtain ⟨S,hS⟩ := eventually_atTop.mp compare_box_scales
  filter_upwards [exception_weight_small,eventually_ge_atTop (16*(T+S+10))] with X hsmall hX
  intro H hXH hHX
  let u := X/16
  let B := min (2*H) X
  let J := Icc X (X+B)
  let V (N : ℕ) := weakBox N∩J
  have hu : T+S+10≤u := by dsimp [u];omega
  have hr : 16*u≤X ∧ X<16*u+16 := by dsimp [u];omega
  have hBX : B≤X := min_le_right ..
  have hHB : H≤B := le_min (by omega) hHX
  have hB₂ : B≤2*H := min_le_left ..
  have hsq : 2*X≤B^2 := by
    by_cases h : 2*H≤X
    · rw [show B=2*H from min_eq_left h]
      nlinarith only [hXH]
    · rw [show B=X from min_eq_right (le_of_not_ge h)]
      nlinarith only [Nat.mul_le_mul_right X (show 2≤X by omega)]
  have hsub : coprimeExceptions X H⊆(V (12*u)∪V (16*u))∪V (20*u) := by
    intro n hn
    obtain ⟨hnI,h6,_⟩ := mem_filter.mp hn
    obtain ⟨hl,hh⟩ := mem_Icc.mp hnI
    have hup : n≤2*X := by omega
    have hJ : n∈J := mem_Icc.mpr ⟨hl,by omega⟩
    have cover (N : ℕ) (hN : S≤N) (hcomp : 2*X+5≤5*N) (hlo : 5*N≤4*n) (hhi : 4*n≤7*N) : n∈V N := by
      refine mem_inter.mpr ⟨mem_filter.mpr ⟨?_,h6,hS N hN X n hcomp (hsmall H n hHX hn)⟩,hJ⟩
      change n∈Icc ((5*N+3)/4) (7*N/4)
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    simp only [mem_union]
    by_cases h : n≤21*u
    · exact Or.inl (Or.inl (cover _ (by omega) (by omega) (by omega) (by omega)))
    by_cases h' : n≤28*u
    · exact Or.inl (Or.inr (cover _ (by omega) (by omega) (by omega) (by omega)))
    · exact Or.inr (cover _ (by omega) (by omega) (by omega) (by omega))
  have hrX : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
  have bound (N : ℕ) (ht : T≤N) (hNL : X≤2*N) (hNU : N≤2*X) :
      ((V N).card:ℝ)≤4*C*(H:ℝ)*(X:ℝ)^(-δ) := by
    have hN : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    have hpow : (X:ℝ)^δ≤2*(N:ℝ)^δ := calc
      _≤(2*(N:ℝ))^δ := Real.rpow_le_rpow hrX.le (by exact_mod_cast hNL) hδ.le
      _=(2:ℝ)^δ*(N:ℝ)^δ := Real.mul_rpow (by norm_num) hN.le
      _≤2*(N:ℝ)^δ := mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hδ'.le).trans_eq (Real.rpow_one _)) (Real.rpow_nonneg hN.le _)
    have hscale : (N:ℝ)^(-δ)≤2*(X:ℝ)^(-δ) := by
      rw [Real.rpow_neg hN.le,Real.rpow_neg hrX.le,←div_eq_mul_inv,inv_eq_one_div]
      exact (div_le_div_iff₀ (Real.rpow_pos_of_pos hN _) (Real.rpow_pos_of_pos hrX _)).mpr (by simpa only [one_mul] using hpow)
    have he := hT N ht X B (hNU.trans hsq) (hBX.trans hNL)
    change ((V N).card:ℝ)≤C*(B:ℝ)*(N:ℝ)^(-δ) at he
    have hb : (B:ℝ)≤2*(H:ℝ) := by exact_mod_cast hB₂
    exact he.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hb hC) hscale (Real.rpow_nonneg hN.le _) (by positivity)).trans_eq (by ring))
  have hsize := (card_le_card hsub).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  have hreal : ((coprimeExceptions X H).card:ℝ)≤((V (12*u)).card:ℝ)+((V (16*u)).card:ℝ)+((V (20*u)).card:ℝ) := by exact_mod_cast hsize
  linarith only [hreal,bound (12*u) (by omega) (by omega) (by omega),bound (16*u) (by omega) (by omega) (by omega),
    bound (20*u) (by omega) (by omega) (by omega)]

theorem frozen_short_target_of_weak_boxes {δ C : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hC : 0≤C)
    (hbox : WeakBoxWindowBound δ C) :
    let ch := fun p : ℕ=>p.Prime ∧ (p+2).primeFactorsList.length≤2
    ∃ ε : ℝ,0<ε ∧ ε<1 ∧ ∃T : ℕ,∀ X≥T,∀ H : ℕ,X≤H^2 → H≤X →
      (((Icc X (X+H)).filter (fun n=>n%6=4 ∧ ¬∃p q : ℕ,ch p ∧ ch q ∧ p+q=n)).card:ℝ)≤(H:ℝ)^(1-ε) := by
  classical
  intro ch
  obtain ⟨T,hT⟩ := eventually_atTop.mp (coprime_window_of_weak_boxes hδ hδ' hC hbox)
  obtain ⟨K,hK⟩ := eventually_atTop.mp (((tendsto_rpow_atTop (half_pos hδ)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (12*C))
  refine ⟨δ/2,half_pos hδ,by linarith,max T ((K+1)^2+1),?_⟩
  intro X hx H hsq hHX
  have hK' : K+1≤H := by
    by_contra! hn
    have hh := Nat.pow_lt_pow_left hn (by decide : 2≠0)
    omega
  have hr : (0:ℝ)<H := by exact_mod_cast (show 0<H by omega)
  have hsub : ((Icc X (X+H)).filter fun n=>n%6=4 ∧ ¬∃p q : ℕ,ch p ∧ ch q ∧ p+q=n)⊆coprimeExceptions X H := by
    intro n hn
    obtain ⟨hi,h6,hh⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hi,h6,fun ⟨p,q,hp,hq,hs,_⟩=>hh ⟨p,q,hp,hq,hs⟩⟩
  have he := (Nat.cast_le (α:=ℝ)).mpr (card_le_card hsub)
  have hmain := he.trans (hT X ((le_max_left ..).trans hx) H hsq hHX)
  have hc := hK H ((Nat.le_succ _).trans hK')
  change 12*C≤(H:ℝ)^(δ/2) at hc
  have hpow : (X:ℝ)^(-δ)≤(H:ℝ)^(-δ) := Real.rpow_le_rpow_of_nonpos hr (by exact_mod_cast hHX) (neg_nonpos.mpr hδ.le)
  apply hmain.trans
  calc _≤((H:ℝ)^(δ/2)*(H:ℝ))*(H:ℝ)^(-δ) := mul_le_mul (mul_le_mul_of_nonneg_right hc hr.le) hpow
         (Real.rpow_nonneg (Nat.cast_nonneg _) _) (mul_nonneg (Real.rpow_nonneg hr.le _) hr.le)
       _=(H:ℝ)^(1-δ/2) := by
         conv_lhs => enter [1,2]; rw [←Real.rpow_one (H:ℝ)]
         rw [←Real.rpow_add hr,←Real.rpow_add hr];congr 1;ring

end Conjectures.Goldbach.ChenBoxTransfer
