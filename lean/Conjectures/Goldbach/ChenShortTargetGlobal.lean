import Conjectures.Goldbach.ChenShortTargetUnbalanced

namespace Conjectures.Goldbach.ChenWindow
noncomputable section
open Finset Filter
open scoped Classical

open private chen_one_sided_maximal from Conjectures.Goldbach.ChenShortTargetUnbalanced

/-- The dyadic power-saving statement obtained by dropping the coprimality
restriction on the witnesses in the upstream ChenCoprimeShiftProducts theorem. -/
def ChenDyadicExceptionalPower (η : ℝ) : Prop :=
  ∃ C : ℝ,0<C ∧ ∀ᶠ X : ℕ in atTop,((exceptions X X).card:ℝ)≤C*(X:ℝ)^(1-η)

private theorem chen_exception_sub_cover {X y H : ℕ} (h₁ : X≤y) (h₂ : y+H≤4*X) :
    exceptions y H⊆exceptions X X∪exceptions (2*X) (2*X) := by
  intro n hn
  obtain ⟨hi,hbad⟩ := mem_filter.mp hn
  obtain ⟨hl,hu⟩ := mem_Icc.mp hi
  by_cases h : n≤2*X
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hbad⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hbad⟩)

private theorem chen_starts_from_cover (X : ℕ) (S : Finset ℕ) (hX : 0<X) (η C : ℝ)
    (hsub : ∀ y∈Icc X (2*X),∀ H≤X,exceptions y H⊆S)
    (hmass : (S.card:ℝ)≤C*(X:ℝ)^(1-η)) :
    ∃ D⊆Icc X (2*X),(D.card:ℝ)≤C*(X:ℝ)^(1-η/2) ∧
      ∀ y∈Icc X (2*X),y∉D → ∀ H≤X,((exceptions y H).card:ℝ)<((H+1:ℕ):ℝ)*(X:ℝ)^(-η/2) := by
  classical
  let a := (X:ℝ)^(-η/2)
  let D := (Icc X (2*X)).filter (fun y=>∃ H≤X,a*((H+1:ℕ):ℝ)≤((exceptions y H).card:ℝ))
  have hx : 0<(X:ℝ) := by exact_mod_cast hX
  have ha : 0<a := Real.rpow_pos_of_pos hx _
  have hm := chen_one_sided_maximal D S a ha.le (by
    intro y hy
    obtain ⟨hy,H,hH,hbad⟩ := mem_filter.mp hy
    refine ⟨y+H,by omega,?_⟩
    rw [show y+H+1-y=H+1 by omega]
    apply hbad.trans (Nat.cast_le.mpr (card_le_card ?_))
    intro n hn
    exact mem_inter.mpr ⟨(mem_filter.mp hn).1,hsub y hy H hH hn⟩)
  refine ⟨D,filter_subset _ _,?_,?_⟩
  · apply le_of_mul_le_mul_left (a:=a) _ ha
    calc _ ≤ C*(X:ℝ)^(1-η) := hm.trans hmass
         _ = _ := by dsimp only [a];rw [mul_left_comm,←Real.rpow_add hx];congr 2;ring
  · intro y hy hn H hH
    change _<_*a
    rw [mul_comm _ a]
    exact lt_of_not_ge (fun he=>hn (mem_filter.mpr ⟨hy,H,hH,he⟩))

/-- Under the single global estimate, every start has a power saving for near-full
windows. A common set of at most C X^(1-η/2) starts accounts for all possible
failures at all other positive lengths, including the square-root scale. -/
theorem chen_uniform_long_and_regular_short_of_dyadic (η : ℝ) (hη : 0<η) (hη' : η<1)
    (hglobal : ChenDyadicExceptionalPower η) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ X : ℕ in atTop,∃ D⊆Icc X (2*X),
      (D.card:ℝ)≤C*(X:ℝ)^(1-η/2) ∧ ∀ y∈Icc X (2*X),∀ H : ℕ,0<H → H≤y →
        (y∉D ∨ (X:ℝ)^(1-η/2)≤H) → ((exceptions y H).card:ℝ)≤(H:ℝ)^(1-η/4) := by
  classical
  obtain ⟨C,hC,h⟩ := hglobal
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  have hg := ((tendsto_rpow_atTop (show 0<η/4 by linarith)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (max 2 (4*C))
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [hg,eventually_ge_atTop (max 2 T)] with X hx hX
  let x : ℝ := X
  have hX' : 2≤X := (le_max_left ..).trans hX
  have hx₁ : 1≤x := by dsimp only [x];exact_mod_cast (show 1≤X by omega)
  have hx₀ : 0<x := zero_lt_one.trans_le hx₁
  change max 2 (4*C)≤x^(η/4) at hx
  have ht₁ := hT X (by omega)
  have ht₂ := hT (2*X) (by omega)
  let S := exceptions X X∪exceptions (2*X) (2*X)
  have hbound : (S.card:ℝ)≤(4*C)*x^(1-η) := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num : (0:ℝ)≤2) (Nat.cast_nonneg _)] at ht₂
    have hp : (2:ℝ)^(1-η)≤2 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (show 1-η≤1 by linarith)
    have hS : (S.card:ℝ)≤((exceptions X X).card:ℝ)+((exceptions (2*X) (2*X)).card:ℝ) := by
      exact_mod_cast card_union_le (exceptions X X) (exceptions (2*X) (2*X))
    have h₂ := ht₂.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hx₀.le (1-η))) hC.le)
    change ((exceptions X X).card:ℝ)≤C*x^(1-η) at ht₁
    nlinarith only [hS,ht₁,h₂,mul_nonneg hC.le (Real.rpow_nonneg hx₀.le (1-η))]
  obtain ⟨D,hD,hcard,hshort⟩ := chen_starts_from_cover X S (by omega) η (4*C) (by
    intro y hy H hH
    obtain ⟨hl,hu⟩ := mem_Icc.mp hy
    exact chen_exception_sub_cover hl (by omega)) hbound
  refine ⟨D,hD,hcard,?_⟩
  intro y hy H hH hHy hchoice
  have hyX := mem_Icc.mp hy
  have hH₀ : 0<(H:ℝ) := by exact_mod_cast hH
  have hδ : 0≤1-η/4 := by linarith
  have hlong (hl : x^(1-η/2)≤H) : ((exceptions y H).card:ℝ)≤(H:ℝ)^(1-η/4) := by
    have hs := (Nat.cast_le (α:=ℝ).mpr (card_le_card (chen_exception_sub_cover hyX.1 (show y+H≤4*X by omega)))).trans hbound
    apply hs.trans
    calc (4*C)*x^(1-η) ≤ x^(η/4)*x^(1-η) :=
           mul_le_mul_of_nonneg_right ((le_max_right ..).trans hx) (Real.rpow_nonneg hx₀.le _)
         _ = x^(1-3*η/4) := by rw [←Real.rpow_add hx₀];congr 1;ring
         _ ≤ x^((1-η/2)*(1-η/4)) := Real.rpow_le_rpow_of_exponent_le hx₁ (by nlinarith only [sq_nonneg η])
         _ = (x^(1-η/2))^(1-η/4) := Real.rpow_mul hx₀.le _ _
         _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hx₀.le _) hl hδ
  rcases hchoice with hreg|hl
  · by_cases hh : H≤X
    · have hs := (hshort y hy hreg H hh).le
      have h2 : (2:ℝ)≤x^(η/4) := (le_max_left ..).trans hx
      have hc : ((H+1:ℕ):ℝ)≤2*(H:ℝ) := by exact_mod_cast (show H+1≤2*H by omega)
      have hd : x^(-η/4)≤(H:ℝ)^(-η/4) :=
        Real.rpow_le_rpow_of_nonpos hH₀ (Nat.cast_le.mpr hh) (by linarith)
      apply hs.trans
      calc ((H+1:ℕ):ℝ)*x^(-η/2) ≤ (2*(H:ℝ))*x^(-η/2) :=
             mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hx₀.le _)
           _ ≤ ((H:ℝ)*x^(η/4))*x^(-η/2) := by
             rw [mul_comm 2 (H:ℝ)]
             exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hH₀.le) (Real.rpow_nonneg hx₀.le _)
           _ = (H:ℝ)*x^(-η/4) := by rw [mul_assoc,←Real.rpow_add hx₀];congr 2;ring
           _ ≤ (H:ℝ)*(H:ℝ)^(-η/4) := mul_le_mul_of_nonneg_left hd hH₀.le
           _ = _ := by conv_lhs => lhs;rw [←Real.rpow_one (H:ℝ)]
                       rw [←Real.rpow_add hH₀];congr 1;ring
    · apply hlong
      apply le_trans _ (Nat.cast_le.mpr (le_of_lt (lt_of_not_ge hh)))
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx₁ (show 1-η/2≤1 by linarith)
  · exact hlong hl

/-- Match the public theorem literally, then forget coprimality of the shifts. -/
theorem chen_dyadic_of_coprime_shifts (η C : ℝ) (hC : 0<C) (T : ℕ)
    (h : ∀ X≥T,(((Icc X (2*X)).filter (fun n : ℕ => Nat.mod n 6=4 ∧ ¬∃ p q : ℕ,
        chen p ∧ chen q ∧ p+q=n ∧ (p+2).Coprime (q+2))).card:ℝ)≤C*(X:ℝ)^(1-η)) :
    ChenDyadicExceptionalPower η := by
  classical
  refine ⟨C,hC,eventually_atTop.mpr ⟨T,?_⟩⟩
  intro X hX
  apply le_trans _ (h X hX)
  apply Nat.cast_le.mpr (card_le_card ?_)
  intro n hn
  obtain ⟨hi,hr,hbad⟩ := mem_filter.mp hn
  obtain ⟨hl,hu⟩ := mem_Icc.mp hi
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,by omega⟩,hr,?_⟩
  rintro ⟨p,q,hp,hq,he,_⟩
  exact hbad ⟨p,q,hp,hq,he⟩

end
end Conjectures.Goldbach.ChenWindow
