import Conjectures.Goldbach.ChenShortTargetMiddle
import Batteries.Tactic.OpenPrivate

/- Local forms of equation (8.1) and the final weak-box estimate of
ChenCoprimeShiftProducts. The two local comparison hypotheses remain open. -/
namespace ChenMainSieve.DensityEstimates
open Filter Finset
open private auxiliaryMainMean boxConv boxConv_comm boxConv_on_overlap boxTargets boxWeight_nonneg choose_sieve_parameters cramer cramer_bounds finite_main_heights finite_main_margin frozenPairTest frozen_gap_tests inWindow lowerMainMean midPrimes midScale middle_normalization mixedPair modelArgument modelLevel modelNorm model_level_bounds model_lower_on_box norm_positive normalizedChen normalized_convolution normalizer_nonneg pairModel paperSeries paperSeries_floor preArgument rawPair rawSurrogate roughPair rough_auxiliary_error scale_polynomial signalGapPair signed_model_budget singularConstant singularConstant_pos small_power_eventually stopLoss switchedMainMean transferBudget weakBox from Conjectures.Goldbach.ChenCoprimeShiftProducts

/-- The local lower comparison between the raw sieve and the Chen weight. -/
def ChenShortMainComparisonFor (profile : ℕ → ℝ → (ℕ → ℝ) → Prop) (saving : ℝ → ℝ) : Prop :=
∀ {a : ℝ}, 0 < a → a ≤ 1/40200 →
    ∀ᶠ N : ℕ in atTop,∀ h : ℕ → ℝ, profile N a h →
    let P := modelLevel (a^4) N+1
    (∀ n,inWindow N n → 0 ≤ h n ∧ |h n| ≤ max |normalizedChen N n| |cramer P n*cramer P (n+2)|) →
    ∀ start W : ℕ, (N:ℝ)^(1/2:ℝ)≤W → W≤2*N →
      ∃ E : Finset ℕ,(E.card:ℝ) ≤ (W:ℝ)*(N:ℝ)^(-(saving a)) ∧
      ∀ m∈Icc start (start+W), m∈boxTargets N →Nat.mod m 6=4 → m∉E →
      boxConv N (rawSurrogate N a) h m ≤ boxConv N (normalizedChen N) h m+
        6*(N:ℝ)^(-(a^4)/32000)*m*(paperSeries m+1)

/-- Local Cramér approximation for the prime and switched model tests. -/
def ChenShortCramerComparisonFor (profile : ℕ → ℝ → (ℕ → ℝ) → Prop) (saving : ℝ → ℝ) : Prop :=
∃ A C : ℝ,0 < A ∧ 0 < C ∧ ∀ a : ℝ,0 < a → a ≤ A → ∀ᶠ N : ℕ in atTop,∀ tri pre : Bool, (tri=false ∨ pre=true) → ∀ h : ℕ → ℝ, profile N a h →
    (∀ n,inWindow N n → |h n| ≤ max |normalizedChen N n| |pairModel N a n|) →
    ∀ start W : ℕ, (N:ℝ)^(1/2:ℝ)≤W → W≤2*N →
      ∃ E : Finset ℕ,(E.card:ℝ) ≤ (W:ℝ)*(N:ℝ)^(-(saving a)) ∧
      ∀ m∈Icc start (start+W), m∈boxTargets N →Nat.mod m 6=4 → m∉E →
      |boxConv N (rawPair N a tri pre) h m-boxConv N (roughPair N a tri pre) h m| ≤
        C*(1/a)^8*Real.exp (-1/(2*a))*(m:ℝ)*(paperSeries m+1)+(N:ℝ)^(3/4:ℝ)

abbrev ChenShortMainComparison := ChenShortMainComparisonFor (fun N a h=>h=normalizedChen N ∨ h=pairModel N a)
abbrev ChenShortCramerComparison := ChenShortCramerComparisonFor (fun N a h=>h=normalizedChen N ∨ h=pairModel N a)

set_option maxHeartbeats 1100000 in
theorem chen_short_equation_eight_one_for (profile : ℕ → ℝ → (ℕ → ℝ) → Prop) (upper : ℝ) (hupper : 0<upper) (saving : ℝ → ℝ)
    (hmainLocal : ChenShortMainComparisonFor profile saving) (hcramerLocal : ChenShortCramerComparisonFor profile saving) {η : ℝ} (hη : 0 < η) :
    ∃ k : ℕ,let a := 1/(k:ℝ)^2
      let ε := (1/2:ℝ)^k
      0 < a ∧ a ≤ 1/40200 ∧ a≤upper ∧ 0 < ε ∧ ε ≤ η ∧ ∀ᶠ N : ℕ in atTop,∀ h : ℕ → ℝ,profile N a h → frozenPairTest N a h →
      ∀ start W : ℕ, (N:ℝ)^(1/2:ℝ)≤W → W≤2*N →
      ∃ E : Finset ℕ,(E.card:ℝ) ≤ 148*(W:ℝ)*(N:ℝ)^(-min (saving a) (97*a^4/100)) ∧
      ∀ m∈Icc start (start+W), m∈boxTargets N →Nat.mod m 6=4 → m∉E →
        (1/1000)*boxConv N (pairModel N a) h m-ε*m*(paperSeries m+1) ≤ boxConv N (normalizedChen N) h m := by
  classical
  obtain ⟨A,C₁,hA,hC₁,hprime⟩ := hcramerLocal
  obtain ⟨C₂,J₂,hC₂,hmix⟩ := chen_mixed_pair_short_comparison
  obtain ⟨C₃,J₃,hC₃,hgap⟩ := frozen_gap_tests
  obtain ⟨L,hL,hmargin⟩ := finite_main_margin
  let C := C₁+C₂+2*C₃+8
  let J := max 8 (max J₂ J₃)
  obtain ⟨k,ha,ha₁,haC,hε,hε₁,hεη,hk,hRel,hExp,hStop⟩ := choose_sieve_parameters
    (lt_min (lt_min hA hL) hupper) (show 0 < C by dsimp only [C]; linarith) hη J
  let a := 1/(k:ℝ)^2
  let ε := (1/2:ℝ)^k
  let x := 1/a
  let d := transferBudget a ε
  let b := a^4
  have hx : 1 ≤ x := (one_le_div ha).mpr (by linarith)
  have hx₀ := zero_lt_one.trans_le hx
  have hγ : 0 < b := pow_pos ha 4
  have hγ₁ : b ≤ 1 := pow_le_one₀ ha.le (by linarith)
  have hd : 0 < d := div_pos hε (mul_pos (by norm_num) (pow_pos hx₀ 12))
  have hrel : d ≤ 1 := by
    dsimp only [d,transferBudget]
    apply (div_le_one (by positivity)).mpr; nlinarith only [hε₁,one_le_pow₀ (n:=12) hx]
  have hA' : a ≤ A := ha₁.trans ((min_le_left ..).trans (min_le_left ..))
  have hL' : a ≤ L := ha₁.trans ((min_le_left ..).trans (min_le_right ..))
  have hax : a^4 ≤ a := by simpa only [pow_one] using pow_le_pow_of_le_one ha.le (by linarith : a ≤ 1) (by decide : 1 ≤ 4)
  have hP₀ (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ C) (j : ℕ) (hj : j ≤ J) {f : ℝ} (hf : 0 ≤ f)
      (H : C*x^J*f ≤ d/2) : c*x^j*f ≤ d/2 := (mul_le_mul_of_nonneg_right
    (mul_le_mul hc' (pow_le_pow_right₀ hx hj) (pow_nonneg hx₀.le _) (hc.trans hc')) hf).trans H
  have hCram := hP₀ C₁ hC₁.le (by dsimp only [C]; linarith) 8 (le_max_left ..) (Real.exp_pos _).le hExp
  have hSt : 0 ≤ stopLoss a := (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 101/100) _).le
  have hMixed := hP₀ C₂ hC₂.le (by dsimp only [C]; linarith) J₂ ((le_max_left ..).trans (le_max_right ..)) hSt hStop
  have hGap := hP₀ (2*C₃) (by positivity) (by dsimp only [C]; linarith) J₃ ((le_max_right ..).trans (le_max_right ..)) hSt hStop
  have hnat := tendsto_natCast_atTop_atTop (R:=ℝ)
  refine ⟨k,ha,haC,ha₁.trans (min_le_right ..),hε,hεη,?_⟩
  filter_upwards [hmainLocal ha haC,hprime a ha hA',hmix a ha haC,hgap a ha haC 1,
    hmargin a ha hL',finite_main_heights ha haC,scale_polynomial hγ ha hax,
    ((tendsto_rpow_atTop (show 0 < b/32000 by positivity)).comp hnat).eventually_ge_atTop (2/d),
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp hnat).eventually_ge_atTop (2/d),
    (model_level_bounds hγ).1.eventually_ge_atTop 3,eventually_ge_atTop (8:ℕ)]
    with N hraw hprime hmix hgap hmass hheight hscale hsmall hquarter hY hN
  intro h hprofile hh start W hroot hWN
  let Y := modelLevel b N
  let Z := modelLevel a N
  let M := midScale (midPrimes Y Z)
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hpN := zero_lt_one.trans_le hn
  have hYZ : Y ≤ Z := Nat.sub_le_sub_right (Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hn hax)) _
  have hM : 0 ≤ M := by rw [show M=modelNorm Z/modelNorm Y from middle_normalization hYZ]; exact div_nonneg (norm_positive _).le (norm_positive _).le
  change M≤2*a/a^4 at hscale
  have hM' : M ≤ 2*x^3 := hscale.trans_eq (by dsimp only [x]; field_simp [ha.ne'])
  have he : M^3/(2:ℝ)^(2*k) ≤ d := (div_le_div_of_nonneg_right (pow_le_pow_left₀ hM hM' 3) (by positivity)).trans
    (by dsimp only [x]; simpa only [mul_pow,←pow_mul,show (3:ℕ)*3=9 by decide,show (2:ℝ)^3=8 by norm_num] using hRel)
  have hF (n : ℕ) (hn : inWindow N n) := (hh n hn).2
  have htest (n : ℕ) (hn : inWindow N n) : |h n| ≤ max |normalizedChen N n| |1*cramer (Y+1) n*cramer (Y+1) (n+2)| := by
    simpa only [one_mul,Y,b,pairModel] using hF n hn
  obtain ⟨E₀,hE₀,hg₀⟩ := hraw h hprofile (fun n hn => by simpa only [pairModel,Y,b] using hh n hn) start W hroot hWN
  obtain ⟨E₁,hE₁,hg₁⟩ := hprime false true (Or.inl rfl) h hprofile hF start W hroot hWN
  obtain ⟨E₂,hE₂,hg₂⟩ := hprime true true (Or.inr rfl) h hprofile hF start W hroot hWN
  obtain ⟨E₃,hE₃,hg₃⟩ := hprime false false (Or.inl rfl) h hprofile hF start W hroot hWN
  obtain ⟨E₄,_, hE₄,hg₄⟩ := hmix k hk false h (fun n hn => hh n hn) (he.trans hrel) start W hroot hWN
  obtain ⟨E₅,_, hE₅,hg₅⟩ := hmix k hk true h (fun n hn => hh n hn) (he.trans hrel) start W hroot hWN
  let E := E₀∪E₁∪E₂∪E₃∪E₄∪E₅
  have hcard (S T : Finset ℕ) : ((S∪T).card:ℝ) ≤ (S.card:ℝ)+T.card := by exact_mod_cast card_union_le S T
  let z := min (saving a) (97*a^4/100)
  have h₀ : (W:ℝ)*(N:ℝ)^(-(saving a)) ≤ (W:ℝ)*(N:ℝ)^(-z) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg (min_le_left ..))) (Nat.cast_nonneg _)
  have h₄ : (N:ℝ)^(-97*a^4/100) ≤ (N:ℝ)^(-z) := by
    apply Real.rpow_le_rpow_of_exponent_le hn
    rw [show -97*a^4/100 = -(97*a^4/100) by ring]
    exact neg_le_neg (min_le_right ..)
  have h₅ := mul_le_mul_of_nonneg_left h₄ (show 0≤72*(W:ℝ) by positivity)
  refine ⟨E,?_,?_⟩
  · change (E.card:ℝ) ≤ 148*(W:ℝ)*(N:ℝ)^(-z)
    dsimp only [E]
    linarith only [hcard (E₀∪E₁∪E₂∪E₃∪E₄) E₅,hcard (E₀∪E₁∪E₂∪E₃) E₄,hcard (E₀∪E₁∪E₂) E₃,
      hcard (E₀∪E₁) E₂,hcard E₀ E₁,hE₀.trans h₀,hE₁.trans h₀,hE₂.trans h₀,hE₃.trans h₀,hE₄.trans h₅,hE₅.trans h₅]
  intro m hwin hm h₆ hout
  have hout' : m∉E₀ ∧ m∉E₁ ∧ m∉E₂ ∧ m∉E₃ ∧ m∉E₄ ∧ m∉E₅ := by simpa [E,not_or,and_assoc] using hout
  obtain ⟨e₀,e₁,e₂,e₃,e₄,e₅⟩ := hout'
  let V := fun f : ℕ → ℝ => boxConv N f h m
  let G := V (pairModel N a)
  let S := (m:ℝ)*(paperSeries m+1)
  have hmN : N ≤ m ∧ m ≤ 2*N := by obtain ⟨l,u⟩ := mem_Icc.mp hm; change (5*N+3)/4 ≤ m at l; change m ≤ 7*N/4 at u; omega
  have hser : 1 ≤ paperSeries m+1 := by linarith only [singularConstant_pos.le.trans (paperSeries_floor h₆)]
  have hNS : (N:ℝ) ≤ S := (by exact_mod_cast hmN.1 : (N:ℝ) ≤ m).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hser)
  have hnS : (N:ℝ)*(paperSeries m+1) ≤ S := mul_le_mul_of_nonneg_right (by exact_mod_cast hmN.1) (zero_le_one.trans hser)
  have hS := hpN.le.trans hNS
  have hG : 0 ≤ G := by
    dsimp only [G,V]; rw [boxConv_on_overlap]; apply sum_nonneg; intro n hn
    obtain ⟨hl,hu⟩ := mem_Icc.mp hn; change max (N/2+1) (m-N) ≤ n at hl; change n ≤ min N (m-(N/2+1)) at hu
    exact mul_nonneg (mul_nonneg (cramer_bounds _ _).1 (cramer_bounds _ _).1) (hh _ (by dsimp [inWindow]; omega)).1
  have hfreq : (N:ℝ)^(-(a^4)/32000) ≤ d := by
    rw [show -(a^4)/32000= -(b/32000) by dsimp only [b]; ring,Real.rpow_neg hpN.le,inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hpN _)]
    change 2/d ≤ (N:ℝ)^(b/32000) at hsmall; nlinarith only [(div_le_iff₀ hd).mp hsmall]
  have hmidf := (Real.rpow_le_rpow_of_exponent_le hn (by dsimp only [b] at hγ; linarith only [hγ] : -(a^4)/100 ≤ -(a^4)/32000)).trans hfreq
  have hq : (N:ℝ)^(3/4:ℝ) ≤ (d/2)*S := by
    change 2/d ≤ (N:ℝ)^(1/4:ℝ) at hquarter
    have hh := mul_le_mul_of_nonneg_left ((div_le_iff₀ hd).mp hquarter) (Real.rpow_nonneg hpN.le (3/4:ℝ))
    have he : (N:ℝ)^(3/4:ℝ)*(N:ℝ)^(1/4:ℝ)=N := by rw [←Real.rpow_add hpN]; norm_num
    rw [←mul_assoc,he] at hh; nlinarith only [hh,mul_le_mul_of_nonneg_left hNS hd.le]
  have hstop' {c : ℝ} {j : ℕ} (hc₀ : 0 ≤ c) (hc : c*x^j*stopLoss a ≤ d/2) :
      c*x^j*stopLoss a*(N:ℝ)*(paperSeries m+1)+(N:ℝ)^(3/4:ℝ) ≤ d*S := by
    have hp := mul_nonneg (mul_nonneg hc₀ (pow_nonneg hx₀.le j)) hSt
    nlinarith only [hq,mul_le_mul_of_nonneg_right hc hS,mul_le_mul_of_nonneg_left hnS hp]
  have hcr : C₁*x^8*Real.exp (-1/(2*a))*(m:ℝ)*(paperSeries m+1)+(N:ℝ)^(3/4:ℝ) ≤ d*S := by
    dsimp only [S] at *; nlinarith only [hq,mul_le_mul_of_nonneg_right hCram hS]
  have h_m := hg₀ m hwin hm h₆ e₀
  have hmain' : V (rawSurrogate N a) ≤ V (normalizedChen N)+6*d*S := by
    dsimp only [V,S]; exact h_m.trans (by nlinarith only [mul_le_mul_of_nonneg_right hfreq hS])
  have hcmp (sw : Bool) (hc : |V (mixedPair N a sw)-G| ≤ M^3/(2:ℝ)^(2*k)*G+
      (M+4)*(C₂*x^J₂*stopLoss a*(N:ℝ)*(paperSeries m+1)+(N:ℝ)^(3/4:ℝ))+M*((N:ℝ)^(-(a^4)/100)*m*(paperSeries m+1))) :
      |V (mixedPair N a sw)-G| ≤ d*G+(2*M+4)*d*S := by
    apply hc.trans; nlinarith only [mul_le_mul_of_nonneg_right he hG,
      mul_le_mul_of_nonneg_left (hstop' hC₂.le hMixed) (by linarith only [hM] : 0 ≤ M+4),
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmidf hS) hM]
  have hm₁ := hcmp false (hg₄ m hwin hm h₆ e₄); have hm₂ := hcmp true (hg₅ m hwin hm h₆ e₅)
  have hraw₁ := (hg₁ m hwin hm h₆ e₁).trans hcr
  have hraw₂ := (hg₂ m hwin hm h₆ e₂).trans hcr
  have hraw₃ := (hg₃ m hwin hm h₆ e₃).trans hcr
  have hr₁ : roughPair N a false true=mixedPair N a false := rfl
  have hr₂ : roughPair N a true true=mixedPair N a true := by funext n; dsimp [roughPair,mixedPair,modelArgument,preArgument]; ring
  have hpos : |V (rawPair N a false true)-G| ≤ d*G+(2*M+5)*d*S :=
    (abs_sub_le _ (V (mixedPair N a false)) _).trans (by rw [hr₁] at hraw₁; linarith only [hraw₁,hm₁])
  have hneg : |V (rawPair N a true true)-G| ≤ d*G+(2*M+5)*d*S :=
    (abs_sub_le _ (V (mixedPair N a true)) _).trans (by rw [hr₂] at hraw₂; linarith only [hraw₂,hm₂])
  have hgap' (t : Bool) : boxConv N (signalGapPair N a 1 t true) (fun n => |h n|) m ≤ d*S := by
    have h := hgap m h₆ hmN.2 1 (Or.inl rfl) t true h htest
    norm_num only [abs_one,one_add_one_eq_two] at h
    apply h.trans; have hh' := hstop' (show 0 ≤ 2*C₃ by positivity) hGap; linarith only [hh']
  have haux := rough_auxiliary_error hY hYZ h m
  have haux' : |V (rawPair N a false false)-V (rawPair N a false true)| ≤ d*G+(2*M+5)*d*S := by
    have h₁ := abs_sub_le (V (rawPair N a false false)) (V (roughPair N a false false)) (V (rawPair N a false true))
    have h₂ := abs_sub_le (V (roughPair N a false false)) (V (roughPair N a false true)) (V (rawPair N a false true))
    have h₃ := mul_le_mul_of_nonneg_left (add_le_add (hgap' false) (hgap' true)) hM
    rw [abs_sub_comm (V (roughPair N a false true))] at h₂
    nlinarith only [h₁,h₂,hraw₃,hraw₁,haux,h₃,mul_nonneg hd.le hG,mul_nonneg hd.le hS]
  have hlin : V (rawSurrogate N a)=lowerMainMean N a*V (rawPair N a false true)-
      switchedMainMean N a*V (rawPair N a true true)+auxiliaryMainMean N a*(V (rawPair N a false false)-V (rawPair N a false true)) := by
    dsimp only [V]; simp only [boxConv_on_overlap,mul_sum,←sum_sub_distrib,←sum_add_distrib]
    apply sum_congr rfl; intro n _; simp [rawSurrogate,rawPair,preArgument]; ring
  have h := signed_model_budget hx hε hε₁ (show d=ε/(100000*x^12) from rfl) hG hS hM hM' hmass
    hheight.1 hheight.2.1 hheight.2.2 hmain' hlin hpos hneg haux'
  dsimp only [S] at h; linarith only [h]

theorem chen_short_equation_eight_one (saving : ℝ → ℝ)
    (hmainLocal : ChenShortMainComparison saving) (hcramerLocal : ChenShortCramerComparison saving) {η : ℝ} (hη : 0 < η) :
    ∃ k : ℕ,let a := 1/(k:ℝ)^2
      let ε := (1/2:ℝ)^k
      0 < a ∧ a ≤ 1/40200 ∧ 0 < ε ∧ ε ≤ η ∧ ∀ᶠ N : ℕ in atTop,∀ h : ℕ → ℝ,(h=normalizedChen N ∨ h=pairModel N a) → frozenPairTest N a h →
      ∀ start W : ℕ, (N:ℝ)^(1/2:ℝ)≤W → W≤2*N →
      ∃ E : Finset ℕ,(E.card:ℝ) ≤ 148*(W:ℝ)*(N:ℝ)^(-min (saving a) (97*a^4/100)) ∧
      ∀ m∈Icc start (start+W), m∈boxTargets N →Nat.mod m 6=4 → m∉E →
        (1/1000)*boxConv N (pairModel N a) h m-ε*m*(paperSeries m+1) ≤ boxConv N (normalizedChen N) h m := by
  obtain ⟨k,ha,haC,_,he,heη,h⟩ := chen_short_equation_eight_one_for _ 1 zero_lt_one saving hmainLocal hcramerLocal hη
  exact ⟨k,ha,haC,he,heη,h⟩

theorem chen_short_weak_boxes_of_two_comparisons (saving : ℝ → ℝ)
    (hsave : ∀ {a : ℝ}, 0<a → a≤1/40200 → 0<saving a)
    (hmain : ChenShortMainComparison saving) (hcramer : ChenShortCramerComparison saving) :
    ∃ δ C : ℝ,0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∃ T : ℕ,∀ N≥T,∀ start W : ℕ, (N:ℝ)^(1/2:ℝ)≤W → W≤2*N →
      (((weakBox N)∩Icc start (start+W)).card:ℝ) ≤ C*(W:ℝ)*(N:ℝ)^(-δ) := by
  classical
  let c : ℝ := 1/1000
  let σ := singularConstant
  let η := c^2*σ/(256*(σ+1))
  have hσ : 0 < σ := singularConstant_pos
  have hc : 0 < c := by norm_num [c]
  have hη : 0 < η := by dsimp only [η]; positivity
  obtain ⟨k,ha,ha',hε,hεη,h⟩ := chen_short_equation_eight_one saving hmain hcramer hη
  let a := 1/(k:ℝ)^2
  let ε := (1/2:ℝ)^k
  let δ := min (saving a) (97*a^4/100)
  have hδ : 0 < δ := lt_min (hsave ha ha') (by positivity)
  have hγ : a^4 ≤ 1 := pow_le_one₀ ha.le (by linarith : a ≤ 1)
  have hδ' : δ < 1 := (min_le_right ..).trans_lt (by linarith only [hγ])
  refine ⟨δ,296,hδ,hδ',by norm_num,?_⟩
  apply eventually_atTop.mp
  filter_upwards [h,model_lower_on_box ha ha',
    small_power_eventually (128/(c^2*σ)) (49/50) 1 (by norm_num),eventually_ge_atTop (32:ℕ)] with N hcomp hmodel hscale hN
  let F := normalizedChen N
  let G := pairModel N a
  have hF : frozenPairTest N a F := fun n _ => ⟨mul_nonneg (normalizer_nonneg N) (boxWeight_nonneg N n),le_max_left ..⟩
  have hG : frozenPairTest N a G := fun n _ => ⟨mul_nonneg (cramer_bounds _ _).1 (cramer_bounds _ _).1,le_max_right ..⟩
  intro start W hroot hWN
  obtain ⟨S,hS,hs⟩ := hcomp F (Or.inl rfl) hF start W hroot hWN
  obtain ⟨T,hT,ht⟩ := hcomp G (Or.inr rfl) hG start W hroot hWN
  have hsub : weakBox N ∩ Icc start (start+W)⊆S∪T := by
    intro m hm
    obtain ⟨hm,hwin⟩ := mem_inter.mp hm
    obtain ⟨hb,h₆,hweak⟩ := mem_filter.mp hm
    by_contra hout
    have hs' := hs m hwin hb h₆ (fun h => hout (mem_union_left _ h))
    have ht' := ht m hwin hb h₆ (fun h => hout (mem_union_right _ h))
    change c*boxConv N G F m-ε*(m:ℝ)*(paperSeries m+1) ≤ boxConv N F F m at hs'
    change c*boxConv N G G m-ε*(m:ℝ)*(paperSeries m+1) ≤ boxConv N F G m at ht'
    rw [boxConv_comm N m G F] at hs'
    rw [←normalized_convolution] at hweak
    have hsg : σ ≤ paperSeries m := paperSeries_floor h₆
    have hmN : (N:ℝ) ≤ m := by have hm' := (mem_Icc.mp hb).1; change (5*N+3)/4 ≤ m at hm'; exact_mod_cast (by omega : N ≤ m)
    have hpos : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have heS : ε*(paperSeries m+1) ≤ (c^2/256)*paperSeries m := by
      apply (mul_le_mul_of_nonneg_right hεη (by linarith only [hsg,hσ] : 0 ≤ paperSeries m+1)).trans
      dsimp only [η]; field_simp [show 0 < σ+1 by positivity]
      nlinarith only [hsg]
    have hbig : (N:ℝ)^(49/50:ℝ) ≤ c^2*σ*N/128 := by
      rw [Real.rpow_one] at hscale
      have hh := mul_le_mul_of_nonneg_left hscale (mul_pos (sq_pos_of_pos hc) hσ).le
      field_simp [hc.ne',hσ.ne'] at hh ⊢; linarith only [hh]
    have hfloor := hmodel m hb h₆
    have hratio := mul_le_mul hmN hsg hσ.le (Nat.cast_nonneg (α:=ℝ) m)
    have hδS := mul_le_mul_of_nonneg_left heS (Nat.cast_nonneg (α:=ℝ) m)
    have hδS' := mul_le_mul_of_nonneg_left hδS hc.le
    have hscaleG := mul_le_mul_of_nonneg_left hfloor (sq_nonneg c)
    have hratio' := mul_le_mul_of_nonneg_left hratio (sq_nonneg c)
    have hNZ := mul_pos (mul_pos (sq_pos_of_pos hc) hσ) hpos
    dsimp only [c] at hs' ht' hbig hscaleG hδS hδS' hratio' hNZ ⊢
    change boxConv N F F m ≤ (N:ℝ)^(49/50:ℝ) at hweak
    change (m:ℝ)*paperSeries m/32 ≤ boxConv N G G m at hfloor
    have hmul := mul_le_mul_of_nonneg_left ht' (by norm_num : (0:ℝ) ≤ 1/1000)
    nlinarith only [hs',hmul,hweak,hbig,hscaleG,hδS,hδS',hratio',hNZ]
  have hcard : ((weakBox N ∩ Icc start (start+W)).card:ℝ) ≤ (S.card:ℝ)+T.card := by exact_mod_cast (card_le_card hsub).trans (card_union_le S T)
  linarith only [hcard,hS,hT]

end ChenMainSieve.DensityEstimates
