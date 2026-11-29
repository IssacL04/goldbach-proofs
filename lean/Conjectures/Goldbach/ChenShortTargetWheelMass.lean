import Conjectures.Goldbach.ChenShortTargetWindow
import Batteries.Tactic.OpenPrivate

namespace Conjectures.Goldbach.ChenWindow
open Finset Filter ErdosStraus.BrunHooley GoldbachRoughFifth Taske724d7d203de1af512de02c5_chen_triple_switch_aux MathlibNt.SieveTheory.LinearSieve MathlibNt.SieveTheory.SwitchingPrinciple OAI.LargePrimeGaps Taske724d7d203de1af512de02c5_chen_A2_upper_aux.A2PerP
open scoped Classical BigOperators
open private actual_switched_V_bounds admissibleTripleFactor admissible_weight_count chenAdmissible core_bracket interval_core_balance interval_sieve_scales_twenty primeForbidden wheel_mask_minFac wheel_mask_residue from Conjectures.Goldbach.ChenShortTargetWindow

noncomputable def chenTargetWheelRatio (n z : ℕ) : ℝ :=
  ((chenWheelAllowed (primeForbidden n) (_root_.primorial z)).card:ℝ)/(chenAdmissible (_root_.primorial z)).card

theorem chen_power_wheel_interval_mass :
    ∃ D₀ : ℕ,0<D₀ ∧ ∃ c K : ℝ,0<c ∧ 0<K ∧ ∀ᶠ x : ℕ in atTop,∀ z l u n : ℕ,
    4≤z → z^D₀≤x → x≤n → Nat.mod n 6=4 →
    x/2+5≤l → l≤u → u+2≤x →
    chenTargetWheelRatio n z*(c*((u:ℝ)-l)/(Real.log (x:ℝ))^2) ≤
      (((Ioc l u).filter (fun p => p∈roughChenPrimes x ∧ z<(n-p).minFac ∧ z<(n-p+2).minFac)).card:ℝ)+
      K*((x:ℝ)/(Real.log (x:ℝ))^13) := by
  classical
  let s := Taske724d7d203de1af512de02c5_slack
  let b := Taske724d7d203de1af512de02c5_b3
  let a₁ := Taske724d7d203de1af512de02c5_a1
  let a₂ := Taske724d7d203de1af512de02c5_a2
  let c₃ := Taske724d7d203de1af512de02c5_C
  let κ := Taske724d7d203de1af512de02c5_chen_V_bounds_aux_kappa
  let c := (1-s)*a₁-(1+s)*a₂/2
  have hk : 0<κ := Real.exp_pos _
  have hs : 0<s := by norm_num [s,Taske724d7d203de1af512de02c5_slack]
  have hs₁ : 0<1-s := by norm_num [s,Taske724d7d203de1af512de02c5_slack]
  have hs₂ : 0<1-2*s := by norm_num [s,Taske724d7d203de1af512de02c5_slack]
  have ha₁ : 0<a₁ := by dsimp only [a₁,Taske724d7d203de1af512de02c5_a1,Taske724d7d203de1af512de02c5_slack]; exact div_pos (mul_pos (by positivity) (Real.log_pos (by norm_num))) (by norm_num)
  have ha₂ : 0≤a₂ := by dsimp only [a₂,Taske724d7d203de1af512de02c5_a2,Taske724d7d203de1af512de02c5_slack]; exact div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))) (by norm_num)
  have hb : 0<b := by dsimp only [b,Taske724d7d203de1af512de02c5_b3]; positivity
  have hc₃ : 0≤c₃ := Taske724d7d203de1af512de02c5_chen_numeric.1
  have hbr := core_bracket s a₁ a₂ b c₃ hs.le hs₁ (by linarith) hs₂ (by linarith) ha₂ hb.le hc₃
    Taske724d7d203de1af512de02c5_chen_numeric.2.1 Taske724d7d203de1af512de02c5_chen_numeric.2.2
  change 1/100≤8*(1-s)^2*(c-admissibleTripleFactor/2) at hbr
  obtain ⟨S₀,hS₀,K,hK,hT⟩ := chen_power_wheel_switched_upper_thirteen
  obtain ⟨P₀,hP₀,hprime⟩ := chen_actual_prime_power_wheel_lower (s*a₁) (mul_pos hs ha₁)
  obtain ⟨C,hC,hP⟩ := hprime 20 (by norm_num)
  refine ⟨max P₀ S₀,hP₀.trans_le (le_max_left _ _),κ/100,2*C+K+1,by positivity,by positivity,?_⟩
  filter_upwards [hT,hP,admissible_weight_count,interval_sieve_scales_twenty,actual_switched_V_bounds,eventually_ge_atTop (4:ℕ)]
    with x hT hP hw herr hV hx4
  intro z l u n hz hpow hxn h6 hfloor hlu hux
  have hpowP := (Nat.pow_le_pow_right (by omega : 0<z) (le_max_left P₀ S₀)).trans hpow
  have hpowS := (Nat.pow_le_pow_right (by omega : 0<z) (le_max_right P₀ S₀)).trans hpow
  let W := _root_.primorial z
  let A := chenWheelAllowed (primeForbidden n) W
  let ρ : ℝ := (A.card:ℝ)/(chenAdmissible W).card
  let H : ℝ := (u:ℝ)-l
  let L := Real.log (x:ℝ)
  let Z := Taske724d7d203de1af512de02c5_z x
  let V := Taske724d7d203de1af512de02c5_V Z
  let r := (x:ℝ)/L^13
  let I := (Ioc l u).filter (fun p => Nat.mod p W∈A)
  let N : ℝ := (I.filter (fun p => p∈roughChenPrimes x)).card
  let T : ℝ := ((Taske724d7d203de1af512de02c5_tripleRaw x).filter (fun t => t∈Ioc (l+2) (u+2) ∧
    (t-2).Prime ∧ ∃a∈A,Nat.ModEq W t (a+2))).card
  let Q : ℝ := (largeSquares x (Z-1)).card
  have hwpos : 0<W := _root_.primorial_pos z
  have hρ : 0≤ρ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hIM : (Ioc l u).filter (chenFourUnitWheel W n)=I := by
    ext p
    simp only [I,mem_filter]
    exact and_congr_right (fun hp => (wheel_mask_residue hwpos.ne' ((mem_Ioc.mp hp).2.trans (by omega))).symm)
  have hp := hP z l u n hz hpowP h6 (by omega) hlu (by omega) (by omega) (by omega)
  dsimp only at hp
  rw [hIM] at hp
  have hcnt := hw l u W hfloor hux A
  dsimp only at hcnt
  have h₁ := hp.trans (add_le_add hcnt le_rfl)
  rw [show a₁-s*a₁-(1+s)*a₂/2=c by dsimp only [c]; ring] at h₁
  change ρ*(H*c*V)≤L*(N+T/2+Q)+_ at h₁
  obtain ⟨hL,_,_,hQ,hends,_⟩ := herr
  have hl : 0<L := zero_lt_one.trans_le hL
  have h2013 : (x:ℝ)/L^20≤r := div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hl _) (pow_le_pow_right₀ hL (by decide : 13≤20))
  have hr : 0≤r := div_nonneg (Nat.cast_nonneg _) (pow_nonneg hl.le _)
  have hH : 0≤H := sub_nonneg.mpr (by exact_mod_cast hlu)
  have hE : C*((x+2:ℕ):ℝ)*(Real.log ((x+2:ℕ):ℝ))^(-(20:ℝ))≤2*C*r := by
    exact (show _ = C*(((x+2:ℕ):ℝ)*(Real.log ((x+2:ℕ):ℝ))^(-(20:ℝ))) by ring).le.trans
      ((mul_le_mul_of_nonneg_left (hends 20 (by decide)) hC.le).trans (by
        have hh := mul_le_mul_of_nonneg_left h2013 (show 0≤2*C by positivity)
        dsimp only [L] at hh; convert hh using 1; ring))
  have hp' : ρ*(H*c*V)/L≤N+T/2+Q+2*C*r := by
    apply (div_le_iff₀ hl).mpr
    exact (h₁.trans (add_le_add le_rfl (hE.trans (le_mul_of_one_le_right (by positivity) hL)))).trans_eq (by ring)
  have hhalf : (x:ℝ)/2≤(l+2:ℕ) := (div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast (show x≤(l+2)*2 by omega))
  have ht := hT z (l+2) (u+2) n hz hpowS hxn h6 hhalf (by omega) hux
  have hlen : ((u+2:ℕ):ℝ)-((l+2:ℕ):ℝ)=H := by dsimp only [H]; push_cast; ring
  dsimp only at ht; rw [hlen] at ht
  change T≤ρ*(admissibleTripleFactor*(H*V/L))+K*r at ht
  have hbr' : 1/100≤8*(1-s)^2*(c-0/2-admissibleTripleFactor/2) := by simpa using hbr
  have hc := interval_core_balance (s:=s) (κ:=κ) (L:=L) (W:=H) (V:=V) (A:=c) (B:=0) (D:=admissibleTripleFactor)
    (P:=c*H*V/L) (M:=0) (T:=admissibleTripleFactor*H*V/L) (G:=(c-admissibleTripleFactor/2)*H*V/L)
    (e₁:=0) (e₂:=0) (e₃:=0) (e₄:=0) hs₁ (by linarith) hk hl hH hV.1 hbr'
    (by ring_nf; rfl) (by ring_nf; rfl) (by ring_nf; rfl) (by ring_nf; rfl)
  have hmain := mul_le_mul_of_nonneg_left hc hρ
  have hbound : ρ*((κ/100)*H/L^2)≤N+(2*C+K+1)*r := by
    have hQ := hQ.trans h2013
    change Q≤r at hQ
    have hkerr := mul_nonneg hK.le hr
    simp only [div_eq_mul_inv] at hmain ht hp' ⊢
    linarith only [hmain,ht,hp',hQ,hkerr]
  have hcard : N≤(((Ioc l u).filter (fun p => p∈roughChenPrimes x ∧ z<(n-p).minFac ∧ z<(n-p+2).minFac)).card:ℝ) := by
    apply Nat.cast_le.mpr
    apply card_le_card
    intro p hp
    obtain ⟨hi,hchen⟩ := mem_filter.mp hp
    obtain ⟨hip,hpA⟩ := mem_filter.mp hi
    have hgap : p+2≤n := by have := (mem_Ioc.mp hip).2; omega
    exact mem_filter.mpr ⟨hip,hchen,wheel_mask_minFac hgap ((wheel_mask_residue hwpos.ne' (by omega)).mp hpA)⟩
  exact hbound.trans (add_le_add hcard le_rfl)

end Conjectures.Goldbach.ChenWindow
