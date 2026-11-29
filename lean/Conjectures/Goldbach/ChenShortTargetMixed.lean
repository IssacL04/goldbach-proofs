import Conjectures.Goldbach.ChenShortTargetMean
import Conjectures.Goldbach.ChenShortTargetMixedRows
import Conjectures.Goldbach.ChenShortTargetWindow
import Batteries.Tactic.OpenPrivate

namespace Conjectures.Goldbach.ChenWindow
open private actual_band actual_rosser_data chenActualQ chenBandPrimes chenOddProduct mediumLevel mem_roughChenPrimes model_rosser_constant natMod_library rosserChenCoeff rosser_coeff_height rosser_even_vanish rosser_level_exact rosser_part_upper roughLevel roughProduct smallPrimeCount survives from Conjectures.Goldbach.ChenShortTargetWindow
noncomputable section
open Finset Filter GoldbachRoughFifth ErdosStraus.BrunHooley Taske724d7d203de1af512de02c5_chen_triple_switch_aux
open scoped BigOperators Classical

/-- An ordinary prime whose two-shift survives the lower Rosser count. -/
def chenShortPrimeSurvivor (s q : ℕ) : Prop :=
  q.Prime ∧ Taske724d7d203de1af512de02c5_z s≤(q+2).minFac ∧
    (((q+2).primeFactors.filter (fun l=> l< Taske724d7d203de1af512de02c5_root s+1)).card≤1)

private noncomputable def chenShortSurvivorWeight (s q : ℕ) : ℝ := by
  classical
  exact if chenShortPrimeSurvivor s q then Real.log (q:ℝ) else 0

/-- The artificial sieve scale s is independent of the actual prime size N.
Only its sieve level must fit the AP mean. -/
theorem chen_true_short_survivor_mass (h : ChenShortPrimeIntegralBound) (θ ρ : ℝ)
    (hθ : 5/8≤θ) (hρ : 2*ρ+(1-θ)/3+1/16≤θ) :
    ∃ c C : ℝ,0< c ∧ 0< C ∧ ∃ T : ℕ,∀ᶠ N : ℕ in atTop,∀ s H Q A : ℕ,∀ P : Finset ℕ,
      T≤ s → (N:ℝ)^θ≤ H → H≤ N → 0< Q → (Q:ℝ)≤(N:ℝ)^ρ → roughLevel s≤ Q →
      (∀p∈P,p≤ A ∧ A-p∈Ico N (2*N)) →
      (P.card:ℝ)*H*c/Real.log (s:ℝ) ≤
        (∑p∈P,∑q∈Ioc (A-p) (A-p+H),chenShortSurvivorWeight s q)+C*(N:ℝ)*H/(Real.log N)^18 := by
  classical
  obtain ⟨C,hC,hmean⟩ := chen_reflected_actual_prime_divisor_sieve h θ ρ hθ hρ
  obtain ⟨κ,hκ,hV⟩ := Taske724d7d203de1af512de02c5_chen_V_bounds
  let c := (1-Taske724d7d203de1af512de02c5_slack)*8*κ/2000
  have hsl : 0<1-Taske724d7d203de1af512de02c5_slack := by norm_num [Taske724d7d203de1af512de02c5_slack]
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((actual_rosser_data.and (chen_actual_rosser_density (1/2000) (by norm_num))).and hV)
  refine ⟨c,C,by dsimp only [c];positivity,hC,max T 1000,?_⟩
  filter_upwards [hmean,eventually_ge_atTop (3:ℕ)] with N hn hN
  intro s H Q A P hs hH hHN hQ hQN hRQ hP
  obtain ⟨⟨hdata,hdens⟩,hV,_⟩ := hT s ((le_max_left ..).trans hs)
  let Z := Taske724d7d203de1af512de02c5_z s
  let y := Taske724d7d203de1af512de02c5_root s+1
  let R := roughLevel s
  let S := (Ioc 0 R).filter (fun r=> Nat.Coprime 2 r)
  let w := rosserChenCoeff (Z-1) y R (chenActualQ s) (mediumLevel s)
  have hz : 3≤ Z := (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_z_bounds ((le_max_right ..).trans hs)).1
  have hb := actual_band s (by omega : 0< Z)
  have heP : chenOddProduct (Z-1)=roughProduct s := by dsimp only [Z,roughProduct,chenOddProduct];rw [Nat.sub_add_cancel (show 1≤_ by omega)]
  have hQQ (r : ℕ) (hr : r∈chenBandPrimes (Z-1) y) : chenActualQ s r∣chenOddProduct (Z-1) :=
    heP.symm ▸ (hdata.2.2 r (hb ▸ hr)).1
  have hVv (r : ℕ) (hr : r∈chenBandPrimes (Z-1) y) : r*mediumLevel s r≤ R :=
    (hdata.2.2 r (hb ▸ hr)).2.2.2
  have hsub : S⊆Icc 1 Q := by
    intro r hr;have hr' := mem_Ioc.mp (mem_filter.mp hr).1
    exact mem_Icc.mpr ⟨hr'.1,hr'.2.trans hRQ⟩
  have he := hn H Q A P S w 1 hH hHN hQ hQN hP hsub (fun d hd=>(mem_filter.mp hd).2) zero_le_one
      (fun r hr=> rosser_coeff_height r _ _ _ (mem_Ioc.mp (mem_filter.mp hr).1).1 _ _ hQQ)
  rw [one_mul] at he
  have heS : (∑r∈S,w r/r.totient)=∑r∈Icc 1 R,w r/r.totient := by
    apply sum_subset (fun r hr=> mem_Icc.mpr (mem_Ioc.mp (mem_filter.mp hr).1))
    intro r hr hnot
    have hn : ¬Nat.Coprime 2 r := fun hc=> hnot (mem_filter.mpr ⟨mem_Ioc.mpr (mem_Icc.mp hr),hc⟩)
    rw [show w r=0 from rosser_even_vanish _ _ _ r (by omega) _ _ hQQ hn,zero_div]
  have hdensity : c/Real.log (s:ℝ)≤∑r∈S,w r/r.totient := by
    rw [heS]
    have hstep := (mul_le_mul_of_nonneg_right model_rosser_constant (Taske724d7d203de1af512de02c5_chen_V_bounds_aux_V_pos Z).le).trans hdens
    apply le_trans _ hstep
    have hh := mul_le_mul_of_nonneg_left hV (show 0≤(1/2000:ℝ) by norm_num)
    dsimp only [c];convert hh using 1 <;> ring
  have hpt (p : ℕ) (hp : p∈P) (q : ℕ) (hq : q∈Ioc (A-p) (A-p+H)) :
      (if q.Prime then Real.log (q:ℝ) else 0)*(∑r∈S,if r∣q+2 then w r else 0)≤ chenShortSurvivorWeight s q := by
    by_cases hpr : q.Prime
    · have hqN := (mem_Ico.mp (hP p hp).2).1
      have hq' := (mem_Ioc.mp hq).1
      have hodd : ¬2∣q+2 := fun hh=> by
        have hd := (Nat.dvd_add_iff_left (dvd_refl 2)).mpr hh
        have h := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp hd
        omega
      have hc := Nat.prime_two.coprime_iff_not_dvd.mpr hodd
      have hsum := rosser_level_exact (q+2) (Z-1) y R (by omega) hc (chenActualQ s) (mediumLevel s) hVv
      have hu := rosser_part_upper (q+2) (Z-1) y R (by omega) hodd hdata.2.1 (chenActualQ s) (mediumLevel s)
        hQQ (fun r hr=>⟨(hdata.2.2 r (hb ▸ hr)).2.1,(hdata.2.2 r (hb ▸ hr)).2.2.1⟩)
      rw [if_pos hpr,hsum]
      have hl := Real.log_natCast_nonneg q
      by_cases hrough : Z-1<(q+2).minFac
      · rw [if_pos hrough] at hu
        by_cases hsmall : smallPrimeCount y (q+2)≤1
        · have hgood : chenShortPrimeSurvivor s q := ⟨hpr,by change Z≤_;omega,hsmall⟩
          simp only [chenShortSurvivorWeight,if_pos hgood]
          exact (mul_le_mul_of_nonneg_left (hu.trans (by linarith only [Nat.cast_nonneg (smallPrimeCount y (q+2)) (α:=ℝ)])) hl).trans_eq (mul_one _)
        · have hbad : ¬chenShortPrimeSurvivor s q := fun hh=> hsmall hh.2.2
          simp only [chenShortSurvivorWeight,if_neg hbad]
          have hcount : (2:ℝ)≤(smallPrimeCount y (q+2):ℝ) := by exact_mod_cast (show 2≤ smallPrimeCount y (q+2) by omega)
          exact mul_nonpos_of_nonneg_of_nonpos hl (hu.trans (by linarith only [hcount]))
      · have hbad : ¬chenShortPrimeSurvivor s q := fun hh=> by have h := hh.2.1;change Z≤_ at h;omega
        rw [if_neg hrough] at hu
        simp only [chenShortSurvivorWeight,if_neg hbad]
        exact mul_nonpos_of_nonneg_of_nonpos hl hu
    · have hbad : ¬chenShortPrimeSurvivor s q := fun hh=> hpr hh.1
      simp only [if_neg hpr,zero_mul,chenShortSurvivorWeight,if_neg hbad,le_refl]
  have hwgt := sum_le_sum (fun p hp=> sum_le_sum (fun q hq=> hpt p hp q hq))
  have hmain := mul_le_mul_of_nonneg_left hdensity (show 0≤(P.card:ℝ)*H by positivity)
  have hlow := (abs_le.mp he).1
  rw [mul_div_assoc ((P.card:ℝ)*H) c]
  apply hmain.trans
  linarith only [hwgt,hlow]

private theorem chen_survivor_factor_count {m M z y K : ℕ} (hm : 0< m) (hM : m≤ M)
    (hy : 1≤ y) (hK : 1≤ K) (hrough : z< m.minFac) (hsmall : smallPrimeCount y m≤1)
    (hsq : m∉largeSquares M z) (hscale : M<(z+1)*y^K) : m.primeFactorsList.length≤ K := by
  by_contra! hlen
  obtain ⟨a,b,r,he⟩ : ∃ a b r,m.primeFactorsList=a::b::r := by
    cases e : m.primeFactorsList with
    | nil => simp [e] at hlen
    | cons a t =>
      cases t with
      | nil => simp [e] at hlen;omega
      | cons b r => exact ⟨a,b,r,rfl⟩
  have hprod := Nat.prod_primeFactorsList hm.ne'
  rw [he] at hprod
  have hsort := (Nat.primeFactorsList_sorted m).pairwise
  rw [he] at hsort
  have hab : a≤ b := (List.pairwise_cons.mp hsort).1 _ (by simp)
  have has : a∈m.primeFactorsList := by simp [he]
  have hbs : b∈m.primeFactorsList := by simp [he]
  have ha := Nat.mem_primeFactorsList'.mp has
  have haz : z< a := hrough.trans_le (Nat.minFac_le_of_dvd ha.1.two_le ha.2.1)
  have hby : y≤ b := by
    by_contra! hb
    have hne : a≠b := by
      rintro rfl
      apply hsq
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hm,hM⟩,a,mem_Icc.mpr ⟨haz,(Nat.le_of_dvd hm ha.2.1).trans hM⟩,?_⟩
      rw [←hprod]
      exact ⟨r.prod,by simp [pow_two,Nat.mul_assoc]⟩
    have hh : ({a,b}:Finset ℕ)⊆m.primeFactors.filter (fun l=> l< y) := by
      intro l hl
      rcases mem_insert.mp hl with hl|hl
      · exact hl ▸ mem_filter.mpr ⟨List.mem_toFinset.mpr has,hab.trans_lt hb⟩
      · exact (mem_singleton.mp hl) ▸ mem_filter.mpr ⟨List.mem_toFinset.mpr hbs,hb⟩
    have hcard := card_le_card hh
    rw [card_pair hne] at hcard
    change (m.primeFactors.filter (fun l=> l< y)).card≤1 at hsmall
    omega
  have hl : K≤(b::r).length := by simp only [he,List.length_cons] at hlen ⊢;omega
  have hall (p : ℕ) (hp : p∈b::r) : y≤ p := by
    rcases List.mem_cons.mp hp with he|hr
    · exact he ▸ hby
    · exact hby.trans ((List.pairwise_cons.mp (List.pairwise_cons.mp hsort).2).1 _ hr)
  have hlo := (Nat.pow_le_pow_right hy hl).trans (List.pow_length_le_prod _ y hall)
  have hp := Nat.mul_le_mul haz hlo
  change (z+1)*y^K≤ a*(b::r).prod at hp
  have hpr : a*(b::r).prod=m := hprod
  omega

private noncomputable def chenShortSieveScale (β : ℝ) (N : ℕ) : ℕ := ⌈(N:ℝ)^β⌉₊

private theorem chen_short_scale_grows (β : ℝ) (hβ : 0<β) :
    Tendsto (chenShortSieveScale β) atTop atTop :=
  tendsto_nat_ceil_atTop.comp ((tendsto_rpow_atTop hβ).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))

private theorem chen_short_sieve_parameters (β ρ : ℝ) (K : ℕ) (hβ : 0<β) (hl : β<2*ρ) (hρ : 2*ρ≤1)
    (hk : 1<β*(1/8+(K:ℝ)/3)) :
    ∀ᶠ N : ℕ in atTop,
      let s := chenShortSieveScale β N
      let Z := Taske724d7d203de1af512de02c5_z s
      let y := Taske724d7d203de1af512de02c5_root s+1
      s≤ N ∧ 0< roughLevel s ∧ (roughLevel s:ℝ)≤(N:ℝ)^ρ ∧
      1≤ Z-1 ∧ (Real.log (N:ℝ))^20≤((Z-1:ℕ):ℝ) ∧ 3*N+2< Z*y^K := by
  let S := chenShortSieveScale β
  have hS := chen_short_scale_grows β hβ
  have hpow (e : ℝ) (he : 0< e) (a : ℝ) :=
    ((tendsto_rpow_atTop he).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop a
  have hlog := Taske724d7d203de1af512de02c5_conv_bv_aux_logpow (β/16) 20 (by positivity)
  filter_upwards [hS.eventually Taske724d7d203de1af512de02c5_chen_A1_lower_aux_D_le_rpow,
    hS.eventually actual_rosser_data,hS.eventually_ge_atTop 4,eventually_ge_atTop (3:ℕ),
    hpow (2*ρ-β) (by linarith) 2,hpow (β*(1/8+(K:ℝ)/3)-1) (by linarith only [hk]) 5,
    hpow (β/16) (by positivity) 2,hlog] with N hD hdata h₄ hN hgap hK hsmall hlog
  let s := S N
  let Z := Taske724d7d203de1af512de02c5_z s
  let y := Taske724d7d203de1af512de02c5_root s+1
  let x : ℝ := N
  have hx : 1≤ x := by dsimp only [x];exact_mod_cast (show 1≤ N by omega)
  have hx₀ : 0< x := zero_lt_one.trans_le hx
  have hs0 : (0:ℝ)≤ s := Nat.cast_nonneg s
  have hs1 : (1:ℝ)≤ s := by exact_mod_cast (show 1≤ s by exact (show 1≤4 by decide).trans h₄)
  have hlower : x^β≤(s:ℝ) := Nat.le_ceil _
  have hupper : (s:ℝ)≤ x^(2*ρ) := by
    have hh := Nat.ceil_lt_add_one (a:=x^β) (Real.rpow_nonneg hx₀.le β)
    have hp := mul_le_mul_of_nonneg_left hgap (Real.rpow_nonneg hx₀.le β)
    change x^β*2≤ x^β*x^(2*ρ-β) at hp
    rw [←Real.rpow_add hx₀,show β+(2*ρ-β)=2*ρ by ring] at hp
    change (s:ℝ)<x^β+1 at hh
    linarith only [hh,hp,Real.one_le_rpow hx hβ.le]
  have hsN : s≤ N := by
    have h := hupper.trans (Real.rpow_le_rpow_of_exponent_le hx hρ)
    rw [Real.rpow_one] at h;exact Nat.cast_le.mp h
  have hle : (roughLevel s:ℝ)≤ x^ρ := by
    have ha : Taske724d7d203de1af512de02c5_chen_A1_lower_aux_l s≤ s := by
      unfold Taske724d7d203de1af512de02c5_chen_A1_lower_aux_l;change 4≤ s at h₄;omega
    apply (hD.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr ha) (by norm_num))).trans
    calc (s:ℝ)^(999/2000:ℝ) ≤ (s:ℝ)^(1/2:ℝ) := Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num)
         _ ≤ (x^(2*ρ))^(1/2:ℝ) := Real.rpow_le_rpow hs0 hupper (by norm_num)
         _ = _ := by rw [←Real.rpow_mul hx₀.le];congr 1;ring
  have hZ : (s:ℝ)^(1/8:ℝ)≤(Z:ℝ) := Nat.le_ceil _
  have hy : (s:ℝ)^(1/3:ℝ)≤(y:ℝ) := by
    dsimp only [y,Taske724d7d203de1af512de02c5_root];rw [Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have hZβ : x^(β/16)*x^(β/16)≤(Z:ℝ) := by
    rw [←Real.rpow_add hx₀,show β/16+β/16=β*(1/8) by ring,Real.rpow_mul hx₀.le]
    exact (Real.rpow_le_rpow (Real.rpow_nonneg hx₀.le β) hlower (by norm_num)).trans hZ
  change 2≤ x^(β/16) at hsmall
  have hZ₂ : 2≤ Z := by
    have h := mul_le_mul hsmall hsmall (by norm_num : (0:ℝ)≤2) (Real.rpow_nonneg hx₀.le _)
    exact_mod_cast (show (2:ℝ)≤ Z by linarith only [h,hZβ])
  have hlogZ : (Real.log x)^20≤((Z-1:ℕ):ℝ) := by
    rw [show (20:ℝ)=((20:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hlog
    rw [Nat.cast_sub (by omega),Nat.cast_one]
    have hh := mul_le_mul_of_nonneg_left hsmall (Real.rpow_nonneg hx₀.le (β/16))
    change (Real.log x)^20≤ x^(β/16) at hlog
    linarith only [hh,hsmall,hZβ,hlog]
  have hprod : x^(β*(1/8+(K:ℝ)/3))≤(Z:ℝ)*(y:ℝ)^K := by
    rw [Real.rpow_mul hx₀.le]
    apply (Real.rpow_le_rpow (Real.rpow_nonneg hx₀.le _) hlower (by positivity : 0≤1/8+(K:ℝ)/3)).trans
    rw [Real.rpow_add (zero_lt_one.trans_le hs1),show (K:ℝ)/3=(1/3:ℝ)*K by ring,Real.rpow_mul_natCast hs0]
    exact mul_le_mul hZ (pow_le_pow_left₀ (Real.rpow_nonneg hs0 _) hy K) (by positivity) (Nat.cast_nonneg _)
  have hslarge : 3*N+2< Z*y^K := by
    have h' : (5:ℝ)*x≤ x^(β*(1/8+(K:ℝ)/3)) := by
      calc (5:ℝ)*x ≤ x^(1:ℝ)*x^(β*(1/8+(K:ℝ)/3)-1) := by rw [Real.rpow_one];exact mul_comm x 5 ▸ (mul_le_mul_of_nonneg_left hK hx₀.le)
           _ = _ := by rw [←Real.rpow_add hx₀];congr 1;ring
    have hN' : (3:ℝ)≤ x := by dsimp only [x];exact_mod_cast hN
    exact_mod_cast (show 3*(N:ℝ)+2<(Z:ℝ)*(y:ℝ)^K by linarith only [h'.trans hprod,hN'])
  exact ⟨hsN,(Nat.zero_le _).trans_lt hdata.2.1,hle,(show 1≤Z-1 by omega),hlogZ,hslarge⟩

private theorem chen_reflected_sparse_count (A H : ℕ) (P E : Finset ℕ) (hP : ∀p∈P,p≤ A) :
    (∑p∈P,(E.filter (fun q=> q∈Ioc (A-p) (A-p+H))).card)≤ E.card*H := by
  classical
  have hrow (q : ℕ) : (P.filter (fun p=> q∈Ioc (A-p) (A-p+H))).card≤ H := by
    apply (card_le_card_of_injOn (t:=range H) (f:=fun p : ℕ=> q-1-(A-p)) ?_ ?_).trans_eq (card_range H)
    · intro p hp
      obtain ⟨hpP,hi⟩ := mem_filter.mp hp
      have h := mem_Ioc.mp hi
      exact mem_range.mpr (by change q-1-(A-p)<H; omega)
    · intro p hp u hu he
      obtain ⟨hpP,h₁⟩ := mem_filter.mp hp
      obtain ⟨huP,h₂⟩ := mem_filter.mp hu
      have hp' := hP p hpP
      have hu' := hP u huP
      have h₁ := (mem_Ioc.mp h₁).1
      have h₂ := (mem_Ioc.mp h₂).1
      change q-1-(A-p)=q-1-(A-u) at he
      omega
  calc _ = ∑q∈E,(P.filter (fun p=> q∈Ioc (A-p) (A-p+H))).card := by simp only [card_filter];exact sum_comm
       _ ≤ ∑_q∈E,H := sum_le_sum (fun q _=> hrow q)
       _ = _ := by simp

theorem chen_short_survivor_square_loss (N A H s K : ℕ) (P : Finset ℕ) (hN : 2≤ N) (hH : H≤ N)
    (hP : ∀p∈P,p≤ A ∧ A-p∈Ico N (2*N)) (hK : 1≤ K)
    (hZ : 1≤ Taske724d7d203de1af512de02c5_z s-1)
    (hscale : 3*N+2< Taske724d7d203de1af512de02c5_z s*(Taske724d7d203de1af512de02c5_root s+1)^K) :
    (∑p∈P,∑q∈Ioc (A-p) (A-p+H),chenShortSurvivorWeight s q) ≤
    (∑p∈P,∑q∈(Ioc (A-p) (A-p+H)).filter (fun q=> chenShortPrimeSurvivor s q ∧ (q+2).primeFactorsList.length≤ K),Real.log (q:ℝ))+
      ((3*N+2:ℕ):ℝ)/(Taske724d7d203de1af512de02c5_z s-1:ℕ)*(H:ℝ)*Real.log ((4*N:ℕ):ℝ) := by
  classical
  let Z := Taske724d7d203de1af512de02c5_z s
  let M := 3*N+2
  let B := largeSquares M (Z-1)
  let E := (Icc 0 (3*N)).filter (fun q=> q+2∈B)
  let L := Real.log ((4*N:ℕ):ℝ)
  let good (q : ℕ) := chenShortPrimeSurvivor s q ∧ (q+2).primeFactorsList.length≤ K
  have hE : E.card≤ B.card := by
    apply card_le_card_of_injOn (fun q : ℕ=> q+2)
    · intro q hq;exact (mem_filter.mp hq).2
    · intro p _ q _ he;exact Nat.add_right_cancel he
  have hcard : (E.card:ℝ)≤(M:ℝ)/((Z-1:ℕ):ℝ) :=
    (Nat.cast_le.mpr (hE.trans (largeSquares_card M (Z-1) hZ))).trans Nat.cast_div_le
  have hl : 0≤ L := Real.log_natCast_nonneg _
  have hpt (p : ℕ) (hp : p∈P) (q : ℕ) (hq : q∈Ioc (A-p) (A-p+H)) :
      chenShortSurvivorWeight s q≤(if good q then Real.log (q:ℝ) else 0)+(if q∈E then L else 0) := by
    by_cases hg : chenShortPrimeSurvivor s q
    · rw [chenShortSurvivorWeight,if_pos hg]
      have hqn := (mem_Ioc.mp hq).2
      have hpN := (mem_Ico.mp (hP p hp).2).2
      have hqM : q+2≤ M := by dsimp only [M];omega
      by_cases hgood : good q
      · rw [if_pos hgood];split <;> linarith only [hl]
      · have hbad : q+2∈B := by
          by_contra! hb
          have hf := chen_survivor_factor_count (m:=q+2) (M:=M) (z:=Z-1)
            (y:=Taske724d7d203de1af512de02c5_root s+1) (by omega) hqM (by omega) hK
            (by have hh := hg.2.1;change Z≤_ at hh;omega) hg.2.2 hb
          have hz : Z-1+1=Z := by change 1≤ Z-1 at hZ;omega
          rw [hz] at hf
          exact hgood ⟨hg,hf hscale⟩
        have he : q∈E := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by dsimp only [M] at hqM;omega⟩,hbad⟩
        rw [if_neg hgood,if_pos he,zero_add]
        exact Real.log_le_log (by exact_mod_cast hg.1.pos) (by exact_mod_cast (show q≤4*N by dsimp only [M] at hqM;omega))
    · have hgood : ¬good q := fun hx=> hg hx.1
      rw [chenShortSurvivorWeight,if_neg hg,if_neg hgood,zero_add];split <;> linarith only [hl]
  have hsum := sum_le_sum (fun p hp=> sum_le_sum (fun q hq=> hpt p hp q hq))
  simp_rw [sum_add_distrib] at hsum
  have hbrow (p : ℕ) : (∑q∈Ioc (A-p) (A-p+H),if q∈E then L else 0)=
      ((E.filter (fun q=> q∈Ioc (A-p) (A-p+H))).card:ℝ)*L := by
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    have he : (Ioc (A-p) (A-p+H)).filter (fun q=>q∈E)=E.filter (fun q=>q∈Ioc (A-p) (A-p+H)) := by ext q;simp [and_comm]
    rw [he]
  simp_rw [hbrow,←sum_filter] at hsum
  rw [←sum_mul] at hsum
  have hc : (∑p∈P,((E.filter (fun q=> q∈Ioc (A-p) (A-p+H))).card:ℝ))≤(E.card:ℝ)*H := by
    exact_mod_cast chen_reflected_sparse_count A H P E (fun p hp=>(hP p hp).1)
  exact hsum.trans (add_le_add_right (mul_le_mul_of_nonneg_right
    (hc.trans (mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg H))) hl) _)

/-- From a set of first summands of Chen density, the reflected interval contains
many actual primes. The two-shift has at most K prime factors counted with
multiplicity, and all its prime factors lie above the fixed power dictated by β. -/
theorem chen_true_reflected_almost_prime_windows (h : ChenShortPrimeIntegralBound) (θ ρ β γ : ℝ) (K : ℕ)
    (hθ : 5/8≤θ) (hρ : 2*ρ+(1-θ)/3+1/16≤θ) (hβ : 0<β) (hl : β<2*ρ) (hu : 2*ρ≤1)
    (hK : 1≤ K) (hk : 1<β*(1/8+(K:ℝ)/3)) (hγ : 0<γ) :
    ∃ d : ℝ,0< d ∧ ∀ᶠ N : ℕ in atTop,∀ H A : ℕ,∀ P : Finset ℕ,
      (N:ℝ)^θ≤ H → H≤ N → (∀p∈P,p≤ A ∧ A-p∈Ico N (2*N)) → γ*N≤(P.card:ℝ)*(Real.log N)^2 →
      d*(N:ℝ)*H≤(∑p∈P,(((Ioc (A-p) (A-p+H)).filter (fun q=> q.Prime ∧ Nat.mod q 6=5 ∧
        (q+2).primeFactorsList.length≤ K ∧ (N:ℝ)^(β/8)≤((q+2).minFac:ℝ))).card:ℝ))*(Real.log N)^4 := by
  classical
  obtain ⟨c,C,hc,hC,T,hmain⟩ := chen_true_short_survivor_mass h θ ρ hθ hρ
  let S := chenShortSieveScale β
  have hg := chen_short_scale_grows β hβ
  have hZg : Tendsto (fun N=> Taske724d7d203de1af512de02c5_z (S N)) atTop atTop :=
    tendsto_nat_ceil_atTop.comp ((tendsto_rpow_atTop (by norm_num : 0<(1/8:ℝ))).comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hg))
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop
    (max 1 (2*(C+12)/(c*γ)))
  refine ⟨c*γ/6,by positivity,?_⟩
  filter_upwards [hmain,chen_short_sieve_parameters β ρ K hβ hl hu hk,hg.eventually_ge_atTop (max 2 T),
    hZg.eventually_ge_atTop 4,hlog,eventually_ge_atTop (4:ℕ)] with N hm hs hT hZ hlog hN
  intro H A P hH hHN hP hcard
  let s := S N
  let L := Real.log (N:ℝ)
  let Z := Taske724d7d203de1af512de02c5_z s
  let M := 3*N+2
  obtain ⟨hsN,hR,hRq,hZ₁,hZL,hsize⟩ := hs
  have hL : 1≤ L := (le_max_left ..).trans hlog
  have hL₀ : 0< L := zero_lt_one.trans_le hL
  have h₁ := hm s H (roughLevel s) A P ((le_max_right ..).trans hT) hH hHN hR hRq le_rfl hP
  have h₂ := chen_short_survivor_square_loss N A H s K P (by omega) hHN hP hK hZ₁ hsize
  have hspos : 0< Real.log (s:ℝ) := Real.log_pos (by exact_mod_cast (show 1< s by change max 2 T≤ s at hT;omega))
  have hlogs : Real.log (s:ℝ)≤ L := Real.log_le_log (by exact_mod_cast (show 0< s by change max 2 T≤ s at hT;omega)) (Nat.cast_le.mpr hsN)
  have hL4 : Real.log ((4*N:ℕ):ℝ)≤3*L := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by exact_mod_cast (show N≠0 by omega))]
    have hh := Real.log_le_log (by norm_num : (0:ℝ)<4) (Nat.cast_le (α:=ℝ).mpr hN)
    change Real.log 4≤ L at hh
    linarith only [hh,hL]
  have hM : (M:ℝ)≤4*N := by exact_mod_cast (show M≤4*N by dsimp only [M];omega)
  have hsmall : (M:ℝ)/((Z-1:ℕ):ℝ)*(H:ℝ)*Real.log ((4*N:ℕ):ℝ)≤12*(N:ℝ)*H/L^18 := by
    have hq := div_le_div₀ (show 0≤4*(N:ℝ) by positivity) hM (pow_pos hL₀ 20) hZL
    have hh := mul_le_mul (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg H)) hL4 (Real.log_natCast_nonneg _) (by positivity)
    apply hh.trans
    apply (le_div_iff₀ (pow_pos hL₀ 18)).mpr
    field_simp [hL₀.ne']
    nlinarith only [mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (α:=ℝ) H)]
  let G (p : ℕ) := (Ioc (A-p) (A-p+H)).filter (fun q=> q.Prime ∧ Nat.mod q 6=5 ∧
    (q+2).primeFactorsList.length≤ K ∧ (N:ℝ)^(β/8)≤((q+2).minFac:ℝ))
  let V := (∑p∈P,((G p).card:ℝ))
  have hzpow : (N:ℝ)^(β/8)≤(Z:ℝ) := by
    rw [show β/8=β*(1/8) by ring,Real.rpow_mul (Nat.cast_nonneg N)]
    exact (Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.le_ceil _) (by norm_num)).trans
      (show (s:ℝ)^(1/8:ℝ)≤(Z:ℝ) from Nat.le_ceil _)
  have hweight (p : ℕ) (hp : p∈P) :
      (∑q∈(Ioc (A-p) (A-p+H)).filter (fun q=> chenShortPrimeSurvivor s q ∧ (q+2).primeFactorsList.length≤ K),Real.log (q:ℝ))≤
        ((G p).card:ℝ)*(3*L) := by
    let I := (Ioc (A-p) (A-p+H)).filter (fun q=> chenShortPrimeSurvivor s q ∧ (q+2).primeFactorsList.length≤ K)
    have hpN := mem_Ico.mp (hP p hp).2
    have hsub : I⊆G p := by
      intro q hq
      obtain ⟨hi,hs,hk'⟩ := mem_filter.mp hq
      obtain ⟨hq',hqm,_⟩ := hs
      have hh := (mem_Ioc.mp hi).1
      have ho := Nat.odd_iff.mp (hq'.odd_of_ne_two (by omega))
      have h3 : ¬3∣q := fun hd=> by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq').mp hd;omega
      have h3' : ¬3∣q+2 := fun hd=> by have hh := Nat.minFac_le_of_dvd (by decide : 2≤3) hd;change 4≤ Z at hZ;change Z≤_ at hqm;omega
      exact mem_filter.mpr ⟨hi,hq',by
        rw [natMod_library]
        have he := Nat.mod_add_div q 6
        have hm := Nat.mod_lt q (by decide : 0<6)
        by_contra hne
        interval_cases hv : q%6 <;> first | exact hne hv | exact h3 ⟨2*(q/6),by omega⟩ | exact h3' ⟨2*(q/6)+1,by omega⟩ | exact h3 ⟨2*(q/6)+1,by omega⟩ | exact (hq'.odd_of_ne_two (by omega)).not_two_dvd_nat ⟨3*(q/6),by omega⟩ | exact (hq'.odd_of_ne_two (by omega)).not_two_dvd_nat ⟨3*(q/6)+1,by omega⟩ | exact (hq'.odd_of_ne_two (by omega)).not_two_dvd_nat ⟨3*(q/6)+2,by omega⟩,hk',hzpow.trans (Nat.cast_le.mpr hqm)⟩
    have hpt (q : ℕ) (hq : q∈I) : Real.log (q:ℝ)≤3*L := by
      obtain ⟨hi,hs,_⟩ := mem_filter.mp hq
      have hh := (mem_Ioc.mp hi).2
      exact (Real.log_le_log (by exact_mod_cast hs.1.pos) (by exact_mod_cast (show q≤4*N by omega))).trans hL4
    have hh := sum_le_sum hpt
    rw [sum_const,nsmul_eq_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub)) (by positivity))
  have hW := sum_le_sum hweight
  rw [←sum_mul] at hW
  have htotal : (P.card:ℝ)*H*c/L ≤ V*(3*L)+(C+12)*(N:ℝ)*H/L^18 := by
    have hl := div_le_div_of_nonneg_left (show 0≤(P.card:ℝ)*H*c by positivity) hspos hlogs
    have h := (hl.trans h₁).trans (add_le_add_left h₂ _)
    have hh := h.trans (add_le_add_left (add_le_add hW hsmall) _)
    convert hh using 1 <;> dsimp only [V] <;> ring
  have hbig : 2*(C+12)≤ c*γ*L^15 := by
    have hh := (div_le_iff₀ (mul_pos hc hγ)).mp ((le_max_right ..).trans hlog)
    change 2*(C+12)≤ L*(c*γ) at hh
    have hp : L≤ L^15 := calc L=L*1 := by ring
                               _≤ L*L^14 := mul_le_mul_of_nonneg_left (one_le_pow₀ hL) hL₀.le
                               _=_ := by ring
    linarith only [hh,mul_le_mul_of_nonneg_left hp (mul_pos hc hγ).le]
  have hmain' : c*γ*(N:ℝ)*H ≤ V*(3*L)*L^3+(C+12)*(N:ℝ)*H/L^15 := by
    have ha := mul_le_mul_of_nonneg_right hcard (show 0≤(H:ℝ)*c by positivity)
    have he := mul_le_mul_of_nonneg_right htotal (pow_nonneg hL₀.le 3)
    have hprod : (P.card:ℝ)*H*c/L*L^3=(P.card:ℝ)*L^2*((H:ℝ)*c) := by field_simp [hL₀.ne'] <;> ring
    rw [hprod] at he
    apply le_trans (by linarith only [ha] : c*γ*(N:ℝ)*H≤(P.card:ℝ)*L^2*((H:ℝ)*c)) he |>.trans_eq
    field_simp [hL₀.ne'] <;> ring
  have herr : (C+12)*(N:ℝ)*H/L^15≤ c*γ*(N:ℝ)*H/2 := by
    apply (div_le_iff₀ (pow_pos hL₀ 15)).mpr
    linarith only [mul_le_mul_of_nonneg_right hbig (show 0≤(N:ℝ)*H by positivity)]
  change c*γ/6*(N:ℝ)*H≤ V*L^4
  linarith only [hmain',herr]

/-- The first summand is a true Chen prime in a fixed central subinterval, and
every possible reflected start lies in the dyadic range of the analytic estimate. -/
noncomputable def chenMixedFirstPrimes (N : ℕ) : Finset ℕ :=
  Ioc (N+N/4) (N+N/2) ∩ roughChenPrimes (2*N)

theorem chen_mixed_first_prime_density : ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ N : ℕ in atTop,
    γ*N ≤ ((chenMixedFirstPrimes N).card:ℝ)*(Real.log N)^2 := by
  obtain ⟨c,K,hc,hK,h⟩ := chen_primes_in_log_power_intervals
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  have hb := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (max 1 (16*K))
  refine ⟨c/32,by positivity,?_⟩
  filter_upwards [hb,eventually_ge_atTop (max 32 T)] with N hb hN
  let l := N+N/4
  let u := N+N/2
  let x := 2*N
  let L := Real.log (N:ℝ)
  let M := Real.log (x:ℝ)
  have h₀ : 1≤L := (le_max_left ..).trans hb
  have h₁ : 16*K≤L := (le_max_right ..).trans hb
  have hN' : 32≤N := (le_max_left ..).trans hN
  have hNu : N≤8*(u-l) := by dsimp only [l,u];omega
  have hlu : l≤u := by dsimp only [l,u];omega
  have hg : (N:ℝ)≤8*((u:ℝ)-(l:ℝ)) := by
    have hh : (N:ℝ)≤8*((u-l:ℕ):ℝ) := by exact_mod_cast hNu
    rwa [Nat.cast_sub hlu] at hh
  have hNM : L≤M := Real.log_le_log (show 0<(N:ℝ) by exact_mod_cast (show 0<N by omega)) (Nat.cast_le.mpr (by dsimp only [x];omega))
  have hM : M≤2*L := by
    dsimp only [M,x]
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by exact_mod_cast (show N≠0 by omega))]
    have hh : Real.log 2≤L := Real.log_le_log (by norm_num) (by exact_mod_cast (show 2≤N by omega))
    linarith only [hh]
  have hpow : 16*K≤M^18 := by
    apply h₁.trans (hNM.trans _)
    simpa only [pow_one] using pow_le_pow_right₀ (h₀.trans hNM) (show 1≤18 by decide)
  have hs : K*(x:ℝ)≤((u:ℝ)-l)*M^18 := by
    dsimp only [x];rw [Nat.cast_mul,Nat.cast_ofNat]
    linarith only [mul_le_mul_of_nonneg_left hg (show 0≤2*K by positivity),
      mul_le_mul_of_nonneg_right hpow (sub_nonneg.mpr (Nat.cast_le.mpr hlu))]
  have hh := hT x (by dsimp only [x];omega) l u (by dsimp only [x,l];omega) hlu
    (by dsimp only [x,u];omega) hs
  change c*((u:ℝ)-l)≤((chenMixedFirstPrimes N).card:ℝ)*M^2 at hh
  have hsq := pow_le_pow_left₀ (Real.log_natCast_nonneg x) hM 2
  change c/32*(N:ℝ)≤((chenMixedFirstPrimes N).card:ℝ)*L^2
  linarith only [hh,mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg (chenMixedFirstPrimes N).card),
    mul_le_mul_of_nonneg_left hg hc.le]

noncomputable def chenMixedPartners (N H A K p : ℕ) (β : ℝ) : Finset ℕ := by
  classical
  exact (Ioc (A-p) (A-p+H)).filter (fun q=>q.Prime ∧ Nat.mod q 6=5 ∧
    (q+2).primeFactorsList.length≤K ∧ (N:ℝ)^(β/8)≤((q+2).minFac:ℝ))

/-- An averaged count for arbitrary reflected first summands, at a single dyadic scale. -/
def ChenReflectedPrimeRows (θ β : ℝ) (K : ℕ) : Prop :=
  ∀ γ : ℝ,0<γ → ∃ d : ℝ,0<d ∧ ∀ᶠ N : ℕ in atTop,∀ H A : ℕ,∀ P : Finset ℕ,
    (N:ℝ)^θ≤H → H≤N → (∀p∈P,p≤A ∧ A-p∈Ico N (2*N)) → γ*N≤(P.card:ℝ)*(Real.log N)^2 →
    d*(N:ℝ)*H≤(∑p∈P,((chenMixedPartners N H A K p β).card:ℝ))*(Real.log N)^4

set_option maxHeartbeats 1200000 in
theorem chen_mixed_window_pairs_of_reflected (θ β : ℝ) (K : ℕ) (hθ : 0≤θ) (hθ' : θ≤1)
    (h : ChenReflectedPrimeRows θ β K) :
    ∃ d : ℝ,0<d ∧ ∀ᶠ X : ℕ in atTop,∀ H : ℕ,(X:ℝ)^θ≤H → H≤X →
      let N := X/3
      d*(X:ℝ)*H ≤ (∑p∈chenMixedFirstPrimes N,((chenMixedPartners N (min H N) X K p β).card:ℝ))*(Real.log X)^4 := by
  classical
  obtain ⟨γ,hγ,hP⟩ := chen_mixed_first_prime_density
  obtain ⟨d,hd,hM⟩ := h γ hγ
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hP.and hM)
  refine ⟨d/16,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (3*(T+32))] with X hX
  intro H hH hHX
  let N := X/3
  let J := min H N
  let P := chenMixedFirstPrimes N
  have hN : 32≤N := by dsimp only [N];omega
  have hNX : N≤X := by dsimp only [N];omega
  have hX' : X≤4*N := by dsimp only [N];omega
  have hJ : H≤4*J := by dsimp only [J];omega
  have hn : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hJθ : (N:ℝ)^θ≤(J:ℝ) := by
    rw [show (J:ℝ)=min (H:ℝ) (N:ℝ) by simp [J]]
    refine le_min ((Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hNX) (by linarith only [hθ])).trans hH) ?_
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn hθ'
  obtain ⟨hP,hM⟩ := hT N (by dsimp only [N];omega)
  have hgeom (p : ℕ) (hp : p∈P) : p≤X ∧ X-p∈Ico N (2*N) := by
    have hi := mem_Ioc.mp (mem_inter.mp hp).1
    change N+N/4<p ∧ p≤N+N/2 at hi
    have hx : 3*N≤X ∧ X≤3*N+2 := by dsimp only [N];omega
    exact ⟨by omega,mem_Ico.mpr ⟨by omega,by omega⟩⟩
  have hm := hM J X P hJθ (min_le_right ..) hgeom hP
  let S (j : ℕ) := ∑p∈P,((chenMixedPartners N j X K p β).card:ℝ)
  change d*(N:ℝ)*J≤S J*(Real.log N)^4 at hm
  have hlogs : Real.log (N:ℝ)≤Real.log (X:ℝ) := Real.log_le_log (zero_lt_one.trans_le hn) (Nat.cast_le.mpr hNX)
  have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_natCast_nonneg N) hlogs 4)
    (show 0≤S J by exact sum_nonneg (fun p _=>Nat.cast_nonneg _))
  have hg : (X:ℝ)*H≤(4*(N:ℝ))*(4*(J:ℝ)) := by exact_mod_cast Nat.mul_le_mul hX' hJ
  change d/16*(X:ℝ)*H≤S J*(Real.log X)^4
  linarith only [hm.trans hs,mul_le_mul_of_nonneg_left hg hd.le]

set_option maxHeartbeats 1200000 in
theorem chen_mixed_true_prime_window_pairs (h : ChenShortPrimeIntegralBound) (θ ρ β : ℝ) (K : ℕ)
    (hθ : 5/8≤θ) (hθ' : θ≤1) (hρ : 2*ρ+(1-θ)/3+1/16≤θ) (hβ : 0<β)
    (hl : β<2*ρ) (hu : 2*ρ≤1) (hK : 1≤K) (hk : 1<β*(1/8+(K:ℝ)/3)) :
    ∃ d : ℝ,0<d ∧ ∀ᶠ X : ℕ in atTop,∀ H : ℕ,(X:ℝ)^θ≤H → H≤X →
      let N := X/3
      d*(X:ℝ)*H ≤ (∑p∈chenMixedFirstPrimes N,((chenMixedPartners N (min H N) X K p β).card:ℝ))*(Real.log X)^4 := by
  apply chen_mixed_window_pairs_of_reflected θ β K (by linarith only [hθ]) hθ'
  intro γ hγ
  exact chen_true_reflected_almost_prime_windows h θ ρ β γ K hθ hρ hβ hl hu hK hk hγ

/-- Removing the prime logarithms from a reflected lower bound costs one
logarithm. The level-18 error is absorbed using the density of the first primes. -/
theorem chen_reflected_rows_of_weighted_lower (θ β : ℝ) (K : ℕ)
    (hw : ∃ c E : ℝ,0<c ∧ 0<E ∧ ∀ᶠ N : ℕ in atTop,∀ H A : ℕ,∀ P : Finset ℕ,
      (N:ℝ)^θ≤H → H≤N → (∀p∈P,p≤A ∧ A-p∈Ico N (2*N)) →
      (P.card:ℝ)*H*c/Real.log N ≤
        (∑p∈P,∑q∈chenMixedPartners N H A K p β,Real.log (q:ℝ))+E*(N:ℝ)*H/(Real.log N)^18) :
    ChenReflectedPrimeRows θ β K := by
  classical
  obtain ⟨c,E,hc,hE,hh⟩ := hw
  intro γ hγ
  let g := c*γ
  have hg : 0<g := mul_pos hc hγ
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (max 1 (2*E/g))
  refine ⟨g/6,by positivity,?_⟩
  filter_upwards [hh,hlog,eventually_ge_atTop (4:ℕ)] with N h hlog hN
  intro H A P hH hHN hP hcard
  let L := Real.log (N:ℝ)
  let V := ∑p∈P,((chenMixedPartners N H A K p β).card:ℝ)
  have hL : 1≤L := (le_max_left ..).trans hlog
  have hL₀ : 0<L := zero_lt_one.trans_le hL
  have hsum (p : ℕ) (hp : p∈P) : (∑q∈chenMixedPartners N H A K p β,Real.log (q:ℝ))≤
      ((chenMixedPartners N H A K p β).card:ℝ)*(3*L) := by
    have hpt (q : ℕ) (hq : q∈chenMixedPartners N H A K p β) : Real.log (q:ℝ)≤3*L := by
      obtain ⟨hi,hq',_⟩ := mem_filter.mp hq
      have hu := (mem_Ico.mp (hP p hp).2).2
      have hi' := (mem_Ioc.mp hi).2
      have hqN : (q:ℝ)≤4*(N:ℝ) := by exact_mod_cast (show q≤4*N by omega)
      apply (Real.log_le_log (by exact_mod_cast hq'.pos) hqN).trans
      rw [Real.log_mul (by norm_num) (by exact_mod_cast (show N≠0 by omega))]
      have hh : Real.log 4≤L := Real.log_le_log (by norm_num) (Nat.cast_le (α:=ℝ).mpr hN)
      linarith only [hh,hL]
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hpt
  have hW := sum_le_sum hsum
  rw [←sum_mul] at hW
  have ht := (h H A P hH hHN hP).trans (add_le_add_left hW _)
  change (P.card:ℝ)*H*c/L ≤ V*(3*L)+E*(N:ℝ)*H/L^18 at ht
  have hbig : 2*E≤g*L^15 := by
    have ha := (div_le_iff₀ hg).mp ((le_max_right ..).trans hlog)
    change 2*E≤L*g at ha
    have hl : L≤L^15 := by simpa only [pow_one] using pow_le_pow_right₀ hL (show 1≤15 by decide)
    linarith only [ha,mul_le_mul_of_nonneg_left hl hg.le]
  have hm : g*(N:ℝ)*H≤V*(3*L)*L^3+E*(N:ℝ)*H/L^15 := by
    have ha := mul_le_mul_of_nonneg_right hcard (show 0≤(H:ℝ)*c by positivity)
    have he := mul_le_mul_of_nonneg_right ht (pow_nonneg hL₀.le 3)
    have hprod : (P.card:ℝ)*H*c/L*L^3=(P.card:ℝ)*L^2*((H:ℝ)*c) := by field_simp [hL₀.ne'] <;> ring
    rw [hprod] at he
    apply le_trans (by dsimp only [g];linarith only [ha] : g*(N:ℝ)*H≤(P.card:ℝ)*L^2*((H:ℝ)*c)) he |>.trans_eq
    field_simp [hL₀.ne'] <;> ring
  have herr : E*(N:ℝ)*H/L^15≤g*(N:ℝ)*H/2 := by
    apply (div_le_iff₀ (pow_pos hL₀ 15)).mpr
    linarith only [mul_le_mul_of_nonneg_right hbig (show 0≤(N:ℝ)*H by positivity)]
  change g/6*(N:ℝ)*H≤V*L^4
  linarith only [hm,herr]

/-- Ordered pairs with a true Chen first summand and a prime second summand
whose two-shift is K-almost-prime, throughout the stated range of target lengths. -/
def ChenMixedPrimeWindowCount (θ β : ℝ) (K : ℕ) : Prop :=
  ∃ d : ℝ,0<d ∧ ∀ᶠ X : ℕ in atTop,∀ H : ℕ,(X:ℝ)^θ≤H → H≤X →
    let N := X/3
    d*(X:ℝ)*H ≤ (∑p∈chenMixedFirstPrimes N,((chenMixedPartners N (min H N) X K p β).card:ℝ))*(Real.log X)^4

theorem chen_mixed_prime_window_bounds :
    ChenMixedPrimeWindowCount (5/8) (3/7) 7 ∧
    ChenMixedPrimeWindowCount (21/32) (19/40) 6 ∧
    ChenMixedPrimeWindowCount (23/32) (14/25) 5 ∧
    ChenMixedPrimeWindowCount (13/16) (343/500) 4 ∧
    ChenMixedPrimeWindowCount (31/32) (89/100) 3 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply chen_mixed_true_prime_window_pairs chen_short_prime_integral_bound (5/8) (7/32) (3/7) 7 <;> norm_num
  · apply chen_mixed_true_prime_window_pairs chen_short_prime_integral_bound (21/32) (239/1000) (19/40) 6 <;> norm_num
  · apply chen_mixed_true_prime_window_pairs chen_short_prime_integral_bound (23/32) (281/1000) (14/25) 5 <;> norm_num
  · apply chen_mixed_true_prime_window_pairs chen_short_prime_integral_bound (13/16) (687/2000) (343/500) 4 <;> norm_num
  · apply chen_mixed_true_prime_window_pairs chen_short_prime_integral_bound (31/32) (447/1000) (89/100) 3 <;> norm_num

/-- Distinct targets whose first summand is a Chen prime, whose second summand
is prime, and whose two-shift has at most K prime factors with multiplicity. -/
noncomputable def chenMixedPrimeTargets (X H K : ℕ) (β : ℝ) : Finset ℕ := by
  classical
  exact (Icc X (X+H)).filter (fun n=>Nat.mod n 6=4 ∧ ∃p q : ℕ,chen p ∧ q.Prime ∧
    (q+2).primeFactorsList.length≤K ∧ ((X/3:ℕ):ℝ)^(β/8)≤((q+2).minFac:ℝ) ∧ p+q=n)

def ChenMixedTargetDensity (θ β : ℝ) (K : ℕ) : Prop :=
  ∃ c : ℝ,0<c ∧ ∀ᶠ X : ℕ in atTop,∀ H : ℕ,(X:ℝ)^θ≤H → H≤X →
    c*H≤((chenMixedPrimeTargets X H K β).card:ℝ)

private theorem chen_mixed_cutoff_geometry :
    ∀ᶠ X : ℕ in atTop, let N := X/3; let z := Nat.nthRoot 8192 X
      N≥2 ∧ z<N ∧ (z:ℝ)<(N:ℝ)^(1/32:ℝ) := by
  filter_upwards [eventually_ge_atTop ((2:ℕ)^8192),eventually_ge_atTop (32:ℕ)] with X ht hX
  let N := X/3
  let z := Nat.nthRoot 8192 X
  have hz : 2≤z := (Nat.le_nthRoot_iff (by decide : 8192≠0)).mpr ht
  have hzx := Nat.pow_nthRoot_le (n:=8192) (a:=X) (.inl (by decide : (8192:ℕ)≠0))
  change z^8192≤X at hzx
  have hN : 2≤N := by dsimp only [N];omega
  have hX' : X≤4*N := by dsimp only [N];omega
  have he : 8*z^32≤z^8192 := calc
    _ ≤ z^3*z^32 := Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_left hz 3)
    _ = z^35 := by rw [←pow_add]
    _ ≤ z^8192 := Nat.pow_le_pow_right (by omega) (by decide)
  have hp : 0<z^32 := pow_pos (by omega) _
  have hzn : z^32<N := by omega
  have hzN := (Nat.le_self_pow (by decide : 32≠0) z).trans_lt hzn
  refine ⟨hN,hzN,?_⟩
  have hh := Real.rpow_lt_rpow (pow_nonneg (Nat.cast_nonneg (α:=ℝ) z) 32)
    (show (z:ℝ)^32<(N:ℝ) by exact_mod_cast hzn) (by norm_num : 0<(1/32:ℝ))
  rwa [←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg z),Nat.cast_ofNat,show (32:ℝ)*(1/32)=1 by norm_num,Real.rpow_one] at hh

theorem chen_mixed_target_density_of_count (θ β : ℝ) (K : ℕ)
    (hθ : 1/2≤θ) (hβ : 1/4≤β) (hcount : ChenMixedPrimeWindowCount θ β K) : ChenMixedTargetDensity θ β K := by
  classical
  obtain ⟨d,hd,hm⟩ := hcount
  obtain ⟨C,hC,hr⟩ := chen_mixed_distinct_of_total_pairs
  refine ⟨d^2/C,by positivity,?_⟩
  filter_upwards [hm,hr,chen_mixed_cutoff_geometry] with X hm hr hcut
  intro H hH hHX
  let N := X/3
  let J := min H N
  let z := Nat.nthRoot 8192 X
  obtain ⟨hN,hzn,hzr⟩ := hcut
  change 2≤N at hN
  change z<N at hzn
  change (z:ℝ)<(N:ℝ)^(1/32:ℝ) at hzr
  let P := chenMixedFirstPrimes N
  let Q (p : ℕ) := chenMixedPartners N J X K p β
  have hXN : 3*N≤X ∧ X≤3*N+2 := by dsimp only [N];omega
  have hN₁ : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hX₁ : 1≤(X:ℝ) := by exact_mod_cast (show 1≤X by omega)
  have hH₂ : X≤H^2 := by
    have hh := (Real.rpow_le_rpow_of_exponent_le hX₁ hθ).trans hH
    rw [←Real.sqrt_eq_rpow] at hh
    exact_mod_cast (Real.sqrt_le_iff.mp hh).2
  have hcutq : (z:ℝ)<(N:ℝ)^(β/8) :=
    hzr.trans_le (Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hβ]))
  have hcutp : (z:ℝ)<(Taske724d7d203de1af512de02c5_z (2*N):ℝ) := by
    apply hzr.trans_le
    apply (Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num : (1/32:ℝ)≤1/8)).trans
    apply (Real.rpow_le_rpow (Nat.cast_nonneg _) (show (N:ℝ)≤((2*N:ℕ):ℝ) by exact_mod_cast (show N≤2*N by omega)) (by norm_num : (0:ℝ)≤1/8)).trans
    exact Nat.le_ceil _
  have hpair (p : ℕ) (hp : p∈P) (q : ℕ) (hq : q∈Q p) :
      p+q∈Icc X (X+H) ∧ ChenSievedRow X (p+q) q := by
    obtain ⟨hip,hrp⟩ := mem_inter.mp hp
    have hpint := mem_Ioc.mp hip
    change N+N/4<p ∧ p≤N+N/2 at hpint
    obtain ⟨_,hp₆,hpc,hpr⟩ := mem_roughChenPrimes.mp hrp
    obtain ⟨hiq,hqp,hq₆,_,hqr⟩ := mem_filter.mp hq
    have hqi := mem_Ioc.mp hiq
    have hj : J≤H ∧ J≤N := ⟨min_le_left ..,min_le_right ..⟩
    have hqN : N<q := by omega
    have hqX : q≤X := by omega
    have hmod : Nat.mod (p+q) 6=4 := by
      simp only [natMod_library] at hp₆ hq₆ ⊢
      rw [Nat.add_mod,hp₆,hq₆]
    refine ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hqX,by omega,hmod,?_⟩
    intro l hl
    obtain ⟨hlz,hlp⟩ := Nat.mem_primesLE.mp hl
    change l≤z at hlz
    rw [Nat.add_sub_cancel]
    refine ⟨⟨fun hh=>?_,fun hh=>?_⟩,fun hh=>?_,fun hh=>?_⟩
    · have he := (Nat.prime_dvd_prime_iff_eq hlp hqp).mp hh
      omega
    · have hle := Nat.minFac_le_of_dvd hlp.two_le hh
      exact (not_lt_of_ge (Nat.cast_le.mpr (hle.trans hlz))) (hcutq.trans_le hqr)
    · have he := (Nat.prime_dvd_prime_iff_eq hlp hpc.1).mp hh
      omega
    · have hle := hpr l (Nat.mem_primeFactors.mpr ⟨hlp,hh,by omega⟩)
      exact (not_lt_of_ge (Nat.cast_le.mpr (hle.trans hlz))) hcutp
  have hm' : d*(X:ℝ)*H≤((∑p∈P,(Q p).card):ℝ)*(Real.log X)^4 := by
    exact hm H hH hHX
  have hh := hr X H le_rfl hH₂ hHX P Q hpair d hd hm'
  apply hh.trans (Nat.cast_le.mpr (card_le_card _))
  intro n hn
  obtain ⟨hi,p,hp,q,hq,rfl⟩ := mem_filter.mp hn
  obtain ⟨_,hq',_,hk,hm⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨hi,(hpair p hp q hq).2.2.2.1,p,q,(mem_roughChenPrimes.mp (mem_inter.mp hp).2).2.2.1,
    hq',hk,hm,rfl⟩

theorem chen_mixed_prime_target_densities :
    ChenMixedTargetDensity (5/8) (3/7) 7 ∧
    ChenMixedTargetDensity (21/32) (19/40) 6 ∧
    ChenMixedTargetDensity (23/32) (14/25) 5 ∧
    ChenMixedTargetDensity (13/16) (343/500) 4 ∧
    ChenMixedTargetDensity (31/32) (89/100) 3 := by
  obtain ⟨h₇,h₆,h₅,h₄,h₃⟩ := chen_mixed_prime_window_bounds
  exact ⟨chen_mixed_target_density_of_count _ _ _ (by norm_num) (by norm_num) h₇,
    chen_mixed_target_density_of_count _ _ _ (by norm_num) (by norm_num) h₆,
    chen_mixed_target_density_of_count _ _ _ (by norm_num) (by norm_num) h₅,
    chen_mixed_target_density_of_count _ _ _ (by norm_num) (by norm_num) h₄,
    chen_mixed_target_density_of_count _ _ _ (by norm_num) (by norm_num) h₃⟩

end
end Conjectures.Goldbach.ChenWindow
