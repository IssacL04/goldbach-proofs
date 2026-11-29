import Conjectures.Goldbach.ChenShortTargetWindow
import Batteries.Tactic.OpenPrivate

/-!
For a large target X, the larger Chen summand lies in a window of width b,
and the smaller summand has size comparable to b. Applying the genuine
single-Chen interval bound at both scales gives a positive proportion of
double-Chen sums whenever H (log X)^36 ≥ K X.

The four-form estimate below also applies to externally supplied true pairs
whose four factors avoid primes up to the 8192nd root of the smaller scale.
-/

namespace Conjectures.Goldbach.ChenWindow
open private brunLoss factor_weight_one forbidden forbidden_four forbidden_fraction four_root_euler_upper four_root_moment mem_roughChenPrimes natMod_library prime_euler_upper rough_dyadic_avoids rough_pair_mem_four_form from Conjectures.Goldbach.ChenShortTargetWindow
noncomputable section
open Finset Filter GoldbachRoughFifth ErdosStraus.BrunHooley Taske724d7d203de1af512de02c5_chen_triple_switch_aux
open scoped BigOperators Classical
private theorem chen_short_fiber_at_power_cutoff : ∃ C : ℝ, 0<C ∧ ∀ᶠ x : ℕ in Filter.atTop,
    let z := Nat.nthRoot 8192 x
    2≤z ∧ z≤x/2 ∧ z<Taske724d7d203de1af512de02c5_z x ∧
      ∀ Y : ℕ, x≤Y → ∀ n : ℕ, Nat.mod n 6=4 →
        (((range (Y+1)).filter (fun a=>∀p∈Nat.primesLE z,Nat.mod a p∉forbidden n p)).card:ℝ)*(Real.log (x:ℝ))^4 ≤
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
  intro Y hY n h6
  let W := primeFactorWeight (2*n*(n+2)*(n+4))
  have hW : 1≤W^8 := one_le_pow₀ (factor_weight_one _)
  have hW0 : 0≤W^8 := zero_le_one.trans hW
  have hn0 : 0<n := by rw [natMod_library] at h6; omega
  have h₁ := (brun_four_residues_bounds z (Y+1) 200 hz (forbidden n)
    (fun _=>sdiff_subset) (forbidden_four n) (fun p hp=>forbidden_fraction h6 (Nat.mem_primesLE.mp hp).2)).2
  simp only [Nat.reduceAdd,Nat.reduceMul,Nat.cast_pow] at h₁
  have h₂ := four_root_euler_upper (z:=z) hn0 h6
  change _ ≤ V^4*W^8 at h₂
  have hnx : ((Y+1:ℕ):ℝ)≤3*Y := by exact_mod_cast (show Y+1≤3*Y by omega)
  let L := (Real.log (x:ℝ))^4
  let G := Real.exp (brunLoss 200)
  have hComb : ((Y+1:ℕ):ℝ)*(V^4*W^8)*G*L ≤ 3*Y*(16384*B)^4*G*W^8 := calc
    _ = ((Y+1:ℕ):ℝ)*(V^4*L)*G*W^8 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul hnx hmain (mul_nonneg (pow_nonneg hV0 _) (by dsimp only [L]; positivity)) (by positivity))
      (Real.exp_pos _).le) hW0
  have hu := mul_le_mul_of_nonneg_right h₂ (show 0≤((Y+1:ℕ):ℝ)*G*L by
    dsimp only [G,L]; positivity)
  have h₃ := mul_le_mul_of_nonneg_right h₁ (show 0≤L by dsimp only [L]; positivity)
  change _ ≤ (((Y+1:ℕ):ℝ)*_*G+_)*L at h₃
  change _*L≤x at herr
  change _*L≤C*Y*W^8
  dsimp only [C]
  change _ ≤ (3*(16384*B)^4*G+1)*Y*W^8
  linarith only [h₃,hu,hComb,herr,show (x:ℝ)≤Y by exact_mod_cast hY,mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg Y)]


private noncomputable def chenSmallRows (X b : ℕ) (n : ℕ) : Finset ℕ :=
  (roughChenPrimes (5*b)).filter fun q=>q≤n ∧ n-q∈((Ioc (X-4*b) (X-3*b))∩roughChenPrimes X)

private theorem chen_small_rows_sound {X b n q : ℕ} (hq : q∈chenSmallRows X b n) :
    Nat.mod n 6=4 ∧ ∃ p r : ℕ,chen p ∧ chen r ∧ p+r=n := by
  obtain ⟨hq,hqn,hp⟩ := mem_filter.mp hq
  obtain ⟨_,hr₅,hpr,_⟩ := mem_roughChenPrimes.mp hq
  obtain ⟨_,hp₅,hpp,_⟩ := mem_roughChenPrimes.mp (mem_inter.mp hp).2
  refine ⟨?_,q,n-q,hpr,hpp,by omega⟩
  rw [natMod_library] at hr₅ hp₅ ⊢;omega

private theorem chen_smaller_rows_moment : ∃ C : ℝ,0<C ∧ ∀ᶠ b : ℕ in atTop,
    ∀ X H : ℕ,10*b≤X → X≤H^2 → H≤X →
    (∑n∈Icc X (X+H),(((chenSmallRows X b n).card:ℝ)*(Real.log ((5*b:ℕ):ℝ))^4)^2)≤C*H*((5*b:ℕ):ℝ)^2 := by
  classical
  obtain ⟨C,hC,hcut⟩ := chen_short_fiber_at_power_cutoff
  obtain ⟨D,hD,hm⟩ := four_root_moment
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hcut.and hm)
  refine ⟨D*C^2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (max T 4)] with b hb
  intro X H hX hH hHX
  let y := 5*b
  let z := Nat.nthRoot 8192 y
  have hyX : y≤X := by dsimp [y];omega
  obtain ⟨_,hzhalf,hcut,hcap⟩ := (hT y (by dsimp [y];omega)).1
  have hcutX : z<Taske724d7d203de1af512de02c5_z X := hcut.trans_le
    (Nat.ceil_mono (Real.rpow_le_rpow (Nat.cast_nonneg y) (by exact_mod_cast hyX) (by norm_num)))
  let W (n : ℕ) := primeFactorWeight (2*n*(n+2)*(n+4))
  let f (n : ℕ) := ((chenSmallRows X b n).card:ℝ)*(Real.log (y:ℝ))^4
  have hpt (n : ℕ) (_ : n∈Icc X (X+H)) : (f n)^2≤(C*(y:ℝ))^2*(W n)^16 := by
    by_cases hg : 0<(chenSmallRows X b n).card
    · obtain ⟨r,hr⟩ := card_pos.mp hg
      have hsub : chenSmallRows X b n⊆(range (y+1)).filter (fun a=>∀p∈Nat.primesLE z,Nat.mod a p∉forbidden n p) := by
        intro q hq
        obtain ⟨hm,hqn,hp⟩ := mem_filter.mp hq
        have hmem := rough_pair_mem_four_form (by omega : q+(n-q)=n)
          (fun l hl=>rough_dyadic_avoids hzhalf hcut hm hl)
          (fun l hl=>rough_dyadic_avoids (by omega) hcutX (mem_inter.mp hp).2 hl)
        have hqmax := (mem_Ioc.mp (mem_roughChenPrimes.mp hm).1).2
        exact mem_filter.mpr ⟨mem_range.mpr (by dsimp only [y];omega),(mem_filter.mp hmem).2⟩
      have hh := (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ).mpr (card_le_card hsub))
        (pow_nonneg (Real.log_natCast_nonneg y) 4)).trans (hcap y le_rfl n (chen_small_rows_sound hr).1)
      have h := pow_le_pow_left₀ (show 0≤f n by dsimp only [f];positivity) hh 2
      simpa only [mul_pow (C*(y:ℝ)) _,←pow_mul,Nat.reduceMul,W] using h
    · change (((chenSmallRows X b n).card:ℝ)*_)^2≤_
      rw [Nat.eq_zero_of_not_pos hg,Nat.cast_zero,zero_mul,zero_pow (by decide)]
      exact mul_nonneg (sq_nonneg _) (pow_nonneg (zero_le_one.trans (factor_weight_one _)) _)
  have hh := sum_le_sum hpt
  rw [←mul_sum] at hh
  have hmo := (hT X (by omega)).2 H hH hHX
  exact hh.trans ((mul_le_mul_of_nonneg_left hmo (sq_nonneg _)).trans_eq (by dsimp only [y,W];ring))

-- Two independent counts in different dyadic ranges give a true first moment.
private theorem chen_smaller_rows_mass (X b H : ℕ) (P : Finset ℕ) (hP : P=(Ioc (X-4*b) (X-3*b))∩roughChenPrimes X)
    (hX : 10*b≤X) (c : ℝ) (hc : 0<c)
    (hfirst : c*b≤(P.card:ℝ)*(Real.log X)^2)
    (hsecond : ∀p∈P,c*H≤(((Ioc (X-p) (X+H-p))∩roughChenPrimes (5*b)).card:ℝ)*(Real.log ((5*b:ℕ):ℝ))^2) :
    c^2*(b:ℝ)*H≤(∑n∈Icc X (X+H),(chenSmallRows X b n).card:ℝ)*(Real.log X)^2*(Real.log ((5*b:ℕ):ℝ))^2 := by
  classical
  let I := Icc X (X+H)
  let R (p : ℕ) := Ioc (X-p) (X+H-p)∩roughChenPrimes (5*b)
  let T := (P×ˢroughChenPrimes (5*b)).filter fun t=>t.1+t.2∈I
  have hpX (p : ℕ) (hp : p∈P) : p≤X := by rw [hP] at hp;have := (mem_Ioc.mp (mem_inter.mp hp).1).2;omega
  have hcard (p : ℕ) (hp : p∈P) : (R p).card≤(T.filter (fun t=>t.1=p)).card := by
    apply card_le_card_of_injOn (fun q : ℕ=>(p,q))
    · intro q hq
      obtain ⟨hint,hm⟩ := mem_inter.mp hq
      have hi := mem_Ioc.mp hint
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hp,hm⟩,mem_Icc.mpr ⟨by change X≤p+q;have := hpX p hp;omega,by change p+q≤X+H;have := hpX p hp;omega⟩⟩,rfl⟩
    · intro _ _ _ _ h;exact Prod.mk.inj h |>.2
  have hrow := (sum_le_sum hcard).trans ((sum_card_fiberwise_eq_card_filter T P Prod.fst).le.trans (card_filter_le ..))
  have hcol (n : ℕ) (hn : n∈I) : (T.filter (fun t=>t.1+t.2=n)).card≤(chenSmallRows X b n).card := by
    apply card_le_card_of_injOn Prod.snd
    · intro t ht
      obtain ⟨hT,hs⟩ := mem_filter.mp ht
      obtain ⟨hp,hq⟩ := mem_product.mp (mem_filter.mp hT).1
      have he : n-t.2=t.1 := by omega
      exact mem_filter.mpr ⟨hq,by omega,he ▸ (hP ▸ hp)⟩
    · rintro ⟨p,q⟩ h ⟨p',q'⟩ h' he
      have h₁ := (mem_filter.mp h).2
      have h₂ := (mem_filter.mp h').2
      change p+q=n at h₁;change p'+q'=n at h₂
      change q=q' at he
      congr 1 <;> omega
  have htot : T.card≤∑n∈I,(chenSmallRows X b n).card := by
    have h := sum_card_fiberwise_eq_card_filter T I (fun t=>t.1+t.2)
    rw [filter_eq_self.mpr (fun t ht=>(mem_filter.mp ht).2)] at h
    exact h.symm.le.trans (sum_le_sum hcol)
  have hn := hrow.trans htot
  have hrs : (∑p∈P,((R p).card:ℝ))≤∑n∈I,((chenSmallRows X b n).card:ℝ) := by exact_mod_cast hn
  have hm := sum_le_sum hsecond
  rw [sum_const,nsmul_eq_mul,←sum_mul] at hm
  let L := (Real.log (X:ℝ))^2
  let L' := (Real.log ((5*b:ℕ):ℝ))^2
  change (P.card:ℝ)*(c*H)≤(∑p∈P,((R p).card:ℝ))*L' at hm
  change c*(b:ℝ)≤(P.card:ℝ)*L at hfirst
  calc _ = (c*b)*(c*H) := by ring
       _ ≤ ((P.card:ℝ)*L)*(c*H) := mul_le_mul_of_nonneg_right hfirst (by positivity)
       _ = ((P.card:ℝ)*(c*H))*L := by ring
       _ ≤ ((∑n∈I,((chenSmallRows X b n).card:ℝ))*L')*L :=
         mul_le_mul_of_nonneg_right (hm.trans (mul_le_mul_of_nonneg_right hrs (sq_nonneg _))) (sq_nonneg _)
       _ = _ := by dsimp only [L,L',I];ring

-- The loss in the support estimate is uniform when the two logarithms are comparable.
private theorem chen_support_from_smaller_rows (X b H : ℕ) (c C : ℝ)
    (hc : 0<c) (hC : 0<C) (hb : 0<b) (hH : 0<H)
    (hlog : Real.log (X:ℝ)≤2*Real.log ((5*b:ℕ):ℝ))
    (hm : c^2*(b:ℝ)*H≤(∑n∈Icc X (X+H),(chenSmallRows X b n).card:ℝ)*(Real.log X)^2*(Real.log ((5*b:ℕ):ℝ))^2)
    (hmom : (∑n∈Icc X (X+H),(((chenSmallRows X b n).card:ℝ)*(Real.log ((5*b:ℕ):ℝ))^4)^2)≤C*H*((5*b:ℕ):ℝ)^2) :
    (c^2/4)^2/(25*C)*(H:ℝ)≤(((Icc X (X+H)).filter (fun n=>Nat.mod n 6=4 ∧ ∃ p q : ℕ,chen p ∧ chen q ∧ p+q=n)).card:ℝ) := by
  classical
  let I := Icc X (X+H)
  let L := Real.log ((5*b:ℕ):ℝ)
  let F (n : ℕ) := ((chenSmallRows X b n).card:ℝ)*L^4
  let G := I.filter (fun n=>(chenSmallRows X b n).Nonempty)
  let g := c^2/4
  have hs : 0≤(∑n∈I,((chenSmallRows X b n).card:ℝ)) := by positivity
  have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.log_natCast_nonneg X) hlog 2) hs) (sq_nonneg L)
  change c^2*(b:ℝ)*H≤(∑n∈I,((chenSmallRows X b n).card:ℝ))*(Real.log X)^2*L^2 at hm
  change (∑n∈I,((chenSmallRows X b n).card:ℝ))*(Real.log X)^2*L^2≤_*_ at ht
  have hmass : g*(b:ℝ)*H≤∑n∈I,F n := by
    simp only [F,←sum_mul]
    dsimp only [g]
    change _≤(∑n∈I,((chenSmallRows X b n).card:ℝ))*L^4
    nlinarith only [hm,ht]
  have he : ∑n∈G,F n=∑n∈I,F n := by
    apply sum_subset (filter_subset _ _)
    intro n hn hnot
    have hh : ¬(chenSmallRows X b n).Nonempty := fun h=>hnot (mem_filter.mpr ⟨hn,h⟩)
    simp only [F,not_nonempty_iff_eq_empty.mp hh,card_empty,Nat.cast_zero,zero_mul]
  rw [←he] at hmass
  have hsub := (sum_le_sum_of_subset_of_nonneg (s:=G) (t:=I) (filter_subset _ _)
    (fun n _ _=>sq_nonneg (F n))).trans hmom
  have hcs := (sq_sum_le_card_mul_sum_sq (s:=G) (f:=F)).trans (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _))
  have hsq := (pow_le_pow_left₀ (show 0≤g*(b:ℝ)*H by dsimp only [g];positivity) hmass 2).trans hcs
  have hG : G⊆(Icc X (X+H)).filter (fun n=>Nat.mod n 6=4 ∧ ∃ p q : ℕ,chen p ∧ chen q ∧ p+q=n) := by
    intro n hn
    obtain ⟨hi,q,hq⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hi,chen_small_rows_sound hq⟩
  apply le_trans _ (Nat.cast_le (α:=ℝ).mpr (card_le_card hG))
  apply le_of_mul_le_mul_right (a:=C*H*((5*b:ℕ):ℝ)^2) _ (by positivity)
  calc _ = (g*(b:ℝ)*H)^2 := by dsimp only [g];push_cast;field_simp [hC.ne'];ring
       _ ≤ _ := hsq

theorem chen_unbalanced_pair_window : ∃ a k : ℝ,0<a ∧ 0<k ∧ ∀ᶠ b : ℕ in atTop,
    ∀ X H : ℕ,10*b≤X → X≤H^2 → H≤b/2 →
      Real.log (X:ℝ)≤2*Real.log ((5*b:ℕ):ℝ) →
      k*X≤(b:ℝ)*(Real.log X)^18 → k*((5*b:ℕ):ℝ)≤(H:ℝ)*(Real.log ((5*b:ℕ):ℝ))^18 →
      a*(H:ℝ)≤(((Icc X (X+H)).filter (fun n=>Nat.mod n 6=4 ∧ ∃ p q : ℕ,chen p ∧ chen q ∧ p+q=n)).card:ℝ) := by
  classical
  obtain ⟨c,k,hc,hk,hcount⟩ := chen_primes_in_log_power_intervals
  obtain ⟨C,hC,hsecond⟩ := chen_smaller_rows_moment
  obtain ⟨T,hT⟩ := eventually_atTop.mp hcount
  refine ⟨(c^2/4)^2/(25*C),k,by positivity,hk,?_⟩
  filter_upwards [hsecond,eventually_ge_atTop (max T 20)] with b hsecond hb
  intro X H hX hH hHb hlog hbig hsmall
  let P := Ioc (X-4*b) (X-3*b)∩roughChenPrimes X
  have h₁ : ((X-3*b:ℕ):ℝ)-((X-4*b:ℕ):ℝ)=b := by
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)];push_cast;ring
  have hfirst := hT X (by omega) (X-4*b) (X-3*b) (by omega) (by omega) (by omega) (h₁ ▸ hbig)
  rw [h₁] at hfirst
  have htwo (p : ℕ) (hp : p∈P) : c*H≤(((Ioc (X-p) (X+H-p))∩roughChenPrimes (5*b)).card:ℝ)*(Real.log ((5*b:ℕ):ℝ))^2 := by
    have hi := mem_Ioc.mp (mem_inter.mp hp).1
    have h₂ : ((X+H-p:ℕ):ℝ)-((X-p:ℕ):ℝ)=H := by
      rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)];push_cast;ring
    have h := hT (5*b) (by omega) (X-p) (X+H-p) (by omega) (by omega) (by omega) (h₂ ▸ hsmall)
    rwa [h₂] at h
  have hm := chen_smaller_rows_mass X b H P rfl hX c hc hfirst htwo
  have hHp : 0<H := by
    by_contra! he
    have hh : H=0 := by omega
    rw [hh] at hH
    norm_num at hH
    omega
  exact chen_support_from_smaller_rows X b H c C hc hC (by omega) hHp hlog hm (hsecond X H hX hH (by omega))

private theorem chen_unbalanced_scale_parameters (k : ℝ) (hk : 1≤k) (T : ℕ) :
    ∀ᶠ X : ℕ in atTop,∃ b : ℕ,T≤b ∧ 10*b≤X ∧
    Real.log (X:ℝ)≤2*Real.log ((5*b:ℕ):ℝ) ∧ k*X≤(b:ℝ)*(Real.log X)^18 ∧
    ∀ H : ℕ, (10*2^18*k^2)*(X:ℝ)≤(H:ℝ)*(Real.log X)^36 →
      k*((5*b:ℕ):ℝ)≤(H:ℝ)*(Real.log ((5*b:ℕ):ℝ))^18 := by
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (20*k)
  filter_upwards [hlog,eventually_ge_atTop ((T+2)^2),
    Taske724d7d203de1af512de02c5_conv_bv_aux_logpow (1/2) 18 (by norm_num)] with X hlog hXT hsmall
  rw [show (18:ℝ)=((18:ℕ):ℝ) by norm_num,Real.rpow_natCast,←Real.sqrt_eq_rpow] at hsmall
  let L := Real.log (X:ℝ)
  let w := k*(X:ℝ)/L^18
  let b := ⌈w⌉₊
  have hXT' : (T+2:ℝ)^2≤(X:ℝ) := by exact_mod_cast hXT
  have hL : 1≤L := by change 20*k≤L at hlog;linarith
  have hLp : 0<L^18 := pow_pos (by linarith) _
  have hx : 0<(X:ℝ) := by nlinarith only [hXT',Nat.cast_nonneg T (α:=ℝ),sq_nonneg (T:ℝ)]
  have hs := Real.sq_sqrt hx.le
  have hsw : Real.sqrt (X:ℝ)≤w := by
    apply (le_div_iff₀ hLp).mpr
    calc _ ≤ Real.sqrt (X:ℝ)*Real.sqrt (X:ℝ) := mul_le_mul_of_nonneg_left hsmall (Real.sqrt_nonneg _)
         _ = (X:ℝ) := by nlinarith only [hs]
         _ ≤ _ := le_mul_of_one_le_left hx.le hk
  have ht : (T+2:ℝ)≤Real.sqrt (X:ℝ) := (Real.le_sqrt (by positivity) hx.le).mpr hXT'
  have hbℓ : w≤(b:ℝ) := Nat.le_ceil _
  have hwb : (b:ℝ)≤2*w := (Nat.ceil_lt_add_one (by linarith : 0≤w)).le.trans (by linarith)
  have hbT : T≤b := by exact_mod_cast (show (T:ℝ)≤b by linarith)
  have hbase : k*(X:ℝ)≤(b:ℝ)*L^18 := (div_le_iff₀ hLp).mp hbℓ
  have hupper : (b:ℝ)*L^18≤2*k*X := by
    have h := mul_le_mul_of_nonneg_right hwb hLp.le
    dsimp only [w] at h
    field_simp [hLp.ne'] at h ⊢
    linarith only [h]
  have hLlarge : 20*k≤L^18 := by
    calc _ ≤ L := hlog
         _ = L*1 := by ring
         _ ≤ L*L^17 := mul_le_mul_of_nonneg_left (one_le_pow₀ hL) (by linarith)
         _ = _ := by ring
  have hbX : 10*b≤X := by
    have h := (mul_le_mul_of_nonneg_left hLlarge (Nat.cast_nonneg b)).trans hupper
    have hr : (10*(b:ℝ))*k≤(X:ℝ)*k := by linarith only [h]
    exact_mod_cast (le_of_mul_le_mul_right hr (by linarith : 0<k))
  have hlogs : L≤2*Real.log ((5*b:ℕ):ℝ) := by
    have hbs : Real.sqrt (X:ℝ)≤((5*b:ℕ):ℝ) := by push_cast;linarith only [hsw,hbℓ,Nat.cast_nonneg b (α:=ℝ)]
    have hl := Real.log_le_log hx ((Real.sqrt_le_iff).mp hbs).2
    rwa [Real.log_pow,Nat.cast_ofNat] at hl
  refine ⟨b,hbT,hbX,hlogs,hbase,?_⟩
  intro H hH
  let S := Real.log ((5*b:ℕ):ℝ)
  have hh := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.log_natCast_nonneg X) hlogs 18) (Nat.cast_nonneg H)
  change (H:ℝ)*L^18≤(H:ℝ)*(2*S)^18 at hh
  have hpow : L^18*L^18=L^36 := by ring
  have h₁ : 10*2^18*k^2*(X:ℝ)≤(H:ℝ)*L^18*L^18 := by rw [mul_assoc (H:ℝ),hpow];exact hH
  have h₃ := mul_le_mul_of_nonneg_left hupper (show 0≤5*2^18*k by positivity)
  rw [mul_pow] at hh
  have h₄ := mul_le_mul_of_nonneg_right hh hLp.le
  have hcompare : (k*(5*(b:ℝ)))*L^18*2^18≤((H:ℝ)*S^18)*L^18*2^18 := by
    linarith only [h₁,h₃,h₄]
  have h' := le_of_mul_le_mul_right hcompare (by positivity : 0<(2:ℝ)^18)
  simpa only [Nat.cast_mul,Nat.cast_ofNat,S] using le_of_mul_le_mul_right h' hLp

theorem chen_positive_in_log_power_thirtysix_windows : ∃ c K : ℝ,0<c ∧ 0<K ∧ ∀ᶠ X : ℕ in atTop,
    ∀ H : ℕ,X≤H^2 → H≤X → K*(X:ℝ)≤(H:ℝ)*(Real.log X)^36 →
      c*(H:ℝ)≤(((Icc X (X+H)).filter (fun n=>Nat.mod n 6=4 ∧ ∃ p q : ℕ,chen p ∧ chen q ∧ p+q=n)).card:ℝ) := by
  obtain ⟨a,k,ha,hk,hnarrow⟩ := chen_unbalanced_pair_window
  obtain ⟨d,J,hd,hJ,hwide⟩ := chen_positive_in_log_power_windows
  obtain ⟨T,hT⟩ := eventually_atTop.mp hnarrow
  let k' := max 1 (max k (2*J))
  have h₁ : 1≤k' := le_max_left ..
  have h₂ : k≤k' := (le_max_left ..).trans (le_max_right ..)
  have h₃ : 2*J≤k' := (le_max_right ..).trans (le_max_right ..)
  have hk' : 0<k' := by linarith
  refine ⟨min a d,10*2^18*k'^2,lt_min ha hd,by positivity,?_⟩
  filter_upwards [chen_unbalanced_scale_parameters k' h₁ T,hwide] with X hx hwide
  obtain ⟨b,hb,hbX,hl,hbig,hs⟩ := hx
  intro H hH hHX hsize
  by_cases hn : H≤b/2
  · exact (mul_le_mul_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg H)).trans
      (hT b hb X H hbX hH hn hl ((mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg X)).trans hbig)
        ((mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg _)).trans (hs H hsize)))
  · have hbH : (b:ℝ)≤2*H := by exact_mod_cast (show b≤2*H by omega)
    have hJX := (mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg X)).trans hbig
    have h := mul_le_mul_of_nonneg_right hbH (pow_nonneg (Real.log_natCast_nonneg X) 18)
    exact (mul_le_mul_of_nonneg_right (min_le_right ..) (Nat.cast_nonneg H)).trans
      (hwide H hH hHX (by linarith only [hJX,h]))

theorem chen_log_power_thirtysix_window_exceptions : ∃ η K : ℝ, 0<η ∧ 0<K ∧ ∀ᶠ X : ℕ in atTop,
    ∀ H : ℕ, X≤H^2 → H≤X → K*X≤(H:ℝ)*(Real.log X)^36 →
      ((exceptions X H).card:ℝ)≤(1/6-η)*(H:ℝ) := by
  classical
  obtain ⟨c,K,hc,hK,h⟩ := chen_positive_in_log_power_thirtysix_windows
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


/-- Conditions on an individual ordered pair used by the four-form sieve.
The large summand may lie in a different dyadic range from the small one. -/
def ChenSievedTrueRow (Y n q : ℕ) : Prop :=
  q≤Y ∧ q≤n ∧ Nat.mod n 6=4 ∧ chen q ∧ chen (n-q) ∧
    ∀l∈Nat.primesLE (Nat.nthRoot 8192 Y),(¬l∣q ∧ ¬l∣q+2) ∧ (¬l∣(n-q) ∧ ¬l∣(n-q)+2)

/-- The conditions actually used by the four-form upper sieve. -/
def ChenSievedRow (Y n q : ℕ) : Prop :=
  q≤Y ∧ q≤n ∧ Nat.mod n 6=4 ∧
    ∀l∈Nat.primesLE (Nat.nthRoot 8192 Y),(¬l∣q ∧ ¬l∣q+2) ∧ (¬l∣(n-q) ∧ ¬l∣(n-q)+2)

theorem ChenSievedTrueRow.sieved {Y n q : ℕ} (h : ChenSievedTrueRow Y n q) : ChenSievedRow Y n q :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2.2⟩

theorem chen_two_scale_rough_rows_second_moment : ∃ C : ℝ, 0<C ∧ ∀ᶠ Y : ℕ in atTop,
    ∀ X H : ℕ,Y≤X → X≤H^2 → H≤X → ∀ R : ℕ→Finset ℕ,
      (∀n∈Icc X (X+H),∀q∈R n,ChenSievedRow Y n q) →
      (∑n∈Icc X (X+H),(((R n).card:ℝ)*(Real.log (Y:ℝ))^4)^2)≤C*H*(Y:ℝ)^2 := by
  classical
  obtain ⟨C,hC,hcut⟩ := chen_short_fiber_at_power_cutoff
  obtain ⟨D,hD,hm⟩ := four_root_moment
  obtain ⟨T,hT⟩ := eventually_atTop.mp hm
  refine ⟨D*C^2,by positivity,?_⟩
  filter_upwards [hcut,eventually_ge_atTop T] with Y hcap hY
  intro X H hYX hH hHX R hR
  let z := Nat.nthRoot 8192 Y
  let W (n : ℕ) := primeFactorWeight (2*n*(n+2)*(n+4))
  let f (n : ℕ) := ((R n).card:ℝ)*(Real.log (Y:ℝ))^4
  obtain ⟨_,_,_,hcap⟩ := hcap
  have hpt (n : ℕ) (hn : n∈Icc X (X+H)) : (f n)^2≤(C*(Y:ℝ))^2*(W n)^16 := by
    by_cases hg : (R n).Nonempty
    · obtain ⟨r,hr⟩ := hg
      have hsub : R n⊆(range (Y+1)).filter (fun q=>∀p∈Nat.primesLE z,Nat.mod q p∉forbidden n p) := by
        intro q hq
        obtain ⟨hy,hqn,_,havoid⟩ := hR n hn q hq
        have hh := rough_pair_mem_four_form (by omega : q+(n-q)=n)
          (fun l hl=>(havoid l hl).1) (fun l hl=>(havoid l hl).2)
        exact mem_filter.mpr ⟨mem_range.mpr (by omega),(mem_filter.mp hh).2⟩
      have hh := (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ).mpr (card_le_card hsub))
        (pow_nonneg (Real.log_natCast_nonneg Y) 4)).trans (hcap Y le_rfl n (hR n hn r hr).2.2.1)
      have h := pow_le_pow_left₀ (show 0≤f n by dsimp only [f];positivity) hh 2
      simpa only [mul_pow (C*(Y:ℝ)) _,←pow_mul,Nat.reduceMul,W] using h
    · simp only [f,not_nonempty_iff_eq_empty.mp hg,card_empty,Nat.cast_zero,zero_mul,zero_pow (by decide : 2≠0)]
      exact mul_nonneg (sq_nonneg _) (pow_nonneg (zero_le_one.trans (factor_weight_one _)) _)
  have hh := sum_le_sum hpt
  rw [←mul_sum] at hh
  have hmo := hT X (hY.trans hYX) H hH hHX
  exact hh.trans ((mul_le_mul_of_nonneg_left hmo (sq_nonneg _)).trans_eq (by ring))

theorem chen_two_scale_true_rows_second_moment : ∃ C : ℝ, 0<C ∧ ∀ᶠ Y : ℕ in atTop,
    ∀ X H : ℕ,Y≤X → X≤H^2 → H≤X → ∀ R : ℕ→Finset ℕ,
      (∀n∈Icc X (X+H),∀q∈R n,ChenSievedTrueRow Y n q) →
      (∑n∈Icc X (X+H),(((R n).card:ℝ)*(Real.log (Y:ℝ))^4)^2)≤C*H*(Y:ℝ)^2 := by
  obtain ⟨C,hC,h⟩ := chen_two_scale_rough_rows_second_moment
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with Y hh
  intro X H hYX hH hHX R hR
  exact hh X H hYX hH hHX R (fun n hn q hq => (hR n hn q hq).sieved)

/-- A mass bound on arbitrary sifted rows gives a lower bound on the number of nonempty rows. -/
theorem chen_two_scale_distinct_of_rough_mass : ∃ C : ℝ, 0<C ∧ ∀ᶠ Y : ℕ in atTop,
    ∀ X H : ℕ,Y≤X → X≤H^2 → H≤X → ∀ R : ℕ→Finset ℕ,
      (∀n∈Icc X (X+H),∀q∈R n,ChenSievedRow Y n q) → ∀ c : ℝ,0<c →
      c*(Y:ℝ)*H≤∑n∈Icc X (X+H),((R n).card:ℝ)*(Real.log (Y:ℝ))^4 →
      c^2/C*(H:ℝ)≤(((Icc X (X+H)).filter (fun n=>(R n).Nonempty)).card:ℝ) := by
  classical
  obtain ⟨C,hC,h⟩ := chen_two_scale_rough_rows_second_moment
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with Y h hY
  intro X H hYX hH hHX R hR c hc hmass
  let I := Icc X (X+H)
  let G := I.filter (fun n=>(R n).Nonempty)
  let F (n : ℕ) := ((R n).card:ℝ)*(Real.log (Y:ℝ))^4
  have he : ∑n∈G,F n=∑n∈I,F n := by
    apply sum_subset (filter_subset _ _)
    intro n hn hnot
    have hh : ¬(R n).Nonempty := fun h'=>hnot (mem_filter.mpr ⟨hn,h'⟩)
    simp only [F,not_nonempty_iff_eq_empty.mp hh,card_empty,Nat.cast_zero,zero_mul]
  change c*(Y:ℝ)*H≤∑n∈I,F n at hmass
  rw [←he] at hmass
  have hsub := (sum_le_sum_of_subset_of_nonneg (s:=G) (t:=I) (filter_subset _ _)
    (fun n _ _=>sq_nonneg (F n))).trans (h X H hYX hH hHX R hR)
  have hcs := (sq_sum_le_card_mul_sum_sq (s:=G) (f:=F)).trans (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _))
  have hsq := (pow_le_pow_left₀ (show 0≤c*(Y:ℝ)*H by positivity) hmass 2).trans hcs
  have hHp : 0<H := by
    by_contra! he
    have hh : H=0 := by omega
    rw [hh] at hH
    norm_num at hH
    omega
  change c^2/C*(H:ℝ)≤(G.card:ℝ)
  apply le_of_mul_le_mul_right (a:=C*H*(Y:ℝ)^2) _ (by positivity)
  calc _ = (c*(Y:ℝ)*H)^2 := by field_simp [hC.ne'] <;> ring
       _ ≤ _ := hsq

/-- A supplied lower bound for true ordered pairs in a moving target window gives
a positive proportion of distinct targets, uniformly in the size of the small summand. -/
theorem chen_two_scale_distinct_of_mass : ∃ C : ℝ, 0<C ∧ ∀ᶠ Y : ℕ in atTop,
    ∀ X H : ℕ,Y≤X → X≤H^2 → H≤X → ∀ R : ℕ→Finset ℕ,
      (∀n∈Icc X (X+H),∀q∈R n,ChenSievedTrueRow Y n q) → ∀ c : ℝ,0<c →
      c*(Y:ℝ)*H≤∑n∈Icc X (X+H),((R n).card:ℝ)*(Real.log (Y:ℝ))^4 →
      c^2/C*(H:ℝ)≤(((Icc X (X+H)).filter (fun n=>Nat.mod n 6=4 ∧ ∃ p q : ℕ,chen p ∧ chen q ∧ p+q=n)).card:ℝ) := by
  classical
  obtain ⟨C,hC,h⟩ := chen_two_scale_distinct_of_rough_mass
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with Y hh
  intro X H hYX hH hHX R hR c hc hmass
  apply (hh X H hYX hH hHX R (fun n hn q hq => (hR n hn q hq).sieved) c hc hmass).trans
  apply Nat.cast_le.mpr (card_le_card ?_)
  intro n hn
  obtain ⟨hi,q,hq⟩ := mem_filter.mp hn
  obtain ⟨_,hqn,h₁,h₂,h₃,_⟩ := hR n hi q hq
  exact mem_filter.mpr ⟨hi,h₁,q,n-q,h₂,h₃,by omega⟩

/-- The small summands of the prescribed ordered pairs whose sum is `n`. -/
noncomputable def chenTwoScalePairRow (P : Finset ℕ) (Q : ℕ→Finset ℕ) (Y n : ℕ) : Finset ℕ :=
  (range (Y+1)).filter (fun q=>q≤n ∧ n-q∈P ∧ q∈Q (n-q))

theorem chen_two_scale_pair_row_source {P : Finset ℕ} {Q : ℕ→Finset ℕ} {Y n q : ℕ}
    (h : q∈chenTwoScalePairRow P Q Y n) : ∃ p∈P, q∈Q p ∧ p+q=n := by
  obtain ⟨_,hqn,hp,hq⟩ := mem_filter.mp h
  exact ⟨n-q,hp,hq,Nat.sub_add_cancel hqn⟩

/-- Summing by the target counts every prescribed ordered pair exactly once. -/
theorem chen_two_scale_pair_rows_count (P : Finset ℕ) (Q : ℕ→Finset ℕ) (Y X H : ℕ)
    (h : ∀p∈P,∀q∈Q p, p+q∈Icc X (X+H) ∧ q≤Y) :
    (∑p∈P,(Q p).card) = ∑n∈Icc X (X+H),(chenTwoScalePairRow P Q Y n).card := by
  classical
  let T := P.sigma Q
  let g (t : Σ _ : ℕ, ℕ) := t.1+t.2
  have he (n : ℕ) : (T.filter (fun t=>g t=n)).card=(chenTwoScalePairRow P Q Y n).card := by
    apply card_bij (fun t _=>t.2)
    · rintro ⟨p,q⟩ ht
      obtain ⟨ht,hs⟩ := mem_filter.mp ht
      obtain ⟨hp,hq⟩ := mem_sigma.mp ht
      change p+q=n at hs
      have hsub : n-q=p := by omega
      change q∈chenTwoScalePairRow P Q Y n
      apply mem_filter.mpr
      exact ⟨mem_range.mpr (Nat.lt_succ_of_le (h p hp q hq).2),by omega,hsub ▸ hp,hsub ▸ hq⟩
    · rintro ⟨p,q⟩ h₁ ⟨r,s⟩ h₂ hh
      have e₁ := (mem_filter.mp h₁).2
      have e₂ := (mem_filter.mp h₂).2
      change p+q=n at e₁; change r+s=n at e₂; change q=s at hh
      subst s
      have : p=r := by omega
      subst r
      rfl
    · intro q hq
      obtain ⟨p,hp,hq,he⟩ := chen_two_scale_pair_row_source hq
      exact ⟨⟨p,q⟩,mem_filter.mpr ⟨mem_sigma.mpr ⟨hp,hq⟩,he⟩,rfl⟩
  have hsum := sum_card_fiberwise_eq_card_filter T (Icc X (X+H)) g
  have hmap : ∀t∈T, g t∈Icc X (X+H) := by
    rintro ⟨p,q⟩ ht
    obtain ⟨hp,hq⟩ := mem_sigma.mp ht
    exact (h p hp q hq).1
  rw [filter_eq_self.mpr hmap] at hsum
  calc
    (∑p∈P,(Q p).card) = T.card := (card_sigma P Q).symm
    _ = ∑n∈Icc X (X+H),(T.filter (fun t=>g t=n)).card := hsum.symm
    _ = _ := sum_congr rfl (fun n _ => he n)

private theorem chen_two_scale_mass_rows (P : Finset ℕ) (Q : ℕ→Finset ℕ) (Y X H : ℕ)
    (h : ∀p∈P,∀q∈Q p,p+q∈Icc X (X+H) ∧ ChenSievedTrueRow Y (p+q) q) :
    ∃ R : ℕ→Finset ℕ,(∀n∈Icc X (X+H),∀q∈R n,ChenSievedTrueRow Y n q) ∧
      (∑p∈P,(Q p).card) ≤ ∑n∈Icc X (X+H),(R n).card := by
  refine ⟨chenTwoScalePairRow P Q Y,?_,?_⟩
  · intro n _ q hq
    obtain ⟨p,hp,hm,he⟩ := chen_two_scale_pair_row_source hq
    rw [← he]
    exact (h p hp q hm).2
  · exact (chen_two_scale_pair_rows_count P Q Y X H (fun p hp q hq =>
      ⟨(h p hp q hq).1,(h p hp q hq).2.1⟩)).le

theorem chen_two_scale_distinct_of_single_counts : ∃ C : ℝ, 0<C ∧ ∀ᶠ Y : ℕ in atTop,
    ∀ X H : ℕ,Y≤X → X≤H^2 → H≤X → ∀ (P : Finset ℕ) (Q : ℕ→Finset ℕ),
      (∀p∈P,∀q∈Q p,p+q∈Icc X (X+H) ∧ ChenSievedTrueRow Y (p+q) q) →
      ∀ u v : ℝ,0<u → 0<v → u*(Y:ℝ)≤(P.card:ℝ)*(Real.log Y)^2 →
      (∀p∈P,v*(H:ℝ)≤((Q p).card:ℝ)*(Real.log Y)^2) →
      (u*v)^2/C*(H:ℝ)≤(((Icc X (X+H)).filter (fun n=>Nat.mod n 6=4 ∧ ∃ p q : ℕ,chen p ∧ chen q ∧ p+q=n)).card:ℝ) := by
  classical
  obtain ⟨C,hC,h⟩ := chen_two_scale_distinct_of_mass
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with Y h
  intro X H hY hH hHX P Q hPQ u v hu hv hfirst hsecond
  obtain ⟨R,hR,hm⟩ := chen_two_scale_mass_rows P Q Y X H hPQ
  apply h X H hY hH hHX R hR (u*v) (mul_pos hu hv)
  let L := Real.log (Y:ℝ)
  have hm' : (∑p∈P,((Q p).card:ℝ)) ≤ ∑n∈Icc X (X+H),((R n).card:ℝ) := by exact_mod_cast hm
  have hs := sum_le_sum hsecond
  rw [sum_const,nsmul_eq_mul,←sum_mul] at hs
  rw [←sum_mul]
  calc _ = (u*Y)*(v*H) := by ring
       _ ≤ ((P.card:ℝ)*L^2)*(v*H) := mul_le_mul_of_nonneg_right hfirst (by positivity)
       _ = ((P.card:ℝ)*(v*H))*L^2 := by ring
       _ ≤ ((∑n∈Icc X (X+H),((R n).card:ℝ))*L^2)*L^2 :=
         mul_le_mul_of_nonneg_right (hs.trans (mul_le_mul_of_nonneg_right hm' (sq_nonneg _))) (sq_nonneg _)
       _ = _ := by dsimp only [L];ring

-- One-sided finite maximal inequality. Its exceptional set works at all lengths.
private theorem chen_one_sided_maximal (D S : Finset ℕ) (a : ℝ) (ha : 0≤a)
    (h : ∀ x∈D,∃ y : ℕ,x≤y ∧ a*((y+1-x:ℕ):ℝ)≤((Icc x y∩S).card:ℝ)) :
    a*(D.card:ℝ)≤(S.card:ℝ) := by
  classical
  induction D using Finset.strongInduction generalizing S with
  | H D ih =>
    by_cases hD : D.Nonempty
    · let x := D.min' hD
      have hx : x∈D := min'_mem _ _
      obtain ⟨y,hxy,hm⟩ := h x hx
      let A := D.filter (fun d=>d≤y)
      let B := D.filter (fun d=>¬d≤y)
      let I := Icc x y
      have hB : B⊂D := filter_ssubset.mpr ⟨x,hx,not_not.mpr hxy⟩
      have hrest (z : ℕ) (hz : z∈B) : ∃ u : ℕ,z≤u ∧ a*((u+1-z:ℕ):ℝ)≤((Icc z u∩(S\I)).card:ℝ) := by
        obtain ⟨hzD,hzy⟩ := mem_filter.mp hz
        obtain ⟨u,hzu,hs⟩ := h z hzD
        have he : Icc z u ∩ (S\I)=Icc z u∩S := by
          ext n
          constructor
          · intro hn;obtain ⟨hi,hs'⟩ := mem_inter.mp hn;exact mem_inter.mpr ⟨hi,(mem_sdiff.mp hs').1⟩
          · intro hn
            obtain ⟨hi,hs'⟩ := mem_inter.mp hn
            exact mem_inter.mpr ⟨hi,mem_sdiff.mpr ⟨hs',fun h₁=>by have := (mem_Icc.mp hi).1;have := (mem_Icc.mp h₁).2;omega⟩⟩
        exact ⟨u,hzu,he ▸ hs⟩
      have hi := ih B hB (S\I) hrest
      have hA : A⊆I := fun n hn=>mem_Icc.mpr ⟨min'_le D n (mem_filter.mp hn).1,(mem_filter.mp hn).2⟩
      have hmass := (mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ).mpr (card_le_card hA)) ha)
      change a*(A.card:ℝ)≤a*((Icc x y).card:ℝ) at hmass
      rw [Nat.card_Icc] at hmass
      have hd : (A.card:ℝ)+(B.card:ℝ)=D.card := by exact_mod_cast card_filter_add_card_filter_not (s:=D) (fun d=>d≤y)
      have hs : ((S\I).card:ℝ)+((I∩S).card:ℝ)=S.card := by
        exact_mod_cast (show (S\I).card+(I∩S).card=S.card by rw [inter_comm I S];exact card_sdiff_add_card_inter _ _)
      change a*((y+1-x:ℕ):ℝ)≤((I∩S).card:ℝ) at hm
      rw [←hd,mul_add,←hs]
      exact (add_le_add (hmass.trans hm) hi).trans_eq (add_comm ..)
    · simp [not_nonempty_iff_eq_empty.mp hD]

theorem chen_exceptional_starts_all_lengths (X : ℕ) (a : ℝ) (ha : 0≤a) :
    let D := (Icc X (2*X)).filter (fun y=>∃ H≤X,a*((H+1:ℕ):ℝ)≤((exceptions y H).card:ℝ))
    a*(D.card:ℝ)≤((exceptions 0 (3*X)).card:ℝ) := by
  classical
  intro D
  apply chen_one_sided_maximal D (exceptions 0 (3*X)) a ha
  intro y hy
  obtain ⟨hy, H,hH,hbad⟩ := mem_filter.mp hy
  have hY := (mem_Icc.mp hy).2
  have hsub : exceptions y H ⊆ Icc y (y+H)∩exceptions 0 (3*X) := by
    intro n hn
    obtain ⟨hi,hgood⟩ := mem_filter.mp hn
    have hI := mem_Icc.mp hi
    exact mem_inter.mpr ⟨hi,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hgood⟩⟩
  refine ⟨y+H,by omega,?_⟩
  rw [show y+H+1-y=H+1 by omega]
  exact hbad.trans (Nat.cast_le.mpr (card_le_card hsub))

theorem chen_common_regular_starts_of_global_power (X : ℕ) (hX : 0<X) (η C : ℝ)
    (hglobal : ((exceptions 0 (3*X)).card:ℝ)≤C*(X:ℝ)^(1-η)) :
    ∃ D⊆Icc X (2*X),(D.card:ℝ)≤C*(X:ℝ)^(1-η/2) ∧
      ∀ y∈Icc X (2*X),y∉D → ∀ H≤X,((exceptions y H).card:ℝ)<((H+1:ℕ):ℝ)*(X:ℝ)^(-η/2) := by
  classical
  let a := (X:ℝ)^(-η/2)
  let D := (Icc X (2*X)).filter (fun y=>∃ H≤X,a*((H+1:ℕ):ℝ)≤((exceptions y H).card:ℝ))
  have hx : 0<(X:ℝ) := by exact_mod_cast hX
  have ha : 0<a := Real.rpow_pos_of_pos hx _
  have h := (chen_exceptional_starts_all_lengths X a ha.le).trans hglobal
  refine ⟨D,filter_subset _ _,?_,?_⟩
  · apply le_of_mul_le_mul_left (a:=a) _ ha
    calc _ ≤ C*(X:ℝ)^(1-η) := h
         _ = _ := by dsimp only [a];rw [mul_left_comm,←Real.rpow_add hx];congr 2;ring
  · intro y hy hn H hH
    change _<_*a
    rw [mul_comm _ a]
    exact lt_of_not_ge (fun he=>hn (mem_filter.mpr ⟨hy,H,hH,he⟩))

end
end Conjectures.Goldbach.ChenWindow
