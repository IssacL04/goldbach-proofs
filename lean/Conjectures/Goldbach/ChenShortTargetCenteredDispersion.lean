import Conjectures.Goldbach.ChenShortTargetDispersion
import Batteries.Tactic.OpenPrivate

namespace Conjectures.Goldbach.ChenWindow
open Finset Filter OAI.Problem337
noncomputable section

open private cycle_parseval mod_sample_count from Conjectures.Goldbach.ChenShortTargetWindow

private theorem lag_residue_count (b h T : ℕ) (hb : 0<b) (r : ZMod b) :
    ((range T).filter (fun k : ℕ=>(h:ZMod b)*(k:ZMod b)=r)).card≤T/(b/b.gcd h)+1 := by
  classical
  let q := b/b.gcd h
  let I := (range T).filter (fun k : ℕ=>(h:ZMod b)*(k:ZMod b)=r)
  rw [←card_range (T/q+1)]
  apply card_le_card_of_injOn (fun k=>k/q)
  · intro k hk; exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hk).1).le))
  · intro i hi j hj he
    have hz := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    have hm : h*i ≡ h*j [MOD b] := (ZMod.natCast_eq_natCast_iff ..).mp (by simpa only [Nat.cast_mul] using hz)
    have hr : i%q=j%q := hm.cancel_left_div_gcd hb
    have ha := Nat.mod_add_div i q
    change i/q=j/q at he
    rw [he,hr,Nat.mod_add_div] at ha; exact ha.symm

private theorem lag_inverse_count (b Z : ℕ) [NeZero b] (r : ZMod b) :
    (((range Z).filter (fun a=>a.Coprime b)).filter (fun a : ℕ=>(a:ZMod b)⁻¹=r)).card≤Z/b+1 := by
  classical
  rw [←card_range (Z/b+1)]
  apply card_le_card_of_injOn (fun a=>a/b)
  · intro a ha
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (mem_filter.mp (mem_filter.mp ha).1).1).le))
  · intro a ha c hc he
    have hau := (ZMod.isUnit_iff_coprime ..).mpr (mem_filter.mp (mem_filter.mp ha).1).2
    have hcu := (ZMod.isUnit_iff_coprime ..).mpr (mem_filter.mp (mem_filter.mp hc).1).2
    have hi := (mem_filter.mp ha).2.trans (mem_filter.mp hc).2.symm
    have h₁ := ZMod.inv_mul_of_unit (a:ZMod b) hau
    have h₂ := ZMod.inv_mul_of_unit (c:ZMod b) hcu
    have hz : (a:ZMod b)=(c:ZMod b) := calc
      _ = (a:ZMod b)*((c:ZMod b)⁻¹*c) := by rw [h₂,mul_one]
      _ = (c:ZMod b)*((a:ZMod b)⁻¹*a) := by rw [hi]; ring
      _ = _ := by rw [h₁,mul_one]
    have hr := (ZMod.natCast_eq_natCast_iff' ..).mp hz
    have ha' := Nat.mod_add_div a b
    change a/b=c/b at he; rw [he,hr,Nat.mod_add_div] at ha'; exact ha'.symm

/-- The signed Fourier lag, averaged over the inverse of an actual coprime CRT factor.
The second multiplicity is controlled by the exact period after cancelling the frequency. -/
theorem chen_crt_signed_lag_second_moment (b h Z T : ℕ) [NeZero b] (w : ℕ→ℂ) :
    (∑a∈(range Z).filter (fun a=>a.Coprime b),
      ‖∑k∈range T,ZMod.stdAddChar (-((h:ZMod b)*(k:ZMod b)*(a:ZMod b)⁻¹))*w k‖^2)≤
    ((Z/b+1:ℕ):ℝ)*b*((T/(b/b.gcd h)+1:ℕ):ℝ)*∑k∈range T,‖w k‖^2 := by
  classical
  let I := (range Z).filter (fun a=>a.Coprime b)
  let f (k : ℕ) := (h:ZMod b)*(k:ZMod b)
  let F (r : ZMod b) := (range T).filter (fun k=>f k=r)
  let W (r : ZMod b) := ∑k∈F r,w k
  have hsplit (g : ℕ→ℝ) : (∑r : ZMod b,∑k∈F r,g k)=∑k∈range T,g k :=
    sum_fiberwise_of_maps_to (fun (k : ℕ) (_ : k∈range T)=>mem_univ (f k)) g
  have hrow (a : ℕ) : (∑k∈range T,ZMod.stdAddChar (-((h:ZMod b)*(k:ZMod b)*(a:ZMod b)⁻¹))*w k)=ZMod.dft W (a:ZMod b)⁻¹ := by
    simp only [ZMod.dft_apply,smul_eq_mul,W,mul_sum]
    rw [←sum_fiberwise_of_maps_to (t:=(univ:Finset (ZMod b))) (g:=f) (fun (k : ℕ) (_ : k∈range T)=>mem_univ (f k))]
    apply sum_congr rfl; intro r _; apply sum_congr rfl; intro k hk
    change ZMod.stdAddChar (-(f k*(a:ZMod b)⁻¹))*w k=_
    rw [(mem_filter.mp hk).2]
  have hcoeff (r : ZMod b) : ‖W r‖^2≤((T/(b/b.gcd h)+1:ℕ):ℝ)*∑k∈F r,‖w k‖^2 := by
    have hc := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le (F r) w) 2).trans sq_sum_le_card_mul_sum_sq
    have hcount : (F r).card≤T/(b/b.gcd h)+1 := lag_residue_count b h T (NeZero.pos b) r
    exact hc.trans (mul_le_mul_of_nonneg_right ((Nat.cast_le (α:=ℝ)).mpr hcount) (sum_nonneg fun _ _=>sq_nonneg _))
  have hc := sum_le_sum (s:=univ) (fun r _=>hcoeff r)
  rw [←mul_sum,hsplit] at hc
  have hs (r : ZMod b) :
      (∑a∈I.filter (fun a : ℕ=>(a:ZMod b)⁻¹=r),‖ZMod.dft W (a:ZMod b)⁻¹‖^2)≤((Z/b+1:ℕ):ℝ)*‖ZMod.dft W r‖^2 := by
    calc _ = ∑_a∈I.filter (fun a : ℕ=>(a:ZMod b)⁻¹=r),‖ZMod.dft W r‖^2 := sum_congr rfl fun a ha=>by rw [(mem_filter.mp ha).2]
         _ = ((I.filter (fun a : ℕ=>(a:ZMod b)⁻¹=r)).card:ℝ)*‖ZMod.dft W r‖^2 := by simp only [sum_const,nsmul_eq_mul]
         _ ≤ _ := mul_le_mul_of_nonneg_right ((Nat.cast_le (α:=ℝ)).mpr (lag_inverse_count b Z r)) (sq_nonneg _)
  have hs' := sum_le_sum (s:=univ) (fun r _=>hs r)
  rw [sum_fiberwise_of_maps_to (fun (a : ℕ) (_ : a∈I)=>mem_univ ((a:ZMod b)⁻¹)),←mul_sum,cycle_parseval] at hs'
  simp_rw [hrow]
  apply hs'.trans
  calc _ ≤ ((Z/b+1:ℕ):ℝ)*(b*(((T/(b/b.gcd h)+1:ℕ):ℝ)*∑k∈range T,‖w k‖^2)) := by gcongr
       _ = _ := by ring

#print axioms chen_crt_signed_lag_second_moment

open private reciprocal_gcd_sum from Conjectures.Goldbach.ChenShortTargetDispersion

noncomputable def chenCrtLagEndpoint (b h a T : ℕ) (w : ℕ→ℂ) : ℂ :=
  if hb : b=0 then 0 else
    letI : NeZero b:=⟨hb⟩
    ∑k∈range T,ZMod.stdAddChar (-((h:ZMod b)*(k:ZMod b)*(a:ZMod b)⁻¹))*w k

/-- A whole dyadic block of reduced CRT factors. Coefficients may vary with
the Fourier frequency and the surviving modulus. -/
theorem chen_crt_pair_signed_lag_energy (Z T h : ℕ) (hZ : 0<Z) (hh : 0<h)
    (w : ℕ→ℕ→ℂ) (Q : ℝ) (hQ : 0≤Q) (hw : ∀b∈Icc Z (2*Z),∑k∈range T,‖w b k‖^2≤Q) :
    (∑b∈Icc Z (2*Z),∑a∈(range (2*Z)).filter (fun a=>a.Coprime b),
      ‖chenCrtLagEndpoint b h a T (w b)‖^2)≤3*((2*Z:ℝ)^2+T*(2*Z)*(h.divisors.card:ℝ))*Q := by
  classical
  have hrow (b : ℕ) (hb : b∈Icc Z (2*Z)) : (∑a∈(range (2*Z)).filter (fun a=>a.Coprime b),
      ‖chenCrtLagEndpoint b h a T (w b)‖^2)≤3*((b:ℝ)+T*(b.gcd h:ℕ))*Q := by
    have hb₀ := hZ.trans_le (mem_Icc.mp hb).1
    letI : NeZero b:=⟨hb₀.ne'⟩
    have hle := chen_crt_signed_lag_second_moment b h (2*Z) T (w b)
    simp only [chenCrtLagEndpoint,dif_neg hb₀.ne']
    have hbZ : (2*Z)/b+1≤3 := by
      have hdiv : 2*Z/b≤2*Z/Z := Nat.div_le_div_left (mem_Icc.mp hb).1 hZ
      rw [Nat.mul_div_cancel _ hZ] at hdiv; omega
    have hg := Nat.div_mul_cancel (Nat.gcd_dvd_left b h)
    have hd := Nat.div_mul_le_self T (b/b.gcd h)
    have hsize : b*(T/(b/b.gcd h)+1)≤b+T*b.gcd h := by
      rw [Nat.mul_add,Nat.mul_one,Nat.add_comm b _]
      apply Nat.add_le_add_right
      calc _ = (T/(b/b.gcd h)*(b/b.gcd h))*b.gcd h := by rw [Nat.mul_assoc,hg,Nat.mul_comm]
           _ ≤ _ := Nat.mul_le_mul_right _ hd
    apply hle.trans
    calc _ = (((2*Z/b+1:ℕ):ℝ) * ((b*(T/(b/b.gcd h)+1):ℕ):ℝ))*(∑k∈range T,‖w b k‖^2) := by push_cast; ring
         _ ≤ _ := by
           apply mul_le_mul _ (hw b hb) (by positivity) (by positivity)
           apply mul_le_mul (by exact_mod_cast hbZ) (by exact_mod_cast hsize) (by positivity) (by norm_num)
  have hs : Icc Z (2*Z)⊆Ioc 0 (2*Z) := by intro b hb; obtain ⟨hl,hr⟩:=mem_Icc.mp hb; exact mem_Ioc.mpr ⟨hZ.trans_le hl,hr⟩
  have hg : (∑b∈Icc Z (2*Z), b.gcd h)≤h.divisors.card*(2*Z) :=
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _=>Nat.zero_le _)).trans (reciprocal_gcd_sum (2*Z) h hh)
  have h₁ : (∑b∈Icc Z (2*Z),b)≤(2*Z)^2 := calc
    _ ≤ ∑_b∈Ioc 0 (2*Z),2*Z := (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _=>Nat.zero_le _)).trans (sum_le_sum fun b hb=>(mem_Ioc.mp hb).2)
    _ = _ := by simp [sq]
  apply (sum_le_sum hrow).trans
  rw [←sum_mul,←mul_sum,sum_add_distrib,←mul_sum]
  have hbr : (∑b∈Icc Z (2*Z),(b:ℝ))≤(2*(Z:ℝ))^2 := by simpa only [Nat.cast_sum,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] using (Nat.cast_le (α:=ℝ)).mpr h₁
  have hgr : (∑b∈Icc Z (2*Z), (b.gcd h:ℝ))≤h.divisors.card*(2*Z:ℝ) := by exact_mod_cast hg
  apply mul_le_mul_of_nonneg_right _ hQ
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add hbr
  exact (mul_le_mul_of_nonneg_left hgr (Nat.cast_nonneg (α:=ℝ) T)).trans_eq (by ring)

#print axioms chen_crt_pair_signed_lag_energy

open private multiple_lags from Conjectures.Goldbach.ChenShortTargetWindow

private theorem lag_gcd_harmonic (Z h : ℕ) (hh : 0<h) :
    (∑b∈Icc 1 Z,(b.gcd h:ℝ)/b)≤h.divisors.card*(harmonic Z:ℝ) := by
  classical
  have hI (z : ℕ) : Icc 1 z=Ioc 0 z := by ext k; simp only [mem_Icc,mem_Ioc]; omega
  have hb (b : ℕ) (_ : b∈Icc 1 Z) :
      (b.gcd h:ℝ)/b≤∑d∈h.divisors,if d∣b then (d:ℝ)/b else 0 := by
    have hd := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right b h,hh.ne'⟩
    have hs := single_le_sum (s:=h.divisors) (f:=fun d=>if d∣b then (d:ℝ)/b else 0)
      (fun d _=>by split_ifs <;> positivity) hd
    simpa only [if_pos (Nat.gcd_dvd_left b h)] using hs
  have hrow (d : ℕ) (hd : d∈h.divisors) : (∑b∈Icc 1 Z,if d∣b then (d:ℝ)/b else 0)≤(harmonic Z:ℝ) := by
    have hd₀ := Nat.pos_of_mem_divisors hd
    have hdR : (d:ℝ)≠0 := by exact_mod_cast hd₀.ne'
    rw [←sum_filter,hI,multiple_lags Z d hd₀ (fun b=>(d:ℝ)/b)]
    have he (k : ℕ) : (d:ℝ)/(d*k:ℕ)=(k:ℝ)⁻¹ := by rw [Nat.cast_mul]; field_simp
    simp_rw [he]; rw [←hI,harmonic_eq_sum_Icc]; push_cast
    exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.div_le_self Z d)) (fun _ _ _=>by positivity)
  apply (sum_le_sum hb).trans; rw [sum_comm]
  exact (sum_le_sum hrow).trans_eq (by simp)

theorem chen_crt_all_pairs_signed_lag_energy (Z T h : ℕ) (hZ : 0<Z) (hh : 0<h)
    (w : ℕ→ℕ→ℂ) (Q : ℝ) (hQ : 0≤Q) (hw : ∀b∈Icc 1 (2*Z),∑k∈range T,‖w b k‖^2≤Q) :
    (∑b∈Icc 1 (2*Z),∑a∈(range (2*Z)).filter (fun a=>a.Coprime b),
      ‖chenCrtLagEndpoint b h a T (w b)‖^2)≤
        2*((2*Z:ℝ)^2+T*(2*Z)*(h.divisors.card:ℝ)*(harmonic (2*Z):ℝ))*Q := by
  classical
  have hrow (b : ℕ) (hb : b∈Icc 1 (2*Z)) : (∑a∈(range (2*Z)).filter (fun a=>a.Coprime b),
      ‖chenCrtLagEndpoint b h a T (w b)‖^2)≤(4*Z:ℝ)*(1+T*((b.gcd h:ℝ)/b))*Q := by
    have hb₀ := (mem_Icc.mp hb).1; have hbpos : 0<b := by omega
    letI : NeZero b:=⟨hbpos.ne'⟩
    have hbR : (0:ℝ)<b := by exact_mod_cast hbpos
    have hg := Nat.div_mul_cancel (Nat.gcd_dvd_left b h)
    have hd := Nat.div_mul_le_self T (b/b.gcd h)
    have hsize : b*(T/(b/b.gcd h)+1)≤b+T*b.gcd h := by
      rw [Nat.mul_add,Nat.mul_one,Nat.add_comm b _]; apply Nat.add_le_add_right
      calc _ = (T/(b/b.gcd h)*(b/b.gcd h))*b.gcd h := by rw [Nat.mul_assoc,hg,Nat.mul_comm]
           _ ≤ _ := Nat.mul_le_mul_right _ hd
    have hsample : (((2*Z/b+1:ℕ):ℝ)*b)≤4*Z := by
      have h := Nat.div_mul_le_self (2*Z) b
      have hlim := (mem_Icc.mp hb).2
      exact_mod_cast (show (2*Z/b+1)*b≤4*Z by rw [Nat.add_mul,Nat.one_mul]; omega)
    have hs : ((2*Z/b+1:ℕ):ℝ)≤4*Z/b := (le_div_iff₀ hbR).mpr hsample
    have hl := chen_crt_signed_lag_second_moment b h (2*Z) T (w b)
    simp only [chenCrtLagEndpoint,dif_neg hbpos.ne']; apply hl.trans
    calc _ = (((2*Z/b+1:ℕ):ℝ) * ((b*(T/(b/b.gcd h)+1):ℕ):ℝ))*(∑k∈range T,‖w b k‖^2) := by push_cast; ring
         _ ≤ ((4*Z:ℝ)/b)*((b:ℝ)+T*(b.gcd h:ℕ))*Q := by
           apply mul_le_mul _ (hw b hb) (by positivity) (by positivity)
           apply mul_le_mul hs (by exact_mod_cast hsize) (by positivity) (by positivity)
         _ = _ := by field_simp <;> ring
  apply (sum_le_sum hrow).trans
  rw [←sum_mul,←mul_sum,sum_add_distrib,←mul_sum,Finset.sum_const,Nat.card_Icc]; simp only [Nat.add_sub_cancel,nsmul_eq_mul,mul_one,Nat.cast_mul,Nat.cast_ofNat]
  have hg := lag_gcd_harmonic (2*Z) h hh
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg T))) (by positivity : (0:ℝ)≤4*Z)) hQ).trans_eq
  ring

#print axioms chen_crt_all_pairs_signed_lag_energy

open OAI.LargePrimeGaps in
private theorem lag_color_parseval (q : ℕ) [NeZero q] (I : Finset ℕ) (color : ℕ→ZMod q)
    (w : ℕ→ℂ) :
    (q:ℝ)*(∑j : ZMod q,‖∑m∈I.filter (fun m=>color m=j),w m‖^2)=
    ∑t : ZMod q,‖∑m∈I,ZMod.stdAddChar (-(color m*t))*w m‖^2 := by
  let W (j : ZMod q) := ∑m∈I.filter (fun m=>color m=j),w m
  have he (t : ZMod q) : ZMod.dft W t=∑m∈I,ZMod.stdAddChar (-(color m*t))*w m := by
    simp only [ZMod.dft_apply,smul_eq_mul,W,mul_sum]
    rw [←sum_fiberwise_of_maps_to (t:=(univ:Finset (ZMod q))) (g:=color) (fun (m : ℕ) (_ : m∈I)=>mem_univ (color m)) (f:=fun m=>ZMod.stdAddChar (-(color m*t))*w m)]
    apply sum_congr rfl; intro j _; apply sum_congr rfl; intro m hm
    rw [(mem_filter.mp hm).2]
  rw [←cycle_parseval q W]
  simp_rw [he]

open private reciprocalValue from Conjectures.Goldbach.ChenShortTargetDispersion

/-- The reciprocal large-sieve estimate controls the sum of the energies
in all congruence classes of the long factor, with no loss in their number. -/
theorem chen_crt_reciprocal_colored_energy (q u B X : ℕ) [NeZero q] (hu : 0<u) (hB : 0<B)
    (I : Finset ℕ) (hI : I⊆Icc B (2*B)) (color : ℕ→ZMod q) (d : ℤ) (hd : d≠0)
    (a : ℕ→ℂ) (ha : ∀m∈I,‖a m‖≤1) (T : ℝ) (hT₀ : 0≤T) (hT : ∀m∈I,(m.divisors.card:ℝ)≤T) :
    (∑x∈(range X).filter (fun x=>d.natAbs≤2*(u*x)),∑j : ZMod q,
      ‖∑m∈I.filter (fun m=>color m=j),a m*reciprocalValue (u*x) d m‖^2)≤
      2*((X:ℝ)+(2*B:ℝ)^2*(harmonic ((2*B)^2):ℝ))*(8*B*T^3*(d.natAbs.divisors.card:ℝ))+128*Real.pi^2*X := by
  let S := (range X).filter (fun x=>d.natAbs≤2*(u*x))
  let E := 2*((X:ℝ)+(2*B:ℝ)^2*(harmonic ((2*B)^2):ℝ))*(8*B*T^3*(d.natAbs.divisors.card:ℝ))+128*Real.pi^2*X
  let w (r : ZMod q) (m : ℕ) := ZMod.stdAddChar (-(color m*r))*a m
  have he (t : ZMod q) : (∑x∈S,‖∑m∈I,w t m*reciprocalValue (u*x) d m‖^2)≤E := by
    apply chen_reciprocal_progression_mean_square u B X hu hB I hI d hd (w t) _ T hT₀ hT
    intro m hm; dsimp only [w]; rw [norm_mul,MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.stdAddChar_norm,one_mul]; exact ha m hm
  apply le_of_mul_le_mul_left (a:=(q:ℝ)) _ (by exact_mod_cast NeZero.pos q)
  change _≤(q:ℝ)*E
  rw [mul_sum]
  calc _ = ∑x∈S,∑t : ZMod q,‖∑m∈I,w t m*reciprocalValue (u*x) d m‖^2 := by
          apply sum_congr rfl; intro x _
          rw [lag_color_parseval q I color (fun m=>a m*reciprocalValue (u*x) d m)]
          simp only [w,mul_assoc]
       _ = _ := sum_comm
       _ ≤ ∑_t : ZMod q,E := sum_le_sum (fun t _=>he t)
       _ = _ := by simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul]

#print axioms chen_crt_reciprocal_colored_energy

private theorem lag_factor_preimage (Z : ℕ) (S : Finset (ℕ×ℕ)) (x : ℕ) (hx : 0<x)
    (hS : ∀p∈S,0<p.1) : (S.filter (fun p=>p.1*p.2=x)).card≤x.divisors.card := by
  apply card_le_card_of_injOn Prod.fst
  · intro p hp; obtain ⟨_,he⟩:=mem_filter.mp hp; exact Nat.mem_divisors.mpr ⟨⟨p.2,he.symm⟩,hx.ne'⟩
  · intro p hp r hr he
    refine Prod.ext he (Nat.eq_of_mul_eq_mul_left (hS p (mem_filter.mp hp).1) ?_)
    rw [he,(mem_filter.mp hr).2,←he,(mem_filter.mp hp).2]

/-- Common estimate for the signed CRT endpoint and the reciprocal phase.
The lag coefficients can depend on the long factor through any class in
`ZMod q`. The estimate retains the square-root gain in the lag length
when the number of classes and common divisors of the frequency are small. -/
theorem chen_signed_crt_endpoint_bound (q u B Z T h : ℕ) [NeZero q] (hu : 0<u) (hB : 0<B)
    (hZ : 0<Z) (hh : 0<h) (I : Finset ℕ) (hI : I⊆Icc B (2*B)) (color : ℕ→ZMod q)
    (a : ℕ→ℂ) (ha : ∀m∈I,‖a m‖≤1) (d : ℤ) (hd : d≠0)
    (D Q : ℝ) (hD : 0≤D) (hD' : ∀m∈I,(m.divisors.card:ℝ)≤D)
    (hDZ : ∀x : ℕ,x≤(2*Z)^2 → (x.divisors.card:ℝ)≤D)
    (w : ZMod q→ℕ→ℕ→ℂ) (hQ : 0≤Q) (hw : ∀j,∀b∈Icc 1 (2*Z),∑k∈range T,‖w j b k‖^2≤Q)
    (S : Finset (ℕ×ℕ)) (hS : ∀p∈S,p.1∈Icc 1 (2*Z) ∧ p.2<2*Z ∧ p.2.Coprime p.1 ∧ d.natAbs≤2*(u*(p.1*p.2))) :
    let X : ℕ := (2*Z)^2+1
    let E := 2*((X:ℝ)+(2*B:ℝ)^2*(harmonic ((2*B)^2):ℝ))*(8*B*D^3*(d.natAbs.divisors.card:ℝ))+128*Real.pi^2*X
    (∑p∈S,∑j : ZMod q,
      ‖∑m∈I.filter (fun m=>color m=j),a m*reciprocalValue (u*(p.1*p.2)) d m‖*
      ‖chenCrtLagEndpoint p.1 h p.2 T (w j p.1)‖)≤
    Real.sqrt ((D*E)*(q*(2*((2*Z:ℝ)^2+T*(2*Z)*(h.divisors.card:ℝ)*(harmonic (2*Z):ℝ))*Q))) := by
  classical
  intro X E
  let G (x : ℕ) (j : ZMod q) := ‖∑m∈I.filter (fun m=>color m=j),a m*reciprocalValue (u*x) d m‖
  let C (p : ℕ×ℕ) (j : ZMod q) := ‖chenCrtLagEndpoint p.1 h p.2 T (w j p.1)‖
  let R := (range X).filter (fun x=>d.natAbs≤2*(u*x))
  let M (p : ℕ×ℕ) := p.1*p.2
  have hmap (p : ℕ×ℕ) (hp : p∈S) : M p∈R := by
    obtain ⟨hb,ha,_,hd⟩:=hS p hp
    have hx := Nat.mul_le_mul (mem_Icc.mp hb).2 ha.le
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (by simpa only [sq] using hx)),hd⟩
  have hG (x : ℕ) (hx : x∈R) : (∑p∈S.filter (fun p=>M p=x),∑j : ZMod q,G (M p) j^2)≤D*∑j : ZMod q,G x j^2 := by
    have hx₀ : 0<x := by
      have hn := (mem_filter.mp hx).2
      have ha := Int.natAbs_pos.mpr hd
      by_contra! hx₀
      have hx' : x=0 := by omega
      subst x; simp only [mul_zero] at hn; omega
    have hc := lag_factor_preimage Z S x hx₀ (fun p hp=>(mem_Icc.mp (hS p hp).1).1)
    calc _ = ∑_p∈S.filter (fun p=>M p=x),∑j : ZMod q,G x j^2 := sum_congr rfl fun p hp=>by rw [(mem_filter.mp hp).2]
         _ = _ := by simp only [sum_const,nsmul_eq_mul]
         _ ≤ _ := mul_le_mul_of_nonneg_right ((by exact_mod_cast hc : ((S.filter (fun p=>M p=x)).card:ℝ)≤x.divisors.card).trans (hDZ x (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hx).1)))) (by positivity)
  have he := chen_crt_reciprocal_colored_energy q u B X hu hB I hI color d hd a ha D hD hD'
  have hGF : (∑p∈S,∑j : ZMod q,G (M p) j^2)≤D*E := by
    rw [←sum_fiberwise_of_maps_to (t:=R) (g:=M) hmap]
    exact (sum_le_sum hG).trans ((mul_sum ..).symm.le.trans (mul_le_mul_of_nonneg_left he hD))
  let P := ((Icc 1 (2*Z))×ˢ(range (2*Z))).filter (fun p=>p.2.Coprime p.1)
  have hSP : S⊆P := fun p hp=>mem_filter.mpr ⟨mem_product.mpr ⟨(hS p hp).1,mem_range.mpr (hS p hp).2.1⟩,(hS p hp).2.2.1⟩
  have hC (j : ZMod q) : (∑p∈S,C p j^2)≤2*((2*Z:ℝ)^2+T*(2*Z)*(h.divisors.card:ℝ)*(harmonic (2*Z):ℝ))*Q := by
    apply (sum_le_sum_of_subset_of_nonneg hSP (fun _ _ _=>sq_nonneg _)).trans
    have h := chen_crt_all_pairs_signed_lag_energy Z T h hZ hh (w j) Q hQ (hw j)
    simpa only [P,C,sum_filter,sum_product] using h
  have hCF : (∑p∈S,∑j : ZMod q,C p j^2)≤q*(2*((2*Z:ℝ)^2+T*(2*Z)*(h.divisors.card:ℝ)*(harmonic (2*Z):ℝ))*Q) := by
    rw [sum_comm]; exact (sum_le_sum (s:=univ) (fun j _=>hC j)).trans_eq (by simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul])
  apply Real.le_sqrt_of_sq_le
  have hcs := sum_mul_sq_le_sq_mul_sq (S×ˢ(univ:Finset (ZMod q))) (fun p=>G (M p.1) p.2) (fun p=>C p.1 p.2)
  simp only [sum_product] at hcs
  exact hcs.trans (mul_le_mul hGF hCF (by positivity) ((show 0≤∑p∈S,∑j : ZMod q,G (M p) j^2 by positivity).trans hGF))

#print axioms chen_signed_crt_endpoint_bound

/-- Each row uses the rational phase on its actual long factor. -/
theorem chen_crt_coupled_rational_endpoint (q u B Z T h : ℕ) [NeZero q] (c : ZMod q)
    (hu : 0<u) (hB : 0<B) (hZ : 0<Z) (hh : 0<h) (I : Finset ℕ) (hI : I⊆Icc B (2*B))
    (a : ℕ→ℂ) (ha : ∀m∈I,‖a m‖≤1) (d : ℤ) (hd : d≠0)
    (D : ℝ) (hD : 0≤D) (hD' : ∀m∈I,(m.divisors.card:ℝ)≤D)
    (hDZ : ∀x : ℕ,x≤(2*Z)^2 → (x.divisors.card:ℝ)≤D)
    (v : ℕ→ℂ) (hv : ∀k∈range T,‖v k‖≤1)
    (S : Finset (ℕ×ℕ)) (hS : ∀p∈S,p.1∈Icc 1 (2*Z) ∧ p.2<2*Z ∧ p.2.Coprime p.1 ∧ d.natAbs≤2*(u*(p.1*p.2))) :
    let X : ℕ := (2*Z)^2+1
    let E := 2*((X:ℝ)+(2*B:ℝ)^2*(harmonic ((2*B)^2):ℝ))*(8*B*D^3*(d.natAbs.divisors.card:ℝ))+128*Real.pi^2*X
    (∑p∈S,‖∑m∈I,a m*reciprocalValue (u*(p.1*p.2)) d m*
      chenCrtLagEndpoint p.1 h p.2 T (fun k=>ZMod.stdAddChar (c*(m:ZMod q)*(k:ZMod q))*v k)‖)≤
    Real.sqrt ((D*E)*(q*(2*((2*Z:ℝ)^2+T*(2*Z)*(h.divisors.card:ℝ)*(harmonic (2*Z):ℝ))*T))) := by
  intro X E
  let w (j : ZMod q) (_b k : ℕ) := ZMod.stdAddChar (c*j*(k:ZMod q))*v k
  have hw (j : ZMod q) (b : ℕ) (_hb : b∈Icc 1 (2*Z)) : (∑k∈range T,‖w j b k‖^2)≤T := by
    have hpoint (k : ℕ) (hk : k∈range T) : ‖w j b k‖^2≤(1:ℝ)^2 := by
      simp only [w,norm_mul,MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.stdAddChar_norm,one_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) (hv k hk) 2
    exact (sum_le_sum hpoint).trans_eq (by simp)
  have henergy := chen_signed_crt_endpoint_bound q u B Z T h hu hB hZ hh I hI (fun m=>(m:ZMod q)) a ha d hd D T hD hD' hDZ w (by positivity) hw S hS
  apply le_trans _ henergy
  apply sum_le_sum
  intro p hp
  let z (m : ℕ) := a m*reciprocalValue (u*(p.1*p.2)) d m
  let K (j : ZMod q) := chenCrtLagEndpoint p.1 h p.2 T (w j p.1)
  have he : (∑m∈I,z m*K (m:ZMod q))=∑j : ZMod q,(∑m∈I.filter (fun m : ℕ=>(m:ZMod q)=j),z m)*K j := by
    rw [←sum_fiberwise_of_maps_to (t:=(univ:Finset (ZMod q))) (g:=fun m : ℕ=>(m:ZMod q)) (fun m _=>mem_univ (m:ZMod q)) (f:=fun m=>z m*K (m:ZMod q))]
    apply sum_congr rfl; intro j _; rw [sum_mul]; apply sum_congr rfl; intro m hm; rw [(mem_filter.mp hm).2]
  change ‖∑m∈I,z m*K (m:ZMod q)‖≤∑j : ZMod q,‖∑m∈I.filter (fun m : ℕ=>(m:ZMod q)=j),z m‖*‖K j‖
  rw [he]
  exact (norm_sum_le ..).trans_eq (sum_congr rfl fun _ _=>norm_mul ..)

#print axioms chen_crt_coupled_rational_endpoint

private theorem lag_taper_layer_count (B m u H L k : ℕ) (hm : B ≤ m) (hBm : B ∣ L) (hmL : m ∣ L) (hB : 0<B) :
    ((range (H*(L/B))).filter (fun j=>u*L*k≤j ∧ j<H*(L/m))).card=(H-u*m*k)*(L/m) := by
  have hs : H*(L/m)≤H*(L/B) := Nat.mul_le_mul_left _ (Nat.div_le_div_left hm hB)
  have he : (range (H*(L/B))).filter (fun j=>u*L*k≤j ∧ j<H*(L/m))=Ico (u*L*k) (H*(L/m)) := by
    ext j; simp only [mem_filter,mem_range,mem_Ico]; omega
  have hscale : u*m*k*(L/m)=u*L*k := calc
    _ = u*(L/m*m)*k := by ring
    _ = _ := by rw [Nat.div_mul_cancel hmL]
  rw [he,Nat.card_Ico,Nat.sub_mul,hscale]

private theorem lag_taper_layer_complex (B m u H L k : ℕ) (hm : B ≤ m) (hBm : B ∣ L) (hmL : m ∣ L) (hB : 0<B) (hL : 0<L) :
    ((H-u*m*k:ℕ):ℂ)=((2*(B:ℂ))/L)*
      (∑j∈range (H*(L/B)),if u*L*k≤j ∧ j<H*(L/m) then (m:ℂ)/(2*B) else 0) := by
  rw [←sum_filter,sum_const,nsmul_eq_mul,lag_taper_layer_count B m u H L k hm hBm hmL hB,Nat.cast_mul]
  have he : ((L/m:ℕ):ℂ)*m=L := by exact_mod_cast Nat.div_mul_cancel hmL
  have hbc : (B:ℂ)≠0 := by exact_mod_cast hB.ne'
  have hlc : (L:ℂ)≠0 := by exact_mod_cast hL.ne'
  field_simp
  linear_combination -((H-u*m*k:ℕ):ℂ)*he

private def lag_kernel (b h a k : ℕ) : ℂ :=
  if hb : b=0 then 0 else
    letI : NeZero b:=⟨hb⟩
    ZMod.stdAddChar (-((h:ZMod b)*(k:ZMod b)*(a:ZMod b)⁻¹))

private theorem lag_kernel_sum (b h a T : ℕ) (w : ℕ→ℂ) :
    chenCrtLagEndpoint b h a T w=∑k∈range T,lag_kernel b h a k*w k := by
  by_cases hb : b=0 <;> simp [hb,lag_kernel,chenCrtLagEndpoint]

/-- The finite layer decomposition retains the exact moving-window overlap
for all lag lengths, including the hyperbolic transition. -/
theorem chen_crt_coupled_tapered_endpoint (q u B Z T h H : ℕ) [NeZero q] (c : ZMod q)
    (hu : 0<u) (hB : 0<B) (hZ : 0<Z) (hh : 0<h) (I : Finset ℕ) (hI : I⊆Icc B (2*B))
    (a : ℕ→ℂ) (ha : ∀m∈I,‖a m‖≤1) (d : ℤ) (hd : d≠0)
    (D : ℝ) (hD : 0≤D) (hD' : ∀m∈I,(m.divisors.card:ℝ)≤D)
    (hDZ : ∀x : ℕ,x≤(2*Z)^2 → (x.divisors.card:ℝ)≤D)
    (b : ℕ→ℂ) (hb : ∀k∈range T,‖b k‖≤1)
    (S : Finset (ℕ×ℕ)) (hS : ∀p∈S,p.1∈Icc 1 (2*Z) ∧ p.2<2*Z ∧ p.2.Coprime p.1 ∧ d.natAbs≤2*(u*(p.1*p.2))) :
    let X : ℕ := (2*Z)^2+1
    let E := 2*((X:ℝ)+(2*B:ℝ)^2*(harmonic ((2*B)^2):ℝ))*(8*B*D^3*(d.natAbs.divisors.card:ℝ))+128*Real.pi^2*X
    (∑p∈S,‖∑m∈I,a m*reciprocalValue (u*(p.1*p.2)) d m*
      chenCrtLagEndpoint p.1 h p.2 T (fun k=>ZMod.stdAddChar (c*(m:ZMod q)*(k:ZMod q))*(((H-u*m*k:ℕ):ℂ)*b k))‖)≤
    2*H*Real.sqrt ((D*E)*(q*(2*((2*Z:ℝ)^2+T*(2*Z)*(h.divisors.card:ℝ)*(harmonic (2*Z):ℝ))*T))) := by
  intro X E
  let L := B*∏m∈I,m
  let N := H*(L/B)
  let F := Real.sqrt ((D*E)*(q*(2*((2*Z:ℝ)^2+T*(2*Z)*(h.divisors.card:ℝ)*(harmonic (2*Z):ℝ))*T)))
  let C := 2*(B:ℂ)/L
  let y (j m : ℕ) : ℂ := if j<H*(L/m) then a m*(m:ℂ)/(2*B) else 0
  let v (j k : ℕ) : ℂ := if u*L*k≤j then b k else 0
  let e (m k : ℕ) := ZMod.stdAddChar (c*(m:ZMod q)*(k:ZMod q))
  let g (p : ℕ×ℕ) (m : ℕ) := reciprocalValue (u*(p.1*p.2)) d m
  let R (p : ℕ×ℕ) (j : ℕ) := ∑m∈I,y j m*g p m*chenCrtLagEndpoint p.1 h p.2 T (fun k=>e m k*v j k)
  have hLp : 0<L := Nat.mul_pos hB (Finset.prod_pos fun m hm=>hB.trans_le (mem_Icc.mp (hI hm)).1)
  have hLB : B ∣ L := dvd_mul_right .. 
  have hLm (m : ℕ) (hm : m∈I) : m ∣ L := (Finset.dvd_prod_of_mem (fun z : ℕ=>z) hm).trans (dvd_mul_left ..)
  have hy (j m : ℕ) (hm : m∈I) : ‖y j m‖≤1 := by
    dsimp only [y]; split_ifs with h
    · rw [norm_div,norm_mul,Complex.norm_natCast,norm_mul,Complex.norm_natCast,Complex.norm_ofNat]
      apply (div_le_one (by positivity)).mpr
      apply (mul_le_of_le_one_left (by positivity) (ha m hm)).trans
      exact_mod_cast (mem_Icc.mp (hI hm)).2
    · simp
  have hv (j k : ℕ) (hk : k∈range T) : ‖v j k‖≤1 := by dsimp only [v]; split <;> simp [hb k hk]
  have hf (j : ℕ) : (∑p∈S,‖R p j‖)≤F := chen_crt_coupled_rational_endpoint q u B Z T h c hu hB hZ hh I hI (y j) (hy j) d hd D hD hD' hDZ (v j) (hv j) S hS
  have hxy (m : ℕ) (hm : m∈I) (k : ℕ) :
      a m*(((H-u*m*k:ℕ):ℂ)*b k)=C*∑j∈range N,y j m*v j k := by
    rw [lag_taper_layer_complex B m u H L k (mem_Icc.mp (hI hm)).1 hLB (hLm m hm) hB hLp]
    change a m*((C*_)*b k)=C*_
    rw [mul_assoc C,mul_left_comm (a m) C,sum_mul,mul_sum]
    congr 1; apply sum_congr rfl; intro j _
    dsimp only [y,v]
    by_cases hj : j<H*(L/m) <;> by_cases hk : u*L*k≤j <;> simp [hj,hk] <;> ring
  have he (p : ℕ×ℕ) : (∑m∈I,a m*g p m*
      chenCrtLagEndpoint p.1 h p.2 T (fun k=>e m k*(((H-u*m*k:ℕ):ℂ)*b k)))=C*∑j∈range N,R p j := by
    dsimp only [R]; simp_rw [lag_kernel_sum]
    rw [sum_comm (s:=range N) (t:=I),mul_sum]
    apply sum_congr rfl; intro m hm
    simp_rw [mul_sum]
    rw [sum_comm (s:=range N) (t:=range T)]
    apply sum_congr rfl; intro k _
    have hterm (j : ℕ) : y j m*g p m*(lag_kernel p.1 h p.2 k*(e m k*v j k))=
        (g p m*lag_kernel p.1 h p.2 k*e m k)*(y j m*v j k) := by ring
    simp_rw [hterm]; rw [←mul_sum,←mul_sum]
    linear_combination (g p m*lag_kernel p.1 h p.2 k*e m k)*(hxy m hm k)
  change (∑p∈S,‖∑m∈I,a m*g p m*chenCrtLagEndpoint p.1 h p.2 T (fun k=>e m k*(((H-u*m*k:ℕ):ℂ)*b k))‖)≤2*H*F
  simp_rw [he,norm_mul]; rw [←mul_sum]
  have hN : (∑p∈S,‖∑j∈range N,R p j‖)≤N*F := calc
    _ ≤ ∑p∈S,∑j∈range N,‖R p j‖ := sum_le_sum fun p _=>norm_sum_le .. 
    _ = _ := sum_comm
    _ ≤ ∑_j∈range N,F := sum_le_sum fun j _=>hf j
    _ = _ := by simp
  apply (mul_le_mul_of_nonneg_left hN (norm_nonneg _)).trans_eq
  have hl : ((L/B:ℕ):ℝ)*B=L := by exact_mod_cast Nat.div_mul_cancel hLB
  have hLc : (L:ℝ)≠0 := by exact_mod_cast hLp.ne'
  have hC : ‖C‖=2*(B:ℝ)/L := by dsimp only [C]; rw [norm_div,norm_mul,Complex.norm_ofNat,Complex.norm_natCast,Complex.norm_natCast]
  have hNr : (N:ℝ)=(H:ℝ)*(L/B:ℕ) := Nat.cast_mul H (L/B)
  rw [hC,hNr]
  calc _ = (2*(H:ℝ)*F)*((((L/B:ℕ):ℝ)*B)/L) := by ring
       _ = _ := by rw [hl,div_self hLc,mul_one]

#print axioms chen_crt_coupled_tapered_endpoint

open private phase_close_integer from Conjectures.Goldbach.ChenShortTargetWindow

private theorem lag_modulation_telescope (N m : ℕ) (hm : m≤N) (x : ℕ→ℂ) :
    x m=x 0+∑i∈range N,if i < m then x (i+1)-x i else 0 := by
  rw [←sum_filter]
  have he : (range N).filter (fun i=>i < m)=range m := by ext i; simp only [mem_range,mem_filter]; omega
  rw [he,Finset.sum_range_sub]; ring

open OAI.Problem337.RealPhase in
private theorem lag_phase_perturbation {ι : Type*} (S : Finset ι) (I : Finset ℕ) (B T : ℕ)
    (hB : 0<B) (hI : I⊆Icc B (2*B)) (F : ι→ℕ→ℕ→ℂ) (E : ℝ) (η : ℝ)
    (hrect : ∀a b : ℕ→ℂ,(∀m∈I,‖a m‖≤1) → (∀k∈range T,‖b k‖≤1) →
      (∑p∈S,‖∑m∈I,∑k∈range T,(a m*b k)*F p m k‖)≤E) :
    (∑p∈S,‖∑m∈I,∑k∈range T,phase (η*m*k)*F p m k‖)≤(3+4*Real.pi*|η| * B*T)*E := by
  classical
  let L := (B:ℝ)⁻¹+2*Real.pi*|η| * T
  have hL : 0<L := by dsimp only [L]; positivity
  let P (m k : ℕ) := phase (η*m*k)
  let v (i k : ℕ) := (P (i+1) k-P i k)/(L:ℂ)
  let a (i m : ℕ) : ℂ := if i < m then 1 else 0
  let Y (p : ι) (i : ℕ) := ∑m∈I,∑k∈range T,(a i m*v i k)*F p m k
  let G (p : ι) := ∑m∈I,∑k∈range T,F p m k
  have hbase : (∑p∈S,‖G p‖)≤E := by simpa only [G,one_mul] using hrect (fun _=>1) (fun _=>1) (fun _ _=>by simp) (fun _ _=>by simp)
  have hv (i k : ℕ) (hk : k∈range T) : ‖v i k‖≤1 := by
    dsimp only [v]; rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL,div_le_one hL]
    have hs : P (i+1) k-P i k=P i k*(phase (η*k)-1) := by
      dsimp only [P]; rw [mul_sub,mul_one,←phase_add]; congr 2; push_cast; ring
    rw [hs,norm_mul]; dsimp only [P]; rw [norm_phase,one_mul]
    have hz := phase_close_integer (η*k) 0
    simp only [Int.cast_zero,sub_zero,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) k)] at hz
    have ht : (k:ℝ)≤T := by exact_mod_cast (mem_range.mp hk).le
    exact hz.trans (by dsimp only [L]; nlinarith only [inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) B),mul_le_mul_of_nonneg_left ht (show 0≤2*Real.pi*|η| by positivity)])
  have hY (i : ℕ) : (∑p∈S,‖Y p i‖)≤E := hrect (a i) (v i) (fun m _=>by dsimp only [a]; split_ifs <;> simp) (hv i)
  have hphase (m : ℕ) (hm : m∈I) (k : ℕ) : P m k=1+(L:ℂ)*∑i∈range (2*B),a i m * v i k := by
    have h := lag_modulation_telescope (2*B) m (mem_Icc.mp (hI hm)).2 (fun i=>P i k)
    have h₀ : P 0 k=1 := by simp [P,phase]
    rw [h₀] at h; rw [h,mul_sum]
    congr 1; apply sum_congr rfl; intro i _
    have hl : (L:ℂ)≠0 := by exact_mod_cast hL.ne'
    dsimp only [a,v]; by_cases hc : i < m <;> simp [hc,hl] <;> field_simp
  have he (p : ι) : (∑m∈I,∑k∈range T,P m k*F p m k)=G p+(L:ℂ)*∑i∈range (2*B),Y p i := by
    dsimp only [G,Y]; rw [sum_comm (s:=range (2*B)) (t:=I),mul_sum,←sum_add_distrib]
    apply sum_congr rfl; intro m hm
    rw [sum_comm (s:=range (2*B)) (t:=range T),mul_sum,←sum_add_distrib]
    apply sum_congr rfl; intro k _
    rw [hphase m hm k,add_mul,one_mul,←sum_mul]; ring
  change (∑p∈S,‖∑m∈I,∑k∈range T,P m k*F p m k‖)≤_
  have hbound (p : ι) : ‖G p+(L:ℂ)*∑i∈range (2*B),Y p i‖≤‖G p‖+L*∑i∈range (2*B),‖Y p i‖ := by
    apply (norm_add_le ..).trans; rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_sum_le ..) hL.le)
  simp_rw [he]; apply (sum_le_sum (fun p _=>hbound p)).trans
  rw [sum_add_distrib,←mul_sum,sum_comm (s:=S)]
  have htot : (∑i∈range (2*B),∑p∈S,‖Y p i‖)≤(2*(B:ℝ))*E := (sum_le_sum (fun i _=>hY i)).trans_eq (by simp)
  apply (add_le_add hbase (mul_le_mul_of_nonneg_left htot hL.le)).trans_eq
  have hBr : (B:ℝ)≠0 := by exact_mod_cast hB.ne'
  dsimp only [L]; field_simp; ring

open OAI.Problem337.RealPhase in
private theorem lag_character_real (q : ℕ) [NeZero q] (c : ℤ) (m k : ℕ) :
    ZMod.stdAddChar ((c:ZMod q)*(m:ZMod q)*(k:ZMod q))=phase (((c:ℝ)/q)*m*k) := by
  have he (z : ℤ) : ZMod.stdAddChar (z:ZMod q)=phase ((z:ℝ)/q) := by
    rw [ZMod.stdAddChar_coe,phase]; congr 1; push_cast; ring
  have h := he (c*m*k); push_cast at h
  rw [h]; congr 1; ring

open OAI.Problem337.RealPhase in
theorem chen_crt_coupled_real_endpoint (q u B Z T h H : ℕ) [NeZero q] (c : ℤ) (ξ : ℝ)
    (hu : 0<u) (hB : 0<B) (hZ : 0<Z) (hh : 0<h) (I : Finset ℕ) (hI : I⊆Icc B (2*B))
    (a : ℕ→ℂ) (ha : ∀m∈I,‖a m‖≤1) (d : ℤ) (hd : d≠0)
    (D : ℝ) (hD : 0≤D) (hD' : ∀m∈I,(m.divisors.card:ℝ)≤D)
    (hDZ : ∀x : ℕ,x≤(2*Z)^2 → (x.divisors.card:ℝ)≤D)
    (b : ℕ→ℂ) (hb : ∀k∈range T,‖b k‖≤1)
    (S : Finset (ℕ×ℕ)) (hS : ∀p∈S,p.1∈Icc 1 (2*Z) ∧ p.2<2*Z ∧ p.2.Coprime p.1 ∧ d.natAbs≤2*(u*(p.1*p.2))) :
    let X : ℕ := (2*Z)^2+1
    let E := 2*((X:ℝ)+(2*B:ℝ)^2*(harmonic ((2*B)^2):ℝ))*(8*B*D^3*(d.natAbs.divisors.card:ℝ))+128*Real.pi^2*X
    (∑p∈S,‖∑m∈I,a m*reciprocalValue (u*(p.1*p.2)) d m*
      chenCrtLagEndpoint p.1 h p.2 T (fun k=>phase (ξ*m*k)*(((H-u*m*k:ℕ):ℂ)*b k))‖)≤
    (3+4*Real.pi*|ξ-(c:ℝ)/q| *B*T)*(2*H*Real.sqrt ((D*E)*(q*(2*((2*Z:ℝ)^2+T*(2*Z)*(h.divisors.card:ℝ)*(harmonic (2*Z):ℝ))*T)))) := by
  intro X E
  let η := ξ-(c:ℝ)/q
  let G (p : ℕ×ℕ) (m : ℕ) := reciprocalValue (u*(p.1*p.2)) d m
  let ψ (p : ℕ×ℕ) (k : ℕ) := lag_kernel p.1 h p.2 k
  let e (m k : ℕ) := ZMod.stdAddChar ((c:ZMod q)*(m:ZMod q)*(k:ZMod q))
  let F (p : ℕ×ℕ) (m k : ℕ) := a m*G p m*ψ p k*e m k*((H-u*m*k:ℕ):ℂ)*b k
  let R := 2*H*Real.sqrt ((D*E)*(q*(2*((2*Z:ℝ)^2+T*(2*Z)*(h.divisors.card:ℝ)*(harmonic (2*Z):ℝ))*T)))
  have hrect (x y : ℕ→ℂ) (hx : ∀m∈I,‖x m‖≤1) (hy : ∀k∈range T,‖y k‖≤1) :
      (∑p∈S,‖∑m∈I,∑k∈range T,(x m*y k)*F p m k‖)≤R := by
    have he := chen_crt_coupled_tapered_endpoint q u B Z T h H (c:ZMod q) hu hB hZ hh I hI (fun m=>x m*a m)
      (fun m hm=>by rw [norm_mul]; exact mul_le_one₀ (hx m hm) (norm_nonneg _) (ha m hm)) d hd D hD hD' hDZ (fun k=>y k*b k)
      (fun k hk=>by rw [norm_mul]; exact mul_le_one₀ (hy k hk) (norm_nonneg _) (hb k hk)) S hS
    apply le_trans _ he; apply le_of_eq; apply sum_congr rfl; intro p _
    congr 1; apply sum_congr rfl; intro m _; rw [lag_kernel_sum,mul_sum]
    apply sum_congr rfl; intro k _; dsimp only [F,G,ψ,e]; ring
  have hp := lag_phase_perturbation S I B T hB hI F R η hrect
  apply le_trans _ hp; apply le_of_eq; apply sum_congr rfl; intro p _
  congr 1; apply sum_congr rfl; intro m hm; rw [lag_kernel_sum,mul_sum]
  apply sum_congr rfl; intro k _
  have he : phase (ξ*m*k)=phase (η*m*k)*e m k := by
    dsimp only [e,η]; rw [lag_character_real,←phase_add]; congr 1; ring
  rw [he]; dsimp only [F,G,ψ]; ring

#print axioms chen_crt_coupled_real_endpoint

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry in
private theorem lag_conj_reciprocal (q m : ℕ) (d : ℤ) :
    (starRingEnd ℂ) (reciprocalValue q (-d) m)=reciprocalValue q d m := by
  by_cases hq : q=0
  · simp [reciprocalValue,hq]
  letI : NeZero q:=⟨hq⟩
  simp only [reciprocalValue,dif_neg hq,reciprocalPhase]
  split_ifs with h <;> simp [Int.cast_neg,neg_mul,AddChar.map_neg_eq_conj]

open OAI.Problem337.RealPhase in
private theorem lag_conj_phase (t : ℝ) : (starRingEnd ℂ) (phase (-t))=phase t := by
  rw [phase,phase,←Complex.exp_conj]; congr 1; push_cast; simp [mul_assoc]; left; exact map_natCast (starRingEnd ℂ) 2

private def lag_signed_kernel (s : Bool) (b h a k : ℕ) :=
  if s then (starRingEnd ℂ) (lag_kernel b h a k) else lag_kernel b h a k

open OAI.Problem337.RealPhase in
theorem chen_crt_real_signed_modes (sgn : Bool) (q u B Z T h H : ℕ) [NeZero q] (c : ℤ) (ξ : ℝ)
    (hu : 0<u) (hB : 0<B) (hZ : 0<Z) (hh : 0<h) (I : Finset ℕ) (hI : I⊆Icc B (2*B))
    (a : ℕ→ℂ) (ha : ∀m∈I,‖a m‖≤1) (d : ℤ) (hd : d≠0)
    (D : ℝ) (hD : 0≤D) (hD' : ∀m∈I,(m.divisors.card:ℝ)≤D)
    (hDZ : ∀x : ℕ,x≤(2*Z)^2 → (x.divisors.card:ℝ)≤D)
    (b : ℕ→ℂ) (hb : ∀k∈range T,‖b k‖≤1)
    (S : Finset (ℕ×ℕ)) (hS : ∀p∈S,p.1∈Icc 1 (2*Z) ∧ p.2<2*Z ∧ p.2.Coprime p.1 ∧ d.natAbs≤2*(u*(p.1*p.2))) :
    let X : ℕ := (2*Z)^2+1
    let E := 2*((X:ℝ)+(2*B:ℝ)^2*(harmonic ((2*B)^2):ℝ))*(8*B*D^3*(d.natAbs.divisors.card:ℝ))+128*Real.pi^2*X
    (∑p∈S,‖∑m∈I,a m*reciprocalValue (u*(p.1*p.2)) d m*∑k∈range T,
      lag_signed_kernel sgn p.1 h p.2 k*(phase (ξ*m*k)*(((H-u*m*k:ℕ):ℂ)*b k))‖)≤
    (3+4*Real.pi*|ξ-(c:ℝ)/q| *B*T)*(2*H*Real.sqrt ((D*E)*(q*(2*((2*Z:ℝ)^2+T*(2*Z)*(h.divisors.card:ℝ)*(harmonic (2*Z):ℝ))*T)))) := by
  intro X E
  cases sgn with
  | false =>
    simpa only [lag_signed_kernel,Bool.false_eq_true,if_false,lag_kernel_sum] using
      chen_crt_coupled_real_endpoint q u B Z T h H c ξ hu hB hZ hh I hI a ha d hd D hD hD' hDZ b hb S hS
  | true =>
    have hz := chen_crt_coupled_real_endpoint q u B Z T h H (-c) (-ξ) hu hB hZ hh I hI
      (fun m=>(starRingEnd ℂ) (a m)) (fun m hm=>by simpa only [Complex.norm_conj] using ha m hm) (-d)
      (neg_ne_zero.mpr hd) D hD hD' hDZ (fun k=>(starRingEnd ℂ) (b k)) (fun k hk=>by simpa only [Complex.norm_conj] using hb k hk)
      S (fun p hp=>by simpa only [Int.natAbs_neg] using hS p hp)
    have hre : |-ξ-((-c:ℤ):ℝ)/q|=|ξ-(c:ℝ)/q| := by rw [Int.cast_neg]; convert abs_neg (ξ-(c:ℝ)/q) using 2 <;> ring
    have hc (p : ℕ×ℕ) : ‖∑m∈I,(starRingEnd ℂ) (a m)*reciprocalValue (u*(p.1*p.2)) (-d) m*∑k∈range T,
        lag_kernel p.1 h p.2 k*(phase (-ξ*m*k)*(((H-u*m*k:ℕ):ℂ)*(starRingEnd ℂ) (b k)))‖=
      ‖∑m∈I,a m*reciprocalValue (u*(p.1*p.2)) d m*∑k∈range T,lag_signed_kernel true p.1 h p.2 k*(phase (ξ*m*k)*(((H-u*m*k:ℕ):ℂ)*b k))‖ := by
      rw [←Complex.norm_conj (∑m∈I,_)]
      simp only [map_sum,map_mul,Complex.conj_conj,lag_conj_reciprocal,neg_mul,lag_conj_phase,map_natCast,lag_signed_kernel,if_true]
    simp only [hre,lag_kernel_sum,Int.natAbs_neg] at hz
    simpa only [hc] using hz

#print axioms chen_crt_real_signed_modes

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open private hyperbolaRowError hyperbolaRowError_fourier from Conjectures.Goldbach.ChenShortTargetWindow
open private reciprocal_nonzero_modes from Conjectures.Goldbach.ChenShortTargetDispersion

private def lagCrtShift (u a b k : ℕ) := u*a*k*((a:ZMod b)⁻¹).val

private theorem lag_shift_congruences (u a b k : ℕ) (hb : 0<b) (hab : a.Coprime b) :
    Nat.ModEq (u*a) (lagCrtShift u a b k) 0 ∧ Nat.ModEq (u*b) (lagCrtShift u a b k) (u*k) := by
  letI : NeZero b:=⟨hb.ne'⟩
  have ha : Nat.ModEq b (a*((a:ZMod b)⁻¹).val) 1 := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [Nat.cast_mul,ZMod.natCast_zmod_val,Nat.cast_one,ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime ..).mpr hab)]
  refine ⟨Nat.modEq_zero_iff_dvd.mpr ⟨k*((a:ZMod b)⁻¹).val,by dsimp only [lagCrtShift]; ring⟩,?_⟩
  convert (ha.mul_right k).mul_left' u using 1 <;> simp only [lagCrtShift,one_mul] <;> ring

private theorem lag_joint_shift (u a b k : ℕ) (hu : 0<u) (ha : 0<a) (hb : 0<b) (hab : a.Coprime b)
    (hodd : Nat.Coprime 2 (u*(a*b))) :
    ((u*(a*b)-2).Coprime (u*(a*b))) ∧ ∀m i : ℕ,
    (u*a∣m*i+2 ∧ u*b∣m*(i+u*k)+2) ↔ Nat.ModEq (u*(a*b)) (m*(i+lagCrtShift u a b k)) (u*(a*b)-2) := by
  let L := u*(a*b)
  let s := lagCrtShift u a b k
  have hL : 0<L := Nat.mul_pos hu (Nat.mul_pos ha hb)
  have he : (u*a).lcm (u*b)=L := by rw [Nat.lcm_mul_left,hab.lcm_eq_mul]
  have hlow := lag_shift_congruences u a b k hb hab
  have hc : (L-2).Coprime L := by
    by_cases h : L=1
    · simp [h]
    · exact (Nat.coprime_self_sub_left (by omega)).mpr hodd
  refine ⟨hc,?_⟩; intro m i
  have hzero : Nat.ModEq L ((L-2)+2) 0 := by
    by_cases hz : L=1
    · simpa [hz] using (Nat.modEq_one (a:=2) (b:=0))
    · rw [Nat.sub_add_cancel (by omega)]; exact Nat.modEq_zero_iff_dvd.mpr dvd_rfl
  have h₁ : Nat.ModEq (u*a) (m*(i+s)+2) (m*i+2) := by simpa using ((hlow.1.add_left i).mul_left m).add_right 2
  have h₂ : Nat.ModEq (u*b) (m*(i+s)+2) (m*(i+u*k)+2) := ((hlow.2.add_left i).mul_left m).add_right 2
  have hs₁ : (u*a∣m*i+2) ↔ Nat.ModEq (u*a) (m*(i+s)+2) 0 :=
    ⟨fun h=>h₁.trans (Nat.modEq_zero_iff_dvd.mpr h),fun h=>Nat.modEq_zero_iff_dvd.mp (h₁.symm.trans h)⟩
  have hs₂ : (u*b∣m*(i+u*k)+2) ↔ Nat.ModEq (u*b) (m*(i+s)+2) 0 :=
    ⟨fun h=>h₂.trans (Nat.modEq_zero_iff_dvd.mpr h),fun h=>Nat.modEq_zero_iff_dvd.mp (h₂.symm.trans h)⟩
  rw [hs₁,hs₂,Nat.modEq_and_modEq_iff_modEq_lcm,he]
  exact ⟨fun h=>(h.trans hzero.symm).add_right_cancel' 2,fun h=>(h.add_right 2).trans hzero⟩

private theorem lag_hyperbola_positive_modes (L A J m : ℕ) [NeZero L] (hc : (L-2).Coprime L) :
    hyperbolaRowError L (L-2) A J m=(L:ℂ)⁻¹*∑h∈Ioo 0 L,intervalFourier L (A:ℤ) J (h:ZMod L)*reciprocalValue L (2*(h:ℤ)) m := by
  have hL := NeZero.pos L
  have hres : ((L-2:ℕ):ZMod L)=-(2:ZMod L) := by
    by_cases h : L=1
    · rw [h]; exact Subsingleton.elim _ _
    rw [Nat.cast_sub (by omega : 2≤L),ZMod.natCast_self,Nat.cast_ofNat,zero_sub]
  have hz (v : ZMod L) : reciprocalPhase L (-((v.val:ℤ)*(L-2:ℕ))) (m:ZMod L)=reciprocalValue L (2*(v.val:ℤ)) m := by
    simp only [reciprocalValue,dif_neg hL.ne',reciprocalPhase]
    congr 1; congr 1; push_cast; rw [hres]; ring
  rw [hyperbolaRowError_fourier L (L-2) A J m hc]
  simp_rw [hz]
  rw [reciprocal_nonzero_modes]
  apply congrArg ((L:ℂ)⁻¹*·)
  apply sum_congr rfl; intro h hh; rw [ZMod.val_natCast_of_lt (mem_Ioo.mp hh).2]

open OAI.Problem337.RealPhase in
set_option maxHeartbeats 650000 in
theorem chen_actual_centered_lag_fourier (u a b k M J H m L : ℕ) [NeZero L] (hden : L=u*(a*b)) (hu : 0<u) (ha : 0<a) (hb : 0<b) (hab : a.Coprime b)
    (hodd : Nat.Coprime 2 (u*(a*b))) (θ : ℝ) :
    chenDispersionCenteredRow (u*a) (u*b) (u*k) M (J-u*k) H ((u*k:ℕ)*θ) (fun _=>1) m =
      (((H-u*m*k:ℕ):ℂ)*phase ((θ*u)*m*k))*(L:ℂ)⁻¹*∑h∈Ioo 0 L,
      intervalFourier L ((M+lagCrtShift u a b k:ℕ):ℤ) (J-u*k) (h:ZMod L)*reciprocalValue L (2*(h:ℤ)) m := by
  subst L
  let L := u*(a*b)
  have hL : 0<L := Nat.mul_pos hu (Nat.mul_pos ha hb)
  let s := lagCrtShift u a b k
  have hcr := lag_joint_shift u a b k hu ha hb hab hodd
  have hmod (j : ℕ) : (u*a∣m*(M+j)+2 ∧ u*b∣m*(M+j+u*k)+2) ↔ Nat.ModEq L (m*(M+s+j)) (L-2) := by
    simpa only [s,L,Nat.add_right_comm M j] using hcr.2 m (M+j)
  have hlcm : (u*a).lcm (u*b)=L := by rw [Nat.lcm_mul_left,hab.lcm_eq_mul]
  have hp : phase (((u*k:ℕ):ℝ)*θ)^m=phase ((θ*u)*m*k) := by rw [←phase_nat_mul]; congr 1; push_cast; ring
  have hr : chenDispersionCenteredRow (u*a) (u*b) (u*k) M (J-u*k) H ((u*k:ℕ)*θ) (fun _=>1) m=
      (((H-u*m*k:ℕ):ℂ)*phase ((θ*u)*m*k))*hyperbolaRowError L (L-2) (M+s) (J-u*k) m := by
    dsimp only [chenDispersionCenteredRow,hyperbolaRowError]; simp only [hlcm,hmod,one_mul,hp,←mul_sum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    rw [show m*(u*k)=u*m*k by ring]; push_cast; ring
  rw [hr,lag_hyperbola_positive_modes L (M+s) (J-u*k) m hcr.1,←mul_assoc]

#print axioms chen_actual_centered_lag_fourier

private def lagIntKernel (b : ℕ) (h : ℤ) (a k : ℕ) : ℂ :=
  if hb : b=0 then 0 else
    letI : NeZero b:=⟨hb⟩
    ZMod.stdAddChar (-((h:ZMod b)*(k:ZMod b)*(a:ZMod b)⁻¹))

open OAI.Problem337.RealPhase in
private theorem lag_character_scale (L G b : ℕ) [NeZero L] [NeZero b] (hG : 0<G) (he : L=G*b) (z : ℤ) :
    ZMod.stdAddChar ((G:ZMod L)*(z:ZMod L))=ZMod.stdAddChar (z:ZMod b) := by
  have hp (M : ℕ) [NeZero M] (n : ℤ) : ZMod.stdAddChar (n:ZMod M)=phase ((n:ℝ)/M) := by rw [ZMod.stdAddChar_coe,phase]; congr 1; push_cast; ring
  have hG' : (G:ℝ)≠0 := by exact_mod_cast hG.ne'
  have h := hp L ((G:ℤ)*z); push_cast at h
  rw [h,hp,he,Nat.cast_mul]; congr 1; field_simp

private theorem lag_character_lower (u a b k : ℕ) (hu : 0<u) (ha : 0<a) (hb : 0<b) (h : ℤ) :
    let L := u*(a*b)
    letI : NeZero L:=⟨(Nat.mul_pos hu (Nat.mul_pos ha hb)).ne'⟩
    ZMod.stdAddChar ((h:ZMod L)*(lagCrtShift u a b k:ZMod L))=lagIntKernel b (-h) a k := by
  let L := u*(a*b)
  letI : NeZero b:=⟨hb.ne'⟩
  letI : NeZero L:=⟨(Nat.mul_pos hu (Nat.mul_pos ha hb)).ne'⟩
  have hw := lag_character_scale L (u*a) b (Nat.mul_pos hu ha) (by dsimp only [L]; ring) (h*k*((a:ZMod b)⁻¹).val)
  simp only [Int.cast_mul,Int.cast_natCast,Nat.cast_mul,ZMod.natCast_zmod_val] at hw
  simp only [lagIntKernel,dif_neg hb.ne',Int.cast_neg,neg_mul,neg_neg]
  convert hw using 2 <;> try dsimp only [lagCrtShift] <;> push_cast <;> ring

private theorem lag_shift_total (u a b k : ℕ) (ha : 0<a) (hb : 0<b) (hab : a.Coprime b) :
    Nat.ModEq (u*(a*b)) (lagCrtShift u a b k+lagCrtShift u b a k) (u*k) := by
  have h₁:=lag_shift_congruences u a b k hb hab
  have h₂:=lag_shift_congruences u b a k ha hab.symm
  have he : (u*a).lcm (u*b)=u*(a*b) := by rw [Nat.lcm_mul_left,hab.lcm_eq_mul]
  rw [←he,←Nat.modEq_and_modEq_iff_modEq_lcm]
  exact ⟨by simpa only [Nat.zero_add] using h₁.1.add h₂.2,by simpa only [Nat.add_zero] using h₁.2.add h₂.1⟩

/-- The two different inverse factors at the opposite ends of the actual
CRT interval appear with opposite signs. -/
theorem chen_crt_physical_lag_endpoints (u a b M J k : ℕ) (hu : 0<u) (ha : 0<a) (hb : 0<b)
    (hab : a.Coprime b) (hk : u*k≤J) (h : ℤ) :
    let L := u*(a*b)
    letI : NeZero L:=⟨(Nat.mul_pos hu (Nat.mul_pos ha hb)).ne'⟩
    (ZMod.stdAddChar (h:ZMod L)-1)*intervalFourier L ((M+lagCrtShift u a b k:ℕ):ℤ) (J-u*k) (h:ZMod L) =
    ZMod.stdAddChar ((h:ZMod L)*(M:ZMod L))*
      (ZMod.stdAddChar ((h:ZMod L)*(J:ZMod L))*lagIntKernel a h b k-lagIntKernel b (-h) a k) := by
  let L := u*(a*b)
  letI : NeZero L:=⟨(Nat.mul_pos hu (Nat.mul_pos ha hb)).ne'⟩
  let s := lagCrtShift u a b k
  let t := lagCrtShift u b a k
  let c := (h:ZMod L)
  let E := ZMod.stdAddChar (N:=L)
  have ht : (s:ZMod L)+(t:ZMod L)=((u*k:ℕ):ZMod L) := by
    rw [←Nat.cast_add]; exact (ZMod.natCast_eq_natCast_iff ..).mpr (lag_shift_total u a b k ha hb hab)
  have hlow : E (c*s)=lagIntKernel b (-h) a k := lag_character_lower u a b k hu ha hb h
  have hupper : E (-c*t)=lagIntKernel a h b k := by
    letI : NeZero a:=⟨ha.ne'⟩
    have hw := lag_character_scale L (u*b) a (Nat.mul_pos hu hb) (by dsimp only [L]; ring) ((-h)*k*((b:ZMod a)⁻¹).val)
    simp only [Int.cast_mul,Int.cast_neg,Int.cast_natCast,Nat.cast_mul,ZMod.natCast_zmod_val] at hw
    dsimp only [E,c,t,lagIntKernel]; rw [dif_neg ha.ne']
    convert hw using 2 <;> simp only [lagCrtShift,Nat.cast_mul,neg_mul] <;> ring
  have hpow : E c^(J-u*k)=E (c*(J-u*k:ℕ)) := by rw [←AddChar.map_nsmul_eq_pow,nsmul_eq_mul,mul_comm]
  have he : c*((M:ZMod L)+s)+c*(J-u*k:ℕ)=c*M+c*J+(-c)*t := by
    rw [Nat.cast_sub hk,←ht]; ring
  have hl : c*((M:ZMod L)+s)=c*M+c*s := by ring
  change (E c-1)*intervalFourier L ((M+s:ℕ):ℤ) (J-u*k) c=E (c*M)*(E (c*J)*lagIntKernel a h b k-lagIntKernel b (-h) a k)
  rw [intervalFourier_eq_geom,Int.cast_natCast,Nat.cast_add]
  calc _ = E (c*((M:ZMod L)+s))*((∑j∈range (J-u*k),E c^j)*(E c-1)) := by ring
       _ = E (c*((M:ZMod L)+s)+c*(J-u*k:ℕ))-E (c*((M:ZMod L)+s)) := by rw [geom_sum_mul,hpow,mul_sub,mul_one,←AddChar.map_add_eq_mul]
       _ = _ := by rw [he,hl,AddChar.map_add_eq_mul,AddChar.map_add_eq_mul,AddChar.map_add_eq_mul,hlow,hupper]; ring

#print axioms chen_crt_physical_lag_endpoints

private theorem lag_kernel_int_pos (b h a k : ℕ) :
    lagIntKernel b (h:ℤ) a k=lag_signed_kernel false b h a k := by
  by_cases h₀ : b=0 <;> simp [h₀,lagIntKernel,lag_signed_kernel,lag_kernel]

private theorem lag_kernel_int_neg (b h a k : ℕ) :
    lagIntKernel b (-(h:ℤ)) a k=lag_signed_kernel true b h a k := by
  by_cases h₀ : b=0
  · simp [h₀,lagIntKernel,lag_signed_kernel,lag_kernel]
  letI : NeZero b:=⟨h₀⟩
  simp [lagIntKernel,lag_signed_kernel,lag_kernel,h₀,neg_mul,AddChar.map_neg_eq_conj]

private def lagModeSign (s : Bool) (h : ℕ) : ℤ := if s then -(h:ℤ) else (h:ℤ)

private theorem lag_signed_integer (s : Bool) (b h a k : ℕ) :
    lagIntKernel b (lagModeSign s h) a k=lag_signed_kernel s b h a k := by
  cases s <;> simp only [lagModeSign,Bool.false_eq_true,if_false,if_true,lag_kernel_int_pos,lag_kernel_int_neg]

private theorem lag_sign_neg (s : Bool) (h : ℕ) : -lagModeSign s h=lagModeSign (!s) h := by
  cases s <;> simp [lagModeSign]

private theorem lag_character_denominator (L h : ℕ) [NeZero L] (hh : 0<h) (hhalf : 2*h≤L) (s : Bool) :
    4*(h:ℝ)≤L*‖ZMod.stdAddChar ((lagModeSign s h:ℤ):ZMod L)-1‖ := by
  have hz := stdAddChar_sub_one_lower (q:=L) h (by omega)
  have hc : (h:ℝ)≤(L:ℝ)-h := by
    have ht : (2:ℝ)*h≤L := by exact_mod_cast hhalf
    linarith
  rw [min_eq_left hc] at hz
  cases s with
  | false => simpa only [lagModeSign,Bool.false_eq_true,if_false,Int.cast_natCast] using hz
  | true =>
    have he : ZMod.stdAddChar ((lagModeSign true h:ℤ):ZMod L)-1=(starRingEnd ℂ) (ZMod.stdAddChar (h:ZMod L)-1) := by
      simp [lagModeSign,AddChar.map_neg_eq_conj]
    rw [he,Complex.norm_conj]; exact hz

open OAI.Problem337.RealPhase in
private def lagPhysicalMode (u a b M J H T : ℕ) (I : Finset ℕ) (α β : ℕ→ℂ) (ξ : ℝ) (z : ℤ) : ℂ :=
  let L := u*(a*b)
  if hl : L=0 then 0 else
    letI : NeZero L:=⟨hl⟩
    (L:ℂ)⁻¹*∑m∈I,α m*reciprocalValue L (2*z) m*∑k∈range T,
      (phase (ξ*m*k)*(((H-u*m*k:ℕ):ℂ)*β k))*intervalFourier L ((M+lagCrtShift u a b k:ℕ):ℤ) (J-u*k) (z:ZMod L)

open OAI.Problem337.RealPhase in
private def lagPhysicalEndpoint (s : Bool) (u a b H T h : ℕ) (I : Finset ℕ) (α β : ℕ→ℂ) (ξ : ℝ) (d : ℤ) : ℂ :=
  ∑m∈I,α m*reciprocalValue (u*(a*b)) d m*∑k∈range T,lag_signed_kernel s b h a k*(phase (ξ*m*k)*(((H-u*m*k:ℕ):ℂ)*β k))

open OAI.Problem337.RealPhase in
set_option maxHeartbeats 700000 in
private theorem lag_mode_pair (s : Bool) (u a b M J H T h : ℕ) (I : Finset ℕ) (α β : ℕ→ℂ) (ξ : ℝ)
    (hu : 0<u) (ha : 0<a) (hb : 0<b) (hab : a.Coprime b) (hh : 0<h) (hhalf : 2*h≤u*(a*b)) (hJT : u*T≤J) :
    ‖lagPhysicalMode u a b M J H T I α β ξ (lagModeSign s h)‖≤(h:ℝ)⁻¹*
      (‖lagPhysicalEndpoint s u b a H T h I α β ξ (2*lagModeSign s h)‖+
       ‖lagPhysicalEndpoint (!s) u a b H T h I α β ξ (2*lagModeSign s h)‖) := by
  let L := u*(a*b)
  have hL : 0<L := Nat.mul_pos hu (Nat.mul_pos ha hb)
  letI : NeZero L:=⟨hL.ne'⟩
  let z := lagModeSign s h
  let γ := ZMod.stdAddChar (z:ZMod L)-1
  let P (n : ℕ) := ZMod.stdAddChar ((z:ZMod L)*(n:ZMod L))
  let g (m : ℕ) := α m*reciprocalValue L (2*z) m
  let f (m k : ℕ) := phase (ξ*m*k)*(((H-u*m*k:ℕ):ℂ)*β k)
  let W (k : ℕ) := intervalFourier L ((M+lagCrtShift u a b k:ℕ):ℤ) (J-u*k) (z:ZMod L)
  let K₁ (k : ℕ) := lag_signed_kernel s a h b k
  let K₂ (k : ℕ) := lag_signed_kernel (!s) b h a k
  let U₁ := lagPhysicalEndpoint s u b a H T h I α β ξ (2*z)
  let U₂ := lagPhysicalEndpoint (!s) u a b H T h I α β ξ (2*z)
  let V := lagPhysicalMode u a b M J H T I α β ξ z
  have hk (k : ℕ) (hk : k∈range T) : γ*W k=P M*(P J*K₁ k-K₂ k) := by
    have hden := chen_crt_physical_lag_endpoints u a b M J k hu ha hb hab ((Nat.mul_le_mul_left u (mem_range.mp hk).le).trans hJT) z
    simpa only [γ,W,P,K₁,K₂,z,lag_sign_neg,lag_signed_integer] using hden
  have h₁ : U₁=∑m∈I,g m*∑k∈range T,K₁ k*f m k := by
    dsimp only [U₁,lagPhysicalEndpoint,g,K₁,f,L]; rw [Nat.mul_comm b a]
  have h₂ : U₂=∑m∈I,g m*∑k∈range T,K₂ k*f m k := rfl
  have hV : V=(L:ℂ)⁻¹*∑m∈I,g m*∑k∈range T,f m k*W k := by
    have hn : u*(a*b)≠0 := hL.ne'
    simp only [V,lagPhysicalMode,dif_neg hn] <;> rfl
  have hLc : (L:ℂ)≠0 := by exact_mod_cast hL.ne'
  have hmode : (L:ℂ)*γ*V=P M*(P J*U₁-U₂) := by
    rw [hV,h₁,h₂]
    have halg (v : ℂ) : (L:ℂ)*γ*((L:ℂ)⁻¹*v)=γ*v := by field_simp
    rw [halg]; simp only [mul_sub,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl; intro m _
    apply sum_congr rfl; intro k hk'
    linear_combination (g m*f m k)*(hk k hk')
  have hbound : ((L:ℝ)*‖γ‖)*‖V‖≤‖U₁‖+‖U₂‖ := calc
    _ = ‖(L:ℂ)*γ*V‖ := by rw [norm_mul,norm_mul,Complex.norm_natCast]
    _ ≤ _ := by
      rw [hmode,norm_mul]; dsimp only [P]; rw [stdAddChar_norm,one_mul]
      apply (norm_sub_le ..).trans_eq; rw [norm_mul,stdAddChar_norm,one_mul]
  have hd := lag_character_denominator L h hh hhalf s
  have hpos : (0:ℝ)<h := by exact_mod_cast hh
  change ‖V‖≤(h:ℝ)⁻¹*(‖U₁‖+‖U₂‖)
  rw [inv_mul_eq_div]; apply (le_div_iff₀ hpos).mpr
  rw [mul_comm]; exact (mul_le_mul_of_nonneg_right ((by linarith : (h:ℝ)≤4*h).trans hd) (norm_nonneg _)).trans hbound

#print axioms lag_mode_pair

private theorem lag_mode_abs (s : Bool) (h : ℕ) : (2*lagModeSign s h).natAbs=2*h := by
  cases s <;> simp [lagModeSign,Int.natAbs_mul]

private def lagCenteredBudget (B Z T H q : ℕ) (D : ℝ) (c : ℤ) (ξ : ℝ) :=
  let X : ℕ := (2*Z)^2+1
  let E := 2*((X:ℝ)+(2*B:ℝ)^2*(harmonic ((2*B)^2):ℝ))*(8*B*D^3*D)+128*Real.pi^2*X
  (3+4*Real.pi*|ξ-(c:ℝ)/q| *B*T)*(2*H*Real.sqrt ((D*E)*(q*(2*((2*Z:ℝ)^2+T*(2*Z)*D*(harmonic (2*Z):ℝ))*T))))

private theorem lag_endpoint_average (sgn sd : Bool) (q u B Z T h H : ℕ) [NeZero q] (c : ℤ) (ξ : ℝ)
    (hu : 0<u) (hB : 0<B) (hZ : 0<Z) (hh : 0<h) (I : Finset ℕ) (hI : I⊆Icc B (2*B))
    (α β : ℕ→ℂ) (hα : ∀m∈I,‖α m‖≤1) (hβ : ∀k∈range T,‖β k‖≤1)
    (D : ℝ) (hD : 0≤D) (hD' : ∀m∈I,(m.divisors.card:ℝ)≤D)
    (hDZ : ∀x : ℕ,x≤(2*Z)^2 → (x.divisors.card:ℝ)≤D)
    (hdD : ((2*h).divisors.card:ℝ)≤D) (hhD : (h.divisors.card:ℝ)≤D)
    (S : Finset (ℕ×ℕ)) (hS : ∀p∈S,p.1∈Ioo 0 (2*Z) ∧ p.2∈Ioo 0 (2*Z) ∧ p.1.Coprime p.2 ∧ 2*h≤u*(p.1*p.2)) :
    (∑p∈S,‖lagPhysicalEndpoint sgn u p.2 p.1 H T h I α β ξ (2*lagModeSign sd h)‖)≤lagCenteredBudget B Z T H q D c ξ := by
  let d := 2*lagModeSign sd h
  have hdabs : d.natAbs=2*h := lag_mode_abs sd h
  have hd : d≠0 := by intro hz; rw [hz,Int.natAbs_zero] at hdabs; omega
  have hS' (p : ℕ×ℕ) (hp : p∈S) : p.1∈Icc 1 (2*Z) ∧ p.2<2*Z ∧ p.2.Coprime p.1 ∧ d.natAbs≤2*(u*(p.1*p.2)) := by
    obtain ⟨ha,hb,hc,hθ⟩:=hS p hp
    refine ⟨mem_Icc.mpr ⟨(mem_Ioo.mp ha).1,(mem_Ioo.mp ha).2.le⟩,(mem_Ioo.mp hb).2,hc.symm,?_⟩
    rw [hdabs]; omega
  have h := chen_crt_real_signed_modes sgn q u B Z T h H c ξ hu hB hZ hh I hI α hα d hd D hD hD' hDZ β hβ S hS'
  dsimp only at h; rw [hdabs] at h
  dsimp only [lagCenteredBudget]
  have hHB : 0≤(harmonic ((2*B)^2):ℝ) := by exact_mod_cast (harmonic_pos (by positivity : (2*B)^2≠0)).le
  have hHZ : 0≤(harmonic (2*Z):ℝ) := by exact_mod_cast (harmonic_pos (by positivity : 2*Z≠0)).le
  apply le_trans _ (h.trans (by gcongr))
  apply le_of_eq; apply sum_congr rfl; intro p hp
  dsimp only [lagPhysicalEndpoint]; rw [Nat.mul_comm p.2 p.1]

theorem chen_actual_crt_mode_average (s : Bool) (q u B Z T h H M J : ℕ) [NeZero q] (c : ℤ) (ξ : ℝ)
    (hu : 0<u) (hB : 0<B) (hZ : 0<Z) (hh : 0<h) (hJT : u*T≤J) (I : Finset ℕ) (hI : I⊆Icc B (2*B))
    (α β : ℕ→ℂ) (hα : ∀m∈I,‖α m‖≤1) (hβ : ∀k∈range T,‖β k‖≤1)
    (D : ℝ) (hD : 0≤D) (hD' : ∀m∈I,(m.divisors.card:ℝ)≤D)
    (hDZ : ∀x : ℕ,x≤(2*Z)^2 → (x.divisors.card:ℝ)≤D)
    (hdD : ((2*h).divisors.card:ℝ)≤D) (hhD : (h.divisors.card:ℝ)≤D)
    (S : Finset (ℕ×ℕ)) (hS : ∀p∈S,p.1∈Ioo 0 (2*Z) ∧ p.2∈Ioo 0 (2*Z) ∧ p.1.Coprime p.2 ∧ 2*h≤u*(p.1*p.2)) :
    (∑p∈S,‖lagPhysicalMode u p.1 p.2 M J H T I α β ξ (lagModeSign s h)‖)≤
      (h:ℝ)⁻¹*(2*lagCenteredBudget B Z T H q D c ξ) := by
  classical
  let E := lagCenteredBudget B Z T H q D c ξ
  let z := lagModeSign s h
  let W (sgn : Bool) (a b : ℕ) := ‖lagPhysicalEndpoint sgn u a b H T h I α β ξ (2*z)‖
  have h₁ := lag_endpoint_average s s q u B Z T h H c ξ hu hB hZ hh I hI α β hα hβ D hD hD' hDZ hdD hhD S hS
  let S' := S.image Prod.swap
  have ht (p : ℕ×ℕ) (hp : p∈S') : p.1∈Ioo 0 (2*Z) ∧ p.2∈Ioo 0 (2*Z) ∧ p.1.Coprime p.2 ∧ 2*h≤u*(p.1*p.2) := by
    obtain ⟨r,hr,rfl⟩:=mem_image.mp hp; obtain ⟨h₁,h₂,h₃,h₄⟩:=hS r hr
    exact ⟨h₂,h₁,h₃.symm,by simpa only [Prod.fst_swap,Prod.snd_swap,Nat.mul_comm r.2 r.1] using h₄⟩
  have h₂ := lag_endpoint_average (!s) s q u B Z T h H c ξ hu hB hZ hh I hI α β hα hβ D hD hD' hDZ hdD hhD S' ht
  dsimp only [S'] at h₂; rw [sum_image (fun x _ y _ hxy=>Prod.swap_injective hxy)] at h₂
  have hrow (p : ℕ×ℕ) (hp : p∈S) := lag_mode_pair s u p.1 p.2 M J H T h I α β ξ hu (mem_Ioo.mp (hS p hp).1).1
    (mem_Ioo.mp (hS p hp).2.1).1 (hS p hp).2.2.1 hh (hS p hp).2.2.2 hJT
  apply (sum_le_sum hrow).trans; rw [←mul_sum,sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (add_le_add h₁ h₂).trans_eq (by ring)

#print axioms chen_actual_crt_mode_average

open private reciprocalValue_congr from Conjectures.Goldbach.ChenShortTargetDispersion

open OAI.Problem337.RealPhase in
private theorem lag_actual_centered_expansion (u a b M J H T : ℕ) (hu : 0<u) (ha : 0<a) (hb : 0<b)
    (hab : a.Coprime b) (ho : Nat.Coprime 2 (u*(a*b))) (I : Finset ℕ) (α β : ℕ→ℂ) (θ : ℝ) :
    (∑m∈I,∑k∈range T,(α m*β k)*chenDispersionCenteredRow (u*a) (u*b) (u*k) M (J-u*k) H ((u*k:ℕ)*θ) (fun _=>1) m)=
      ∑h∈Ioo 0 (u*(a*b)),lagPhysicalMode u a b M J H T I α β (θ*u) (h:ℤ) := by
  let L := u*(a*b)
  have hL : 0<L := Nat.mul_pos hu (Nat.mul_pos ha hb)
  have hn : u*(a*b)≠0 := hL.ne'
  letI : NeZero L:=⟨hL.ne'⟩
  have he (m k : ℕ) := chen_actual_centered_lag_fourier u a b k M J H m L rfl hu ha hb hab ho θ
  simp_rw [he]
  simp only [lagPhysicalMode,dif_neg hn,mul_sum,Int.cast_natCast]
  rw [sum_comm (s:=Ioo 0 L) (t:=I)]; apply sum_congr rfl; intro m hm
  rw [sum_comm (s:=Ioo 0 L) (t:=range T)]; apply sum_congr rfl; intro k hk
  apply sum_congr rfl; intro h hh; ring

private theorem lag_mode_congr (u a b M J H T : ℕ) (hu : 0<u) (ha : 0<a) (hb : 0<b)
    (I : Finset ℕ) (α β : ℕ→ℂ) (ξ : ℝ) (z t : ℤ)
    (he : (z:ZMod (u*(a*b)))=(t:ZMod (u*(a*b)))) :
    lagPhysicalMode u a b M J H T I α β ξ z=lagPhysicalMode u a b M J H T I α β ξ t := by
  let L := u*(a*b)
  have hL : 0<L := Nat.mul_pos hu (Nat.mul_pos ha hb)
  have hn : u*(a*b)≠0 := hL.ne'
  have hf (m : ℕ) := reciprocalValue_congr L m hL (2*z) (2*t) (by push_cast; rw [he])
  dsimp only [L] at hf
  simp only [lagPhysicalMode,dif_neg hn,he,hf]

private theorem lag_half_pairing (L K : ℕ) (hLK : L≤K) (F : ℤ→ℝ) (hf : ∀z,0≤F z)
    (hmod : ∀h∈Ioo 0 L,F (h:ℤ)=F (-((L-h:ℕ):ℤ))) :
    (∑h∈Ioo 0 L,F (h:ℤ))≤∑h∈(Icc 1 K).filter (fun h=>2*h≤L),(F (h:ℤ)+F (-(h:ℤ))) := by
  let A := (Ioo 0 L).filter (fun h=>2*h≤L)
  let N := (Ioo 0 L).filter (fun h=>¬2*h≤L)
  let P := (Icc 1 K).filter (fun h=>2*h≤L)
  have hA : A⊆P := by
    intro h hh; obtain ⟨hl,hr⟩:=mem_filter.mp hh; obtain ⟨h₁,h₂⟩:=mem_Ioo.mp hl
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h₁,h₂.le.trans hLK⟩,hr⟩
  have hN : N.image (fun h=>L-h)⊆P := by
    intro i hi; obtain ⟨h,hh,rfl⟩:=mem_image.mp hi
    obtain ⟨hl,hr⟩:=mem_filter.mp hh; obtain ⟨h₁,h₂⟩:=mem_Ioo.mp hl
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
  have hi : Set.InjOn (fun h=>L-h) (N:Set ℕ) := by
    intro x hx y hy he
    have h₁ := (mem_Ioo.mp (mem_filter.mp hx).1).2
    have h₂ := (mem_Ioo.mp (mem_filter.mp hy).1).2
    change L-x=L-y at he; omega
  have hsplit := sum_filter_add_sum_filter_not (Ioo 0 L) (fun h=>2*h≤L) (fun h=>F (h:ℤ))
  have h₁ := sum_le_sum_of_subset_of_nonneg (f:=fun h : ℕ=>F (h:ℤ)) hA (fun h _ _=>hf _)
  have h₂ := sum_le_sum_of_subset_of_nonneg (f:=fun h : ℕ=>F (-(h:ℤ))) hN (fun h _ _=>hf _)
  rw [sum_image hi] at h₂
  have he : (∑h∈N,F (h:ℤ))=∑h∈N,F (-((L-h:ℕ):ℤ)) := sum_congr rfl (fun h hh=>hmod h (mem_filter.mp hh).1)
  change _≤∑h∈P,_; rw [←hsplit,sum_add_distrib]
  exact add_le_add h₁ (he.le.trans h₂)

private def lagCenteredPhysicalSum (u a b M J H T : ℕ) (I : Finset ℕ) (α β : ℕ→ℂ) (θ : ℝ) :=
  ∑m∈I,∑k∈range T,(α m*β k)*chenDispersionCenteredRow (u*a) (u*b) (u*k) M (J-u*k) H ((u*k:ℕ)*θ) (fun _=>1) m

private theorem lag_centered_split_halves (u a b M J H T K : ℕ) (hu : 0<u) (ha : 0<a) (hb : 0<b)
    (hab : a.Coprime b) (ho : Nat.Coprime 2 (u*(a*b))) (hK : u*(a*b)≤K) (I : Finset ℕ) (α β : ℕ→ℂ) (θ : ℝ) :
    ‖lagCenteredPhysicalSum u a b M J H T I α β θ‖≤
      ∑h∈(Icc 1 K).filter (fun h=>2*h≤u*(a*b)),
        (‖lagPhysicalMode u a b M J H T I α β (θ*u) (lagModeSign false h)‖+
        ‖lagPhysicalMode u a b M J H T I α β (θ*u) (lagModeSign true h)‖) := by
  let L := u*(a*b)
  let w (z : ℤ) := lagPhysicalMode u a b M J H T I α β (θ*u) z
  have hc (h : ℕ) (hh : h∈Ioo 0 L) : ‖w (h:ℤ)‖=‖w (-((L-h:ℕ):ℤ))‖ := by
    apply congrArg norm; apply lag_mode_congr u a b M J H T hu ha hb
    have hle := (mem_Ioo.mp hh).2.le
    simp only [Int.cast_neg,Int.cast_natCast,Nat.cast_sub hle,Int.cast_sub]
    change (h:ZMod L)=-((L:ZMod L)-(h:ZMod L))
    rw [ZMod.natCast_self,zero_sub,neg_neg]
  dsimp only [lagCenteredPhysicalSum]; rw [lag_actual_centered_expansion u a b M J H T hu ha hb hab ho]
  exact (norm_sum_le ..).trans (lag_half_pairing L K hK (fun z=>‖w z‖) (fun _=>norm_nonneg _) hc)

/-- The CRT moduli here are physical. The signed sum is taken over all lags
and the complete nonzero Fourier spectrum of each original centered row. -/
theorem chen_actual_centered_lag_mean (q u B Z T H M J : ℕ) [NeZero q] (c : ℤ) (θ : ℝ)
    (hu : 0<u) (hB : 0<B) (hZ : 0<Z) (hJT : u*T≤J) (I : Finset ℕ) (hI : I⊆Icc B (2*B))
    (α β : ℕ→ℂ) (hα : ∀m∈I,‖α m‖≤1) (hβ : ∀k∈range T,‖β k‖≤1)
    (D : ℝ) (hD : 0≤D) (hτ : ∀n : ℕ,n≤2*max B (u*(2*Z)^2) → (n.divisors.card:ℝ)≤D)
    (S : Finset (ℕ×ℕ)) (hS : ∀p∈S,p.1∈Ioo 0 (2*Z) ∧ p.2∈Ioo 0 (2*Z) ∧ p.1.Coprime p.2 ∧ Nat.Coprime 2 (u*(p.1*p.2))) :
    (∑p∈S,‖lagCenteredPhysicalSum u p.1 p.2 M J H T I α β θ‖)≤
      (4*(harmonic (u*(2*Z)^2):ℝ))*lagCenteredBudget B Z T H q D c (θ*u) := by
  classical
  let K := u*(2*Z)^2
  let E := lagCenteredBudget B Z T H q D c (θ*u)
  let W (s : Bool) (p : ℕ×ℕ) (h : ℕ) := ‖lagPhysicalMode u p.1 p.2 M J H T I α β (θ*u) (lagModeSign s h)‖
  let G (h : ℕ) := S.filter (fun p=>2*h≤u*(p.1*p.2))
  have hD' (m : ℕ) (hm : m∈I) : (m.divisors.card:ℝ)≤D := hτ m ((mem_Icc.mp (hI hm)).2.trans (Nat.mul_le_mul_left 2 (le_max_left ..)))
  have hDZ (x : ℕ) (hx : x≤(2*Z)^2) : (x.divisors.card:ℝ)≤D := by
    have hl : (2*Z)^2≤K := Nat.le_mul_of_pos_left _ hu
    apply hτ; exact (hx.trans hl).trans (by have := le_max_right B K; omega)
  have hpair (h : ℕ) (hh : h∈Icc 1 K) (s : Bool) : (∑p∈G h,W s p h)≤(h:ℝ)⁻¹*(2*E) := by
    have hp := mem_Icc.mp hh
    have hT := (Nat.mul_le_mul_left 2 (hp.2.trans (le_max_right B K)))
    apply chen_actual_crt_mode_average s q u B Z T h H M J c (θ*u) hu hB hZ hp.1 hJT I hI α β hα hβ D hD hD' hDZ (hτ _ hT) (hτ h (by omega))
    intro p hp; obtain ⟨hp,hhp⟩:=mem_filter.mp hp; exact ⟨(hS p hp).1,(hS p hp).2.1,(hS p hp).2.2.1,hhp⟩
  have hrow (p : ℕ×ℕ) (hp : p∈S) :
      ‖lagCenteredPhysicalSum u p.1 p.2 M J H T I α β θ‖≤∑h∈Icc 1 K,if 2*h≤u*(p.1*p.2) then W false p h+W true p h else 0 := by
    obtain ⟨h₁,h₂,hc,ho⟩:=hS p hp
    have hLK : u*(p.1*p.2)≤K := Nat.mul_le_mul_left _ ((Nat.mul_le_mul (mem_Ioo.mp h₁).2.le (mem_Ioo.mp h₂).2.le).trans_eq (sq (2*Z)).symm)
    rw [←sum_filter]; exact lag_centered_split_halves u p.1 p.2 M J H T K hu (mem_Ioo.mp h₁).1 (mem_Ioo.mp h₂).1 hc ho hLK I α β θ
  apply (sum_le_sum hrow).trans; rw [sum_comm]
  have hi (h : ℕ) (hh : h∈Icc 1 K) :
      (∑p∈S,if 2*h≤u*(p.1*p.2) then W false p h+W true p h else 0)≤(h:ℝ)⁻¹*(4*E) := by
    rw [←sum_filter,sum_add_distrib]
    exact (add_le_add (hpair h hh false) (hpair h hh true)).trans_eq (by ring)
  apply (sum_le_sum hi).trans_eq
  rw [←sum_mul,harmonic_eq_sum_Icc]; push_cast; ring

#print axioms chen_actual_centered_lag_mean

set_option maxRecDepth 2000 in
set_option maxHeartbeats 650000 in
/-- A dyadic common factor at the disputed central scale. Multiplication by
the remaining gcd permits summation over that gcd at a harmonic cost. -/
private theorem lag_budget_balanced (v e g B Z T H q K : ℕ) (c : ℤ) (ξ D : ℝ)
    (hv : 1≤v) (he : 1≤e) (hg : 1≤g) (hD : 1≤D)
    (hB : B≤e*v^36) (hZ : g*Z≤2*v^36) (hT : g*T≤2*v^6) (hq : q≤2*v^4)
    (hDpow : (v:ℝ)^6*D^2≤(v:ℝ)^36)
    (hHB : (harmonic ((2*B)^2):ℝ)≤2*D) (hHZ : (harmonic (2*Z):ℝ)≤2*D) (hHK : (harmonic K:ℝ)≤2*D)
    (hη : |ξ-(c:ℝ)/q| *B*T≤2) :
    (g:ℝ)*(4*(harmonic K:ℝ)*lagCenteredBudget B Z T H q D c ξ)≤
      2000000*(H:ℝ)*(e:ℝ)^2*D^4*(v:ℝ)^95 := by
  let N := (v:ℝ)^36
  let X := ((2*Z)^2+1:ℕ)
  let E := 2*((X:ℝ)+(2*B:ℝ)^2*(harmonic ((2*B)^2):ℝ))*(8*B*D^3*D)+128*Real.pi^2*X
  let R := 2*((2*Z:ℝ)^2+T*(2*Z)*D*(harmonic (2*Z):ℝ))
  have hvR : (1:ℝ)≤v := by exact_mod_cast hv
  have heR : (1:ℝ)≤e := by exact_mod_cast he
  have hgR : (1:ℝ)≤g := by exact_mod_cast hg
  have hN : 1≤N := one_le_pow₀ hvR
  have hD₀ := zero_le_one.trans hD
  have hbR : (B:ℝ)≤e*N := by dsimp only [N]; exact_mod_cast hB
  have hzR : (g:ℝ)*Z≤2*N := by dsimp only [N]; exact_mod_cast hZ
  have htR : (g:ℝ)*T≤2*(v:ℝ)^6 := by exact_mod_cast hT
  have hZ' : (Z:ℝ)≤2*N := (le_mul_of_one_le_left (Nat.cast_nonneg _) hgR).trans hzR
  have hT' : (T:ℝ)≤2*(v:ℝ)^6 := (le_mul_of_one_le_left (Nat.cast_nonneg _) hgR).trans htR
  have hqr : (q:ℝ)≤2*(v:ℝ)^4 := by exact_mod_cast hq
  have hHB₀ : 0≤(harmonic ((2*B)^2):ℝ) := OAI.LargePrimeGaps.harmonic_real_nonneg _
  have hHZ₀ : 0≤(harmonic (2*Z):ℝ) := OAI.LargePrimeGaps.harmonic_real_nonneg _
  have hX : (X:ℝ)≤17*N^2 := by
    dsimp only [X]; push_cast
    nlinarith only [pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) Z) hZ' 2,one_le_pow₀ hN (n:=2)]
  have hE : E≤35216*(e:ℝ)^4*N^3*D^5 := by
    have hs : (X:ℝ)+(2*B:ℝ)^2*(harmonic ((2*B)^2):ℝ)≤25*(e:ℝ)^2*N^2*D := calc
      _ ≤ 17*N^2+(2*(e*N))^2*(2*D) := by gcongr
      _ ≤ _ := by
        have hc : (1:ℝ)≤(e:ℝ)^2*D := one_le_mul_of_one_le_of_one_le (one_le_pow₀ heR) hD
        nlinarith only [mul_le_mul_of_nonneg_left hc (show 0≤17*N^2 by positivity)]
    have hb : 8*(B:ℝ)*D^3*D≤8*(e*N)*D^4 := calc
      _ ≤ 8*(e*N)*D^3*D := by gcongr
      _ = _ := by ring
    have hπ : Real.pi^2≤16 := by nlinarith only [pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_four.le 2]
    have hnn : 0≤(X:ℝ)+(2*B:ℝ)^2*(harmonic ((2*B)^2):ℝ) := by positivity
    have hec : (1:ℝ)≤(e:ℝ)^3*N*D^5 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ heR) hN) (one_le_pow₀ hD)
    have h₀ : E≤400*(e:ℝ)^3*N^3*D^5+34816*N^2 := calc
      _ ≤ 2*(25*(e:ℝ)^2*N^2*D)*(8*(e*N)*D^4)+128*16*(17*N^2) := by dsimp only [E]; gcongr
      _ = _ := by ring
    have h₁ : (e:ℝ)^3≤(e:ℝ)^4 := pow_le_pow_right₀ heR (by decide)
    apply h₀.trans
    nlinarith only [mul_le_mul_of_nonneg_left hec (show 0≤34816*N^2 by positivity),mul_le_mul_of_nonneg_right h₁ (show 0≤35216*N^3*D^5 by positivity)]
  have hR : (g:ℝ)^2*R≤64*N^2 := calc
    _ ≤ 2*((2*(g*Z:ℝ))^2+2*((g:ℝ)*T)*((g:ℝ)*Z)*D*(2*D)) := by
      dsimp only [R]
      calc _ = 2*((2*(g*Z:ℝ))^2+2*((g:ℝ)*T)*((g:ℝ)*Z)*D*(harmonic (2*Z):ℝ)) := by ring
           _ ≤ _ := by gcongr
    _ ≤ 2*((2*(2*N))^2+2*(2*(v:ℝ)^6)*(2*N)*D*(2*D)) := by gcongr
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hDpow (show 0≤32*N by positivity)]
  have hrad : (g:ℝ)*Real.sqrt ((D*E)*(q*(R*T)))≤3500*(e:ℝ)^2*D^3*(v:ℝ)^95 := by
    have he₀ : 0≤E := by dsimp only [E]; positivity
    have hr₀ : 0≤R := by dsimp only [R]; positivity
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    calc _ = D*E*q*((g:ℝ)^2*R)*T := by ring
         _ ≤ D*(35216*(e:ℝ)^4*N^3*D^5)*(2*(v:ℝ)^4)*(64*N^2)*(2*(v:ℝ)^6) := by gcongr
         _ ≤ _ := calc
           _ = 9015296*((e:ℝ)^4*D^6*(v:ℝ)^190) := by dsimp only [N]; ring
           _ ≤ 12250000*((e:ℝ)^4*D^6*(v:ℝ)^190) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
           _ = _ := by ring
  have hphase : 3+4*Real.pi*|ξ-(c:ℝ)/q| *B*T≤35 := by
    have hx := mul_le_mul_of_nonneg_left hη (show 0≤4*Real.pi by positivity)
    nlinarith only [hx,Real.pi_lt_four]
  change (g:ℝ)*(4*(harmonic K:ℝ)*((3+4*Real.pi*|ξ-(c:ℝ)/q| *B*T)*(2*H*Real.sqrt ((D*E)*(q*(R*T))))))≤_
  calc _ = 4*(harmonic K:ℝ)*(3+4*Real.pi*|ξ-(c:ℝ)/q| *B*T)*(2*H)*((g:ℝ)*Real.sqrt ((D*E)*(q*(R*T)))) := by ring
       _ ≤ 4*(2*D)*35*(2*H)*(3500*(e:ℝ)^2*D^3*(v:ℝ)^95) := by gcongr
       _ ≤ _ := calc
         _ = 1960000*((H:ℝ)*(e:ℝ)^2*D^4*(v:ℝ)^95) := by ring
         _ ≤ 2000000*((H:ℝ)*(e:ℝ)^2*D^4*(v:ℝ)^95) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
         _ = _ := by ring

#print axioms lag_budget_balanced

private def lagSignedPairs (u r t M J H K : ℕ) (I : Finset ℕ) (θ : ℝ) : ℂ :=
  ∑d∈Ioc 0 K,if (u*r).gcd (u*t)∣d then ∑m∈I,chenDispersionCenteredRow (u*r) (u*t) d M (J-d) H ((d:ℝ)*θ) (fun _=>1) m else 0

private theorem lag_multiple_sum (K u : ℕ) (hu : 0<u) (f : ℕ→ℂ) :
    (∑d∈(Ioc 0 K).filter (fun d=>u∣d),f d)=∑k∈Ioc 0 (K/u),f (u*k) := by
  symm; apply sum_bij (fun k _=>u*k)
  · intro k hk; obtain ⟨h₁,h₂⟩:=mem_Ioc.mp hk
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hu h₁,by simpa only [Nat.mul_comm u k] using (Nat.le_div_iff_mul_le hu).mp h₂⟩,dvd_mul_right _ _⟩
  · intro i _ j _ hi; exact Nat.eq_of_mul_eq_mul_left hu hi
  · intro d hd; obtain ⟨hd,⟨k,rfl⟩⟩:=mem_filter.mp hd
    exact ⟨k,mem_Ioc.mpr ⟨Nat.pos_of_mul_pos_left (mem_Ioc.mp hd).1,(Nat.le_div_iff_mul_le hu).mpr (by simpa only [Nat.mul_comm k u] using (mem_Ioc.mp hd).2)⟩,rfl⟩
  · intro _ _; rfl

private theorem lag_pairs_reduce (u g a b M J H K : ℕ) (hu : 0<u) (hg : 0<g) (hab : a.Coprime b) (I : Finset ℕ) (θ : ℝ) :
    lagSignedPairs u (g*a) (g*b) M J H K I θ=
    lagCenteredPhysicalSum (u*g) a b M J H (K/(u*g)+1) I (fun _=>1) (fun k=>if 0<k then 1 else 0) θ := by
  let v := u*g
  have hv : 0<v := Nat.mul_pos hu hg
  have he (N : ℕ) : Ioc 0 N=(range (N+1)).filter (fun k=>0<k) := by ext k; simp only [mem_Ioc,mem_filter,mem_range]; omega
  dsimp only [lagSignedPairs,lagCenteredPhysicalSum]
  simp only [←Nat.mul_assoc u g,Nat.gcd_mul_left,hab.gcd_eq_one,Nat.mul_one,one_mul]
  rw [←sum_filter,lag_multiple_sum K v hv,he,sum_filter,sum_comm (s:=I)]
  apply sum_congr rfl; intro k _
  by_cases hk : 0<k <;> simp [hk,v]

private theorem lag_pairs_zero (u r t M J H K : ℕ) (I : Finset ℕ) (θ : ℝ) (hl : K<u*(r.gcd t)) :
    lagSignedPairs u r t M J H K I θ=0 := by
  dsimp only [lagSignedPairs]; apply sum_eq_zero; intro d hd
  have hp := mem_Ioc.mp hd
  have hn : ¬(u*r).gcd (u*t)∣d := by rw [Nat.gcd_mul_left]; intro h; have h' := Nat.le_of_dvd hp.1 h; omega
  simp [hn]

private theorem lag_pairs_by_gcd (q u B Z K H M J : ℕ) [NeZero q] (c : ℕ→ℤ) (θ : ℝ)
    (hu : 0<u) (hB : 0<B) (hZ : 0<Z) (hJK : 2*K≤J) (I : Finset ℕ) (hI : I⊆Icc B (2*B))
    (D : ℝ) (hD : 0≤D)
    (hτ : ∀g∈Icc 1 (K/u),∀n : ℕ,n≤2*max B ((u*g)*(2*(Z/g+1))^2) → (n.divisors.card:ℝ)≤D)
    (S : Finset ℕ) (hS : S⊆Icc 1 Z) (hodd : ∀r∈S,Nat.Coprime 2 (u*r)) :
    (∑p∈S×ˢS,‖lagSignedPairs u p.1 p.2 M J H K I θ‖)≤
    ∑g∈Icc 1 (K/u),4*(harmonic ((u*g)*(2*(Z/g+1))^2):ℝ)*
      lagCenteredBudget B (Z/g+1) (K/(u*g)+1) H q D (c g) (θ*(u*g:ℕ)) := by
  classical
  let f (p : ℕ×ℕ) := p.1.gcd p.2
  let w (p : ℕ×ℕ) := ‖lagSignedPairs u p.1 p.2 M J H K I θ‖
  let F := (S×ˢS).filter (fun p=>u*f p≤K)
  have hm (p : ℕ×ℕ) (hp : p∈F) : f p∈Icc 1 (K/u) := by
    obtain ⟨hP,hk⟩:=mem_filter.mp hp
    exact mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left _ (mem_Icc.mp (hS (mem_product.mp hP).1)).1,
      (Nat.le_div_iff_mul_le hu).mpr (by simpa only [Nat.mul_comm u (f p)] using hk)⟩
  have he : (∑p∈S×ˢS,w p)=∑p∈F,w p := by
    symm; apply sum_subset (filter_subset ..); intro p hp hn
    have hlarge : K<u*f p := by by_contra! h; exact hn (mem_filter.mpr ⟨hp,h⟩)
    dsimp only [w]; rw [lag_pairs_zero u p.1 p.2 M J H K I θ hlarge,norm_zero]
  change (∑p∈S×ˢS,w p)≤_; rw [he,←sum_fiberwise_of_maps_to (t:=Icc 1 (K/u)) (g:=f) hm]
  apply sum_le_sum; intro g hg
  let V := u*g
  let C := Z/g+1
  let T := K/V+1
  let P := F.filter (fun p=>f p=g)
  let red (p : ℕ×ℕ) := (p.1/g,p.2/g)
  have hg₀ := (mem_Icc.mp hg).1
  have hV : 0<V := Nat.mul_pos hu hg₀
  have hVK : V≤K := by simpa only [V,Nat.mul_comm u g] using (Nat.le_div_iff_mul_le hu).mp (mem_Icc.mp hg).2
  have hJT : V*T≤J := by
    have hvk := Nat.div_mul_le_self K V
    dsimp only [T]; rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm V (K/V)]; omega
  have hrow (p : ℕ×ℕ) (hp : p∈P) :
      p.1∈S ∧ p.2∈S ∧ g*(red p).1=p.1 ∧ g*(red p).2=p.2 ∧ (red p).1.Coprime (red p).2 := by
    obtain ⟨hf,he⟩:=mem_filter.mp hp; obtain ⟨hP,_⟩:=mem_filter.mp hf; obtain ⟨h₁,h₂⟩:=mem_product.mp hP
    change p.1.gcd p.2=g at he
    refine ⟨h₁,h₂,?_,?_,?_⟩ <;> dsimp only [red] <;> rw [←he]
    · rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)]
    · rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]
    · exact Nat.coprime_div_gcd_div_gcd (he ▸ hg₀)
  have hr (p : ℕ×ℕ) (hp : p∈P) : w p=‖lagCenteredPhysicalSum V (red p).1 (red p).2 M J H T I (fun _=>1) (fun k=>if 0<k then 1 else 0) θ‖ := by
    obtain ⟨_,_,h₁,h₂,hc⟩:=hrow p hp
    have he := lag_pairs_reduce u g (red p).1 (red p).2 M J H K hu hg₀ hc I θ
    rw [h₁,h₂] at he; exact congrArg norm he
  have hi : Set.InjOn red (P:Set (ℕ×ℕ)) := by
    intro p hp r hr he; obtain ⟨_,_,hp₁,hp₂,_⟩:=hrow p hp; obtain ⟨_,_,hr₁,hr₂,_⟩:=hrow r hr
    exact Prod.ext (hp₁.symm.trans ((congrArg (fun x : ℕ×ℕ=>g*x.1) he).trans hr₁)) (hp₂.symm.trans ((congrArg (fun x : ℕ×ℕ=>g*x.2) he).trans hr₂))
  have hred (p : ℕ×ℕ) (hp : p∈P.image red) : p.1∈Ioo 0 (2*C) ∧ p.2∈Ioo 0 (2*C) ∧ p.1.Coprime p.2 ∧ Nat.Coprime 2 (V*(p.1*p.2)) := by
    obtain ⟨r,hr,rfl⟩:=mem_image.mp hp
    obtain ⟨hs₁,hs₂,h₁,h₂,hc⟩:=hrow r hr
    have hr₁ := mem_Icc.mp (hS hs₁); have hr₂ := mem_Icc.mp (hS hs₂)
    have hp₁ : 0<(red r).1 := Nat.pos_of_mul_pos_left (h₁ ▸ hr₁.1)
    have hp₂ : 0<(red r).2 := Nat.pos_of_mul_pos_left (h₂ ▸ hr₂.1)
    have hz₁ : (red r).1≤Z/g := Nat.div_le_div_right hr₁.2
    have hz₂ : (red r).2≤Z/g := Nat.div_le_div_right hr₂.2
    have hb₁ : Nat.Coprime 2 (V*(red r).1) := by dsimp only [V]; rw [Nat.mul_assoc,h₁]; exact hodd _ hs₁
    have hb₂ : Nat.Coprime 2 (red r).2 := (hodd _ hs₂).coprime_dvd_right ((show (red r).2∣r.2 from ⟨g,by rw [←h₂,Nat.mul_comm]⟩).trans (dvd_mul_left ..))
    refine ⟨mem_Ioo.mpr ⟨hp₁,by dsimp only [C]; omega⟩,mem_Ioo.mpr ⟨hp₂,by dsimp only [C]; omega⟩,hc,?_⟩
    rw [←Nat.mul_assoc]; exact hb₁.mul_right hb₂
  have hmean := chen_actual_centered_lag_mean q V B C T H M J (c g) θ hV hB (Nat.succ_pos _) hJT I hI (fun _=>1) (fun k=>if 0<k then 1 else 0)
    (fun _ _=>by simp) (fun k _=>by split_ifs <;> simp) D hD (hτ g hg) (P.image red) hred
  rw [sum_image hi] at hmean
  exact (sum_congr rfl hr).le.trans hmean

#print axioms lag_pairs_by_gcd

open private dispersionCell dispersionClass dispersionUnitRow dispersion_cell_zero dispersionGram sharedFactor shared_factor_cross window_upper_lags shared_half_coherent shared_diagonal shared_lag_swap from Conjectures.Goldbach.ChenShortTargetWindow

private theorem lag_cell_decomposition (A B H M J s t d : ℕ) (θ : ℝ) (w : ℕ→ℂ) (hs : Nat.Coprime 2 s) :
    (∑i∈range J,w i*dispersionCell A B H s t (M+i) (M+i+d) θ)=
      if s.gcd t∣d then
       (∑n∈range B,chenDispersionCenteredRow s t d M J H ((d:ℝ)*θ) w (A+n))+
        (∑i∈range J,w i)*((s.lcm t:ℕ):ℂ)⁻¹*dispersionUnitRow A B H (s.lcm t) d θ else 0 := by
  classical
  by_cases hd : s.gcd t∣d
  · rw [if_pos hd]
    let L := s.lcm t
    let F (m : ℕ) := ((H-m*d:ℕ):ℂ)*RealPhase.phase θ^(m*d)
    let hit (m i : ℕ) : ℂ := if dispersionClass s t (M+i) (M+i+d) m then 1 else 0
    have he (m : ℕ) : RealPhase.phase ((d:ℝ)*θ)^m=RealPhase.phase θ^(m*d) := by rw [RealPhase.phase_nat_mul,←pow_mul,Nat.mul_comm]
    have hpoint (m i : ℕ) : (if dispersionClass s t (M+i) (M+i+d) m then RealPhase.phase θ^(m*d) else 0)=RealPhase.phase θ^(m*d)*hit m i := by dsimp only [hit]; split <;> simp_all
    have hu (m : ℕ) : (if m.Coprime L then F m else 0)=F m*(if m.Coprime L then 1 else 0) := by split <;> simp_all
    unfold dispersionCell; simp only [Nat.add_sub_cancel_left,hpoint,mul_sum]
    rw [sum_comm]; unfold dispersionUnitRow; change _=_+_*(∑n∈range B,if (A+n).Coprime L then F (A+n) else 0)
    simp_rw [hu]; rw [mul_sum,←sum_add_distrib]; apply sum_congr rfl; intro n _
    simp only [chenDispersionCenteredRow,he,mul_sum,sum_mul]
    rw [←sum_add_distrib]; apply sum_congr rfl; intro i _
    dsimp only [F,hit,L,dispersionClass]; ring
  · have he (i : ℕ) : dispersionCell A B H s t (M+i) (M+i+d) θ=0 :=
      dispersion_cell_zero A B H s t (M+i) (M+i+d) (by omega) hs θ (Or.inr (by simpa using hd))
    simp only [he,mul_zero,sum_const_zero,if_neg hd]

private theorem lag_signed_shared_gram (A B H M J K u : ℕ) (hu : 0<u) (S : ℕ→Finset ℕ) (w : ℕ→ℕ→ℂ) (θ : ℝ)
    (hs : ∀r∈S u,Nat.Coprime 2 (u*r)) (hw : ∀r∈S u,‖w u r‖≤1) (hcut : H≤A*(K+1)) :
    let N := Ico M (M+J)
    let G := dispersionGram A B H (sharedFactor θ (fun _=>1) w S u)
    (u:ℝ)*‖∑i∈N,∑j∈N.filter (fun j=>i<j),G j i‖≤
      (u:ℝ)*(∑p∈S u×ˢS u,‖lagSignedPairs u p.1 p.2 M J H K (Ico A (A+B)) θ‖)+
      J*∑d∈(Ioc 0 K).filter (fun d=>u∣d),∑r∈S u,∑t∈S u,(1/((r.lcm t:ℕ):ℝ))*‖dispersionUnitRow A B H (u*(r.lcm t)) d θ‖ := by
  classical
  intro N G
  have hz (i : ℕ) (_ : i∈N) (j : ℕ) (_ : j∈N) (hij : i<j) (hl : K<j-i) : G j i=0 := by
    dsimp only [G,dispersionGram]; apply sum_eq_zero; intro m _
    have hm : H≤(A+m)*(j-i) := hcut.trans (Nat.mul_le_mul (Nat.le_add_right ..) hl)
    simp [max_eq_left hij.le,min_eq_right hij.le,Nat.sub_eq_zero_of_le hm]
  rw [window_upper_lags M J K (fun i j=>G j i) hz]
  let P := S u×ˢS u
  let D := Ioc 0 K
  let z (p : ℕ×ℕ) := (starRingEnd ℂ) (w u p.1)*w u p.2
  let C (d : ℕ) (p : ℕ×ℕ) := if (u*p.1).gcd (u*p.2)∣d then ∑n∈range B,
    chenDispersionCenteredRow (u*p.1) (u*p.2) d M (J-d) H ((d:ℝ)*θ) (fun _=>1) (A+n) else 0
  let V (d : ℕ) (p : ℕ×ℕ) := if (u*p.1).gcd (u*p.2)∣d then ((J-d:ℕ):ℂ)*((u*(p.1.lcm p.2):ℕ):ℂ)⁻¹*dispersionUnitRow A B H (u*(p.1.lcm p.2)) d θ else 0
  let W (d : ℕ) (p : ℕ×ℕ) := (1/((p.1.lcm p.2:ℕ):ℝ))*‖dispersionUnitRow A B H (u*(p.1.lcm p.2)) d θ‖
  have hrow (d : ℕ) (hd : d∈D) : (∑i∈range (J-d),G (M+i+d) (M+i))=∑p∈P,z p*(C d p+V d p) := by
    have he (i : ℕ) : G (M+i+d) (M+i)=∑p∈P,z p*dispersionCell A B H (u*p.1) (u*p.2) (M+i) (M+i+d) θ := by
      have h := shared_factor_cross A B H u hu S (fun _=>1) w θ (M+i) (M+i+d) (by have := (mem_Ioc.mp hd).1; omega)
      simpa only [P,z,sum_product,map_one,mul_one,one_mul] using h
    simp_rw [he]; rw [sum_comm]; apply sum_congr rfl; intro p hp; rw [←mul_sum]
    have hx := lag_cell_decomposition A B H M (J-d) (u*p.1) (u*p.2) d θ (fun _=>1) (hs p.1 (mem_product.mp hp).1)
    simp only [one_mul,sum_const,card_range,nsmul_eq_mul,mul_one,Nat.lcm_mul_left] at hx
    rw [hx]; dsimp only [C,V]; split_ifs <;> simp
  have hZ (p : ℕ×ℕ) (hp : p∈P) : ‖z p‖≤1 := by
    dsimp only [z]; rw [norm_mul,Complex.norm_conj]; exact mul_le_one₀ (hw _ (mem_product.mp hp).1) (norm_nonneg _) (hw _ (mem_product.mp hp).2)
  have hv (d : ℕ) (p : ℕ×ℕ) : (u:ℝ)*‖V d p‖≤(J:ℝ)*(if u∣d then W d p else 0) := by
    dsimp only [V,W]; split_ifs with h₁ h₂
    · rw [norm_mul,norm_mul,norm_inv,Complex.norm_natCast,Complex.norm_natCast,Nat.cast_mul,mul_inv]
      have huR : (u:ℝ)≠0 := by exact_mod_cast hu.ne'
      have hj : ((J-d:ℕ):ℝ)≤J := by exact_mod_cast Nat.sub_le J d
      calc _ = ((J-d:ℕ):ℝ)*(((p.1.lcm p.2:ℕ):ℝ)⁻¹*‖dispersionUnitRow A B H (u*(p.1.lcm p.2)) d θ‖) := by field_simp
           _ ≤ _ := by rw [one_div]; gcongr
    · exact False.elim (h₂ ((Nat.dvd_gcd (dvd_mul_right u p.1) (dvd_mul_right u p.2)).trans h₁))
    · simp only [norm_zero,mul_zero]; positivity
    · simp
  have hpair (p : ℕ×ℕ) (hp : p∈P) :
    (u:ℝ)*‖∑d∈D,z p*(C d p+V d p)‖≤
      u*‖lagSignedPairs u p.1 p.2 M J H K (Ico A (A+B)) θ‖+J*∑d∈D,if u∣d then W d p else 0 := by
    have hC : (∑d∈D,C d p)=lagSignedPairs u p.1 p.2 M J H K (Ico A (A+B)) θ := by
      dsimp only [D,C,lagSignedPairs]; simp only [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
    rw [←mul_sum,sum_add_distrib,norm_mul]
    have hh := (mul_le_of_le_one_left (norm_nonneg ((∑d∈D,C d p)+(∑d∈D,V d p))) (hZ p hp)).trans (norm_add_le ..)
    apply (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg u)).trans; rw [hC,mul_add]; apply add_le_add le_rfl
    apply (mul_le_mul_of_nonneg_left (norm_sum_le D _) (Nat.cast_nonneg _)).trans
    rw [mul_sum,mul_sum]; exact sum_le_sum fun d _=>hv d p
  rw [sum_congr rfl hrow,sum_comm]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le ..) (Nat.cast_nonneg u)).trans
  rw [mul_sum]; apply (sum_le_sum hpair).trans_eq
  rw [sum_add_distrib,←mul_sum,←mul_sum,sum_comm (s:=P)]; simp_rw [sum_ite_irrel,sum_const_zero]; rw [←sum_filter]
  congr 2; apply sum_congr rfl; intro d _
  dsimp only [P,W]; rw [sum_product]

private theorem lag_signed_box_centering (A B H M J U K V : ℕ) (G : Finset ℕ) (S : ℕ→Finset ℕ) (a : ℕ→ℂ) (w : ℕ→ℕ→ℂ) (θ : ℝ)
    (hG : G⊆Icc 1 V) (hs : ∀u∈G,∀r∈S u,Nat.Coprime 2 (u*r)) (ha : ∀m∈range B,‖a (A+m)‖≤1)
    (hw : ∀u∈G,∀r∈S u,‖w u r‖≤1) (hK : H≤A*(K+1))
    (hI : ∀m∈range B,∀i∈Ico M (M+J),H≤(A+m)*i ∧ (A+m)*i≤U) (T : ℝ)
    (hdiv : ∀m∈range B,∀i∈Ico M (M+J),(((A+m)*i+2).divisors.card:ℝ)≤T) :
    chenSharedBoxEnergy A B H M J U G S a (fun _=>1) w θ≤B*(harmonic V:ℝ)*(J*B*H*V*T^3+
      2*((∑u∈G,(u:ℝ)*∑p∈S u×ˢS u,‖lagSignedPairs u p.1 p.2 M J H K (Ico A (A+B)) θ‖)+
        J*chenSharedUnitMass A B H K G S θ)) := by
  classical
  let N := Ico M (M+J)
  let F := sharedFactor θ (fun _=>1) w S
  let X (u : ℕ) := ∑ i∈N,‖dispersionGram A B H (F u) i i‖
  let Y (u : ℕ) := ‖∑ i∈N,∑ j∈N.filter (fun j => i<j),dispersionGram A B H (F u) j i‖
  let E := (∑u∈G,(u:ℝ)*∑p∈S u×ˢS u,‖lagSignedPairs u p.1 p.2 M J H K (Ico A (A+B)) θ‖)
  let W := chenSharedUnitMass A B H K G S θ
  have hG' (u : ℕ) (hu : u∈G) : 0<u := (mem_Icc.mp (hG hu)).1
  have hd := shared_diagonal A B H M J V G S (fun _=>1) w θ T hG (fun _ _=>by simp) hw hdiv
  have hy : (∑ u∈G,(u:ℝ)*Y u)≤E+J*W := by
    have h := sum_le_sum (s:=G) (fun u hu => lag_signed_shared_gram A B H M J K u (hG' u hu) S w θ (hs u hu) (hw u hu) hK)
    rw [sum_add_distrib] at h; simp_rw [←mul_sum,shared_lag_swap] at h; exact h
  have h := shared_half_coherent A B H U N G a F hG' ha hI
  have he : chenSharedBoxEnergy A B H M J U G S a (fun _=>1) w θ≤B*(∑ u∈G,1/(u:ℝ))*(∑ u∈G,(u:ℝ)*(X u+2*Y u)) := by
    unfold chenSharedBoxEnergy; simpa only [sum_comm (s:=G)] using h
  have hrec : (∑ u∈G,1/(u:ℝ))≤(harmonic V:ℝ) := by
    apply (sum_le_sum_of_subset_of_nonneg hG (fun _ _ _ => by positivity)).trans_eq; simp [harmonic_eq_sum_Icc]
  have hnon : 0≤∑ u∈G,(u:ℝ)*(X u+2*Y u) := sum_nonneg (fun u _ => mul_nonneg (Nat.cast_nonneg _) (add_nonneg (sum_nonneg (fun _ _ => norm_nonneg _)) (mul_nonneg (by norm_num) (norm_nonneg _))))
  apply he.trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrec (Nat.cast_nonneg B)) hnon).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg B) (OAI.LargePrimeGaps.harmonic_real_nonneg V))
  simp only [mul_add,sum_add_distrib,show ∀u : ℕ,(u:ℝ)*(2*Y u)=2*(u*Y u) by intro u; ring,←mul_sum]
  convert add_le_add hd (mul_le_mul_of_nonneg_left hy (by norm_num : (0:ℝ)≤2)) using 1 <;> dsimp only [X,Y,E,W,F,N] <;> ring

#print axioms lag_signed_box_centering

open private reciprocal_height from Conjectures.Goldbach.ChenShortTargetDispersion
open OAI.LargePrimeGaps

set_option maxHeartbeats 850000 in
private theorem lag_balanced_centered_family : ∀ᶠ v : ℕ in atTop,∀ e K H M J q : ℕ,[NeZero q]→∀ c : ℤ,∀ θ : ℝ,
    ∀ I G : Finset ℕ,∀S : ℕ→Finset ℕ,1≤e → e≤v → H=v^48 → K≤v^12 → (e*v^36)*K≤H → 2*K≤J →
    q≤2*v^4 → |θ-(c:ℝ)/q| *H≤1 → I⊆Icc (e*v^36) (2*(e*v^36)) → G⊆Icc (v^6) (2*v^6) →
    (∀u∈G,S u⊆Icc 1 (v^36)) → (∀u∈G,∀r∈S u,Nat.Coprime 2 (u*r)) →
    (∑u∈G,(u:ℝ)*∑p∈S u×ˢS u,‖lagSignedPairs u p.1 p.2 M J H K I θ‖)≤
      16000000*(H:ℝ)*(e:ℝ)^2*((v:ℝ)^(1/256:ℝ))^5*(v:ℝ)^107 := by
  filter_upwards [reciprocal_height,eventually_ge_atTop (4:ℕ)] with v ht hv
  intro e K H M J q _ c θ I G S he he' hH hK hBK hJK hq hη hI hG hS ho
  let A := e*v^36
  let Z := v^36
  let D := (v:ℝ)^(1/256:ℝ)
  let W := (2000000:ℝ)*H*(e:ℝ)^2*D^4*(v:ℝ)^95
  have hv₀ : 0<v := by omega
  have hv₁ : 1≤v := by omega
  have hvR : (1:ℝ)≤v := by exact_mod_cast hv₁
  have he₀ : 0<e := he
  have hD : 1≤D := Real.one_le_rpow hvR (by norm_num)
  have hA₀ : 0<A := Nat.mul_pos he₀ (pow_pos hv₀ _)
  have hZ₀ : 0<Z := pow_pos hv₀ _
  have hpow (i j : ℕ) (hi : i≤j) : v^i≤v^j := Nat.pow_le_pow_right hv₀ hi
  have hA : A≤v^37 := (Nat.mul_le_mul_right _ he').trans_eq (by ring)
  have hAtwo : 2*A≤v^38 := (Nat.mul_le_mul (by omega : 2≤v) hA).trans_eq (by ring)
  have hA2 : (2*A)^2≤v^100 := (Nat.pow_le_pow_left hAtwo 2).trans ((by rw [←pow_mul] : (v^38)^2=v^76).le.trans (hpow 76 100 (by decide)))
  have harm (n : ℕ) (hn : n≤v^100) : (harmonic n:ℝ)≤2*D := (harmonic_le_one_add_log _).trans (by linarith only [(ht _ hn).2,hD])
  have hDp : (v:ℝ)^6*D^2≤(v:ℝ)^36 := by
    dsimp only [D]; rw [←Real.rpow_mul_natCast (Nat.cast_nonneg (α:=ℝ) v),←Real.rpow_natCast _ 6,←Real.rpow_add (by exact_mod_cast hv₀)]
    exact (Real.rpow_le_rpow_of_exponent_le hvR (by norm_num : (6:ℝ)+(1/256:ℝ)*(2:ℕ)≤36)).trans_eq (by norm_num)
  have hU (u : ℕ) (hu : u∈G) :
    (∑p∈S u×ˢS u,‖lagSignedPairs u p.1 p.2 M J H K I θ‖)≤(2*D)*W := by
    obtain ⟨hul,huu⟩:=mem_Icc.mp (hG hu)
    have hu₀ := (pow_pos hv₀ 6).trans_le hul
    have hlim : K/u≤v^6 := calc
      _ ≤ (v^12)/(v^6) := (Nat.div_le_div_right hK).trans (Nat.div_le_div_left hul (pow_pos hv₀ _))
      _ = _ := by rw [show v^12=v^6*v^6 by ring,Nat.mul_div_cancel _ (pow_pos hv₀ _)]
    let C (g : ℕ) := Z/g+1
    let L (g : ℕ) := (u*g)*(2*C g)^2
    let T (g : ℕ) := K/(u*g)+1
    let c' (g : ℕ) := c*(u*g:ℕ)
    let F (g : ℕ) := 4*(harmonic (L g):ℝ)*lagCenteredBudget A (C g) (T g) H q D (c' g) (θ*(u*g:ℕ))
    have hh (g : ℕ) (hg : g∈Icc 1 (K/u)) : 0<g ∧ 0<u*g ∧ u*g≤K ∧ g≤v^6 := by
      obtain ⟨h₁,h₂⟩:=mem_Icc.mp hg
      exact ⟨h₁,Nat.mul_pos hu₀ h₁,by simpa only [Nat.mul_comm u g] using (Nat.le_div_iff_mul_le hu₀).mp h₂,h₂.trans hlim⟩
    have hC (g : ℕ) : 2*C g≤v^37 := by
      have hx : Z/g≤Z := Nat.div_le_self .. 
      have hsmall : 2*(Z/g+1)≤4*Z := by omega
      exact hsmall.trans ((Nat.mul_le_mul_right Z hv).trans_eq (by dsimp only [Z]; ring))
    have hL (g : ℕ) (hg : g∈Icc 1 (K/u)) : L g≤v^86 :=
      (Nat.mul_le_mul ((hh g hg).2.2.1.trans hK) (Nat.pow_le_pow_left (hC g) 2)).trans_eq (by ring)
    have hn (g : ℕ) (hg : g∈Icc 1 (K/u)) (n : ℕ) (hn : n≤2*max A (L g)) : (n.divisors.card:ℝ)≤D := by
      have hM : max A (L g)≤v^86 := max_le (hA.trans (hpow 37 86 (by decide))) (hL g hg)
      exact (ht n (hn.trans ((Nat.mul_le_mul (by omega : 2≤v) hM).trans ((by ring : v*v^86=v^87).le.trans (hpow 87 100 (by decide)))))).1
    have hsum := lag_pairs_by_gcd q u A Z K H M J c' θ hu₀ hA₀ hZ₀ hJK I hI D (zero_le_one.trans hD) hn (S u) (hS u hu) (ho u hu)
    apply hsum.trans
    have hgF (g : ℕ) (hg : g∈Icc 1 (K/u)) : F g≤(g:ℝ)⁻¹*W := by
      obtain ⟨hg₀,hV₀,hVk,hg₆⟩:=hh g hg
      have hgc : g*C g≤2*v^36 := by
        have hgZ := hg₆.trans (hpow 6 36 (by decide))
        dsimp only [C]; rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm g (Z/g)]
        have hz := Nat.div_mul_le_self Z g
        change _≤2*Z; omega
      have hdt : (u*g)*T g≤2*K := by
        dsimp only [T]; rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm (u*g) (K/(u*g))]
        have h := Nat.div_mul_le_self K (u*g); omega
      have hgt : g*T g≤2*v^6 := by
        apply Nat.le_of_mul_le_mul_left _ hu₀
        rw [←Nat.mul_assoc]
        have hk : K≤u*v^6 := hK.trans ((by ring : v^12=v^6*v^6).le.trans (Nat.mul_le_mul_right _ hul))
        exact hdt.trans ((Nat.mul_le_mul_left 2 hk).trans_eq (by ring))
      have hphase : |θ-(c:ℝ)/q| *((u*g:ℕ)*A*(T g):ℕ)≤2 := by
        have hz : (u*g)*A*T g≤2*H := calc
          _ = A*((u*g)*T g) := by ring
          _ ≤ A*(2*K) := Nat.mul_le_mul_left _ hdt
          _ = 2*(A*K) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ hBK
        have hx := mul_le_mul_of_nonneg_left (by exact_mod_cast hz : (((u*g)*A*T g:ℕ):ℝ)≤2*H) (abs_nonneg (θ-(c:ℝ)/q))
        nlinarith only [hx,hη]
      have hξ : |θ*(u*g:ℕ)-(c' g:ℝ)/q| *A*T g≤2 := by
        have heq : θ*(u*g:ℕ)-(c' g:ℝ)/q=(θ-(c:ℝ)/q)*(u*g:ℕ) := by dsimp only [c']; push_cast; ring
        rw [heq,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (u*g))]; push_cast at hphase ⊢; linarith only [hphase]
      have hbudget := lag_budget_balanced v e g A (C g) (T g) H q (L g) (c' g) (θ*(u*g:ℕ)) D hv₁ he hg₀ hD le_rfl hgc hgt hq hDp
        (harm _ hA2) (harm _ ((hC g).trans (hpow 37 100 (by decide)))) (harm _ ((hL g hg).trans (hpow 86 100 (by decide)))) hξ
      rw [inv_mul_eq_div]; apply (le_div_iff₀ (by exact_mod_cast hg₀ : (0:ℝ)<g)).mpr; rw [mul_comm]; exact hbudget
    change (∑g∈Icc 1 (K/u),F g)≤_
    apply (sum_le_sum hgF).trans; rw [←sum_mul]
    have hl : (∑g∈Icc 1 (K/u),(g:ℝ)⁻¹)≤2*D := by simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harm (K/u) (hlim.trans (hpow 6 100 (by decide)))
    exact mul_le_mul_of_nonneg_right hl (by dsimp only [W]; positivity)
  have hc : (G.card:ℝ)≤2*(v:ℝ)^6 := by exact_mod_cast (card_le_card hG).trans (by rw [Nat.card_Icc]; have := pow_pos hv₀ 6; omega : (Icc (v^6) (2*v^6)).card≤2*v^6)
  have hrow (u : ℕ) (hu : u∈G) : (u:ℝ)*(∑p∈S u×ˢS u,‖lagSignedPairs u p.1 p.2 M J H K I θ‖)≤(2*(v:ℝ)^6)*((2*D)*W) := 
    mul_le_mul (by exact_mod_cast (mem_Icc.mp (hG hu)).2) (hU u hu) (by positivity) (by positivity)
  apply (sum_le_sum hrow).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hc (by dsimp only [W]; positivity)).trans_eq
  dsimp only [W]; ring

#print axioms lag_balanced_centered_family

open private dispersionFactor from Conjectures.Goldbach.ChenShortTargetWindow

private theorem lag_factor_assignment (G : Finset ℕ) (hG : ∀u∈G,0<u) (Z : ℕ) (W : Finset ℕ) (c : ℕ→ℂ)
    (hp : ∀s∈W,∃ u∈G,∃r∈Icc 1 Z,u*r=s) :
    ∃ S : ℕ→Finset ℕ,(∀u∈G,S u⊆Icc 1 Z) ∧ (∀u∈G,∀r∈S u,u*r∈W) ∧
    ∀ n : ℕ,(∑ u∈G,∑ r∈S u,if u*r∣n then c (u*r) else 0)=(∑ s∈W,if s∣n then c s else 0) := by
  classical
  let f (s : ℕ) := if h : s∈W then (hp s h).choose else 0
  have hf (s : ℕ) (hs : s∈W) : f s∈G ∧ ∃r∈Icc 1 Z,f s*r=s := by simpa [f,hs] using (hp s hs).choose_spec
  let Q (u : ℕ) := W.filter (fun s => f s=u)
  let S (u : ℕ) := (Q u).image (fun s => s/u)
  have hrow (u : ℕ) (s : ℕ) (hs : s∈Q u) : s/u∈Icc 1 Z ∧ u*(s/u)=s := by
    obtain ⟨hs,he⟩ := mem_filter.mp hs; obtain ⟨hU,r,hr,he'⟩ := hf s hs
    rw [he] at hU he'; rw [←he',Nat.mul_div_cancel_left _ (hG u hU)]; exact ⟨hr,rfl⟩
  refine ⟨S,?_,?_,?_⟩
  · intro u _ r hr; obtain ⟨s,hs,rfl⟩ := mem_image.mp hr; exact (hrow u s hs).1
  · intro u _ r hr; obtain ⟨s,hs,rfl⟩ := mem_image.mp hr; rw [(hrow u s hs).2]; exact (mem_filter.mp hs).1
  · intro n; rw [←sum_fiberwise_of_maps_to (t:=G) (g:=f) (fun s hs => (hf s hs).1) (f:=fun s => if s∣n then c s else 0)]
    apply sum_congr rfl; intro u _; dsimp only [S]
    have hj : Set.InjOn (fun s => s/u) (Q u : Set ℕ) := fun s hs t ht he => (hrow u s hs).2.symm.trans ((congrArg (fun n => u*n) he).trans (hrow u t ht).2)
    rw [sum_image hj]; apply sum_congr rfl; intro s hs; rw [(hrow u s hs).2]

private theorem lag_shared_energy_eq (A B H M J U : ℕ) (G : Finset ℕ) (S : ℕ→Finset ℕ) (W : Finset ℕ) (a b c : ℕ→ℂ) (θ : ℝ)
    (hs : ∀n : ℕ,(∑ u∈G,∑ r∈S u,if u*r∣n then c (u*r) else 0)=(∑ s∈W,if s∣n then c s else 0)) :
    chenSharedBoxEnergy A B H M J U G S a b (fun u r => c (u*r)) θ = chenSievedBoxEnergy A B H M J U W a b c θ := by
  have he (m i : ℕ) : (∑ u∈G,sharedFactor θ b (fun u r => c (u*r)) S u m i)=dispersionFactor θ b c W m i := by
    dsimp only [sharedFactor,dispersionFactor]; rw [←mul_sum,hs]
  simp only [chenSharedBoxEnergy,chenSievedBoxEnergy,he]


set_option maxRecDepth 2000 in
set_option maxHeartbeats 650000 in
private theorem lag_factor_const_box : ∀ᶠ v : ℕ in atTop,∀ e N M J j U K q : ℕ,
    ∀ S : Finset ℕ,∀a w : ℕ→ℂ,∀ θ : ℝ,∀c : ℤ,
    1≤e → e≤v → N≤e*v^36 → K≤v^12 → (e*v^36)*K≤v^48 → v^48≤(e*v^36)*(K+1) → 2*K≤J →
    J≤2*j → v^60≤j → U+2≤v^100 → v^4≤q → q≤2*v^4 → IsCoprime c (q:ℤ) → |θ-(c:ℝ)/q| *(v:ℝ)^48≤1 →
    (∀s∈S,∃u∈Icc (v^6) (2*v^6),∃r∈Icc 1 (v^36),u*r=s) → (∀s∈S,Nat.Coprime 2 s) →
    (∀m∈range N,‖a (e*v^36+m)‖≤1) → (∀s∈S,‖w s‖≤1) →
    (∀m∈range N,∀i∈Ico M (M+J),v^48≤(e*v^36+m)*i ∧ (e*v^36+m)*i≤U) →
    (v:ℝ)*chenSievedBoxEnergy (e*v^36) N (v^48) M J U S a (fun _=>1) w θ≤
      65000000*(e:ℝ)^3*((v:ℝ)^(1/256:ℝ))^6*(v:ℝ)^36*j*((v:ℝ)^48)^2 := by
  filter_upwards [lag_balanced_centered_family,chen_shared_unit_longer_lags,reciprocal_height,eventually_ge_atTop (4:ℕ)] with v hcen hunit hheight hv
  intro e N M J j U K q S a w θ c he he' hN hK hAK hcut hKJ hJ hj hU hq hq' hc hη hf hs ha hw hx
  let B := v^36
  let A := e*B
  let H := v^48
  let V := 2*v^6
  let G := Icc (v^6) V
  let D := (v:ℝ)^(1/256:ℝ)
  have hv₀ : 0<v := by omega
  have hv₁ : 1≤v := by omega
  have hvR : (1:ℝ)≤v := by exact_mod_cast hv₁
  have heR : (1:ℝ)≤e := by exact_mod_cast he
  have hD : 1≤D := Real.one_le_rpow hvR (by norm_num)
  have hD₀ := zero_le_one.trans hD
  have hpow (i j : ℕ) (h : i≤j) : v^i≤v^j := Nat.pow_le_pow_right hv₀ h
  have hG (u : ℕ) (hu : u∈G) : 0<u := (pow_pos hv₀ 6).trans_le (mem_Icc.mp hu).1
  have hG' : G⊆Icc 1 V := fun u hu=>mem_Icc.mpr ⟨hG u hu,(mem_Icc.mp hu).2⟩
  obtain ⟨F,hF,hW,heq⟩:=lag_factor_assignment G hG B S w hf
  let w' (u r : ℕ) := w (u*r)
  have hw' (u : ℕ) (hu : u∈G) (r : ℕ) (hr : r∈F u) := hw (u*r) (hW u hu r hr)
  have ho (u : ℕ) (hu : u∈G) (r : ℕ) (hr : r∈F u) := hs (u*r) (hW u hu r hr)
  have hdiv (m : ℕ) (hm : m∈range N) (i : ℕ) (hi : i∈Ico M (M+J)) : (((A+m)*i+2).divisors.card:ℝ)≤D :=
    (hheight _ ((Nat.add_le_add_right (hx m hm i hi).2 2).trans hU)).1
  have hh := lag_signed_box_centering A N H M J U K V G F a w' θ hG' ho ha hw' hcut hx D hdiv
  have hI : Ico A (A+N)⊆Icc A (2*A) := by intro m hm; obtain ⟨hl,hr⟩:=mem_Ico.mp hm; refine mem_Icc.mpr ⟨hl,?_⟩; change N≤A at hN; omega
  have hq₀ : 0<q := (pow_pos hv₀ 4).trans_le hq
  letI : NeZero q:=⟨hq₀.ne'⟩
  have ht := hcen e K H M J q c θ (Ico A (A+N)) G F he he' rfl hK hAK hKJ hq' (by exact_mod_cast hη) hI (by exact Finset.Subset.rfl) hF ho
  let Q := chenSharedUnitMass A N H K G F θ
  let C := ∑u∈G,(u:ℝ)*∑p∈F u×ˢF u,‖lagSignedPairs u p.1 p.2 M J H K (Ico A (A+N)) θ‖
  let L := (harmonic V:ℝ)
  have hQ₀ : 0≤Q := by dsimp only [Q,chenSharedUnitMass]; positivity
  have hC₀ : 0≤C := by dsimp only [C]; positivity
  have hL₀ : 0≤L := OAI.LargePrimeGaps.harmonic_real_nonneg _
  have hV : V≤v^7 := (Nat.mul_le_mul_right _ (by omega : 2≤v)).trans_eq (by ring)
  have hL : L≤2*D := (harmonic_le_one_add_log _).trans (by linarith only [(hheight _ (hV.trans (hpow 7 100 (by decide)))).2,hD])
  have hTH : q*v^4≤H := (Nat.mul_le_mul_right _ hq').trans (by
    calc _ = 2*v^8 := by ring
         _ ≤ v^9 := (Nat.mul_le_mul_right _ (by omega : 2≤v)).trans_eq (by ring)
         _ ≤ _ := hpow 9 48 (by decide))
  have hqH : q^2≤H := calc
    _ ≤ (v^5)^2 := Nat.pow_le_pow_left (hq'.trans ((Nat.mul_le_mul_right _ (by omega : 2≤v)).trans_eq (by ring))) 2
    _ ≤ _ := (by ring : (v^5)^2=v^10).le.trans (hpow 10 48 (by decide))
  have hθ : |θ-(c:ℝ)/q|≤1/(q:ℝ)^2 := by
    apply (le_div_iff₀ (by positivity)).mpr
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hqH : (q:ℝ)^2≤(H:ℝ)) (abs_nonneg _)).trans (by exact_mod_cast hη)
  have hHcap : 2*H≤v^100 := (Nat.mul_le_mul_right H (by omega : 2≤v)).trans ((by dsimp only [H]; ring : v*H=v^49).le.trans (hpow 49 100 (by decide)))
  have hmain := hunit A N H K B q G F θ c hF ((by dsimp only [B]; ring : B^2=v^72).le.trans (hpow 72 100 (by decide)))
    ((Nat.mul_le_mul_right K hN).trans hAK) (hK.trans (hpow 12 18 (by decide))) le_rfl hq hTH hHcap hc hθ
  change Q*(v:ℝ)^3≤108*(H:ℝ)^2 at hmain
  change C≤16000000*(H:ℝ)*(e:ℝ)^2*D^5*(v:ℝ)^107 at ht
  have hNr : (N:ℝ)≤e*(v:ℝ)^36 := by exact_mod_cast hN
  have hJr : (J:ℝ)≤2*j := by exact_mod_cast hJ
  have hjr : (v:ℝ)^60≤j := by exact_mod_cast hj
  have hVr : (V:ℝ)=2*(v:ℝ)^6 := by dsimp only [V]; push_cast; rfl
  have hHr : (H:ℝ)=(v:ℝ)^48 := by simp only [H,Nat.cast_pow]
  let R := (e:ℝ)^3*D^6*(v:ℝ)^36*j*(H:ℝ)^2
  have hd : (v:ℝ)*N*L*(J*N*H*V*D^3)≤8*R := calc
    _ ≤ (v:ℝ)*(e*(v:ℝ)^36)*(2*D)*((2*j:ℝ)*(e*(v:ℝ)^36)*H*(2*(v:ℝ)^6)*D^3) := by rw [hVr]; gcongr
    _ = 8*(e:ℝ)^2*D^4*j*(v:ℝ)^127 := by rw [hHr]; ring
    _ ≤ 8*(e:ℝ)^3*D^6*j*(v:ℝ)^132 := by
      have he3 := pow_le_pow_right₀ heR (by decide : 2≤3)
      have hd6 := pow_le_pow_right₀ hD (by decide : 4≤6)
      have hv132 := pow_le_pow_right₀ hvR (by decide : 127≤132)
      gcongr
    _ = _ := by dsimp only [R]; rw [hHr]; ring
  have hgc : (v:ℝ)*N*L*C≤32000000*R := calc
    _ ≤ (v:ℝ)*(e*(v:ℝ)^36)*(2*D)*(16000000*(H:ℝ)*(e:ℝ)^2*D^5*(v:ℝ)^107) := by gcongr
    _ = 32000000*(e:ℝ)^3*D^6*(v:ℝ)^36*(v:ℝ)^60*(H:ℝ)^2 := by rw [hHr]; ring
    _ ≤ 32000000*(e:ℝ)^3*D^6*(v:ℝ)^36*j*(H:ℝ)^2 := by gcongr
    _ = _ := by dsimp only [R]; ring
  have hunitv : Q*(v:ℝ)≤108*(H:ℝ)^2 := (mul_le_mul_of_nonneg_left ((le_self_pow₀ hvR (by decide : (3:ℕ)≠0))) hQ₀).trans hmain
  have hg : (v:ℝ)*N*L*(J*Q)≤432*R := calc
    _ = (N:ℝ)*L*J*(Q*v) := by ring
    _ ≤ (e*(v:ℝ)^36)*(2*D)*(2*j)*(108*(H:ℝ)^2) := by gcongr
    _ = 432*(((e:ℝ)*D)*(v:ℝ)^36*j*(H:ℝ)^2) := by ring
    _ ≤ _ := by dsimp only [R]; gcongr <;> first | exact le_self_pow₀ heR (by decide) | exact le_self_pow₀ hD (by decide)
  rw [←lag_shared_energy_eq _ _ _ _ _ _ G F S a (fun _=>1) w θ heq]
  apply (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg v)).trans
  change (v:ℝ)*(N*L*(J*N*H*V*D^3+2*(C+J*Q)))≤_
  have hR₀ : 0≤R := by dsimp only [R]; positivity
  apply LE.le.trans _ (show 65000000*R=_ by dsimp only [R]; rw [hHr]; ring).le
  nlinarith only [hd,hgc,hg,hR₀]

#print axioms lag_factor_const_box

open private dilateOuter diluted_products diluted_norm ceilStart quotientWidth quotient_width_bounds typeII_energy_dilation sieve_box_scale_outer rosserChenCoeff chenActualQ mediumLevel roughLevel actual_rosser_data actual_band roughProduct chenOddProduct chenBandPrimes rosser_even_vanish rosser_coeff_height from Conjectures.Goldbach.ChenShortTargetWindow

set_option maxHeartbeats 500000 in
private theorem lag_typeII_factor42 : ∀ᶠ v : ℕ in atTop,∀ P M J U q : ℕ,∀ S : Finset ℕ,∀ a w : ℕ→ℂ,∀ θ : ℝ,∀ c : ℤ,
    P^6≤v → 2≤M → v^60≤J → U+2≤v^100 → v^4≤q → q≤2*v^4 → IsCoprime c (q:ℤ) → |θ-(c:ℝ)/q| *(v:ℝ)^48≤1 →
    (∀s∈S,∃u∈Icc (v^6) (2*v^6),∃r∈Icc 1 (v^36),u*r=s) → (∀s∈S,Nat.Coprime 2 s) →
    (∀m∈range (v^36),‖a (v^36+m)‖≤1) → (∀s∈S,‖w s‖≤1) →
    (∀m∈range (v^36),∀i∈Ico M (M+J),v^48≤(v^36+m)*i ∧ (v^36+m)*i≤U) →
    chenSievedBoxEnergy (v^36) (v^36) (v^48) M J U S a (fun i=>(Vaughan.typeIICoefficient P i:ℂ)) w θ*(v:ℝ)^(55/384:ℝ)≤
      65000000*(v:ℝ)^36*J*((v:ℝ)^48)^2 := by
  filter_upwards [lag_factor_const_box,eventually_ge_atTop (4:ℕ)] with v hbox hv
  intro P M J U q S a w θ c hP hM hJ hU hq hq' hc hη hf hs ha hw hx
  let A:=v^36
  let H:=v^48
  let D:=(v:ℝ)^(1/256:ℝ)
  let R:=65000000*(v:ℝ)^36*J*((v:ℝ)^48)^2
  have hR : 0≤R := by dsimp only [R]; positivity
  have hv₀ : 0<v := by omega
  have hvR : (0:ℝ)<v := by exact_mod_cast hv₀
  have hA : 0<A := pow_pos hv₀ _
  have hp (i j : ℕ) (h:i≤j) : v^i≤v^j := Nat.pow_le_pow_right hv₀ h
  have hPv : P≤v := (Nat.le_self_pow (by decide : 6≠0) P).trans hP
  have hP' : (P:ℝ)≤(v:ℝ)^(1/6:ℝ) := calc
    _ = ((P:ℝ)^6)^(1/6:ℝ) := by rw [←Real.rpow_natCast (P:ℝ) 6,←Real.rpow_mul (Nat.cast_nonneg P)]; norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hP) (by norm_num)
  let E (e : ℕ) := chenSievedBoxEnergy (e*A) (e*(A-1)+1) H (ceilStart M e) (quotientWidth M J e) U S (dilateOuter e a) (fun _=>1) w θ
  have hrow (e : ℕ) (he' : e∈Ioc 0 P) : E e*(v:ℝ)≤(P:ℝ)^3*D^6*R := by
    obtain ⟨he,hep⟩:=mem_Ioc.mp he'
    let K := H/(e*A)
    have heA : A≤e*A := by simpa using Nat.mul_le_mul_right A he
    have hK : K≤v^12 := Nat.div_le_of_le_mul ((by dsimp only [H,A]; ring : H=A*v^12).le.trans (Nat.mul_le_mul_right _ heA))
    have hNK : (e*A)*K≤H := Nat.mul_div_le H (e*A)
    have hcut : H≤e*A*(K+1) := (Nat.lt_mul_div_succ H (Nat.mul_pos he hA)).le
    have hN : e*(A-1)+1≤e*A := by have h := Nat.mul_sub e A 1; simp only [Nat.mul_one] at h; have := Nat.mul_le_mul_left e hA; omega
    have heJ : e≤J := (hep.trans hPv).trans ((Nat.le_self_pow (by decide : 60≠0) v).trans hJ)
    obtain ⟨h₁,h₂⟩ := quotient_width_bounds M J e he
    have hKJ : 2*K≤quotientWidth M J e := by
      by_contra! h
      have hh : J<e*(2*K) := h₁.trans_le (Nat.mul_le_mul_left _ (by omega))
      have h3 := Nat.mul_le_mul (hep.trans hPv) (Nat.mul_le_mul_left 2 hK)
      have h4 : v*(2*v^12)≤v^14 := by
        apply LE.le.trans _ (by ring : v*v*v^12=v^14).le
        nlinarith only [Nat.mul_le_mul_left (v*v^12) (by omega : 2≤v)]
      exact (not_lt_of_ge ((h3.trans h4).trans ((hp 14 60 (by decide)).trans hJ))) hh
    have hj' : quotientWidth M J e≤2*J := (by simpa using Nat.mul_le_mul_right (quotientWidth M J e) he : quotientWidth M J e≤e*quotientWidth M J e).trans (h₂.trans (by omega))
    have hboxe := hbox e (e*(A-1)+1) (ceilStart M e) (quotientWidth M J e) J U K q S (dilateOuter e a) w θ c he (hep.trans hPv)
      hN hK hNK hcut hKJ hj' hJ hU hq hq' hc hη hf hs (diluted_norm A A e he hA a ha) hw (diluted_products A A M J e H U he hA hx)
    calc _ = (v:ℝ)*E e := mul_comm _ _
         _ ≤ _ := hboxe
         _ = (e:ℝ)^3*D^6*R := by dsimp only [D,R]; ring
         _ ≤ _ := by gcongr
  have h := typeII_energy_dilation P A A H M J U S a w θ hM hA
  change _≤(P:ℝ)*∑e∈Ioc 0 P,E e at h
  have hsum := sum_le_sum hrow
  rw [←sum_mul,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul] at hsum
  have hP5 : (P:ℝ)^5≤(v:ℝ)^(5/6:ℝ) := (pow_le_pow_left₀ (Nat.cast_nonneg _) hP' 5).trans_eq (by rw [←Real.rpow_mul_natCast hvR.le]; norm_num)
  have hD6 : D^6=(v:ℝ)^(3/128:ℝ) := by dsimp only [D]; rw [←Real.rpow_mul_natCast hvR.le]; norm_num
  have hpow : (v:ℝ)^(55/384:ℝ)*((v:ℝ)^(5/6:ℝ)*D^6)=v := by rw [hD6,←Real.rpow_add hvR,←Real.rpow_add hvR]; norm_num
  apply le_of_mul_le_mul_right (a:=(v:ℝ)^(5/6:ℝ)*D^6) _ (by dsimp only [D]; positivity)
  rw [mul_assoc,hpow]
  calc _ ≤ ((P:ℝ)*∑e∈Ioc 0 P,E e)*v := mul_le_mul_of_nonneg_right h hvR.le
       _ = (P:ℝ)*((∑e∈Ioc 0 P,E e)*v) := by ring
       _ ≤ (P:ℝ)*(P*((P:ℝ)^3*D^6*R)) := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
       _ = R*((P:ℝ)^5*D^6) := by ring
       _ ≤ _ := by change R*((P:ℝ)^5*D^6)≤R*_; gcongr

#print axioms lag_typeII_factor42

/-- On the balanced box, the actual two Rosser branches and both Vaughan coefficients have a power saving on the union of all moduli with a factor in the indicated interval. -/
theorem chen_vaughan_actual_balanced_factor42 : ∀ᶠ v : ℕ in atTop,∀ x : ℕ,v≤x →
    let w := rosserChenCoeff (Taske724d7d203de1af512de02c5_z x-1) (Taske724d7d203de1af512de02c5_root x+1) (roughLevel x) (chenActualQ x) (mediumLevel x)
    ∀ P V M J U q : ℕ,∀ S : Finset ℕ,∀ θ : ℝ,∀ c : ℤ,
    P^6≤v → 2≤M → v^60≤J → U+2≤v^100 → v^4≤q → q≤2*v^4 → IsCoprime c (q:ℤ) → |θ-(c:ℝ)/q| *(v:ℝ)^48≤1 →
    S⊆Icc 1 (roughLevel x) → (∀s∈S,w s≠0 → ∃u∈Icc (v^6) (2*v^6),∃r∈Icc 1 (v^36),u*r=s) →
    (∀m∈range (v^36),∀i∈Ico M (M+J),v^48≤(v^36+m)*i ∧ (v^36+m)*i≤U) →
    chenSievedBoxEnergy (v^36) (v^36) (v^48) M J U S (fun m=>(Vaughan.longPart V ArithmeticFunction.vonMangoldt m:ℂ))
      (fun i=>(Vaughan.typeIICoefficient P i:ℂ)) (fun s=>(w s:ℂ)) θ*(v:ℝ)^(13/96:ℝ)≤65000000*(v:ℝ)^36*J*((v:ℝ)^48)^2 := by
  classical
  obtain ⟨n,hn⟩:=eventually_atTop.1 actual_rosser_data
  filter_upwards [lag_typeII_factor42,reciprocal_height,eventually_ge_atTop n,eventually_ge_atTop (1000:ℕ)] with v hbox ht hvn hv
  intro x hxlo w P V M J U q S θ c hP hM hJscale hU hq hq' hc hη hS hf hx
  let A:=v^36
  let B:=v^36
  have h₀ : 0<v := by omega
  have hJ : 0<J := (pow_pos h₀ 60).trans_le hJscale
  let Z := Taske724d7d203de1af512de02c5_z x
  let y := Taske724d7d203de1af512de02c5_root x+1
  have hdata := hn x (hvn.trans hxlo)
  have hz : 3≤Z := (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_z_bounds (hv.trans hxlo)).1
  have hband := actual_band x (by omega : 0<Z)
  have hprod : chenOddProduct (Z-1)=roughProduct x := by dsimp only [Z,roughProduct,chenOddProduct]; rw [Nat.sub_add_cancel (show 1≤_ by omega)]
  have hQ (s : ℕ) (hs : s∈chenBandPrimes (Z-1) y) : chenActualQ x s∣chenOddProduct (Z-1) := hprod.symm ▸ (hdata.2.2 s (hband ▸ hs)).1
  let F := S.filter (fun s=>w s≠0)
  have ho (s : ℕ) (hs : s∈F) : Nat.Coprime 2 s := by
    by_contra h; exact (mem_filter.mp hs).2 (rosser_even_vanish _ _ _ s (by omega : 2≤Z-1) _ _ hQ h)
  have hs (s : ℕ) (hg : s∈F) := mem_Icc.mp (hS (mem_filter.mp hg).1)
  have hfac (s : ℕ) (hg : s∈F) := hf s (mem_filter.mp hg).1 (mem_filter.mp hg).2
  have hw (s : ℕ) (hg : s∈F) : ‖(w s:ℂ)‖≤1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]; exact rosser_coeff_height s _ _ _ (hs s hg).1 _ _ hQ
  let L := (v:ℝ)^(1/256:ℝ)
  let a (m : ℕ) : ℂ := (Vaughan.longPart V ArithmeticFunction.vonMangoldt m:ℂ)/(L:ℂ)
  let b (i : ℕ) : ℂ := Vaughan.typeIICoefficient P i
  have hL : 0<L := Real.rpow_pos_of_pos (by exact_mod_cast h₀) _
  have ha (m : ℕ) (hm : m∈range B) : ‖a (A+m)‖≤1 := by
    dsimp only [a]; rw [norm_div,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL,div_le_one hL]
    apply (Vaughan.abs_longPart_le V ArithmeticFunction.vonMangoldt _).trans
    rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]; apply ArithmeticFunction.vonMangoldt_le_log.trans
    apply (ht _ _).2
    have hh := (hx m hm M (mem_Ico.mpr ⟨le_rfl,by omega⟩)).2
    change (A+m)*M≤U at hh
    exact (Nat.le_mul_of_pos_right (A+m) (by omega : 0<M)).trans (hh.trans (by omega))
  have he := hbox P M J U q F a (fun s=>(w s:ℂ)) θ c hP hM hJscale hU hq hq' hc hη hfac ho ha hw hx
  have hscale := sieve_box_scale_outer A B (v^48) M J U F a b (fun s=>(w s:ℂ)) θ (L:ℂ)
  have hlc : (L:ℂ)≠0 := by exact_mod_cast hL.ne'
  have hrow (m : ℕ) : (L:ℂ)*a m=(Vaughan.longPart V ArithmeticFunction.vonMangoldt m:ℂ) := by dsimp only [a]; field_simp
  simp only [hrow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL] at hscale
  have hp : L^2*(v:ℝ)^(13/96:ℝ)=(v:ℝ)^(55/384:ℝ) := by
    dsimp only [L]; rw [←Real.rpow_mul_natCast (Nat.cast_nonneg v),←Real.rpow_add (by exact_mod_cast h₀)]; norm_num
  have heq (m i : ℕ) : dispersionFactor θ b (fun s=>(w s:ℂ)) S m i=dispersionFactor θ b (fun s=>(w s:ℂ)) F m i := by
    dsimp only [dispersionFactor]; congr 1; symm
    apply sum_subset (filter_subset ..); intro s hs hh
    have hh' : w s=0 := by by_contra h; exact hh (mem_filter.mpr ⟨hs,h⟩)
    simp [hh']
  have hfull : chenSievedBoxEnergy A B (v^48) M J U S (fun m=>(Vaughan.longPart V ArithmeticFunction.vonMangoldt m:ℂ)) b (fun s=>(w s:ℂ)) θ =
    chenSievedBoxEnergy A B (v^48) M J U F (fun m=>(Vaughan.longPart V ArithmeticFunction.vonMangoldt m:ℂ)) b (fun s=>(w s:ℂ)) θ := by simp only [chenSievedBoxEnergy,heq]
  change chenSievedBoxEnergy _ _ _ _ _ _ _ _ b _ _*_≤_
  rw [hfull,hscale,mul_right_comm (L^2),hp,mul_comm ((v:ℝ)^(55/384:ℝ))]; exact he



#print axioms chen_vaughan_actual_balanced_factor42

open private reciprocal_crt_fixed_shift reciprocal_progress_modulus_sum reciprocal_shared_size reciprocalEnergyCap from Conjectures.Goldbach.ChenShortTargetDispersion
open private dispersion_lcm_fiber sharedRow from Conjectures.Goldbach.ChenShortTargetWindow

/-- The denominator remaining after removal of the exact common divisor. -/
def chenReducedPairProduct (s t : ℕ) := (s/(s.gcd t))*(t/(s.gcd t))

private theorem lag_lcm_reduced_product (s t : ℕ) (hs : 0<s) :
    s.lcm t=s.gcd t*chenReducedPairProduct s t := by
  let g:=s.gcd t
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ hs
  have h₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left s t)
  have h₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right s t)
  apply Nat.eq_of_mul_eq_mul_left hg
  calc g*(s.lcm t)=s*t := Nat.gcd_mul_lcm ..
       _ = (g*(s/g))*(g*(t/g)) := by rw [show g*(s/g)=s from h₁,show g*(t/g)=t from h₂]
       _ = _ := by dsimp only [g,chenReducedPairProduct]; ring

/-- Absolute centered Gram contribution of the pairs with reduced product below X. -/
noncomputable def chenCenteredReducedMass (B N H K M J X : ℕ) (S : Finset ℕ) (θ : ℝ) : ℝ :=
  ∑d∈Ioc 0 K,∑p∈(S×ˢS).filter (fun p=>chenReducedPairProduct p.1 p.2<X),
    sharedRow N H 1 d p.1 p.2 ((d:ℝ)*θ) M (J-d) B (fun _=>1)

set_option maxHeartbeats 600000 in
private theorem lag_reduced_fiber (g d B N H M J X : ℕ) (hg : 0<g) (hgd : g∣d) (hB : 0<B) (hN : N≤B) (hH : 0<H)
    (S : Finset ℕ) (hs : ∀s∈S,0<s) (ho : ∀s∈S,Nat.Coprime 2 s) (θ : ℝ)
    (T : ℝ) (hT : 0≤T) (ht : ∀m : ℕ,m≤2*max B (g*X) → (m.divisors.card:ℝ)≤T) :
    (∑p∈((S×ˢS).filter (fun p=>chenReducedPairProduct p.1 p.2<X)).filter (fun p=>p.1.gcd p.2=g),
       sharedRow N H 1 d p.1 p.2 θ M J B (fun _=>1))≤
    H*(T^2*(2*(harmonic (g*X):ℝ)*Real.sqrt ((X:ℝ)*reciprocalEnergyCap B X T))) := by
  classical
  let P := ((S×ˢS).filter (fun p=>chenReducedPairProduct p.1 p.2<X)).filter (fun p=>p.1.gcd p.2=g)
  let Q (p : ℕ×ℕ) := chenReducedPairProduct p.1 p.2
  let I := Ico B (B+N)
  have hI : I⊆Icc B (2*B) := by intro m hm; obtain ⟨h₁,h₂⟩:=mem_Ico.mp hm; exact mem_Icc.mpr ⟨h₁,by omega⟩
  have data (p : ℕ×ℕ) (hp:p∈P) : p.1∈S ∧ p.2∈S ∧ Q p<X ∧ p.1.gcd p.2=g := by
    obtain ⟨⟨hab,hx⟩,hg'⟩ := (show (p∈S×ˢS ∧ Q p<X) ∧ p.1.gcd p.2=g by simpa only [P,mem_filter,Q] using hp)
    exact ⟨(mem_product.mp hab).1,(mem_product.mp hab).2,hx,hg'⟩
  have heL (p : ℕ×ℕ) (hp:p∈P) : p.1.lcm p.2=g*Q p := by
    calc _ = p.1.gcd p.2*Q p := lag_lcm_reduced_product _ _ (hs _ (data p hp).1)
         _ = _ := by rw [(data p hp).2.2.2]
  have hex (p : ℕ×ℕ) (hp:p∈P) : ∃b : ℕ,b<g*Q p ∧ (g*Q p-2).Coprime (g*Q p) ∧ ∀m i : ℕ,
      (p.1∣m*i+2 ∧ p.2∣m*(i+d)+2) ↔ Nat.ModEq (g*Q p) (m*(i+b)) (g*Q p-2) := by
    obtain ⟨h₁,h₂,_,hg'⟩:=data p hp
    have h:=reciprocal_crt_fixed_shift p.1 p.2 d (hs _ h₁) (hs _ h₂) (ho _ h₁) (ho _ h₂) (hg' ▸ hgd)
    rwa [heL p hp] at h
  let b (p : ℕ×ℕ) := if hp:p∈P then (hex p hp).choose else 0
  have hq (p : ℕ×ℕ) (hp:p∈P) : 0<Q p ∧ Q p<X ∧ (g*Q p-2).Coprime (g*Q p) := by
    obtain ⟨h₁,h₂,hx,_⟩:=data p hp
    have hh : 0<g*Q p := heL p hp ▸ Nat.lcm_pos (hs _ h₁) (hs _ h₂)
    exact ⟨Nat.pos_of_mul_pos_left hh,hx,(hex p hp).choose_spec.2.1⟩
  have hfiber (L : ℕ) (hL : L∈range X) : ((P.filter (fun p=>Q p=L)).card:ℝ)≤T^2 := by
    by_cases hz : L=0
    · have he : P.filter (fun p=>Q p=L)=∅ := by
        apply eq_empty_iff_forall_notMem.mpr; intro p hp; obtain ⟨hp,he⟩:=mem_filter.mp hp; have := (hq p hp).1; omega
      rw [he,card_empty,Nat.cast_zero]; exact sq_nonneg _
    have hsub : P.filter (fun p=>Q p=L)⊆(S×ˢS).filter (fun p=>p.1.lcm p.2=g*L) := by
      intro p hp; obtain ⟨hp,he⟩:=mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_product.mpr ⟨(data p hp).1,(data p hp).2.1⟩,(heL p hp).trans (congrArg (g*·) he)⟩
    have hcard := (card_le_card hsub).trans (dispersion_lcm_fiber S (g*L) (Nat.mul_pos hg (Nat.pos_of_ne_zero hz)))
    have hLX := (Nat.mul_le_mul_left g (mem_range.mp hL).le).trans (le_max_right B (g*X))
    exact (by exact_mod_cast hcard : ((P.filter (fun p=>Q p=L)).card:ℝ)≤((g*L).divisors.card:ℝ)^2).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (ht _ (by omega)) 2)
  let a (m : ℕ) := ((H-m*d:ℕ):ℂ)/(H:ℂ)*(RealPhase.phase θ)^m
  have ha (m : ℕ) (_ : m∈I) : ‖a m‖≤1 := by
    simp only [a,norm_mul,norm_div,Complex.norm_natCast,norm_pow,RealPhase.norm_phase,one_pow,mul_one]
    exact (div_le_one (by exact_mod_cast hH)).mpr (by exact_mod_cast Nat.sub_le H (m*d))
  have he (p : ℕ×ℕ) (hp : p∈P) :
      sharedRow N H 1 d p.1 p.2 θ M J B (fun _=>1)=(H:ℝ)*‖∑m∈I,a m*hyperbolaRowError (g*Q p) (g*Q p-2) (M+b p) J m‖ := by
    have hcong (m j : ℕ) : (p.1∣m*(M+j)+2 ∧ p.2∣m*(M+j+d)+2) ↔ Nat.ModEq (g*Q p) (m*(M+b p+j)) (g*Q p-2) := by
      have h := (hex p hp).choose_spec.2.2 m (M+j)
      simpa only [b,dif_pos hp,Nat.add_right_comm M j] using h
    have hr : (∑n∈range N,chenDispersionCenteredRow p.1 p.2 d M J H θ (fun _=>1) (B+n)) =
      (H:ℂ)*∑m∈I,a m*hyperbolaRowError (g*Q p) (g*Q p-2) (M+b p) J m := by
      dsimp only [I]; rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left,mul_sum]; apply sum_congr rfl; intro n _
      simp only [chenDispersionCenteredRow,hyperbolaRowError,heL p hp,one_mul,hcong,←mul_sum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
      dsimp only [a]; have hH' : (H:ℂ)≠0 := by exact_mod_cast hH.ne'
      field_simp
    have hdiv : p.1.gcd p.2∣d := (data p hp).2.2.2 ▸ hgd
    simp only [sharedRow,one_mul,if_pos hdiv,hr,norm_mul,Complex.norm_natCast]
  have hb := reciprocal_progress_modulus_sum P Q (fun p=>M+b p) (fun _=>J) g B X hg hB I hI a ha T (T^2) hT ht (sq_nonneg _) hq hfiber
  change (∑p∈P,_)≤_; rw [sum_congr rfl he,←mul_sum]
  exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)

#print axioms lag_reduced_fiber

private theorem lag_reduced_total (B N H K M J X : ℕ) (hB : 0<B) (hN : N≤B) (hH : 0<H)
    (S : Finset ℕ) (hs : ∀s∈S,0<s) (ho : ∀s∈S,Nat.Coprime 2 s) (θ : ℝ)
    (T : ℝ) (hT : 0≤T) (ht : ∀m : ℕ,m≤2*max B (K*X) → (m.divisors.card:ℝ)≤T)
    (htd : ∀d∈Ioc 0 K,(d.divisors.card:ℝ)≤T) (L : ℝ) (hL : ∀g∈Icc 1 K,(harmonic (g*X):ℝ)≤L) :
    chenCenteredReducedMass B N H K M J X S θ≤K*T*(H*(T^2*(2*L*Real.sqrt ((X:ℝ)*reciprocalEnergyCap B X T)))) := by
  classical
  let P:=(S×ˢS).filter (fun p=>chenReducedPairProduct p.1 p.2<X)
  let f (p : ℕ×ℕ):=p.1.gcd p.2
  let t (d : ℕ) (p : ℕ×ℕ):=sharedRow N H 1 d p.1 p.2 ((d:ℝ)*θ) M (J-d) B (fun _=>1)
  let R:=(H:ℝ)*(T^2*(2*L*Real.sqrt ((X:ℝ)*reciprocalEnergyCap B X T)))
  have hL₀ (g : ℕ) (hg : g∈Icc 1 K) := (OAI.LargePrimeGaps.harmonic_real_nonneg (g*X)).trans (hL g hg)
  have hr (d : ℕ) (hd : d∈Ioc 0 K) : (∑p∈P,t d p)≤T*R := by
    have hd₀ := (mem_Ioc.mp hd).1
    let V := P.filter (fun p=>f p∈d.divisors)
    have he : ∑p∈P,t d p=∑p∈V,t d p := by
      symm; apply sum_subset (filter_subset ..); intro p hp hn
      have hn' : ¬f p∣d := fun h=>hn (mem_filter.mpr ⟨hp,Nat.mem_divisors.mpr ⟨h,hd₀.ne'⟩⟩)
      change ¬p.1.gcd p.2∣d at hn'
      simp only [t,sharedRow,one_mul,if_neg hn']
    rw [he,←sum_fiberwise_of_maps_to (t:=d.divisors) (g:=f) (fun p hp=>(mem_filter.mp hp).2)]
    have hsum (g : ℕ) (hg : g∈d.divisors) : (∑p∈V.filter (fun p=>f p=g),t d p)≤R := by
      have hg₀ := Nat.pos_of_mem_divisors hg
      have hgd := (Nat.mem_divisors.mp hg).1
      have hgK := (Nat.le_of_dvd hd₀ hgd).trans (mem_Ioc.mp hd).2
      have hev : V.filter (fun p=>f p=g)=P.filter (fun p=>f p=g) := by
        ext p; simp only [V,mem_filter]; constructor
        · rintro ⟨⟨hp,_⟩,hh⟩; exact ⟨hp,hh⟩
        · rintro ⟨hp,hh⟩; exact ⟨⟨hp,hh ▸ hg⟩,hh⟩
      rw [hev]
      have hcomp : 2*max B (g*X)≤2*max B (K*X) := Nat.mul_le_mul_left _ (max_le_max_left _ (Nat.mul_le_mul_right _ hgK))
      apply (lag_reduced_fiber g d B N H M (J-d) X hg₀ hgd hB hN hH S hs ho ((d:ℝ)*θ) T hT (fun m hm=>ht m (hm.trans hcomp))).trans
      dsimp only [R]; gcongr; exact hL g (mem_Icc.mpr ⟨hg₀,hgK⟩)
    apply (sum_le_sum hsum).trans; rw [sum_const,nsmul_eq_mul]
    have hdK : 1∈Icc 1 K := mem_Icc.mpr ⟨le_rfl,hd₀.trans_le (mem_Ioc.mp hd).2⟩
    have hh:=hL₀ 1 hdK
    exact mul_le_mul_of_nonneg_right (htd d hd) (by dsimp only [R]; positivity)
  change (∑d∈Ioc 0 K,∑p∈P,t d p)≤_
  apply (sum_le_sum hr).trans_eq
  rw [sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]; dsimp only [R]; ring

#print axioms lag_reduced_total

set_option maxHeartbeats 600000 in
theorem chen_centered_reduced_product_77 : ∀ᶠ v : ℕ in atTop,∀ e N H K M J : ℕ,∀ S : Finset ℕ,∀ θ : ℝ,
    1≤e → e≤v → N≤e*v^36 → 0<H → K≤v^12 → (∀s∈S,0<s) → (∀s∈S,Nat.Coprime 2 s) →
    chenCenteredReducedMass (e*v^36) N H K M J (v^77+1) S θ≤
      512*(K:ℝ)*H*e*((v:ℝ)^(1/256:ℝ))^7*(v:ℝ)^95 := by
  filter_upwards [reciprocal_height,eventually_ge_atTop (4:ℕ)] with v ht hv
  intro e N H K M J S θ he hev hN hH hK hs ho
  let B:=e*v^36
  let X:=v^77+1
  let D:=(v:ℝ)^(1/256:ℝ)
  have hv₀ : 0<v := by omega
  have hvR : (1:ℝ)≤v := by exact_mod_cast (show 1≤v by omega)
  have heR : (1:ℝ)≤e := by exact_mod_cast he
  have hD : 1≤D := Real.one_le_rpow hvR (by norm_num)
  have hD₀ := zero_le_one.trans hD
  have hpow (i j : ℕ) (h : i≤j) : v^i≤v^j := Nat.pow_le_pow_right hv₀ h
  have hrpow (i j : ℕ) (h : i≤j) : (v:ℝ)^i≤(v:ℝ)^j := pow_le_pow_right₀ hvR h
  have hB : B≤v^37 := (Nat.mul_le_mul_right _ hev).trans_eq (by ring)
  have hX : X≤2*v^77 := by dsimp only [X]; have := pow_pos hv₀ 77; omega
  have hX' : X≤v^78 := hX.trans ((Nat.mul_le_mul_right _ (by omega : 2≤v)).trans_eq (by ring))
  have hKX : K*X≤v^90 := (Nat.mul_le_mul hK hX').trans_eq (by ring)
  have hcap : 2*max B (K*X)≤v^100 := (Nat.mul_le_mul (by omega : 2≤v) (max_le (hB.trans (hpow 37 90 (by decide))) hKX)).trans
    ((by ring : v*v^90=v^91).le.trans (hpow 91 100 (by decide)))
  have hB2 : (2*B)^2≤v^76 := by
    have hh : 2*B≤v^38 := (Nat.mul_le_mul (by omega : 2≤v) hB).trans_eq (by ring)
    exact (Nat.pow_le_pow_left hh 2).trans_eq (by ring)
  have hharm (n : ℕ) (hn:n≤v^100) : (harmonic n:ℝ)≤2*D := (harmonic_le_one_add_log n).trans (by linarith only [(ht n hn).2,hD])
  have hsize := lag_reduced_total B N H K M J X (Nat.mul_pos he (pow_pos hv₀ _)) hN hH S hs ho θ D hD₀
    (fun m hm=>(ht m (hm.trans hcap)).1) (fun d hd=>(ht d ((mem_Ioc.mp hd).2.trans (hK.trans (hpow 12 100 (by decide))))).1)
    (2*D) (fun g hg=>hharm _ ((Nat.mul_le_mul_right _ (mem_Icc.mp hg).2).trans (hKX.trans (hpow 90 100 (by decide)))))
  have hXr : (X:ℝ)≤2*(v:ℝ)^77 := by exact_mod_cast hX
  have hBr : (B:ℝ)=e*(v:ℝ)^36 := by simp only [B,Nat.cast_mul,Nat.cast_pow]
  have hDX : (2*B:ℝ)^2≤(v:ℝ)^77 := (by exact_mod_cast hB2 : (2*B:ℝ)^2≤(v:ℝ)^76).trans (hrpow 76 77 (by decide))
  have hh₁ : (X:ℝ)+(2*B:ℝ)^2*(harmonic ((2*B)^2):ℝ)≤4*(v:ℝ)^77*D := by
    have hx := add_le_add hXr (mul_le_mul hDX (hharm _ (hB2.trans (hpow 76 100 (by decide)))) (OAI.LargePrimeGaps.harmonic_real_nonneg _) (by positivity))
    have hh := mul_le_mul_of_nonneg_left hD (show 0≤(v:ℝ)^77 by positivity)
    nlinarith only [hx,hh]
  have hpi : Real.pi^2≤16 := by nlinarith only [Real.pi_lt_four,Real.pi_pos,sq_nonneg (4-Real.pi),mul_pos (sub_pos.mpr Real.pi_lt_four) (show 0<4+Real.pi by positivity)]
  have hbig : (v:ℝ)^77≤(e:ℝ)^2*D^6*(v:ℝ)^113 := calc
    _ ≤ 1*1*(v:ℝ)^113 := by simpa using hrpow 77 113 (by decide)
    _ ≤ _ := by gcongr <;> first | exact one_le_pow₀ heR | exact one_le_pow₀ hD
  have hEnergy : reciprocalEnergyCap B X D≤4300*(e:ℝ)^2*D^6*(v:ℝ)^113 := by
    have h₁ : 2*((X:ℝ)+(2*B:ℝ)^2*(harmonic ((2*B)^2):ℝ))*(8*B*D^3*D)≤64*(e:ℝ)^2*D^6*(v:ℝ)^113 := calc
      _ ≤ 2*(4*(v:ℝ)^77*D)*(8*B*D^3*D) := by gcongr
      _ = 64*(e:ℝ)*D^5*(v:ℝ)^113 := by rw [hBr]; ring
      _ ≤ _ := by have he₂:=le_self_pow₀ heR (by decide : (2:ℕ)≠0); have hD₆:=pow_le_pow_right₀ hD (by decide : 5≤6); gcongr
    have h₂ : 128*Real.pi^2*X≤4096*((e:ℝ)^2*D^6*(v:ℝ)^113) := calc
      _ ≤ 128*16*(2*(v:ℝ)^77) := by gcongr
      _ = 4096*(v:ℝ)^77 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hbig (by norm_num)
    dsimp only [reciprocalEnergyCap]; nlinarith only [h₁,h₂,show 0≤(e:ℝ)^2*D^6*(v:ℝ)^113 by positivity]
  have hSQ : Real.sqrt ((X:ℝ)*reciprocalEnergyCap B X D)≤128*e*D^3*(v:ℝ)^95 := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    have hhn := OAI.LargePrimeGaps.harmonic_real_nonneg ((2*B)^2)
    calc _ ≤ (2*(v:ℝ)^77)*(4300*(e:ℝ)^2*D^6*(v:ℝ)^113) := mul_le_mul hXr hEnergy (by dsimp [reciprocalEnergyCap]; positivity) (by positivity)
         _ = 8600*((e:ℝ)^2*D^6*(v:ℝ)^190) := by ring
         _ ≤ 16384*((e:ℝ)^2*D^6*(v:ℝ)^190) := by gcongr <;> norm_num
         _ = _ := by ring
  apply hsize.trans
  calc _ ≤ (K:ℝ)*D*(H*(D^2*(2*(2*D)*(128*e*D^3*(v:ℝ)^95)))) := by gcongr
       _ = _ := by ring

#print axioms chen_centered_reduced_product_77

open private chen_actual_levels_all_inputs from Conjectures.Goldbach.ChenShortTargetDispersion

/-- The complementary actual CRT pairs in the Gram expansion. -/
noncomputable def chenCenteredLargeReducedMass (B N H K M J X : ℕ) (S : Finset ℕ) (θ : ℝ) : ℝ :=
  ∑d∈Ioc 0 K,∑p∈(S×ˢS).filter (fun p=>X≤chenReducedPairProduct p.1 p.2),
    sharedRow N H 1 d p.1 p.2 ((d:ℝ)*θ) M (J-d) B (fun _=>1)

private theorem lag_mass_split (A B H K M J X : ℕ) (S : Finset ℕ) (θ : ℝ) :
    chenCenteredDispersionMass B H K S (fun d=>(d:ℝ)*θ) (fun _=>M) (fun d=>J-d) (fun _=>A)
      (chenLagCoefficient (fun _=>1) M)=chenCenteredReducedMass A B H K M J X S θ+chenCenteredLargeReducedMass A B H K M J X S θ := by
  dsimp only [chenCenteredDispersionMass,chenCenteredReducedMass,chenCenteredLargeReducedMass]
  rw [←sum_add_distrib]; apply sum_congr rfl; intro d _
  have hp := sum_filter_add_sum_filter_not (S×ˢS) (fun p=>chenReducedPairProduct p.1 p.2<X)
    (fun p=>sharedRow B H 1 d p.1 p.2 ((d:ℝ)*θ) M (J-d) A (fun _=>1))
  simp only [not_lt] at hp
  rw [hp,sum_product]
  have hlag : chenLagCoefficient (fun _=>1) M=(fun _ _=>1) := by funext d i; simp [chenLagCoefficient]
  simp only [sharedRow,one_mul,hlag]

private theorem lag_unit_single (A B H K : ℕ) (S : Finset ℕ) (θ : ℝ) :
    chenDispersionUnitMass A B H K S θ=chenSharedUnitMass A B H K {1} (fun _=>S) θ := by
  dsimp only [chenDispersionUnitMass,chenSharedUnitMass]
  apply sum_congr rfl; intro d hd
  have h₁ : 1∈d.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,(mem_Ioc.mp hd).1.ne'⟩
  have he : ({1}:Finset ℕ)∩d.divisors={1} := inter_eq_left.mpr (singleton_subset_iff.mpr h₁)
  rw [he,sum_singleton]; simp only [one_mul,dispersionUnitRow]

set_option maxRecDepth 1700 in
set_option maxHeartbeats 450000 in
private theorem lag_const_remainder : ∀ᶠ v : ℕ in atTop,∀ e N M J j K U q : ℕ,∀ S : Finset ℕ,∀ a w : ℕ→ℂ,∀ θ : ℝ,∀ c : ℤ,
    1≤e → e≤v → N≤e*v^36 → K≤v^12 → (e*v^36)*K≤v^48 → v^48≤(e*v^36)*(K+1) → J≤2*j → v^60≤j → U+2≤v^100 →
    S⊆Icc 1 (v^48) → (∀s∈S,Nat.Coprime 2 s) → v^4≤q → q*v^4≤v^48 → IsCoprime c (q:ℤ) → |θ-(c:ℝ)/q|≤1/(q:ℝ)^2 →
    (∀m∈range N,‖a (e*v^36+m)‖≤1) → (∀s∈S,‖w s‖≤1) → (∀m∈range N,∀i∈Ico M (M+J),v^48≤(e*v^36+m)*i ∧ (e*v^36+m)*i≤U) →
    (v:ℝ)*(chenSievedBoxEnergy (e*v^36) N (v^48) M J U S a (fun _=>1) w θ-
      2*N*chenCenteredLargeReducedMass (e*v^36) N (v^48) K M J (v^77+1) S θ)≤
      1500*(e:ℝ)^2*((v:ℝ)^(1/256:ℝ))^7*(v:ℝ)^36*j*((v:ℝ)^48)^2 := by
  filter_upwards [chen_centered_reduced_product_77,chen_shared_unit_longer_lags,reciprocal_height,eventually_ge_atTop (2:ℕ)] with v hh hu ht hv
  intro e N M J j K U q S a w θ c he hev hN hK hNK hcut hJ hj hU hS ho hq hqH hc hθ ha hw hx
  let A:=e*v^36
  let H:=v^48
  let X:=v^77+1
  let D:=(v:ℝ)^(1/256:ℝ)
  let R:=(e:ℝ)^2*D^7*(v:ℝ)^36*j*(H:ℝ)^2
  let C:=chenCenteredReducedMass A N H K M J X S θ
  let G:=chenCenteredLargeReducedMass A N H K M J X S θ
  let Q:=chenDispersionUnitMass A N H K S θ
  have hv₀ : 0<v := by omega
  have hvR : (1:ℝ)≤v := by exact_mod_cast (show 1≤v by omega)
  have heR : (1:ℝ)≤e := by exact_mod_cast he
  have hD : 1≤D := Real.one_le_rpow hvR (by norm_num)
  have hD₀ := zero_le_one.trans hD
  have hpow (i j : ℕ) (h:i≤j) : v^i≤v^j := Nat.pow_le_pow_right hv₀ h
  have hNr : (N:ℝ)≤e*(v:ℝ)^36 := by exact_mod_cast hN
  have hJr : (J:ℝ)≤2*j := by exact_mod_cast hJ
  have hjr : (v:ℝ)^60≤j := by exact_mod_cast hj
  have hKr : (K:ℝ)≤(v:ℝ)^12 := by exact_mod_cast hK
  have hHr : (H:ℝ)=(v:ℝ)^48 := by simp only [H,Nat.cast_pow]
  have hH : 2*H≤v^100 := (Nat.mul_le_mul_right _ hv).trans ((by dsimp only [H]; ring : v*H=v^49).le.trans (hpow 49 100 (by decide)))
  have hQ := hu A N H K (v^48) q {1} (fun _=>S) θ c (fun _ _=>hS) ((by ring : (v^48)^2=v^96).le.trans (hpow 96 100 (by decide))) ((Nat.mul_le_mul_right K hN).trans hNK)
    (hK.trans (hpow 12 18 (by decide))) le_rfl hq hqH hH hc hθ
  rw [←lag_unit_single] at hQ
  have hQ₀ : 0≤Q := by dsimp only [Q,chenDispersionUnitMass]; positivity
  have hqv : Q*(v:ℝ)≤108*(H:ℝ)^2 := (mul_le_mul_of_nonneg_left (le_self_pow₀ hvR (by decide : (3:ℕ)≠0)) hQ₀).trans hQ
  have hC := hh e N H K M J S θ he hev hN (pow_pos hv₀ _) hK (fun s hs=>(mem_Icc.mp (hS hs)).1) ho
  change C≤512*(K:ℝ)*H*e*D^7*(v:ℝ)^95 at hC
  have hd : (v:ℝ)*N*(J*N*H*D^2)≤2*R := calc
    _ ≤ (v:ℝ)*(e*(v:ℝ)^36)*((2*j:ℝ)*(e*(v:ℝ)^36)*H*D^2) := by gcongr
    _ = 2*((e:ℝ)^2*D^2*(v:ℝ)^121*j) := by rw [hHr]; ring
    _ ≤ 2*((e:ℝ)^2*D^7*(v:ℝ)^132*j) := by have hd7:=pow_le_pow_right₀ hD (by decide : 2≤7); have hv132:=pow_le_pow_right₀ hvR (by decide : 121≤132); gcongr
    _ = _ := by dsimp only [R]; rw [hHr]; ring
  have hC₀ : 0≤C := by
    dsimp only [C,chenCenteredReducedMass]; apply sum_nonneg; intro d _; apply sum_nonneg; intro p _; dsimp only [sharedRow]; split <;> positivity
  have hC' : C≤512*((v:ℝ)^12)*H*e*D^7*(v:ℝ)^95 := hC.trans (by gcongr)
  have hcen : (v:ℝ)*N*C≤512*R := calc
    _ ≤ (v:ℝ)*(e*(v:ℝ)^36)*(512*((v:ℝ)^12)*H*e*D^7*(v:ℝ)^95) := by gcongr
    _ = 512*((e:ℝ)^2*D^7*(v:ℝ)^36*(v:ℝ)^60*(H:ℝ)^2) := by rw [hHr]; ring
    _ ≤ _ := by dsimp only [R]; gcongr
  have hunit : (v:ℝ)*N*(J*Q)≤216*R := calc
    _ = (N:ℝ)*J*(Q*v) := by ring
    _ ≤ (e*(v:ℝ)^36)*(2*j)*(108*(H:ℝ)^2) := by gcongr
    _ = 216*((e:ℝ)*1*(v:ℝ)^36*j*(H:ℝ)^2) := by ring
    _ ≤ _ := by dsimp only [R]; have he₂:=le_self_pow₀ heR (by decide : (2:ℕ)≠0); have hd₇:=one_le_pow₀ hD (n:=7); gcongr
  have h := chen_sieved_box_centering A N H M J K U S a (fun _=>1) w θ hcut ho ha (fun _ _=>by simp) hw hx D
    (fun m hm i hi=>(ht _ ((Nat.add_le_add_right (hx m hm i hi).2 2).trans hU)).1)
  rw [lag_mass_split (X:=X)] at h
  change _≤(N:ℝ)*(J*N*H*D^2+2*(C+G+J*Q)) at h
  have heq := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg v)
  have hR : 0≤R := by dsimp only [R]; positivity
  apply LE.le.trans _ (show 1500*R=_ by dsimp only [R]; rw [hHr]; ring).le
  change (v:ℝ)*(chenSievedBoxEnergy A N H M J U S a (fun _=>1) w θ-2*N*G)≤1500*R
  nlinarith only [heq,hd,hcen,hunit,hR]

#print axioms lag_const_remainder

/-- The remaining centered terms after the actual inner Vaughan divisor expansion. -/
noncomputable def chenVaughanLargeReducedMass (v P M J : ℕ) (S : Finset ℕ) (θ : ℝ) : ℝ :=
  ∑e∈Ioc 0 P,((e*(v^36-1)+1:ℕ):ℝ)*chenCenteredLargeReducedMass (e*v^36) (e*(v^36-1)+1)
    (v^48) (v^48/(e*v^36)) (ceilStart M e) (quotientWidth M J e) (v^77+1) S θ

set_option maxHeartbeats 350000 in
private theorem lag_typeII_remainder : ∀ᶠ v : ℕ in atTop,∀ P M J U q : ℕ,∀ S : Finset ℕ,∀ a w : ℕ→ℂ,∀ θ : ℝ,∀ c : ℤ,
    P^6≤v → 2≤M → v^60≤J → U+2≤v^100 → S⊆Icc 1 (v^48) → (∀s∈S,Nat.Coprime 2 s) →
    v^4≤q → q*v^4≤v^48 → IsCoprime c (q:ℤ) → |θ-(c:ℝ)/q|≤1/(q:ℝ)^2 →
    (∀m∈range (v^36),‖a (v^36+m)‖≤1) → (∀s∈S,‖w s‖≤1) → (∀m∈range (v^36),∀i∈Ico M (M+J),v^48≤(v^36+m)*i ∧ (v^36+m)*i≤U) →
    (v:ℝ)*(chenSievedBoxEnergy (v^36) (v^36) (v^48) M J U S a (fun i=>(Vaughan.typeIICoefficient P i:ℂ)) w θ-
      2*P*chenVaughanLargeReducedMass v P M J S θ) ≤ 1500*(P:ℝ)^4*((v:ℝ)^(1/256:ℝ))^7*(v:ℝ)^36*J*((v:ℝ)^48)^2 := by
  filter_upwards [lag_const_remainder,eventually_ge_atTop (2:ℕ)] with v hbox hv
  intro P M J U q S a w θ c hP hM hJ hU hS ho hq hqH hc hη ha hw hx
  let A:=v^36
  let H:=v^48
  let D:=(v:ℝ)^(1/256:ℝ)
  let R:=(v:ℝ)^36*J*((v:ℝ)^48)^2
  let E (e : ℕ) := chenSievedBoxEnergy (e*A) (e*(A-1)+1) H (ceilStart M e) (quotientWidth M J e) U S (dilateOuter e a) (fun _=>1) w θ
  let Q (e : ℕ) := ((e*(A-1)+1:ℕ):ℝ)*chenCenteredLargeReducedMass (e*A) (e*(A-1)+1) H (H/(e*A)) (ceilStart M e) (quotientWidth M J e) (v^77+1) S θ
  have hv₀ : 0<v := by omega
  have hA : 0<A := pow_pos hv₀ _
  have hPv : P≤v := (Nat.le_self_pow (by decide : 6≠0) P).trans hP
  have hrow (e : ℕ) (hem:e∈Ioc 0 P) : (v:ℝ)*(E e-2*Q e)≤1500*(P:ℝ)^2*D^7*R := by
    obtain ⟨he,hep⟩:=mem_Ioc.mp hem
    let K:=H/(e*A)
    have heA : A≤e*A := by simpa using Nat.mul_le_mul_right A he
    have hK : K≤v^12 := Nat.div_le_of_le_mul ((by dsimp only [H,A]; ring : H=A*v^12).le.trans (Nat.mul_le_mul_right _ heA))
    have hNK : (e*A)*K≤H := Nat.mul_div_le H (e*A)
    have hcut : H≤e*A*(K+1) := (Nat.lt_mul_div_succ H (Nat.mul_pos he hA)).le
    have hN : e*(A-1)+1≤e*A := by have h := Nat.mul_sub e A 1; simp only [Nat.mul_one] at h; have := Nat.mul_le_mul_left e hA; omega
    have heJ : e≤J := (hep.trans hPv).trans ((Nat.le_self_pow (by decide : 60≠0) v).trans hJ)
    have hj' : quotientWidth M J e≤2*J := (by simpa using Nat.mul_le_mul_right (quotientWidth M J e) he : quotientWidth M J e≤e*quotientWidth M J e).trans ((quotient_width_bounds M J e he).2.trans (by omega))
    have hh := hbox e (e*(A-1)+1) (ceilStart M e) (quotientWidth M J e) J K U q S (dilateOuter e a) w θ c he (hep.trans hPv) hN hK hNK hcut hj' hJ hU hS ho hq hqH hc hη
      (diluted_norm A A e he hA a ha) hw (diluted_products A A M J e H U he hA hx)
    have heq : (v:ℝ)*(E e-2*Q e)=(v:ℝ)*(E e-2*((e*(A-1)+1:ℕ):ℝ)*chenCenteredLargeReducedMass (e*A) (e*(A-1)+1) H K (ceilStart M e) (quotientWidth M J e) (v^77+1) S θ) := by dsimp only [Q,K]; ring
    rw [heq]; apply hh.trans
    calc _ = 1500*(e:ℝ)^2*D^7*R := by dsimp only [D,R]; ring
         _ ≤ _ := by have h₀ : 0≤R := by dsimp only [R]; positivity
                     gcongr
  have hh := typeII_energy_dilation P A A H M J U S a w θ hM hA
  change _≤(P:ℝ)*∑e∈Ioc 0 P,E e at hh
  have hsum := sum_le_sum hrow
  rw [←mul_sum,sum_sub_distrib,←mul_sum,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul] at hsum
  change (v:ℝ)*(_-2*P*∑e∈Ioc 0 P,Q e)≤_
  calc _ ≤ (v:ℝ)*((P:ℝ)*(∑e∈Ioc 0 P,E e)-2*P*∑e∈Ioc 0 P,Q e) := mul_le_mul_of_nonneg_left (sub_le_sub_right hh _) (Nat.cast_nonneg _)
       _ = (P:ℝ)*(v*((∑e∈Ioc 0 P,E e)-2*∑e∈Ioc 0 P,Q e)) := by ring
       _ ≤ (P:ℝ)*(P*(1500*(P:ℝ)^2*D^7*R)) := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
       _ = _ := by dsimp only [D,R]; ring

#print axioms lag_typeII_remainder

/-- Full original sieve level on the balanced box. The sole centered contribution on the right
comes from pairs whose two coprime quotients have product greater than v^77. -/
theorem chen_vaughan_actual_full_level_reduced_pairs : ∀ᶠ v : ℕ in atTop,∀ x : ℕ,v≤x → x≤2*v^96 →
    let w := rosserChenCoeff (Taske724d7d203de1af512de02c5_z x-1) (Taske724d7d203de1af512de02c5_root x+1) (roughLevel x) (chenActualQ x) (mediumLevel x)
    ∀ P V M J U q : ℕ,∀ S : Finset ℕ,∀ θ : ℝ,∀ c : ℤ,
    P^6≤v → 2≤M → v^60≤J → U+2≤v^100 → v^4≤q → q*v^4≤v^48 → IsCoprime c (q:ℤ) → |θ-(c:ℝ)/q|≤1/(q:ℝ)^2 →
    S⊆Icc 1 (roughLevel x) → (∀m∈range (v^36),∀i∈Ico M (M+J),v^48≤(v^36+m)*i ∧ (v^36+m)*i≤U) →
    (chenSievedBoxEnergy (v^36) (v^36) (v^48) M J U S (fun m=>(Vaughan.longPart V ArithmeticFunction.vonMangoldt m:ℂ))
      (fun i=>(Vaughan.typeIICoefficient P i:ℂ)) (fun s=>(w s:ℂ)) θ-
      2*P*((v:ℝ)^(1/256:ℝ))^2*chenVaughanLargeReducedMass v P M J (S.filter (fun s=>w s≠0)) θ)*(v:ℝ)^(229/768:ℝ)≤
      1500*(v:ℝ)^36*J*((v:ℝ)^48)^2 := by
  classical
  obtain ⟨n,hn⟩:=eventually_atTop.1 actual_rosser_data
  filter_upwards [lag_typeII_remainder,chen_actual_levels_all_inputs,reciprocal_height,eventually_ge_atTop n,eventually_ge_atTop (1000:ℕ)] with v hbox hlevels ht hvn hv
  intro x hxlo hxhi w P V M J U q S θ c hP hM hJscale hU hq hqH hc hη hS hx
  let A:=v^36
  let B:=v^36
  have h₀ : 0<v := by omega
  have hJ : 0<J := (pow_pos h₀ 60).trans_le hJscale
  let Z := Taske724d7d203de1af512de02c5_z x
  let y := Taske724d7d203de1af512de02c5_root x+1
  have hdata := hn x (hvn.trans hxlo)
  have hz : 3≤Z := (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_z_bounds (hv.trans hxlo)).1
  have hband := actual_band x (by omega : 0<Z)
  have hprod : chenOddProduct (Z-1)=roughProduct x := by dsimp only [Z,roughProduct,chenOddProduct]; rw [Nat.sub_add_cancel (show 1≤_ by omega)]
  have hQ (s : ℕ) (hs : s∈chenBandPrimes (Z-1) y) : chenActualQ x s∣chenOddProduct (Z-1) := hprod.symm ▸ (hdata.2.2 s (hband ▸ hs)).1
  let F := S.filter (fun s=>w s≠0)
  have ho (s : ℕ) (hs : s∈F) : Nat.Coprime 2 s := by
    by_contra h; exact (mem_filter.mp hs).2 (rosser_even_vanish _ _ _ s (by omega : 2≤Z-1) _ _ hQ h)
  have hs (s : ℕ) (hg : s∈F) := mem_Icc.mp (hS (mem_filter.mp hg).1)
  have hw (s : ℕ) (hg : s∈F) : ‖(w s:ℂ)‖≤1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]; exact rosser_coeff_height s _ _ _ (hs s hg).1 _ _ hQ
  let L := (v:ℝ)^(1/256:ℝ)
  let a (m : ℕ) : ℂ := (Vaughan.longPart V ArithmeticFunction.vonMangoldt m:ℂ)/(L:ℂ)
  let b (i : ℕ) : ℂ := Vaughan.typeIICoefficient P i
  have hL : 0<L := Real.rpow_pos_of_pos (by exact_mod_cast h₀) _
  have ha (m : ℕ) (hm : m∈range B) : ‖a (A+m)‖≤1 := by
    dsimp only [a]; rw [norm_div,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL,div_le_one hL]
    apply (Vaughan.abs_longPart_le V ArithmeticFunction.vonMangoldt _).trans
    rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]; apply ArithmeticFunction.vonMangoldt_le_log.trans
    apply (ht _ _).2
    have hh := (hx m hm M (mem_Ico.mpr ⟨le_rfl,by omega⟩)).2
    change (A+m)*M≤U at hh
    exact (Nat.le_mul_of_pos_right (A+m) (by omega : 0<M)).trans (hh.trans (by omega))
  have hD : roughLevel x≤v^48 := by exact_mod_cast (hlevels x hxhi).2.1
  have he := hbox P M J U q F a (fun s=>(w s:ℂ)) θ c hP hM hJscale hU (fun s hg=>mem_Icc.mpr ⟨(hs s hg).1,(hs s hg).2.trans hD⟩) ho hq hqH hc hη ha hw hx
  have hscale := sieve_box_scale_outer A B (v^48) M J U F a b (fun s=>(w s:ℂ)) θ (L:ℂ)
  have hlc : (L:ℂ)≠0 := by exact_mod_cast hL.ne'
  have hrow (m : ℕ) : (L:ℂ)*a m=(Vaughan.longPart V ArithmeticFunction.vonMangoldt m:ℂ) := by dsimp only [a]; field_simp
  simp only [hrow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL] at hscale
  have heq (m i : ℕ) : dispersionFactor θ b (fun s=>(w s:ℂ)) S m i=dispersionFactor θ b (fun s=>(w s:ℂ)) F m i := by
    dsimp only [dispersionFactor]; congr 1; symm
    apply sum_subset (filter_subset ..); intro s hs hh
    have hh' : w s=0 := by by_contra h; exact hh (mem_filter.mpr ⟨hs,h⟩)
    simp [hh']
  have hfull : chenSievedBoxEnergy A B (v^48) M J U S (fun m=>(Vaughan.longPart V ArithmeticFunction.vonMangoldt m:ℂ)) b (fun s=>(w s:ℂ)) θ =
    chenSievedBoxEnergy A B (v^48) M J U F (fun m=>(Vaughan.longPart V ArithmeticFunction.vonMangoldt m:ℂ)) b (fun s=>(w s:ℂ)) θ := by simp only [chenSievedBoxEnergy,heq]
  let E:=chenSievedBoxEnergy A B (v^48) M J U F a b (fun s=>(w s:ℂ)) θ
  let Q:=chenVaughanLargeReducedMass v P M J F θ
  let R:=1500*(v:ℝ)^36*J*((v:ℝ)^48)^2
  have hvR : (0:ℝ)<v := by exact_mod_cast h₀
  have hP' : (P:ℝ)≤(v:ℝ)^(1/6:ℝ) := calc
    _ = ((P:ℝ)^6)^(1/6:ℝ) := by rw [←Real.rpow_natCast (P:ℝ) 6,←Real.rpow_mul (Nat.cast_nonneg P)]; norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hP) (by norm_num)
  have hP4 : (P:ℝ)^4≤(v:ℝ)^(2/3:ℝ) := (pow_le_pow_left₀ (Nat.cast_nonneg _) hP' 4).trans_eq (by rw [←Real.rpow_mul_natCast hvR.le]; norm_num)
  have hL9 : L^9=(v:ℝ)^(9/256:ℝ) := by dsimp only [L]; rw [←Real.rpow_mul_natCast hvR.le]; norm_num
  have hh : (v:ℝ)*(E-2*P*Q)≤(P:ℝ)^4*L^7*R := he.trans_eq (by dsimp only [L,R]; ring)
  have hpow : (v:ℝ)^(229/768:ℝ)*((v:ℝ)^(2/3:ℝ)*L^9)=v := by rw [hL9,←Real.rpow_add hvR,←Real.rpow_add hvR]; norm_num
  change (chenSievedBoxEnergy _ _ _ _ _ _ _ _ b _ _-2*P*L^2*Q)*(v:ℝ)^(229/768:ℝ)≤R
  rw [hfull,hscale]
  apply le_of_mul_le_mul_right (a:=(v:ℝ)^(2/3:ℝ)*L^9) _ (by positivity)
  rw [mul_assoc,hpow]
  change (L^2*E-2*P*L^2*Q)*(v:ℝ)≤_
  calc _ = L^2*(v*((E-2*P*Q))) := by ring
       _ ≤ L^2*((P:ℝ)^4*L^7*R) := mul_le_mul_of_nonneg_left hh (sq_nonneg _)
       _ = R*((P:ℝ)^4*L^9) := by ring
       _ ≤ _ := by have hR : 0≤R := by dsimp only [R]; positivity
                   gcongr

#print axioms chen_vaughan_actual_full_level_reduced_pairs

open MathlibNt.SieveTheory.LinearSieve
open Taske724d7d203de1af512de02c5_chen_A2_upper_aux
open Taske724d7d203de1af512de02c5_chen_A2_upper_aux.A2PerP
open private medium_unique mediumCut mediumCut_large mediumLimit odd_product_factors mediumPrimes from Conjectures.Goldbach.ChenShortTargetWindow

private theorem lag_upper_two (Q D a b : ℕ) (ha:a.Prime) (hb:b.Prime) (hab:a<b) (hQ:0<Q) (hq:a*b∣Q) (hd:b^3<D) :
    upperRosserWeight Q D (a*b)=1 := by
  classical
  have hap : (a*b).primeFactors={a,b} := by rw [Nat.primeFactors_mul ha.ne_zero hb.ne_zero,ha.primeFactors,hb.primeFactors]; simp
  have hadd : a*b<D := ((Nat.mul_le_mul_right b hab.le).trans ((sq b).symm.le.trans (Nat.pow_le_pow_right hb.pos (by decide : 2≤3)))).trans_lt hd
  have hadm : UpperRosserAdmissible D (a*b) := by
    unfold UpperRosserAdmissible UpperRosserAdmissibleSet; rw [hap]
    intro c hc hpar; simp only [mem_insert,mem_singleton] at hc
    rcases hc with hc|hc
    · subst c
      have hh : ({a,b}:Finset ℕ).filter (fun n=>a≤n)={a,b} := by
        ext n; simp only [mem_filter,mem_insert,mem_singleton]; omega
      exfalso; apply hpar; rw [hh]; simp [hab.ne]
    · subst c
      have hh : ({a,b}:Finset ℕ).filter (fun n=>b≤n)={b} := by
        ext n; simp only [mem_filter,mem_insert,mem_singleton]; omega
      rw [hh,prod_singleton,id_eq]; convert hd using 1 <;> ring
  rw [upperRosserWeight,if_pos ⟨Nat.mem_divisors.mpr ⟨hq,hQ.ne'⟩,hadd,hadm⟩,hap]
  simp [hab.ne]

private theorem lag_medium_two_coeff (z y D p a b : ℕ) (Q V : ℕ→ℕ) (hp : p∈chenBandPrimes z y)
    (ha:a.Prime) (hb:b.Prime) (hab:a<b) (hQ : ∀p∈chenBandPrimes z y,Q p∣chenOddProduct z)
    (hq:a*b∣Q p) (hd:b^3<V p) :
    rosserChenCoeff z y D Q V (p*(a*b))= -(1/2:ℝ) := by
  classical
  let r:=p*(a*b)
  let F:=(chenBandPrimes z y).filter (fun t=>t∣r ∧ r/t∣Q t)
  have hpr := (mem_filter.mp hp).2
  have hpdiv : p∣r := dvd_mul_right .. 
  have hrp : r/p=a*b := Nat.mul_div_cancel_left _ hpr.pos
  have hpmem : p∈F := mem_filter.mpr ⟨hp,hpdiv,hrp ▸ hq⟩
  have hr : 0<r := Nat.mul_pos hpr.pos (Nat.mul_pos ha.pos hb.pos)
  have hF : F={p} := by
    apply eq_singleton_iff_unique_mem.mpr ⟨hpmem,?_⟩; intro q hq'
    exact card_le_one.mp (medium_unique r z y hr Q hQ) q hq' p hpmem
  have hpP : ¬ p∣chenOddProduct z := by
    intro hh
    have hf := (odd_product_factors p z).mp (Nat.mem_primeFactors.mpr ⟨hpr,hh,(Taske724d7d203de1af512de02c5_chen_A1_lower_aux_oddProd_squarefree _).ne_zero⟩)
    have := (mem_Ioc.mp (mem_filter.mp hp).1).1; omega
  have hlow : lowerRosserWeight (chenOddProduct z) D r=0 := by
    unfold lowerRosserWeight; rw [if_neg]; intro h; exact hpP (hpdiv.trans (Nat.mem_divisors.mp h.1).1)
  have hQpos : 0<Q p := Nat.pos_of_dvd_of_pos (hQ p hp) (Nat.pos_of_ne_zero (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_oddProd_squarefree _).ne_zero)
  change lowerRosserWeight (chenOddProduct z) D r-(∑t∈F,upperRosserWeight (Q t) (V t) (r/t))/2=_
  rw [hlow,hF,sum_singleton,hrp,lag_upper_two _ _ _ _ ha hb hab hQpos hq hd]; ring

#print axioms lag_medium_two_coeff

private theorem lag_actual_pair_formula : ∀ᶠ x : ℕ in atTop,∀ p a b : ℕ,p∈mediumPrimes x → 3≤a → a.Prime → b.Prime → a<b →
    (b+1)^3≤ mediumLevel x p →
    rosserChenCoeff (Taske724d7d203de1af512de02c5_z x-1) (Taske724d7d203de1af512de02c5_root x+1)
       (roughLevel x) (chenActualQ x) (mediumLevel x) (p*(a*b))= -(1/2:ℝ) := by
  filter_upwards [actual_rosser_data,eventually_ge_atTop (1000:ℕ)] with x hdata hx
  intro p a b hp h₀ ha hb hab hD
  let Z:=Taske724d7d203de1af512de02c5_z x
  have hz : 3≤Z := (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_z_bounds hx).1
  have hband := actual_band x (by omega : 0<Z)
  have hprod : chenOddProduct (Z-1)=roughProduct x := by dsimp only [Z,roughProduct,chenOddProduct]; rw [Nat.sub_add_cancel (show 1≤_ by omega)]
  have hQ (s : ℕ) (hs : s∈chenBandPrimes (Z-1) (Taske724d7d203de1af512de02c5_root x+1)) : chenActualQ x s∣chenOddProduct (Z-1) := hprod.symm ▸ (hdata.2.2 s (hband ▸ hs)).1
  have hcut := mediumCut_large (b+1) hD
  have hdiv (r : ℕ) (hr:r.Prime) (hr₀:3≤r) (hrb:r≤b) : r∣chenActualQ x p := by
    apply Nat.dvd_of_mem_primeFactors
    change r∈(a2OddProd (mediumCut x p)).primeFactors
    rw [a2OddProd_factors]
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hr₀,by omega⟩,hr⟩
  have hcop := (Nat.coprime_primes ha hb).mpr hab.ne
  have h₁ := hcop.mul_dvd_of_dvd_of_dvd (hdiv a ha h₀ hab.le) (hdiv b hb (h₀.trans hab.le) le_rfl)
  have h₂ := (Nat.pow_lt_pow_left (show b<b+1 by omega) (by decide : (3:ℕ)≠0)).trans_le hD
  exact lag_medium_two_coeff _ _ _ _ _ _ _ _ (hband.symm ▸ hp) ha hb hab hQ h₁ h₂

#print axioms lag_actual_pair_formula

open private dispersion_factor_cross dispersion_half_coherent from Conjectures.Goldbach.ChenShortTargetWindow

private noncomputable def lagPhysicalPair (A N H M J d : ℕ) (θ : ℝ) (p : ℕ×ℕ) : ℂ :=
  if p.1.gcd p.2∣d then ∑n∈range N,chenDispersionCenteredRow p.1 p.2 d M (J-d) H ((d:ℝ)*θ) (fun _=>1) (A+n) else 0

/-- A single complex sum retains both Rosser coefficients and every lag on the surviving
pair set. -/
noncomputable def chenCoherentLargeReducedMass (A N H K M J X : ℕ) (S : Finset ℕ) (w : ℕ→ℂ) (θ : ℝ) : ℝ :=
  ‖∑d∈Ioc 0 K,∑p∈(S×ˢS).filter (fun p=>X≤chenReducedPairProduct p.1 p.2),
    ((starRingEnd ℂ) (w p.1)*w p.2)*lagPhysicalPair A N H M J d θ p‖

set_option maxRecDepth 2300 in
set_option maxHeartbeats 2400000 in
private theorem lag_coherent_large_gram (A B H K M J X : ℕ) (S : Finset ℕ) (w : ℕ→ℂ) (θ : ℝ)
    (hs : ∀s∈S,Nat.Coprime 2 s) (hw : ∀s∈S,‖w s‖≤1) (hcut : H≤A*(K+1)) :
    let N:=Ico M (M+J)
    let G:=dispersionGram A B H (dispersionFactor θ (fun _=>1) w S)
    ‖∑i∈N,∑j∈N.filter (fun j=>i<j),G j i‖≤
      chenCenteredReducedMass A B H K M J X S θ+chenCoherentLargeReducedMass A B H K M J X S w θ+
      J*chenDispersionUnitMass A B H K S θ := by
  classical
  intro N G
  have hz (i : ℕ) (_:i∈N) (j : ℕ) (_:j∈N) (hij:i<j) (hK:K<j-i) : G j i=0 := by
    dsimp only [G,dispersionGram]; apply sum_eq_zero; intro n _
    have hn:=hcut.trans (Nat.mul_le_mul (Nat.le_add_right A n) hK)
    simp only [max_eq_left hij.le,min_eq_right hij.le,Nat.sub_eq_zero_of_le hn,Nat.cast_zero,zero_mul]
  rw [window_upper_lags M J K (fun i j=>G j i) hz]
  let D:=Ioc 0 K
  let P:=S×ˢS
  let F:=P.filter (fun p=>chenReducedPairProduct p.1 p.2<X)
  let T:=P.filter (fun p=>X≤chenReducedPairProduct p.1 p.2)
  let z (p : ℕ×ℕ):=(starRingEnd ℂ) (w p.1)*w p.2
  let C (d : ℕ) := lagPhysicalPair A B H M J d θ
  let V (d : ℕ) (p : ℕ×ℕ) := if p.1.gcd p.2∣d then ((J-d:ℕ):ℂ)*((p.1.lcm p.2:ℕ):ℂ)⁻¹*dispersionUnitRow A B H (p.1.lcm p.2) d θ else 0
  let W (d : ℕ) (p : ℕ×ℕ) := (1/((p.1.lcm p.2:ℕ):ℝ))*‖dispersionUnitRow A B H (p.1.lcm p.2) d θ‖
  have hrow (d : ℕ) (hd : d∈D) : (∑i∈range (J-d),G (M+i+d) (M+i))=∑p∈P,z p*(C d p+V d p) := by
    have he (i : ℕ) : G (M+i+d) (M+i)=∑p∈P,z p*dispersionCell A B H p.1 p.2 (M+i) (M+i+d) θ := by
      have h:=dispersion_factor_cross A B H S (fun _=>1) w θ (M+i) (M+i+d) (by have := (mem_Ioc.mp hd).1; omega)
      simpa only [P,z,sum_product,one_mul,mul_one,map_one] using h
    simp_rw [he]; rw [sum_comm]; apply sum_congr rfl; intro p hp; rw [←mul_sum]
    have h:=lag_cell_decomposition A B H M (J-d) p.1 p.2 d θ (fun _=>1) (hs _ (mem_product.mp hp).1)
    simp only [one_mul,sum_const,card_range,nsmul_eq_mul,mul_one] at h
    rw [h]; dsimp only [C,V,lagPhysicalPair]; split_ifs <;> simp
  have hz₀ (p : ℕ×ℕ) (hp:p∈P) : ‖z p‖≤1 := by
    dsimp only [z]; rw [norm_mul,Complex.norm_conj]; exact mul_le_one₀ (hw _ (mem_product.mp hp).1) (norm_nonneg _) (hw _ (mem_product.mp hp).2)
  have hsplit (d : ℕ) : (∑p∈P,z p*C d p)=(∑p∈F,z p*C d p)+(∑p∈T,z p*C d p) := by
    simpa only [F,T,not_lt] using (sum_filter_add_sum_filter_not P (fun p=>chenReducedPairProduct p.1 p.2<X) (fun p=>z p*C d p)).symm
  have hvec : (∑d∈D,∑p∈P,z p*(C d p+V d p))=
      ((∑d∈D,∑p∈F,z p*C d p)+(∑d∈D,∑p∈T,z p*C d p))+(∑d∈D,∑p∈P,z p*V d p) := by
    simp_rw [mul_add,sum_add_distrib,hsplit,sum_add_distrib]
  have hlow : ‖∑d∈D,∑p∈F,z p*C d p‖≤chenCenteredReducedMass A B H K M J X S θ := by
    apply (norm_sum_le ..).trans; apply sum_le_sum; intro d _
    apply (norm_sum_le ..).trans; apply sum_le_sum; intro p hp
    rw [norm_mul]; apply (mul_le_of_le_one_left (norm_nonneg _) (hz₀ p (mem_filter.mp hp).1)).trans_eq
    dsimp only [C,lagPhysicalPair,sharedRow]; simp only [one_mul]; split_ifs <;> simp
  have hunit : ‖∑d∈D,∑p∈P,z p*V d p‖≤J*chenDispersionUnitMass A B H K S θ := by
    have h (d : ℕ) (p : ℕ×ℕ) (hp:p∈P) : ‖z p*V d p‖≤J*W d p := by
      rw [norm_mul]; apply (mul_le_of_le_one_left (norm_nonneg _) (hz₀ p hp)).trans
      dsimp only [V,W]; split_ifs
      · rw [norm_mul,norm_mul,norm_inv,Complex.norm_natCast,Complex.norm_natCast,one_div,←mul_assoc]
        gcongr; exact_mod_cast Nat.sub_le J d
      · rw [norm_zero]; positivity
    apply (norm_sum_le ..).trans
    apply (sum_le_sum (s:=D) (fun d _=>(norm_sum_le ..).trans (sum_le_sum (fun p hp=>h d p hp)))).trans_eq
    dsimp only [W,P,D,chenDispersionUnitMass,dispersionUnitRow]; simp_rw [←mul_sum,sum_product]
  rw [sum_congr rfl hrow,hvec]
  let sf:=∑d∈D,∑p∈F,z p*C d p
  let st:=∑d∈D,∑p∈T,z p*C d p
  let sv:=∑d∈D,∑p∈P,z p*V d p
  change ‖(sf+st)+sv‖≤chenCenteredReducedMass A B H K M J X S θ+‖st‖+J*chenDispersionUnitMass A B H K S θ
  calc _ ≤ ‖sf+st‖+‖sv‖ := norm_add_le .. 
       _ ≤ (‖sf‖+‖st‖)+‖sv‖ := add_le_add (norm_add_le ..) (le_refl _)
       _ ≤ _ := add_le_add (add_le_add hlow (le_refl _)) hunit

#print axioms lag_coherent_large_gram

private theorem lag_sieved_coherent (A B H M J K U X : ℕ) (S : Finset ℕ) (a w : ℕ→ℂ) (θ : ℝ)
    (hA : H≤A*(K+1)) (hs : ∀s∈S,Nat.Coprime 2 s) (ha : ∀m∈range B,‖a (A+m)‖≤1) (hw : ∀s∈S,‖w s‖≤1)
    (hI : ∀m∈range B,∀i∈Ico M (M+J),H≤(A+m)*i ∧ (A+m)*i≤U) (T : ℝ)
    (hdiv : ∀m∈range B,∀i∈Ico M (M+J),(((A+m)*i+2).divisors.card:ℝ)≤T) :
    chenSievedBoxEnergy A B H M J U S a (fun _=>1) w θ≤B*(J*B*H*T^2+
      2*(chenCenteredReducedMass A B H K M J X S θ+chenCoherentLargeReducedMass A B H K M J X S w θ+J*chenDispersionUnitMass A B H K S θ)) := by
  classical
  let N := Ico M (M+J)
  let F := dispersionFactor θ (fun _=>1) w S
  have hf (m : ℕ) (hm : m∈range B) (i : ℕ) (hi : i∈N) : ‖F (A+m) i‖≤T := by
    let n := (A+m)*i+2
    let L := S.filter (fun s => s∣n)
    have hsub : L⊆n.divisors := fun s h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2,by dsimp [n]; omega⟩
    have hsum := (norm_sum_le L w).trans (sum_le_sum (s:=L) (fun s hs => hw s (mem_filter.mp hs).1))
    rw [sum_const,nsmul_eq_mul,mul_one] at hsum
    change ‖(1:ℂ)*(RealPhase.phase θ)^((A+m)*i)*(∑ s∈S,if s∣n then w s else 0)‖≤_
    rw [←sum_filter,norm_mul,norm_mul,norm_pow,RealPhase.norm_phase,one_pow,mul_one]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by simp : ‖(1:ℂ)‖≤1)).trans
      ((hsum.trans (by exact_mod_cast card_le_card hsub : (L.card:ℝ)≤n.divisors.card)).trans (hdiv m hm i hi))
  have hdiag (i : ℕ) (hi : i∈N) : ‖dispersionGram A B H F i i‖≤B*(H*T^2) := by
    dsimp only [dispersionGram]; simp only [max_self,min_self,Nat.sub_self,mul_zero,Nat.sub_zero]
    have hh := (norm_sum_le (range B) _).trans (sum_le_sum (s:=range B) (fun m hm => show
      ‖(H:ℂ)*(F (A+m) i*(starRingEnd ℂ) (F (A+m) i))‖≤(H:ℝ)*T^2 by
      rw [norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_conj,←sq]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hf m hm i hi) 2) (Nat.cast_nonneg _)))
    simpa only [sum_const,card_range,nsmul_eq_mul] using hh
  have hd := sum_le_sum hdiag
  rw [sum_const,nsmul_eq_mul] at hd
  have hc : N.card=J := by dsimp only [N]; simp
  rw [hc] at hd
  apply (dispersion_half_coherent A B H U N a F ha hI).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply add_le_add (hd.trans_eq (by push_cast; ring))
  exact mul_le_mul_of_nonneg_left (lag_coherent_large_gram A B H K M J X S w θ hs hw hA) (by norm_num)

#print axioms lag_sieved_coherent

set_option maxRecDepth 1700 in
set_option maxHeartbeats 450000 in
private theorem lag_const_coherent_remainder : ∀ᶠ v : ℕ in atTop,∀ e N M J j K U q : ℕ,∀ S : Finset ℕ,∀ a w : ℕ→ℂ,∀ θ : ℝ,∀ c : ℤ,
    1≤e → e≤v → N≤e*v^36 → K≤v^12 → (e*v^36)*K≤v^48 → v^48≤(e*v^36)*(K+1) → J≤2*j → v^60≤j → U+2≤v^100 →
    S⊆Icc 1 (v^48) → (∀s∈S,Nat.Coprime 2 s) → v^4≤q → q*v^4≤v^48 → IsCoprime c (q:ℤ) → |θ-(c:ℝ)/q|≤1/(q:ℝ)^2 →
    (∀m∈range N,‖a (e*v^36+m)‖≤1) → (∀s∈S,‖w s‖≤1) → (∀m∈range N,∀i∈Ico M (M+J),v^48≤(e*v^36+m)*i ∧ (e*v^36+m)*i≤U) →
    (v:ℝ)*(chenSievedBoxEnergy (e*v^36) N (v^48) M J U S a (fun _=>1) w θ-
      2*N*chenCoherentLargeReducedMass (e*v^36) N (v^48) K M J (v^77+1) S w θ)≤
      1500*(e:ℝ)^2*((v:ℝ)^(1/256:ℝ))^7*(v:ℝ)^36*j*((v:ℝ)^48)^2 := by
  filter_upwards [chen_centered_reduced_product_77,chen_shared_unit_longer_lags,reciprocal_height,eventually_ge_atTop (2:ℕ)] with v hh hu ht hv
  intro e N M J j K U q S a w θ c he hev hN hK hNK hcut hJ hj hU hS ho hq hqH hc hθ ha hw hx
  let A:=e*v^36
  let H:=v^48
  let X:=v^77+1
  let D:=(v:ℝ)^(1/256:ℝ)
  let R:=(e:ℝ)^2*D^7*(v:ℝ)^36*j*(H:ℝ)^2
  let C:=chenCenteredReducedMass A N H K M J X S θ
  let G:=chenCoherentLargeReducedMass A N H K M J X S w θ
  let Q:=chenDispersionUnitMass A N H K S θ
  have hv₀ : 0<v := by omega
  have hvR : (1:ℝ)≤v := by exact_mod_cast (show 1≤v by omega)
  have heR : (1:ℝ)≤e := by exact_mod_cast he
  have hD : 1≤D := Real.one_le_rpow hvR (by norm_num)
  have hD₀ := zero_le_one.trans hD
  have hpow (i j : ℕ) (h:i≤j) : v^i≤v^j := Nat.pow_le_pow_right hv₀ h
  have hNr : (N:ℝ)≤e*(v:ℝ)^36 := by exact_mod_cast hN
  have hJr : (J:ℝ)≤2*j := by exact_mod_cast hJ
  have hjr : (v:ℝ)^60≤j := by exact_mod_cast hj
  have hKr : (K:ℝ)≤(v:ℝ)^12 := by exact_mod_cast hK
  have hHr : (H:ℝ)=(v:ℝ)^48 := by simp only [H,Nat.cast_pow]
  have hH : 2*H≤v^100 := (Nat.mul_le_mul_right _ hv).trans ((by dsimp only [H]; ring : v*H=v^49).le.trans (hpow 49 100 (by decide)))
  have hQ := hu A N H K (v^48) q {1} (fun _=>S) θ c (fun _ _=>hS) ((by ring : (v^48)^2=v^96).le.trans (hpow 96 100 (by decide))) ((Nat.mul_le_mul_right K hN).trans hNK)
    (hK.trans (hpow 12 18 (by decide))) le_rfl hq hqH hH hc hθ
  rw [←lag_unit_single] at hQ
  have hQ₀ : 0≤Q := by dsimp only [Q,chenDispersionUnitMass]; positivity
  have hqv : Q*(v:ℝ)≤108*(H:ℝ)^2 := (mul_le_mul_of_nonneg_left (le_self_pow₀ hvR (by decide : (3:ℕ)≠0)) hQ₀).trans hQ
  have hC := hh e N H K M J S θ he hev hN (pow_pos hv₀ _) hK (fun s hs=>(mem_Icc.mp (hS hs)).1) ho
  change C≤512*(K:ℝ)*H*e*D^7*(v:ℝ)^95 at hC
  have hd : (v:ℝ)*N*(J*N*H*D^2)≤2*R := calc
    _ ≤ (v:ℝ)*(e*(v:ℝ)^36)*((2*j:ℝ)*(e*(v:ℝ)^36)*H*D^2) := by gcongr
    _ = 2*((e:ℝ)^2*D^2*(v:ℝ)^121*j) := by rw [hHr]; ring
    _ ≤ 2*((e:ℝ)^2*D^7*(v:ℝ)^132*j) := by have hd7:=pow_le_pow_right₀ hD (by decide : 2≤7); have hv132:=pow_le_pow_right₀ hvR (by decide : 121≤132); gcongr
    _ = _ := by dsimp only [R]; rw [hHr]; ring
  have hC₀ : 0≤C := by
    dsimp only [C,chenCenteredReducedMass]; apply sum_nonneg; intro d _; apply sum_nonneg; intro p _; dsimp only [sharedRow]; split <;> positivity
  have hC' : C≤512*((v:ℝ)^12)*H*e*D^7*(v:ℝ)^95 := hC.trans (by gcongr)
  have hcen : (v:ℝ)*N*C≤512*R := calc
    _ ≤ (v:ℝ)*(e*(v:ℝ)^36)*(512*((v:ℝ)^12)*H*e*D^7*(v:ℝ)^95) := by gcongr
    _ = 512*((e:ℝ)^2*D^7*(v:ℝ)^36*(v:ℝ)^60*(H:ℝ)^2) := by rw [hHr]; ring
    _ ≤ _ := by dsimp only [R]; gcongr
  have hunit : (v:ℝ)*N*(J*Q)≤216*R := calc
    _ = (N:ℝ)*J*(Q*v) := by ring
    _ ≤ (e*(v:ℝ)^36)*(2*j)*(108*(H:ℝ)^2) := by gcongr
    _ = 216*((e:ℝ)*1*(v:ℝ)^36*j*(H:ℝ)^2) := by ring
    _ ≤ _ := by dsimp only [R]; have he₂:=le_self_pow₀ heR (by decide : (2:ℕ)≠0); have hd₇:=one_le_pow₀ hD (n:=7); gcongr
  have h := lag_sieved_coherent A N H M J K U X S a w θ hcut ho ha hw hx D
    (fun m hm i hi=>(ht _ ((Nat.add_le_add_right (hx m hm i hi).2 2).trans hU)).1)
  change _≤(N:ℝ)*(J*N*H*D^2+2*(C+G+J*Q)) at h
  have heq := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg v)
  have hR : 0≤R := by dsimp only [R]; positivity
  apply LE.le.trans _ (show 1500*R=_ by dsimp only [R]; rw [hHr]; ring).le
  change (v:ℝ)*(chenSievedBoxEnergy A N H M J U S a (fun _=>1) w θ-2*N*G)≤1500*R
  nlinarith only [heq,hd,hcen,hunit,hR]

#print axioms lag_const_coherent_remainder

/-- The remaining centered terms after the actual inner Vaughan divisor expansion. -/
noncomputable def chenVaughanCoherentLargeReducedMass (v P M J : ℕ) (S : Finset ℕ) (w : ℕ→ℂ) (θ : ℝ) : ℝ :=
  ∑e∈Ioc 0 P,((e*(v^36-1)+1:ℕ):ℝ)*chenCoherentLargeReducedMass (e*v^36) (e*(v^36-1)+1)
    (v^48) (v^48/(e*v^36)) (ceilStart M e) (quotientWidth M J e) (v^77+1) S w θ

set_option maxHeartbeats 350000 in
private theorem lag_typeII_coherent_remainder : ∀ᶠ v : ℕ in atTop,∀ P M J U q : ℕ,∀ S : Finset ℕ,∀ a w : ℕ→ℂ,∀ θ : ℝ,∀ c : ℤ,
    P^6≤v → 2≤M → v^60≤J → U+2≤v^100 → S⊆Icc 1 (v^48) → (∀s∈S,Nat.Coprime 2 s) →
    v^4≤q → q*v^4≤v^48 → IsCoprime c (q:ℤ) → |θ-(c:ℝ)/q|≤1/(q:ℝ)^2 →
    (∀m∈range (v^36),‖a (v^36+m)‖≤1) → (∀s∈S,‖w s‖≤1) → (∀m∈range (v^36),∀i∈Ico M (M+J),v^48≤(v^36+m)*i ∧ (v^36+m)*i≤U) →
    (v:ℝ)*(chenSievedBoxEnergy (v^36) (v^36) (v^48) M J U S a (fun i=>(Vaughan.typeIICoefficient P i:ℂ)) w θ-
      2*P*chenVaughanCoherentLargeReducedMass v P M J S w θ) ≤ 1500*(P:ℝ)^4*((v:ℝ)^(1/256:ℝ))^7*(v:ℝ)^36*J*((v:ℝ)^48)^2 := by
  filter_upwards [lag_const_coherent_remainder,eventually_ge_atTop (2:ℕ)] with v hbox hv
  intro P M J U q S a w θ c hP hM hJ hU hS ho hq hqH hc hη ha hw hx
  let A:=v^36
  let H:=v^48
  let D:=(v:ℝ)^(1/256:ℝ)
  let R:=(v:ℝ)^36*J*((v:ℝ)^48)^2
  let E (e : ℕ) := chenSievedBoxEnergy (e*A) (e*(A-1)+1) H (ceilStart M e) (quotientWidth M J e) U S (dilateOuter e a) (fun _=>1) w θ
  let Q (e : ℕ) := ((e*(A-1)+1:ℕ):ℝ)*chenCoherentLargeReducedMass (e*A) (e*(A-1)+1) H (H/(e*A)) (ceilStart M e) (quotientWidth M J e) (v^77+1) S w θ
  have hv₀ : 0<v := by omega
  have hA : 0<A := pow_pos hv₀ _
  have hPv : P≤v := (Nat.le_self_pow (by decide : 6≠0) P).trans hP
  have hrow (e : ℕ) (hem:e∈Ioc 0 P) : (v:ℝ)*(E e-2*Q e)≤1500*(P:ℝ)^2*D^7*R := by
    obtain ⟨he,hep⟩:=mem_Ioc.mp hem
    let K:=H/(e*A)
    have heA : A≤e*A := by simpa using Nat.mul_le_mul_right A he
    have hK : K≤v^12 := Nat.div_le_of_le_mul ((by dsimp only [H,A]; ring : H=A*v^12).le.trans (Nat.mul_le_mul_right _ heA))
    have hNK : (e*A)*K≤H := Nat.mul_div_le H (e*A)
    have hcut : H≤e*A*(K+1) := (Nat.lt_mul_div_succ H (Nat.mul_pos he hA)).le
    have hN : e*(A-1)+1≤e*A := by have h := Nat.mul_sub e A 1; simp only [Nat.mul_one] at h; have := Nat.mul_le_mul_left e hA; omega
    have heJ : e≤J := (hep.trans hPv).trans ((Nat.le_self_pow (by decide : 60≠0) v).trans hJ)
    have hj' : quotientWidth M J e≤2*J := (by simpa using Nat.mul_le_mul_right (quotientWidth M J e) he : quotientWidth M J e≤e*quotientWidth M J e).trans ((quotient_width_bounds M J e he).2.trans (by omega))
    have hh := hbox e (e*(A-1)+1) (ceilStart M e) (quotientWidth M J e) J K U q S (dilateOuter e a) w θ c he (hep.trans hPv) hN hK hNK hcut hj' hJ hU hS ho hq hqH hc hη
      (diluted_norm A A e he hA a ha) hw (diluted_products A A M J e H U he hA hx)
    have heq : (v:ℝ)*(E e-2*Q e)=(v:ℝ)*(E e-2*((e*(A-1)+1:ℕ):ℝ)*chenCoherentLargeReducedMass (e*A) (e*(A-1)+1) H K (ceilStart M e) (quotientWidth M J e) (v^77+1) S w θ) := by dsimp only [Q,K]; ring
    rw [heq]; apply hh.trans
    calc _ = 1500*(e:ℝ)^2*D^7*R := by dsimp only [D,R]; ring
         _ ≤ _ := by have h₀ : 0≤R := by dsimp only [R]; positivity
                     gcongr
  have hh := typeII_energy_dilation P A A H M J U S a w θ hM hA
  change _≤(P:ℝ)*∑e∈Ioc 0 P,E e at hh
  have hsum := sum_le_sum hrow
  rw [←mul_sum,sum_sub_distrib,←mul_sum,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul] at hsum
  change (v:ℝ)*(_-2*P*∑e∈Ioc 0 P,Q e)≤_
  calc _ ≤ (v:ℝ)*((P:ℝ)*(∑e∈Ioc 0 P,E e)-2*P*∑e∈Ioc 0 P,Q e) := mul_le_mul_of_nonneg_left (sub_le_sub_right hh _) (Nat.cast_nonneg _)
       _ = (P:ℝ)*(v*((∑e∈Ioc 0 P,E e)-2*∑e∈Ioc 0 P,Q e)) := by ring
       _ ≤ (P:ℝ)*(P*(1500*(P:ℝ)^2*D^7*R)) := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
       _ = _ := by dsimp only [D,R]; ring

#print axioms lag_typeII_coherent_remainder

/-- Full original sieve level on the balanced box. The sole centered contribution on the right
comes from pairs whose two coprime quotients have product greater than v^77. -/
theorem chen_vaughan_actual_full_level_coherent_pairs : ∀ᶠ v : ℕ in atTop,∀ x : ℕ,v≤x → x≤2*v^96 →
    let w := rosserChenCoeff (Taske724d7d203de1af512de02c5_z x-1) (Taske724d7d203de1af512de02c5_root x+1) (roughLevel x) (chenActualQ x) (mediumLevel x)
    ∀ P V M J U q : ℕ,∀ S : Finset ℕ,∀ θ : ℝ,∀ c : ℤ,
    P^6≤v → 2≤M → v^60≤J → U+2≤v^100 → v^4≤q → q*v^4≤v^48 → IsCoprime c (q:ℤ) → |θ-(c:ℝ)/q|≤1/(q:ℝ)^2 →
    S⊆Icc 1 (roughLevel x) → (∀m∈range (v^36),∀i∈Ico M (M+J),v^48≤(v^36+m)*i ∧ (v^36+m)*i≤U) →
    (chenSievedBoxEnergy (v^36) (v^36) (v^48) M J U S (fun m=>(Vaughan.longPart V ArithmeticFunction.vonMangoldt m:ℂ))
      (fun i=>(Vaughan.typeIICoefficient P i:ℂ)) (fun s=>(w s:ℂ)) θ-
      2*P*((v:ℝ)^(1/256:ℝ))^2*chenVaughanCoherentLargeReducedMass v P M J (S.filter (fun s=>w s≠0)) (fun s=>(w s:ℂ)) θ)*(v:ℝ)^(229/768:ℝ)≤
      1500*(v:ℝ)^36*J*((v:ℝ)^48)^2 := by
  classical
  obtain ⟨n,hn⟩:=eventually_atTop.1 actual_rosser_data
  filter_upwards [lag_typeII_coherent_remainder,chen_actual_levels_all_inputs,reciprocal_height,eventually_ge_atTop n,eventually_ge_atTop (1000:ℕ)] with v hbox hlevels ht hvn hv
  intro x hxlo hxhi w P V M J U q S θ c hP hM hJscale hU hq hqH hc hη hS hx
  let A:=v^36
  let B:=v^36
  have h₀ : 0<v := by omega
  have hJ : 0<J := (pow_pos h₀ 60).trans_le hJscale
  let Z := Taske724d7d203de1af512de02c5_z x
  let y := Taske724d7d203de1af512de02c5_root x+1
  have hdata := hn x (hvn.trans hxlo)
  have hz : 3≤Z := (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_z_bounds (hv.trans hxlo)).1
  have hband := actual_band x (by omega : 0<Z)
  have hprod : chenOddProduct (Z-1)=roughProduct x := by dsimp only [Z,roughProduct,chenOddProduct]; rw [Nat.sub_add_cancel (show 1≤_ by omega)]
  have hQ (s : ℕ) (hs : s∈chenBandPrimes (Z-1) y) : chenActualQ x s∣chenOddProduct (Z-1) := hprod.symm ▸ (hdata.2.2 s (hband ▸ hs)).1
  let F := S.filter (fun s=>w s≠0)
  have ho (s : ℕ) (hs : s∈F) : Nat.Coprime 2 s := by
    by_contra h; exact (mem_filter.mp hs).2 (rosser_even_vanish _ _ _ s (by omega : 2≤Z-1) _ _ hQ h)
  have hs (s : ℕ) (hg : s∈F) := mem_Icc.mp (hS (mem_filter.mp hg).1)
  have hw (s : ℕ) (hg : s∈F) : ‖(w s:ℂ)‖≤1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]; exact rosser_coeff_height s _ _ _ (hs s hg).1 _ _ hQ
  let L := (v:ℝ)^(1/256:ℝ)
  let a (m : ℕ) : ℂ := (Vaughan.longPart V ArithmeticFunction.vonMangoldt m:ℂ)/(L:ℂ)
  let b (i : ℕ) : ℂ := Vaughan.typeIICoefficient P i
  have hL : 0<L := Real.rpow_pos_of_pos (by exact_mod_cast h₀) _
  have ha (m : ℕ) (hm : m∈range B) : ‖a (A+m)‖≤1 := by
    dsimp only [a]; rw [norm_div,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL,div_le_one hL]
    apply (Vaughan.abs_longPart_le V ArithmeticFunction.vonMangoldt _).trans
    rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]; apply ArithmeticFunction.vonMangoldt_le_log.trans
    apply (ht _ _).2
    have hh := (hx m hm M (mem_Ico.mpr ⟨le_rfl,by omega⟩)).2
    change (A+m)*M≤U at hh
    exact (Nat.le_mul_of_pos_right (A+m) (by omega : 0<M)).trans (hh.trans (by omega))
  have hD : roughLevel x≤v^48 := by exact_mod_cast (hlevels x hxhi).2.1
  have he := hbox P M J U q F a (fun s=>(w s:ℂ)) θ c hP hM hJscale hU (fun s hg=>mem_Icc.mpr ⟨(hs s hg).1,(hs s hg).2.trans hD⟩) ho hq hqH hc hη ha hw hx
  have hscale := sieve_box_scale_outer A B (v^48) M J U F a b (fun s=>(w s:ℂ)) θ (L:ℂ)
  have hlc : (L:ℂ)≠0 := by exact_mod_cast hL.ne'
  have hrow (m : ℕ) : (L:ℂ)*a m=(Vaughan.longPart V ArithmeticFunction.vonMangoldt m:ℂ) := by dsimp only [a]; field_simp
  simp only [hrow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL] at hscale
  have heq (m i : ℕ) : dispersionFactor θ b (fun s=>(w s:ℂ)) S m i=dispersionFactor θ b (fun s=>(w s:ℂ)) F m i := by
    dsimp only [dispersionFactor]; congr 1; symm
    apply sum_subset (filter_subset ..); intro s hs hh
    have hh' : w s=0 := by by_contra h; exact hh (mem_filter.mpr ⟨hs,h⟩)
    simp [hh']
  have hfull : chenSievedBoxEnergy A B (v^48) M J U S (fun m=>(Vaughan.longPart V ArithmeticFunction.vonMangoldt m:ℂ)) b (fun s=>(w s:ℂ)) θ =
    chenSievedBoxEnergy A B (v^48) M J U F (fun m=>(Vaughan.longPart V ArithmeticFunction.vonMangoldt m:ℂ)) b (fun s=>(w s:ℂ)) θ := by simp only [chenSievedBoxEnergy,heq]
  let E:=chenSievedBoxEnergy A B (v^48) M J U F a b (fun s=>(w s:ℂ)) θ
  let Q:=chenVaughanCoherentLargeReducedMass v P M J F (fun s=>(w s:ℂ)) θ
  let R:=1500*(v:ℝ)^36*J*((v:ℝ)^48)^2
  have hvR : (0:ℝ)<v := by exact_mod_cast h₀
  have hP' : (P:ℝ)≤(v:ℝ)^(1/6:ℝ) := calc
    _ = ((P:ℝ)^6)^(1/6:ℝ) := by rw [←Real.rpow_natCast (P:ℝ) 6,←Real.rpow_mul (Nat.cast_nonneg P)]; norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hP) (by norm_num)
  have hP4 : (P:ℝ)^4≤(v:ℝ)^(2/3:ℝ) := (pow_le_pow_left₀ (Nat.cast_nonneg _) hP' 4).trans_eq (by rw [←Real.rpow_mul_natCast hvR.le]; norm_num)
  have hL9 : L^9=(v:ℝ)^(9/256:ℝ) := by dsimp only [L]; rw [←Real.rpow_mul_natCast hvR.le]; norm_num
  have hh : (v:ℝ)*(E-2*P*Q)≤(P:ℝ)^4*L^7*R := he.trans_eq (by dsimp only [L,R]; ring)
  have hpow : (v:ℝ)^(229/768:ℝ)*((v:ℝ)^(2/3:ℝ)*L^9)=v := by rw [hL9,←Real.rpow_add hvR,←Real.rpow_add hvR]; norm_num
  change (chenSievedBoxEnergy _ _ _ _ _ _ _ _ b _ _-2*P*L^2*Q)*(v:ℝ)^(229/768:ℝ)≤R
  rw [hfull,hscale]
  apply le_of_mul_le_mul_right (a:=(v:ℝ)^(2/3:ℝ)*L^9) _ (by positivity)
  rw [mul_assoc,hpow]
  change (L^2*E-2*P*L^2*Q)*(v:ℝ)≤_
  calc _ = L^2*(v*((E-2*P*Q))) := by ring
       _ ≤ L^2*((P:ℝ)^4*L^7*R) := mul_le_mul_of_nonneg_left hh (sq_nonneg _)
       _ = R*((P:ℝ)^4*L^9) := by ring
       _ ≤ _ := by have hR : 0≤R := by dsimp only [R]; positivity
                   gcongr

#print axioms chen_vaughan_actual_full_level_coherent_pairs

open private model_residue_error from Conjectures.Goldbach.ChenShortTargetWindow

/-- Coarse progression above the finer condition n = a*k*i+2. Its exactly averaged
residue indicator detects the additive characters factoring through modulus a. -/
noncomputable def chenCoarseHitCount (s t a k d M J : ℕ) : ℕ :=
  ((Ioc (k*M-1) (k*M-1+k*J)).filter (fun i=>s∣a*i+2 ∧ t∣a*(i+k*d)+2)).card

private theorem lag_coarse_discrepancy (s t a k d M J : ℕ) (hs:0<s) (ht:0<t)
    (hso:Nat.Coprime 2 s) (hto:Nat.Coprime 2 t) (hd:s.gcd t∣d) (ha:a.Coprime (s.lcm t)) :
    |(chenCoarseHitCount s t a k d M J:ℝ)-((k*J:ℕ):ℝ)/(s.lcm t:ℕ)|≤1 := by
  let L:=s.lcm t
  have hL₀ : 0<L := Nat.lcm_pos hs ht
  letI : NeZero L:=⟨hL₀.ne'⟩
  obtain ⟨b,hb,_,hcrt⟩:=reciprocal_crt_fixed_shift s t (k*d) hs ht hso hto (hd.trans (dvd_mul_left ..))
  let v : ZMod L:=(a:ZMod L)⁻¹*((L-2:ℕ):ZMod L)-(b:ZMod L)
  have hau : IsUnit (a:ZMod L) := (ZMod.isUnit_iff_coprime ..).mpr ha
  have htest (i : ℕ) : (s∣a*i+2 ∧ t∣a*(i+k*d)+2) ↔ Nat.ModEq L i v.val := by
    rw [hcrt a i]
    change Nat.ModEq L (a*(i+b)) (L-2) ↔ _
    rw [←ZMod.natCast_eq_natCast_iff,←ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val,Nat.cast_mul,Nat.cast_add]
    constructor
    · intro h
      apply eq_sub_iff_add_eq.mpr
      calc (i:ZMod L)+b = ((a:ZMod L)⁻¹*a)*(i+b) := by rw [ZMod.inv_mul_of_unit _ hau,one_mul]
           _ = _ := by rw [mul_assoc,h]
    · intro h
      have h₁ := eq_sub_iff_add_eq.mp (show (i:ZMod L)=(a:ZMod L)⁻¹*((L-2:ℕ):ZMod L)-b from h)
      rw [h₁,←mul_assoc,ZMod.mul_inv_of_unit _ hau,one_mul]
  simpa only [chenCoarseHitCount,htest] using model_residue_error (k*M-1) (k*J) L v.val hL₀

noncomputable def chenProjectedRow (s t a k d M J H : ℕ) (θ : ℝ) : ℂ :=
  if s.gcd t∣d ∧ (a*k).Coprime (s.lcm t) then
    (((H-a*k*d:ℕ):ℂ)*RealPhase.phase θ^((a*k)*d))*
       (((chenCoarseHitCount s t a k d M J:ℕ):ℂ)-((k*J:ℕ):ℂ)/(s.lcm t:ℕ))/(k:ℂ)
    else 0

theorem chen_projected_row_bound (s t a k d M J H : ℕ) (θ : ℝ) (hs:0<s) (ht:0<t)
    (hso:Nat.Coprime 2 s) (hto:Nat.Coprime 2 t) (hk:0<k) :
    ‖chenProjectedRow s t a k d M J H θ‖≤(H:ℝ)/k := by
  unfold chenProjectedRow; split_ifs with h
  · have h₁:=lag_coarse_discrepancy s t a k d M J hs ht hso hto h.1 (h.2.coprime_dvd_left (dvd_mul_right a k))
    have h₂ : ‖((chenCoarseHitCount s t a k d M J:ℕ):ℂ)-((k*J:ℕ):ℂ)/(s.lcm t:ℕ)‖≤1 := by
      have h₃ := h₁
      rw [←Real.norm_eq_abs,←Complex.norm_real] at h₃
      simpa only [Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_one] using h₃
    rw [norm_div,norm_mul,norm_mul,norm_pow,RealPhase.norm_phase,one_pow,mul_one,Complex.norm_natCast,Complex.norm_natCast]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    simpa only [mul_one] using mul_le_mul (by exact_mod_cast Nat.sub_le H (a*k*d) : ((H-a*k*d:ℕ):ℝ)≤H) h₂ (norm_nonneg _) (Nat.cast_nonneg _)
  · rw [norm_zero]; positivity

/-- Absolute sum of all the coarse-progression modes that survive the e-th Vaughan
dilation. The outer (undilated) variable remains in its true box. -/
noncomputable def chenProjectedGram (A B H K M J e : ℕ) (S : Finset ℕ) (w : ℕ→ℂ) (θ : ℝ) : ℂ :=
  ∑d∈Ioc 0 K,∑s∈S,∑t∈S,((starRingEnd ℂ) (w s)*w t)*∑i∈range B,chenProjectedRow s t e (A+i) d M (J-d) H θ

theorem chen_projected_sparse_gram (A H K M J e : ℕ) (hA:0<A) (S : Finset ℕ) (w : ℕ→ℂ) (θ : ℝ)
    (hs:∀s∈S,0<s) (ho:∀s∈S,Nat.Coprime 2 s) (hw:∀s∈S,‖w s‖≤1) :
    ‖chenProjectedGram A A H K M J e S w θ‖≤(K:ℝ)*H*(S.card:ℝ)^2 := by
  classical
  have hmain (s t d : ℕ) (h₁:s∈S) (h₂:t∈S) :
      ‖((starRingEnd ℂ) (w s)*w t)*∑i∈range A,chenProjectedRow s t e (A+i) d M (J-d) H θ‖≤H := by
    rw [norm_mul,norm_mul,Complex.norm_conj]
    apply (mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (hw _ h₁) (norm_nonneg _) (hw _ h₂))).trans
    apply (norm_sum_le ..).trans
    apply (sum_le_sum (s:=range A) (fun i _=> (chen_projected_row_bound _ _ _ _ _ _ _ _ θ (hs _ h₁) (hs _ h₂) (ho _ h₁) (ho _ h₂) (by omega : 0<A+i)).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg H) (by exact_mod_cast hA : (0:ℝ)<A) (by exact_mod_cast Nat.le_add_right A i : (A:ℝ)≤((A+i:ℕ):ℝ))))).trans
    rw [sum_const,card_range,nsmul_eq_mul]; exact le_of_eq (by field_simp [(by exact_mod_cast hA.ne' : (A:ℝ)≠0)])
  unfold chenProjectedGram
  apply (norm_sum_le ..).trans
  calc _ ≤ ∑d∈Ioc 0 K,∑s∈S,∑t∈S,(H:ℝ) := by
          apply sum_le_sum; intro d hd; apply (norm_sum_le ..).trans; apply sum_le_sum; intro s h₁; apply (norm_sum_le ..).trans; exact sum_le_sum (fun t h₂=>hmain s t d h₁ h₂)
       _ = _ := by
          simp only [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]; ring

#print axioms chen_projected_sparse_gram

noncomputable def chenProjectedVaughanCost (v P M J : ℕ) (S : Finset ℕ) (w : ℕ→ℂ) (θ : ℝ) : ℝ :=
  2*(v:ℝ)^36*P*((v:ℝ)^(1/256:ℝ))^2*∑e∈Ioc 0 P,
      ‖chenProjectedGram (v^36) (v^36) (v^48) (v^48/(e*v^36)) (ceilStart M e) (quotientWidth M J e) e S w θ‖

set_option maxHeartbeats 350000 in
private theorem lag_projected_vaughan_total : ∀ᶠ v : ℕ in atTop,∀ P M J : ℕ,∀S : Finset ℕ,∀w : ℕ→ℂ,∀θ : ℝ,
    P^6≤v → v^60≤J → (S.card:ℝ)≤2*(v:ℝ)^(5988/125:ℝ) →
    (∀s∈S,0<s) → (∀s∈S,Nat.Coprime 2 s) → (∀s∈S,‖w s‖≤1) →
    chenProjectedVaughanCost v P M J S w θ*(v:ℝ)^(1/100:ℝ)≤16*(v:ℝ)^36*J*((v:ℝ)^48)^2 := by
  filter_upwards [reciprocal_height,eventually_ge_atTop (2:ℕ)] with v ht hv
  intro P M J S w θ hP hJ hS hs ho hw
  let D:=(v:ℝ)^(1/256:ℝ)
  let A:=v^36
  let H:=v^48
  let K (e : ℕ) := H/(e*A)
  have hv₁:1≤v := by omega
  have hv₀:0<v := by omega
  have hvR:(1:ℝ)≤v := by exact_mod_cast hv₁
  have hvR₀:(0:ℝ)<v := zero_lt_one.trans_le hvR
  have hD : 1≤D := Real.one_le_rpow hvR (by norm_num)
  have hA : 0<A := pow_pos hv₀ _
  have hH : (H:ℝ)=(v:ℝ)^48 := by simp only [H,Nat.cast_pow]
  have hPv : P≤v := (Nat.le_self_pow (by decide : 6≠0) P).trans hP
  have hP' : (P:ℝ)≤(v:ℝ)^(1/6:ℝ) := calc
    _ = ((P:ℝ)^6)^(1/6:ℝ) := by rw [←Real.rpow_natCast (P:ℝ) 6,←Real.rpow_mul (Nat.cast_nonneg P)]; norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hP) (by norm_num)
  let f (e : ℕ) := ‖chenProjectedGram A A H (K e) (ceilStart M e) (quotientWidth M J e) e S w θ‖
  have hrow (e : ℕ) (he:e∈Ioc 0 P) : f e≤(e:ℝ)⁻¹*((v:ℝ)^12*H*(S.card:ℝ)^2) := by
    have he₀ := (mem_Ioc.mp he).1
    have hk : e*K e≤v^12 := Nat.le_of_mul_le_mul_left (show A*(e*K e)≤A*v^12 by
      calc A*(e*K e)=(e*A)*K e := by ring
           _ ≤ H := Nat.mul_div_le .. 
           _ = A*v^12 := by dsimp only [H,A]; ring) hA
    have hkr := (by exact_mod_cast hk : (e:ℝ)*K e≤(v:ℝ)^12)
    apply (chen_projected_sparse_gram A H (K e) (ceilStart M e) (quotientWidth M J e) e hA S w θ hs ho hw).trans
    rw [inv_mul_eq_div]; apply (le_div_iff₀ (by exact_mod_cast he₀ : (0:ℝ)<e)).mpr
    calc _ = ((e:ℝ)*K e)*H*(S.card:ℝ)^2 := by ring
         _ ≤ _ := by gcongr
  have hL : (∑e∈Ioc 0 P,(e:ℝ)⁻¹)≤2*D := by
    have := (harmonic_le_one_add_log P).trans (by linarith only [(ht P (hPv.trans (Nat.le_self_pow (by decide : 100≠0) v))).2,hD] : 1+Real.log (P:ℝ)≤2*D)
    have heq : Ioc 0 P=Icc 1 P := by ext e; simp only [mem_Ioc,mem_Icc]; omega
    rw [heq]; simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using this
  have hsum:=sum_le_sum hrow
  rw [←sum_mul] at hsum
  have hsχ := hsum.trans (mul_le_mul_of_nonneg_right hL (by positivity))
  have hpow : (v:ℝ)^(1/6:ℝ)*D^3*((v:ℝ)^(5988/125:ℝ))^2*(v:ℝ)^(1/100:ℝ)≤(v:ℝ)^96 := calc
    _ = (v:ℝ)^((1/6:ℝ)+(1/256)*3+(5988/125)*2+1/100) := by
      dsimp only [D]; rw [←Real.rpow_mul_natCast hvR₀.le,←Real.rpow_mul_natCast hvR₀.le]; push_cast; rw [←Real.rpow_add hvR₀,←Real.rpow_add hvR₀,←Real.rpow_add hvR₀]
    _ ≤ (v:ℝ)^(96:ℝ) := Real.rpow_le_rpow_of_exponent_le hvR (by norm_num)
    _ = _ := by norm_num
  have hδ₀ : 0≤D := zero_le_one.trans hD
  change (2*(v:ℝ)^36*P*D^2*∑e∈Ioc 0 P,f e)*(v:ℝ)^(1/100:ℝ)≤_
  calc _ ≤ 2*(v:ℝ)^36*((v:ℝ)^(1/6:ℝ))*D^2*(2*D*((v:ℝ)^12*H*(2*(v:ℝ)^(5988/125:ℝ))^2))*(v:ℝ)^(1/100:ℝ) := by
          have hh := hsχ.trans (show 2*D*((v:ℝ)^12*H*(S.card:ℝ)^2)≤2*D*((v:ℝ)^12*H*(2*(v:ℝ)^(5988/125:ℝ))^2) by gcongr)
          gcongr
       _ = 16*((v:ℝ)^(1/6:ℝ)*D^3*((v:ℝ)^(5988/125:ℝ))^2*(v:ℝ)^(1/100:ℝ))*((v:ℝ)^48)^2 := by rw [hH]; ring
       _ ≤ 16*(v:ℝ)^96*((v:ℝ)^48)^2 := by gcongr
       _ = 16*(v:ℝ)^36*(v:ℝ)^60*((v:ℝ)^48)^2 := by ring
       _ ≤ _ := by gcongr; exact_mod_cast hJ

#print axioms lag_projected_vaughan_total

private def lagShiftHit (s t a k d M l : ℕ) : ℂ :=
  if s∣a*(k*M+l)+2 ∧ t∣a*(k*M+l+k*d)+2 then 1 else 0

private theorem lag_coarse_hit_sum (s t a k d M J : ℕ) (hk : 0<k) (hM : 0<M) :
    (chenCoarseHitCount s t a k d M J:ℂ)=∑l∈range (k*J),lagShiftHit s t a k d M l := by
  classical
  let T:=Ioc (k*M-1) (k*M-1+k*J)
  let f (i : ℕ) : ℂ:=if s∣a*i+2 ∧ t∣a*(i+k*d)+2 then 1 else 0
  have hkM:=Nat.mul_pos hk hM
  have hh : (chenCoarseHitCount s t a k d M J:ℂ)=∑i∈T,f i := by
    simp only [chenCoarseHitCount,T,f,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [hh]; symm
  apply sum_bij (fun l _=>k*M+l)
  · intro l hl; change _∈Ioc _ _; apply mem_Ioc.mpr; have h:=mem_range.mp hl; omega
  · intro i _ j _ h; omega
  · intro i hi; obtain ⟨hi₁,hi₂⟩:=mem_Ioc.mp hi; exact ⟨i-k*M,mem_range.mpr (by omega),by omega⟩
  · intro i _; rfl

private theorem lag_grid_pick (k J : ℕ) (hk : 0<k) (f : ℕ→ℂ) :
    (∑l∈range (k*J),(if k∣l then (1:ℂ) else 0)*f l)=∑j∈range J,f (k*j) := by
  classical
  simp only [ite_mul,one_mul,zero_mul,←sum_filter]
  symm; apply sum_bij (fun j _=>k*j)
  · intro j hj; exact mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hj) hk),dvd_mul_right ..⟩
  · intro i _ j _ h; exact Nat.eq_of_mul_eq_mul_left hk h
  · intro l hl; obtain ⟨hl,⟨j,rfl⟩⟩:=mem_filter.mp hl
    exact ⟨j,mem_range.mpr (Nat.lt_of_mul_lt_mul_left (mem_range.mp hl)),rfl⟩
  · intro _ _; rfl

/-- Original centered row equals its coarser projection plus a sum with the
mean-zero residue weight of modulus k, for every compatible pair and multiplier. -/
theorem chen_centered_row_project_complement (s t a k d M J H : ℕ) (θ : ℝ) (hk : 0<k) (hM : 0<M)
    (hd:s.gcd t∣d) (hc:(a*k).Coprime (s.lcm t)) :
    chenDispersionCenteredRow s t d M J H ((d:ℝ)*θ) (fun _=>1) (a*k) =
    chenProjectedRow s t a k d M J H θ+
    (((H-a*k*d:ℕ):ℂ)*RealPhase.phase θ^((a*k)*d))*
     ∑l∈range (k*J),((if k∣l then (1:ℂ) else 0)-(k:ℂ)⁻¹)*
       (if s∣a*(k*M+l)+2 ∧ t∣a*(k*M+l+k*d)+2 then (1:ℂ) else 0) := by
  classical
  let f:=lagShiftHit s t a k d M
  let C : ℂ:=∑l∈range (k*J),f l
  let P:=RealPhase.phase θ^((a*k)*d)
  let W : ℂ:=((H-a*k*d:ℕ):ℂ)
  let L:=s.lcm t
  have hP : RealPhase.phase ((d:ℝ)*θ)^(a*k)=P := by
    dsimp only [P]; rw [RealPhase.phase_nat_mul,←pow_mul,Nat.mul_comm]
  have hhit (j : ℕ) : (if s∣(a*k)*(M+j)+2 ∧ t∣(a*k)*(M+j+d)+2 then (1:ℂ) else 0)=f (k*j) := by
    dsimp only [f,lagShiftHit]; rw [show a*(k*M+k*j)=a*k*(M+j) by ring,show a*(k*M+k*j+k*d)=a*k*(M+j+d) by ring]
  have hleft : chenDispersionCenteredRow s t d M J H ((d:ℝ)*θ) (fun _=>1) (a*k)
       =W*P*((∑j∈range J,f (k*j))-(J:ℂ)*(L:ℂ)⁻¹) := by
    unfold chenDispersionCenteredRow
    rw [if_pos hc]
    simp only [one_mul,mul_one,hhit,hP,←mul_sum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    dsimp only [L,W]; ring
  have hco : (chenCoarseHitCount s t a k d M J:ℂ)=C := lag_coarse_hit_sum s t a k d M J hk hM
  have hproj : chenProjectedRow s t a k d M J H θ=W*P*(C-((k*J:ℕ):ℂ)/(L:ℂ))/(k:ℂ) := by
    unfold chenProjectedRow
    rw [if_pos ⟨hd,hc⟩,hco]
  have hzero : (k:ℂ)≠0 := by exact_mod_cast hk.ne'
  have hosc : (∑l∈range (k*J),((if k∣l then (1:ℂ) else 0)-(k:ℂ)⁻¹)*f l) =
       (∑j∈range J,f (k*j))-(k:ℂ)⁻¹*C := by
    simp only [sub_mul,sum_sub_distrib,lag_grid_pick k J hk,←mul_sum,C]
  change _=chenProjectedRow _ _ _ _ _ _ _ _ θ+W*P*(∑l∈range (k*J),((if k∣l then (1:ℂ) else 0)-(k:ℂ)⁻¹)*f l)
  rw [hleft,hproj,hosc,Nat.cast_mul]
  simp only [div_eq_mul_inv]; field_simp [hzero] <;> ring

#print axioms chen_centered_row_project_complement

theorem chen_actual_projected_full_sieve : ∀ᶠ v : ℕ in atTop,∀x : ℕ,v≤x → x≤2*v^96 →
    let w := rosserChenCoeff (Taske724d7d203de1af512de02c5_z x-1) (Taske724d7d203de1af512de02c5_root x+1) (roughLevel x) (chenActualQ x) (mediumLevel x)
    ∀ P M J : ℕ,∀S : Finset ℕ,∀θ : ℝ,P^6≤v → v^60≤J → S⊆Icc 1 (roughLevel x) →
    chenProjectedVaughanCost v P M J (S.filter fun s=>w s≠0) (fun s=>(w s:ℂ)) θ*(v:ℝ)^(1/100:ℝ)≤
      16*(v:ℝ)^36*J*((v:ℝ)^48)^2 := by
  classical
  obtain ⟨n,hn⟩:=eventually_atTop.1 actual_rosser_data
  filter_upwards [lag_projected_vaughan_total,chen_actual_levels_all_inputs,eventually_ge_atTop n,eventually_ge_atTop (1000:ℕ)] with v htot hlevels hvn hv
  intro x hxlo hxhi w P M J S θ hP hJ hS
  let Z := Taske724d7d203de1af512de02c5_z x
  let y := Taske724d7d203de1af512de02c5_root x+1
  have hdata := hn x (hvn.trans hxlo)
  have hz : 3≤Z := (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_z_bounds (hv.trans hxlo)).1
  have hband := actual_band x (by omega : 0<Z)
  have hprod : chenOddProduct (Z-1)=roughProduct x := by dsimp only [Z,roughProduct,chenOddProduct]; rw [Nat.sub_add_cancel (show 1≤_ by omega)]
  have hQ (s : ℕ) (hs : s∈chenBandPrimes (Z-1) y) : chenActualQ x s∣chenOddProduct (Z-1) := hprod.symm ▸ (hdata.2.2 s (hband ▸ hs)).1
  let F := S.filter (fun s=>w s≠0)
  have ho (s : ℕ) (hs : s∈F) : Nat.Coprime 2 s := by
    by_contra h; exact (mem_filter.mp hs).2 (rosser_even_vanish _ _ _ s (by omega : 2≤Z-1) _ _ hQ h)
  have hs (s : ℕ) (hg : s∈F) := mem_Icc.mp (hS (mem_filter.mp hg).1)
  have hw (s : ℕ) (hg : s∈F) : ‖(w s:ℂ)‖≤1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]; exact rosser_coeff_height s _ _ _ (hs s hg).1 _ _ hQ

  have hcard : F.card≤roughLevel x := by
    have h:=card_le_card ((show F⊆S from filter_subset ..).trans hS)
    simpa only [Nat.card_Icc,Nat.add_sub_cancel] using h
  exact htot P M J F (fun s=>(w s:ℂ)) θ hP hJ ((by exact_mod_cast hcard : (F.card:ℝ)≤(roughLevel x:ℝ)).trans (hlevels _ hxhi).1) (fun s hs'=> (hs _ hs').1) ho hw

#print axioms chen_actual_projected_full_sieve

end
end Conjectures.Goldbach.ChenWindow
