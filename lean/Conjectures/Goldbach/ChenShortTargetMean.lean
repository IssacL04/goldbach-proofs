import Conjectures.Goldbach.ShortProgressionsMeanTheta

namespace Conjectures.Goldbach.ChenWindow
noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators Interval Classical
-- Integer lengths make the weighted prime sum constant between consecutive starts.
private theorem chen_short_error_cell (q H m : ℕ) (y : ℝ) (hy : (m:ℝ)≤y) (hy' : y<(m:ℝ)+1) :
    ShortAP.err q (H:ℝ) y=ShortAP.err q H (m:ℝ) := by
  classical
  have h0 : 0≤y := (Nat.cast_nonneg m).trans hy
  have hf := (Nat.floor_eq_iff h0).mpr ⟨hy,hy'⟩
  by_cases hq : q=0
  · simp [ShortAP.err,hq]
  · letI : NeZero q := ⟨hq⟩
    have ht (r : ZMod q) : ShortAP.theta q r y H=ShortAP.theta q r m H := by
      simp only [ShortAP.theta,Nat.floor_add_natCast h0,Nat.floor_add_natCast (Nat.cast_nonneg m),Nat.floor_natCast,hf]
    simp only [ShortAP.err,dif_neg hq,ht]

private theorem chen_integral_short_error (N H Q : ℕ) :
    (∫y in (N:ℝ)..(2*(N:ℝ)),∑q∈Icc 1 Q,ShortAP.err q H y)=
      ∑m∈Ico N (2*N),∑q∈Icc 1 Q,ShortAP.err q H m := by
  classical
  let f (y : ℝ) := ∑q∈Icc 1 Q,ShortAP.err q H y
  have hmono (m : ℕ) : (m:ℝ)≤((m+1:ℕ):ℝ) := by exact_mod_cast Nat.le_succ m
  have heq (m : ℕ) : (Set.uIoo (m:ℝ) ((m+1:ℕ):ℝ)).EqOn f (fun _=>f m) := by
    rw [Set.uIoo_of_le (hmono m)]
    intro y hy
    apply sum_congr rfl;intro q _
    exact chen_short_error_cell q H m y hy.1.le (by simpa only [Nat.cast_add,Nat.cast_one] using hy.2)
  have hint (m : ℕ) : IntervalIntegrable f volume (m:ℝ) ((m+1:ℕ):ℝ) :=
    (intervalIntegrable_congr_uIoo (heq m)).mpr intervalIntegrable_const
  have hcell (m : ℕ) : (∫y in (m:ℝ)..((m+1:ℕ):ℝ),f y)=f m := by
    rw [intervalIntegral.integral_congr_uIoo (heq m),intervalIntegral.integral_const]
    simp
  have hsum := intervalIntegral.sum_integral_adjacent_intervals_Ico (f:=f) (μ:=volume) (a:=fun n : ℕ=>(n:ℝ))
    (show N≤2*N by omega) (fun m _=>hint m)
  simp_rw [hcell] at hsum
  simpa only [f,Nat.cast_mul,Nat.cast_ofNat] using hsum.symm

private theorem chen_short_err_nonneg (q : ℕ) (H y : ℝ) : 0≤ShortAP.err q H y := by
  classical
  by_cases hq : q=0
  · simp [ShortAP.err,hq]
  · letI : NeZero q := ⟨hq⟩
    have h : (if IsUnit (1:ZMod q) then |ShortAP.theta q 1 y H-H/q.totient| else 0)≤ShortAP.err q H y := by
      simp only [ShortAP.err,dif_neg hq]
      exact le_sup' (fun r : ZMod q=>if IsUnit r then |ShortAP.theta q r y H-H/q.totient| else 0) (mem_univ 1)
    simp only [isUnit_one,if_true] at h
    exact (abs_nonneg _).trans h

/-- Uniformly in the target and any selection of first summands, including genuine Chen primes. -/
theorem chen_reflected_short_prime_mean_of_integral (N H Q A : ℕ) (P : Finset ℕ)
    (hP : ∀p∈P,p≤A ∧ A-p∈Ico N (2*N)) :
    (∑p∈P,∑q∈Icc 1 Q,ShortAP.err q H (A-p:ℕ))≤
      ∫y in (N:ℝ)..(2*(N:ℝ)),∑q∈Icc 1 Q,ShortAP.err q H y := by
  classical
  let s (p : ℕ) := A-p
  have hs : Set.InjOn s P := by intro p hp r hr he;have := (hP p hp).1;have := (hP r hr).1;dsimp only [s] at he;omega
  rw [chen_integral_short_error]
  change (∑p∈P,(fun m : ℕ=>∑q∈Icc 1 Q,ShortAP.err q H m) (s p))≤_
  rw [←sum_image (f:=fun m : ℕ=>∑q∈Icc 1 Q,ShortAP.err q H m) hs]
  apply sum_le_sum_of_subset_of_nonneg
  · intro m hm;obtain ⟨p,hp,rfl⟩ := mem_image.mp hm;exact (hP p hp).2
  · intro m _ _;exact sum_nonneg (fun q _=>chen_short_err_nonneg q _ _)

def ChenShortPrimeIntegralBound : Prop :=
  ∃ C : ℝ,0<C ∧ ∃ T : ℕ,∀ x t : ℝ,(T:ℝ)≤x → 1≤x → 5/8≤t → t≤1 →
    ∀ Q : ℕ,1≤Q → (Q:ℝ)^2*x^((1-t)/3+1/16)≤x^t →
    (∫y in x..2*x,∑q∈Icc 1 Q,ShortAP.err q (x^t) y)≤C*x*x^t/(Real.log x)^18

theorem chen_short_prime_integral_bound : ChenShortPrimeIntegralBound :=
  Conjectures.Goldbach.ShortProgressionsMeanTheta

theorem chen_reflected_short_prime_mean_at_level (h : ChenShortPrimeIntegralBound) (θ ρ : ℝ)
    (hθ : 5/8≤θ) (hρ : 2*ρ+(1-θ)/3+1/16≤θ) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ N : ℕ in atTop,∀ H Q A : ℕ,∀ P : Finset ℕ,
      (N:ℝ)^(θ:ℝ)≤H → H≤N → 0<Q → (Q:ℝ)≤(N:ℝ)^(ρ:ℝ) →
      (∀p∈P,p≤A ∧ A-p∈Ico N (2*N)) →
      (∑p∈P,∑q∈Icc 1 Q,ShortAP.err q H (A-p:ℕ))≤C*(N:ℝ)*H/(Real.log N)^18 := by
  classical
  obtain ⟨C,hC,T,h⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (max T 2)] with N hN
  intro H Q A P hH hHN hQ hQN hP
  let x : ℝ := N
  let t := Real.log (H:ℝ)/Real.log x
  have hxx : 1<x := by dsimp only [x];exact_mod_cast (show 1<N by omega)
  have hx : 0<x := zero_lt_one.trans hxx
  have hlog : 0<Real.log x := Real.log_pos hxx
  have hh : (0:ℝ)<H := (Real.rpow_pos_of_pos hx _).trans_le hH
  have he : x^t=(H:ℝ) := by rw [Real.rpow_def_of_pos hx,show Real.log x*t=Real.log H by dsimp only [t];field_simp [hlog.ne'],Real.exp_log hh]
  have ht : θ≤t := (Real.rpow_le_rpow_left_iff hxx).mp (show x^(θ:ℝ)≤x^t by rw [he];exact hH)
  have ht' : t≤1 := (Real.rpow_le_rpow_left_iff hxx).mp (show x^t≤x^(1:ℝ) by rw [he,Real.rpow_one];dsimp only [x];exact_mod_cast hHN)
  have hp : (Q:ℝ)^2*x^((1-t)/3+1/16)≤x^t := by
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg Q (α:=ℝ)) hQN 2
    change (Q:ℝ)^2≤(x^(ρ:ℝ))^2 at hpow
    rw [←Real.rpow_mul_natCast hx.le] at hpow
    apply (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hx.le _)).trans
    rw [←Real.rpow_add hx];apply Real.rpow_le_rpow_of_exponent_le hxx.le
    push_cast;linarith only [ht,hρ]
  have hb := h x t (by dsimp only [x];exact_mod_cast (le_max_left T 2).trans hN) hxx.le (hθ.trans ht) ht' Q hQ hp
  rw [he] at hb
  exact (chen_reflected_short_prime_mean_of_integral N H Q A P hP).trans hb

theorem chen_reflected_short_prime_mean_of_upper_branch (h : ChenShortPrimeIntegralBound) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ N : ℕ in atTop,∀ H Q A : ℕ,∀ P : Finset ℕ,
      (N:ℝ)^(997/1000:ℝ)≤H → H≤N → 0<Q → (Q:ℝ)≤(N:ℝ)^(4667/10000:ℝ) →
      (∀p∈P,p≤A ∧ A-p∈Ico N (2*N)) →
      (∑p∈P,∑q∈Icc 1 Q,ShortAP.err q H (A-p:ℕ))≤C*(N:ℝ)*H/(Real.log N)^18 :=
  chen_reflected_short_prime_mean_at_level h (997/1000) (4667/10000) (by norm_num) (by norm_num)

theorem chen_true_reflected_prime_mean_at_five_eighths :
    ∃ C : ℝ,0<C ∧ ∀ᶠ N : ℕ in atTop,∀ H Q A : ℕ,∀ P : Finset ℕ,
      (N:ℝ)^(5/8:ℝ)≤H → H≤N → 0<Q → (Q:ℝ)≤(N:ℝ)^(7/32:ℝ) →
      (∀p∈P,p≤A ∧ A-p∈Ico N (2*N)) →
      (∑p∈P,∑q∈Icc 1 Q,ShortAP.err q H (A-p:ℕ))≤C*(N:ℝ)*H/(Real.log N)^18 :=
  chen_reflected_short_prime_mean_at_level chen_short_prime_integral_bound (5/8) (7/32) le_rfl (by norm_num)

private noncomputable def chenShortPrimeRow (q a X H : ℕ) : ℝ :=
  ∑k∈(Ioc X (X+H)).filter (fun k=>k≡a [MOD q]),if k.Prime then Real.log (k:ℝ) else 0

private theorem chen_short_prime_row_eq (q a X H : ℕ) [NeZero q] :
    chenShortPrimeRow q a X H=ShortAP.theta q (a:ZMod q) X H := by
  classical
  simp only [chenShortPrimeRow,ShortAP.theta,Nat.floor_natCast,Nat.floor_add_natCast (Nat.cast_nonneg X)]
  congr 1;ext k;simp only [mem_filter,mem_Ioc,mem_Icc,ZMod.natCast_eq_natCast_iff,Nat.add_one_le_iff]

private theorem chen_short_row_error {q a : ℕ} (hq : 0<q) (ha : a.Coprime q) (X H : ℕ) :
    |chenShortPrimeRow q a X H-(H:ℝ)/q.totient|≤ShortAP.err q H X := by
  letI : NeZero q := ⟨hq.ne'⟩
  have hu : IsUnit (a:ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
  obtain ⟨u,hu⟩ := hu
  rw [chen_short_prime_row_eq,←hu]
  exact (ShortAP.err_le_iff _ _ _ (chen_short_err_nonneg q _ _)).mp le_rfl u

theorem chen_reflected_sieve_lower_from_short_ap (H Q A : ℕ) (P D : Finset ℕ) (a : ℕ→ℕ)
    (w : ℕ→ℝ) (B E : ℝ) (hB : 0≤B) (hD : D⊆Icc 1 Q)
    (hw : ∀d∈D,|w d|≤B) (ha : ∀d∈D,(a d).Coprime d)
    (hE : (∑p∈P,∑q∈Icc 1 Q,ShortAP.err q H (A-p:ℕ))≤E) :
    |(∑p∈P,∑d∈D,w d*chenShortPrimeRow d (a d) (A-p) H)-
      (P.card:ℝ)*H*(∑d∈D,w d/d.totient)|≤B*E := by
  classical
  let e (p d : ℕ) := w d*(chenShortPrimeRow d (a d) (A-p) H-(H:ℝ)/d.totient)
  have hs : (∑p∈P,∑d∈D,e p d)=
      (∑p∈P,∑d∈D,w d*chenShortPrimeRow d (a d) (A-p) H)-(P.card:ℝ)*H*∑d∈D,w d/d.totient := by
    simp only [e,mul_sub,sum_sub_distrib]
    congr 1
    rw [sum_const,nsmul_eq_mul,mul_assoc]
    congr 1;rw [mul_sum];apply sum_congr rfl;intro d _;ring
  have hrow (p : ℕ) (d : ℕ) (hd : d∈D) : |e p d|≤B*ShortAP.err d H (A-p:ℕ) := by
    dsimp only [e];rw [abs_mul]
    exact mul_le_mul (hw d hd) (chen_short_row_error (mem_Icc.mp (hD hd)).1 (ha d hd) (A-p) H) (abs_nonneg _) hB
  rw [←hs]
  apply (abs_sum_le_sum_abs ..).trans
  calc _ ≤ ∑p∈P,∑d∈D,|e p d| := sum_le_sum fun _ _=>abs_sum_le_sum_abs ..
       _ ≤ ∑p∈P,∑d∈D,B*ShortAP.err d H (A-p:ℕ) := sum_le_sum fun p _=>sum_le_sum fun d hd=>hrow p d hd
       _ ≤ ∑p∈P,B*∑d∈Icc 1 Q,ShortAP.err d H (A-p:ℕ) := by
         apply sum_le_sum;intro p _;rw [←mul_sum]
         exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hD (fun q _ _=>chen_short_err_nonneg q _ _)) hB
       _ ≤ _ := by rw [←mul_sum];exact mul_le_mul_of_nonneg_left hE hB

private theorem chen_short_shift_congruence (d q : ℕ) (hd : 0<d) :
    d∣q+2 ↔ q≡d-2 [MOD d] := by
  by_cases he : d=1
  · subst d;simp [Nat.ModEq] <;> omega
  have ht : 2≤d := by omega
  have hc : (d-2)+2≡0 [MOD d] := by rw [Nat.sub_add_cancel ht];exact (dvd_refl d).modEq_zero_nat
  constructor
  · intro h
    exact Nat.ModEq.add_right_cancel' 2 (h.modEq_zero_nat.trans hc.symm)
  · intro h
    exact Nat.modEq_zero_iff_dvd.mp ((h.add_right 2).trans hc)

private theorem chen_short_divisor_reindex (X H : ℕ) (D : Finset ℕ) (w : ℕ→ℝ)
    (hD : ∀d∈D,0<d) :
    (∑q∈Ioc X (X+H),(if q.Prime then Real.log (q:ℝ) else 0)*(∑d∈D,if d∣q+2 then w d else 0)) =
      ∑d∈D,w d*chenShortPrimeRow d (d-2) X H := by
  classical
  simp only [chenShortPrimeRow,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [sum_filter]
  apply sum_congr rfl
  intro q _
  by_cases h : d∣q+2
  · rw [if_pos h,if_pos ((chen_short_shift_congruence d q (hD d hd)).mp h),mul_comm]
  · rw [if_neg h,if_neg (fun he=>h ((chen_short_shift_congruence d q (hD d hd)).mpr he)),mul_zero]

/-- The AP mean gives the signed sieve sum for the actual primality indicator
on the reflected interval, for every family of odd moduli and bounded weights. -/
theorem chen_reflected_actual_prime_divisor_sieve (h : ChenShortPrimeIntegralBound) (θ ρ : ℝ)
    (hθ : 5/8≤θ) (hρ : 2*ρ+(1-θ)/3+1/16≤θ) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ N : ℕ in atTop,∀ H Q A : ℕ,∀ (P D : Finset ℕ) (w : ℕ→ℝ) (B : ℝ),
      (N:ℝ)^θ≤H → H≤N → 0<Q → (Q:ℝ)≤(N:ℝ)^ρ →
      (∀p∈P,p≤A ∧ A-p∈Ico N (2*N)) → D⊆Icc 1 Q →
      (∀d∈D,Nat.Coprime 2 d) → 0≤B → (∀d∈D,|w d|≤B) →
      |(∑p∈P,∑q∈Ioc (A-p) (A-p+H),(if q.Prime then Real.log (q:ℝ) else 0)*
        (∑d∈D,if d∣q+2 then w d else 0))-(P.card:ℝ)*H*(∑d∈D,w d/d.totient)|
        ≤B*(C*(N:ℝ)*H/(Real.log N)^18) := by
  classical
  obtain ⟨C,hC,hmean⟩ := chen_reflected_short_prime_mean_at_level h θ ρ hθ hρ
  refine ⟨C,hC,?_⟩
  filter_upwards [hmean] with N hn
  intro H Q A P D w B hH hHN hQ hQN hP hD hodd hB hw
  have hcop (d : ℕ) (hd : d∈D) : (d-2).Coprime d := by
    have hd' := (mem_Icc.mp (hD hd)).1
    by_cases he : d=1
    · simp [he]
    · exact (Nat.coprime_self_sub_left (by omega)).mpr (hodd d hd)
  have hE := hn H Q A P hH hHN hQ hQN hP
  simp_rw [chen_short_divisor_reindex _ _ D w (fun d hd=>(mem_Icc.mp (hD hd)).1)]
  exact chen_reflected_sieve_lower_from_short_ap H Q A P D _ w B _ hB hD hw hcop hE

end
end Conjectures.Goldbach.ChenWindow
