import Conjectures.Cuts.Task063e90ebf2c8d027ddd823d2
import Conjectures.Goldbach.ChenShortTargetWindow
import Batteries.Tactic.OpenPrivate

namespace Conjectures.Goldbach.ChenWindow
open private chenAdmissible natMod_library from Conjectures.Goldbach.ChenShortTargetWindow
noncomputable section
open Finset Filter GoldbachRoughFifth ErdosStraus.BrunHooley Taske724d7d203de1af512de02c5_chen_triple_switch_aux
open scoped BigOperators Classical

/-- Ordinary prime pairs in specified residue classes on a backward short interval. -/
private noncomputable def chenPrimeAPBad (N h q a b : ℕ) : Finset ℕ := by
  classical
  exact (Icc (N-h) N).filter fun n=> Even n ∧ n%q=(a+b)%q ∧
    ¬0<((range (n+1)).filter (fun p=> p.Prime ∧ (n-p).Prime ∧ p%q=a ∧ (n-p)%q=b)).card

def ChenPrimeAPShortInput : Prop :=
  ∀ B A : ℕ,∃ C : ℝ,0< C ∧ ∃ X₀ : ℕ,∀ N h : ℕ,X₀≤ N → h≤ N → ∀ a b q : ℕ,
    1≤ q → (q:ℝ)≤(1+Real.log (N:ℝ))^B → a< q → b< q → a.Coprime q → b.Coprime q →
    (h:ℝ)<(N:ℝ)^(1/2:ℝ) → (N:ℝ)^(1/3:ℝ)≤(h:ℝ) →
    ((chenPrimeAPBad N h q a b).card:ℝ)≤ C*(h:ℝ)/(1+Real.log N)^A

noncomputable def chenPrimeWheelExceptions (q X H : ℕ) : Finset ℕ := by
  classical
  exact (Icc X (X+H)).filter fun n=> Nat.mod n 6=4 ∧
    ¬∃p r : ℕ,p.Prime ∧ r.Prime ∧ (p+2).Coprime q ∧ (r+2).Coprime q ∧ p+r=n

private theorem chen_wheel_bad_class_union (q X h : ℕ) (hq : 0< q) :
    chenPrimeWheelExceptions q X h ⊆
      (chenAdmissible q×ˢchenAdmissible q).biUnion (fun t=> chenPrimeAPBad (X+h) h q t.1 t.2) := by
  classical
  intro n hn
  obtain ⟨hi,h6,hn⟩ := mem_filter.mp hn
  obtain ⟨a,ha,b,hb,hab⟩ := chen_two_admissible_classes q n hq h6
  refine mem_biUnion.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,mem_filter.mpr ⟨?_,?_,hab.symm,?_⟩⟩
  · simpa using hi
  · rw [natMod_library] at h6;rw [Nat.even_iff];omega
  · intro hcard
    obtain ⟨p,hp⟩ := card_pos.mp hcard
    obtain ⟨hpr,hprime,hrprime,hpa,hrb⟩ := mem_filter.mp hp
    have hpN := mem_range.mp hpr
    have haq : p≡a [MOD q] := by change p%q=a%q;rw [hpa,Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp ha).1)]
    have hbq : n-p≡b [MOD q] := by change (n-p)%q=b%q;rw [hrb,Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hb).1)]
    apply hn
    refine ⟨p,n-p,hprime,hrprime,?_,?_,by omega⟩
    · exact (haq.add_right 2).gcd_eq.trans (mem_filter.mp ha).2.2
    · exact (hbq.add_right 2).gcd_eq.trans (mem_filter.mp hb).2.2

/-- Targets missing even one compatible pair of admissible residue classes. -/
noncomputable def chenMissingAPClasses (q X H : ℕ) : Finset ℕ := by
  classical
  exact (Icc X (X+H)).filter (fun n=>Even n ∧ ∃ a∈chenAdmissible q,∃ b∈chenAdmissible q,
    n%q=(a+b)%q ∧ ¬0<((range (n+1)).filter (fun p=>p.Prime ∧ (n-p).Prime ∧ p%q=a ∧ (n-p)%q=b)).card)

private theorem chen_missing_class_union (q X h : ℕ) :
    chenMissingAPClasses q X h⊆(chenAdmissible q×ˢchenAdmissible q).biUnion
      (fun t=>chenPrimeAPBad (X+h) h q t.1 t.2) := by
  intro n hn
  obtain ⟨hi,he,a,ha,b,hb,hm,hn⟩ := mem_filter.mp hn
  exact mem_biUnion.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,mem_filter.mpr ⟨by simpa using hi,he,hm,hn⟩⟩

private theorem chen_prime_wheel_sqrt_block (X : ℕ) (hX : 40000≤ X) :
    let b := X.sqrt/2
    0< b ∧ b^2< X ∧ 3*X≤ b^3 ∧ b≤ X := by
  let b := X.sqrt/2
  have h₁ := Nat.sqrt_le' X
  have h₂ := Nat.lt_succ_sqrt' X
  have hs : 200≤ X.sqrt := Nat.le_sqrt.mpr (by norm_num;exact hX)
  have hb : 100≤ b := by dsimp only [b];omega
  have hlow : 2*b≤ X.sqrt := by dsimp only [b];omega
  have hhigh : X.sqrt+1≤3*b := by dsimp only [b];omega
  have h₃ := (Nat.pow_le_pow_left hlow 2).trans h₁
  have h₄ := h₂.trans_le (Nat.pow_le_pow_left hhigh 2)
  have hpow := Nat.mul_le_mul_right (b^2) (show 27≤ b by omega)
  have hstart : b≤ X.sqrt := by omega
  change 0<b ∧ b^2<X ∧ 3*X≤b^3 ∧ b≤X
  have hbpos : 0<b := by omega
  exact ⟨hbpos,by nlinarith only [h₃,show 0<b^2 by positivity],by nlinarith only [h₄,hpow],hstart.trans (Nat.sqrt_le_self _)⟩

theorem chen_admissible_ap_windows_of_short_ap (hAP : ChenPrimeAPShortInput) (B A : ℕ) :
    ∃ C : ℝ,0< C ∧ ∀ᶠ X : ℕ in atTop,∀ H q : ℕ,X≤ H^2 → H≤ X → 0< q →
      (q:ℝ)≤(1+Real.log (X:ℝ))^B →
      ((chenMissingAPClasses q X H).card:ℝ)≤ C*(H:ℝ)/(1+Real.log X)^A := by
  classical
  obtain ⟨C,hC,T,hT⟩ := hAP B (A+2*B)
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (max T 40000)] with X hX
  intro H q hH hHX hq hmod
  let b := X.sqrt/2
  let J := H/b+1
  obtain ⟨hb,hb₂,hb₃,hbX⟩ := chen_prime_wheel_sqrt_block X ((le_max_right ..).trans hX)
  change 0< b at hb
  have hbH : b≤ H := by
    have hh := (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp (hb₂.le.trans hH)
    exact hh
  have hJ : J*b≤2*H := by dsimp only [J];rw [Nat.add_mul,Nat.one_mul];have := Nat.div_mul_le_self H b;omega
  let F (j : ℕ) := chenMissingAPClasses q (X+j*b) b
  have hsub : chenMissingAPClasses q X H⊆(range J).biUnion F := by
    intro n hn
    obtain ⟨hi,hv⟩ := mem_filter.mp hn
    have hh := mem_Icc.mp hi
    let j := (n-X)/b
    have hj : j∈range J := mem_range.mpr (by dsimp only [j,J];exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
    have h₁ := Nat.div_mul_le_self (n-X) b
    have h₂ := Nat.lt_mul_div_succ (n-X) hb
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_Icc.mpr ⟨by dsimp only [j];omega,by dsimp only [j];rw [Nat.mul_add,Nat.mul_comm b ((n-X)/b)] at h₂;omega⟩,hv⟩⟩
  let L := 1+Real.log (X:ℝ)
  have hL : 0< L := by dsimp only [L];linarith only [Real.log_natCast_nonneg X]
  have hlocal (j : ℕ) (hj : j∈range J) : ((F j).card:ℝ)≤ C*b/L^A := by
    let N := X+j*b+b
    have hj' : j≤ H/b := by simpa only [J,Nat.lt_succ_iff] using mem_range.mp hj
    have hJX := (Nat.mul_le_mul_right b hj').trans (Nat.div_mul_le_self H b)
    have hXN : X≤ N := by dsimp only [N];omega
    have hNX : N≤3*X := by dsimp only [N];omega
    have hN : 0<(N:ℝ) := by exact_mod_cast (show 0< N by omega)
    have hh₁ : (b:ℝ)<(N:ℝ)^(1/2:ℝ) := by
      rw [←Real.sqrt_eq_rpow]
      exact (Real.lt_sqrt (by positivity)).mpr (by exact_mod_cast hb₂.trans_le hXN)
    have hh₂ : (N:ℝ)^(1/3:ℝ)≤(b:ℝ) := by
      have h := Real.rpow_le_rpow hN.le (show (N:ℝ)≤(b:ℝ)^3 by exact_mod_cast hNX.trans hb₃) (by norm_num : (0:ℝ)≤1/3)
      rwa [←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg b),Nat.cast_ofNat,show (3:ℝ)*(1/3)=1 by norm_num,Real.rpow_one] at h
    have hl : L≤1+Real.log (N:ℝ) := add_le_add_right (Real.log_le_log (show 0<(X:ℝ) by exact_mod_cast (show 0<X by omega)) (Nat.cast_le.mpr hXN)) _
    have hqN := hmod.trans (pow_le_pow_left₀ hL.le hl B)
    let S := chenAdmissible q×ˢchenAdmissible q
    have hpt (t : ℕ×ℕ) (ht : t∈S) : ((chenPrimeAPBad N b q t.1 t.2).card:ℝ)≤ C*b/L^(A+2*B) := by
      obtain ⟨ha,hb'⟩ := mem_product.mp ht
      have hh := hT N b ((le_max_left T 40000).trans (hX.trans hXN)) (hbX.trans hXN) _ _ q hq hqN
        (mem_range.mp (mem_filter.mp ha).1) (mem_range.mp (mem_filter.mp hb').1)
        (mem_filter.mp ha).2.1 (mem_filter.mp hb').2.1 hh₁ hh₂
      exact hh.trans (div_le_div_of_nonneg_left (by positivity) (pow_pos hL _) (pow_le_pow_left₀ hL.le hl _))
    have hcap : (S.card:ℝ)≤(L^B)^2 := by
      have h := (card_le_card (filter_subset (fun a=> a.Coprime q ∧ (a+2).Coprime q) (range q))).trans_eq (card_range q)
      have hq' : ((chenAdmissible q).card:ℝ)≤(L^B) := (Nat.cast_le.mpr h).trans hmod
      dsimp only [S];rw [card_product,Nat.cast_mul,←sq];exact pow_le_pow_left₀ (Nat.cast_nonneg _) hq' 2
    have hcard := (card_le_card (chen_missing_class_union q (X+j*b) b)).trans card_biUnion_le
    have h' : ((F j).card:ℝ)≤∑t∈S,((chenPrimeAPBad N b q t.1 t.2).card:ℝ) := by exact_mod_cast hcard
    have hh := h'.trans (sum_le_sum hpt)
    rw [sum_const,nsmul_eq_mul] at hh
    apply hh.trans (le_trans (mul_le_mul_of_nonneg_right hcap (by positivity)) _)
    rw [pow_add,pow_mul]
    field_simp [hL.ne'] <;> ring_nf <;> exact le_rfl
  have hcount := (card_le_card hsub).trans card_biUnion_le
  have h' : ((chenMissingAPClasses q X H).card:ℝ)≤∑j∈range J,((F j).card:ℝ) := by exact_mod_cast hcount
  have hh := h'.trans (sum_le_sum hlocal)
  rw [sum_const,nsmul_eq_mul,card_range] at hh
  apply hh.trans
  have hJ' : (J:ℝ)*b≤2*(H:ℝ) := by exact_mod_cast hJ
  apply (le_div_iff₀ (pow_pos hL _)).mpr
  field_simp [hL.ne']
  first | exact hJ' | linarith only [hJ',mul_le_mul_of_nonneg_left hJ' hC.le]

theorem chen_prime_wheel_windows_of_short_ap (hAP : ChenPrimeAPShortInput) (B A : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ X : ℕ in atTop,∀ H q : ℕ,X≤H^2 → H≤X → 0<q →
      (q:ℝ)≤(1+Real.log (X:ℝ))^B →
      ((chenPrimeWheelExceptions q X H).card:ℝ)≤C*(H:ℝ)/(1+Real.log X)^A := by
  obtain ⟨C,hC,h⟩ := chen_admissible_ap_windows_of_short_ap hAP B A
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with X hX
  intro H q hH hHX hq hmod
  apply le_trans _ (hX H q hH hHX hq hmod)
  apply Nat.cast_le.mpr (card_le_card _)
  intro n hn
  obtain ⟨t,ht,hbad⟩ := mem_biUnion.mp (chen_wheel_bad_class_union q X H hq hn)
  obtain ⟨hi,he,hm,hbad⟩ := mem_filter.mp hbad
  obtain ⟨ha,hb⟩ := mem_product.mp ht
  exact mem_filter.mpr ⟨by simpa using hi,he,t.1,ha,t.2,hb,hm,hbad⟩

/-- The same exceptional set controls every modulus up to the given logarithmic power. -/
theorem chen_simultaneous_ap_windows_of_short_ap (hAP : ChenPrimeAPShortInput) (B A : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ X : ℕ in atTop,∀ H : ℕ,X≤H^2 → H≤X →
      ∃ E : Finset ℕ,(E.card:ℝ)≤C*(H:ℝ)/(1+Real.log X)^A ∧
        ∀ q : ℕ,0<q → (q:ℝ)≤(1+Real.log (X:ℝ))^B → chenMissingAPClasses q X H⊆E := by
  classical
  obtain ⟨C,hC,h⟩ := chen_admissible_ap_windows_of_short_ap hAP B (A+B)
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with X hX
  intro H hH hHX
  let L := 1+Real.log (X:ℝ)
  let Q := ⌊L^B⌋₊
  let S := Ioc 0 Q
  let F (q : ℕ) := chenMissingAPClasses q X H
  have hL : 0<L := by dsimp only [L];linarith only [Real.log_natCast_nonneg X]
  have hQ : (Q:ℝ)≤L^B := Nat.floor_le (pow_nonneg hL.le _)
  refine ⟨S.biUnion F,?_,?_⟩
  · have hc : ((S.biUnion F).card:ℝ)≤∑q∈S,((F q).card:ℝ) := by exact_mod_cast card_biUnion_le (s:=S) (t:=F)
    have hp (q : ℕ) (hq : q∈S) : ((F q).card:ℝ)≤C*H/L^(A+B) :=
      hX H q hH hHX (mem_Ioc.mp hq).1 ((Nat.cast_le.mpr (mem_Ioc.mp hq).2).trans hQ)
    have hh := hc.trans (sum_le_sum hp)
    rw [sum_const,nsmul_eq_mul,show S.card=Q by simp [S]] at hh
    apply hh.trans (le_trans (mul_le_mul_of_nonneg_right hQ (by positivity)) _)
    rw [pow_add]
    field_simp [hL.ne'] <;> ring_nf <;> exact le_rfl
  · intro q hq hqL n hn
    exact mem_biUnion.mpr ⟨q,mem_Ioc.mpr ⟨hq,Nat.le_floor hqL⟩,hn⟩

noncomputable def chenShiftRoughPrimeExceptions (z X H : ℕ) : Finset ℕ := by
  classical
  exact (Icc X (X+H)).filter fun n=> Nat.mod n 6=4 ∧
    ¬∃p r : ℕ,p.Prime ∧ r.Prime ∧ (∀l∈Nat.primesLE z,¬l∣p+2 ∧ ¬l∣r+2) ∧ p+r=n

theorem chen_two_primes_rough_shifts_of_short_ap (hAP : ChenPrimeAPShortInput) (B A : ℕ) :
    ∃ C : ℝ,0< C ∧ ∀ᶠ X : ℕ in atTop,∀ H z : ℕ,X≤ H^2 → H≤ X →
      (z:ℝ)*Real.log 4≤(B:ℝ)*Real.log (1+Real.log (X:ℝ)) →
      ((chenShiftRoughPrimeExceptions z X H).card:ℝ)≤ C*(H:ℝ)/(1+Real.log X)^A := by
  classical
  obtain ⟨C,hC,h⟩ := chen_prime_wheel_windows_of_short_ap hAP B A
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with X hx
  intro H z hH hHX hz
  let q := _root_.primorial z
  let L := 1+Real.log (X:ℝ)
  have hL : 0< L := by dsimp only [L];linarith only [Real.log_natCast_nonneg X]
  have hq : (q:ℝ)≤ L^B := by
    have hprime : (q:ℝ)≤(4:ℝ)^z := by exact_mod_cast primorial_le_four_pow z
    apply hprime.trans
    rw [←Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<4),←Real.rpow_natCast,Real.rpow_def_of_pos hL]
    exact Real.exp_le_exp.mpr (by simpa only [mul_comm (Real.log 4),mul_comm (Real.log L)] using hz)
  have hs : chenShiftRoughPrimeExceptions z X H⊆chenPrimeWheelExceptions q X H := by
    intro n hn
    obtain ⟨hi,h₆,hn⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨hi,h₆,?_⟩
    rintro ⟨p,r,hp,hr,hpc,hrc,hs⟩
    refine hn ⟨p,r,hp,hr,?_,hs⟩
    intro l hl
    obtain ⟨hlz,hlp⟩ := Nat.mem_primesLE.mp hl
    have hd : l∣q := hlp.dvd_primorial_iff.mpr hlz
    exact ⟨hlp.coprime_iff_not_dvd.mp (hpc.coprime_dvd_right hd).symm,
      hlp.coprime_iff_not_dvd.mp (hrc.coprime_dvd_right hd).symm⟩
  exact (Nat.cast_le.mpr (card_le_card hs)).trans (hx H q hH hHX (primorial_pos z) hq)

/-- Each element counts one distinct first prime of an ordered representation. -/
noncomputable def chenShiftRoughPrimeRepresentations (z n : ℕ) : Finset ℕ := by
  classical
  exact (range (n+1)).filter (fun p=> p.Prime ∧ (n-p).Prime ∧
    ∀l∈Nat.primesLE z,¬l∣p+2 ∧ ¬l∣(n-p)+2)

private theorem chen_ap_many_lifts (W z k n X H : ℕ) (hW : 0< W) (h₂ : 2∣W)
    (hz : ∀l∈Nat.primesLE z,l∣W) (hn : Nat.mod n 6=4) (hi : n∈Icc X (X+H))
    (hQn : W*2^k≤ n) (hgood : n∉chenMissingAPClasses (W*2^k) X H) :
    2^k≤(chenShiftRoughPrimeRepresentations z n).card := by
  classical
  let Q := W*2^k
  have hQ : 0< Q := Nat.mul_pos hW (by positivity)
  have hWQ : W∣Q := dvd_mul_right ..
  obtain ⟨a,ha,b,hb,hsum⟩ := chen_two_admissible_classes W n hW hn
  have hal := mem_range.mp (mem_filter.mp ha).1
  have hlift {r c : ℕ} (hr : r∈chenAdmissible W) (hlim : c< Q) (he : c≡r [MOD W]) :
      c∈chenAdmissible Q := by
    have hun {v : ℕ} (h : v.Coprime W) : v.Coprime Q := by
      exact Nat.coprime_mul_iff_right.mpr ⟨h,(h.coprime_dvd_right h₂).pow_right _⟩
    have hh := (mem_filter.mp hr).2
    exact mem_filter.mpr ⟨mem_range.mpr hlim,hun (he.gcd_eq.trans hh.1),hun ((he.add_right 2).gcd_eq.trans hh.2)⟩
  have hrep (j : Fin (2^k)) : ∃ p∈chenShiftRoughPrimeRepresentations z n,p%Q=W*j.val+a := by
    let c := W*j.val+a
    have hc : c< Q := calc
      _ < W*j.val+W := Nat.add_lt_add_left hal _
      _ = W*(j.val+1) := by ring
      _ ≤ Q := Nat.mul_le_mul_left _ j.isLt
    have hcn : c≤ n := hc.le.trans hQn
    let d := (n-c)%Q
    have hd : d< Q := Nat.mod_lt _ hQ
    have hca : c≡a [MOD W] := Nat.ModEq.modulus_mul_add
    have hdn : c+d≡n [MOD Q] := by
      have hh := (Nat.mod_modEq (n-c) Q).add_left c
      rwa [Nat.add_sub_of_le hcn] at hh
    have hdb : d≡b [MOD W] :=
      Nat.ModEq.add_left_cancel' a (((hca.symm.add_right d).trans (hdn.of_dvd hWQ)).trans hsum.symm)
    have hca' := hlift ha hc hca
    have hdb' := hlift hb hd hdb
    have hev : Even n := by rw [natMod_library] at hn;rw [Nat.even_iff];omega
    have hr : 0<((range (n+1)).filter (fun p=> p.Prime ∧ (n-p).Prime ∧ p%Q=c ∧ (n-p)%Q=d)).card := by
      by_contra h
      exact hgood (mem_filter.mpr ⟨hi,hev,c,hca',d,hdb',hdn.symm,h⟩)
    obtain ⟨p,hp⟩ := card_pos.mp hr
    obtain ⟨hpn,hpr,hrp,hpc,hpd⟩ := mem_filter.mp hp
    have hcop {v r : ℕ} (h : v%Q=r) (hr : r∈chenAdmissible Q) : (v+2).Coprime Q := by
      have hh : v≡r [MOD Q] := by change v%Q=r%Q;rw [h,Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hr).1)]
      exact (hh.add_right 2).gcd_eq.trans (mem_filter.mp hr).2.2
    refine ⟨p,mem_filter.mpr ⟨hpn,hpr,hrp,?_⟩,hpc⟩
    intro l hl
    have hprime := (Nat.mem_primesLE.mp hl).2
    have hd := (hz l hl).trans hWQ
    exact ⟨hprime.coprime_iff_not_dvd.mp ((hcop hpc hca').coprime_dvd_right hd).symm,
      hprime.coprime_iff_not_dvd.mp ((hcop hpd hdb').coprime_dvd_right hd).symm⟩
  choose f hf hfmod using hrep
  let F (j : Fin (2^k)) : ↥(chenShiftRoughPrimeRepresentations z n) := ⟨f j,hf j⟩
  have hinj : Function.Injective F := by
    intro i j he
    have hh : f i=f j := congrArg Subtype.val he
    have h := (hfmod i).symm.trans ((congrArg (fun p : ℕ=> p%Q) hh).trans (hfmod j))
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hW (Nat.add_right_cancel h))
  simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective F hinj

/-- A single exceptional set works for all roughness cutoffs in the logarithmic
range. Every remaining target has an arbitrary logarithmic power of different
ordinary prime representations with both two-shifts avoiding these primes. -/
theorem chen_many_rough_shift_pairs_of_short_ap (hAP : ChenPrimeAPShortInput) (A B D : ℕ) :
    ∃ C : ℝ,0< C ∧ ∀ᶠ X : ℕ in atTop,∀ H : ℕ,X≤ H^2 → H≤ X →
      ∃ E : Finset ℕ,(E.card:ℝ)≤ C*(H:ℝ)/(1+Real.log X)^A ∧
        ∀ n∈Icc X (X+H),Nat.mod n 6=4 → n∉E → ∀ z : ℕ,
          (z:ℝ)*Real.log 4≤(B:ℝ)*Real.log (1+Real.log (X:ℝ)) →
          (1+Real.log (X:ℝ))^D≤((chenShiftRoughPrimeRepresentations z n).card:ℝ) := by
  classical
  obtain ⟨C,hC,h⟩ := chen_simultaneous_ap_windows_of_short_ap hAP (B+D+1) A
  have hg := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 8
  have hsmall' := Taske724d7d203de1af512de02c5_conv_bv_aux_logpow (1/2) ((B+D+1:ℕ):ℝ) (by norm_num)
  have hp := ((tendsto_rpow_atTop (by norm_num : 0<(1/2:ℝ))).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop ((2:ℝ)^(B+D+1))
  refine ⟨C,hC,?_⟩
  filter_upwards [h,hg,hsmall',hp,eventually_ge_atTop (2:ℕ)] with X hX hg hs hp hx
  intro H hH hHX
  obtain ⟨E,hE,he⟩ := hX H hH hHX
  refine ⟨E,hE,?_⟩
  intro n hn hn₆ hnE z hz
  let L := 1+Real.log (X:ℝ)
  change 8≤ Real.log (X:ℝ) at hg
  have hL : 8≤ L := by dsimp only [L];linarith only [hg]
  have hL₁ : 1≤ L := by linarith
  have hL₀ : 0< L := zero_lt_one.trans_le hL₁
  let m := ⌈L^D⌉₊
  let k := Nat.clog 2 m
  let W := 2*_root_.primorial z
  let Q := W*2^k
  have hm : L^D≤(m:ℝ) := Nat.le_ceil _
  have hml : m≤2^k := Nat.le_pow_clog (by decide) _
  have hmu : 2^k≤2*m := by
    by_cases h : 1< m
    · cases hk : k with
      | zero => simp [hk];omega
      | succ j =>
        have hh := Nat.pow_pred_clog_lt_self 2 h
        change 2^k.pred< m at hh
        simp only [hk,Nat.pred_succ] at hh
        rw [pow_succ];omega
    · have hm₁ : m=1 := by
        have hh := (one_le_pow₀ hL₁ (n:=D)).trans hm
        exact le_antisymm (by omega) (by exact_mod_cast hh)
      simp [k,hm₁]
  have hW : 0< W := Nat.mul_pos (by decide) (primorial_pos _)
  have hQ : 0< Q := Nat.mul_pos hW (by positivity)
  have hprim : ((_root_.primorial z:ℕ):ℝ)≤ L^B := by
    apply (show ((_root_.primorial z:ℕ):ℝ)≤(4:ℝ)^z by exact_mod_cast primorial_le_four_pow z).trans
    rw [←Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<4),←Real.rpow_natCast,Real.rpow_def_of_pos hL₀]
    exact Real.exp_le_exp.mpr (by simpa only [mul_comm (Real.log 4),mul_comm (Real.log L)] using hz)
  have hb : (2^k:ℝ)≤4*L^D := by
    have hh : (2^k:ℝ)≤2*m := by exact_mod_cast hmu
    have hm' : (m:ℝ)< L^D+1 := Nat.ceil_lt_add_one (pow_nonneg hL₀.le _)
    linarith only [hh,hm',one_le_pow₀ hL₁ (n:=D)]
  have hqL : (Q:ℝ)≤ L^(B+D+1) := by
    dsimp only [Q,W];push_cast
    have hh := mul_le_mul (mul_le_mul_of_nonneg_left hprim (by norm_num : (0:ℝ)≤2)) hb (by positivity) (by positivity)
    rw [pow_succ,pow_add]
    linarith only [hh,mul_le_mul_of_nonneg_left hL (mul_nonneg (pow_nonneg hL₀.le B) (pow_nonneg hL₀.le D))]
  have hbound : L^(B+D+1)≤(X:ℝ) := by
    have hl : L≤2*Real.log (X:ℝ) := by dsimp only [L];linarith only [hg]
    have h := pow_le_pow_left₀ hL₀.le hl (B+D+1)
    rw [mul_pow] at h
    rw [Real.rpow_natCast] at hs
    change (2:ℝ)^(B+D+1)≤(X:ℝ)^(1/2:ℝ) at hp
    apply h.trans ((mul_le_mul hp hs (pow_nonneg (Real.log_natCast_nonneg X) _) (by positivity)).trans _)
    rw [←Real.rpow_add (by exact_mod_cast (show 0< X by omega)),show (1/2:ℝ)+1/2=1 by norm_num,Real.rpow_one]
  have hqn : Q≤ n := (Nat.cast_le.mp (hqL.trans hbound)).trans (mem_Icc.mp hn).1
  have hcount := chen_ap_many_lifts W z k n X H hW (dvd_mul_right ..)
    (fun l hl=>((Nat.mem_primesLE.mp hl).2.dvd_primorial_iff.mpr (Nat.mem_primesLE.mp hl).1).trans (dvd_mul_left ..))
    hn₆ hn hqn (fun hm=> hnE (he Q hQ hqL hm))
  exact hm.trans (Nat.cast_le.mpr (hml.trans hcount))

/-- The accepted upstream short-interval AP estimate for genuine prime pairs. -/
theorem chen_upstream_prime_ap_short_input : ChenPrimeAPShortInput :=
  Conjectures.Cuts.Task063e90ebf2c8d027ddd823d2_aux.BilinearBesselAndMainTheorem.main_short_window_ap

theorem chen_many_rough_shift_prime_pairs (A B D : ℕ) :
    ∃ C : ℝ,0< C ∧ ∀ᶠ X : ℕ in atTop,∀ H : ℕ,X≤ H^2 → H≤ X →
      ∃ E : Finset ℕ,(E.card:ℝ)≤ C*(H:ℝ)/(1+Real.log X)^A ∧
        ∀ n∈Icc X (X+H),Nat.mod n 6=4 → n∉E → ∀ z : ℕ,
          (z:ℝ)*Real.log 4≤(B:ℝ)*Real.log (1+Real.log (X:ℝ)) →
          (1+Real.log (X:ℝ))^D≤((chenShiftRoughPrimeRepresentations z n).card:ℝ) :=
  chen_many_rough_shift_pairs_of_short_ap chen_upstream_prime_ap_short_input A B D

end
end Conjectures.Goldbach.ChenWindow
