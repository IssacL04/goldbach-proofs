import Conjectures.Goldbach.ChenShortTargetWheelMass
import Conjectures.Goldbach.ChenCoprimeShiftProducts
import Batteries.Tactic.OpenPrivate

/-! The power-wheel density retains the singular series uniformly at polynomial cutoffs. -/

namespace Conjectures.Goldbach.ChenWindow

open Finset Filter
open scoped BigOperators Classical
open private allowed forbidden primeForbidden chenAdmissible primeSieveClasses wheel_unit_iff
  prime_classes_density wheel_model_exact primeModelWeight prime_model_factors wheel_admissible_card_pos
  from Conjectures.Goldbach.ChenShortTargetWindow
open private fourResidues removedDensity fourProduct modelNorm finiteSeries modelLevel
  paperSeries finite_series_uniform model_level_bounds boxTargets
  from Conjectures.Goldbach.ChenCoprimeShiftProducts

private theorem wheel_series_primes (z : ℕ) : Nat.primesLE z=FareyBrun.primes z := by
  ext p
  simp only [Nat.mem_primesLE,FareyBrun.primes,mem_filter,mem_Icc]
  constructor
  · rintro ⟨h,hp⟩; exact ⟨⟨hp.two_le,h⟩,hp⟩
  · rintro ⟨⟨_,h⟩,hp⟩; exact ⟨h,hp⟩

private theorem wheel_series_residue_card (n p : ℕ) (hp : p.Prime) :
    (forbidden n p).card=(fourResidues n p).card := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let v : ZMod p ↪ ℕ := ⟨ZMod.val,ZMod.val_injective p⟩
  have hsub : (fourResidues n p).map v ⊆ range p := by
    intro k hk
    obtain ⟨b,_,rfl⟩ := mem_map.mp hk
    exact mem_range.mpr (ZMod.val_lt b)
  have hadd : ((n:ZMod p)+2).val = (n+2)%p := by
    rw [←Nat.cast_ofNat (R:=ZMod p) (n:=2),←Nat.cast_add,ZMod.val_natCast]
  have hmap : (fourResidues n p).map v =
      {0, (-(2 : ZMod p)).val, Nat.mod n p, Nat.mod (n+2) p} := by
    simp [fourResidues,v,hadd,ZMod.val_natCast]
    rfl
  have he : forbidden n p=(fourResidues n p).map v := by
    unfold forbidden allowed
    rw [←hmap]
    exact Finset.sdiff_sdiff_eq_self hsub
  rw [he,card_map]

private theorem wheel_admissible_finite_ceiling (z : ℕ) (hz : 3≤z) :
    ((chenAdmissible (_root_.primorial z)).card:ℝ)/(_root_.primorial z).totient ≤
      2*∏ q∈Nat.primesLE z,(1-1/(q:ℝ)) := by
  let W := _root_.primorial z
  let P := Nat.primesLE z
  let F := fun q : ℕ => ((range q).erase 0).erase (q-2)
  have hW : Squarefree W := squarefree_primorial z
  have hP : W.primeFactors=P := _root_.primeFactors_primorial z
  have hF (q : ℕ) : F q⊆range q := (erase_subset _ _).trans (erase_subset _ _)
  have hsub : chenAdmissible W⊆primeSieveClasses F W := by
    intro a ha
    obtain ⟨hmem,ha₁,ha₂⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨hmem,?_⟩
    intro q hq
    have hp := Nat.prime_of_mem_primeFactors hq
    have hn₁ := (wheel_unit_iff hW.ne_zero).mp ha₁ q hq
    have hn₂ := (wheel_unit_iff hW.ne_zero).mp ha₂ q hq
    refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨fun e => hn₁ (Nat.dvd_of_mod_eq_zero e),mem_range.mpr (Nat.mod_lt _ hp.pos)⟩⟩
    intro e
    have he : Nat.ModEq q a (q-2) := (Nat.mod_modEq a q).symm.trans (e ▸ Nat.ModEq.refl _)
    have he' := he.add_right 2
    rw [Nat.sub_add_cancel hp.two_le] at he'
    exact hn₂ (Nat.modEq_zero_iff_dvd.mp (he'.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl q))))
  have h₂ : 2∈P := Nat.mem_primesLE.mpr ⟨by omega,Nat.prime_two⟩
  have hpoint (q : ℕ) (hq : q∈P) : ((F q).card:ℝ)/((q:ℝ)-1)≤
      (if q=2 then 2 else 1)*(1-1/(q:ℝ)) := by
    have hp := (Nat.mem_primesLE.mp hq).2
    by_cases he : q=2
    · subst q
      have hs : (F 2).card=1 := by decide
      rw [hs]; norm_num
    · have hq3 : 3≤q := by have := hp.two_le; omega
      have hmem : q-2∈(range q).erase 0 := mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩
      have hs : (F q).card=q-2 := by
        rw [show F q=((range q).erase 0).erase (q-2) from rfl,card_erase_of_mem hmem,
          card_erase_of_mem (mem_range.mpr hp.pos),card_range]; omega
      have hq0 : 0<(q:ℝ) := by exact_mod_cast hp.pos
      have hq1 : 0<(q:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
      rw [ite_eq_right he,one_mul,hs,Nat.cast_sub hp.two_le,Nat.cast_ofNat,
        show 1-1/(q:ℝ)=((q:ℝ)-1)/q by field_simp,div_le_div_iff₀ hq1 hq0]
      nlinarith only
  have hu : ((chenAdmissible W).card:ℝ)/W.totient≤∏ q∈P,((F q).card:ℝ)/((q:ℝ)-1) :=
    (div_le_div_of_nonneg_right (show ((chenAdmissible W).card:ℝ)≤(primeSieveClasses F W).card by exact_mod_cast card_le_card hsub) (Nat.cast_nonneg _)).trans_eq <| by
      rw [prime_classes_density hF hW,hP]
  have hp' : (∏ q∈P,(if q=2 then (2:ℝ) else 1))=2 := by simp [h₂]
  calc _ ≤ _ := hu
       _ ≤ ∏ q∈P,((if q=2 then (2:ℝ) else 1)*(1-1/(q:ℝ))) := prod_le_prod₀ (fun q hq =>
         div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast (Nat.mem_primesLE.mp hq).2.one_le))) hpoint
       _ = 2*∏ q∈P,(1-1/(q:ℝ)) := by rw [prod_mul_distrib,hp']

private theorem wheel_series_finite {m z : ℕ} (hm : m%6=4) (hz : 3≤z) :
    finiteSeries m z ≤ 2*(chenTargetWheelRatio m z*(modelNorm z)^2) := by
  let W := _root_.primorial z
  let A : ℝ := (chenWheelAllowed (primeForbidden m) W).card
  let G : ℝ := (chenAdmissible W).card
  let V : ℝ := ∏ p∈Nat.primesLE z,(1-1/(p:ℝ))
  have hV : 0<V := prod_pos fun p hp => by
    have h := (Nat.mem_primesLE.mp hp).2.one_lt
    exact sub_pos.mpr ((div_lt_one (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos)).mpr (by exact_mod_cast h))
  have hG : 0<G := Nat.cast_pos.mpr (wheel_admissible_card_pos (_root_.primorial_pos z))
  have hA : 0≤A := Nat.cast_nonneg _
  have hN : modelNorm z=V⁻¹ := by simp only [modelNorm,V,wheel_series_primes,one_div]
  have hF (q : ℕ) : primeForbidden m q⊆range q := (erase_subset _ _).trans sdiff_subset
  have hd := (wheel_model_exact (squarefree_primorial z) (primeForbidden m) hF).symm.trans
    (chen_wheel_model_share (squarefree_primorial z) (primeForbidden m) hF (fun _ => notMem_erase _ _))
  rw [_root_.primeFactors_primorial] at hd
  have hnum : (A/W.totient)*V=fourProduct m z := by
    rw [← (show (∏ p∈Nat.primesLE z, (1-primeModelWeight m p))=A/W.totient from hd)]
    unfold V fourProduct
    rw [←wheel_series_primes,←prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have hprime := (Nat.mem_primesLE.mp hp).2
    simpa only [removedDensity,wheel_series_residue_card m p hprime] using
      (prime_model_factors hm hprime).2.2.2.2
  have hden : G/W.totient≤2*V := wheel_admissible_finite_ceiling z hz
  have hratio : A/W.totient=(A/G)*(G/W.totient) := by field_simp [hG.ne']
  have hmain : fourProduct m z ≤ 2*(A/G)*V^2 := by
    rw [←hnum,hratio]
    calc
      _ ≤ ((A/G)*(2*V))*V :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hden (div_nonneg hA hG.le)) hV.le
      _ = _ := by ring
  change (modelNorm z)^4*fourProduct m z ≤ 2*(A/G*(modelNorm z)^2)
  rw [hN]
  calc
    _ ≤ (V⁻¹)^4*(2*(A/G)*V^2) := mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = _ := by field_simp [hV.ne']

theorem chen_power_wheel_series_floor {a : ℝ} (ha : 0<a) : ∀ᶠ N : ℕ in atTop,
    ∀ m∈boxTargets N,m%6=4 →
      paperSeries m/4 ≤ chenTargetWheelRatio m (modelLevel a N)*(modelNorm (modelLevel a N))^2 := by
  obtain ⟨hz,_⟩ := model_level_bounds ha
  filter_upwards [finite_series_uniform ha,hz.eventually_ge_atTop 3] with N hS hz
  intro m hm h6
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hm
  change (5*N+3)/4 ≤ m at h₁
  change m ≤ 7*N/4 at h₂
  have hs := hS m (by omega) (by omega) h6
  have hf := wheel_series_finite h6 hz
  have hpos := (abs_nonneg (finiteSeries m (modelLevel a N)-paperSeries m)).trans hs
  linarith only [(abs_le.mp hs).1,hf,hpos]

end Conjectures.Goldbach.ChenWindow
