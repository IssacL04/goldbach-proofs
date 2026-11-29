import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

namespace ChenBetaDeepCells
open Finset MeasureTheory

/-- The radius retains the denominator of a translated rational approximation. -/
def Outside (L Q A : ℕ) (α : ℝ) : Prop :=
  ∀ r : ℕ, 0 < r → r ≤ L*Q → ∀ b : ℤ,
    min (1:ℝ) ((L:ℝ)/r)/A < |α-(b:ℝ)/r|

/-- Every rational shift coming from a presieve divisor preserves the
high-denominator alternative of Dirichlet approximation. The numerator is signed. -/
theorem translate_high {L Q A d q : ℕ} {α : ℝ} (h : Outside L Q A α)
    (hd : 0<d) (hdL : d≤L) (hq : 0<q) (hA : 0<A) (j b : ℤ)
    (ha : |α+(j:ℝ)/d-(b:ℝ)/q|≤1/((q:ℝ)*A)) : Q<q := by
  by_contra! hlow
  have hD:(0:ℝ)<d:=by exact_mod_cast hd
  have hQ:(0:ℝ)<q:=by exact_mod_cast hq
  have hA':(0:ℝ)<A:=by exact_mod_cast hA
  have hq₁:(1:ℝ)≤q:=by exact_mod_cast hq
  have hx:=h (d*q) (Nat.mul_pos hd hq) (Nat.mul_le_mul hdL hlow) (b*d-j*q)
  have he: α+(j:ℝ)/d-(b:ℝ)/q=α-(((b*(d:ℤ)-j*(q:ℤ):ℤ):ℝ)/(d*q:ℕ)) := by
    push_cast;field_simp;ring
  rw [he] at ha
  apply (not_lt_of_ge ha) (lt_of_le_of_lt _ hx)
  rw [←div_div];apply div_le_div_of_nonneg_right _ hA'.le;apply le_min
  · exact (div_le_iff₀ hQ).mpr (by simpa using hq₁)
  · push_cast;rw [div_le_div_iff₀ hQ (mul_pos hD hQ)];
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdL : (d:ℝ)≤L) hQ.le

/-- Local frequency cell energy of a finite linear combination. In the presieve
application each residue of a modulus `d` contributes mass `1/d`, so the number
of additive phases inside a modulus causes no additional loss. -/
theorem combination_energy {ι : Type*} (s : Finset ι) (c : ι→ℂ) (f : ι→ℝ→ℂ)
    (l u E : ℝ) (hlu:l≤u) (hf:∀ i∈s,Continuous (f i))
    (he:∀ i∈s,(∫ x in l..u,‖f i x‖^2)≤E) :
    (∫ x in l..u,‖∑i∈s,c i*f i x‖^2)≤(∑i∈s,‖c i‖)^2*E := by
  classical
  let A:=∑i∈s,‖c i‖
  have hA:0≤A:=sum_nonneg (fun _ _=>norm_nonneg _)
  have hF:Continuous (fun x=>∑i∈s,c i*f i x):=continuous_finsetSum _ (fun i hi=>continuous_const.mul (hf i hi))
  have hZ (i : ι) (hi:i∈s) : Continuous (fun x=>‖c i‖*‖f i x‖^2):=continuous_const.mul ((hf i hi).norm.pow 2)
  have hB:Continuous (fun x=>A*∑i∈s,‖c i‖*‖f i x‖^2):=continuous_const.mul (continuous_finsetSum _ hZ)
  have point (x:ℝ):‖∑i∈s,c i*f i x‖^2≤A*∑i∈s,‖c i‖*‖f i x‖^2 := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans
    simp only [norm_mul]
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun i _=>norm_nonneg (c i)) (fun i _=>mul_nonneg (norm_nonneg _) (sq_nonneg _))
    intro i _;exact le_of_eq (by ring)
  apply (intervalIntegral.integral_mono_on hlu ((hF.norm.pow 2).intervalIntegrable _ _) (hB.intervalIntegrable _ _) (fun x _=>point x)).trans
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum (fun i hi=>(hZ i hi).intervalIntegrable ..)]
  simp_rw [intervalIntegral.integral_const_mul]
  calc A*(∑i∈s,‖c i‖*(∫x in l..u,‖f i x‖^2))≤A*(∑i∈s,‖c i‖*E) := mul_le_mul_of_nonneg_left (sum_le_sum (fun i hi=>mul_le_mul_of_nonneg_left (he i hi) (norm_nonneg _))) hA
       _ = _ := by rw [←sum_mul];dsimp [A];ring

/-- Total variation of the actual four-residue presieve expansion before its
common Mertens normalization. The representative of each additive character need
only have norm one, and the original beta coefficients may have either sign. -/
theorem divisor_phase_mass (D:ℕ) (w μ : ℕ→ℂ) (E : Finset ℕ) (hE : E.card=4)
    (hEp:∀e∈E,0<e) (hw:∀d,‖w d‖≤1) (hμ:∀e∈E,‖μ e‖≤1)
    (z:ℕ→ℕ→ℕ→ℂ) (hz:∀d e j,‖z d e j‖≤1) :
    (∑d∈Icc 1 D,∑e∈E,∑j∈range (d.lcm e),‖w d*μ e*z d e j‖/(d.lcm e:ℝ)) ≤ 4*(D:ℝ) := by
  have row (d:ℕ) (hd:d∈Icc 1 D) (e:ℕ) (he:e∈E) :
      (∑j∈range (d.lcm e),‖w d*μ e*z d e j‖/(d.lcm e:ℝ))≤1 := by
    have hv:(0:ℝ)<d.lcm e:=by exact_mod_cast Nat.lcm_pos (mem_Icc.mp hd).1 (hEp e he)
    apply (sum_le_sum (g:=fun _ => 1/(d.lcm e:ℝ)) ?_).trans_eq
    · simp only [sum_const,card_range,nsmul_eq_mul];field_simp
    · intro j _;apply div_le_div_of_nonneg_right _ hv.le; rw [norm_mul,norm_mul]
      exact mul_le_one₀ (mul_le_one₀ (hw d) (norm_nonneg _) (hμ e he)) (norm_nonneg _) (hz ..)
  apply (sum_le_sum fun d hd=>sum_le_sum fun e he=>row d hd e he).trans_eq
  simp only [sum_const,nsmul_eq_mul,mul_one,hE,Nat.card_Icc];simp;ring

#print axioms divisor_phase_mass
#print axioms translate_high
#print axioms combination_energy
end ChenBetaDeepCells
