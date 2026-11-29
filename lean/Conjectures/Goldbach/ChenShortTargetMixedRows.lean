import Conjectures.Goldbach.ChenShortTargetUnbalanced

/-!
# Distinct targets counted by four sifted linear forms

The small and large summands can be selected by different conditions. The upper
sieve only uses their four local divisibility conditions and the target residue.
-/

namespace Conjectures.Goldbach.ChenWindow

open Finset Filter
open scoped BigOperators Classical

/-- A lower bound on the total number of prescribed pairs gives a uniform lower
bound for the number of their distinct sums in every admissible target window. -/
theorem chen_mixed_distinct_of_total_pairs : ∃ C : ℝ, 0<C ∧ ∀ᶠ Y : ℕ in atTop,
    ∀ X H : ℕ, Y≤X → X≤H^2 → H≤X → ∀ (P : Finset ℕ) (Q : ℕ→Finset ℕ),
      (∀p∈P,∀q∈Q p,p+q∈Icc X (X+H) ∧ ChenSievedRow Y (p+q) q) →
      ∀ a : ℝ, 0<a → a*(Y:ℝ)*H≤((∑p∈P,(Q p).card):ℝ)*(Real.log (Y:ℝ))^4 →
      a^2/C*(H:ℝ)≤(((Icc X (X+H)).filter
        (fun n=>∃ p∈P,∃ q∈Q p,p+q=n)).card:ℝ) := by
  classical
  obtain ⟨C,hC,h⟩ := chen_two_scale_distinct_of_rough_mass
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with Y hY
  intro X H hYX hH hHX P Q hPQ a ha hmass
  let R := chenTwoScalePairRow P Q Y
  have hrow (n : ℕ) (_ : n∈Icc X (X+H)) (q : ℕ) (hq : q∈R n) : ChenSievedRow Y n q := by
    obtain ⟨p,hp,hm,he⟩ := chen_two_scale_pair_row_source hq
    rw [← he]
    exact (hPQ p hp q hm).2
  have hpair := chen_two_scale_pair_rows_count P Q Y X H (fun p hp q hq =>
    ⟨(hPQ p hp q hq).1,(hPQ p hp q hq).2.1⟩)
  have hcast : (∑p∈P, ((Q p).card:ℝ)) = ∑n∈Icc X (X+H), ((R n).card:ℝ) := by exact_mod_cast hpair
  have hm : a*(Y:ℝ)*H ≤ ∑n∈Icc X (X+H),((R n).card:ℝ)*(Real.log (Y:ℝ))^4 := by
    rw [←sum_mul, ← hcast]
    simpa only [Nat.cast_sum] using hmass
  apply (hY X H hYX hH hHX R hrow a ha hm).trans
  apply Nat.cast_le.mpr (card_le_card ?_)
  intro n hn
  obtain ⟨hi,q,hq⟩ := mem_filter.mp hn
  obtain ⟨p,hp,hq,he⟩ := chen_two_scale_pair_row_source hq
  exact mem_filter.mpr ⟨hi,p,hp,q,hq,he⟩

end Conjectures.Goldbach.ChenWindow
