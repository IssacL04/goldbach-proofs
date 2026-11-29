import Conjectures.Goldbach.ChenShortTargetGlobal
import Conjectures.Goldbach.ChenCoprimeShiftProducts

namespace Conjectures.Goldbach.ChenWindow
open Finset Filter

/-- The same exceptional set of starts works for all lengths, down to the
square-root length in the frozen target. Every start works at near-full lengths. -/
theorem chen_uniform_long_and_regular_short :
    ∃ η C : ℝ,0<η ∧ η<1 ∧ 0<C ∧ ∀ᶠ X : ℕ in atTop,∃ D⊆Icc X (2*X),
      (D.card:ℝ)≤C*(X:ℝ)^(1-η/2) ∧ ∀ y∈Icc X (2*X),∀ H : ℕ,0<H → H≤y →
        (y∉D ∨ (X:ℝ)^(1-η/2)≤H) → ((exceptions y H).card:ℝ)≤(H:ℝ)^(1-η/4) := by
  classical
  obtain ⟨η,C,hη,hη',hC,T,h⟩ := Conjectures.Goldbach.ChenCoprimeShiftProducts
  obtain ⟨A,hA,hs⟩ := chen_uniform_long_and_regular_short_of_dyadic η hη hη'
    (chen_dyadic_of_coprime_shifts η C hC T h)
  exact ⟨η,A,hη,hη',hA,hs⟩

#print axioms chen_uniform_long_and_regular_short
end Conjectures.Goldbach.ChenWindow
