module

public import SigmaModel.Defs.Drift.Expansion

/-!
# x.s67.expansion, L2204–2212 and L2458–2497

The input coefficient relations `DriftExpansion` require only a right asymptotic
expansion. The relation applies to the logarithms of the integrals when the
integrals are shown positive.
-/

@[expose] public section

namespace SigmaModel

/-- Uniqueness and substitution of the inverse coupling, L2486–2491. -/
def DriftExpansion.Stmt : Prop :=
  (∀ (f : ℝ → ℝ) (l c a b l' c' a' b' : ℝ),
    DriftExpansion f l c a b → DriftExpansion f l' c' a' b' →
      l = l' ∧ c = c' ∧ a = a' ∧ b = b') ∧
  ∀ (f : ℝ → ℝ) (l c a b α ζ : ℝ), DriftExpansion f l c a b →
    DriftExpansion (fun t => f (t / driftCoupling α ζ t)) l c
      (a - l * α) (b - a * α - l * (ζ - α ^ 2 / 2))

end SigmaModel
