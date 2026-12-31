module

public import SigmaModel.Statements.Bg.Sphere.Harmonics

/-!
# b.harmonic-trace, P2:L5139–5157

Use the homogeneous Bg.spinHarmonic, including rank zero. The normalized
harmonic in the Dynamics file is normalized separately at each input
and is therefore used only on the unit sphere.
-/

@[expose] public section

open scoped InnerProductSpace

namespace SigmaModel

/-- Fischer decomposition in the homogeneous tensor carrier. The coefficient
bound is in the Euclidean tensor norm, equivalent to monomial coefficient norms
in fixed degree. No coefficient depends on the evaluation point. -/
def HarmonicTraceDecomposition.Stmt : Prop :=
  ∀ (n r : ℕ), 3 ≤ n → ∃ C : ℝ, 0 < C ∧
    ∀ (P : (l : ℕ) → Bg.SpinTensor n l →L[ℝ] Bg.SpinTensor n l)
      (c : ℕ → ℝ), (∀ l ≤ r, Bg.IsSpinHarmonic (P l) (c l)) →
    ∀ T : Bg.SpinTensor n r,
      ∃ B : (s : Fin (r / 2 + 1)) → Bg.SpinTensor n (r - 2 * s.val),
        (∀ s, ‖B s‖ ≤ C * ‖T‖) ∧
        ∀ z : Amb n, inner ℝ T (Bg.spinPower r z) =
          ∑ s : Fin (r / 2 + 1), ‖z‖ ^ (2 * s.val) *
            inner ℝ (B s) (Bg.spinHarmonic (P (r - 2 * s.val)) (c (r - 2 * s.val)) z)

end SigmaModel
