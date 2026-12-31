module

public import Phi44.Defs.P1.GaussianCoupling
public import Phi44.Defs.P1.Continuum

/-!
# Sanity lemmas for the definitions of `Phi44.P1`

* `not_isCenteredGaussianField_neg_one`: the counterexample, the point mass at `0` with the
  "covariance" `K ≡ −1`, is excluded by `IsCenteredGaussianField`.
* `rescaledDual_of_isSobolevDualElement`: when the pairing with `Φ_R` is an element of `H^{-s}(Q)`, `rescaledDual` is that
  pairing (not its junk default).
* `freeState_eq_of_tendsto` (in `Phi44.Defs.P1.Gibbs`): the free state is the weak limit of the box Gibbs measures.
-/

@[expose] public section

open MeasureTheory

namespace Phi44

/-- `δ₀` with `K ≡ −1` is not a centred Gaussian field: the quadratic form of `K` at `v = 1_{0}` is `−1 < 0`. -/
theorem not_isCenteredGaussianField_neg_one :
    ¬ IsCenteredGaussianField (Measure.dirac (0 : Field)) (fun _ _ => -1) := by
  rintro ⟨-, -, h⟩
  have h0 := (h (Finsupp.single 0 1)).1
  simp [gaussianQuadratic, Finsupp.sum_single_index] at h0
  norm_num at h0

theorem rescaledDual_of_isSobolevDualElement {s R : ℝ} {Q : Set (Fin 4 → ℝ)} {φ : Field}
    (h : IsSobolevDualElement s (rescaledPairing R Q φ)) :
    evalDual (rescaledDual s R Q φ) = rescaledPairing R Q φ := by
  simp [rescaledDual, evalDual, h]

end Phi44
