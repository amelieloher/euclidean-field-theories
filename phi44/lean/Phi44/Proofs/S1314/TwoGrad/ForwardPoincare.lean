module

public import Phi44.Defs.S12.Forward
import Phi44.Proofs.S1314.TwoGrad.ForwardCov
import Phi44.Proofs.S1314.TwoGrad.GaussPi

/-!
# Gaussian Poincaré for the conditional law of a coarse field

The covariance estimate for the forward observations gives a constant
uniform in the observation level in the bound at paper line 5313.
-/

open MeasureTheory
open scoped Matrix

namespace Phi44.Proofs.TwoGrad

/-- Gaussian Poincaré in the forward law given the spins.
The covariance bound also works when conditioning on an intermediate level. -/
public theorem forward_poincare (C : ObservationChain) (hb : Odd C.b) (hb₂ : 2 ≤ C.b)
    (e d : ℕ) (h : e + d ≤ C.M + 1) (φ : TorusField (C.extSide e))
    (f : TorusField (C.extSide (e + d)) → ℂ) (hf : ContDiff ℝ 1 f)
    {K : ℝ} (hK : 0 ≤ K) (hval : ∀ ψ, ‖f ψ‖ ≤ K)
    (hgrad : ∀ ψ, ∑ i, ‖partialAt f i ψ‖ ^ 2 ≤ K ^ 2) :
    let ν := C.forwardLaw e d h φ
    (∫ ψ, ‖f ψ - C.condExpDown e d h f φ‖ ^ 2 ∂ν) ≤
      (Real.pi ^ 2 / 4) * ∫ ψ, ∑ i, ‖partialAt f i ψ‖ ^ 2 ∂ν := by
  obtain ⟨S, hS, hSle, hLaw⟩ := forwardLaw_cov_le C hb hb₂ e d h
  have hp := gauss_poincare_pi_complex (C.meanMap e d h *ᵥ φ) hS
    (by norm_num : (0 : ℝ) ≤ 2) hSle hf hK hval hgrad
  dsimp only [ObservationChain.condExpDown]
  rw [hLaw]
  rw [show (Real.pi ^ 2 / 4) = (Real.pi ^ 2 / 8 * 2) by ring]
  exact hp

end Phi44.Proofs.TwoGrad
