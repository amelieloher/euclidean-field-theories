module

public import SigmaModel.Proofs.Step.WindowRetained.GaussianEnvelope
public import SigmaModel.Proofs.Step.WindowRetained.CovarianceJets
public import SigmaModel.Proofs.Step.Contraction.JetSums

/-! From an integrated jet of the integrand difference to the difference of
the Gaussian means, LowWindowRetainedBound, L2036–L2048. -/

public section

namespace SigmaModel.WindowRetained

open MeasureTheory

variable {Ω G : Type} [MeasurableSpace Ω] [AddCommGroup G] {n r : ℕ}
  {T : Periods G} {u : ℝ} {o : G} {E : Finset (EdgeOf G)}

/-- The integral identity is only needed at the tested configurations. -/
theorem integral_difference_jet (μ : Measure Ω) (f g : Config G n → Ω → ℝ)
    (hu : 0 < u) (R : ℝ)
    (h : T.SmoothLe r u o E (fun V => ∫ z, f V z - g V z ∂μ) R)
    (hf : ∀ V, (∀ e ∈ E, ‖T.diff V e‖ < 4*u) → Integrable (f V) μ)
    (hg : ∀ V, (∀ e ∈ E, ‖T.diff V e‖ < 4*u) → Integrable (g V) μ) :
    T.SmoothLe r u o E (fun V => (∫ z, f V z ∂μ) - ∫ z, g V z ∂μ) R :=
  Tools.smoothLe_congr_test hu h (fun V hV => integral_sub (hf V hV) (hg V hV))

end SigmaModel.WindowRetained
