module

public import SigmaModel.Proofs.Step.WindowRetained.CovarianceJets

/-! The absolute connected jet estimate used before discarding long supports,
LowWindowRetainedBound, L2050–L2060. -/

public section

namespace SigmaModel.WindowRetained

open MeasureTheory

variable {Ω G : Type} [MeasurableSpace Ω] [AddCommGroup G]
  {n r : ℕ} {T : Periods G} {u : ℝ} {o : G} {E : Finset (EdgeOf G)}

theorem covariance_jet_bound (μ : Measure Ω) (f g : Config G n → Ω → ℝ)
    (A B J : ℝ) (hu : 0 < u)
    (hf : T.SmoothLe r u o E (fun V => ∫ z, f V z ∂μ) A)
    (hg : T.SmoothLe r u o E (fun V => ∫ z, g V z ∂μ) B)
    (hj : T.SmoothLe r u o E (fun V => ∫ z, f V z*g V z ∂μ) J) :
    T.SmoothLe r u o E (fun V => integralCovariance μ (f V) (g V))
      (J + (r+1:ℝ)^(r+3)*(r.factorial:ℝ)*A*B) :=
  smoothLe_sub hj (smoothLe_mul hu hf hg)

end SigmaModel.WindowRetained
