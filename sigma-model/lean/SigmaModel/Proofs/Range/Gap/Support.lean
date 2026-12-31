module

public import SigmaModel.Statements.Range.Spectral
public import SigmaModel.Proofs.Range.Gap.Variance
public import SigmaModel.Proofs.Range.Gap.Constants
public import SigmaModel.Proofs.Range.Gap.SpectralGap

/-!
# RelaxGapSupport (P2:L6351, L6576)

Constants have zero gradient. On their orthogonal complement the gap gives
the form Poincaré inequality, so the spectral projection below the gap
vanishes there.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel

theorem RelaxGapSupport.proof : RelaxGapSupport.Stmt := by
  intro ι _ _ _ n μ _ P hP g hg hgap f hf
  unfold RelaxSpectralSupport
  apply Bg.HeatCalculus.spectral_support_of_poincare hP
    (RelaxGap.const_mem_graph (μ := μ) 1) hg
  · intro p hp hc
    rw [RelaxGap.inner_one_eq_integral] at hc
    exact RelaxGap.poincare_of_gap hgap hp hc
  · rwa [RelaxGap.inner_one_eq_integral]

end SigmaModel
