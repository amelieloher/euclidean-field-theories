module

public import Phi44.Proofs.S12.Metric.TunedNativeData
import Phi44.Proofs.S8b.Shoot.Admissible

/-!
# The level data retained from the tuned window

The native steps need both the small size for the cubic derivative
and the enlarged common size for the conditional law and shift.
-/

open Filter MeasureTheory Matrix Real

namespace Phi44.Proofs

/-- Tuned admissibility at both sizes, with the sharper zero-field
precision bound retained separately from admissibility. -/
public structure MetricWindowLevel (K : AdmConstants) (b j N : ℕ) [NeZero b] [NeZero N]
    (H : TorusField N → ℝ) (ν t A g gj C : ℝ) : Prop where
  coupling : 0 < gj ∧ gj ≤ 2 * g
  admissible : IsAdmissible K b j N (A * √gj) H
  common : IsAdmissible K b j N (A * √(2 * g)) H
  base : AdmBase K b j N (A * √(2 * g)) H ν t
  precision : ∀ x y, |hessian H 0 x y - (refCov b j N ν t)⁻¹ x y| ≤
    C * gj * env K.ϱ' 1 ![x, y]

/-- Make the common size at any level, including the terminal level. -/
public theorem metric_window_level {b j N : ℕ} [NeZero b] [NeZero N] {K : AdmConstants}
    {H : TorusField N → ℝ} {ν t A g gj C : ℝ}
    (hA : 0 ≤ A) (hΛ : 0 ≤ K.Λ') (hς : 0 ≤ K.ς)
    (hsmall : A * √(2 * g) ≤ 1) (hg : 0 < gj ∧ gj ≤ 2 * g)
    (hH : IsAdmissible K b j N (A * √gj) H)
    (hbase : AdmBase K b j N (A * √gj) H ν t)
    (hprecision : ∀ x y, |hessian H 0 x y - (refCov b j N ν t)⁻¹ x y| ≤
      C * gj * env K.ϱ' 1 ![x, y]) : MetricWindowLevel K b j N H ν t A g gj C := by
  have hs : A * √gj ≤ A * √(2 * g) := mul_le_mul_of_nonneg_left (sqrt_le_sqrt hg.2) hA
  exact ⟨hg, hH, shooting_admissible_size_mono hH hs hsmall hΛ hς,
    metric_admBase_size_mono hH.1.1.le hs hbase, hprecision⟩

/-- The window information is unchanged under a change of side by
equality, so the same parameters apply on each native step. -/
public theorem metric_window_transport {b j N N' : ℕ} [NeZero b] [NeZero N] [NeZero N']
    {K : AdmConstants} {H : TorusField N → ℝ} {ν t A g gj C : ℝ} (h : N = N')
    (hH : MetricWindowLevel K b j N H ν t A g gj C) :
    MetricWindowLevel K b j N' (transportEnergy h H) ν t A g gj C := by
  subst N'
  exact hH

/-- Scheduled mass and the enlarged window give step admissibility
at the common size. -/
public theorem metric_window_step {b j N : ℕ} [NeZero b] [NeZero N] {K : AdmConstants}
    {H : TorusField N → ℝ} {ν t A g gj C : ℝ}
    (hH : MetricWindowLevel K b j N H ν t A g gj C)
    (ht : t ≤ K.θ / (b : ℝ) ^ 2) :
    IsStepAdmissible K b j N (A * √(2 * g)) H :=
  ⟨hH.common, ν, t, ht, hH.base⟩

end Phi44.Proofs
