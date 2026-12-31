module

public import Phi44.Proofs.S12.Metric.MeanProfiles
public import Phi44.Proofs.S12.Metric.InductionConstants

/-!
# Absorbing the mean error in the transported form induction

Substituting the joint moment scales into the mean recursion of paper
line 3973 gives a coefficient with three terms, of degrees zero, one,
and two in the induction prefactor.
-/

open Filter MeasureTheory Finset Matrix Real
open scoped Matrix

namespace Phi44.Proofs

/-- Two powers of the fine coupling in the mean recursion. -/
@[expose] public noncomputable def metric_mean_cost (b p e u w s kΓ kH kJ kQ K : ℝ) : ℝ :=
  (b ^ 2)⁻¹ * (2 * kJ * kQ * (kΓ * (kH * kJ + s * e)) + (e ^ 2 * u * K + 2 * p * w * e * K ^ 2))

/-- Absorb the mean coefficient at the cost of the new summand in
the induction's accumulated error. -/
public theorem metric_mean_cost_le {b p e u w s kΓ kH kJ kQ K g : ℝ}
    (hp : 0 ≤ p) (he : 0 ≤ e) (hu : 0 ≤ u) (hw : 0 ≤ w) (hs : 0 ≤ s)
    (hΓ : 0 ≤ kΓ) (hH : 0 ≤ kH) (hJ : 0 ≤ kJ) (hQ : 0 ≤ kQ)
    (hK : 1 ≤ K) (hfit : metric_mean_cost b p e u w s kΓ kH kJ kQ 1 ≤ K) :
    (b ^ 2)⁻¹ * (2 * kJ * kQ * (kΓ * ((kH * g ^ 2) * kJ + (s * g) * (e * g))) +
      ((e * g) ^ 2 * (u * K) + 2 * p * (w * (K ^ 2 * g)) * (e * g))) ≤ K ^ 3 * g ^ 2 := by
  let A := (b ^ 2)⁻¹ * (2 * kJ * kQ * (kΓ * (kH * kJ + s * e)))
  let B := (b ^ 2)⁻¹ * (e ^ 2 * u)
  let C := (b ^ 2)⁻¹ * (2 * p * w * e)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have h₀ : A + B + C ≤ K := by
    refine le_trans (le_of_eq ?_) hfit
    unfold A B C metric_mean_cost
    ring
  have h₁ := metric_mean_absorb hA hB hK h₀ (g := g)
  convert h₁ using 1
  unfold A B C
  ring

end Phi44.Proofs
