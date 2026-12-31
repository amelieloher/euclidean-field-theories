module

public import Phi44.Proofs.P1.OU.BracketReplacement
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Weighted replacement of the stationary bracket

The pointwise square replacement in paper line 4985 can be summed against
the nonnegative weights in (e.ΘR) and then centered.
-/

open Filter MeasureTheory

namespace Phi44.Proofs

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem ou_sqNorm_integrable {u : Ω → ℂ} (hu : MemLp u 2 μ) :
    Integrable (fun φ => ‖u φ‖ ^ 2) μ := by
  simp only [pow_two]
  change Integrable ((fun x => ‖u x‖) * fun x => ‖u x‖) μ
  exact hu.norm.integrable_mul hu.norm

/-- Uniform per-site `L²` replacement error gives a centered `L¹` error
proportional to the sum of the weights. -/
public theorem ou_weighted_bracket_centered_le [IsProbabilityMeasure μ]
    (J : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ J, 0 ≤ w i)
    (u v : ι → Ω → ℂ) (hu : ∀ i ∈ J, MemLp (u i) 2 μ) (hv : ∀ i ∈ J, MemLp (v i) 2 μ)
    {ε : ℝ} (hε : 0 ≤ ε) (hU : ∀ i ∈ J, lpNorm (u i) 2 μ ≤ 1)
    (hUV : ∀ i ∈ J, lpNorm (u i - v i) 2 μ ≤ ε) :
    let X := fun φ => ∑ i ∈ J, w i * ‖u i φ‖ ^ 2
    let Y := fun φ => ∑ i ∈ J, w i * ‖v i φ‖ ^ 2
    (∫ φ, |X φ - ∫ ψ, X ψ ∂μ| ∂μ) ≤
      (∫ φ, |Y φ - ∫ ψ, Y ψ ∂μ| ∂μ) + (2 * ε * (2 + ε)) * ∑ i ∈ J, w i := by
  intro X Y
  have hX : Integrable X μ := integrable_finsetSum J fun i hi => (ou_sqNorm_integrable (hu i hi)).const_mul _
  have hY : Integrable Y μ := integrable_finsetSum J fun i hi => (ou_sqNorm_integrable (hv i hi)).const_mul _
  have hI (i : ι) (hi : i ∈ J) : Integrable (fun φ => w i * |‖u i φ‖ ^ 2 - ‖v i φ‖ ^ 2|) μ :=
    ((ou_sqNorm_integrable (hu i hi)).sub (ou_sqNorm_integrable (hv i hi))).abs.const_mul _
  have hE : (∫ φ, |X φ - Y φ| ∂μ) ≤ (ε * (2 + ε)) * ∑ i ∈ J, w i := by
    calc
      _ ≤ ∫ φ, ∑ i ∈ J, w i * |‖u i φ‖ ^ 2 - ‖v i φ‖ ^ 2| ∂μ := by
        refine integral_mono (hX.sub hY).abs (integrable_finsetSum J hI) fun φ => ?_
        change |(∑ i ∈ J, w i * ‖u i φ‖ ^ 2) - ∑ i ∈ J, w i * ‖v i φ‖ ^ 2| ≤ _
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        exact Finset.sum_congr rfl fun i hi => by rw [← mul_sub, abs_mul, abs_of_nonneg (hw i hi)]
      _ = ∑ i ∈ J, w i * ∫ φ, |‖u i φ‖ ^ 2 - ‖v i φ‖ ^ 2| ∂μ := by
        rw [integral_finsetSum J hI]
        simp only [integral_const_mul]
      _ ≤ _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i hi => (mul_le_mul_of_nonneg_left
          (ou_bracket_sq_replacement (hu i hi) (hv i hi) hε (hU i hi) (hUV i hi))
          (hw i hi)).trans_eq (mul_comm _ _)
  have he := ou_centered_L1_le hX hY
  linarith only [he, hE]

end Phi44.Proofs
