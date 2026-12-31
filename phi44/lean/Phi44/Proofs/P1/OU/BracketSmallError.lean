module

public import Phi44.Proofs.P1.OU.BracketAssemblyBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Small-error form of bracket assembly

At a bounded coefficient energy, the mean and three comparison
errors can all be made small using a single positive tolerance.
-/

open Filter MeasureTheory Topology

namespace Phi44.Proofs

/-- A common tolerance suffices for the complex gradient distance,
comparison imaginary energy, and mean and concentration errors. -/
public theorem ou_real_bracket_small_error {C ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, δ ≤ 1 ∧
      ∀ {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype κ] [IsProbabilityMeasure μ],
      ∀ (U W : Ω → κ → ℂ),
      (∀ i, MemLp (fun φ => U φ i) 2 μ) → (∀ i, MemLp (fun φ => W φ i) 2 μ) → ∀ c : ℝ,
      (∫ φ, ∑ i, ‖U φ i‖ ^ 2 ∂μ) ≤ C →
      (∫ φ, ∑ i, ‖U φ i - W φ i‖ ^ 2 ∂μ) ≤ δ →
      (∫ φ, ∑ i, ‖W φ i - ((W φ i).re : ℂ)‖ ^ 2 ∂μ) ≤ δ →
      (∫ φ, |(∑ i, ‖W φ i‖ ^ 2) - ∫ ψ, ∑ i, ‖W ψ i‖ ^ 2 ∂μ| ∂μ) ≤ δ →
      |(∫ φ, ∑ i, ‖U φ i‖ ^ 2 ∂μ) - c| ≤ δ →
      (∫ φ, |(∑ i, (U φ i).re ^ 2) - c| ∂μ) < ε := by
  let A := Real.sqrt C + Real.sqrt (2 * C + 2)
  let f := fun δ : ℝ => 6 * δ + 2 * (Real.sqrt δ * A)
  have f0 : f 0 = 0 := by simp [f]
  have hCf : Continuous f := by unfold f; fun_prop
  obtain ⟨d, hd, hF⟩ := Metric.continuousAt_iff.mp hCf.continuousAt ε hε
  let δ := min 1 (d / 2)
  have hδ : 0 < δ := lt_min zero_lt_one (half_pos hd)
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδε : f δ < ε := by
    have hh : dist δ 0 < d := by
      rw [dist_zero_right, Real.norm_of_nonneg hδ.le]
      exact (min_le_right _ _).trans_lt (half_lt_self hd)
    exact (le_abs_self (f δ)).trans_lt (by simpa only [Real.dist_eq, f0, sub_zero] using hF hh)
  refine ⟨δ, hδ, hδ₁, ?_⟩
  intro Ω κ _ μ _ _ U W hU hW c hEnergy hDist hIm hConc hMean
  have hWenergy : (∫ φ, ∑ i, ‖W φ i‖ ^ 2 ∂μ) ≤ 2 * C + 2 := by
    have hh := ou_gradient_energy_triangle_le W U (fun _ _ => 0) hW hU (fun _ => MemLp.zero)
    simp only [sub_zero] at hh
    have he : (∫ φ, ∑ i, ‖W φ i - U φ i‖ ^ 2 ∂μ) =
        ∫ φ, ∑ i, ‖U φ i - W φ i‖ ^ 2 ∂μ := by simp_rw [norm_sub_rev]
    linarith only [hh, he, hEnergy, hDist, hδ₁]
  have hsqrt := mul_le_mul (Real.sqrt_le_sqrt hDist)
    (add_le_add (Real.sqrt_le_sqrt hEnergy) (Real.sqrt_le_sqrt hWenergy))
    (by positivity) (Real.sqrt_nonneg δ)
  have h := ou_real_bracket_assembly U W hU hW c
  dsimp only at h
  refine h.trans_lt (?_ : _ < ε)
  refine lt_of_le_of_lt ?_ hδε
  dsimp only [f, A]
  linarith only [hDist, hIm, hConc, hMean, hsqrt]

end Phi44.Proofs
