module

public import KPZ.Proofs.Sec08.RemovalEvents.Chain
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# One removal compares event probabilities (Step 6 of Lemma 8.5)

Step 6 of the proof of Lemma 8.5. If `μ₁(𝒜) = ∫_𝒜 Ξ dμ₀`, where `Ξ` depends only on the first
coordinate, `Ξ ∈ (0, ∞)` almost surely, the first marginal of `μ₀` is `P`, and
`E[Ξ² + Ξ^{-1}] ≤ C`, then Cauchy–Schwarz gives `μ₁(𝒜)² ≤ C μ₀(𝒜)` and `μ₀(𝒜)² ≤ C μ₁(𝒜)`, the
second one by writing `1 = Ξ^{-1/2} Ξ^{1/2}`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace KPZ.RemovalEvents

/-- The two one-step comparisons of event probabilities. -/
theorem step_bounds {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] (P : Measure Ω)
    (μ₀ μ₁ : Measure (Ω × Y)) {r : Ω → ℝ≥0∞} (hr : Measurable r) {A : Set (Ω × Y)}
    (hA : MeasurableSet A)
    (hmarg : μ₀.map Prod.fst = P)
    (hpos : ∀ᵐ ω ∂P, r ω ≠ 0 ∧ r ω ≠ ⊤) (hchange : μ₁ A = ∫⁻ p in A, r p.1 ∂μ₀)
    {C : ℝ≥0∞} (hC : ∫⁻ ω, (r ω ^ (2 : ℝ) + r ω ^ (-1 : ℝ)) ∂P ≤ C) :
    μ₁ A ^ 2 ≤ C * μ₀ A ∧ μ₀ A ^ 2 ≤ C * μ₁ A := by
  have hrf : Measurable fun p : Ω × Y => r p.1 := hr.comp measurable_fst
  have h1A : Measurable (A.indicator (1 : Ω × Y → ℝ≥0∞)) := measurable_one.indicator hA
  have hI2 : ∫⁻ ω, r ω ^ (2 : ℝ) ∂P ≤ C :=
    le_trans (lintegral_mono fun ω => le_self_add) hC
  have hI1 : ∫⁻ ω, r ω ^ (-1 : ℝ) ∂P ≤ C :=
    le_trans (lintegral_mono fun ω => le_add_self) hC
  have hμA : μ₀ A = ∫⁻ p, A.indicator 1 p ∂μ₀ := by
    rw [lintegral_indicator_one hA]
  have hind2 : ∀ p : Ω × Y, A.indicator (1 : Ω × Y → ℝ≥0∞) p ^ 2 = A.indicator 1 p := by
    intro p
    by_cases hp : p ∈ A <;> simp [hp]
  have hμ₁ : μ₁ A = ∫⁻ p, r p.1 * A.indicator 1 p ∂μ₀ := by
    rw [hchange, ← lintegral_indicator hA]
    refine lintegral_congr fun p => ?_
    by_cases hp : p ∈ A <;> simp [hp]
  constructor
  · rw [hμ₁]
    refine (sq_lintegral_mul_le μ₀ hrf.aemeasurable h1A.aemeasurable).trans ?_
    simp only [hind2]
    rw [← hμA]
    gcongr
    calc ∫⁻ p, r p.1 ^ 2 ∂μ₀ = ∫⁻ ω, r ω ^ 2 ∂P := by rw [← hmarg, lintegral_map (hr.pow_const 2) measurable_fst]
      _ = ∫⁻ ω, r ω ^ (2 : ℝ) ∂P := by simp only [ENNReal.rpow_two]
      _ ≤ C := hI2
  · have hae : ∀ᵐ p ∂μ₀, r p.1 ≠ 0 ∧ r p.1 ≠ ⊤ :=
      ae_of_ae_map measurable_fst.aemeasurable (hmarg ▸ hpos)
    let u : Ω × Y → ℝ≥0∞ := fun p => r p.1 ^ (-2⁻¹ : ℝ)
    let w : Ω × Y → ℝ≥0∞ := fun p => r p.1 ^ (2⁻¹ : ℝ) * A.indicator 1 p
    have huw : μ₀ A = ∫⁻ p, u p * w p ∂μ₀ := by
      rw [hμA]
      refine lintegral_congr_ae (hae.mono fun p hp => ?_)
      simp only [u, w]
      rw [← mul_assoc, ← ENNReal.rpow_add _ _ hp.1 hp.2]
      simp
    have hu : Measurable u := hrf.pow_const _
    have hw : Measurable w := (hrf.pow_const _).mul h1A
    have hu2 : ∫⁻ p, u p ^ 2 ∂μ₀ ≤ C := by
      calc ∫⁻ p, u p ^ 2 ∂μ₀ = ∫⁻ ω, r ω ^ (-1 : ℝ) ∂P := by
            rw [← hmarg, lintegral_map (hr.pow_const _) measurable_fst]
            refine lintegral_congr fun p => ?_
            simp only [u]
            rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
            norm_num
        _ ≤ C := hI1
    have hw2 : ∫⁻ p, w p ^ 2 ∂μ₀ = μ₁ A := by
      rw [hμ₁]
      refine lintegral_congr fun p => ?_
      simp only [w, mul_pow, hind2]
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    rw [huw, ← hw2, mul_comm C]
    exact (sq_lintegral_mul_le μ₀ hu.aemeasurable hw.aemeasurable).trans
      (by rw [mul_comm]; gcongr)

end KPZ.RemovalEvents
