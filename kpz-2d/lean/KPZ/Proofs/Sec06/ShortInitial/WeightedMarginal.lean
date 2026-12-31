module

public import KPZ.Defs.Observations
import KPZ.Proofs.Foundations.TorusMeasures.WeightedKernel
import KPZ.Proofs.Foundations.TorusMeasures.MeasurableIntegral
import Mathlib.Probability.Kernel.Integral
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral

/-! Weighted position marginals used in Step 6 of Theorem 6.4. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.ShortInitial

public theorem exists_weightedMarginal {m n : ℕ}
    (p : (Fin m → Plane) → (Fin n → Plane)) (hp : Measurable p)
    (ν : SignedMeasure (Fin m → Plane)) (w : (Fin m → Plane) → ℝ)
    (hw : Measurable w) {M : ℝ} (hM : ∀ X, |w X| ≤ M) :
    ∃ σ : SignedMeasure (Fin n → Plane),
      (∀ f : (Fin n → Plane) → ℝ, Measurable f → (∃ F : ℝ, ∀ X, |f X| ≤ F) →
        integrateSigned σ f = integrateSigned ν (fun X => w X * f (p X))) ∧
      ∀ W : (Fin n → Plane) → ℝ≥0∞, Measurable W →
        ∫⁻ Y, W Y ∂σ.totalVariation ≤
          ∫⁻ X, ENNReal.ofReal |w X| * W (p X) ∂ν.totalVariation := by
  let κ := Kernel.deterministic p hp
  have hwκ (X : Fin m → Plane) : Integrable (fun _ => w X) (κ X) := integrable_const _
  have hrow :
      Integrable (fun X => ∫ Y, |w X| ∂κ X) ν.totalVariation := by
    simp only [κ, Kernel.integral_deterministic]
    exact Integrable.of_bound hw.norm.aestronglyMeasurable M
      (ae_of_all _ fun X => by simpa only [Real.norm_eq_abs, abs_abs] using hM X)
  obtain ⟨σ, hσ, hvar⟩ := Foundations.weightedPositionKernelIntegral _ n ν κ
    (fun z => w z.1) (hw.comp measurable_fst) hwκ hrow
  refine ⟨σ, fun f hf hb => ?_, fun W hW => ?_⟩
  · simpa only [κ, Kernel.integral_deterministic] using (hσ f hf hb).2
  · simpa only [κ, Kernel.deterministic_apply, lintegral_dirac] using
      hvar W hW

public theorem weightedMarginal_measurable {m n : ℕ} {p : (Fin m → Plane) → (Fin n → Plane)}
    (hp : Measurable p) {ν : ℝ → SignedMeasure (Fin m → Plane)}
    (hν : ∀ S, MeasurableSet S → Measurable (fun T => ν T S))
    {w : ℝ → (Fin m → Plane) → ℝ} (hw : Measurable (fun z : ℝ × (Fin m → Plane) => w z.1 z.2))
    {M : ℝ} (hM : ∀ T X, |w T X| ≤ M) {σ : ℝ → SignedMeasure (Fin n → Plane)}
    (hσ : ∀ T (f : (Fin n → Plane) → ℝ), Measurable f → (∃ F : ℝ, ∀ X, |f X| ≤ F) →
      integrateSigned (σ T) f = integrateSigned (ν T) (fun X => w T X * f (p X))) :
    ∀ S, MeasurableSet S → Measurable (fun T => σ T S) := by
  intro S hS
  let f : (Fin n → Plane) → ℝ := S.indicator 1
  have hf : Measurable f := measurable_const.indicator hS
  have hb (Y) : |f Y| ≤ 1 := by by_cases h : Y ∈ S <;> simp [f, h]
  have hEq (T) : σ T S = integrateSigned (σ T) f := by
    unfold f integrateSigned
    rw [VectorMeasure.integral_indicator hS]
    change σ T S = ∫ᵛ _ in S, (1 : ℝ) ∂[ContinuousLinearMap.mul ℝ ℝ; σ T]
    let : IsFiniteMeasure (σ T).variation := by
      rw [← SignedMeasure.totalVariation_eq_variation]
      infer_instance
    rw [VectorMeasure.setIntegral_const]
    simp
  simp_rw [hEq, hσ _ f hf ⟨1, hb⟩]
  apply Foundations.measurablePositionMeasureIntegral _ m ν hν
    (fun z => w z.1 z.2 * f (p z.2)) (hw.mul (hf.comp (hp.comp measurable_snd)))
  refine ⟨M, fun z => ?_⟩
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hb _)).trans (hM _ _)

end KPZ.ShortInitial
