module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Smooth integration with uniformly bounded derivatives

A finite measure integrates a family of smooth functions together with their
Taylor series when each derivative is measurable and bounded uniformly.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace KPZ.Foundations.FeynmanKacRegularity

variable {A E F : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

public theorem integral_hasFTaylorSeries {μ : Measure A} [IsFiniteMeasure μ]
    {f : E → A → F} (hs : ∀ a, ContDiff ℝ (⊤ : ℕ∞) (f · a))
    (hm : ∀ j x, AEStronglyMeasurable (fun a => iteratedFDeriv ℝ j (f · a) x) μ)
    (hb : ∀ j : ℕ, ∃ C : ℝ, ∀ x a, ‖iteratedFDeriv ℝ j (f · a) x‖ ≤ C) :
    HasFTaylorSeriesUpTo (⊤ : ℕ∞) (fun x => ∫ a, f x a ∂μ)
      (fun x j => ∫ a, iteratedFDeriv ℝ j (f · a) x ∂μ) := by
  have hi (j : ℕ) (x : E) : Integrable (fun a => iteratedFDeriv ℝ j (f · a) x) μ := by
    obtain ⟨C, hC⟩ := hb j
    exact Integrable.of_bound (hm j x) C (ae_of_all _ (hC x))
  let p : E → FormalMultilinearSeries ℝ E F :=
    fun x j => ∫ a, iteratedFDeriv ℝ j (f · a) x ∂μ
  change HasFTaylorSeriesUpTo (⊤ : ℕ∞) _ p
  apply (hasFTaylorSeriesUpTo_top_iff' (by simp : (∞ : ℕ∞ω) ≤ (⊤ : ℕ∞))).2
  constructor
  · intro x
    let L := (continuousMultilinearCurryFin0 ℝ E F).toLinearIsometry
    change L (∫ a, iteratedFDeriv ℝ 0 (f · a) x ∂μ) = _
    rw [← L.integral_comp_comm]
    rfl
  · intro j x
    let L : (E [×(j + 1)]→L[ℝ] F) →ₗᵢ[ℝ] (E →L[ℝ] E [×j]→L[ℝ] F) :=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F).toLinearIsometry
    change HasFDerivAt (fun y => ∫ a, iteratedFDeriv ℝ j (f · a) y ∂μ)
      (L (∫ a, iteratedFDeriv ℝ (j + 1) (f · a) x ∂μ)) x
    have hL := LinearIsometry.integral_comp_comm (𝕜 := ℝ)
      (E := E [×(j + 1)]→L[ℝ] F) (F := E →L[ℝ] E [×j]→L[ℝ] F) (μ := μ) L
      (fun a => iteratedFDeriv ℝ (j + 1) (f · a) x)
    rw [← hL]
    obtain ⟨C, hC⟩ := hb (j + 1)
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ) (bound := fun _ => C)
      univ_mem (Eventually.of_forall (hm j)) (hi j x)
    · exact L.continuous.comp_aestronglyMeasurable (hm (j + 1) x)
    · exact ae_of_all _ fun a y _ => by rw [L.norm_map]; exact hC y a
    · exact integrable_const _
    · exact ae_of_all _ fun a y _ => (hs a).ftaylorSeries.fderiv j (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _)) y

end KPZ.Foundations.FeynmanKacRegularity
