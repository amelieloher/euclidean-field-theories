module

public import SigmaModel.Statements.Entropy.Exterior
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Proof of EntropyDensityLift, P2:L5342. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

theorem EntropyDensityLift.proof : EntropyDensityLift.Stmt := by
  intro X Y _ _ μ _ f hf ψ _ a ha hle
  have : IsProbabilityMeasure (μ.map f) := ⟨by rw [Measure.map_apply hf MeasurableSet.univ]; simp⟩
  set c := ENNReal.ofReal (Real.exp a) with hc
  have hac : ψ ≪ μ.map f := by
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
    have := hle s
    simpa [h0] using this
  let g : Y → ℝ≥0∞ := fun y => min (ψ.rnDeriv (μ.map f) y) c
  have hgm : Measurable g := (Measure.measurable_rnDeriv _ _).min measurable_const
  have hae : ψ.rnDeriv (μ.map f) ≤ᵐ[μ.map f] fun _ => c := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _) ?_
    intro s hs _
    rw [Measure.setLIntegral_rnDeriv hac, setLIntegral_const]
    exact hle s
  have hψ : ψ = (μ.map f).withDensity g := by
    rw [withDensity_congr_ae (g := ψ.rnDeriv (μ.map f)) (by
      filter_upwards [hae] with y hy; exact min_eq_left hy)]
    exact (Measure.withDensity_rnDeriv_eq _ _ hac).symm
  have hmap : (μ.withDensity (g ∘ f)).map f = ψ := by
    rw [hψ]; ext s hs
    rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs,
      setLIntegral_map hs hgm hf]; rfl
  refine ⟨g, hgm, fun y => min_le_right _ _, hψ, ⟨?_⟩, hmap, ?_⟩
  · have := congrArg (fun m => m Set.univ) hmap
    simpa [Measure.map_apply hf MeasurableSet.univ] using this
  · refine Measure.le_iff.2 fun s hs => ?_
    rw [withDensity_apply _ hs, Measure.smul_apply, smul_eq_mul, ← setLIntegral_const]
    exact lintegral_mono fun x => min_le_right _ _

end SigmaModel
