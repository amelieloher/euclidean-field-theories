module

public import SigmaModel.Proofs.Bg.Sphere.Group.Compact
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # RotationGroup (L224–238, L3280, L4710, L4753). -/

public section

open MeasureTheory TopologicalSpace
open scoped Matrix.Norms.Elementwise

namespace SigmaModel.Bg

private theorem RotationGroup.smoothDensity (n : ℕ)
    [MeasurableSpace (Matrix.specialOrthogonalGroup (Fin n) ℝ)]
    [BorelSpace (Matrix.specialOrthogonalGroup (Fin n) ℝ)]
    (μ : Measure (Matrix.specialOrthogonalGroup (Fin n) ℝ)) [μ.IsHaarMeasure]
    (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ : Matrix (Fin n) (Fin n) ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ ∧
      (∀ g : Matrix.specialOrthogonalGroup (Fin n) ℝ, 0 ≤ ρ g.1) ∧
      (∀ g : Matrix.specialOrthogonalGroup (Fin n) ℝ, ε ≤ ‖g.1 - 1‖ → ρ g.1 = 0) ∧
      Integrable (fun g : Matrix.specialOrthogonalGroup (Fin n) ℝ => ρ g.1) μ ∧
      (∫ g : Matrix.specialOrthogonalGroup (Fin n) ℝ, ρ g.1 ∂μ) = 1 := by
  let M := Matrix (Fin n) (Fin n) ℝ
  let G := Matrix.specialOrthogonalGroup (Fin n) ℝ
  let : CompactSpace G := RotationGroupCompact.proof n
  let b : ContDiffBump (1 : M) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  let f : G → ℝ := fun g => b g.1
  have hc : Continuous f := b.continuous.comp continuous_subtype_val
  have hi : Integrable f μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp : 0 < ∫ g, f g ∂μ := by
    apply (integral_pos_iff_support_of_nonneg (fun g : G => b.nonneg' g.1) hi).2
    apply hc.isOpen_support.measure_pos μ
    refine ⟨1, ?_⟩
    exact (b.pos_of_mem_ball (Metric.mem_ball_self hε)).ne'
  refine ⟨fun A => (∫ g, f g ∂μ)⁻¹ * b A, contDiff_const.mul b.contDiff, ?_, ?_, ?_, ?_⟩
  · intro g
    exact mul_nonneg (inv_nonneg.mpr hp.le) (b.nonneg' g.1)
  · intro g hg
    change _ * b g.1 = 0
    rw [b.zero_of_le_dist (by simpa only [dist_eq_norm] using hg), mul_zero]
  · exact hi.const_mul _
  · rw [integral_const_mul, inv_mul_cancel₀ hp.ne']

theorem RotationGroup.proof : RotationGroup.Stmt := by
  intro n
  let G := Matrix.specialOrthogonalGroup (Fin n) ℝ
  let : CompactSpace G := RotationGroupCompact.proof n
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : IsTopologicalGroup G :=
    { continuous_mul := by
        apply Continuous.subtype_mk
        exact (continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp continuous_snd)
      continuous_inv := by
        apply Continuous.subtype_mk
        exact continuous_subtype_val.matrix_conjTranspose }
  let K : PositiveCompacts G := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let μ := Measure.haarMeasure K
  let : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀ := K)⟩
  refine ⟨μ, inferInstance, inferInstance, ⟨fun g => ?_⟩, fun ε hε => smoothDensity n μ ε hε⟩
  let : IsProbabilityMeasure (μ.map (· * g)) :=
    ⟨by rw [Measure.map_apply (continuous_mul_const g).measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

end SigmaModel.Bg
