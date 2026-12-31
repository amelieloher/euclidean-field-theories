module

public import SigmaModel.Statements.Range.Time
public import SigmaModel.Proofs.Range.Time.UniformMarginal
public import SigmaModel.Proofs.Point.TailShorten.Ground
public import SigmaModel.Proofs.Point.SlowTests.PlaneLimit
public import SigmaModel.Proofs.Bg.Laws.Tower.Rotation

/-! RelaxHarmonicCentred (P2:L6616). The one-site marginal is uniform for
both model laws, and positive-degree harmonic components have zero sphere mean. -/

public section

open MeasureTheory

namespace SigmaModel

namespace RelaxTime

private theorem model_rotation_preserving {n R : ℕ} {a β : ℝ} (hn : 0 < n)
    {μ : Measure (Config (Site R R) n)} [IsProbabilityMeasure μ]
    (hμ : IsModelLaw n a β R μ) (A : Amb n ≃ₗᵢ[ℝ] Amb n) :
    MeasurePreserving (rotConfig A) μ μ := by
  cases hμ with
  | torus R _ _ =>
    have hc : Continuous (rotConfig A : Config (Site R R) n → Config (Site R R) n) := by
      apply continuous_pi
      intro x
      exact Continuous.subtype_mk (A.continuous.comp
        (continuous_subtype_val.comp (continuous_apply x))) _
    let v : Sph n := ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp⟩
    exact ⟨hc.measurable, (Bg.CondLawRotation.proof n R R β ∅ (fun _ => v) A).2.2⟩
  | plane μ h =>
    exact PointSlow.plane_preserving hn h A

private theorem marginal_uniform {ι : Type*} {n : ℕ} (hn : 2 ≤ n)
    (μ : Measure (Config ι n)) [IsProbabilityMeasure μ]
    (hμ : ∀ A : Amb n ≃ₗᵢ[ℝ] Amb n, MeasurePreserving (rotConfig A) μ μ)
    (x : ι) : μ.map (fun q => q x) = sphUnif n := by
  have hm : Measurable (fun q : Config ι n => q x) := measurable_pi_apply x
  let ν := μ.map (fun q => q x)
  let : IsProbabilityMeasure ν := ⟨by rw [Measure.map_apply hm MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩
  apply sphere_eq_uniform_of_rotation_invariant hn ν
  intro A
  have hA : Measurable (rotSpin A) :=
    ((A.continuous.comp continuous_subtype_val).subtype_mk _).measurable
  rw [Measure.map_map hA hm]
  change μ.map ((fun q : Config ι n => q x) ∘ rotConfig A) = ν
  rw [← Measure.map_map hm (hμ A).measurable, (hμ A).map_eq]

end RelaxTime

theorem RelaxHarmonicCentred.proof : RelaxHarmonicCentred.Stmt := by
  intro n l hn hl a β _ _ R μ _ hμ I
  have hm := RelaxTime.marginal_uniform (by omega : 2 ≤ n) μ
    (RelaxTime.model_rotation_preserving (by omega) hμ) (0 : Site R R)
  have hmeas : Measurable (fun q : Config (Site R R) n => q 0) := measurable_pi_apply 0
  have hcont : Continuous (fun q : Sph n => ((harmonic l (q : Amb n) I : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ I).comp
      (PointAxial.harmonic_sphere (by omega : 2 ≤ n)).1)
  unfold harmonicL2
  rw [integral_congr_ae (MemLp.coeFn_toLp (memLp_harmonic μ l 0 I))]
  rw [← integral_map hmeas.aemeasurable hcont.aestronglyMeasurable, hm,
    integral_complex_ofReal, PointTailShorten.harmonic_component_mean_zero (by omega) hl I,
    Complex.ofReal_zero]

end SigmaModel
