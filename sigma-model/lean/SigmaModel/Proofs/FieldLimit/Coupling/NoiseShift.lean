module

public import SigmaModel.Proofs.FieldLimit.Coupling.GaussianCompare
import all SigmaModel.Proofs.FieldLimit.Coupling.GaussianCompare
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! # Time translation of the joint projected-noise law, L8179 and L8236. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.FieldCouplingProof

/-- Equality of all the profile Gram entries gives equality of the joint
projected-noise laws with their initial direction. -/
theorem packed_noise_law_of_gram {Ω : Type} [MeasurableSpace Ω]
    {n J : ℕ} (P : Measure Ω) [IsProbabilityMeasure P] (E : Ω → Amb n)
    (W : (ℝ × E2 → ℝ) → Ω → Amb n) (hd : IsLimitData P E W)
    (a b : Fin J → ℝ × E2 → ℝ)
    (ha : ∀ i, MemLp (a i) 2 volume) (hb : ∀ i, MemLp (b i) 2 volume)
    (h : ∀ i j, (∫ z, a i z * a j z) = ∫ z, b i z * b j z) :
    P.map (fun o => (E o, packedProjectedNoise E W a o)) =
      P.map (fun o => (E o, packedProjectedNoise E W b o)) := by
  let F (a : Fin J → ℝ × E2 → ℝ) (o : Ω) :=
    (E o, fieldSampleReindex J n (packedProjectedNoise E W a o))
  have hm (a : Fin J → ℝ × E2 → ℝ) (ha : ∀ i, MemLp (a i) 2 volume) :
      Measurable (F a) := hd.measurable_dir.prodMk
    ((fieldSampleReindex J n).continuous.measurable.comp (measurable_packedProjectedNoise hd a ha))
  have : IsProbabilityMeasure (P.map (F a)) :=
    ⟨by rw [Measure.map_apply (hm a ha) MeasurableSet.univ]; simp⟩
  have : IsProbabilityMeasure (P.map (F b)) :=
    ⟨by rw [Measure.map_apply (hm b hb) MeasurableSet.univ]; simp⟩
  have he : P.map (F a) = P.map (F b) := by
    apply joint_measure_ext_of_mixed_char
    intro ξ φ hφ hφb
    have hg : Measurable (fun z : Amb n × Amb (J * n) =>
        φ z.1 * Complex.exp (Complex.I * (inner ℝ ξ z.2 : ℂ))) := by fun_prop
    rw [integral_map (hm a ha).aemeasurable hg.aestronglyMeasurable,
      integral_map (hm b hb).aemeasurable hg.aestronglyMeasurable]
    change (∫ o, φ (E o) * Complex.exp (Complex.I *
      (inner ℝ ξ (fieldSampleReindex J n (packedProjectedNoise E W a o)) : ℂ)) ∂P) = _
    rw [indexedProjectedNoise_char P E W hd a ha ξ φ hφ hφb,
      show (fun o => φ (F b o).1 * Complex.exp (Complex.I * (inner ℝ ξ (F b o).2 : ℂ))) =
        (fun o => φ (E o) * Complex.exp (Complex.I *
          (inner ℝ ξ (fieldSampleReindex J n (packedProjectedNoise E W b o)) : ℂ))) from rfl,
      indexedProjectedNoise_char P E W hd b hb ξ φ hφ hφb]
    simp only [fieldNoiseCovariance, Matrix.of_apply, h]
  let G : Amb n × Amb (J * n) → Amb n × EuclideanSpace ℝ (Fin J × Fin n) :=
    fun z => (z.1, (fieldSampleReindex J n).symm z.2)
  have hG : Measurable G := measurable_fst.prodMk
    ((fieldSampleReindex J n).symm.continuous.measurable.comp measurable_snd)
  have hmap := congrArg (Measure.map G) he
  rw [Measure.map_map hG (hm a ha), Measure.map_map hG (hm b hb)] at hmap
  simpa only [F, G, Function.comp_def, LinearIsometryEquiv.symm_apply_apply] using hmap

/-- A common translation of the time argument preserves the Gram entries,
hence the full finite-dimensional joint law. -/
theorem packed_noise_time_shift {Ω : Type} [MeasurableSpace Ω]
    {n J : ℕ} (P : Measure Ω) [IsProbabilityMeasure P] (E : Ω → Amb n)
    (W : (ℝ × E2 → ℝ) → Ω → Amb n) (hd : IsLimitData P E W)
    (a : Fin J → ℝ × E2 → ℝ) (ha : ∀ i, MemLp (a i) 2 volume) (s : ℝ) :
    P.map (fun o => (E o, packedProjectedNoise E W (fun i z => a i (s + z.1, z.2)) o)) =
      P.map (fun o => (E o, packedProjectedNoise E W a o)) := by
  let F := (MeasurableEquiv.addLeft s).prodCongr (MeasurableEquiv.refl E2)
  have hF : MeasurePreserving F volume volume := by
    rw [Measure.volume_eq_prod]
    exact (measurePreserving_add_left volume s).prod (MeasurePreserving.id volume)
  apply packed_noise_law_of_gram P E W hd _ a
    (fun i => (ha i).comp_measurePreserving hF) ha
  intro i j
  exact hF.integral_comp F.measurableEmbedding (fun z => a i z * a j z)

end SigmaModel.FieldCouplingProof
