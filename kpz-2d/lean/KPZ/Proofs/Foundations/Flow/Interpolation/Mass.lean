module

public import KPZ.Statements.Foundations.Adapted
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Measurability and integrability of the inverse-mass drift

The pointwise bound on the covariance controls the normalized drift by the
inverse mass.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Foundations.InterpolationProof

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} {ξ : NoiseSpace l → Ω → ℝ}

section

variable [MeasurableSpace Ω]

/-- Integrating the joint weight over paths gives a jointly measurable mass. -/
public theorem measurable_mass (μ : Measure Path) [IsFiniteMeasure μ]
    (hw : Measurable (fun p : (ℝ × Path) × Ω =>
      weight η d v ξ (Set.Icc 0 p.1.1) p.1.2 p.2)) :
    Measurable (fun p : ℝ × Ω => massAt η d v ξ p.1 μ p.2) := by
  unfold massAt
  let f : (ℝ × Ω) × Path → (ℝ × Path) × Ω := fun p => ((p.1.1, p.2), p.1.2)
  have hf : Measurable f :=
    (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd
  exact ((hw.comp hf).stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

/-- The covariance-weighted double integral is jointly measurable. -/
public theorem measurable_pair (μ ν : Measure Path)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hw : Measurable (fun p : (ℝ × Path) × Ω =>
      weight η d v ξ (Set.Icc 0 p.1.1) p.1.2 p.2))
    (hc : Measurable (torusPotential η d v l)) :
    Measurable (fun p : ℝ × Ω => pairAt η d v ξ p.1 μ ν p.2) := by
  unfold pairAt
  let t : ((ℝ × Ω) × Path) × Path → ℝ := fun p => p.1.1.1
  let ω : ((ℝ × Ω) × Path) × Path → Ω := fun p => p.1.1.2
  have ht : Measurable t := measurable_fst.fst.fst
  have hω : Measurable ω := measurable_fst.fst.snd
  have hx : Measurable (fun p : ((ℝ × Ω) × Path) × Path => p.1.2) :=
    measurable_fst.snd
  have hy : Measurable (fun p : ((ℝ × Ω) × Path) × Path => p.2) := measurable_snd
  have h := ((hc.comp ((continuous_eval.measurable.comp (hx.prodMk ht)).sub
    (continuous_eval.measurable.comp (hy.prodMk ht)))).mul
    ((hw.comp ((ht.prodMk hx).prodMk hω)).mul
      (hw.comp ((ht.prodMk hy).prodMk hω)))).stronglyMeasurable
  exact ((h.integral_prod_right' (ν := ν)).integral_prod_right' (ν := μ)).measurable

end

/-- A positive mass guarantees integrability of its defining weight. The pair integral
is bounded by the square of that genuine mass times the covariance bound. -/
public theorem pair_bounds (μ : Measure Path) [IsFiniteMeasure μ] (t : ℝ) (ω : Ω) (K : ℝ)
    (hcm : Measurable (torusPotential η d v l))
    (hc : ∀ x, 0 ≤ torusPotential η d v l x ∧ torusPotential η d v l x ≤ K)
    (hw : Measurable (fun X => weight η d v ξ (Set.Icc 0 t) X ω))
    (hm : 0 < massAt η d v ξ t μ ω) :
    0 ≤ pairAt η d v ξ t μ μ ω ∧
      pairAt η d v ξ t μ μ ω ≤ K * massAt η d v ξ t μ ω ^ 2 := by
  let W (X : Path) := weight η d v ξ (Set.Icc 0 t) X ω
  let c (X Y : Path) := torusPotential η d v l (X t - Y t)
  have hW (X : Path) : 0 ≤ W X := Real.exp_nonneg _
  have hi : Integrable W μ := by
    by_contra hn
    exact hm.ne' (integral_undef hn)
  have hcm' : Measurable (Function.uncurry c) := hcm.comp
    (((ContinuousMap.measurable_eval t).comp measurable_fst).sub
      ((ContinuousMap.measurable_eval t).comp measurable_snd))
  have hg : Measurable (fun p : Path × Path => c p.1 p.2 * (W p.1 * W p.2)) :=
    hcm'.mul ((hw.comp measurable_fst).mul (hw.comp measurable_snd))
  have hnonneg (X Y : Path) : 0 ≤ c X Y * (W X * W Y) :=
    mul_nonneg (hc _).1 (mul_nonneg (hW X) (hW Y))
  have hbound (X Y : Path) : c X Y * (W X * W Y) ≤ K * W X * W Y := by
    rw [mul_assoc K]
    exact mul_le_mul_of_nonneg_right (hc _).2 (mul_nonneg (hW X) (hW Y))
  have hinnerInt (X : Path) : Integrable (fun Y => c X Y * (W X * W Y)) μ :=
    (hi.const_mul (K * W X)).mono'
      (hg.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun Y => (Real.norm_of_nonneg (hnonneg X Y)).trans_le (hbound X Y))
  have hinner (X : Path) :
      ∫ Y, c X Y * (W X * W Y) ∂μ ≤ K * W X * massAt η d v ξ t μ ω := by
    rw [massAt, ← integral_const_mul]
    exact integral_mono (hinnerInt X) (hi.const_mul _) (hbound X)
  have houterInt : Integrable (fun X => ∫ Y, c X Y * (W X * W Y) ∂μ) μ := by
    exact ((hi.const_mul K).mul_const (massAt η d v ξ t μ ω)).mono'
      (hg.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
      (ae_of_all _ fun X => (Real.norm_of_nonneg (integral_nonneg (hnonneg X))).trans_le (hinner X))
  constructor
  · exact integral_nonneg fun X => integral_nonneg fun Y =>
      mul_nonneg (hc _).1 (mul_nonneg (hW X) (hW Y))
  · calc
      _ ≤ ∫ X, K * W X * massAt η d v ξ t μ ω ∂μ := by
        exact integral_mono houterInt ((hi.const_mul K).mul_const _) hinner
      _ = _ := by
        rw [integral_mul_const, integral_const_mul, pow_two]
        exact mul_assoc _ _ _

end KPZ.Foundations.InterpolationProof
