module

public import KPZ.Statements.Weak.TwoPointsSteps
public import KPZ.Proofs.Weak.TwoPoints.Limit.Far
import KPZ.Proofs.Foundations.Maps.Torus
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Paper 1, Remark 6.7: the measures of step 2 as integrals over `(ℝ²)²`

`∫ f d(twoPointsTorusFirstOrder η d l) = ∫∫ 1_{cell²} p^l_1(y) p^l_1(z) a_{d,l}(y, z) f(y, z)` and
`∫ f d(twoPointsLimit) = ∫∫ p_1(y) p_1(z) a(y, z) f(y, z)`, for bounded measurable `f`, transported
from `Fin 2 → ℝ²` to `ℝ² × ℝ²` by `MeasurableEquiv.finTwoArrow`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Weak.TwoPoints.LimitAux

private theorem mul_eq_flip_lsmul :
    ContinuousLinearMap.mul ℝ ℝ = (ContinuousLinearMap.lsmul ℝ ℝ).flip := by
  apply ContinuousLinearMap.ext
  intro x
  apply ContinuousLinearMap.ext
  intro y
  exact mul_comm _ _

/-- The integral of a bounded measurable function against a signed measure with an integrable
density (copied from `KPZ/Proofs/Foundations/TorusMeasures/WeightedKernel.lean`, where it is
private). -/
theorem integrateSigned_density {A : Type} [MeasurableSpace A] (μ : Measure A)
    {w f : A → ℝ} (hw : Measurable w) (hi : Integrable w μ)
    (hf : Measurable f) {M : ℝ} (hM : ∀ a, |f a| ≤ M) :
    integrateSigned (μ.withDensityᵥ w) f = ∫ a, w a * f a ∂μ := by
  let P := μ.withDensity fun x => ENNReal.ofReal (w x)
  let N := μ.withDensity fun x => ENNReal.ofReal (-w x)
  let _ : IsFiniteMeasure P := isFiniteMeasure_withDensity_ofReal hi.2
  let _ : IsFiniteMeasure N := isFiniteMeasure_withDensity_ofReal hi.neg.2
  have hb (ρ : Measure A) [IsFiniteMeasure ρ] : ρ.toSignedMeasure.Integrable f := by
    rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact Integrable.of_bound hf.aestronglyMeasurable M
      (ae_of_all _ fun a => (Real.norm_eq_abs _).trans_le (hM a))
  have hP : Integrable (fun x => (ENNReal.ofReal (w x)).toReal * f x) μ :=
    hi.pos_part.mul_bdd hf.aestronglyMeasurable (ae_of_all _ fun a => by
      simpa only [Real.norm_eq_abs] using hM a)
  have hN : Integrable (fun x => (ENNReal.ofReal (-w x)).toReal * f x) μ :=
    hi.neg.pos_part.mul_bdd hf.aestronglyMeasurable (ae_of_all _ fun a => by
      simpa only [Real.norm_eq_abs] using hM a)
  unfold integrateSigned
  have he : μ.withDensityᵥ w = P.toSignedMeasure - N.toSignedMeasure :=
    withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hi
  rw [he, VectorMeasure.integral_sub_vectorMeasure (hb P) (hb N), mul_eq_flip_lsmul,
    VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure]
  change (∫ x, f x ∂P) - (∫ x, f x ∂N) = _
  rw [show (∫ x, f x ∂P) = ∫ x, (ENNReal.ofReal (w x)).toReal * f x ∂μ from
      integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal (ae_of_all _ fun _ => by simp) f,
    show (∫ x, f x ∂N) = ∫ x, (ENNReal.ofReal (-w x)).toReal * f x ∂μ from
      integral_withDensity_eq_integral_toReal_smul hw.neg.ennreal_ofReal
        (ae_of_all _ fun _ => by simp) f, ← integral_sub hP hN]
  apply integral_congr_ae (ae_of_all _ fun x => ?_)
  rw [← sub_mul, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
  rcases le_total 0 (w x) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

/-- The pair of positions `X ↦ (X 0, X 1)`. -/
abbrev pairEquiv : (Fin 2 → Plane) ≃ᵐ Plane × Plane := MeasurableEquiv.finTwoArrow

theorem pairEquiv_symm_apply_zero (p : Plane × Plane) : pairEquiv.symm p 0 = p.1 := rfl

theorem pairEquiv_symm_apply_one (p : Plane × Plane) : pairEquiv.symm p 1 = p.2 := rfl

theorem measurableSet_twoPointsCell (l : ℝ≥0∞) : MeasurableSet (twoPointsCell l) :=
  MeasurableSet.univ_pi fun _ => Maps.measurableSet_cell l

/-- The indicator of the fundamental square, read on `ℝ² × ℝ²`. -/
theorem twoPointsCell_indicator (l : ℝ≥0∞) (R : (Fin 2 → Plane) → ℝ) (p : Plane × Plane) :
    (twoPointsCell l).indicator (fun X => periodize l (heatKernel 1) (X 0) *
        periodize l (heatKernel 1) (X 1) * R X) (pairEquiv.symm p) =
      cellHeat l p.1 * cellHeat l p.2 * R (pairEquiv.symm p) := by
  unfold cellHeat
  have hmem : pairEquiv.symm p ∈ twoPointsCell l ↔ p.1 ∈ cell l ∧ p.2 ∈ cell l := by
    simp only [twoPointsCell, mem_univ_pi, Fin.forall_fin_two, pairEquiv_symm_apply_zero,
      pairEquiv_symm_apply_one]
  by_cases h1 : p.1 ∈ cell l
  · by_cases h2 : p.2 ∈ cell l
    · rw [indicator_of_mem (hmem.2 ⟨h1, h2⟩), indicator_of_mem h1, indicator_of_mem h2]
      rfl
    · rw [indicator_of_notMem (fun h => h2 (hmem.1 h).2), indicator_of_notMem h2, mul_zero,
        zero_mul]
  · rw [indicator_of_notMem (fun h => h1 (hmem.1 h).1), indicator_of_notMem h1, zero_mul,
      zero_mul]

theorem integral_twoPointsCell (l : ℝ≥0∞) (G : (Fin 2 → Plane) → ℝ) :
    ∫ X in twoPointsCell l, G X = ∫ p : Plane × Plane, (twoPointsCell l).indicator G
      (pairEquiv.symm p) := by
  rw [← integral_indicator (measurableSet_twoPointsCell l)]
  exact ((volume_preserving_finTwoArrow Plane).symm).integral_comp' _ |>.symm

theorem integrableOn_twoPointsCell_iff (l : ℝ≥0∞) (G : (Fin 2 → Plane) → ℝ) :
    IntegrableOn G (twoPointsCell l) ↔
      Integrable (fun p : Plane × Plane => (twoPointsCell l).indicator G (pairEquiv.symm p)) := by
  rw [← integrable_indicator_iff (measurableSet_twoPointsCell l)]
  exact ((volume_preserving_finTwoArrow Plane).symm.integrable_comp_emb
    (MeasurableEquiv.measurableEmbedding _)).symm

theorem integral_plane_pair (G : (Fin 2 → Plane) → ℝ) :
    ∫ X, G X = ∫ p : Plane × Plane, G (pairEquiv.symm p) :=
  ((volume_preserving_finTwoArrow Plane).symm.integral_comp' _).symm

end KPZ.Weak.TwoPoints.LimitAux
