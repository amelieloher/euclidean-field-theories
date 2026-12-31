module

public import KPZ.Statements.Weak.TwoPointsSteps
public import KPZ.Defs.TrialOperators
import KPZ.Proofs.Sec06.OneStep.Adjoint
import KPZ.Proofs.Sec06.OneStep.Projected
import KPZ.Proofs.Foundations.TorusMeasures.ProjectedVariation
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

/-!
# Paper 1, Remark 6.7: signed measures and bounded continuous tests

A finite signed measure on `(ℝ²)^n` is determined by its integrals of bounded continuous tests,
and the integral of a bounded continuous test against the projection `π_l B` of a signed measure
`B` onto the torus tends to its integral against `B` as `l → ∞` (`06-expansion.tex:79-83`: the
limits of the coefficients are unique).
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology BoundedContinuousFunction

namespace KPZ.Weak.TwoPoints

variable {α : Type*} [MeasurableSpace α]

private theorem mul_eq_lsmul_flip :
    ContinuousLinearMap.mul ℝ ℝ = (ContinuousLinearMap.lsmul ℝ ℝ).flip := by
  ext
  simp only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.lsmul_apply, smul_eq_mul]

theorem integrateSigned_toSignedMeasure (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) :
    integrateSigned μ.toSignedMeasure f = ∫ x, f x ∂μ := by
  unfold integrateSigned
  rw [mul_eq_lsmul_flip]
  exact VectorMeasure.integral_toSignedMeasure

/-- The integral against a signed measure is the difference of the integrals against the two
parts of its Jordan decomposition. -/
theorem integrateSigned_eq_jordan (ρ : SignedMeasure α) {f : α → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    integrateSigned ρ f = ∫ x, f x ∂ρ.toJordanDecomposition.posPart -
      ∫ x, f x ∂ρ.toJordanDecomposition.negPart := by
  conv_lhs => rw [← ρ.toSignedMeasure_toJordanDecomposition]
  rw [JordanDecomposition.toSignedMeasure]
  rw [show integrateSigned (ρ.toJordanDecomposition.posPart.toSignedMeasure -
      ρ.toJordanDecomposition.negPart.toSignedMeasure) f =
      integrateSigned ρ.toJordanDecomposition.posPart.toSignedMeasure f -
      integrateSigned ρ.toJordanDecomposition.negPart.toSignedMeasure f from
    VectorMeasure.integral_sub_vectorMeasure (OneStep.signedIntegrable_bdd _ hf hM)
      (OneStep.signedIntegrable_bdd _ hf hM)]
  rw [integrateSigned_toSignedMeasure, integrateSigned_toSignedMeasure]

/-- A finite signed measure on `(ℝ²)^n` is determined by its integrals of bounded continuous
functions. -/
theorem signed_ext_of_bcf {n : ℕ} {ρ σ : SignedMeasure (Fin n → Plane)}
    (h : ∀ f : (Fin n → Plane) →ᵇ ℝ, integrateSigned ρ f = integrateSigned σ f) : ρ = σ := by
  set ρp := ρ.toJordanDecomposition.posPart
  set ρn := ρ.toJordanDecomposition.negPart
  set σp := σ.toJordanDecomposition.posPart
  set σn := σ.toJordanDecomposition.negPart
  have hm : ρp + σn = σp + ρn := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    obtain ⟨M, hM⟩ : ∃ M, ∀ x, |f x| ≤ M := ⟨‖f‖, fun x => by
      simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm x⟩
    have hfm : Measurable f := f.continuous.measurable
    have hi (μ : Measure (Fin n → Plane)) [IsFiniteMeasure μ] : Integrable f μ :=
      Integrable.of_bound hfm.aestronglyMeasurable M
        (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hM x)
    have h1 := h f
    rw [integrateSigned_eq_jordan ρ hfm hM, integrateSigned_eq_jordan σ hfm hM] at h1
    rw [integral_add_measure (hi _) (hi _), integral_add_measure (hi _) (hi _)]
    linarith
  rw [← ρ.toSignedMeasure_toJordanDecomposition, ← σ.toSignedMeasure_toJordanDecomposition,
    JordanDecomposition.toSignedMeasure, JordanDecomposition.toSignedMeasure,
    sub_eq_sub_iff_add_eq_add, ← Measure.toSignedMeasure_add, ← Measure.toSignedMeasure_add]
  ext S hS
  rw [Measure.toSignedMeasure_apply_measurable hS, Measure.toSignedMeasure_apply_measurable hS, hm]

/-- A point of the open fundamental square is its own representative. -/
theorem torusRepresentative_of_mem {L : ℝ} (hL : 0 < L) {x : Plane} (hx : ∀ i, 2 * |x i| < L) :
    torusRepresentative (ENNReal.ofReal L) x = x := by
  unfold torusRepresentative
  rw [ENNReal.toReal_ofReal hL.le]
  ext i
  have hfl : ⌊x i / L + 1 / 2⌋ = 0 := by
    rw [Int.floor_eq_zero_iff]
    have h := abs_lt.1 (show |x i| < L / 2 by linarith [hx i])
    constructor
    · rw [← sub_nonneg]
      have : x i / L + 1 / 2 - 0 = (x i + L / 2) / L := by field_simp; ring
      rw [this]
      exact div_nonneg (by linarith) hL.le
    · rw [div_add' _ _ _ hL.ne', div_lt_one hL]
      linarith
  simp only [hfl, Int.cast_zero, mul_zero, sub_zero]

/-- `∫ f d(π_l B) → ∫ f dB` as `l → ∞`, for bounded continuous `f`. -/
theorem tendsto_integrateSigned_project {n : ℕ} (B : SignedMeasure (Fin n → Plane))
    {f : (Fin n → Plane) → ℝ} (hf : Continuous f) {M : ℝ} (hM : ∀ X, |f X| ≤ M) :
    Tendsto (fun L : ℝ => integrateSigned (B.map (projectPositions (ENNReal.ofReal L))) f)
      atTop (𝓝 (integrateSigned B f)) := by
  have hfm := hf.measurable
  have hπ : ∀ L : ℝ, 1 ≤ L → Measurable (projectPositions (n := n) (ENNReal.ofReal L)) :=
    fun L hL => (Foundations.projectedPositionVariation.1 _ (ENNReal.one_le_ofReal.2 hL)
      ENNReal.ofReal_lt_top n).1
  have hfix (X : Fin n → Plane) :
      ∀ᶠ L in atTop, f (projectPositions (ENNReal.ofReal L) X) = f X := by
    refine eventually_atTop.2 ⟨2 * ∑ a, ∑ i, |X a i| + 1, fun L hL => ?_⟩
    congr 1
    funext a
    have hS : 0 ≤ ∑ a, ∑ i, |X a i| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine torusRepresentative_of_mem (by linarith) fun i => ?_
    have h1 : |X a i| ≤ ∑ i, |X a i| :=
      Finset.single_le_sum (f := fun i => |X a i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 : ∑ i, |X a i| ≤ ∑ a, ∑ i, |X a i| :=
      Finset.single_le_sum (f := fun a => ∑ i, |X a i|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a)
    linarith
  have hdom (μ : Measure (Fin n → Plane)) [IsFiniteMeasure μ] :
      Tendsto (fun L : ℝ => ∫ X, f (projectPositions (ENNReal.ofReal L) X) ∂μ) atTop
        (𝓝 (∫ X, f X ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_
      (integrable_const M) (ae_of_all _ fun X => tendsto_const_nhds.congr' (EventuallyEq.symm (hfix X)))
    · filter_upwards [eventually_ge_atTop 1] with L hL
      exact (hfm.comp (hπ L hL)).aestronglyMeasurable
    · exact Eventually.of_forall fun L => ae_of_all _ fun X => by
        simpa only [Real.norm_eq_abs] using hM _
  have h := (hdom B.toJordanDecomposition.posPart).sub (hdom B.toJordanDecomposition.negPart)
  rw [← integrateSigned_eq_jordan B hfm hM] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with L hL
  rw [OneStep.signedIntegral_map_bdd B (hπ L hL) hfm hM]
  exact (integrateSigned_eq_jordan B (hfm.comp (hπ L hL)) fun X => hM _).symm

end KPZ.Weak.TwoPoints
