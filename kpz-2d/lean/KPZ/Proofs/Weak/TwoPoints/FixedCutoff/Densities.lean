module

public import KPZ.Proofs.Weak.TwoPoints.FixedCutoff.KernelIdentity
public import KPZ.Proofs.Weak.TwoPoints.FixedCutoff.CellLaw
import KPZ.Proofs.Common.Cell

/-!
# Paper 1, Remark 6.7, step 1: the free law and the coefficient of order one

The kernel `a_{d,l}` is bounded and measurable (its three integrals over `σ` decay
exponentially), so `p_1^{⊗2}` and `p_1^{⊗2} a_{d,l}` on the fundamental square are projected
signed measures, and they integrate a bounded test `f` to `∫ f dm⊗m` and `∫ f a_{d,l} dm⊗m`, with
`m = p_1 dx` on the cell.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Weak.TwoPoints.FixedCutoff

variable {η : Mollifier} {d : ℝ} {l : ℝ≥0∞}

/-- The integrals over `r > 0` of `k_{2r+b} - l⁻²` are bounded uniformly in `b ≥ 0` and the
point. -/
theorem abs_integral_shift_le (hd : 0 < d) (hd1 : d ≤ 1) (hl : 1 ≤ l) (hlt : l < ⊤) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ b : ℝ, 0 ≤ b → ∀ X,
      |∫ r in Ioi (0 : ℝ), (kt η d l (2 * r + b) X - zeroMode l)| ≤ B := by
  obtain ⟨c, M, hc, hM, h⟩ := kt_shift_decay (η := η) hd hd1 hl hlt
  refine ⟨∫ r in Ioi (0 : ℝ), M * Real.exp (-c * r),
    setIntegral_nonneg measurableSet_Ioi fun r _ => by positivity, fun b hb X => ?_⟩
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le ((exp_neg_integrableOn_Ioi 0 hc).const_mul M)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => by
      rw [Real.norm_eq_abs]; exact h b hb r hr X)

/-- **The kernel `a_{d,l}` is bounded.** -/
theorem abs_twoPointsTorusKernel_le (hd : 0 < d) (hd1 : d ≤ 1) (hl : 1 ≤ l) (hlt : l < ⊤) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ y z, |twoPointsTorusKernel η d l y z| ≤ A := by
  obtain ⟨B, hB, h⟩ := abs_integral_shift_le (η := η) hd hd1 hl hlt
  refine ⟨8 * B, by positivity, fun y z => ?_⟩
  have h0 : |covL η d l (y - z)| ≤ B := by
    have := h 0 le_rfl (y - z)
    simp only [add_zero] at this
    exact this
  have h1 (x : Plane) : |cov1 η d l x| ≤ B := h 1 zero_le_one x
  have h2 : |cov2 η d l| ≤ B := h 2 zero_le_two 0
  rw [twoPointsTorusKernel_eq hd hd1 hl hlt]
  have a0 := abs_le.1 h0
  have a1 := abs_le.1 (h1 y)
  have a2 := abs_le.1 (h1 z)
  have a3 := abs_le.1 h2
  exact abs_le.2 ⟨by linarith [a0.1, a1.2, a2.2, a3.1], by linarith [a0.2, a1.1, a2.1, a3.2]⟩

theorem measurable_covL : Measurable (covL η d l) := by
  have hF : Measurable fun q : ℝ × Plane => kt η d l (2 * q.1) q.2 - zeroMode l :=
    (measurable_kt.comp ((measurable_const.mul measurable_fst).prodMk measurable_snd)).sub_const _
  change Measurable fun X => ∫ r in Ioi (0 : ℝ), (kt η d l (2 * r) X - zeroMode l)
  exact (hF.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioi (0 : ℝ)))).measurable

theorem measurable_cov1 : Measurable (cov1 η d l) := by
  change Measurable fun X => ∫ r in Ioi (0 : ℝ), (kt η d l (2 * r + 1) X - zeroMode l)
  exact ((measurable_kt_shift (η := η) (d := d) (l := l) 1).stronglyMeasurable.integral_prod_left'
    (μ := volume.restrict (Ioi (0 : ℝ)))).measurable

/-- **The kernel `a_{d,l}` is measurable.** -/
theorem measurable_twoPointsTorusKernel (hd : 0 < d) (hd1 : d ≤ 1) (hl : 1 ≤ l) (hlt : l < ⊤) :
    Measurable fun p : Plane × Plane => twoPointsTorusKernel η d l p.1 p.2 := by
  have he : (fun p : Plane × Plane => twoPointsTorusKernel η d l p.1 p.2) = fun p =>
      covL η d l (p.1 - p.2) - 2 * cov1 η d l p.1 - 2 * cov1 η d l p.2 + 3 * cov2 η d l :=
    funext fun p => twoPointsTorusKernel_eq hd hd1 hl hlt p.1 p.2
  rw [he]
  have m0 : Measurable fun p : Plane × Plane => covL η d l (p.1 - p.2) :=
    measurable_covL.comp (measurable_fst.sub measurable_snd)
  have m1 : Measurable fun p : Plane × Plane => cov1 η d l p.1 :=
    measurable_cov1.comp measurable_fst
  have m2 : Measurable fun p : Plane × Plane => cov1 η d l p.2 :=
    measurable_cov1.comp measurable_snd
  exact ((m0.sub (m1.const_mul 2)).sub (m2.const_mul 2)).add_const _

theorem isFiniteMeasure_twoPointsCell (hl : 1 ≤ l) (hlt : l < ⊤) :
    IsFiniteMeasure (volume.restrict (twoPointsCell l)) := by
  have := KPZ.isFiniteMeasure_cell (zero_lt_one.trans_le hl) hlt
  rw [volume_restrict_twoPointsCell]
  infer_instance

theorem measurable_P1_pair :
    Measurable fun X : Fin 2 → Plane =>
      periodize l (heatKernel 1) (X 0) * periodize l (heatKernel 1) (X 1) :=
  (measurable_P1'.comp (measurable_pi_apply 0)).mul (measurable_P1'.comp (measurable_pi_apply 1))

theorem integrable_free (hl : 1 ≤ l) (hlt : l < ⊤) :
    Integrable (fun X : Fin 2 → Plane =>
      periodize l (heatKernel 1) (X 0) * periodize l (heatKernel 1) (X 1))
      (volume.restrict (twoPointsCell l)) := by
  have := isFiniteMeasure_twoPointsCell hl hlt
  obtain ⟨B, hB⟩ := P1_bounded hl hlt
  refine Integrable.of_bound measurable_P1_pair.aestronglyMeasurable (B * B)
    (ae_of_all _ fun X => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hB _) (hB _) (abs_nonneg _) ((abs_nonneg _).trans (hB 0))

theorem integrable_firstOrder (hd : 0 < d) (hd1 : d ≤ 1) (hl : 1 ≤ l) (hlt : l < ⊤) :
    Integrable (fun X : Fin 2 → Plane =>
      periodize l (heatKernel 1) (X 0) * periodize l (heatKernel 1) (X 1) *
        twoPointsTorusKernel η d l (X 0) (X 1)) (volume.restrict (twoPointsCell l)) := by
  have := isFiniteMeasure_twoPointsCell hl hlt
  obtain ⟨B, hB⟩ := P1_bounded hl hlt
  obtain ⟨A, -, hA⟩ := abs_twoPointsTorusKernel_le (η := η) hd hd1 hl hlt
  have hm : Measurable fun X : Fin 2 → Plane => twoPointsTorusKernel η d l (X 0) (X 1) := by
    have h : Measurable ((fun p : Plane × Plane => twoPointsTorusKernel η d l p.1 p.2) ∘
        fun X : Fin 2 → Plane => (X 0, X 1)) :=
      (measurable_twoPointsTorusKernel (η := η) hd hd1 hl hlt).comp
        ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
    have e : ((fun p : Plane × Plane => twoPointsTorusKernel η d l p.1 p.2) ∘
        fun X : Fin 2 → Plane => (X 0, X 1)) =
        fun X : Fin 2 → Plane => twoPointsTorusKernel η d l (X 0) (X 1) := by
      funext X
      simp only [Function.comp_apply]
    rwa [e] at h
  have hm2 : Measurable fun X : Fin 2 → Plane =>
      periodize l (heatKernel 1) (X 0) * periodize l (heatKernel 1) (X 1) *
        twoPointsTorusKernel η d l (X 0) (X 1) :=
    Measurable.mul (f := fun X : Fin 2 → Plane =>
      periodize l (heatKernel 1) (X 0) * periodize l (heatKernel 1) (X 1)) measurable_P1_pair hm
  refine Integrable.of_bound hm2.aestronglyMeasurable (B * B * A) (ae_of_all _ fun X => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  exact mul_le_mul (mul_le_mul (hB _) (hB _) (abs_nonneg _) hB0) (hA _ _) (abs_nonneg _)
    (mul_nonneg hB0 hB0)

/-- **The free law integrates a test to `∫ f dm⊗m`.** -/
theorem integrateSigned_free (hl : 1 ≤ l) (hlt : l < ⊤) {f : (Fin 2 → Plane) → ℝ}
    (hf : Measurable f) (hf1 : ∀ X, |f X| ≤ 1) :
    integrateSigned (twoPointsTorusFree l) f =
      ∫ p, f ![p.1, p.2] ∂(cellLaw l).prod (cellLaw l) := by
  rw [twoPointsTorusFree, integrateSigned_withDensityᵥ (integrable_free hl hlt) hf hf1,
    integral_twoPointsCell, integral_cellLaw_prod hl hlt]
  rfl

/-- **The coefficient of order one integrates a test to `∫ f a_{d,l} dm⊗m`.** -/
theorem integrateSigned_firstOrder (hd : 0 < d) (hd1 : d ≤ 1) (hl : 1 ≤ l) (hlt : l < ⊤)
    {f : (Fin 2 → Plane) → ℝ} (hf : Measurable f) (hf1 : ∀ X, |f X| ≤ 1) :
    integrateSigned (twoPointsTorusFirstOrder η d l) f =
      ∫ p, f ![p.1, p.2] * twoPointsTorusKernel η d l p.1 p.2 ∂(cellLaw l).prod (cellLaw l) := by
  rw [twoPointsTorusFirstOrder, integrateSigned_withDensityᵥ
    (integrable_firstOrder hd hd1 hl hlt) hf hf1, integral_twoPointsCell,
    integral_cellLaw_prod hl hlt]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  change periodize l (heatKernel 1) p.1 * periodize l (heatKernel 1) p.2 *
      twoPointsTorusKernel η d l p.1 p.2 * f ![p.1, p.2] = _
  ring

theorem isProjected_free (hl : 1 ≤ l) (hlt : l < ⊤) :
    IsProjectedMeasure l (twoPointsTorusFree l) :=
  isProjected_withDensityᵥ hl hlt (integrable_free hl hlt)

theorem isProjected_firstOrder (hd : 0 < d) (hd1 : d ≤ 1) (hl : 1 ≤ l) (hlt : l < ⊤) :
    IsProjectedMeasure l (twoPointsTorusFirstOrder η d l) :=
  isProjected_withDensityᵥ hl hlt (integrable_firstOrder hd hd1 hl hlt)

end KPZ.Weak.TwoPoints.FixedCutoff
