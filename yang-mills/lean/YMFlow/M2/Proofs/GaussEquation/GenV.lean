module
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import YMFlow.Lib.Taylor.Taylor02
import YMFlow.Lib.Taylor.Taylor07

/-!
# x.gaussequation, helper: parametric Gaussian integrals with values in a normed space

The derivative in `A` of `A ↦ ∫_0^1 ∫ Ψ(XX A J T θ x) dμ dθ` for `Ψ : W → V` (M1 `hasFDerivAt_gint`, there
for `V = ℝ`), the continuity in `A` of these integrals, and their polynomial bounds in `A`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric
open scoped Interval

namespace YMFlow.M2.Proofs.GaussEquation

variable {ι : Type} [Fintype ι] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

omit [NormedSpace ℝ W] [NormedSpace ℝ V] [CompleteSpace V] in
theorem PB_nonneg {Ψ : W → V} {C : ℝ} {q : ℕ} (hb : Lib.Taylor.PB Ψ C q) : 0 ≤ C := by
  have := hb 0
  simp only [norm_zero, add_zero, one_pow, mul_one] at this
  exact (norm_nonneg _).trans this

omit [CompleteSpace V] in
theorem hasFDerivAt_gint1V (μ : Measure (EuclideanSpace ℝ ι)) [IsGaussian μ] {Ψ : W → V}
    (hΨ : ContDiff ℝ 1 Ψ) {C : ℝ} {q : ℕ} (hb : Lib.Taylor.PB Ψ C q) (hb' : Lib.Taylor.PB (fderiv ℝ Ψ) C q) (J : W)
    (T : EuclideanSpace ℝ ι →L[ℝ] W) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (A0 : W) :
    HasFDerivAt (fun A' => ∫ x, Ψ (Lib.Taylor.XX A' J T θ x) ∂μ)
      (∫ x, θ • fderiv ℝ Ψ (Lib.Taylor.XX A0 J T θ x) ∂μ) A0 := by
  have hcΨ : Continuous Ψ := hΨ.continuous
  have hcd : Continuous (fderiv ℝ Ψ) := hΨ.continuous_fderiv one_ne_zero
  set R : ℝ := ‖A0‖ + 1 + ‖J‖ + ‖T‖ with hR
  have hRb : ∀ A' ∈ ball A0 1, ‖A'‖ + ‖J‖ + ‖T‖ ≤ R := by
    intro A' hA'
    rw [mem_ball_iff_norm] at hA'
    have := norm_sub_norm_le A' A0
    linarith
  have hR0 : ‖A0‖ + ‖J‖ + ‖T‖ ≤ R := hRb A0 (mem_ball_self one_pos)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (E := V) (H := W) (s := ball A0 1)
    (F := fun A' x => Ψ (Lib.Taylor.XX A' J T θ x)) (F' := fun A' x => θ • fderiv ℝ Ψ (Lib.Taylor.XX A' J T θ x))
    (ball_mem_nhds A0 one_pos)
    (bound := fun x : EuclideanSpace ℝ ι => C * ((1 + R) ^ q * (1 + ‖x‖) ^ q)) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun A' =>
      (hcΨ.comp (by unfold Lib.Taylor.XX; fun_prop)).aestronglyMeasurable
  · exact Lib.Taylor.integrable_of_poly μ ((hcΨ.comp (Lib.Taylor.continuous_XX_x A0 J T θ)).aestronglyMeasurable)
      (C * (1 + R) ^ q) q fun x => by rw [mul_assoc]; exact Lib.Taylor.PB_XX hb h0 h1 hR0 x
  · exact Continuous.aestronglyMeasurable
      (f := fun x => θ • fderiv ℝ Ψ (Lib.Taylor.XX A0 J T θ x))
      ((hcd.comp (Lib.Taylor.continuous_XX_x A0 J T θ)).const_smul θ)
  · refine ae_of_all _ fun x A' hA' => ?_
    rw [norm_smul, Real.norm_of_nonneg h0]
    refine le_trans ?_ (Lib.Taylor.PB_XX hb' h0 h1 (hRb A' hA') x)
    have := norm_nonneg (fderiv ℝ Ψ (Lib.Taylor.XX A' J T θ x))
    nlinarith
  · exact (Lib.Taylor.integrable_poly μ q).const_mul ((1 + R) ^ q) |>.const_mul C |> fun h => by
      simpa [mul_assoc] using h
  · refine ae_of_all _ fun x A' _ => ?_
    have h := (hΨ.differentiable one_ne_zero (Lib.Taylor.XX A' J T θ x)).hasFDerivAt.comp A'
      (Lib.Taylor.hasFDerivAt_XX J T θ x A')
    have h2 : θ • fderiv ℝ Ψ (Lib.Taylor.XX A' J T θ x) =
        (fderiv ℝ Ψ (Lib.Taylor.XX A' J T θ x)).comp (θ • ContinuousLinearMap.id ℝ W) := by
      ext u; simp
    rw [h2]
    exact h

theorem hasFDerivAt_gintV (μ : Measure (EuclideanSpace ℝ ι)) [IsGaussian μ] {Ψ : W → V}
    (hΨ : ContDiff ℝ 1 Ψ) {C : ℝ} {q : ℕ} (hb : Lib.Taylor.PB Ψ C q) (hb' : Lib.Taylor.PB (fderiv ℝ Ψ) C q) (J : W)
    (T : EuclideanSpace ℝ ι →L[ℝ] W) (A0 : W) :
    HasFDerivAt (fun A' => ∫ θ in (0 : ℝ)..1, ∫ x, Ψ (Lib.Taylor.XX A' J T θ x) ∂μ)
      (∫ θ in (0 : ℝ)..1, ∫ x, θ • fderiv ℝ Ψ (Lib.Taylor.XX A0 J T θ x) ∂μ) A0 := by
  have hcΨ : Continuous Ψ := hΨ.continuous
  have hcd : Continuous (fderiv ℝ Ψ) := hΨ.continuous_fderiv one_ne_zero
  set R : ℝ := ‖A0‖ + 1 + ‖J‖ + ‖T‖ with hR
  have hRb : ∀ A' ∈ ball A0 1, ‖A'‖ + ‖J‖ + ‖T‖ ≤ R := by
    intro A' hA'
    rw [mem_ball_iff_norm] at hA'
    have := norm_sub_norm_le A' A0
    linarith
  have hmeas : ∀ A' : W, AEStronglyMeasurable (fun θ : ℝ => ∫ x, Ψ (Lib.Taylor.XX A' J T θ x) ∂μ)
      (volume.restrict (Ι (0 : ℝ) 1)) := fun A' => by
    rw [uIoc_of_le zero_le_one]
    exact ((Lib.Taylor.continuousOn_gint μ hcΨ hb A' J T).mono Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc
  have hcont' : ContinuousOn (fun θ : ℝ => ∫ x, fderiv ℝ Ψ (Lib.Taylor.XX A0 J T θ x) ∂μ) (Icc 0 1) :=
    Lib.Taylor.continuousOn_gint μ hcd hb' A0 J T
  have hint : ∀ θ : ℝ, ∫ x, θ • fderiv ℝ Ψ (Lib.Taylor.XX A0 J T θ x) ∂μ =
      θ • ∫ x, fderiv ℝ Ψ (Lib.Taylor.XX A0 J T θ x) ∂μ := fun θ => integral_smul _ _
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le'' (H := W)
    (s := ball A0 1) (μ := volume) (a := 0) (b := 1)
    (F := fun A' θ => ∫ x, Ψ (Lib.Taylor.XX A' J T θ x) ∂μ)
    (F' := fun A' θ => ∫ x, θ • fderiv ℝ Ψ (Lib.Taylor.XX A' J T θ x) ∂μ)
    (bound := fun _ => ∫ x, C * ((1 + R) ^ q * (1 + ‖x‖) ^ q) ∂μ)
    (ball_mem_nhds A0 one_pos) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall hmeas
  · exact (Lib.Taylor.continuousOn_gint μ hcΨ hb A0 J T).intervalIntegrable_of_Icc zero_le_one
  · simp_rw [hint]
    rw [uIoc_of_le zero_le_one]
    exact (continuousOn_id.smul hcont' |>.mono Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc
  · refine (ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun θ hθ A' hA' => ?_)
    rw [uIoc_of_le zero_le_one] at hθ
    have hθ0 : 0 ≤ θ := hθ.1.le
    have hθ1 : θ ≤ 1 := hθ.2
    have hint2 : Integrable (fun x : EuclideanSpace ℝ ι => C * ((1 + R) ^ q * (1 + ‖x‖) ^ q)) μ :=
      ((Lib.Taylor.integrable_poly μ q).const_mul _).const_mul _
    refine (norm_integral_le_of_norm_le hint2 (ae_of_all _ fun x => ?_))
    rw [norm_smul, Real.norm_of_nonneg hθ0]
    refine le_trans ?_ (Lib.Taylor.PB_XX hb' hθ0 hθ1 (hRb A' hA') x)
    have := norm_nonneg (fderiv ℝ Ψ (Lib.Taylor.XX A' J T θ x))
    nlinarith
  · exact intervalIntegrable_const
  · refine (ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun θ hθ A' _ => ?_)
    rw [uIoc_of_le zero_le_one] at hθ
    exact hasFDerivAt_gint1V μ hΨ hb hb' J T hθ.1.le hθ.2 A'

omit [CompleteSpace V] in
/-- Continuity in `A` of the Gaussian integral, for `θ ∈ [0,1]`. -/
theorem continuous_gint_A (μ : Measure (EuclideanSpace ℝ ι)) [IsGaussian μ] {Ψ : W → V}
    (hΨ : Continuous Ψ) {C : ℝ} {q : ℕ} (hb : Lib.Taylor.PB Ψ C q) (J : W) (T : EuclideanSpace ℝ ι →L[ℝ] W)
    {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Continuous (fun A => ∫ x, Ψ (Lib.Taylor.XX A J T θ x) ∂μ) := by
  refine continuous_iff_continuousAt.2 fun A0 => ?_
  set R : ℝ := ‖A0‖ + 1 + ‖J‖ + ‖T‖ with hR
  have hRb : ∀ A' ∈ ball A0 1, ‖A'‖ + ‖J‖ + ‖T‖ ≤ R := by
    intro A' hA'
    rw [mem_ball_iff_norm] at hA'
    have := norm_sub_norm_le A' A0
    linarith
  refine continuousAt_of_dominated (bound := fun x => C * ((1 + R) ^ q * (1 + ‖x‖) ^ q)) ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun A =>
      (hΨ.comp (Lib.Taylor.continuous_XX_x A J T θ)).aestronglyMeasurable
  · exact Filter.eventually_of_mem (ball_mem_nhds A0 one_pos) fun A hA =>
      ae_of_all _ fun x => Lib.Taylor.PB_XX hb h0 h1 (hRb A hA) x
  · exact ((Lib.Taylor.integrable_poly μ q).const_mul _).const_mul _
  · exact ae_of_all _ fun x => (hΨ.comp (by unfold Lib.Taylor.XX; fun_prop)).continuousAt

/-- Continuity in `A` of the double integral `∫_0^1 ∫ θ Ψ(XX A J T θ x) dμ dθ`. -/
theorem continuous_dint_A (μ : Measure (EuclideanSpace ℝ ι)) [IsGaussian μ] {Ψ : W → V}
    (hΨ : Continuous Ψ) {C : ℝ} {q : ℕ} (hb : Lib.Taylor.PB Ψ C q) (J : W)
    (T : EuclideanSpace ℝ ι →L[ℝ] W) :
    Continuous (fun A => ∫ θ in (0 : ℝ)..1, ∫ x, θ • Ψ (Lib.Taylor.XX A J T θ x) ∂μ) := by
  have hint : ∀ (A : W) (θ : ℝ), ∫ x, θ • Ψ (Lib.Taylor.XX A J T θ x) ∂μ = θ • ∫ x, Ψ (Lib.Taylor.XX A J T θ x) ∂μ :=
    fun A θ => integral_smul _ _
  simp_rw [hint]
  refine continuous_iff_continuousAt.2 fun A0 => ?_
  set R : ℝ := ‖A0‖ + 1 + ‖J‖ + ‖T‖ with hR
  have hRb : ∀ A' ∈ ball A0 1, ‖A'‖ + ‖J‖ + ‖T‖ ≤ R := by
    intro A' hA'
    rw [mem_ball_iff_norm] at hA'
    have := norm_sub_norm_le A' A0
    linarith
  have hint2 : Integrable (fun x : EuclideanSpace ℝ ι => C * ((1 + R) ^ q * (1 + ‖x‖) ^ q)) μ :=
    ((Lib.Taylor.integrable_poly μ q).const_mul _).const_mul _
  refine intervalIntegral.continuousAt_of_dominated_interval
    (bound := fun _ => ∫ x, C * ((1 + R) ^ q * (1 + ‖x‖) ^ q) ∂μ) ?_ ?_ intervalIntegrable_const ?_
  · refine Filter.Eventually.of_forall fun A => ?_
    rw [uIoc_of_le zero_le_one]
    exact ((continuousOn_id.smul (Lib.Taylor.continuousOn_gint μ hΨ hb A J T)).mono
      Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · refine Filter.eventually_of_mem (ball_mem_nhds A0 one_pos) fun A hA => ae_of_all _ fun θ hθ => ?_
    rw [uIoc_of_le zero_le_one] at hθ
    rw [norm_smul, Real.norm_of_nonneg hθ.1.le]
    refine (mul_le_of_le_one_left (norm_nonneg _) hθ.2).trans ?_
    exact norm_integral_le_of_norm_le hint2
      (ae_of_all _ fun x => Lib.Taylor.PB_XX hb hθ.1.le hθ.2 (hRb A hA) x)
  · refine ae_of_all _ fun θ hθ => ?_
    rw [uIoc_of_le zero_le_one] at hθ
    exact ((continuous_gint_A μ hΨ hb J T hθ.1.le hθ.2).const_smul θ).continuousAt

/-- `∫ (1 + ‖x‖)^q dμ`. -/
def Mq (μ : Measure (EuclideanSpace ℝ ι)) (q : ℕ) : ℝ := ∫ x, (1 + ‖x‖) ^ q ∂μ

theorem Mq_nonneg (μ : Measure (EuclideanSpace ℝ ι)) (q : ℕ) : 0 ≤ Mq μ q :=
  integral_nonneg fun x => by positivity

omit [NormedSpace ℝ W] in
theorem one_add_norm_add_le (A : W) (R0 : ℝ) (hR0 : 0 ≤ R0) (q : ℕ) :
    (1 + (‖A‖ + R0)) ^ q ≤ (1 + R0) ^ q * (1 + ‖A‖) ^ q := by
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ q
  nlinarith [norm_nonneg A]

omit [CompleteSpace V] in
/-- The polynomial bound in `A` of the Gaussian integral. -/
theorem norm_gint_le (μ : Measure (EuclideanSpace ℝ ι)) [IsGaussian μ] {Ψ : W → V}
    {C : ℝ} {q : ℕ} (hb : Lib.Taylor.PB Ψ C q) (J : W) (T : EuclideanSpace ℝ ι →L[ℝ] W) {θ : ℝ} (h0 : 0 ≤ θ)
    (h1 : θ ≤ 1) (A : W) :
    ‖∫ x, Ψ (Lib.Taylor.XX A J T θ x) ∂μ‖ ≤ C * (1 + (‖J‖ + ‖T‖)) ^ q * Mq μ q * (1 + ‖A‖) ^ q := by
  have hC := PB_nonneg hb
  have hint2 : Integrable (fun x : EuclideanSpace ℝ ι =>
      C * ((1 + (‖A‖ + ‖J‖ + ‖T‖)) ^ q * (1 + ‖x‖) ^ q)) μ :=
    ((Lib.Taylor.integrable_poly μ q).const_mul _).const_mul _
  refine (norm_integral_le_of_norm_le hint2 (ae_of_all _ fun x => Lib.Taylor.PB_XX hb h0 h1 le_rfl x)).trans ?_
  rw [integral_const_mul, integral_const_mul]
  have hM : 0 ≤ Mq μ q := integral_nonneg fun x => by positivity
  have := one_add_norm_add_le A (‖J‖ + ‖T‖) (by positivity) q
  rw [show ‖A‖ + ‖J‖ + ‖T‖ = ‖A‖ + (‖J‖ + ‖T‖) by ring]
  calc C * ((1 + (‖A‖ + (‖J‖ + ‖T‖))) ^ q * ∫ x, (1 + ‖x‖) ^ q ∂μ)
      ≤ C * (((1 + (‖J‖ + ‖T‖)) ^ q * (1 + ‖A‖) ^ q) * Mq μ q) := by
        unfold Mq; gcongr
    _ = _ := by ring

omit [CompleteSpace V] in
/-- The polynomial bound in `A` of the double integral. -/
theorem norm_dint_le (μ : Measure (EuclideanSpace ℝ ι)) [IsGaussian μ] {Ψ : W → V}
    {C : ℝ} {q : ℕ} (hb : Lib.Taylor.PB Ψ C q) (J : W) (T : EuclideanSpace ℝ ι →L[ℝ] W) (A : W) :
    ‖∫ θ in (0 : ℝ)..1, ∫ x, θ • Ψ (Lib.Taylor.XX A J T θ x) ∂μ‖ ≤
      C * (1 + (‖J‖ + ‖T‖)) ^ q * Mq μ q * (1 + ‖A‖) ^ q := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C * (1 + (‖J‖ + ‖T‖)) ^ q *
    Mq μ q * (1 + ‖A‖) ^ q) fun θ hθ => ?_).trans (by simp)
  rw [uIoc_of_le zero_le_one] at hθ
  rw [integral_smul, norm_smul, Real.norm_of_nonneg hθ.1.le]
  exact (mul_le_of_le_one_left (norm_nonneg _) hθ.2).trans (norm_gint_le μ hb J T hθ.1.le hθ.2 A)

omit [CompleteSpace V] in
/-- The polynomial bound in `A` of the single interval integral `∫_0^1 ∫ Ψ(XX A J T θ x) dμ dθ`. -/
theorem norm_iint_le (μ : Measure (EuclideanSpace ℝ ι)) [IsGaussian μ] {Ψ : W → V}
    {C : ℝ} {q : ℕ} (hb : Lib.Taylor.PB Ψ C q) (J : W) (T : EuclideanSpace ℝ ι →L[ℝ] W) (A : W) :
    ‖∫ θ in (0 : ℝ)..1, ∫ x, Ψ (Lib.Taylor.XX A J T θ x) ∂μ‖ ≤
      C * (1 + (‖J‖ + ‖T‖)) ^ q * Mq μ q * (1 + ‖A‖) ^ q := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C * (1 + (‖J‖ + ‖T‖)) ^ q *
    Mq μ q * (1 + ‖A‖) ^ q) fun θ hθ => ?_).trans (by simp)
  rw [uIoc_of_le zero_le_one] at hθ
  exact norm_gint_le μ hb J T hθ.1.le hθ.2 A

end YMFlow.M2.Proofs.GaussEquation
