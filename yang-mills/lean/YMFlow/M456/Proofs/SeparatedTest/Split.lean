module

public import YMFlow.M456.Statements.Common
public import YMFlow.M456.Proofs.SeparatedTest.Cov
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# l.separatedtest, helper: the last step (13:432-434)

`‖f‖₆ ≤ b ⇒ ∫ f⁶ ≤ b⁶`, and the split `cov(P + D, Y) ≥ cov(P, Y) - (t∫D² + var Y / t)/2` (pointwise AM-GM; the
paper uses Cauchy–Schwarz, `t = α^{1/2}` gives the same bound) for continuous functions on a compact space.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow.M456.Proofs.SeparatedTest

section

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-- From `‖f‖_{L⁶} ≤ b` for a bounded `f`: `∫ f⁶ ≤ b⁶`. -/
theorem integral_pow6_le [IsFiniteMeasure μ] {f : Ω → ℝ} {b M : ℝ} (h : M456.LpLe μ 6 f b) (hb : 0 ≤ b)
    (hM : ∀ x, |f x| ≤ M) : ∫ x, f x ^ 6 ∂μ ≤ b ^ 6 := by
  have hf : MemLp f 6 μ :=
    MemLp.of_bound h.1 M (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hM x)
  have e := hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
  have h6 : ((6 : ENNReal)).toReal = ((6 : ℕ) : ℝ) := by norm_num
  have hI : ∫ x, ‖f x‖ ^ ((6 : ℕ) : ℝ) ∂μ = ∫ x, f x ^ 6 ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Real.norm_eq_abs]
    rw [Real.rpow_natCast, Even.pow_abs ⟨3, rfl⟩]
  rw [h6, hI] at e
  have h2 := h.2
  rw [e, ENNReal.ofReal_le_ofReal_iff hb] at h2
  have h0 : 0 ≤ ∫ x, f x ^ 6 ∂μ := integral_nonneg fun x => by positivity
  calc ∫ x, f x ^ 6 ∂μ = ((∫ x, f x ^ 6 ∂μ) ^ (((6 : ℕ) : ℝ))⁻¹) ^ 6 := by
        rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul h0]
        norm_num
    _ ≤ b ^ 6 := pow_le_pow_left₀ (by positivity) h2 6

variable [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω]

theorem integrable_of_cont [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- `∫ (D - ED)² ≤ ∫ D²`. -/
theorem var_le [IsProbabilityMeasure μ] {D : Ω → ℝ} (hD : Continuous D) :
    ∫ x, (D x - ∫ y, D y ∂μ) * (D x - ∫ y, D y ∂μ) ∂μ ≤ ∫ x, D x ^ 2 ∂μ := by
  rw [cov_eq (integrable_of_cont hD) (integrable_of_cont hD) (integrable_of_cont (hD.mul hD))]
  have : 0 ≤ (∫ x, D x ∂μ) * ∫ x, D x ∂μ := mul_self_nonneg _
  simp only [← sq] at this ⊢
  linarith

/-- `cov(D, Y) ≥ -(t∫D² + var Y / t)/2` for `t > 0` (AM-GM). -/
theorem cov_lower [IsProbabilityMeasure μ] {D Y : Ω → ℝ} (hD : Continuous D) (hY : Continuous Y) {t : ℝ}
    (ht : 0 < t) :
    -(t * ∫ x, D x ^ 2 ∂μ + (∫ x, (Y x - ∫ y, Y y ∂μ) ^ 2 ∂μ) / t) / 2 ≤
      ∫ x, (D x - ∫ y, D y ∂μ) * (Y x - ∫ y, Y y ∂μ) ∂μ := by
  set a := ∫ y, D y ∂μ
  set b := ∫ y, Y y ∂μ
  have hd : Continuous fun x => D x - a := hD.sub continuous_const
  have hy : Continuous fun x => Y x - b := hY.sub continuous_const
  have hpt : ∀ x, -(t * ((D x - a) * (D x - a)) + (Y x - b) ^ 2 / t) / 2 ≤ (D x - a) * (Y x - b) := by
    intro x
    have h1 : 0 ≤ (t * (D x - a) + (Y x - b)) ^ 2 / t := by positivity
    have h2 : (t * (D x - a) + (Y x - b)) ^ 2 / t =
        t * ((D x - a) * (D x - a)) + 2 * ((D x - a) * (Y x - b)) + (Y x - b) ^ 2 / t := by
      field_simp
      ring
    linarith
  have i1 : Integrable (fun x => t * ((D x - a) * (D x - a))) μ := integrable_of_cont (by fun_prop)
  have i2 : Integrable (fun x => (Y x - b) ^ 2 / t) μ := integrable_of_cont (by fun_prop)
  have hint := integral_mono (f := fun x => -(t * ((D x - a) * (D x - a)) + (Y x - b) ^ 2 / t) / 2)
    (integrable_of_cont (by fun_prop)) (integrable_of_cont (μ := μ)
    (show Continuous fun x => (D x - a) * (Y x - b) by fun_prop)) hpt
  have e1 : ∫ x, -(t * ((D x - a) * (D x - a)) + (Y x - b) ^ 2 / t) / 2 ∂μ =
      -(t * ∫ x, (D x - a) * (D x - a) ∂μ + (∫ x, (Y x - b) ^ 2 ∂μ) / t) / 2 := by
    rw [integral_div, integral_neg, integral_add i1 i2, integral_const_mul, integral_div]
  have hv := var_le (μ := μ) hD
  rw [e1] at hint
  have : t * ∫ x, (D x - a) * (D x - a) ∂μ ≤ t * ∫ x, D x ^ 2 ∂μ := mul_le_mul_of_nonneg_left hv ht.le
  linarith

/-- `cov(P + D, Y) ≥ cov(P, Y) - (t∫D² + var Y / t)/2`. -/
theorem cov_add_lower [IsProbabilityMeasure μ] {P D Y : Ω → ℝ} (hP : Continuous P) (hD : Continuous D)
    (hY : Continuous Y) {t : ℝ} (ht : 0 < t) :
    ∫ x, (P x - ∫ y, P y ∂μ) * (Y x - ∫ y, Y y ∂μ) ∂μ -
        (t * ∫ x, D x ^ 2 ∂μ + (∫ x, (Y x - ∫ y, Y y ∂μ) ^ 2 ∂μ) / t) / 2 ≤
      ∫ x, (P x + D x - ∫ y, P y + D y ∂μ) * (Y x - ∫ y, Y y ∂μ) ∂μ := by
  have e : ∀ x, (P x + D x - ∫ y, P y + D y ∂μ) * (Y x - ∫ y, Y y ∂μ) =
      (P x - ∫ y, P y ∂μ) * (Y x - ∫ y, Y y ∂μ) + (D x - ∫ y, D y ∂μ) * (Y x - ∫ y, Y y ∂μ) := by
    intro x
    rw [integral_add (integrable_of_cont hP) (integrable_of_cont hD)]
    ring
  simp_rw [e]
  rw [integral_add (integrable_of_cont (by fun_prop)) (integrable_of_cont (by fun_prop))]
  linarith [cov_lower (μ := μ) hD hY ht]

end

end YMFlow.M456.Proofs.SeparatedTest
