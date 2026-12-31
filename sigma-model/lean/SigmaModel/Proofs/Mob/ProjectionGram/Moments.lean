module

public import SigmaModel.Proofs.Cost.PathMoments.Tail
public import SigmaModel.Proofs.Cost.PathMoments.Spatial
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Measurable versions of the truncated moment recurrence, L5324–L5327. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.MobProjectionGramAux

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
theorem integral_power_bound {m K : ℝ} (hm : 0 < m) (hK : 0 ≤ K)
    {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) (hf₀ : ∀ q, 0 ≤ f q)
    (hfi : Integrable (fun q => f q ^ m) μ)
    (h : eLpNorm f (ENNReal.ofReal m) μ ≤ ENNReal.ofReal K) :
    (∫ q, f q ^ m ∂μ) ≤ K ^ m := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hm) ENNReal.ofReal_ne_top
    hf, ENNReal.toReal_ofReal hm.le, one_div] at h
  have hh := (ENNReal.rpow_inv_le_iff hm).mp h
  simp_rw [Real.enorm_eq_ofReal (hf₀ _), ENNReal.ofReal_rpow_of_nonneg (hf₀ _) hm.le] at hh
  rw [← ofReal_integral_eq_lintegral_ofReal hfi
    (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (hf₀ x) _),
    ENNReal.ofReal_rpow_of_nonneg hK hm.le] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hK _)).mp hh

theorem integrable_rpow {f : Ω → ℝ} (hf : Measurable f) {D m : ℝ}
    (hf₀ : ∀ q, 0 ≤ f q) (hfD : ∀ q, f q ≤ D) (hm : 0 ≤ m) :
    Integrable (fun q => f q ^ m) μ := by
  apply Integrable.of_bound (hf.pow_const m).aestronglyMeasurable (D ^ m)
  filter_upwards with q
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf₀ q) _)]
  exact Real.rpow_le_rpow (hf₀ q) (hfD q) hm

/-- Truncation of the local defect when incoming powers are polynomially bounded. -/
theorem integrated_error {r b C D : ℝ} (hr : 0 ≤ r) (hb : 1 ≤ b) (hC : 0 ≤ C)
    {f d : Ω → ℝ} (hf : Measurable f) (hd : Measurable d)
    (hf₀ : ∀ ω, 0 ≤ f ω) (hf₁ : ∀ ω, f ω ≤ b ^ (r / 2))
    (hd₀ : ∀ ω, 0 ≤ d ω) (hd₁ : ∀ ω, d ω ≤ D)
    (h : eLpNorm d (ENNReal.ofReal (3 * r + 3)) μ ≤
      ENNReal.ofReal (C * b ^ (-(2 / 3 : ℝ)))) :
    (∫ ω, f ω * (1 + d ω) ∂μ) ≤
      (1 + b ^ (-(1 / 2 : ℝ))) * (∫ ω, f ω ∂μ) + C ^ (3 * r + 3) * b⁻¹ := by
  have hfi : Integrable f μ :=
    Integrable.of_bound hf.aestronglyMeasurable _ (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (hf₀ ω)]; exact hf₁ ω)
  have hdp := integrable_rpow (μ := μ) hd hd₀ hd₁ (show 0 ≤ 3 * r + 3 by linarith)
  have hbound := integral_power_bound (μ := μ) (show 0 < 3 * r + 3 by linarith)
    (by positivity) hd.aestronglyMeasurable hd₀ hdp h
  have hif : Integrable (fun ω => f ω * (1 + d ω)) μ := by
    refine Integrable.of_bound (hf.mul (measurable_const.add hd)).aestronglyMeasurable
      (b ^ (r / 2) * (1 + D)) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (by positivity [hf₀ ω, hd₀ ω])]
    exact mul_le_mul (hf₁ ω) (by linarith [hd₁ ω]) (by positivity [hd₀ ω])
      (Real.rpow_nonneg (by linarith) _)
  calc
    _ ≤ ∫ ω, (1 + b ^ (-(1 / 2 : ℝ))) * f ω +
        b ^ (r / 2 + (3 * r + 2) / 2) * d ω ^ (3 * r + 3) ∂μ := by
      apply integral_mono hif ((hfi.const_mul _).add (hdp.const_mul _))
      intro ω
      have hh := CostPathMoments.weighted_error hr hb (hf₀ ω) (hf₁ ω) (hd₀ ω)
      change f ω * (1 + d ω) ≤ (1 + b ^ (-(1 / 2 : ℝ))) * f ω +
        b ^ (r / 2 + (3 * r + 2) / 2) * d ω ^ (3 * r + 3)
      linarith only [hh, show f ω * (1 + d ω) = f ω + f ω * d ω by ring,
        show (1 + b ^ (-(1 / 2 : ℝ))) * f ω = f ω + b ^ (-(1 / 2 : ℝ)) * f ω by ring]
    _ = (1 + b ^ (-(1 / 2 : ℝ))) * (∫ ω, f ω ∂μ) +
        b ^ (r / 2 + (3 * r + 2) / 2) * ∫ ω, d ω ^ (3 * r + 3) ∂μ := by
      rw [integral_add (hfi.const_mul _) (hdp.const_mul _),
        integral_const_mul, integral_const_mul]
    _ ≤ _ := by
      rw [← CostPathMoments.tail_budget (p := r) hb hC]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hbound (by positivity)) _

end SigmaModel.MobProjectionGramAux
