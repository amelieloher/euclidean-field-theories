module

public import SigmaModel.Proofs.Cost.Adjoint.FibreNorm

/-! Weighted L² pairing estimate for l.point.early, L7775–L7779. -/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel.PointEarlyTools

/-- A lower bound on the product of two nonnegative weights controls an L² pairing
by the sum of the two weighted squared norms. -/
theorem weighted_pairing {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {μ : Measure X}
    (f g : Lp E 2 μ) (w v : X → ℝ) (hw : Measurable w) (hv : Measurable v)
    {k : ℝ} (hk : 0 ≤ k) (hwv : ∀ x, 0 ≤ w x ∧ 0 ≤ v x ∧ 1 ≤ k * (w x * v x)) :
    ENNReal.ofReal ‖⟪f, g⟫_ℂ‖ ≤
      ENNReal.ofReal k * (eLpNorm (fun x => w x • f x) 2 μ ^ 2 +
        eLpNorm (fun x => v x • g x) 2 μ ^ 2) := by
  have hf : AEStronglyMeasurable (fun x => w x • f x) μ :=
    hw.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f)
  have hg : AEStronglyMeasurable (fun x => v x • g x) μ :=
    hv.aestronglyMeasurable.smul (Lp.aestronglyMeasurable g)
  rw [CostAdjoint.eLpNorm_two_sq hf, CostAdjoint.eLpNorm_two_sq hg, L2.inner_def]
  have hm : AEMeasurable (fun x => ENNReal.ofReal (‖w x • f x‖ ^ 2) +
      ENNReal.ofReal (‖v x • g x‖ ^ 2)) μ :=
    (hf.norm.aemeasurable.pow_const 2).ennreal_ofReal.add
      (hg.norm.aemeasurable.pow_const 2).ennreal_ofReal
  rw [← lintegral_add_left' (hf.norm.aemeasurable.pow_const 2).ennreal_ofReal,
    ← lintegral_const_mul'' _ hm]
  rw [ofReal_norm]
  have h := enorm_integral_le_lintegral_enorm (μ := μ) (fun x => ⟪f x, g x⟫_ℂ)
  refine h.trans (lintegral_mono fun x => ?_)
  obtain ⟨hwx, hvx, hprod⟩ := hwv x
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← ENNReal.ofReal_mul hk]
  rw [← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  calc
    ‖⟪f x, g x⟫_ℂ‖ ≤ ‖f x‖ * ‖g x‖ := norm_inner_le_norm _ _
    _ ≤ (k * (w x * v x)) * (‖f x‖ * ‖g x‖) := by
      exact le_mul_of_one_le_left (by positivity) hprod
    _ = k * ((w x * ‖f x‖) * (v x * ‖g x‖)) := by ring
    _ ≤ k * (‖w x • f x‖ ^ 2 + ‖v x • g x‖ ^ 2) := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hwx, abs_of_nonneg hvx]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (w x * ‖f x‖ -
        v x * ‖g x‖)]) hk

end SigmaModel.PointEarlyTools
