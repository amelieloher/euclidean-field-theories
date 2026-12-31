module

public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.L2Space

/-! Bounded measurable operator-valued multipliers on L² (L7429–L7435). -/

public section

open MeasureTheory

namespace SigmaModel.WaveMoved

noncomputable section

variable {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]

private theorem multiplier_memLp (A : Ω → E →L[ℂ] F)
    (hm : AEStronglyMeasurable A μ) {C : ℝ} (hC : ∀ᵐ q ∂μ, ‖A q‖ ≤ C)
    (v : Lp E 2 μ) : MemLp (fun q => A q (v q)) 2 μ := by
  have hmeas : Continuous fun z : (E →L[ℂ] F) × E => z.1 z.2 :=
    continuous_fst.clm_apply continuous_snd
  apply (Lp.memLp v).of_le_mul (hmeas.comp_aestronglyMeasurable (hm.prodMk
    (Lp.aestronglyMeasurable v)))
  filter_upwards [hC] with q hq
  exact ((A q).le_opNorm _).trans (mul_le_mul_of_nonneg_right hq (norm_nonneg _))

/-- A uniformly bounded measurable field of linear maps acts continuously on square-integrable
classes. -/
def multiplier (A : Ω → E →L[ℂ] F) (hm : AEStronglyMeasurable A μ)
    {C : ℝ} (hC : ∀ᵐ q ∂μ, ‖A q‖ ≤ C) : Lp E 2 μ →L[ℂ] Lp F 2 μ :=
  let f := fun v : Lp E 2 μ => (multiplier_memLp A hm hC v).toLp _
  LinearMap.mkContinuous
    { toFun := f
      map_add' := fun v w => by
        apply Lp.ext
        filter_upwards [(multiplier_memLp A hm hC (v + w)).coeFn_toLp,
          (multiplier_memLp A hm hC v).coeFn_toLp,
          (multiplier_memLp A hm hC w).coeFn_toLp, Lp.coeFn_add v w,
          Lp.coeFn_add (f v) (f w)] with q h₁ h₂ h₃ h₄ h₅
        change f (v + w) q = A q ((v + w) q) at h₁
        rw [h₁, Pi.add_apply] at *
        rw [h₄, map_add, h₅, h₂, h₃]
      map_smul' := fun c v => by
        apply Lp.ext
        filter_upwards [(multiplier_memLp A hm hC (c • v)).coeFn_toLp,
          (multiplier_memLp A hm hC v).coeFn_toLp, Lp.coeFn_smul c v,
          Lp.coeFn_smul c (f v)] with q h₁ h₂ h₃ h₄
        change f (c • v) q = A q ((c • v) q) at h₁
        change f (c • v) q = (c • f v) q
        rw [h₁, h₃, Pi.smul_apply, map_smul, h₄, Pi.smul_apply, h₂] }
    C (fun v => Lp.norm_le_mul_norm_of_ae_le_mul (by
      filter_upwards [(multiplier_memLp A hm hC v).coeFn_toLp, hC] with q hq hq'
      change ‖f v q‖ ≤ C * ‖v q‖
      rw [hq]
      exact ((A q).le_opNorm _).trans (mul_le_mul_of_nonneg_right hq' (norm_nonneg _))))

theorem multiplier_ae (A : Ω → E →L[ℂ] F) (hm : AEStronglyMeasurable A μ)
    {C : ℝ} (hC : ∀ᵐ q ∂μ, ‖A q‖ ≤ C) (v : Lp E 2 μ) :
    multiplier A hm hC v =ᵐ[μ] fun q => A q (v q) :=
  (multiplier_memLp A hm hC v).coeFn_toLp

theorem multiplier_norm_le (A : Ω → E →L[ℂ] F) (hm : AEStronglyMeasurable A μ)
    {C : ℝ} (hC : ∀ᵐ q ∂μ, ‖A q‖ ≤ C) (v : Lp E 2 μ) :
    ‖multiplier A hm hC v‖ ≤ C * ‖v‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [multiplier_ae A hm hC v, hC] with q hq hq'
  rw [hq]
  exact ((A q).le_opNorm _).trans (mul_le_mul_of_nonneg_right hq' (norm_nonneg _))

end

end SigmaModel.WaveMoved
