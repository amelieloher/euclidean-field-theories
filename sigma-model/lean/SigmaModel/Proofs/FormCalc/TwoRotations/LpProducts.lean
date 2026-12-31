module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Elementary tensors in square-integrable spaces
The norm identity used for the two independent regions at L4836 and L5928.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.FormCalc.TwoRotations

variable {𝕜 α β Ω E F H : Type*} [RCLike 𝕜]
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {μ : Measure α} {ν : Measure β} {ρ : Measure Ω} [SFinite μ] [SFinite ν]

omit [SFinite μ] in
/-- Squared norm of a square-integrable class, in terms of any representative. -/
theorem lp_norm_sq (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 E] (A : Lp E 2 μ) :
    ‖A‖ ^ 2 = ∫ q, ‖A q‖ ^ 2 ∂μ := by
  calc
    ‖A‖ ^ 2 = RCLike.re (∫ q, ⟪A q, A q⟫_𝕜 ∂μ) := by
      rw [← L2.inner_def]
      rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    _ = ∫ q, RCLike.re ⟪A q, A q⟫_𝕜 ∂μ :=
      (RCLike.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := 𝕜) A A)).symm
    _ = _ := by
      congr 1
      funext q
      rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]

variable (B : E →L[𝕜] F →L[𝕜] H)
  (hB : ∀ a b, ‖B a b‖ = ‖a‖ * ‖b‖)

include hB

omit [SFinite μ] in
/-- A product of independent square-integrable random vectors is square integrable. -/
theorem product_memLp {a : α → E} {b : β → F}
    (ha : MemLp a 2 μ) (hb : MemLp b 2 ν) :
    MemLp (fun q : α × β => B (a q.1) (b q.2)) 2 (μ.prod ν) := by
  have hma := ha.aestronglyMeasurable.comp_fst (ν := ν)
  have hmb := hb.aestronglyMeasurable.comp_snd (μ := μ)
  have hc : Continuous (fun z : E × F => B z.1 z.2) :=
    (B.continuous.comp continuous_fst).clm_apply continuous_snd
  have hmeas := hc.comp_aestronglyMeasurable (hma.prodMk hmb)
  apply (memLp_two_iff_integrable_sq_norm hmeas).mpr
  simp_rw [hB, mul_pow]
  exact ((memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).mp ha).mul_prod
    ((memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable).mp hb)

variable {r : Ω → α × β} (hr : MeasurePreserving r ρ (μ.prod ν))

/-- Elementary tensor in the full law, along a measure-preserving identification with a product. -/
noncomputable def productLp (a : Lp E 2 μ) (b : Lp F 2 ν) : Lp H 2 ρ :=
  ((product_memLp B hB (Lp.memLp a) (Lp.memLp b)).comp_measurePreserving hr).toLp _

omit [SFinite μ] in
theorem productLp_ae (a : Lp E 2 μ) (b : Lp F 2 ν) :
    productLp B hB hr a b =ᵐ[ρ] fun q => B (a (r q).1) (b (r q).2) :=
  MemLp.coeFn_toLp _

theorem productLp_norm (a : Lp E 2 μ) (b : Lp F 2 ν) :
    ‖productLp B hB hr a b‖ = ‖a‖ * ‖b‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, lp_norm_sq 𝕜, lp_norm_sq 𝕜, lp_norm_sq 𝕜]
  have he : (fun q => ‖productLp B hB hr a b q‖ ^ 2) =ᵐ[ρ]
      fun q => ‖a (r q).1‖ ^ 2 * ‖b (r q).2‖ ^ 2 := by
    filter_upwards [productLp_ae B hB hr a b] with q hq
    rw [hq, hB, mul_pow]
  rw [integral_congr_ae he]
  have hh : AEStronglyMeasurable (fun q : α × β => ‖a q.1‖ ^ 2 * ‖b q.2‖ ^ 2)
      (μ.prod ν) := ((Lp.aestronglyMeasurable a).comp_fst.norm.pow 2).mul
        ((Lp.aestronglyMeasurable b).comp_snd.norm.pow 2)
  have hh' := integral_map (μ := ρ) hr.measurable.aemeasurable (hr.map_eq.symm ▸ hh)
  rw [hr.map_eq] at hh'
  rw [← hh']
  exact integral_prod_mul (fun x => ‖a x‖ ^ 2) (fun y => ‖b y‖ ^ 2)

omit [SFinite μ] in
theorem productLp_add_left (a a' : Lp E 2 μ) (b : Lp F 2 ν) :
    productLp B hB hr (a + a') b = productLp B hB hr a b + productLp B hB hr a' b := by
  apply Lp.ext
  have he := hr.quasiMeasurePreserving.tendsto_ae.eventually
    ((Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).tendsto_ae.eventually
    (Lp.coeFn_add a a'))
  filter_upwards [productLp_ae B hB hr (a + a') b, productLp_ae B hB hr a b,
    productLp_ae B hB hr a' b, Lp.coeFn_add (productLp B hB hr a b)
      (productLp B hB hr a' b), he] with q h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₄]
  rw [h₅]
  change B (a (r q).1 + a' (r q).1) (b (r q).2) = _ + _
  rw [map_add, _root_.add_apply, h₂, h₃]

omit [SFinite μ] in
theorem productLp_add_right (a : Lp E 2 μ) (b b' : Lp F 2 ν) :
    productLp B hB hr a (b + b') = productLp B hB hr a b + productLp B hB hr a b' := by
  apply Lp.ext
  have he := hr.quasiMeasurePreserving.tendsto_ae.eventually
    ((Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).tendsto_ae.eventually
    (Lp.coeFn_add b b'))
  filter_upwards [productLp_ae B hB hr a (b + b'), productLp_ae B hB hr a b,
    productLp_ae B hB hr a b', Lp.coeFn_add (productLp B hB hr a b)
      (productLp B hB hr a b'), he] with q h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₄]
  rw [h₅]
  change B (a (r q).1) (b (r q).2 + b' (r q).2) = _ + _
  rw [map_add, h₂, h₃]

omit [SFinite μ] in
theorem productLp_sub_left (a a' : Lp E 2 μ) (b : Lp F 2 ν) :
    productLp B hB hr (a - a') b = productLp B hB hr a b - productLp B hB hr a' b := by
  rw [eq_sub_iff_add_eq, ← productLp_add_left, sub_add_cancel]

omit [SFinite μ] in
theorem productLp_sub_right (a : Lp E 2 μ) (b b' : Lp F 2 ν) :
    productLp B hB hr a (b - b') = productLp B hB hr a b - productLp B hB hr a b' := by
  rw [eq_sub_iff_add_eq, ← productLp_add_right, sub_add_cancel]

theorem productLp_continuous_left (b : Lp F 2 ν) :
    Continuous (fun a : Lp E 2 μ => productLp B hB hr a b) := by
  apply LipschitzWith.continuous (K := ‖b‖₊)
  apply LipschitzWith.of_dist_le_mul
  intro a a'
  rw [dist_eq_norm, ← productLp_sub_left, productLp_norm, dist_eq_norm]
  exact le_of_eq (mul_comm _ _)

theorem productLp_continuous_right (a : Lp E 2 μ) :
    Continuous (fun b : Lp F 2 ν => productLp B hB hr a b) := by
  apply LipschitzWith.continuous (K := ‖a‖₊)
  apply LipschitzWith.of_dist_le_mul
  intro b b'
  rw [dist_eq_norm, ← productLp_sub_right, productLp_norm, dist_eq_norm]
  exact le_rfl

end SigmaModel.FormCalc.TwoRotations
