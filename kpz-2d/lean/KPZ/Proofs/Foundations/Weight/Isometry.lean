module

public import KPZ.Statements.Transform
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Joint measurability of the image noise

If `S` pushes `dr dx` on `ℝ × 𝕋_l` to `c⁻²` times `dr dx` on `ℝ × 𝕋_{l'}`, then `h ↦ c · h ∘ S`
is a linear isometry `H' → H`, hence continuous, and `(h, ω) ↦ ξ(c · h ∘ S)(ω)` is measurable
when `ξ` is. This is the argument of `Foundations.MapNoise` (`KPZ.mapNoise_isWhiteNoise`), which
needs a white noise; here only the joint measurability of `ξ` is assumed, as in `MassTransform`.
-/

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace KPZ.WeightAux

variable {l l' : ℝ≥0∞} {S : ℝ × Plane → ℝ × Plane} {c : ℝ}

private theorem pullback_memLp (hS : Measurable S)
    (hmap : (spaceTimeMeasure l).map S = ENNReal.ofReal (c ^ 2)⁻¹ • spaceTimeMeasure l')
    (h : NoiseSpace l') : MemLp (fun p => c * h (S p)) 2 (spaceTimeMeasure l) := by
  have h1 : MemLp (h : ℝ × Plane → ℝ) 2 ((spaceTimeMeasure l).map S) := by
    rw [hmap]
    exact (Lp.memLp h).smul_measure ENNReal.ofReal_ne_top
  exact (h1.comp_of_map hS.aemeasurable).const_mul c

public theorem pullback_ae (hS : Measurable S)
    (hmap : (spaceTimeMeasure l).map S = ENNReal.ofReal (c ^ 2)⁻¹ • spaceTimeMeasure l')
    (h : NoiseSpace l') :
    (noisePullback l l' S c h : ℝ × Plane → ℝ) =ᵐ[spaceTimeMeasure l] fun p => c * h (S p) := by
  have hm := pullback_memLp hS hmap h
  simp only [noisePullback, hm, ↓reduceDIte]
  exact MemLp.coeFn_toLp _

public theorem ae_comp_S (hS : Measurable S)
    (hmap : (spaceTimeMeasure l).map S = ENNReal.ofReal (c ^ 2)⁻¹ • spaceTimeMeasure l')
    {q : ℝ × Plane → Prop} (hq : ∀ᵐ x ∂spaceTimeMeasure l', q x) :
    ∀ᵐ p ∂spaceTimeMeasure l, q (S p) := by
  refine ae_of_ae_map hS.aemeasurable ?_
  rw [hmap]
  exact Measure.ae_smul_measure hq _

public theorem inner_pullback (hS : Measurable S) (hc : c ≠ 0)
    (hmap : (spaceTimeMeasure l).map S = ENNReal.ofReal (c ^ 2)⁻¹ • spaceTimeMeasure l')
    (h : NoiseSpace l') :
    ⟪noisePullback l l' S c h, noisePullback l l' S c h⟫_ℝ = ⟪h, h⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  have h1 : ∫ p, ⟪(noisePullback l l' S c h : ℝ × Plane → ℝ) p,
      (noisePullback l l' S c h : ℝ × Plane → ℝ) p⟫_ℝ ∂spaceTimeMeasure l =
      ∫ p, (c * h (S p)) * (c * h (S p)) ∂spaceTimeMeasure l := by
    refine integral_congr_ae ?_
    filter_upwards [pullback_ae hS hmap h] with p hp
    rw [hp, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    ring
  have hF : AEStronglyMeasurable (fun q => (c * h q) * (c * h q))
      ((spaceTimeMeasure l).map S) := by
    rw [hmap]
    exact (((Lp.aestronglyMeasurable h).const_mul c).mul
      ((Lp.aestronglyMeasurable h).const_mul c)).smul_measure _
  have h2 : ∫ p, (c * h (S p)) * (c * h (S p)) ∂spaceTimeMeasure l =
      ∫ q, (c * h q) * (c * h q) ∂((spaceTimeMeasure l).map S) :=
    (integral_map (φ := S) (f := fun q => (c * h q) * (c * h q)) hS.aemeasurable hF).symm
  rw [h1, h2, hmap, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]
  have h3 : ∫ q, (c * h q) * (c * h q) ∂spaceTimeMeasure l' =
      c ^ 2 * ∫ q, ⟪h q, h q⟫_ℝ ∂spaceTimeMeasure l' := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun q => ?_)
    simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    ring
  rw [h3, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hc), one_mul]

public theorem pullback_add (hS : Measurable S)
    (hmap : (spaceTimeMeasure l).map S = ENNReal.ofReal (c ^ 2)⁻¹ • spaceTimeMeasure l')
    (h h' : NoiseSpace l') :
    noisePullback l l' S c (h + h') = noisePullback l l' S c h + noisePullback l l' S c h' := by
  refine Lp.ext ?_
  filter_upwards [pullback_ae hS hmap (h + h'), pullback_ae hS hmap h, pullback_ae hS hmap h',
    ae_comp_S hS hmap (Lp.coeFn_add h h'),
    Lp.coeFn_add (noisePullback l l' S c h) (noisePullback l l' S c h')]
    with p h1 h2 h3 h4 h5
  rw [h5, Pi.add_apply, h1, h2, h3, h4]
  simp only [Pi.add_apply]
  ring

public theorem pullback_smul (hS : Measurable S)
    (hmap : (spaceTimeMeasure l).map S = ENNReal.ofReal (c ^ 2)⁻¹ • spaceTimeMeasure l')
    (a : ℝ) (h : NoiseSpace l') :
    noisePullback l l' S c (a • h) = a • noisePullback l l' S c h := by
  refine Lp.ext ?_
  filter_upwards [pullback_ae hS hmap (a • h), pullback_ae hS hmap h,
    ae_comp_S hS hmap (Lp.coeFn_smul a h),
    Lp.coeFn_smul a (noisePullback l l' S c h)] with p h1 h2 h3 h4
  rw [h4, Pi.smul_apply, h1, h2, h3]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private noncomputable def pullbackIsometry (hS : Measurable S) (hc : c ≠ 0)
    (hmap : (spaceTimeMeasure l).map S = ENNReal.ofReal (c ^ 2)⁻¹ • spaceTimeMeasure l') :
    NoiseSpace l' →ₗᵢ[ℝ] NoiseSpace l where
  toFun := noisePullback l l' S c
  map_add' := pullback_add hS hmap
  map_smul' := pullback_smul hS hmap
  norm_map' h := by
    have := inner_pullback hS hc hmap h
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this

/-- The image of a jointly measurable noise under `S` is jointly measurable. -/
public theorem measurable_mapNoise {Ω : Type*} [MeasurableSpace Ω] (hS : Measurable S)
    (hc : c ≠ 0)
    (hmap : (spaceTimeMeasure l).map S = ENNReal.ofReal (c ^ 2)⁻¹ • spaceTimeMeasure l')
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : Measurable (Function.uncurry ξ)) :
    Measurable (Function.uncurry (mapNoise (l' := l') S c ξ)) := by
  have hU : Measurable (noisePullback l l' S c) :=
    (pullbackIsometry hS hc hmap).continuous.measurable
  exact hξ.comp ((hU.comp measurable_fst).prodMk measurable_snd)

end KPZ.WeightAux
