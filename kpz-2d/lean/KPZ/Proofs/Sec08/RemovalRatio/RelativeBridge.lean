module

public import KPZ.Defs.Bridge
import KPZ.Proofs.Foundations.Bridge.Unique
import KPZ.Proofs.Foundations.Bridge.Law
import KPZ.Proofs.Foundations.Measurability.Bridge
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The relative bridge of a pair of planar bridges

The process used in Steps 2 and 4 of the proof of Lemma 8.5 is the difference of two independent
bridges. Normalising its centered part by `√2` restores the standard bridge law.
-/

open MeasureTheory ProbabilityTheory
open scoped unitInterval

namespace KPZ.Removal

private abbrev StdPath := C(unitInterval, Plane)

private noncomputable def standardDifference (p : StdPath × StdPath) : StdPath :=
  (Real.sqrt 2)⁻¹ • (p.1 - p.2)

private theorem measurable_standardDifference : Measurable standardDifference := by
  apply ContinuousMap.measurable_iff_eval.2
  intro t
  change Measurable (fun p : StdPath × StdPath => (Real.sqrt 2)⁻¹ • (p.1 t - p.2 t))
  have h₁ : Measurable (fun p : StdPath × StdPath => p.1 t) :=
    (ContinuousMap.measurable_eval t).comp measurable_fst
  have h₂ : Measurable (fun p : StdPath × StdPath => p.2 t) :=
    (ContinuousMap.measurable_eval t).comp measurable_snd
  exact (h₁.sub h₂).const_smul ((Real.sqrt 2)⁻¹)

private theorem standardDifference_law :
    (stdBridge.prod stdBridge).map standardDifference = stdBridge := by
  let μ := stdBridge
  have hμ : IsStdBridge μ := Foundations.stdBridge
  let _ := hμ.isProbabilityMeasure
  let P := μ.prod μ
  have hm := measurable_standardDifference
  apply Foundations.stdBridgeUnique
  constructor
  · exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  · constructor
    intro T
    let E (p : StdPath) (t : T) := p t.val
    have hE : Measurable E := Measurable.of_eval fun t => ContinuousMap.measurable_eval t.val
    have hg : HasGaussianLaw E μ := hμ.isGaussianProcess.hasGaussianLaw T
    have h₁ : HasGaussianLaw (fun p : StdPath × StdPath => E p.1) P := by
      refine ⟨(hE.comp measurable_fst).aemeasurable, ?_⟩
      rw [show (fun p : StdPath × StdPath => E p.1) = E ∘ Prod.fst from rfl,
        ← Measure.map_map hE measurable_fst, measurePreserving_fst.map_eq]
      exact hg.isGaussian_map
    have h₂ : HasGaussianLaw (fun p : StdPath × StdPath => E p.2) P := by
      refine ⟨(hE.comp measurable_snd).aemeasurable, ?_⟩
      rw [show (fun p : StdPath × StdPath => E p.2) = E ∘ Prod.snd from rfl,
        ← Measure.map_map hE measurable_snd, measurePreserving_snd.map_eq]
      exact hg.isGaussian_map
    have hind : IndepFun (fun p : StdPath × StdPath => E p.1)
        (fun p : StdPath × StdPath => E p.2) P := indepFun_prod hE hE
    let D := fun p : StdPath × StdPath => E p.1 - E p.2
    have hD : HasGaussianLaw D P := iIndepFun.hasGaussianLaw_fun_sub h₁ h₂ hind
    have hG := hD.map_fun ((Real.sqrt 2)⁻¹ • ContinuousLinearMap.id ℝ (T → Plane))
    change HasGaussianLaw E (P.map standardDifference)
    refine ⟨hE.aemeasurable, ?_⟩
    rw [Measure.map_map hE hm]
    exact hG.isGaussian_map
  · intro t
    rw [integral_map hm.aemeasurable (ContinuousMap.measurable_eval t).aestronglyMeasurable]
    change (∫ p : StdPath × StdPath, (Real.sqrt 2)⁻¹ • (p.1 t - p.2 t) ∂P) = 0
    have hi : Integrable (fun b : StdPath => b t) μ :=
      (hμ.isGaussianProcess.hasGaussianLaw_eval t).integrable
    have hi₁ : Integrable (fun p : StdPath × StdPath => p.1 t) P :=
      measurePreserving_fst.integrable_comp_of_integrable hi
    have hi₂ : Integrable (fun p : StdPath × StdPath => p.2 t) P :=
      measurePreserving_snd.integrable_comp_of_integrable hi
    rw [integral_smul, integral_sub hi₁ hi₂, integral_fun_fst (fun b : StdPath => b t),
      integral_fun_snd (fun b : StdPath => b t),
      hμ.integral_eval]
    simp
  · intro s t i j
    have hm₁ : Measurable (fun b : StdPath => b s i) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).measurable.comp
        (ContinuousMap.measurable_eval s)
    have hm₂ : Measurable (fun b : StdPath => b t j) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) j).measurable.comp
        (ContinuousMap.measurable_eval t)
    have hprod : AEStronglyMeasurable (fun b : StdPath => b s i * b t j)
        (P.map standardDifference) := (hm₁.mul hm₂).aestronglyMeasurable
    rw [integral_map hm.aemeasurable hprod]
    let f (b : StdPath) := b s i
    let g (b : StdPath) := b t j
    have hf : MemLp f 2 μ := ((hμ.isGaussianProcess.hasGaussianLaw_eval s).map
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i (𝕜 := ℝ))).memLp_two
    have hg : MemLp g 2 μ := ((hμ.isGaussianProcess.hasGaussianLaw_eval t).map
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) j (𝕜 := ℝ))).memLp_two
    have coord_zero (t : unitInterval) (i : Fin 2) : (∫ b : StdPath, b t i ∂μ) = 0 := by
      let L := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i (𝕜 := ℝ)
      change (∫ b : StdPath, L (b t) ∂μ) = 0
      rw [ContinuousLinearMap.integral_comp_comm _
        (hμ.isGaussianProcess.hasGaussianLaw_eval t).integrable, hμ.integral_eval, map_zero]
    have hfi : ∫ b, f b ∂μ = 0 := coord_zero s i
    have hgi : ∫ b, g b ∂μ = 0 := coord_zero t j
    have hf₁ := hf.comp_measurePreserving (measurePreserving_fst (μ := μ) (ν := μ))
    have hg₁ := hg.comp_measurePreserving (measurePreserving_fst (μ := μ) (ν := μ))
    have hf₂ := hf.comp_measurePreserving (measurePreserving_snd (μ := μ) (ν := μ))
    have hg₂ := hg.comp_measurePreserving (measurePreserving_snd (μ := μ) (ν := μ))
    have h₁₁ : Integrable (fun p : StdPath × StdPath => f p.1 * g p.1) P := hf₁.integrable_mul hg₁
    have h₁₂ : Integrable (fun p : StdPath × StdPath => f p.1 * g p.2) P := hf₁.integrable_mul hg₂
    have h₂₁ : Integrable (fun p : StdPath × StdPath => f p.2 * g p.1) P := hf₂.integrable_mul hg₁
    have h₂₂ : Integrable (fun p : StdPath × StdPath => f p.2 * g p.2) P := hf₂.integrable_mul hg₂
    change (∫ p : StdPath × StdPath, ((Real.sqrt 2)⁻¹ * (f p.1 - f p.2)) *
      ((Real.sqrt 2)⁻¹ * (g p.1 - g p.2)) ∂P) = _
    have hexpand (p : StdPath × StdPath) :
        ((Real.sqrt 2)⁻¹ * (f p.1 - f p.2)) * ((Real.sqrt 2)⁻¹ * (g p.1 - g p.2)) =
          ((Real.sqrt 2)⁻¹ ^ 2) *
            ((f p.1 * g p.1 - f p.1 * g p.2) - (f p.2 * g p.1 - f p.2 * g p.2)) := by ring
    simp_rw [hexpand]
    have hL : Integrable (fun p : StdPath × StdPath => f p.1 * g p.1 - f p.1 * g p.2) P :=
      h₁₁.sub h₁₂
    have hR : Integrable (fun p : StdPath × StdPath => f p.2 * g p.1 - f p.2 * g p.2) P :=
      h₂₁.sub h₂₂
    rw [integral_const_mul, integral_sub hL hR, integral_sub h₁₁ h₁₂, integral_sub h₂₁ h₂₂]
    rw [integral_fun_fst (fun b => f b * g b), integral_fun_snd (fun b => f b * g b),
      integral_prod_mul]
    rw [show (∫ p : StdPath × StdPath, f p.2 * g p.1 ∂P) = 0 by
      simp_rw [mul_comm (f _)]
      rw [integral_prod_mul, hgi, zero_mul]]
    rw [hfi, zero_mul, sub_zero, zero_sub, sub_neg_eq_add, ← two_mul]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    rw [← mul_assoc, show (Real.sqrt 2)⁻¹ ^ 2 * (2 : ℝ) = 1 by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num, one_mul]
    exact hμ.integral_coord_mul s t i j

/-- On a doubled time scale the difference of independent planar bridges is
a bridge from the difference of the starting positions to the difference of the endpoints. -/
public theorem ratio_relative_bridge {h : ℝ} (hh : 0 < h) (x x' y y' : Plane) :
    ((bridge 0 h x y).prod (bridge 0 h x' y')).map
      (fun p : Path × Path => p.1 - p.2) =
      (bridge 0 (2 * h) (x - x') (y - y')).map
        (fun X => X.comp ⟨fun t : ℝ => 2 * t, by fun_prop⟩) := by
  let B₁ := bridgePath 0 h x y
  let B₂ := bridgePath 0 h x' y'
  let B := bridgePath 0 (2 * h) (x - x') (y - y')
  let time : C(ℝ, ℝ) := ⟨fun t => 2 * t, by fun_prop⟩
  let D (p : Path × Path) := p.1 - p.2
  let S (X : Path) := X.comp time
  have hinput (u v : Plane) :
      Measurable (fun b : StdPath => ((u, v), b)) :=
    (measurable_const (a := (u, v))).prodMk measurable_id
  have h₁ := (Foundations.Measurability.measurable_bridgePath 0 h).comp (hinput x y)
  have h₂ := (Foundations.Measurability.measurable_bridgePath 0 h).comp (hinput x' y')
  have hB := (Foundations.Measurability.measurable_bridgePath 0 (2 * h)).comp
    (hinput (x - x') (y - y'))
  have hD : Measurable D := ContinuousMap.measurable_iff_eval.2 fun t =>
    ((ContinuousMap.measurable_eval t).comp measurable_fst).sub
      ((ContinuousMap.measurable_eval t).comp measurable_snd)
  have hS : Measurable S := ContinuousMap.measurable_iff_eval.2 fun t =>
    ContinuousMap.measurable_eval (time t)
  have hp := Foundations.stdBridge.isProbabilityMeasure
  change ((stdBridge.map B₁).prod (stdBridge.map B₂)).map D = (stdBridge.map B).map S
  change Measurable B₁ at h₁
  change Measurable B₂ at h₂
  change Measurable B at hB
  rw [Measure.map_prod_map _ _ h₁ h₂, Measure.map_map hD (h₁.prodMap h₂), Measure.map_map hS hB]
  have hrw : stdBridge.map (S ∘ B) =
      (stdBridge.prod stdBridge).map ((S ∘ B) ∘ standardDifference) := by
    conv_lhs => rw [← standardDifference_law]
    rw [Measure.map_map (hS.comp hB) measurable_standardDifference]
  rw [hrw]
  congr 1
  funext p
  apply ContinuousMap.ext
  intro t
  change B₁ p.1 t - B₂ p.2 t = B (standardDifference p) (2 * t)
  have hθ : (2 * t - 0) / (2 * h - 0) = (t - 0) / (h - 0) := by
    field_simp [hh.ne']
    ring
  have hsqrt : Real.sqrt (2 * h - 0) * (Real.sqrt 2)⁻¹ = Real.sqrt (h - 0) := by
    rw [sub_zero, sub_zero, Real.sqrt_mul (by norm_num)]
    field_simp
  have hdiff (u : unitInterval) : standardDifference p u = (Real.sqrt 2)⁻¹ • (p.1 u - p.2 u) := rfl
  simp only [B₁, B₂, B, bridgePath, ContinuousMap.coe_mk, hθ, hdiff, smul_smul, hsqrt, smul_sub]
  abel

end KPZ.Removal
