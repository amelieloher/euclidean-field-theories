module

public import KPZ.Defs.Bridge
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Density of the joining point

The joining point is a translated isotropic Gaussian. Completing the square gives the
ratio of heat kernels in the splitting formula.
-/

namespace KPZ.Foundations

open MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal NNReal

noncomputable section

private def planePair : Plane ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.piFinTwo fun _ => ℝ)

private theorem planePair_volume :
    MeasurePreserving planePair (volume : Measure Plane) (volume : Measure (ℝ × ℝ)) :=
  (volume_preserving_piFinTwo fun _ => ℝ).comp (PiLp.volume_preserving_ofLp _)

private theorem gaussianPair (m : Plane) (v : ℝ≥0) :
    ((stdGaussian Plane).map (fun g => m + Real.sqrt v • g)).map planePair =
      (gaussianReal (m 0) v).prod (gaussianReal (m 1) v) := by
  let f (i : Fin 2) (u : ℝ) := m i + Real.sqrt v * u
  have hf i : MeasurePreserving (f i) (gaussianReal 0 1) (gaussianReal (m i) v) := by
    refine ⟨by dsimp [f]; fun_prop, ?_⟩
    change (gaussianReal 0 1).map ((m i + ·) ∘ (Real.sqrt v * ·)) = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_add, mul_zero, zero_add, mul_one]
    congr 1
    exact NNReal.eq (Real.sq_sqrt v.coe_nonneg)
  have hp := measurePreserving_pi (fun _ : Fin 2 => gaussianReal 0 1)
    (fun i : Fin 2 => gaussianReal (m i) v) hf
  have he := measurePreserving_piFinTwo (fun i : Fin 2 => gaussianReal (m i) v)
  have hmap : Measurable (fun g : Plane => m + Real.sqrt (v : ℝ) • g) := by fun_prop
  rw [← map_pi_eq_stdGaussian, Measure.map_map planePair.measurable hmap,
    Measure.map_map (planePair.measurable.comp hmap) (PiLp.volume_preserving_toLp (Fin 2)).measurable]
  exact (he.comp hp).map_eq

private theorem density_pair_eq (m : Plane) (v : ℝ≥0) (z : Plane) :
    gaussianPDF (m 0) v (z 0) * gaussianPDF (m 1) v (z 1) =
      ENNReal.ofReal (heatKernel v (z - m)) := by
  rw [gaussianPDF_def, gaussianPDF_def, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  unfold gaussianPDFReal heatKernel
  rw [mul_mul_mul_comm, ← mul_inv, ← pow_two, Real.sq_sqrt (by positivity), ← Real.exp_add]
  congr 2
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply]
  ring

/-- The isotropic Gaussian with positive variance has the planar heat density. -/
public theorem split_gaussian_density (m : Plane) (v : ℝ≥0) (hv : v ≠ 0) :
    (stdGaussian Plane).map (fun g => m + Real.sqrt v • g) =
      volume.withDensity (fun z => ENNReal.ofReal (heatKernel v (z - m))) := by
  apply planePair.measurableEmbedding.map_injective
  rw [gaussianPair, gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ hv,
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _)]
  ext S hS
  rw [withDensity_apply _ hS, Measure.map_apply planePair.measurable hS,
    withDensity_apply _ (planePair.measurable hS), ← lintegral_indicator hS,
    ← lintegral_indicator (planePair.measurable hS)]
  change (∫⁻ a, S.indicator (fun a : ℝ × ℝ =>
    gaussianPDF (m 0) v a.1 * gaussianPDF (m 1) v a.2) a ∂volume) = _
  have hm : Measurable (fun a : ℝ × ℝ =>
      gaussianPDF (m 0) v a.1 * gaussianPDF (m 1) v a.2) :=
    ((measurable_gaussianPDF _ _).comp measurable_fst).mul
      ((measurable_gaussianPDF _ _).comp measurable_snd)
  rw [← planePair_volume.map_eq, lintegral_map (hm.indicator hS) planePair.measurable]
  apply lintegral_congr
  intro z
  by_cases hz : planePair z ∈ S
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (show z ∈ planePair ⁻¹' S from hz)]
    exact density_pair_eq m v z
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (show z ∉ planePair ⁻¹' S from hz)]

/-- Completion of the square for the intermediate point of a planar bridge. -/
public theorem split_heat_ratio (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (x y z : Plane) :
    heatKernel a (z - x) * heatKernel b (y - z) / heatKernel (a + b) (y - x) =
      heatKernel (a * b / (a + b)) (z - (x + (a / (a + b)) • (y - x))) := by
  have hab : 0 < a + b := add_pos ha hb
  have hπ := Real.pi_pos
  unfold heatKernel
  rw [mul_mul_mul_comm, ← Real.exp_add, mul_div_mul_comm, ← Real.exp_sub]
  congr 1
  · field_simp
  · simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
    ring_nf

end

end KPZ.Foundations
