module

public import Phi44.Statements.Foundations.S9.Correlation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Continuity of finite-box correlations in the bare mass, used at paper line 2898. -/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs

variable {g : ℝ} {r : ℕ}

private theorem zeroBox_energy_z_continuous (m : ℝ) :
    Continuous (zeroBoxEnergy g m 0 r) := by
  have hc (x : Site) : Continuous (fun z : box r → ℝ => glue (box r) z 0 x) := by
    by_cases h : x ∈ box r
    · simpa only [glue, dite_eq_left h] using (continuous_apply (A := fun _ : box r => ℝ) ⟨x, h⟩)
    · simpa only [glue, dite_eq_right h] using (continuous_const : Continuous fun _ : box r → ℝ => (0 : Field) x)
  have hgrad (x : Site) (k : Fin 4) :
      Continuous (fun z : box r → ℝ => latticeGrad k (glue (box r) z 0) x ^ 2 / 2) :=
    (((hc (x + unitVec k)).sub (hc x)).pow 2).div_const 2
  unfold zeroBoxEnergy localEnergy
  refine continuous_finsetSum _ fun x _ => ?_
  have hsum : Continuous fun z : box r → ℝ => ∑ k,
      (latticeGrad k (glue (box r) z 0) x ^ 2 / 2 +
        if x - unitVec k ∈ box r then 0 else latticeGrad k (glue (box r) z 0) (x - unitVec k) ^ 2 / 2) := by
    refine continuous_finsetSum _ fun k _ => (hgrad x k).add ?_
    by_cases h : x - unitVec k ∈ box r
    · simpa only [ite_eq_left h] using (continuous_const : Continuous fun _ : box r → ℝ => (0 : ℝ))
    · simpa only [ite_eq_right h] using hgrad (x - unitVec k) k
  exact ((hsum.add (((hc x).pow 2).const_mul (m / 2))).add
    (((hc x).pow 4).const_mul (g / 4))).sub ((hc x).const_mul 0)

private theorem zeroBox_gibbs_tilt (hp : PressureLimit.Stmt) (hg : 0 < g) (m : ℝ) :
    boxGibbs g m r =
      ((volume : Measure (box r → ℝ)).tilted (fun z => -zeroBoxEnergy g m 0 r z)).map
        (fun z => glue (box r) z 0) := by
  let V := zeroBoxEnergy g m 0 r
  let w (z : box r → ℝ) := ENNReal.ofReal (Real.exp (-V z))
  have hz := (hp g hg m 0).2.1 r
  have h := ofReal_integral_eq_lintegral_ofReal hz.1 (ae_of_all _ fun z => (Real.exp_pos (-V z)).le)
  change ENNReal.ofReal (∫ z, Real.exp (-V z)) = ∫⁻ z, w z at h
  change (∫⁻ z, w z)⁻¹ • (volume.withDensity w).map (fun z => glue (box r) z 0) = _
  rw [← Measure.map_smul, Measure.tilted, ← h, ← withDensity_smul]
  congr 1
  congr 1
  · funext z
    rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_inv_of_pos hz.2, ← ENNReal.ofReal_mul (inv_nonneg.mpr hz.2.le)]
    simp only [V, div_eq_mul_inv, mul_comm]
  · exact ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp (zeroBox_energy_z_continuous m).neg).measurable
  · exact (measurable_glue (box r) 0).aemeasurable

private theorem zeroBox_energy_mass_mono (z : box r → ℝ) : Monotone fun m => zeroBoxEnergy g m 0 r z := by
  intro m m' hm
  unfold zeroBoxEnergy localEnergy
  apply Finset.sum_le_sum
  intro x _
  have hx := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hm (by norm_num : (0 : ℝ) ≤ 2))
    (sq_nonneg (glue (box r) z 0 x))
  linarith only [hx]

private theorem zeroBox_energy_mass_continuous (z : box r → ℝ) :
    Continuous fun m => zeroBoxEnergy g m 0 r z := by
  unfold zeroBoxEnergy localEnergy
  exact continuous_finsetSum _ fun x _ => by fun_prop

private theorem tilted_integrals_continuous (hp : PressureLimit.Stmt) (hg : 0 < g)
    (F : (box r → ℝ) → ℝ) (hF : ∀ m : ℝ,
      Integrable F ((volume : Measure (box r → ℝ)).tilted (fun z => -zeroBoxEnergy g m 0 r z))) :
    Continuous (fun m => ∫ z, F z ∂(volume : Measure (box r → ℝ)).tilted (fun z => -zeroBoxEnergy g m 0 r z)) := by
  let e (m : ℝ) (z : box r → ℝ) := Real.exp (-zeroBoxEnergy g m 0 r z)
  have he (m : ℝ) : HasGibbsDensity (zeroBoxEnergy g m 0 r) := (hp g hg m 0).2.1 r
  have hi (m : ℝ) : Integrable (fun z => e m z * F z) := by
    simpa only [smul_eq_mul, e] using (integrable_tilted_iff (he m).1 F).mp (hF m)
  have hlim (m : ℝ) (f : (box r → ℝ) → ℝ) (hf : ∀ a : ℝ, Integrable (fun z => e a z * f z)) :
      Tendsto (fun a => ∫ z, e a z * f z) (𝓝 m) (𝓝 (∫ z, e m z * f z)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖e (m - 1) z * f z‖)
      (Eventually.of_forall fun a => (hf a).aestronglyMeasurable) ?_ (hf (m - 1)).norm ?_
    · filter_upwards [lt_mem_nhds (show m - 1 < m by linarith)] with a ha
      exact ae_of_all _ fun z => by
        simp only [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), e]
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (neg_le_neg (zeroBox_energy_mass_mono z ha.le))) (norm_nonneg _)
    · exact ae_of_all _ fun z =>
        (Real.continuous_exp.comp (zeroBox_energy_mass_continuous z).neg).continuousAt.mul continuousAt_const
  rw [continuous_iff_continuousAt]
  intro m
  have helim := hlim m (fun _ => 1) (fun a => by simpa only [mul_one] using (he a).1)
  simp only [mul_one] at helim
  have hratio (a : ℝ) :
      ∫ z, F z ∂(volume : Measure (box r → ℝ)).tilted (fun z => -zeroBoxEnergy g a 0 r z) =
        (∫ z, e a z * F z) / ∫ z, e a z := by
    rw [integral_tilted]
    simp only [smul_eq_mul, div_eq_mul_inv]
    simp_rw [mul_right_comm _ (_ : ℝ)⁻¹ (F _)]
    rw [integral_mul_const]
  have ht := ((hlim m F hi).div helim (he m).2.ne').congr
    (fun a => (hratio a).symm)
  change Tendsto _ _ (𝓝 (∫ z, F z ∂(volume : Measure (box r → ℝ)).tilted (fun z => -zeroBoxEnergy g m 0 r z)))
  rw [hratio m]
  exact ht

/-- The box two-point function is continuous in the mass. -/
public theorem critical_box_correlation_continuous (hp : PressureLimit.Stmt)
    (hd : DataGibbsIsProbability.Stmt) (hg : 0 < g) (x y : Site) :
    Continuous (fun m => ∫ φ, φ x * φ y ∂boxGibbs g m r) := by
  let F (z : box r → ℝ) := glue (box r) z 0 x * glue (box r) z 0 y
  have hF (m : ℝ) :
      Integrable (fun φ : Field => φ x * φ y) (boxGibbs g m r) := by
    have hh := ((hd g hg).1 (SiteData.uniform m 0) (box r) 0).2 2 ![x, y]
    simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      dataSpecification_uniform, boxGibbs] using hh
  have hF' (m : ℝ) :
      Integrable F ((volume : Measure (box r → ℝ)).tilted (fun z => -zeroBoxEnergy g m 0 r z)) := by
    have h := hF m
    rw [zeroBox_gibbs_tilt hp hg m] at h
    exact (integrable_map_measure (by fun_prop : Measurable (fun φ : Field => φ x * φ y)).aestronglyMeasurable
      (measurable_glue (box r) 0).aemeasurable).mp h
  have he (m : ℝ) : (∫ φ, φ x * φ y ∂boxGibbs g m r) =
      (∫ z, F z ∂(volume : Measure (box r → ℝ)).tilted (fun z => -zeroBoxEnergy g m 0 r z)) := by
    rw [zeroBox_gibbs_tilt hp hg m, integral_map (measurable_glue (box r) 0).aemeasurable (by fun_prop)]
  simpa only [← he] using tilted_integrals_continuous hp hg F hF'

end Phi44.Proofs
