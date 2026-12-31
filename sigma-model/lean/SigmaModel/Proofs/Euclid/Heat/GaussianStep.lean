module

public import SigmaModel.Proofs.Euclid.Heat.Taylor
public import SigmaModel.Proofs.Euclid.Heat.NoiseLaw
public import SigmaModel.Proofs.Spin.Source.DeterministicGaussian
public import SigmaModel.Proofs.Spin.Source.GaussianRows
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Gaussian Taylor increment for the scalar heat generator, P2:L2616.
-/

public section

open MeasureTheory Set Filter Finset
open scoped NNReal ENNReal Matrix Topology

namespace SigmaModel.EuclidHeatTools

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

private noncomputable def covariance (b : ℝ) : Matrix (EuclidCoord ι d) (EuclidCoord ι d) ℝ :=
  (2/b) • 1

omit [Fintype ι] in
private theorem covariance_psd {b : ℝ} (hb : 0 < b) :
    (covariance (ι := ι) (d := d) b).PosSemidef :=
  Matrix.PosSemidef.smul Matrix.PosSemidef.one (by positivity)

private theorem gaussian_scale {b : ℝ} (hb : 0 < b) {h : ℝ} (hh : 0 ≤ h) :
    (Bg.gaussianCoords 0 (covariance (ι := ι) (d := d) b)).map
      (fun v => Real.sqrt h • v) =
      Bg.gaussianCoords 0 ((2*h/b) • (1 : Matrix (EuclidCoord ι d) (EuclidCoord ι d) ℝ)) := by
  let A := Real.sqrt h • (1 : Matrix (EuclidCoord ι d) (EuclidCoord ι d) ℝ)
  have H := SpinSource.gaussianCoords_affine_image (0 : EuclidCoords ι d) 0
    (covariance b) A (covariance_psd hb)
  have hA (v : EuclidCoords ι d) : A *ᵥ v = Real.sqrt h • v := by
    simp [A, Matrix.smul_mulVec]
  simp only [zero_add, hA, smul_zero] at H
  rw [H]
  congr 1
  change (Real.sqrt h • (1 : Matrix (EuclidCoord ι d) (EuclidCoord ι d) ℝ)) *
    ((2/b) • 1) * (Real.sqrt h • 1)ᵀ = _
  rw [Matrix.transpose_smul, Matrix.transpose_one, smul_mul_assoc, mul_smul_comm,
    one_mul, smul_mul_assoc, mul_one, smul_smul, smul_smul]
  congr 1
  calc
    _ = (Real.sqrt h)^2 * (2/b) := by ring
    _ = _ := by rw [Real.sq_sqrt hh]; ring

private noncomputable def remainder (f : EuclidCoords ι d → ℝ)
    (z : EuclidCoords ι d) (h : ℝ) (v : EuclidCoords ι d) : ℝ :=
  (f (z + Real.sqrt h • v) - f z - Real.sqrt h * fderiv ℝ f z v) / h

omit [DecidableEq ι] in
private theorem remainder_formula {f : EuclidCoords ι d → ℝ}
    (hf : Bg.HasPolynomialJets f) (z v : EuclidCoords ι d) {h : ℝ} (hh : 0 < h) :
    ∃ c ∈ Ioo 0 (Real.sqrt h), remainder f z h v =
      fderiv ℝ (fderiv ℝ f) (z + c • v) v v / 2 := by
  obtain ⟨c,hc,he⟩ := second_slope_formula (hf.1.of_le (by simp)) z v (Real.sqrt_pos.2 hh)
  rw [Real.sq_sqrt hh.le] at he
  exact ⟨c,hc,he⟩

omit [DecidableEq ι] in
private theorem hessian_eval_bound {f : EuclidCoords ι d → ℝ} (z v : EuclidCoords ι d) :
    ‖fderiv ℝ (fderiv ℝ f) z v v‖ ≤ ‖iteratedFDeriv ℝ 2 f z‖ * ‖v‖^2 := by
  calc
    _ ≤ ‖fderiv ℝ (fderiv ℝ f) z v‖ * ‖v‖ :=
      (fderiv ℝ (fderiv ℝ f) z v).le_opNorm v
    _ ≤ (‖fderiv ℝ (fderiv ℝ f) z‖ * ‖v‖) * ‖v‖ :=
      mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ f) z).le_opNorm v) (norm_nonneg _)
    _ = _ := by rw [← norm_iteratedFDeriv_one (fderiv ℝ f),
      norm_iteratedFDeriv_fderiv, pow_two, mul_assoc]

omit [DecidableEq ι] in
private theorem remainder_bound {f : EuclidCoords ι d → ℝ} (hf : Bg.HasPolynomialJets f)
    {C : ℝ} {k : ℕ} (hC : 0 ≤ C)
    (hb : ∀ z, ‖iteratedFDeriv ℝ 2 f z‖ ≤ C * (1+‖z‖)^k)
    (z v : EuclidCoords ι d) {h : ℝ} (hh : h ∈ Set.Ioc 0 1) :
    ‖remainder f z h v‖ ≤ C * (1+‖z‖)^k * (1+‖v‖)^(k+2) := by
  obtain ⟨c,hc,he⟩ := remainder_formula hf z v hh.1
  have hc1 : c ≤ 1 := hc.2.le.trans (by simpa using Real.sqrt_le_sqrt hh.2)
  have hnorm : 1+‖z+c • v‖ ≤ (1+‖z‖)*(1+‖v‖) := by
    rw [add_mul, one_mul]
    have h := norm_add_le z (c • v)
    rw [norm_smul, Real.norm_of_nonneg hc.1.le] at h
    nlinarith [mul_le_mul_of_nonneg_right hc1 (norm_nonneg v),
      mul_nonneg (norm_nonneg z) (norm_nonneg v)]
  rw [he, norm_div, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  calc
    _ ≤ ‖iteratedFDeriv ℝ 2 f (z+c • v)‖ * ‖v‖^2 :=
      (div_le_self (norm_nonneg _) (by norm_num)).trans (hessian_eval_bound _ _)
    _ ≤ C * ((1+‖z‖)*(1+‖v‖))^k * (1+‖v‖)^2 := by
      gcongr
      · exact (hb _).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hnorm _) hC)
      · exact le_add_of_nonneg_left zero_le_one
    _ = _ := by rw [mul_pow, pow_add]; ring

omit [DecidableEq ι] in
private theorem remainder_tendsto {f : EuclidCoords ι d → ℝ} (hf : Bg.HasPolynomialJets f)
    (z v : EuclidCoords ι d) :
    Tendsto (fun h => remainder f z h v) (𝓝[>] 0)
      (𝓝 (fderiv ℝ (fderiv ℝ f) z v v / 2)) := by
  let g (c : ℝ) := fderiv ℝ (fderiv ℝ f) (z+c • v) v v / 2
  have hc : Continuous g := by
    have hdf : ContDiff ℝ 2 (fderiv ℝ f) := hf.1.fderiv_right (by simp)
    have hD := hdf.continuous_fderiv (by norm_num)
    exact ((hD.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
      continuous_const |>.clm_apply continuous_const).div_const _
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hc.continuousAt ε hε
  have hs : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc' : ContinuousWithinAt Real.sqrt (Set.Ioi 0) 0 :=
      Real.continuous_sqrt.continuousAt.continuousWithinAt
    change Tendsto Real.sqrt (𝓝[>] 0) (𝓝 (Real.sqrt 0)) at hc'
    rwa [Real.sqrt_zero] at hc'
  filter_upwards [self_mem_nhdsWithin, hs.eventually (Iio_mem_nhds hδ)] with h hh hhδ
  obtain ⟨c,hc',he⟩ := remainder_formula hf z v hh
  have hh' : dist c 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc'.1]
    exact hc'.2.trans hhδ
  rw [he]
  simpa [g] using hd hh'

theorem fderiv_coordinate_sum (f : EuclidCoords ι d → ℝ) (z v : EuclidCoords ι d) :
    fderiv ℝ f z v = ∑ c, euclidGrad f z c * v c := by
  have hv : v = ∑ c : EuclidCoord ι d, v c • Pi.single c (1 : ℝ) := by
    ext i
    simp [Pi.single_apply]
  conv_lhs => rw [hv, map_sum]
  apply sum_congr rfl
  intro c _
  rw [map_smul]
  exact mul_comm _ _

private theorem hessian_entry {f : EuclidCoords ι d → ℝ} (hf : Bg.HasPolynomialJets f)
    (z : EuclidCoords ι d) (i j : EuclidCoord ι d) :
    euclidHess f z i j = fderiv ℝ (fderiv ℝ f) z (Pi.single j 1) (Pi.single i 1) := by
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.1.fderiv_right (m := 1) (by simp)).differentiable (by simp)
  unfold euclidHess Bg.coordDeriv
  let L := ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ) : EuclidCoords ι d)
  have h := L.hasFDerivAt.comp z (hd z).hasFDerivAt
  change HasFDerivAt (fun x => fderiv ℝ f x (Pi.single i 1)) _ z at h
  rw [h.fderiv]
  rfl

private theorem hessian_sum {f : EuclidCoords ι d → ℝ} (hf : Bg.HasPolynomialJets f)
    (z v : EuclidCoords ι d) :
    fderiv ℝ (fderiv ℝ f) z v v =
      ∑ j, ∑ i, v j * v i * euclidHess f z i j := by
  let D := fderiv ℝ (fderiv ℝ f) z
  have hv : v = ∑ c : EuclidCoord ι d, v c • Pi.single c (1 : ℝ) := by
    ext i
    simp [Pi.single_apply]
  change D v v = _
  calc
    _ = D (∑ j : EuclidCoord ι d, v j • Pi.single j 1) v := by rw [← hv]
    _ = ∑ j, (D (v j • Pi.single j 1)) v := by rw [map_sum]; exact sum_apply ..
    _ = _ := by
      apply sum_congr rfl
      intro j _
      rw [map_smul, smul_apply, smul_eq_mul]
      conv_lhs => arg 2; arg 2; rw [hv]
      rw [map_sum, mul_sum]
      apply sum_congr rfl
      intro i _
      rw [map_smul, smul_eq_mul, hessian_entry hf]
      change _ = v j * v i * D (Pi.single j 1) (Pi.single i 1)
      ring

private theorem gaussian_linear_zero (f : EuclidCoords ι d → ℝ) (z : EuclidCoords ι d)
    (b : ℝ) :
    (∫ v, fderiv ℝ f z v ∂Bg.gaussianCoords 0 (covariance b)) = 0 := by
  simp_rw [fderiv_coordinate_sum]
  rw [integral_finsetSum]
  · apply sum_eq_zero
    intro i _
    rw [integral_const_mul, Bg.Homotopy.integral_centered_coordinate, mul_zero]
  · intro i _
    exact (Bg.Homotopy.gaussian_integrable_of_growth (continuous_apply i) 0 (covariance b)
      (C := 1) (k := 1) (fun v => by
        simpa only [one_mul, pow_one] using (norm_le_pi_norm v i).trans
          (le_add_of_nonneg_left zero_le_one))).const_mul _

private theorem gaussian_quadratic_mean {f : EuclidCoords ι d → ℝ}
    (hf : Bg.HasPolynomialJets f) {b : ℝ} (hb : 0 < b) (z : EuclidCoords ι d) :
    (∫ v, fderiv ℝ (fderiv ℝ f) z v v / 2 ∂Bg.gaussianCoords 0 (covariance b)) =
      ∑ i, b⁻¹ * Bg.coordDeriv i (Bg.coordDeriv i f) z := by
  let ν := Bg.gaussianCoords 0 (covariance (ι := ι) (d := d) b)
  have hi (i j : EuclidCoord ι d) := SpinSource.gaussian_coordinate_second
    (covariance b) (covariance_psd hb) j i
  simp_rw [hessian_sum hf, integral_div]
  rw [integral_finsetSum]
  · have he (j : EuclidCoord ι d) :
        (∫ v, ∑ i, v j * v i * euclidHess f z i j ∂ν) =
          (2/b) * euclidHess f z j j := by
      rw [integral_finsetSum]
      · have hm (i : EuclidCoord ι d) : (∫ v, v j * v i ∂ν) = covariance b j i :=
          (hi i j).2
        simp_rw [integral_mul_const, hm]
        simp [covariance, Matrix.one_apply, mul_comm]
      · exact fun i _ => (hi i j).1.mul_const _
    change (∑ j, ∫ v, ∑ i, v j * v i * euclidHess f z i j ∂ν) / 2 = _
    simp_rw [he, Finset.sum_div]
    apply sum_congr rfl
    intro i _
    unfold euclidHess
    ring
  · exact fun j _ => integrable_finsetSum _ fun i _ => (hi i j).1.mul_const _

private theorem gaussian_affine_test_integrable {f : EuclidCoords ι d → ℝ}
    (hf : Bg.HasPolynomialJets f) (b a : ℝ) (z : EuclidCoords ι d) :
    Integrable (fun v => f (z+a • v)) (Bg.gaussianCoords 0 (covariance b)) := by
  obtain ⟨C,k,hC,hf0⟩ := hf.2 0
  simp only [norm_iteratedFDeriv_zero] at hf0
  refine Bg.Homotopy.gaussian_integrable_of_growth
    (hf.1.continuous.comp (by fun_prop)) _ _
    (C := C * (1+‖z‖+‖a‖)^k) (k := k) (fun v => ?_)
  have hnorm : 1+‖z+a • v‖ ≤ (1+‖z‖+‖a‖)*(1+‖v‖) := by
    have h := norm_add_le z (a • v)
    rw [norm_smul] at h
    nlinarith [norm_nonneg z, norm_nonneg a, norm_nonneg v,
      mul_nonneg (norm_nonneg z) (norm_nonneg v)]
  refine (hf0 _).trans ?_
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hnorm _) hC

private theorem gaussian_quotient_eq {f : EuclidCoords ι d → ℝ}
    (hf : Bg.HasPolynomialJets f) {b : ℝ} (hb : 0 < b)
    {N : EuclidNoise ι d} (hN : N.IsBrownian b) (z : EuclidCoords ι d)
    {h : ℝ} (hh : 0 < h) :
    letI := N.space
    ((∫ ξ, f (z+N.path ξ h) ∂N.law) - f z) / h =
      ∫ v, remainder f z h v ∂Bg.gaussianCoords 0 (covariance b) := by
  let _ := N.space
  let ν := Bg.gaussianCoords 0 (covariance (ι := ι) (d := d) b)
  have hmap := noise_increment hN (s := 0) le_rfl hh.le
  simp only [(hN.2.2.1 _).2, sub_zero] at hmap
  rw [← gaussian_scale hb hh.le] at hmap
  have hF : Continuous (fun v => f (z+v)) := hf.1.continuous.comp (by fun_prop)
  have hInt := gaussian_affine_test_integrable hf b (Real.sqrt h) z
  have hLin : Integrable (fun v => fderiv ℝ f z v) ν :=
    Bg.Homotopy.gaussian_integrable_of_growth (fderiv ℝ f z).continuous 0 _
      (C := ‖fderiv ℝ f z‖) (k := 1) (fun v => by
        exact ((fderiv ℝ f z).le_opNorm v).trans
          (by rw [pow_one]; gcongr; exact le_add_of_nonneg_left zero_le_one))
  have he : (∫ ξ, f (z+N.path ξ h) ∂N.law) = ∫ v, f (z+Real.sqrt h • v) ∂ν := by
    have hm := noise_eval_measurable hN h
    rw [← integral_map hm.aemeasurable hF.aestronglyMeasurable, hmap,
      integral_map (by fun_prop) hF.aestronglyMeasurable]
  rw [he]
  unfold remainder
  rw [integral_div]
  have hi : Integrable (fun v : EuclidCoords ι d => f (z+Real.sqrt h • v) - f z) ν :=
    hInt.sub (integrable_const (f z))
  have hj : Integrable (fun v : EuclidCoords ι d => Real.sqrt h * fderiv ℝ f z v) ν :=
    hLin.const_mul (Real.sqrt h)
  change _ = (∫ v, f (z+Real.sqrt h • v) - f z - Real.sqrt h * fderiv ℝ f z v ∂ν)/h
  rw [integral_sub hi hj, integral_sub hInt (integrable_const (f z)), integral_const_mul]
  change _ = (_ - Real.sqrt h * (∫ v, fderiv ℝ f z v ∂Bg.gaussianCoords 0 (covariance b)))/h
  rw [gaussian_linear_zero f z b, mul_zero, sub_zero, integral_const]
  simp [ν]

/-- The Gaussian increment quotient converges to the Laplacian part of the generator,
with polynomial domination uniform for steps at most one. -/
theorem gaussian_step {f : EuclidCoords ι d → ℝ}
    (hf : Bg.HasPolynomialJets f) {b : ℝ} (hb : 0 < b)
    {N : EuclidNoise ι d} (hN : N.IsBrownian b) :
    letI := N.space
    let Q := fun z h => ((∫ ξ, f (z+N.path ξ h) ∂N.law) - f z) / h
    (∀ z, Tendsto (Q z) (𝓝[>] 0)
      (𝓝 (∑ i, b⁻¹ * Bg.coordDeriv i (Bg.coordDeriv i f) z))) ∧
    ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧ ∀ z h, h ∈ Set.Ioc 0 1 →
      ‖Q z h‖ ≤ C * (1+‖z‖)^k := by
  let _ := N.space
  let ν := Bg.gaussianCoords 0 (covariance (ι := ι) (d := d) b)
  obtain ⟨C,k,hC,hf2⟩ := hf.2 2
  have hi := Bg.Homotopy.gaussian_power_integrable 0 (covariance (ι := ι) (d := d) b) (k+2)
  have hm (z : EuclidCoords ι d) (h : ℝ) : Measurable (remainder f z h) := by
    unfold remainder
    have hfc := hf.1.continuous.measurable
    fun_prop
  have hiR (z : EuclidCoords ι d) (h : ℝ) (hh : h ∈ Set.Ioc 0 1) :
      Integrable (remainder f z h) ν :=
    (hi.const_mul (C*(1+‖z‖)^k)).mono' (hm z h).aestronglyMeasurable
      (ae_of_all _ fun v => remainder_bound hf hC hf2 z v hh)
  refine ⟨fun z => ?_, ?_⟩
  · have he : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Set.Ioc 0 1 := Ioc_mem_nhdsGT zero_lt_one
    have lim := tendsto_integral_filter_of_dominated_convergence
      (μ := ν) (F := remainder f z)
      (f := fun v => fderiv ℝ (fderiv ℝ f) z v v / 2)
      (fun v => C*(1+‖z‖)^k*(1+‖v‖)^(k+2))
      (Eventually.of_forall fun h => (hm z h).aestronglyMeasurable)
      (he.mono fun h hh => ae_of_all _ fun v => remainder_bound hf hC hf2 z v hh)
      (hi.const_mul _) (ae_of_all _ fun v => remainder_tendsto hf z v)
    rw [gaussian_quadratic_mean hf hb z] at lim
    exact lim.congr' (he.mono fun h hh => (gaussian_quotient_eq hf hb hN z hh.1).symm)
  · let A := ∫ v, (1+‖v‖)^(k+2) ∂ν
    have hA : 0 ≤ A := integral_nonneg fun v => by positivity
    refine ⟨C*A,k,mul_nonneg hC hA,fun z h hh => ?_⟩
    change ‖((∫ ξ, f (z+N.path ξ h) ∂N.law) - f z) / h‖ ≤ _
    rw [gaussian_quotient_eq hf hb hN z hh.1]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _ ≤ ∫ v, C*(1+‖z‖)^k*(1+‖v‖)^(k+2) ∂ν :=
        integral_mono (hiR z h hh).norm (hi.const_mul _) (fun v => remainder_bound hf hC hf2 z v hh)
      _ = _ := by rw [integral_const_mul]; change C*(1+‖z‖)^k*A = _; ring

end SigmaModel.EuclidHeatTools
