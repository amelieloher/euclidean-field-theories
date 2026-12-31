module

public import KPZ.Proofs.Foundations.EhrhardLimit.Lib.Gaussian.IntegrationByParts
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import KPZ.Proofs.Foundations.EhrhardLimit.Lib.Ehrhard.GaussianSmoothClass
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! # Gaussian integration by parts for two linear maps

The maps give the argument of a smooth test and the direction in which it
is differentiated. This form of integration by parts permits singular Gaussian
laws, since it is proved on the independent standard coordinates. The coordinate
integration-by-parts lemma is adapted from
`KPZ.Ehrhard.Gaussian.standardGaussian_integration_by_parts` in
https://github.com/scottnarmstrong/Critical2DKPZ.
-/

open Filter MeasureTheory
open scoped Topology
open KPZ.Ehrhard.Gaussian

namespace KPZ.PeriodicComparison

public theorem eq_sum_single {n : ℕ} (x : Fin n → ℝ) :
    x = ∑ i, x i • Pi.single i (1 : ℝ) := by
  classical
  ext i
  simp [Pi.single_apply]

/-- Contract the second derivative against the columns of the two maps. -/
private theorem integral_directional_derivative {n m : ℕ}
    (T S : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ))
    {F : (Fin m → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    {C : ℝ} (hC : 0 ≤ C)
    (h₁ : ∀ x, ‖fderiv ℝ F x‖ ≤ C)
    (h₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C) :
    (∫ z, fderiv ℝ F (T z) (S z) ∂standardGaussianMeasure n) =
      ∫ z, ∑ i, fderiv ℝ (fderiv ℝ F) (T z) (T (Pi.single i 1)) (S (Pi.single i 1))
        ∂standardGaussianMeasure n := by
  let e (i : Fin n) : Fin n → ℝ := Pi.single i 1
  let g (i : Fin n) (z : Fin n → ℝ) := fderiv ℝ F (T z) (S (e i))
  have hD : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  have hg (i : Fin n) : ContDiff ℝ 1 (g i) := by
    exact (hD.comp T.contDiff).clm_apply contDiff_const
  have hd (i : Fin n) (z : Fin n → ℝ) :
      HasFDerivAt (g i)
        ((ContinuousLinearMap.apply ℝ ℝ (S (e i))).comp
          ((fderiv ℝ (fderiv ℝ F) (T z)).comp T)) z := by
    exact (ContinuousLinearMap.apply ℝ ℝ (S (e i))).hasFDerivAt.comp z
      (((hD.differentiable_one _).hasFDerivAt).comp z T.hasFDerivAt)
  have ha (i : Fin n) (z : Fin n → ℝ) : |g i z| ≤ C * ‖S (e i)‖ :=
    ((fderiv ℝ F (T z)).le_opNorm _).trans (mul_le_mul_of_nonneg_right (h₁ _) (norm_nonneg _))
  have hb (i : Fin n) (z : Fin n → ℝ) :
      ‖fderiv ℝ (g i) z‖ ≤ ‖S (e i)‖ * (C * ‖T‖) := by
    rw [(hd i z).fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    gcongr
    · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
        (fun f => by simpa only [ContinuousLinearMap.apply_apply, mul_comm] using f.le_opNorm (S (e i)))
    · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (h₂ _) (norm_nonneg _))
  have hibp (i : Fin n) :
      (∫ z, z i * g i z ∂standardGaussianMeasure n) =
        ∫ z, fderiv ℝ (fderiv ℝ F) (T z) (T (e i)) (S (e i))
          ∂standardGaussianMeasure n := by
    rw [standardGaussian_integration_by_parts (hg i) (i := i)]
    · apply integral_congr_ae
      exact ae_of_all _ fun z => by
        rw [coordinateDerivative, (hd i z).fderiv]
        rfl
    · refine ⟨C * ‖S (e i)‖ + ‖S (e i)‖ * (C * ‖T‖), 0, by positivity, ?_⟩
      intro z
      rw [pow_zero, mul_one]
      exact add_le_add (ha i z) (hb i z)
  have hin (i : Fin n) : Integrable (fun z => z i * g i z) (standardGaussianMeasure n) := by
    apply Ehrhard.integrable_of_pi_polynomial_bound ((continuous_apply i).mul (hg i).continuous).measurable
      (C := C * ‖S (e i)‖) (d := 1) (by positivity)
    intro z
    change |z i * g i z| ≤ _
    rw [abs_mul, pow_one]
    calc
      _ ≤ ‖z‖ * (C * ‖S (e i)‖) := mul_le_mul
        (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm z i) (ha i z)
        (abs_nonneg _) (norm_nonneg _)
      _ ≤ C * ‖S (e i)‖ * (1 + ‖z‖) := by
        rw [mul_comm ‖z‖]
        gcongr
        linarith
  have hout (i : Fin n) :
      Integrable (fun z => fderiv ℝ (fderiv ℝ F) (T z) (T (e i)) (S (e i)))
        (standardGaussianMeasure n) := by
    have hc : Continuous (coordinateDerivative (g i) i) :=
      (hg i).continuous_fderiv (by norm_num) |>.clm_apply continuous_const
    have he (z : Fin n → ℝ) :
        coordinateDerivative (g i) i z =
          fderiv ℝ (fderiv ℝ F) (T z) (T (e i)) (S (e i)) := by
      rw [coordinateDerivative, (hd i z).fderiv]
      rfl
    simp_rw [← he]
    refine (integrable_const (‖S (e i)‖ * (C * ‖T‖))).mono' hc.aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    calc
      _ ≤ ‖fderiv ℝ (g i) z‖ := by
        have h := (fderiv ℝ (g i) z).le_opNorm (e i)
        rwa [show ‖e i‖ = 1 by simp [e, Pi.norm_single], mul_one] at h
      _ ≤ _ := hb i z
  have hsum (z : Fin n → ℝ) : fderiv ℝ F (T z) (S z) = ∑ i, z i * g i z := by
    conv_lhs => arg 2; arg 2; rw [eq_sum_single z]
    rw [map_sum, map_sum]
    simp only [map_smul, smul_eq_mul, e, g]
  simp_rw [hsum]
  rw [integral_finsetSum _ (fun i _ => hin i), integral_finsetSum _ (fun i _ => hout i)]
  exact Finset.sum_congr rfl fun i _ => hibp i

/-- Differentiate the Gaussian average along a differentiable path of linear maps. -/
private theorem hasDerivAt_gaussian_map_average {n m : ℕ}
    {F : (Fin m → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    {C : ℝ} (hC : 0 ≤ C)
    (h₀ : ∀ x, |F x| ≤ C) (h₁ : ∀ x, ‖fderiv ℝ F x‖ ≤ C)
    (h₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C)
    {T S : ℝ → ((Fin n → ℝ) →L[ℝ] (Fin m → ℝ))}
    (hT : ∀ t, HasDerivAt T (S t) t)
    {B : ℝ} (hB : 0 ≤ B) (hS : ∀ t, ‖S t‖ ≤ B) (t : ℝ) :
    HasDerivAt (fun r => ∫ z, F (T r z) ∂standardGaussianMeasure n)
      (∫ z, ∑ i, fderiv ℝ (fderiv ℝ F) (T t z) (T t (Pi.single i 1)) (S t (Pi.single i 1))
        ∂standardGaussianMeasure n) t := by
  let D (r : ℝ) (z : Fin n → ℝ) := fderiv ℝ F (T r z) (S r z)
  have hc : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  have hmeas (r : ℝ) : AEStronglyMeasurable (fun z => F (T r z)) (standardGaussianMeasure n) :=
    (hc.continuous.comp (T r).continuous).aestronglyMeasurable
  have hvalue : Integrable (fun z => F (T t z)) (standardGaussianMeasure n) :=
    (integrable_const C).mono' (hmeas t) (ae_of_all _ fun z => by
      simpa only [Real.norm_eq_abs] using h₀ (T t z))
  have hdom : Integrable (fun z : Fin n → ℝ => (C * B) * (1 + ‖z‖))
      (standardGaussianMeasure n) := by
    have := isGaussian_standardGaussianMeasure n
    simpa only [pow_one] using
      (memLp_one_add_norm_pow_of_gaussian (μ := standardGaussianMeasure n) 1
        |>.integrable (by norm_num)).const_mul (C * B)
  have hbound : ∀ᵐ z ∂standardGaussianMeasure n, ∀ r ∈ Set.univ,
      ‖D r z‖ ≤ (C * B) * (1 + ‖z‖) :=
    ae_of_all _ fun z r _ => calc
      _ ≤ ‖fderiv ℝ F (T r z)‖ * ‖S r z‖ := (fderiv ℝ F (T r z)).le_opNorm _
      _ ≤ C * (B * ‖z‖) := mul_le_mul (h₁ _)
        (((S r).le_opNorm z).trans (mul_le_mul_of_nonneg_right (hS r) (norm_nonneg _)))
        (norm_nonneg _) hC
      _ ≤ _ := by rw [← mul_assoc]; gcongr; linarith
  have hdiff : ∀ᵐ z ∂standardGaussianMeasure n, ∀ r ∈ Set.univ,
      HasDerivAt (fun q => F (T q z)) (D r z) r := by
    apply ae_of_all
    intro z r _
    have hz : HasDerivAt (fun q => T q z) (S r z) r :=
      (ContinuousLinearMap.apply ℝ (Fin m → ℝ) z).hasFDerivAt.comp_hasDerivAt r (hT r)
    exact (hc.differentiable_one _).hasFDerivAt.comp_hasDerivAt r hz
  have hm : Continuous (D t) :=
    ((hc.continuous_fderiv (by norm_num)).comp (T t).continuous).clm_apply (S t).continuous
  rw [← integral_directional_derivative (T t) (S t) hF hC h₁ h₂]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem
    (Eventually.of_forall hmeas) hvalue hm.aestronglyMeasurable hbound hdom hdiff).2

private theorem bilinear_sum_columns {n m : ℕ}
    (H : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) →L[ℝ] ℝ)
    (T S : Fin n → Fin m → ℝ) :
    (∑ i, H (T i) (S i)) =
      ∑ j, ∑ k, (∑ i, T i j * S i k) * H (Pi.single j 1) (Pi.single k 1) := by
  have hex (x y : Fin m → ℝ) :
      H x y = ∑ j, ∑ k, (x j * y k) * H (Pi.single j 1) (Pi.single k 1) := by
    conv_lhs => arg 1; arg 2; rw [eq_sum_single x]
    conv_lhs => arg 2; rw [eq_sum_single y]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
    simp only [Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  calc
    _ = ∑ i, ∑ j, ∑ k, (T i j * S i k) * H (Pi.single j 1) (Pi.single k 1) :=
      Finset.sum_congr rfl fun i _ => hex (T i) (S i)
    _ = _ := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_comm

/-- Finite Gaussian comparison in independent standard coordinates.

The two maps use orthogonal rows across the two families. Their within-family
row products are the covariances. Equal diagonal variances cancel from the
derivative, leaving just the sign of the mixed partial derivatives.
-/
public theorem gaussian_map_comparison {n m : ℕ}
    (A B : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ))
    (hind : ∀ j k, (∑ i, A (Pi.single i 1) j * B (Pi.single i 1) k) = 0)
    (hdiag : ∀ j, (∑ i, A (Pi.single i 1) j * A (Pi.single i 1) j) =
      ∑ i, B (Pi.single i 1) j * B (Pi.single i 1) j)
    (hle : ∀ j k, (∑ i, A (Pi.single i 1) j * A (Pi.single i 1) k) ≤
      ∑ i, B (Pi.single i 1) j * B (Pi.single i 1) k)
    {F : (Fin m → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    {C : ℝ} (hC : 0 ≤ C)
    (h₀ : ∀ x, |F x| ≤ C) (h₁ : ∀ x, ‖fderiv ℝ F x‖ ≤ C)
    (h₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C)
    (hmixed : ∀ x j k, j ≠ k →
      fderiv ℝ (fderiv ℝ F) x (Pi.single j 1) (Pi.single k 1) ≤ 0) :
    (∫ z, F (B z) ∂standardGaussianMeasure n) ≤ ∫ z, F (A z) ∂standardGaussianMeasure n := by
  let T (t : ℝ) := Real.cos t • A + Real.sin t • B
  let S (t : ℝ) := (-Real.sin t) • A + Real.cos t • B
  let f (t : ℝ) := ∫ z, F (T t z) ∂standardGaussianMeasure n
  have hd (t : ℝ) : HasDerivAt T (S t) t :=
    ((Real.hasDerivAt_cos t).smul_const A).add ((Real.hasDerivAt_sin t).smul_const B)
  have hs (t : ℝ) : ‖S t‖ ≤ ‖A‖ + ‖B‖ := by
    calc
      _ ≤ ‖(-Real.sin t) • A‖ + ‖Real.cos t • B‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
        exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _))
          (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _))
  have hder (t : ℝ) := hasDerivAt_gaussian_map_average hF hC h₀ h₁ h₂ hd (by positivity) hs t
  have hsign (t : ℝ) (ht : t ∈ Set.Icc 0 (Real.pi / 2)) : deriv f t ≤ 0 := by
    rw [(hder t).deriv]
    apply integral_nonpos
    intro z
    change (∑ i, fderiv ℝ (fderiv ℝ F) (T t z) (T t (Pi.single i 1)) (S t (Pi.single i 1))) ≤ 0
    rw [bilinear_sum_columns (fderiv ℝ (fderiv ℝ F) (T t z))
      (fun i => T t (Pi.single i 1)) (fun i => S t (Pi.single i 1))]
    apply Finset.sum_nonpos
    intro j _
    apply Finset.sum_nonpos
    intro k _
    have hrev : (∑ i, B (Pi.single i 1) j * A (Pi.single i 1) k) = 0 := by
      simpa only [mul_comm] using hind k j
    have hex :
        (∑ i, T t (Pi.single i 1) j * S t (Pi.single i 1) k) =
        Real.sin t * Real.cos t *
          ((∑ i, B (Pi.single i 1) j * B (Pi.single i 1) k) -
            (∑ i, A (Pi.single i 1) j * A (Pi.single i 1) k)) := by
      have he (i : Fin n) :
          T t (Pi.single i 1) j * S t (Pi.single i 1) k =
            -(Real.sin t * Real.cos t) * (A (Pi.single i 1) j * A (Pi.single i 1) k) +
            Real.cos t ^ 2 * (A (Pi.single i 1) j * B (Pi.single i 1) k) -
            Real.sin t ^ 2 * (B (Pi.single i 1) j * A (Pi.single i 1) k) +
            Real.sin t * Real.cos t * (B (Pi.single i 1) j * B (Pi.single i 1) k) := by
        simp only [T, S, add_apply, smul_apply,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hind j k, hrev, mul_zero, add_zero, sub_zero]
      ring
    rw [hex]
    by_cases hjk : j = k
    · subst k
      rw [hdiag, sub_self, mul_zero, zero_mul]
    · have hcos := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
        (neg_nonpos.mpr (half_pos Real.pi_pos).le |>.trans ht.1) ht.2
      have hsin := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans (by linarith [Real.pi_pos]))
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (mul_nonneg hsin hcos) (sub_nonneg.mpr (hle j k))) (hmixed _ _ _ hjk)
  have hanti : AntitoneOn f (Set.Icc 0 (Real.pi / 2)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t _ => (hder t).continuousAt.continuousWithinAt)
      (fun t _ => (hder t).differentiableAt.differentiableWithinAt)
      (fun t ht => hsign t (interior_subset ht))
  have hπ := (half_pos Real.pi_pos).le
  have hend := hanti ⟨le_rfl, hπ⟩ ⟨hπ, le_rfl⟩ hπ
  simpa only [f, T, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero,
    zero_smul, one_smul, zero_add, add_zero] using hend

end KPZ.PeriodicComparison
