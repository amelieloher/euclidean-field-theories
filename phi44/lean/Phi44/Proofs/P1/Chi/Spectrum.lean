module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Phi44.Proofs.S1011.Cov.WeakFourier
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Spectral limits at fixed observation level

The Fourier coefficient argument in Proposition 1.1 (lines 2985–2989).
Absolute summability of the covariances gives a continuous density. The
positive and negative parts allow the Fourier argument before positivity of
the density has been established.
-/

open Filter MeasureTheory UnitAddTorus
open scoped Topology ENNReal ComplexConjugate

namespace Phi44.Proofs

variable {d : Type*} [Fintype d]

/-- The probability Haar measure on the momentum torus. -/
@[expose] public noncomputable def chi_momentumHaar : Measure (UnitAddTorus d) :=
  Measure.pi fun _ => AddCircle.haarAddCircle

private instance : IsProbabilityMeasure (chi_momentumHaar : Measure (UnitAddTorus d)) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : d => AddCircle.haarAddCircle))

private instance : Measure.IsOpenPosMeasure (chi_momentumHaar : Measure (UnitAddTorus d)) :=
  inferInstanceAs (Measure.IsOpenPosMeasure (Measure.pi fun _ : d => AddCircle.haarAddCircle))

private theorem chi_integrable_test {E : Type*} [NormedAddCommGroup E]
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {f : X → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport
    (isCompact_univ.of_isClosed_subset isClosed_closure (Set.subset_univ _))

/-- Finite measure with the positive part of the continuous density. -/
public noncomputable def chi_density_measure (D : C(UnitAddTorus d, ℝ)) :
    FiniteMeasure (UnitAddTorus d) := by
  let μ := chi_momentumHaar.withDensity fun x => ENNReal.ofReal (D x)
  exact ⟨μ, isFiniteMeasure_withDensity_ofReal (chi_integrable_test chi_momentumHaar D.continuous).hasFiniteIntegral⟩

private theorem chi_integral_density {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : C(UnitAddTorus d, ℝ)) (F : C(UnitAddTorus d, E)) :
    ∫ x, F x ∂(chi_density_measure D : Measure _) = ∫ x, max 0 (D x) • F x ∂chi_momentumHaar := by
  change (∫ x, F x ∂chi_momentumHaar.withDensity (fun x => ENNReal.ofReal (D x))) = _
  rw [integral_withDensity_eq_integral_toReal_smul₀ D.continuous.measurable.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal', max_comm]

private theorem chi_split_density {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : C(UnitAddTorus d, ℝ)) (F : C(UnitAddTorus d, E)) :
    (∫ x, F x ∂(chi_density_measure D : Measure _)) =
      (∫ x, D x • F x ∂chi_momentumHaar) + (∫ x, F x ∂(chi_density_measure (-D) : Measure _)) := by
  rw [chi_integral_density, chi_integral_density, ← integral_add]
  · apply integral_congr_ae (Eventually.of_forall fun x => ?_)
    rw [← add_smul, ContinuousMap.neg_apply]
    have h : max 0 (D x) = D x + max 0 (-D x) := by
      by_cases hx : 0 ≤ D x
      · rw [max_eq_right hx, max_eq_left (neg_nonpos.mpr hx), add_zero]
      · rw [max_eq_left (le_of_not_ge hx), max_eq_right (neg_nonneg.mpr (le_of_not_ge hx)), add_neg_cancel]
    rw [h]
  · exact chi_integrable_test chi_momentumHaar (D.continuous.smul F.continuous)
  · exact chi_integrable_test chi_momentumHaar ((continuous_const.max (-D).continuous).smul F.continuous)

private theorem chi_tendsto_test_of_density_coeff {μ : ℕ → FiniteMeasure (UnitAddTorus d)}
    {D : C(UnitAddTorus d, ℝ)}
    (hcoeff : ∀ k : d → ℤ, Tendsto (fun n => ∫ x, mFourier k x ∂(μ n : Measure _)) atTop
      (𝓝 (∫ x, D x • mFourier k x ∂chi_momentumHaar))) (F : C(UnitAddTorus d, ℝ)) :
    Tendsto (fun n => ∫ x, F x ∂(μ n : Measure _)) atTop (𝓝 (∫ x, D x * F x ∂chi_momentumHaar)) := by
  have hweak : Tendsto (fun n => μ n + chi_density_measure (-D)) atTop (𝓝 (chi_density_measure D)) := by
    apply covariance_tendsto_of_fourier
    intro k
    rw [chi_split_density D (mFourier k)]
    refine ((hcoeff k).add tendsto_const_nhds).congr fun n => ?_
    exact (integral_add_measure (chi_integrable_test _ (mFourier k).continuous)
      (chi_integrable_test _ (mFourier k).continuous)).symm
  have htest := FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 hweak
    (BoundedContinuousFunction.mkOfCompact F)
  have he (n : ℕ) : (∫ x, F x ∂((μ n + chi_density_measure (-D)) : Measure _)) =
      (∫ x, F x ∂(μ n : Measure _)) + ∫ x, F x ∂(chi_density_measure (-D) : Measure _) :=
    integral_add_measure (chi_integrable_test _ F.continuous)
      (chi_integrable_test _ F.continuous)
  change Tendsto (fun n => ∫ x, F x ∂((μ n + chi_density_measure (-D)) : Measure _)) _
    (𝓝 (∫ x, F x ∂(chi_density_measure D : Measure _))) at htest
  simp_rw [he] at htest
  rw [chi_split_density D F] at htest
  simpa only [smul_eq_mul, add_sub_cancel_right] using htest.sub
    (tendsto_const_nhds (x := ∫ x, F x ∂(chi_density_measure (-D) : Measure _)))

private theorem chi_nonneg_of_tests {D : C(UnitAddTorus d, ℝ)}
    (h : ∀ F : C(UnitAddTorus d, ℝ), (∀ x, 0 ≤ F x) → 0 ≤ ∫ x, D x * F x ∂chi_momentumHaar) :
    ∀ x, 0 ≤ D x := by
  intro x
  by_contra! hx
  let F : C(UnitAddTorus d, ℝ) :=
    ⟨fun y => max 0 (-D y), continuous_const.max D.continuous.neg⟩
  have hF (y : UnitAddTorus d) : 0 ≤ F y := le_max_left _ _
  have hneg (y : UnitAddTorus d) : 0 ≤ -(D y * F y) := by
    by_cases hy : 0 ≤ D y
    · simp [F, max_eq_left (neg_nonpos.mpr hy)]
    · exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hy) (hF y))
  have hcont : Continuous fun y => -(D y * F y) := (D.continuous.mul F.continuous).neg
  have hpos : 0 < ∫ y, -(D y * F y) ∂chi_momentumHaar := by
    apply (integral_pos_iff_support_of_nonneg hneg (chi_integrable_test chi_momentumHaar hcont)).2
    exact hcont.isOpen_support.measure_pos chi_momentumHaar ⟨x, by
      change -(D x * max 0 (-D x)) ≠ 0
      rw [max_eq_right (neg_pos.mpr hx).le]
      exact neg_ne_zero.mpr (mul_ne_zero hx.ne (neg_pos.mpr hx).ne')⟩
  rw [integral_neg] at hpos
  exact (not_lt_of_ge (h F hF)) (neg_pos.mp hpos)

/-- Fourier coefficients converging to those of a continuous real density give
weak convergence to that density. The density is nonnegative, by positivity
of the approximating measures. -/
public theorem chi_spectrum_tendsto_of_density_coeff {μ : ℕ → FiniteMeasure (UnitAddTorus d)}
    {D : C(UnitAddTorus d, ℝ)}
    (hcoeff : ∀ k : d → ℤ, Tendsto (fun n => ∫ x, mFourier k x ∂(μ n : Measure _)) atTop
      (𝓝 (∫ x, D x • mFourier k x ∂chi_momentumHaar))) :
    (∀ x, 0 ≤ D x) ∧ Tendsto μ atTop (𝓝 (chi_density_measure D)) := by
  have hD : ∀ x, 0 ≤ D x := by
    apply chi_nonneg_of_tests
    intro F hF
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds (chi_tendsto_test_of_density_coeff hcoeff F)
      (fun _ => integral_nonneg hF)
  refine ⟨hD, (FiniteMeasure.tendsto_iff_forall_integral_tendsto.2 fun F => ?_)⟩
  change Tendsto (fun n => ∫ x, F.toContinuousMap x ∂(μ n : Measure _)) _ (𝓝
    (∫ x, F.toContinuousMap x ∂(chi_density_measure D : Measure _)))
  rw [chi_integral_density]
  simpa only [max_eq_right (hD _), smul_eq_mul] using
    chi_tendsto_test_of_density_coeff hcoeff F.toContinuousMap

private theorem chi_fourier_orthogonality (j k : d → ℤ) :
    (∫ x, mFourier (-j) x * mFourier k x ∂chi_momentumHaar) = if j = k then 1 else 0 := by
  classical
  have h (a b : ℤ) :
      (∫ x : UnitAddCircle, fourier (-a) x * fourier b x ∂AddCircle.haarAddCircle) =
      if a = b then 1 else 0 := by
    have hh := (orthonormal_iff_ite.mp (orthonormal_fourier (T := 1))) a b
    simpa only [fourierLp, ContinuousMap.inner_toLp, ← fourier_neg, mul_comm] using hh
  simp only [mFourier, ContinuousMap.coe_mk, Pi.neg_apply, ← Finset.prod_mul_distrib]
  rw [chi_momentumHaar,
    integral_fintype_prod_eq_prod (fun i (x : UnitAddCircle) => fourier (-j i) x * fourier (k i) x)]
  simp_rw [h]
  by_cases hjk : j = k
  · subst k
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hjk
    rw [ite_eq_right hjk]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)


/-- An absolutely summable even correlation function determines the limiting
density by its Fourier series. At zero its value is the sum of correlations. -/
public theorem chi_spectrum_tendsto_of_summable {μ : ℕ → FiniteMeasure (UnitAddTorus d)}
    {c : (d → ℤ) → ℝ} (hc : Summable c) (heven : ∀ k, c (-k) = c k)
    (hcoeff : ∀ k : d → ℤ, Tendsto (fun n => ∫ x, mFourier k x ∂(μ n : Measure _)) atTop (𝓝 (c k : ℂ))) :
    ∃ D : C(UnitAddTorus d, ℝ),
      (∀ x, (D x : ℂ) = ∑' k, (c k : ℂ) * mFourier (-k) x) ∧ D 0 = ∑' k, c k ∧
      (∀ x, 0 ≤ D x) ∧ Tendsto μ atTop (𝓝 (chi_density_measure D)) := by
  classical
  let f (k : d → ℤ) := (c k : ℂ) • mFourier (-k)
  have hf : Summable f := hc.abs.of_norm_bounded fun k => by
    rw [show ‖f k‖ = |c k| by simp [f, norm_smul, mFourier_norm, Complex.norm_real]]
  let S : C(UnitAddTorus d, ℂ) := ∑' k, f k
  let D : C(UnitAddTorus d, ℝ) := ⟨fun x => (S x).re, Complex.continuous_re.comp S.continuous⟩
  have hS (x : UnitAddTorus d) : S x = ∑' k, (c k : ℂ) * mFourier (-k) x := by
    change (∑' k, f k) x = _
    rw [← ContinuousMap.tsum_apply hf]
    rfl
  have hD (x : UnitAddTorus d) : (D x : ℂ) = S x := by
    apply Complex.conj_eq_iff_re.mp
    rw [hS, Complex.conj_tsum]
    simp only [map_mul, Complex.conj_ofReal, ← mFourier_neg, neg_neg]
    simpa only [Equiv.neg_apply, neg_neg, heven] using
      (Equiv.neg (d → ℤ)).tsum_eq (fun k => (c k : ℂ) * mFourier (-k) x)
  refine ⟨D, fun x => (hD x).trans (hS x), ?_, ?_⟩
  · have hzero (k : d → ℤ) : mFourier k (0 : UnitAddTorus d) = 1 := by
      simp only [mFourier, ContinuousMap.coe_mk, Pi.zero_apply, fourier_eval_zero, Finset.prod_const_one]
    exact Complex.ofReal_injective (by simpa only [hS, hzero, mul_one, Complex.ofReal_tsum] using hD 0)
  · apply chi_spectrum_tendsto_of_density_coeff
    intro k
    have he : (∫ x, D x • mFourier k x ∂chi_momentumHaar) = (c k : ℂ) := by
      simp_rw [Complex.real_smul, hD, hS, ← tsum_mul_right]
      let F (j : d → ℤ) (x : UnitAddTorus d) := (c j : ℂ) * mFourier (-j) x * mFourier k x
      have hF (j : d → ℤ) : Integrable (F j) chi_momentumHaar :=
        chi_integrable_test chi_momentumHaar
          ((continuous_const.mul (mFourier (-j)).continuous).mul (mFourier k).continuous)
      have hbound (j : d → ℤ) (x : UnitAddTorus d) : ‖F j x‖ ≤ |c j| := by
        have hnorm (i : d → ℤ) : ‖mFourier i x‖ ≤ 1 :=
          ((mFourier i).norm_coe_le_norm x).trans_eq mFourier_norm
        simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc
          _ ≤ |c j| * 1 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hnorm _) (abs_nonneg _))
              (hnorm k) (norm_nonneg _) (mul_nonneg (abs_nonneg _) zero_le_one)
          _ = _ := by rw [mul_one, mul_one]
      have hsum : Summable (fun j => ∫ x, ‖F j x‖ ∂chi_momentumHaar) :=
        hc.abs.of_norm_bounded fun j => by
          rw [Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
          simpa only [integral_const, probReal_univ, one_smul] using integral_mono (hF j).norm (integrable_const |c j|) (hbound j)
      change (∫ x, (∑' j, F j x) ∂chi_momentumHaar) = _
      rw [← integral_tsum_of_summable_integral_norm hF hsum]
      simp_rw [F, mul_assoc, integral_const_mul, chi_fourier_orthogonality]
      rw [tsum_eq_single k (fun j hj => by rw [ite_eq_right hj, mul_zero]), ite_eq_left rfl, mul_one]
    rw [he]
    exact hcoeff k

/-- The uniform wave-variance error survives the weak limit, including at
the zero momentum. Positivity of Haar measure on open sets upgrades the
tested inequality to a pointwise inequality for the continuous densities. -/
public theorem chi_spectrum_bound_from_tests {D R : C(UnitAddTorus d, ℝ)} {E : ℝ}
    (h : ∀ F : C(UnitAddTorus d, ℝ), (∀ x, 0 ≤ F x) →
      |∫ x, (D x - R x) * F x ∂chi_momentumHaar| ≤ E * ∫ x, F x ∂chi_momentumHaar) :
    ∀ x, |D x - R x| ≤ E := by
  let L : C(UnitAddTorus d, ℝ) := ContinuousMap.const _ E - (D - R)
  let U : C(UnitAddTorus d, ℝ) := ContinuousMap.const _ E + (D - R)
  have hL : ∀ x, 0 ≤ L x := by
    apply chi_nonneg_of_tests
    intro F hF
    have hD : Integrable (fun x => (D x - R x) * F x) chi_momentumHaar :=
      chi_integrable_test chi_momentumHaar ((D.continuous.sub R.continuous).mul F.continuous)
    change 0 ≤ ∫ x, (E - (D x - R x)) * F x ∂chi_momentumHaar
    simp_rw [sub_mul E (D _ - R _) (F _)]
    rw [integral_sub ((chi_integrable_test _ F.continuous).const_mul _) hD, integral_const_mul]
    exact sub_nonneg.mpr (le_abs_self _ |>.trans (h F hF))
  have hU : ∀ x, 0 ≤ U x := by
    apply chi_nonneg_of_tests
    intro F hF
    have hD : Integrable (fun x => (D x - R x) * F x) chi_momentumHaar :=
      chi_integrable_test chi_momentumHaar ((D.continuous.sub R.continuous).mul F.continuous)
    simp only [U, ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.const_apply,
      add_mul, integral_add ((chi_integrable_test _ F.continuous).const_mul _) hD, integral_const_mul]
    exact neg_le_iff_add_nonneg'.mp ((abs_le.mp (h F hF)).1)
  intro x
  exact abs_le.mpr ⟨neg_le_iff_add_nonneg'.mpr (hU x), sub_nonneg.mp (hL x)⟩

end Phi44.Proofs
