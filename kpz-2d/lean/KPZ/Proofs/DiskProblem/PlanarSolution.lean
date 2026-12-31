module

public import KPZ.Proofs.DiskProblem.Neumann
public import KPZ.Proofs.DiskProblem.Potential
public import KPZ.Proofs.DiskProblem.RadialAverage
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import KPZ.Proofs.Sanity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The smooth planar cutoff solution

The radial integral equation defines the solution at every radius. Its gradient
is the position vector times a segment average of the source. This formula
allows a regularity bootstrap through the origin.
-/

open Filter Laplacian MeasureTheory Set
open scoped ContDiff Topology InnerProductSpace RealInnerProductSpace

namespace KPZ.DiskProblem

public noncomputable section

private def cutoffRadial (η : Mollifier) (v r : ℝ) : ℝ :=
  1 + v * radialInverse (potentialProfile η * neumannProfile (potentialProfile η) v) r

/-- The extension of the cutoff solution to the plane by the radial integral equation. -/
def cutoffSolution (η : Mollifier) (v : ℝ) (x : Plane) : ℝ := cutoffRadial η v ‖x‖

theorem cutoffSolution_radial (η : Mollifier) (v : ℝ) (x y : Plane) (h : ‖x‖ = ‖y‖) :
    cutoffSolution η v x = cutoffSolution η v y := by
  rw [cutoffSolution, cutoffSolution, h]

theorem cutoffSolution_eq_neumannProfile (η : Mollifier) {v : ℝ}
    (hv : ‖scaledProfileOperator (potentialProfile η) v‖ < 1) (x : Plane)
    (hx : ‖x‖ ≤ 1) :
    cutoffSolution η v x = neumannProfile (potentialProfile η) v ⟨‖x‖, norm_nonneg _, hx⟩ :=
  by
    rw [cutoffSolution, cutoffRadial]
    exact (neumannProfile_eq (potentialProfile η) hv ⟨‖x‖, norm_nonneg _, hx⟩).symm

theorem cutoffSolution_boundary (η : Mollifier) (v : ℝ) (x : Plane) (hx : ‖x‖ = 1) :
    cutoffSolution η v x = 1 := by
  simp only [cutoffSolution, cutoffRadial, hx, radialInverse_one, mul_zero, add_zero]

private def cutoffSource (η : Mollifier) (v : ℝ) (x : Plane) : ℝ :=
  η.autocorr x * cutoffSolution η v x

private theorem cutoffSource_eq_profile (η : Mollifier) {v : ℝ}
    (hv : ‖scaledProfileOperator (potentialProfile η) v‖ < 1) (x : Plane) :
    cutoffSource η v x =
      (potentialProfile η * neumannProfile (potentialProfile η) v)
        (projIcc 0 1 zero_le_one ‖x‖) := by
  simp only [cutoffSource, ContinuousMap.mul_apply, potentialProfile_apply]
  by_cases hx : ‖x‖ ≤ 1
  · have h := mem_Icc.mpr ⟨norm_nonneg x, hx⟩
    rw [projIcc_of_mem _ h, cutoffSolution_eq_neumannProfile η hv x hx]
    congr 1
    apply diskAutocorr_radial
    rw [norm_smul, norm_diskAxis, mul_one, Real.norm_of_nonneg (norm_nonneg x)]
  · rw [projIcc_of_right_le _ (not_le.mp hx).le]
    have h : ‖(1 : ℝ) • diskAxis‖ = 1 := by rw [one_smul, norm_diskAxis]
    rw [η.autocorr_eq_zero_of_lt (by linarith only [not_le.mp hx]),
      η.autocorr_eq_zero_of_lt (by exact h.symm ▸ (by norm_num : (1 / 4 : ℝ) < 1)),
      zero_mul, zero_mul]

private theorem hasDerivAt_cutoffRadial (η : Mollifier) (v r : ℝ) :
    HasDerivAt (cutoffRadial η v)
      (-(v * (r * ∫ t in (0 : ℝ)..1, t *
        (potentialProfile η * neumannProfile (potentialProfile η) v)
          (projIcc 0 1 zero_le_one (r * t))))) r := by
  unfold cutoffRadial
  simpa only [mul_neg] using
    ((hasDerivAt_radialInverse_integral (potentialProfile η *
      neumannProfile (potentialProfile η) v) r).const_mul v).const_add 1

private theorem hasFDerivAt_norm_plane (x : Plane) (hx : x ≠ 0) :
    HasFDerivAt (fun y : Plane => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hn := norm_ne_zero_iff.mpr hx
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 hn)
  have he : (1 / (2 * ‖x‖) : ℝ) • (2 • innerSL ℝ x) = ‖x‖⁻¹ • innerSL ℝ x := by
    rw [two_nsmul, ← two_smul ℝ, smul_smul]
    congr 1
    field_simp
  simpa only [Real.sqrt_sq (norm_nonneg _), he] using h

private theorem hasFDerivAt_cutoffSolution (η : Mollifier) {v : ℝ}
    (hv : ‖scaledProfileOperator (potentialProfile η) v‖ < 1) (x : Plane) :
    HasFDerivAt (cutoffSolution η v)
      ((-(v * segmentAverage (cutoffSource η v) x)) • innerSL ℝ x) x := by
  by_cases hx : x = 0
  · subst x
    have hd : HasDerivAt (cutoffRadial η v) 0 0 := by
      simpa only [zero_mul, mul_zero, neg_zero] using hasDerivAt_cutoffRadial η v 0
    have hs : Tendsto (fun y : Plane => ‖y‖) (𝓝 0) (𝓝 (0 : ℝ)) := by
      have hh := continuous_norm.continuousAt (x := (0 : Plane))
      change Tendsto (fun y : Plane => ‖y‖) (𝓝 0) (𝓝 ‖(0 : Plane)‖) at hh
      rwa [norm_zero] at hh
    rw [hasFDerivAt_iff_isLittleO]
    simp only [innerSL, map_zero, smul_zero, zero_apply, sub_zero, cutoffSolution, norm_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hh := ((Asymptotics.isLittleO_iff.mp hd.isLittleO hc).filter_mono hs)
    filter_upwards [hh] with y hy
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, sub_zero, smul_zero,
      Real.norm_of_nonneg (norm_nonneg y)] at hy
    exact hy
  · have hd := (hasDerivAt_cutoffRadial η v ‖x‖).comp_hasFDerivAt x (hasFDerivAt_norm_plane x hx)
    have he : segmentAverage (cutoffSource η v) x = ∫ t in (0 : ℝ)..1, t *
        (potentialProfile η * neumannProfile (potentialProfile η) v)
          (projIcc 0 1 zero_le_one (‖x‖ * t)) := by
      rw [segmentAverage_apply]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      dsimp only
      rw [smul_eq_mul, cutoffSource_eq_profile η hv, norm_smul,
        Real.norm_of_nonneg ht.1, mul_comm t ‖x‖]
    unfold cutoffSolution
    have hcoeff : (-(v * (‖x‖ * segmentAverage (cutoffSource η v) x))) * ‖x‖⁻¹ =
        -(v * segmentAverage (cutoffSource η v) x) := by
      field_simp [norm_ne_zero_iff.mpr hx]
    rw [he] at hcoeff
    rw [smul_smul, hcoeff] at hd
    simpa only [he, Function.comp_def] using hd

/-- The gradient formula has no singular coefficient at the origin. -/
theorem gradient_cutoffSolution (η : Mollifier) {v : ℝ}
    (hv : ‖scaledProfileOperator (potentialProfile η) v‖ < 1) :
    gradient (cutoffSolution η v) = fun x =>
      (-(v * segmentAverage (fun y => η.autocorr y * cutoffSolution η v y) x)) • x := by
  apply gradient_eq
  intro x
  rw [hasGradientAt_iff_hasFDerivAt]
  change HasFDerivAt (cutoffSolution η v)
    (innerSL ℝ ((-(v * segmentAverage (cutoffSource η v) x)) • x)) x
  have he (c : ℝ) : innerSL ℝ (c • x) = c • innerSL ℝ x := by
    ext y
    simp [innerSL_apply_apply]
  rw [he]
  exact hasFDerivAt_cutoffSolution η hv x

/-- Smoothness follows by bootstrapping the nonsingular gradient formula. -/
theorem contDiff_cutoffSolution (η : Mollifier) {v : ℝ}
    (hv : ‖scaledProfileOperator (potentialProfile η) v‖ < 1) :
    ContDiff ℝ ∞ (cutoffSolution η v) := by
  apply contDiff_infty.mpr
  intro n
  induction n with
  | zero =>
    exact contDiff_zero.2 (continuous_iff_continuousAt.mpr
      fun x => (hasFDerivAt_cutoffSolution η hv x).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
    have hsource : ContDiff ℝ n (cutoffSource η v) :=
      ((contDiff_infty.mp (contDiff_diskAutocorr η)) n).mul ih
    refine ⟨_, ?_, hasFDerivAt_cutoffSolution η hv⟩
    have hfactor := (contDiff_const.mul (contDiff_segmentAverage hsource) :
      ContDiff ℝ n (fun x : Plane => v * segmentAverage (cutoffSource η v) x)).neg
    exact hfactor.smul ((innerSL ℝ (E := Plane)).contDiff)

private theorem segmentAverage_ray (g : Plane → ℝ) (x : Plane) (a : ℝ) :
    a ^ 2 * segmentAverage g (a • x) = ∫ s in (0 : ℝ)..a, s * g (s • x) := by
  calc
    a ^ 2 * segmentAverage g (a • x) =
        a * ∫ t in (0 : ℝ)..1, (a * t) * g ((a * t) • x) := by
      rw [segmentAverage_apply]
      simp_rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _
      simp only [smul_smul]
      ring_nf
    _ = _ := by
      simpa only [smul_eq_mul, mul_zero, mul_one] using
        intervalIntegral.smul_integral_comp_mul_left
          (f := fun s : ℝ => s * g (s • x)) (a := 0) (b := 1) a

private theorem segmentAverage_radial_deriv {g : Plane → ℝ} (hg : ContDiff ℝ 1 g) (x : Plane) :
    2 * segmentAverage g x + fderiv ℝ (segmentAverage g) x x = g x := by
  let A := segmentAverage g
  have hc : Continuous (fun s : ℝ => s * g (s • x)) :=
    continuous_id.mul (hg.continuous.comp (continuous_id.smul continuous_const))
  have hi : HasDerivAt (fun a : ℝ => ∫ s in (0 : ℝ)..a, s * g (s • x)) (g x) 1 := by
    simpa only [one_smul, one_mul] using intervalIntegral.integral_hasDerivAt_right
      (f := fun s : ℝ => s * g (s • x)) (a := 0) (b := 1)
      (hc.intervalIntegrable 0 1) hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have ha : HasFDerivAt A (fderiv ℝ A x) x :=
    ((contDiff_segmentAverage hg).differentiable one_ne_zero).differentiableAt.hasFDerivAt
  have hsmul : HasDerivAt (fun a : ℝ => a • x) x 1 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (1 : ℝ)).smul_const x
  have hp := ((hasDerivAt_pow 2 (1 : ℝ)).mul
    (ha.comp_hasDerivAt_of_eq 1 hsmul (by simp)))
  have he : HasDerivAt (fun a : ℝ => a ^ 2 * A (a • x))
      (2 * A x + fderiv ℝ A x x) 1 := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, one_pow, mul_one, one_smul, one_mul,
      Function.comp_apply, Pi.mul_def] using hp
  have he' : HasDerivAt (fun a : ℝ => a ^ 2 * A (a • x)) (g x) 1 :=
    hi.congr_of_eventuallyEq (Eventually.of_forall (segmentAverage_ray g x))
  exact he.unique he'

/-- The smooth cutoff solution solves the planar equation, at the center as well. -/
theorem laplacian_cutoffSolution (η : Mollifier) {v : ℝ}
    (hv : ‖scaledProfileOperator (potentialProfile η) v‖ < 1) (x : Plane) :
    Δ (cutoffSolution η v) x + v * η.autocorr x * cutoffSolution η v x = 0 := by
  let g := cutoffSource η v
  let A := segmentAverage g
  let B : OrthonormalBasis (Fin 2) ℝ Plane := EuclideanSpace.basisFun (Fin 2) ℝ
  have hg : ContDiff ℝ 1 g :=
    ((contDiff_infty.mp (contDiff_diskAutocorr η)) 1).mul
      ((contDiff_infty.mp (contDiff_cutoffSolution η hv)) 1)
  have hf : fderiv ℝ (cutoffSolution η v) = fun y => -(v * A y) • innerSL ℝ y :=
    funext fun y => (hasFDerivAt_cutoffSolution η hv y).fderiv
  have hd : HasFDerivAt A (fderiv ℝ A x) x :=
    ((contDiff_segmentAverage hg).differentiable one_ne_zero).differentiableAt.hasFDerivAt
  have hsum : ∑ i, fderiv ℝ A x (B i) * ⟪x, B i⟫_ℝ = fderiv ℝ A x x := by
    calc
      _ = ∑ i, fderiv ℝ A x (⟪B i, x⟫_ℝ • B i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul, smul_eq_mul, real_inner_comm x, mul_comm]
      _ = _ := by rw [← map_sum, B.sum_repr']
  have hdiag (e : Plane) :
      iteratedFDeriv ℝ 2 (cutoffSolution η v) x ![e, e] =
      -(v * fderiv ℝ A x e) * ⟪x, e⟫_ℝ - v * A x * ‖e‖ ^ 2 := by
    rw [← bilinearIteratedFDerivTwo_eq_iteratedFDeriv, bilinearIteratedFDerivTwo, hf]
    have hinner : HasFDerivAt (fun y : Plane => innerSL ℝ y) (innerSL ℝ) x :=
      ContinuousLinearMap.hasFDerivAt _
    have hprod := ((hd.const_mul v).neg).smul hinner
    change fderiv ℝ (fun y => -(v * A y) • innerSL ℝ y) x e e = _
    have hh : HasFDerivAt (fun y => -(v * A y) • innerSL ℝ y) _ x := hprod
    rw [hh.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
      Pi.neg_apply, ContinuousLinearMap.smulRight_apply, neg_apply]
    have hself : innerSL ℝ e e = ‖e‖ ^ 2 :=
      (innerSL_apply_apply ℝ e e).trans (real_inner_self_eq_norm_sq e)
    rw [hself]
    ring
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ B]
  dsimp only
  simp_rw [hdiag, B.orthonormal.norm_eq_one, one_pow, mul_one, Finset.sum_sub_distrib,
    neg_mul, Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum, hsum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hr := segmentAverage_radial_deriv hg x
  change 2 * A x + fderiv ℝ A x x = g x at hr
  change -_ - _ + v * (η.autocorr x * cutoffSolution η v x) = 0
  have hsource : v * (η.autocorr x * cutoffSolution η v x) = v * g x := rfl
  rw [hsource, ← hr]
  ring

end

end KPZ.DiskProblem
