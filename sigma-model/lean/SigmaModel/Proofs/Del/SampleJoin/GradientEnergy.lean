module

public import SigmaModel.Defs.Del.Refinement
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Integrated gradient estimates for DelSampleJoin

Square the pointwise interpolation estimate and integrate on the buffered disk,
P2:L4495–4507. Norm bounds on derivatives are used to justify the integrals.
-/

public section

namespace SigmaModel.DelSampleJoin

open Del MeasureTheory

noncomputable section

private def density (u v : JoinContField) (z : E2) : ℝ :=
  ∑ a : Fin 2, ‖(fderiv ℝ u z - fderiv ℝ v z) (EuclideanSpace.single a 1)‖ ^ 2

private theorem density_int {u v : JoinContField} {r B C : ℝ}
    (hu : ∀ᵐ z ∂volume.restrict (joinContDisk r), ‖fderiv ℝ u z‖ ≤ B)
    (hv : ∀ᵐ z ∂volume.restrict (joinContDisk r), ‖fderiv ℝ v z‖ ≤ C) :
    Integrable (density u v) (volume.restrict (joinContDisk r)) := by
  refine Measure.integrableOn_of_bounded (M := ∑ _a : Fin 2, (B + C) ^ 2)
    (ne_of_lt ((isCompact_closedBall (0 : E2) r).measure_lt_top)) ?_ ?_
  · refine (Finset.measurable_fun_sum _ fun a _ => ?_).aestronglyMeasurable
    simp only [sub_apply]
    exact ((measurable_fderiv_apply_const ℝ u _).sub
      (measurable_fderiv_apply_const ℝ v _)).norm.pow_const 2
  · filter_upwards [hu, hv] with z hzu hzv
    rw [density, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    refine Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [sub_apply]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact ((fderiv ℝ u z).le_opNorm _).trans (by simpa using hzu)
    · exact ((fderiv ℝ v z).le_opNorm _).trans (by simpa using hzv)

private theorem density_zero (u : JoinContField) (z : E2) :
    density u (fun _ => 0) z = 2 * insertionEnergyDensity u z := by
  simp [density, insertionEnergyDensity]
  ring

private theorem energy_eq_density (u : JoinContField) (r : ℝ) :
    (∫ z in joinContDisk r, density u (fun _ => 0) z) = 2 * joinContEnergy u (joinContDisk r) := by
  simp only [density_zero, joinContEnergy, integral_const_mul]

private theorem norm_add_sq_bound {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
    (by nlinarith [sq_nonneg (‖x‖ - ‖y‖)])

theorem gradDistanceSq_triangle {u v w : JoinContField} {r A B C : ℝ}
    (hu : ∀ᵐ z ∂volume.restrict (joinContDisk r), ‖fderiv ℝ u z‖ ≤ A)
    (hv : ∀ᵐ z ∂volume.restrict (joinContDisk r), ‖fderiv ℝ v z‖ ≤ B)
    (hw : ∀ᵐ z ∂volume.restrict (joinContDisk r), ‖fderiv ℝ w z‖ ≤ C) :
    gradDistanceSq r u w ≤ 2 * gradDistanceSq r u v + 2 * gradDistanceSq r v w := by
  change (∫ z in joinContDisk r, density u w z) ≤
    2 * (∫ z in joinContDisk r, density u v z) + 2 * (∫ z in joinContDisk r, density v w z)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add
    ((density_int hu hv).const_mul _) ((density_int hv hw).const_mul _)]
  apply integral_mono_ae (density_int hu hw)
    (((density_int hu hv).const_mul _).add ((density_int hv hw).const_mul _))
  refine Filter.Eventually.of_forall fun z => ?_
  simp only [Pi.add_apply, density, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  simp only [sub_apply]
  convert norm_add_sq_bound
    (fderiv ℝ u z (EuclideanSpace.single a 1) - fderiv ℝ v z (EuclideanSpace.single a 1))
    (fderiv ℝ v z (EuclideanSpace.single a 1) - fderiv ℝ w z (EuclideanSpace.single a 1)) using 3
  abel

theorem energy_le_of_gradDistanceSq {u v : JoinContField} {r A B : ℝ}
    (hu : ∀ᵐ z ∂volume.restrict (joinContDisk r), ‖fderiv ℝ u z‖ ≤ A)
    (hv : ∀ᵐ z ∂volume.restrict (joinContDisk r), ‖fderiv ℝ v z‖ ≤ B) :
    joinContEnergy u (joinContDisk r) ≤
      gradDistanceSq r u v + 2 * joinContEnergy v (joinContDisk r) := by
  have h0 : ∀ᵐ z ∂volume.restrict (joinContDisk r), ‖fderiv ℝ (fun _ : E2 => (0 : Amb 3)) z‖ ≤ 0 :=
    Filter.Eventually.of_forall (by simp)
  have h := gradDistanceSq_triangle hu hv h0
  change (∫ z in joinContDisk r, density u (fun _ => 0) z) ≤
    2 * gradDistanceSq r u v + 2 * (∫ z in joinContDisk r, density v (fun _ => 0) z) at h
  rw [energy_eq_density, energy_eq_density] at h
  linarith

/-- Transfer a pointwise interpolation estimate to the squared gradient distance. -/
theorem gradDistanceSq_of_interpolation {u w v : JoinContField} {r A B C η err : ℝ}
    (hu : ∀ᵐ z ∂volume.restrict (joinContDisk r), ‖fderiv ℝ u z‖ ≤ A)
    (hw : ∀ᵐ z ∂volume.restrict (joinContDisk r), ‖fderiv ℝ w z‖ ≤ B)
    (hv : ∀ᵐ z ∂volume.restrict (joinContDisk r), ‖fderiv ℝ v z‖ ≤ C)
    (hpoint : ∀ᵐ z ∂volume.restrict (joinContDisk r), ∀ a : Fin 2,
      let e := EuclideanSpace.single a (1 : ℝ)
      let du := fderiv ℝ u z e
      ‖fderiv ℝ w z e - du‖ ≤ 20 * (‖fderiv ℝ v z e - du‖ + err + η * ‖du‖)) :
    gradDistanceSq r w u ≤ 1200 * (gradDistanceSq r v u +
      2 * err ^ 2 * (volume (joinContDisk r)).toReal +
      2 * η ^ 2 * joinContEnergy u (joinContDisk r)) := by
  have h0 : ∀ᵐ z ∂volume.restrict (joinContDisk r), ‖fderiv ℝ (fun _ : E2 => (0 : Amb 3)) z‖ ≤ 0 :=
    Filter.Eventually.of_forall (by simp)
  let μ := volume.restrict (joinContDisk r)
  have hconst : Integrable (fun _ : E2 => 2 * err ^ 2) μ := by
    have : IsFiniteMeasure μ := ⟨by
      change (volume.restrict (joinContDisk r)) Set.univ < ⊤
      rw [Measure.restrict_apply_univ]
      exact (isCompact_closedBall _ _).measure_lt_top⟩
    exact integrable_const _
  have hright : Integrable (fun z => 1200 * (density v u z + 2 * err ^ 2 +
      η ^ 2 * density u (fun _ => 0) z)) μ :=
    (((density_int hv hu).add hconst).add ((density_int hu h0).const_mul _)).const_mul _
  have hmono : (∫ z, density w u z ∂μ) ≤ ∫ z,
      1200 * (density v u z + 2 * err ^ 2 + η ^ 2 * density u (fun _ => 0) z) ∂μ := by
    apply integral_mono_ae (density_int hw hu) hright
    filter_upwards [hpoint] with z hz
    let U (a : Fin 2) := fderiv ℝ u z (EuclideanSpace.single a 1)
    let V (a : Fin 2) := fderiv ℝ v z (EuclideanSpace.single a 1)
    let W (a : Fin 2) := fderiv ℝ w z (EuclideanSpace.single a 1)
    have hs (a : Fin 2) :
        ‖W a - U a‖ ^ 2 ≤ 1200 * (‖V a - U a‖ ^ 2 + err ^ 2 + η ^ 2 * ‖U a‖ ^ 2) := by
      have ha := pow_le_pow_left₀ (norm_nonneg _) (hz a) 2
      change ‖W a - U a‖ ^ 2 ≤ (20 * (‖V a - U a‖ + err + η * ‖U a‖)) ^ 2 at ha
      nlinarith only [ha, sq_nonneg (‖V a - U a‖ - err),
        sq_nonneg (‖V a - U a‖ - η * ‖U a‖), sq_nonneg (err - η * ‖U a‖)]
    have hz₀ : fderiv ℝ (fun _ : E2 => (0 : Amb 3)) z = 0 := by simp
    simp only [density, sub_apply, hz₀, sub_zero, Fin.sum_univ_two]
    change ‖W 0 - U 0‖ ^ 2 + ‖W 1 - U 1‖ ^ 2 ≤
      1200 * (‖V 0 - U 0‖ ^ 2 + ‖V 1 - U 1‖ ^ 2 + 2 * err ^ 2 +
        η ^ 2 * (‖U 0‖ ^ 2 + ‖U 1‖ ^ 2))
    linarith only [hs 0, hs 1]
  have hvu : Integrable (density v u) μ := density_int hv hu
  have hu₀ : Integrable (fun z => η ^ 2 * density u (fun _ => 0) z) μ :=
    (density_int hu h0).const_mul _
  have hplus := integral_add (hvu.add hconst) hu₀
  simp only [Pi.add_apply] at hplus
  rw [integral_const_mul, hplus, integral_add hvu hconst,
    integral_const_mul, integral_const] at hmono
  dsimp only [μ] at hmono
  rw [integral_const_mul, energy_eq_density] at hmono
  change gradDistanceSq r w u ≤ 1200 * (gradDistanceSq r v u +
    2 * (volume.restrict (joinContDisk r)).real Set.univ • err ^ 2 +
    η ^ 2 * (2 * joinContEnergy u (joinContDisk r))) at hmono
  simpa only [smul_eq_mul, Measure.real, Measure.restrict_apply_univ, mul_assoc, mul_left_comm,
    mul_comm] using hmono

theorem gradDistanceSq_le_of_fderiv_sub_le {u v : JoinContField} {r A B η : ℝ}
    (hu : ∀ᵐ z ∂volume.restrict (joinContDisk r), ‖fderiv ℝ u z‖ ≤ A)
    (hv : ∀ᵐ z ∂volume.restrict (joinContDisk r), ‖fderiv ℝ v z‖ ≤ B)
    (h : ∀ᵐ z ∂volume.restrict (joinContDisk r), ‖fderiv ℝ u z - fderiv ℝ v z‖ ≤ η) :
    gradDistanceSq r u v ≤ 2 * η ^ 2 * (volume (joinContDisk r)).toReal := by
  let μ := volume.restrict (joinContDisk r)
  have : IsFiniteMeasure μ := ⟨by
    change (volume.restrict (joinContDisk r)) Set.univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact (isCompact_closedBall (0 : E2) r).measure_lt_top⟩
  have hm : (∫ z, density u v z ∂μ) ≤ ∫ _ : E2, 2 * η ^ 2 ∂μ := by
    apply integral_mono_ae (density_int hu hv) (integrable_const _)
    filter_upwards [h] with z hz
    have hd (a : Fin 2) : ‖(fderiv ℝ u z - fderiv ℝ v z) (EuclideanSpace.single a 1)‖ ≤ η :=
      ((fderiv ℝ u z - fderiv ℝ v z).le_opNorm _).trans (by simpa using hz)
    simp only [density, Fin.sum_univ_two]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) (hd 0) 2,
      pow_le_pow_left₀ (norm_nonneg _) (hd 1) 2]
  change (∫ z, density u v z ∂μ) ≤ _
  simpa only [integral_const, μ, Measure.real, Measure.restrict_apply_univ, smul_eq_mul,
    mul_comm] using hm

theorem gradDistanceSq_mono_radius {r r' A B : ℝ} (hrr' : r ≤ r')
    {u v : JoinContField}
    (hu : ∀ᵐ z ∂volume.restrict (joinContDisk r'), ‖fderiv ℝ u z‖ ≤ A)
    (hv : ∀ᵐ z ∂volume.restrict (joinContDisk r'), ‖fderiv ℝ v z‖ ≤ B) :
    gradDistanceSq r u v ≤ gradDistanceSq r' u v := by
  apply setIntegral_mono_set (density_int hu hv)
    (Filter.Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact Filter.Eventually.of_forall (Metric.closedBall_subset_closedBall hrr')

end
end SigmaModel.DelSampleJoin
