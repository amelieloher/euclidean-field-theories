module

public import SigmaModel.Proofs.Grad.VelocityExpansion.MomentCalculus
public import SigmaModel.Defs.Grad.Metric

/-!
# Covariance traces for GradVelocityExpansion
P2:L3361,L3371,L3376–3379. Trace the covariance in the ambient Euclidean space.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.GradVelocityExpansion

open Bg Grad

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}

theorem covariance_trace {Z : Ω → Amb n} (hZ : MemLp Z 2 μ)
    {e : Amb n} (he : ‖e‖ = 1) {c E : ℝ}
    (h : ∀ u : Amb n, ‖u‖ ≤ 1 →
      |(∫ z, inner ℝ u (Z z)^2 ∂μ) - c * inner ℝ u (spinProj e u)| ≤ E) :
    |(∫ z, ‖Z z‖^2 ∂μ) - c * ((n : ℝ)-1)| ≤ n * E := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hp (i : Fin n) : inner ℝ (b i) (spinProj e (b i)) =
      1-inner ℝ (b i) e ^ 2 := by
    rw [spinProj, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      b.orthonormal.norm_eq_one, real_inner_comm e (b i)]
    ring
  have hi : (∫ z, ‖Z z‖^2 ∂μ) = ∑ i, ∫ z, inner ℝ (b i) (Z z)^2 ∂μ := by
    have hfun : (fun z => ‖Z z‖^2) = fun z => ∑ i, inner ℝ (b i) (Z z)^2 :=
      funext fun z => (b.sum_sq_inner_right (Z z)).symm
    rw [hfun]
    refine integral_finsetSum _ fun i _ => ?_
    have hm : MemLp (fun z => inner ℝ (b i) (Z z)) 2 μ := hZ.const_inner (b i)
    exact (hm.integrable_mul hm).congr (ae_of_all _ fun z => (pow_two _).symm)
  have ht : (∑ i, inner ℝ (b i) (spinProj e (b i))) = (n : ℝ)-1 := by
    simp_rw [hp, Finset.sum_sub_distrib, b.sum_sq_inner_right, he]
    simp
  rw [hi, ← ht, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
    h (b i) (b.orthonormal.norm_eq_one i).le

theorem generator_norm_sq {e u z : Amb n} (he : ‖e‖ = 1) (hu : inner ℝ e u = 0) :
    ‖spinGenerator e u z‖^2 =
      ‖u‖^2 * inner ℝ e z ^ 2 + inner ℝ u z ^ 2 := by
  simp only [spinGenerator, sub_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    norm_sub_sq_real, norm_smul, real_inner_smul_left, real_inner_smul_right,
    he, mul_one, Real.norm_eq_abs, mul_pow, sq_abs]
  have hu' : inner ℝ u e = 0 := (real_inner_comm e u).trans hu
  rw [hu']
  ring

theorem norm_area_error {a b s t : Amb n} :
    |area a s - area b t| ≤
      2 * (‖a‖+‖b‖) * ‖a-b‖ * ‖s‖^2 +
        2 * ‖b‖^2 * (‖s‖+‖t‖) * ‖s-t‖ := by
  have hpart (u v x : Amb n) : |area u x - area v x| ≤
      2 * (‖u‖+‖v‖) * ‖u-v‖ * ‖x‖^2 := by
    have h1 : |‖u‖^2-‖v‖^2| ≤ (‖u‖+‖v‖)*‖u-v‖ := by
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖u‖+‖v‖)]
      exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le u v) (by positivity)
    have h2 : |inner ℝ u x - inner ℝ v x| ≤ ‖u-v‖*‖x‖ := by
      rw [← inner_sub_left]
      exact abs_real_inner_le_norm _ _
    have h3 : |inner ℝ u x + inner ℝ v x| ≤ (‖u‖+‖v‖)*‖x‖ := by
      exact (abs_add_le ..).trans ((add_le_add (abs_real_inner_le_norm _ _)
        (abs_real_inner_le_norm _ _)).trans_eq (by ring))
    have h4 : |inner ℝ u x ^ 2-inner ℝ v x ^ 2| ≤ (‖u‖+‖v‖)*‖u-v‖*‖x‖^2 := by
      rw [sq_sub_sq, abs_mul]
      calc
        _ ≤ ((‖u‖+‖v‖)*‖x‖) * (‖u-v‖*‖x‖) :=
          mul_le_mul h3 h2 (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have hid : area u x - area v x =
        (‖u‖^2-‖v‖^2)*‖x‖^2 - (inner ℝ u x ^ 2-inner ℝ v x ^ 2) := by
      unfold area
      ring
    rw [hid]
    refine (abs_sub ..).trans ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖x‖)]
    linarith only [h4, mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖x‖)]
  have hs (x y : Amb n) : area x y = area y x := by
    unfold area
    rw [real_inner_comm, mul_comm]
  have h := hpart s t b
  rw [hs s b, hs t b] at h
  calc
    _ ≤ |area a s - area b s| + |area b s - area b t| := abs_sub_le _ _ _
    _ ≤ _ := (add_le_add (hpart a b s) h).trans_eq (by ring)

end SigmaModel.GradVelocityExpansion
