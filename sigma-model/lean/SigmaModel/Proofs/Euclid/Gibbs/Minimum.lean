module

public import SigmaModel.Proofs.Euclid.Gibbs.WeightedMatrix
public import SigmaModel.Proofs.Euclid.Inverse.Conjugation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# EuclidMinimum
P2:L2505, L3122–3125. Existence by quadratic growth, displacement by the
averaged Hessian and the finite weighted coercivity estimate.
-/

public section

open MeasureTheory Finset Matrix
open scoped Matrix

namespace SigmaModel.EuclidGibbs

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

theorem exists_unique_minimum {W : EuclidCoords ι d → ℝ} {γ : ℝ}
    (hW : EuclidPotential W γ) :
    ∃ zstar, (∀ z, W zstar ≤ W z) ∧
      (∀ z, W z ≤ W zstar → z = zstar) ∧ euclidGrad W zstar = 0 := by
  obtain ⟨C, hC⟩ := quadratic_lower hW
  let R := Real.sqrt (4 * (|W 0| + |C| + 1) / γ)
  have hγ := hW.1
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : γ / 4 * R ^ 2 = |W 0| + |C| + 1 := by
    dsimp [R]
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  obtain ⟨zstar, hz, hmin⟩ := (isCompact_closedBall (0 : EuclidCoords ι d) R).exists_isMinOn
    ⟨0, by simpa using hR⟩ hW.2.1.1.continuous.continuousOn
  have hglob (z : EuclidCoords ι d) : W zstar ≤ W z := by
    by_cases hz' : z ∈ Metric.closedBall (0 : EuclidCoords ι d) R
    · exact hmin hz'
    · have hnorm : R < ‖z‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hz'
      have hs := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hR hnorm.le 2) (show 0 ≤ γ / 4 by positivity)
      have hzero : W zstar ≤ W 0 := hmin (by simpa using hR)
      linarith [hC z, le_abs_self (W 0), le_abs_self C]
  have hloc : IsLocalMin W zstar := (show IsMinOn W Set.univ zstar from
    fun z _ => hglob z).isLocalMin Filter.univ_mem
  have hg : euclidGrad W zstar = 0 := by
    ext c
    unfold euclidGrad Bg.coordDeriv
    rw [hloc.fderiv_eq_zero]
    rfl
  refine ⟨zstar, hglob, fun z hz' => ?_, hg⟩
  have hh := strong_segment hW zstar (z - zstar)
  rw [hg] at hh
  simp only [Pi.zero_apply, mul_zero, sum_const_zero, add_zero, add_sub_cancel] at hh
  have hs := mul_le_mul_of_nonneg_left (norm_sq_le_sum_sq (z - zstar))
    (show 0 ≤ γ / 2 by positivity)
  have hsq : ‖z - zstar‖ ^ 2 = 0 := by
    nlinarith [mul_nonneg hγ.le (sq_nonneg ‖z - zstar‖)]
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))

/-- The Hessian entries are continuous along a line. -/
private theorem segment_hessian_continuous {W : EuclidCoords ι d → ℝ} {γ : ℝ}
    (hW : EuclidPotential W γ) (z v : EuclidCoords ι d) (c e : EuclidCoord ι d) :
    Continuous (fun t : ℝ => euclidHess W (z + t • v) c e) :=
  (Bg.Homotopy.jets_coordDeriv (Bg.Homotopy.jets_coordDeriv hW.2.1 c) e).1.continuous.comp
    (continuous_const.add (continuous_id.smul continuous_const))

/-- Average of the Hessian over a unit-parameter segment. -/
noncomputable def segmentHessian (W : EuclidCoords ι d → ℝ) (z v : EuclidCoords ι d) :
    Matrix (EuclidCoord ι d) (EuclidCoord ι d) ℝ :=
  Matrix.of fun c e => ∫ t in (0 : ℝ)..1, euclidHess W (z + t • v) c e

theorem segment_gradient {W : EuclidCoords ι d → ℝ} {γ : ℝ}
    (hW : EuclidPotential W γ) (z v : EuclidCoords ι d) :
    segmentHessian W z v *ᵥ v = euclidGrad W (z + v) - euclidGrad W z := by
  ext c
  have hd (t : ℝ) := hasDerivAt_segment
    ((Bg.Homotopy.jets_coordDeriv hW.2.1 c).1.differentiable (by simp)) z v t
  have hi : (∫ t in (0 : ℝ)..1, ∑ e, v e * euclidHess W (z + t • v) c e) =
      euclidGrad W (z + v) c - euclidGrad W z c := by
    simpa [euclidGrad, euclidHess] using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
        ((continuous_finsetSum _ fun e _ =>
          continuous_const.mul (segment_hessian_continuous hW z v c e)).intervalIntegrable
          0 1))
  rw [mulVec, dotProduct, Pi.sub_apply, ← hi, intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl
    intro e _
    simp only [segmentHessian, of_apply, intervalIntegral.integral_const_mul, mul_comm]
  · intro e _
    exact (continuous_const.mul (segment_hessian_continuous hW z v c e)).intervalIntegrable 0 1

theorem segment_conjugation (hconj : EuclidConjugation.Stmt) [PseudoMetricSpace ι]
    {W : EuclidCoords ι d → ℝ} {γ a M : ℝ} {B : ι → ι → ℝ}
    (hW : EuclidPotential W γ) (hB : EuclidRange W B a M)
    (w : ι → ℝ) (hw : ∀ x y, |w x - w y| ≤ euclidRate γ a M * dist x y)
    (z v u : EuclidCoords ι d) :
    γ / 2 * (∑ c, u c ^ 2) ≤
      ∑ c, ∑ e, Real.exp (w c.1 - w e.1) * u c * segmentHessian W z v c e * u e := by
  let F (c e : EuclidCoord ι d) (t : ℝ) :=
    Real.exp (w c.1 - w e.1) * u c * euclidHess W (z + t • v) c e * u e
  have hF c e : Continuous (F c e) :=
    (continuous_const.mul (segment_hessian_continuous hW z v c e)).mul continuous_const
  have h := intervalIntegral.integral_mono_on (μ := volume)
    (show (0 : ℝ) ≤ 1 by norm_num)
    (f := fun _ => γ / 2 * (∑ c, u c ^ 2))
    (by exact continuous_const.intervalIntegrable _ _)
    ((continuous_finsetSum _ fun c _ => continuous_finsetSum _ fun e _ =>
      hF c e).intervalIntegrable _ _)
    (fun t _ => hconj d γ a M W B hW hB w hw (z + t • v) u)
  rw [intervalIntegral.integral_const, sub_zero, one_smul,
    intervalIntegral.integral_finsetSum] at h
  · refine h.trans_eq ?_
    apply sum_congr rfl
    intro c _
    rw [intervalIntegral.integral_finsetSum]
    · apply sum_congr rfl
      intro e _
      simp only [F, intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
        segmentHessian, of_apply]
    · intro e _
      exact (hF c e).intervalIntegrable _ _
  · intro c _
    exact (continuous_finsetSum _ fun e _ => hF c e).intervalIntegrable _ _

theorem minimum_displacement (hconj : EuclidConjugation.Stmt) [PseudoMetricSpace ι]
    {W : EuclidCoords ι d → ℝ} {γ a M : ℝ} {B : ι → ι → ℝ}
    (hW : EuclidPotential W γ) (hB : EuclidRange W B a M)
    (zstar : EuclidCoords ι d) (hg : euclidGrad W zstar = 0)
    (z : EuclidCoords ι d) (x : ι) :
    ‖euclidSite (zstar - z) x‖ ≤
      ∑ y, euclidKernel γ a M x y * ‖euclidSite (euclidGrad W z) y‖ := by
  let v := z - zstar
  let A := segmentHessian W zstar v
  let r := euclidRate γ a M
  have hr : 0 ≤ r := le_min hB.1.le (Real.sqrt_nonneg _)
  have hm : 0 < γ / 2 := by linarith [hW.1]
  have hA u : γ / 2 * (∑ c, u c ^ 2) ≤ ∑ c, u c * (A *ᵥ u) c := by
    have h := segment_conjugation hconj hW hB (fun _ => 0)
      (fun x y => by simpa using mul_nonneg hr (dist_nonneg : 0 ≤ dist x y)) zstar v u
    simpa only [sub_self, Real.exp_zero, one_mul, mulVec, dotProduct, mul_sum, mul_assoc,
      A] using h
  have hAw y u := segment_conjugation hconj hW hB (fun c => r * dist c y)
    (fun i j => by
      rw [← mul_sub, abs_mul, abs_of_nonneg hr]
      exact mul_le_mul_of_nonneg_left (abs_dist_sub_le i j y) hr) zstar v u
  have hu : A *ᵥ v = euclidGrad W z := by
    change segmentHessian W zstar v *ᵥ v = euclidGrad W z
    rw [segment_gradient hW, hg]
    simp [v]
  have h := matrix_displacement A hm hA hAw v (euclidGrad W z) hu x
  have he : euclidSite (zstar - z) x = -euclidSite v x := by
    ext k
    simp [euclidSite, v]
  rw [he, norm_neg]
  simpa only [euclidKernel, r, inv_div] using h

end SigmaModel.EuclidGibbs

namespace SigmaModel

theorem EuclidMinimum.proof : EuclidMinimum.Stmt := by
  intro ι _ _ _ d γ a M W B hW hB
  obtain ⟨zstar, hmin, huniq, hgrad⟩ := EuclidGibbs.exists_unique_minimum hW
  exact ⟨zstar, hmin, huniq, hgrad,
    EuclidGibbs.minimum_displacement EuclidConjugation.proof hW hB zstar hgrad⟩

end SigmaModel

