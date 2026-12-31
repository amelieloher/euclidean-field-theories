module

public import KPZ.Proofs.Weak.TwoPoints.FixedCutoff.KernelSplit
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Sec05.Free.Heat
import KPZ.Proofs.Sec08.Resolvent.Mollifier
import KPZ.Proofs.Foundations.Flow.Killing.FreeDensity

/-!
# Paper 1, Remark 6.7, step 1: `a_{d,l} = c(y - z) - 2 c₁(y) - 2 c₁(z) + 3 c₂`

The `w`-integral of `(e.ex.a)` splits into the four kernels `k_s`, the constant mode is
subtracted (`1 - 2 - 2 + 3 = 0`), and the shift `σ = r + 1` gives the covariances.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Weak.TwoPoints.FixedCutoff

variable {η : Mollifier} {d : ℝ} {l : ℝ≥0∞}

theorem integrable_rho (hd : 0 < d) : Integrable (rescale d η.autocorr) := by
  have hcomp : HasCompactSupport (rescale d η.autocorr) := by
    refine HasCompactSupport.intro' (isCompact_closedBall 0 (d / 4)) Metric.isClosed_closedBall ?_
    intro x hx
    apply resolvent_rescale_autocorr_vanishes η hd
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx
  exact (resolvent_continuous_rescale_autocorr η d).integrable_of_hasCompactSupport hcomp

theorem periodizedHeat_bounded (hl : 1 ≤ l) (hlt : l < ⊤) {s : ℝ} (hs : 0 < s) :
    ∃ B : ℝ, ∀ x, |periodize l (heatKernel s) x| ≤ B := by
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  have hc : Continuous (periodize l (heatKernel s)) :=
    (freeHeat_periodized_spatial (ENNReal.toReal_pos hl0.ne' hlt.ne).ne' hs).1.continuous
  exact Foundations.Tools.bounded_of_periodic hl0 hlt (h := ⟨_, hc⟩)
    (fun _ hb y => WeightAux.periodize_add_lattice l _ y hb)

theorem integrable_kt_integrand (hd : 0 < d) (hl : 1 ≤ l) (hlt : l < ⊤) {s : ℝ} (hs : 0 < s)
    (X : Plane) : Integrable fun w => rescale d η.autocorr w * periodize l (heatKernel s) (X - w) := by
  obtain ⟨B, hB⟩ := periodizedHeat_bounded hl hlt hs
  have hm : Measurable fun w => periodize l (heatKernel s) (X - w) :=
    ((Foundations.Killing.measurable_periodized_heat l).comp
      (measurable_const.prodMk measurable_id)).comp (measurable_const.sub measurable_id)
  refine ((integrable_rho (η := η) hd).mul_const B).mono'
    ((measurable_rho η d).mul hm).aestronglyMeasurable (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (resolvent_rescale_autocorr_nonneg η w)]
  exact mul_le_mul_of_nonneg_left (hB _) (resolvent_rescale_autocorr_nonneg η w)

/-- The `w`-integral of `(e.ex.a)` for `σ > 1`. -/
theorem kernel_inner (hd : 0 < d) (hl : 1 ≤ l) (hlt : l < ⊤) {σ : ℝ} (hσ : 1 < σ)
    (y z : Plane) :
    ∫ w, rescale d η.autocorr w *
        (periodize l (heatKernel (2 * (σ - 1))) (y - z - w) -
          2 * periodize l (heatKernel (2 * σ - 1)) (y - w) -
          2 * periodize l (heatKernel (2 * σ - 1)) (z - w) +
          3 * periodize l (heatKernel (2 * σ)) (-w)) =
      (kt η d l (2 * (σ - 1)) (y - z) - zeroMode l) -
        2 * (kt η d l (2 * σ - 1) y - zeroMode l) -
        2 * (kt η d l (2 * σ - 1) z - zeroMode l) +
        3 * (kt η d l (2 * σ) 0 - zeroMode l) := by
  have h1 : 0 < 2 * (σ - 1) := by linarith
  have h2 : 0 < 2 * σ - 1 := by linarith
  have h3 : 0 < 2 * σ := by linarith
  have iA := integrable_kt_integrand (η := η) hd hl hlt h1 (y - z)
  have iB := (integrable_kt_integrand (η := η) hd hl hlt h2 y).const_mul 2
  have iC := (integrable_kt_integrand (η := η) hd hl hlt h2 z).const_mul 2
  have iD := (integrable_kt_integrand (η := η) hd hl hlt h3 0).const_mul 3
  have he : (fun w => rescale d η.autocorr w *
        (periodize l (heatKernel (2 * (σ - 1))) (y - z - w) -
          2 * periodize l (heatKernel (2 * σ - 1)) (y - w) -
          2 * periodize l (heatKernel (2 * σ - 1)) (z - w) +
          3 * periodize l (heatKernel (2 * σ)) (-w))) =
      fun w => rescale d η.autocorr w * periodize l (heatKernel (2 * (σ - 1))) (y - z - w) -
        2 * (rescale d η.autocorr w * periodize l (heatKernel (2 * σ - 1)) (y - w)) -
        2 * (rescale d η.autocorr w * periodize l (heatKernel (2 * σ - 1)) (z - w)) +
        3 * (rescale d η.autocorr w * periodize l (heatKernel (2 * σ)) (0 - w)) := by
    funext w; rw [zero_sub]; ring
  have iAB : Integrable fun w =>
      rescale d η.autocorr w * periodize l (heatKernel (2 * (σ - 1))) (y - z - w) -
        2 * (rescale d η.autocorr w * periodize l (heatKernel (2 * σ - 1)) (y - w)) := iA.sub iB
  have iABC : Integrable fun w =>
      rescale d η.autocorr w * periodize l (heatKernel (2 * (σ - 1))) (y - z - w) -
        2 * (rescale d η.autocorr w * periodize l (heatKernel (2 * σ - 1)) (y - w)) -
        2 * (rescale d η.autocorr w * periodize l (heatKernel (2 * σ - 1)) (z - w)) := iAB.sub iC
  rw [he, integral_add iABC iD, integral_sub iAB iC, integral_sub iA iB,
    integral_const_mul, integral_const_mul, integral_const_mul]
  unfold kt
  ring

/-- `∫_{σ > 1} g(σ) dσ = ∫_{r > 0} g(r + 1) dr`. -/
theorem integral_Ioi_one_shift (g : ℝ → ℝ) :
    ∫ σ in Ioi (1 : ℝ), g σ = ∫ r in Ioi (0 : ℝ), g (r + 1) := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self _ (1 : ℝ)]
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  dsimp only
  by_cases hr : 0 < r
  · rw [Set.indicator_of_mem (show r + 1 ∈ Ioi (1 : ℝ) by simp [hr]),
      Set.indicator_of_mem (show r ∈ Ioi (0 : ℝ) from hr)]
  · rw [Set.indicator_of_notMem (show r + 1 ∉ Ioi (1 : ℝ) by simpa using hr),
      Set.indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hr)]

/-- **The kernel `a_{d,l}` from the covariances.** -/
theorem twoPointsTorusKernel_eq (hd : 0 < d) (hd1 : d ≤ 1) (hl : 1 ≤ l) (hlt : l < ⊤)
    (y z : Plane) :
    twoPointsTorusKernel η d l y z =
      covL η d l (y - z) - 2 * cov1 η d l y - 2 * cov1 η d l z + 3 * cov2 η d l := by
  unfold twoPointsTorusKernel
  rw [setIntegral_congr_fun measurableSet_Ioi fun σ (hσ : 1 < σ) => kernel_inner hd hl hlt hσ y z,
    integral_Ioi_one_shift]
  have iA := integrableOn_kt_shift (η := η) hd hd1 hl hlt le_rfl (y - z)
  have iB := (integrableOn_kt_shift (η := η) hd hd1 hl hlt zero_le_one y).const_mul 2
  have iC := (integrableOn_kt_shift (η := η) hd hd1 hl hlt zero_le_one z).const_mul 2
  have iD := (integrableOn_kt_shift (η := η) hd hd1 hl hlt zero_le_two 0).const_mul 3
  simp only [add_zero] at iA
  have he : ∀ r : ℝ, (kt η d l (2 * (r + 1 - 1)) (y - z) - zeroMode l) -
        2 * (kt η d l (2 * (r + 1) - 1) y - zeroMode l) -
        2 * (kt η d l (2 * (r + 1) - 1) z - zeroMode l) +
        3 * (kt η d l (2 * (r + 1)) 0 - zeroMode l) =
      (kt η d l (2 * r) (y - z) - zeroMode l) - 2 * (kt η d l (2 * r + 1) y - zeroMode l) -
        2 * (kt η d l (2 * r + 1) z - zeroMode l) + 3 * (kt η d l (2 * r + 2) 0 - zeroMode l) :=
    fun r => by
      rw [show 2 * (r + 1 - 1) = 2 * r by ring, show 2 * (r + 1) - 1 = 2 * r + 1 by ring,
        show 2 * (r + 1) = 2 * r + 2 by ring]
  simp_rw [he]
  have iAB : IntegrableOn (fun r => (kt η d l (2 * r) (y - z) - zeroMode l) -
      2 * (kt η d l (2 * r + 1) y - zeroMode l)) (Ioi 0) := iA.sub iB
  have iABC : IntegrableOn (fun r => (kt η d l (2 * r) (y - z) - zeroMode l) -
      2 * (kt η d l (2 * r + 1) y - zeroMode l) - 2 * (kt η d l (2 * r + 1) z - zeroMode l))
      (Ioi 0) := iAB.sub iC
  rw [integral_add iABC iD, integral_sub iAB iC, integral_sub iA iB,
    integral_const_mul, integral_const_mul, integral_const_mul, covL, cov1, cov1, cov2]

end KPZ.Weak.TwoPoints.FixedCutoff
