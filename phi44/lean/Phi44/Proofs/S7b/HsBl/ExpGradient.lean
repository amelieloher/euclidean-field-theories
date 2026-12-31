module

public import Phi44.Proofs.S7b.HsBl.Scalar
import Mathlib.Analysis.Calculus.MeanValue

/-! Square integrability of differentiable functions with gradients of exponential growth
under laws with all exponential moments. -/

public section

open MeasureTheory
open scoped ContDiff

namespace Phi44.Proofs.HsBl

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
private theorem gradient_expBound {F : (X → ℝ) → ℝ} (hF : HasExpGradient F) :
    ∃ K b : ℝ, 0 ≤ K ∧ 0 ≤ b ∧ ∀ z, ‖fderiv ℝ F z‖ ≤ K * Real.exp (b * ‖z‖) := by
  obtain ⟨K, a, hK⟩ := hF.growth
  refine ⟨max K 0, max a 0, le_max_right _ _, le_max_right _ _, fun z => (hK z).trans ?_⟩
  exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) (le_max_right _ _))

private theorem partial_bound {F : (X → ℝ) → ℝ} (i : X) (z : X → ℝ) :
    ‖sitePartial i F z‖ ≤ ‖fderiv ℝ F z‖ := by
  have h := (fderiv ℝ F z).le_opNorm (Pi.single i (1 : ℝ))
  rwa [Pi.norm_single, norm_one, mul_one] at h

theorem expGradient_locallyBounded {F : (X → ℝ) → ℝ} (hF : HasExpGradient F)
    (i : X) (K : Set (X → ℝ)) (hK : IsCompact K) : ∃ M : ℝ, ∀ z ∈ K, ‖sitePartial i F z‖ ≤ M := by
  obtain ⟨C, b, _, _, hCb⟩ := gradient_expBound hF
  have hc : Continuous (fun z : X → ℝ => C * Real.exp (b * ‖z‖)) := by fun_prop
  obtain ⟨M, hM⟩ := (hK.image hc).bddAbove
  exact ⟨M, fun z hz => (partial_bound i z).trans ((hCb z).trans (hM (Set.mem_image_of_mem _ hz)))⟩

omit [DecidableEq X] in
private theorem memLp_of_expBound {μ : Measure (X → ℝ)} {f : (X → ℝ) → ℝ} {C b : ℝ}
    (hexp : ∀ a : ℝ, Integrable (fun z : X → ℝ => Real.exp (a * ‖z‖)) μ)
    (hf : AEStronglyMeasurable f μ)
    (hb : ∀ z, ‖f z‖ ≤ C * Real.exp (b * ‖z‖)) : MemLp f 2 μ := by
  refine (memLp_two_iff_integrable_sq hf).mpr (((hexp (2 * b)).const_mul (C ^ 2)).mono'
    (hf.pow 2) (ae_of_all _ fun z => ?_))
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  calc
    _ = ‖f z‖ ^ 2 := (sq_abs _).symm
    _ ≤ (C * Real.exp (b * ‖z‖)) ^ 2 := by gcongr; exact hb z
    _ = _ := by
      rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add]
      congr 2
      ring

theorem expGradient_memLp {μ : Measure (X → ℝ)} {F : (X → ℝ) → ℝ}
    (hexp : ∀ a : ℝ, Integrable (fun z : X → ℝ => Real.exp (a * ‖z‖)) μ)
    (hF : HasExpGradient F) : MemLp F 2 μ ∧ ∀ i, MemLp (sitePartial i F) 2 μ := by
  obtain ⟨C, b, hC, hb, hCb⟩ := gradient_expBound hF
  refine ⟨memLp_of_expBound hexp hF.differentiable.continuous.aestronglyMeasurable
    (C := ‖F 0‖ + C) (b := b + 1) fun z => ?_,
    fun i => memLp_of_expBound hexp (partial_measurable F i).aestronglyMeasurable
      (fun z => (partial_bound i z).trans (hCb z))⟩
  have hseg : ‖F z - F 0‖ ≤ C * Real.exp (b * ‖z‖) * ‖z‖ := by
    have h := (convex_closedBall (0 : X → ℝ) ‖z‖).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (x := 0) (y := z) (C := C * Real.exp (b * ‖z‖)) (fun y _ => hF.differentiable y)
      (fun y hy => (hCb y).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left
          (by simpa only [Metric.mem_closedBall, dist_zero_right] using hy) hb)) hC))
      (Metric.mem_closedBall_self (norm_nonneg z)) (by simp [Metric.mem_closedBall, dist_zero_right])
    simpa only [sub_zero] using h
  have hnorm := norm_add_le (F z - F 0) (F 0)
  rw [sub_add_cancel] at hnorm
  have hprod : C * Real.exp (b * ‖z‖) * ‖z‖ ≤ C * Real.exp ((b + 1) * ‖z‖) := by
    rw [add_mul, one_mul, Real.exp_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (mul_nonneg hC (Real.exp_pos _).le)
  calc
    _ ≤ C * Real.exp (b * ‖z‖) * ‖z‖ + ‖F 0‖ := hnorm.trans (add_le_add hseg le_rfl)
    _ ≤ C * Real.exp ((b + 1) * ‖z‖) + ‖F 0‖ * Real.exp ((b + 1) * ‖z‖) :=
      add_le_add hprod (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp
        (mul_nonneg (by positivity) (norm_nonneg _))))
    _ = _ := by ring

end Phi44.Proofs.HsBl
