module

public import SigmaModel.Proofs.Spin.Source.Leading
public import SigmaModel.Proofs.Spin.Contraction.HarmonicBounds

/-!
# Bounds for the first two normalized harmonic differentials
L3481–L3482 and L3497–L3498. Compactness of the sphere makes the
linear and bilinear comparison uniform in the pole.
-/

public section

namespace SigmaModel.SpinSource

open Bg SpinContraction

/-- The first derivative and Hessian are bounded uniformly over the pole sphere. -/
theorem harmonic_leading_bounds (n l : ℕ) (hn : 2 ≤ n) (hl : 1 ≤ l) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ e : Sph n,
      ‖fderiv ℝ (harmonic l) (e : Amb n)‖ ≤ K ∧
      ‖(1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (harmonic l)) (e : Amb n)‖ ≤ K := by
  obtain ⟨C, hC, _, HC⟩ := harmonic_bounds n l hn
  have hcont : ContinuousOn (fderiv ℝ (fderiv ℝ (harmonic l : Amb n → Tensor n l)))
      (Metric.sphere 0 1) := by
    intro v hv
    let e : Sph n := ⟨v, hv⟩
    have hs := harmonic_smooth_at_pole hn hl e
    exact ((hs.fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv
      (by norm_num)).continuousWithinAt
  have hnorm : ContinuousOn (fun v : Amb n =>
      ‖fderiv ℝ (fderiv ℝ (harmonic l)) v‖) (Metric.sphere 0 1) :=
    ContinuousOn.norm (f := fun v : Amb n => fderiv ℝ (fderiv ℝ (harmonic l)) v) hcont
  obtain ⟨B, HB⟩ := (isCompact_sphere (0 : Amb n) 1).bddAbove_image hnorm
  refine ⟨max 1 (max C B), le_max_left _ _, fun e => ⟨?_, ?_⟩⟩
  · exact (HC e).trans ((le_max_left _ _).trans (le_max_right _ _))
  · refine (ContinuousLinearMap.opNorm_smul_le (1 / 2 : ℝ) _).trans ?_
    rw [Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans
      ((HB ⟨e, e.property, rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _)))

end SigmaModel.SpinSource
