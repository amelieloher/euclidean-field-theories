module

public import Phi44Eps.Statements.P1a.ScalingLimit
import Phi44Eps.Proofs.Closed.ProofsAmplitudeExpansion
import Phi44Eps.Proofs.Closed.ProofsAverageRateLaplace
import Phi44Eps.Proofs.Closed.ProofsLimitCovariance
import Phi44Eps.Proofs.Closed.ProofsScalingLimitExists
import Phi44Eps.Proofs.Closed.ProofsScalingLimitNotGaussian
import Phi44Eps.Proofs.Closed.ProofsScalingLimitSymmetry
import Phi44Eps.Proofs.Closed.ProofsScalingPointRate
import Phi44Eps.Proofs.Main.TheoremA.Main
import Phi44Eps.Proofs.Main.TheoremD.GaussianMoments
import Phi44Eps.Proofs.S10.LocalLimit.Positive

/-!
# Theorem D: the scaling limit

`scalingLimit` proves Theorem D (`paper/phi44eps.tex`, `t.scaling`, lines 301–321) from Theorem A, of which only the conditions `CriticalObjectsWellDefined` are used, and from the results of Sections 11
and 12. What remains is the choice of the constants, and the remark that a centred Gaussian variable has fourth cumulant zero.

The order of the constants: the constants `C`, `K` of the rates and the least values of `R_*` and `c₁` come from Section 11, then every larger `R_*`, then every larger `c₁`, and `ε_*` last.
-/

public section

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Phi44Eps.Proofs

namespace TheoremD

/-- `ϖ = ε - c₁ε² > 0` for `0 < ε < 1/c₁`. -/
private theorem rateExp_pos {c₁ ε : ℝ} (hc : 0 < c₁) (h0 : 0 < ε) (h1 : ε < 1 / c₁) : 0 < rateExp c₁ ε := by
  have h2 : c₁ * ε < 1 := by rwa [lt_div_iff₀' hc] at h1
  have h3 : rateExp c₁ ε = ε * (1 - c₁ * ε) := by unfold rateExp; ring
  rw [h3]
  exact mul_pos h0 (by linarith)

/-- A bump function that is at least one on the unit cube. -/
private theorem exists_cube_bump : ∃ f : Space → ℝ, IsCc f ∧ (∀ x, 0 ≤ f x) ∧ ∀ x : Space, (∀ k, |x k| ≤ 1 / 2) → 1 ≤ f x := by
  refine ⟨fun x => max 0 (2 - ‖x‖), ⟨by fun_prop, HasCompactSupport.intro (isCompact_closedBall (0 : Space) 2) fun x hx => ?_⟩, fun x => le_max_left _ _, fun x hx => ?_⟩
  · have : 2 < ‖x‖ := by simpa using hx
    exact max_eq_left (by linarith)
  · have h : ‖x‖ ≤ 1 := by
      rw [EuclideanSpace.norm_eq, Real.sqrt_le_one]
      have h1 : ∀ k, ‖x k‖ ^ 2 ≤ 1 / 4 := fun k => by
        have := pow_le_pow_left₀ (abs_nonneg _) (hx k) 2
        rw [Real.norm_eq_abs]
        linarith
      rw [Fin.sum_univ_three]
      linarith [h1 0, h1 1, h1 2]
    exact le_max_of_le_right (by linarith)

end TheoremD

open TheoremD in
/-- **Theorem D** (`t.scaling`, line 301). -/
theorem scalingLimit : Phi44Eps.ScalingLimit.Stmt := by
  obtain ⟨RA, hRA, hA⟩ := criticalPoint
  obtain ⟨e1, he1, hE⟩ := scalingLimitExists
  obtain ⟨_, e2, he2, hC⟩ := limitCovariance
  obtain ⟨K, c3, R3, hc3, hR3, hL⟩ := averageRateLaplace
  obtain ⟨e4, he4, hS⟩ := scalingLimitSymmetry
  obtain ⟨c5, e5, hc5, he5, hN⟩ := scalingLimitNotGaussian
  obtain ⟨C, c6, R6, hc6, hR6, hP⟩ := scalingPointRate
  refine ⟨amplitudeExpansion, max RA (max R3 R6), lt_max_of_lt_left hRA, fun Rstar hR => ⟨max c3 c6, lt_max_of_lt_left hc3, fun c₁ hc₁ => ?_⟩⟩
  have hc : 0 < c₁ := lt_of_lt_of_le hc3 ((le_max_left _ _).trans hc₁)
  obtain ⟨_, _, e0, _, _, he0, hA⟩ := hA Rstar ((le_max_left _ _).trans hR)
  obtain ⟨e3, he3, hL⟩ := hL c₁ ((le_max_left _ _).trans hc₁) Rstar (((le_max_left _ _).trans (le_max_right _ _)).trans hR)
  obtain ⟨e6, he6, hP⟩ := hP c₁ ((le_max_right _ _).trans hc₁) Rstar (((le_max_right _ _).trans (le_max_right _ _)).trans hR)
  refine ⟨min (min (1 / c₁) 1) (min e0 (min e1 (min e2 (min e3 (min e4 (min e5 e6)))))), C, K, by positivity, fun ε h0 hε => ?_⟩
  simp only [lt_min_iff] at hε
  obtain ⟨⟨g1, g2⟩, g0, h1, h2, h3, h4, h5, h6⟩ := hε
  refine ⟨rateExp_pos hc h0 g1, greenKernelPositive ε h0.le g2, (hE ε h0 h1).1, fun g hg => ⟨(hA ε h0 g0 g hg).1, (hC ε h0 h2).1 g hg, (hE ε h0 h1).2.1 g hg, fun a f hf R hRg => (hL ε h0 h3 g hg a f hf R hRg).2.2,
    fun x hx => (hP ε h0 h6 g hg x hx).2⟩, hS ε h0 h4, fun hgauss => ?_, (hC ε h0 h2).2.2.2.1⟩
  obtain ⟨f, hf, hf0, hf1⟩ := exists_cube_bump
  obtain ⟨m, v, hmv⟩ := hgauss f hf
  obtain ⟨_, hmean, hcum⟩ := hN ε h0 h5 f hf hf0 hf1
  rw [hmv, integral_id_gaussianReal] at hmean
  subst hmean
  rw [hmv, gaussian_fourth_moment v] at hcum
  have := mul_pos hc5 h0
  linarith

end Phi44Eps.Proofs
