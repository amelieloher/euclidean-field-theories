module

public import SigmaModel.Proofs.Drift.OneStep.StripLimit
public import SigmaModel.Proofs.Drift.OneStep.DerivativeLimit
public import SigmaModel.Proofs.Drift.OneStep.PlaneLimit
import SigmaModel.Proofs.Drift.MapFolding.SummableSchur
import SigmaModel.Proofs.Drift.MapContraction.FoldLimit
import SigmaModel.Proofs.Obs.Fold.SquareAverage

/-!
# Passage of the Schur line jets to the plane

L2348, L2387 and L2406. Finite scalar line derivatives are uniformly
bounded through order three. At each point of the line the finite
Schur matrix is the exact fold of its plane kernel.
-/

public section

open Filter Set
open scoped Topology Matrix

namespace SigmaModel.DriftMapOneStepBounds

open DriftWard

/-- A scalar convolution on the plane and its exact finite Schur folds. -/
theorem scalar_line_entry_jets {r c B : ℝ}
    (hc : 0 < c) (hB : 0 ≤ B)
    (S : ℝ → Lattice → ℝ)
    (S₀ : (s : ℕ) → ℝ → Site (s + 3) (s + 3) → Site (s + 3) (s + 3) → ℝ)
    (hFold : ∀ t ∈ Ioo (-r) (1+r),
      Summable (fun x => |S t x|) ∧ ∀ s,
      S₀ s t = foldKernel (squarePeriods s).lift (squarePeriods s).proj (convKer (S t)))
    (hSmooth : ∀ s t, t ∈ Ioo (-r) (1+r) → ∀ x y,
      ContDiffAt ℝ 3 (fun v => S₀ s v x y) t)
    (hDer : ∀ s t, t ∈ Ioo (-r) (1+r) → ∀ j : ℕ, 0 < j → j ≤ 3 → ∀ x y,
      |iteratedDeriv j (fun v => S₀ s v x y) t| ≤
        B * Real.exp (-c * (squarePeriods s).dist x y)) :
    ∀ t ∈ Ioo (-r) (1+r), ∀ x y : Lattice,
      let f (v : ℝ) := S v (y - x)
      DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ (deriv f) t ∧
      ∀ j : ℕ, j ≤ 2 →
        Tendsto (fun s => iteratedDeriv j
          (fun v => S₀ s v ((squarePeriods s).proj x) ((squarePeriods s).proj y)) t)
          atTop (𝓝 (iteratedDeriv j f t)) ∧
        (0 < j → |iteratedDeriv j f t| ≤ B * Real.exp (-c * euclNorm (y-x))) := by
  intro t ht x y f
  let F (s : ℕ) (t : ℝ) :=
    S₀ s t ((squarePeriods s).proj x) ((squarePeriods s).proj y)
  have hLim (u : ℝ) (hu : u ∈ Ioo (-r) (1+r)) :
      Tendsto (fun s => F s u) atTop (𝓝 (f u)) := by
    have h := DriftMapContraction.tendsto_square_foldKernel (S u) (hFold u hu).1 x y
    refine h.congr fun s => ?_
    change _ = S₀ s u ((squarePeriods s).proj x) ((squarePeriods s).proj y)
    rw [(hFold u hu).2 s]
  have hbound (j : ℕ) (hj : 0 < j) (hj' : j ≤ 3) (s u) (hu : u ∈ Ioo (-r) (1+r)) :
      |iteratedDeriv j (F s) u| ≤ B := by
    refine (hDer s u hu j hj hj' _ _).trans ?_
    exact mul_le_of_le_one_right hB (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le)
        (DriftHighPrediction.dist_nonneg _ _ _)))
  obtain ⟨hd, hd', h₁, h₂⟩ := twice_differentiable_limit hB hB hLim
    (fun s u hu => hSmooth s u hu _ _) (hbound 2 (by decide) (by decide))
    (hbound 3 (by decide) (by decide)) ht
  refine ⟨hd, hd', fun j hj => ?_⟩
  have hJ : Tendsto (fun s => iteratedDeriv j (F s) t) atTop (𝓝 (iteratedDeriv j f t)) := by
    interval_cases j
    · exact hLim t ht
    · simpa only [iteratedDeriv_one] using h₁
    · exact h₂
  refine ⟨hJ, fun hj₀ => le_of_tendsto hJ.abs ?_⟩
  filter_upwards [square_dist_eventually_eq x y] with s hs
  have h := hDer s t ht j hj₀ (hj.trans (by decide)) ((squarePeriods s).proj x)
    ((squarePeriods s).proj y)
  rw [hs] at h
  exact h

end SigmaModel.DriftMapOneStepBounds
