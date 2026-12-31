module

public import SigmaModel.Proofs.Drift.OneStep.ScalarPath
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import SigmaModel.Proofs.Drift.Schur.Input

/-!
# Scaling scalar directions into the form neighborhood

L2310–2315 and L2412. An arbitrarily large scalar direction
has a short affine line in the neighborhood, preserving its
zero affine moment. Derivatives scale back to the original
direction with the appropriate power.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapOneStepBounds

open FreeStep

theorem scalar_direction_radius {F : FormClass} {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε)
    {k v : Lattice → ℝ} (hk : IsDriftScalar F h 0 k)
    (hv : Summable (fun x => |v x| * Real.exp (h * latticeSize x)))
    (hz : ∑' x, v x = 0)
    (hSym : ∀ x, v (quarterTurn x) = v x ∧ v (swapAxes x) = v x)
    (haff : driftAffine v = 0) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ t, |t| ≤ τ →
      IsDriftScalar F h ε (k + t • v) ∧ driftAffine (k + t • v) = driftAffine k := by
  have hEven := even_of_turn fun x => (hSym x).1
  let N := (driftStripNorm v h).toReal
  have hN : driftStripNorm v h = ENNReal.ofReal N :=
    (ENNReal.ofReal_toReal (DriftSchur.stripNorm_finite hh hv hEven)).symm
  let τ := ε / (N + 1)
  have hτ : 0 < τ := div_pos hε (by dsimp [N]; positivity)
  refine ⟨τ, hτ, fun t ht => ?_⟩
  have hV : Summable (fun x => |(t • v) x| * Real.exp (h * latticeSize x)) :=
    scalar_weighted_smul hv _
  have hAffine : driftAffine (t • v) = 0 := by rw [affine_smul, haff, mul_zero]
  have hBound : driftStripNorm (t • v) h ≤ ENNReal.ofReal ε := by
    refine (stripNorm_smul_le v t).trans ?_
    rw [hN, ← ENNReal.ofReal_mul (abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have ht' := (le_div_iff₀ (show 0 < N + 1 by dsimp [N]; positivity)).mp ht
    nlinarith [abs_nonneg t, ENNReal.toReal_nonneg (a := driftStripNorm v h)]
  have hzero : ∑' x, (t • v) x = 0 := by simp [Pi.smul_apply, smul_eq_mul, tsum_mul_left, hz]
  exact scalar_perturb hh hk hV hzero
    (fun x => ⟨congrArg (t * ·) (hSym x).1, congrArg (t * ·) (hSym x).2⟩) hAffine hBound

theorem deriv_rescale_zero (f : ℝ → ℝ) (τ : ℝ) :
    deriv (fun t => f (τ * t)) 0 = τ * deriv f 0 := by
  simpa only [mul_zero, smul_eq_mul] using deriv_comp_mul_left (f := f) (c := τ) (x := 0)

theorem second_deriv_rescale_zero (f : ℝ → ℝ) (τ : ℝ) :
    iteratedDeriv 2 (fun t => f (τ * t)) 0 = τ ^ 2 * iteratedDeriv 2 f 0 := by
  have he : deriv (fun t => f (τ * t)) = fun t => τ * deriv f (τ * t) := by
    funext t
    simpa only [smul_eq_mul] using (deriv_comp_mul_left (f := f) (c := τ) (x := t))
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one, he,
    deriv_const_mul_field, deriv_rescale_zero]
  ring

end SigmaModel.DriftMapOneStepBounds
