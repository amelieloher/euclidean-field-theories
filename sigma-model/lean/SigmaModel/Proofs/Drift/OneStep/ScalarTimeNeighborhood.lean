module

public import SigmaModel.Proofs.Drift.OneStep.ScalarDirection
public import SigmaModel.Proofs.Drift.OneStep.MatchedJetLimit
public import SigmaModel.Proofs.Drift.OneStep.NormalizedScalar
import SigmaModel.Proofs.Drift.Schur.Input

/-!
# The scalar precision along the formal time path

L2375–L2408. The quadratic time perturbation remains in
the form neighborhood locally, preserving its affine coefficient.
The required radius can depend on the localized jet.
-/

public section

open Filter
open scoped ENNReal Topology

namespace SigmaModel.DriftMapOneStepBounds

open FreeStep

theorem scalar_polynomial_neighborhood {F : FormClass} {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε)
    {k v w : Lattice → ℝ} (hk : IsDriftScalar F h 0 k)
    (hv : Summable (fun x => |v x| * Real.exp (h * latticeSize x)))
    (hw : Summable (fun x => |w x| * Real.exp (h * latticeSize x)))
    (hzv : ∑' x, v x = 0) (hzw : ∑' x, w x = 0)
    (hSv : ∀ x, v (quarterTurn x) = v x ∧ v (swapAxes x) = v x)
    (hSw : ∀ x, w (quarterTurn x) = w x ∧ w (swapAxes x) = w x)
    (hav : driftAffine v = 0) (haw : driftAffine w = 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), IsDriftScalar F h ε (k + t • v + t^2 • w) := by
  have hev := even_of_turn fun x => (hSv x).1
  have hew := even_of_turn fun x => (hSw x).1
  let N := (driftStripNorm v h).toReal
  let N' := (driftStripNorm w h).toReal
  have hN : driftStripNorm v h = ENNReal.ofReal N :=
    (ENNReal.ofReal_toReal (DriftSchur.stripNorm_finite hh hv hev)).symm
  have hN' : driftStripNorm w h = ENNReal.ofReal N' :=
    (ENNReal.ofReal_toReal (DriftSchur.stripNorm_finite hh hw hew)).symm
  let r := min 1 (ε / (N+N'+1))
  have hr : 0 < r := lt_min zero_lt_one (div_pos hε (by dsimp [N,N']; positivity))
  have hn : ∀ᶠ t : ℝ in 𝓝 0, |t| < r := by
    have h := Metric.ball_mem_nhds (0 : ℝ) hr
    filter_upwards [h] with t ht
    simpa [Metric.mem_ball, Real.dist_eq] using ht
  filter_upwards [hn] with t ht
  let D := t • v + t^2 • w
  have hv' := scalar_weighted_smul hv t
  have hw' := scalar_weighted_smul hw (t^2)
  have hDv : Summable (fun x => |D x| * Real.exp (h * latticeSize x)) :=
    scalar_weighted_add hv' hw'
  have hPlain (q : Lattice → ℝ)
      (hq : Summable (fun x => |q x| * Real.exp (h * latticeSize x))) : Summable q := by
    refine hq.of_norm_bounded fun x => ?_
    rw [Real.norm_eq_abs]
    exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp
      (mul_nonneg hh.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
  have hzD : ∑' x, D x = 0 := by
    change ∑' x, ((t • v) x + (t^2 • w) x) = 0
    rw [(hPlain _ hv').tsum_add (hPlain _ hw')]
    simp only [Pi.smul_apply, smul_eq_mul, tsum_mul_left, hzv, hzw, mul_zero, add_zero]
  have hDsym (x : Lattice) : D (quarterTurn x) = D x ∧ D (swapAxes x) = D x := by
    simp only [D, Pi.add_apply, Pi.smul_apply, (hSv x).1, (hSv x).2, (hSw x).1, (hSw x).2,
      and_self]
  have hDa : driftAffine D = 0 := by
    change driftAffine (t • v + t^2 • w) = 0
    rw [affine_add (scalar_affine_moment hh hv' (fun x => congrArg (t * ·) (hev x)))
      (scalar_affine_moment hh hw' (fun x => congrArg (t^2 * ·) (hew x))),
      affine_smul, affine_smul, hav, haw, mul_zero, mul_zero, add_zero]
  have hDnorm : driftStripNorm D h ≤ ENNReal.ofReal ε := by
    refine (stripNorm_add_le hh hv' hw' (fun x => congrArg (t * ·) (hev x))
      (fun x => congrArg (t^2 * ·) (hew x))).trans ?_
    refine (add_le_add (stripNorm_smul_le v t) (stripNorm_smul_le w (t^2))).trans ?_
    rw [hN, hN', ← ENNReal.ofReal_mul (abs_nonneg t), ← ENNReal.ofReal_mul (abs_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (by positivity), abs_of_nonneg (sq_nonneg t)]
    apply ENNReal.ofReal_le_ofReal
    have ht₁ := ht.le.trans (min_le_left _ _)
    have ht₂ := (le_div_iff₀ (show 0 < N+N'+1 by dsimp [N,N']; positivity)).mp
      (ht.le.trans (min_le_right _ _))
    have hp : t^2 ≤ |t| := by nlinarith [sq_abs t, abs_nonneg t]
    nlinarith [mul_le_mul_of_nonneg_right hp (show 0 ≤ N' by positivity), abs_nonneg t]
  have h := (scalar_perturb hh hk hDv hzD hDsym hDa hDnorm).1
  rw [show k + t • v + t^2 • w = k + D by dsimp [D]; abel]
  exact h

/-- The scalar kernel of an evaluated localized series is the row polynomial. -/
theorem eval_scalar_row {d : ℕ} {h : ℝ} {T : DriftSeries d Lattice}
    (hT : IsDriftJetLocal h T) (t : ℝ) :
    (T.eval t).K = convKer (T.K 0 0 + t • T.K 1 0 + t^2 • T.K 2 0) := by
  have hK (j : Fin 3) (x y : Lattice) : T.K j x y = T.K j 0 (y-x) :=
    congrFun (congrFun (scalar_row_conv hT j) x) y
  funext x y
  change ∑ j : Fin 3, t^j.val * T.K j x y = _
  have he : (∑ j : Fin 3, t^j.val * T.K j x y) = ∑ j : Fin 3, t^j.val * T.K j 0 (y-x) :=
    Finset.sum_congr rfl fun j _ => congrArg (t^j.val * ·) (hK j x y)
  rw [he]
  simp [Fin.sum_univ_three, convKer]

end SigmaModel.DriftMapOneStepBounds
