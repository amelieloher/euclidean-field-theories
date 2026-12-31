module

public import SigmaModel.Proofs.Drift.OneStep.InputAlgebra
public import SigmaModel.Proofs.Drift.OneStep.NormalizedScalar

/-!
# Scalar directions in affine coordinates

L2310–2315 and L2418. A finite linear combination of
localized scalar directions of zero mass and zero affine
coefficient preserves both constraints.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapOneStepBounds

open FreeStep

theorem scalar_sum_mass_zero {J : Type} (S : Finset J) {h : ℝ} (hh : 0 < h)
    (k : J → Lattice → ℝ)
    (hk : ∀ j ∈ S, Summable (fun x => |k j x| * Real.exp (h * latticeSize x)))
    (hz : ∀ j ∈ S, ∑' x, k j x = 0) :
    ∑' x, (∑ j ∈ S, k j) x = 0 := by
  classical
  have hs (j : J) (hj : j ∈ S) : Summable (k j) := by
    refine (hk j hj).of_norm_bounded fun x => ?_
    rw [Real.norm_eq_abs]
    exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp
      (mul_nonneg hh.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
  simp only [Finset.sum_apply]
  rw [Summable.tsum_finsetSum hs]
  exact Finset.sum_eq_zero hz

theorem scalar_sum_affine_zero {J : Type} (S : Finset J) {h : ℝ} (hh : 0 < h)
    (k : J → Lattice → ℝ)
    (hk : ∀ j ∈ S, Summable (fun x => |k j x| * Real.exp (h * latticeSize x)))
    (he : ∀ j ∈ S, ∀ x, k j (-x) = k j x)
    (hz : ∀ j ∈ S, driftAffine (k j) = 0) :
    driftAffine (∑ j ∈ S, k j) = 0 := by
  classical
  have hS (j : J) (hj : j ∈ S) : Summable (fun x => (x 0 : ℝ) ^ 2 * k j x) :=
    scalar_affine_moment hh (hk j hj) (he j hj)
  unfold driftAffine at *
  simp only [Finset.sum_apply, Finset.mul_sum]
  rw [Summable.tsum_finsetSum hS]
  have hz' (j : J) (hj : j ∈ S) : ∑' x, (x 0 : ℝ)^2 * k j x = 0 := by linarith [hz j hj]
  simp [Finset.sum_eq_zero hz']

theorem scalar_linear_direction {J : Type} [Fintype J] {h : ℝ} (hh : 0 < h)
    (k : J → Lattice → ℝ) (u : J → ℝ) (B : J → ℝ) (hB : ∀ j, 0 ≤ B j)
    (hk : ∀ j, Summable (fun x => |k j x| * Real.exp (h * latticeSize x)))
    (hz : ∀ j, ∑' x, k j x = 0)
    (hSym : ∀ j x, k j (quarterTurn x) = k j x ∧ k j (swapAxes x) = k j x)
    (haff : ∀ j, driftAffine (k j) = 0)
    (hNorm : ∀ j, driftStripNorm (k j) h ≤ ENNReal.ofReal (B j)) :
    let v := ∑ j, u j • k j
    Summable (fun x => |v x| * Real.exp (h * latticeSize x)) ∧
    (∑' x, v x) = 0 ∧
    (∀ x, v (quarterTurn x) = v x ∧ v (swapAxes x) = v x) ∧
    driftAffine v = 0 ∧ driftStripNorm v h ≤ ENNReal.ofReal (coordinateBudget B hB u) := by
  classical
  intro v
  let f (j : J) := u j • k j
  have hs (j : J) : Summable (fun x => |f j x| * Real.exp (h * latticeSize x)) :=
    scalar_weighted_smul (hk j) _
  have he (j : J) : ∀ x, f j (-x) = f j x := by
    intro x
    exact congrArg (u j * ·) (even_of_turn (fun x => (hSym j x).1) x)
  refine ⟨scalar_sum_weighted _ f (fun j _ => hs j),
    scalar_sum_mass_zero _ hh f (fun j _ => hs j) (fun j _ => ?_), ?_,
    scalar_sum_affine_zero _ hh f (fun j _ => hs j) (fun j _ => he j) (fun j _ => ?_), ?_⟩
  · simp only [f, Pi.smul_apply, smul_eq_mul, tsum_mul_left, hz, mul_zero]
  · intro x
    constructor <;> simp only [v, Finset.sum_apply, Pi.smul_apply, (hSym _ x).1, (hSym _ x).2]
  · simp [f, affine_smul, haff]
  · refine (stripNorm_sum_le hh _ f (fun j _ => hs j) (fun j _ => he j)).trans ?_
    have h (j : J) : driftStripNorm (f j) h ≤ ENNReal.ofReal (B j * |u j|) := by
      rw [mul_comm, ENNReal.ofReal_mul (abs_nonneg _)]
      exact (stripNorm_smul_le (k j) (u j)).trans (mul_le_mul_of_nonneg_left (hNorm j) zero_le)
    exact (Finset.sum_le_sum fun j _ => h j).trans_eq
      (by rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (hB j) (abs_nonneg _))]
          rfl)

end SigmaModel.DriftMapOneStepBounds
