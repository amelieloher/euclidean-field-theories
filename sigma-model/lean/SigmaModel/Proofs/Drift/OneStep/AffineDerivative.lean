module

public import SigmaModel.Proofs.Drift.OneStep.ScalarDiagonal
import SigmaModel.Proofs.Drift.OneStep.NormalizedScalar
import Mathlib.Analysis.Normed.Group.Tannery
import SigmaModel.Proofs.Drift.Schur.Input

/-!
# The affine moment of a differentiated Schur kernel

L2390 and L2406–L2407. Differentiation of an affine-preserving
scalar path commutes with the second weighted moment.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace SigmaModel.DriftMapOneStepBounds

open FreeStep

theorem affine_derivative_zero {h B : ℝ} (hh : 0 < h) (hB : 0 ≤ B)
    (f : ℝ → Lattice → ℝ) (D : Lattice → ℝ)
    (hf : ∀ᶠ t in 𝓝 0, driftAffine (f t) = driftAffine (f 0) ∧
      Summable (fun x => |f t x| * Real.exp (h * latticeSize x)) ∧
      ∀ x, f t (-x) = f t x)
    (hDeriv : ∀ x, HasDerivAt (fun t => f t x) (D x) 0)
    (hBound : ∀ᶠ t in 𝓝[≠] 0,
      driftStripNorm (t⁻¹ • (f t - f 0)) h ≤ ENNReal.ofReal B) :
    driftAffine D = 0 := by
  let F (t : ℝ) : Lattice → ℝ := t⁻¹ • (f t - f 0)
  have hf₀ := mem_of_mem_nhds hf
  change driftAffine (f 0) = driftAffine (f 0) ∧
    Summable (fun x => |f 0 x| * Real.exp (h * latticeSize x)) ∧
    (∀ x, f 0 (-x) = f 0 x) at hf₀
  have hlim (x : Lattice) : Tendsto (fun t => F t x) (𝓝[≠] (0 : ℝ)) (𝓝 (D x)) := by
    have hd := hasDerivAt_iff_tendsto_slope.mp (hDeriv x)
    convert hd using 1
    funext t
    simp [F, slope_def_field, div_eq_inv_mul]
  have hweighted : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      Summable (fun x => |F t x| * Real.exp (h * latticeSize x)) ∧
      (∀ x, F t (-x) = F t x) ∧ driftAffine (F t) = 0 := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hf] with t ht
    refine ⟨scalar_weighted_smul (DriftSchur.weighted_sub ht.2.1 hf₀.2.1) _, ?_, ?_⟩
    · intro x
      simp only [F, Pi.smul_apply, Pi.sub_apply, ht.2.2 x, hf₀.2.2 x]
    · change driftAffine (t⁻¹ • (f t - f 0)) = 0
      rw [affine_smul, affine_sub_of_moments
        (scalar_affine_moment hh ht.2.1 ht.2.2) (scalar_affine_moment hh hf₀.2.1 hf₀.2.2),
        ht.1, sub_self, mul_zero]
  have hdecay : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ x,
      |F t x| ≤ B * Real.exp (-(h / 2) * latticeSize x) := by
    filter_upwards [hweighted, hBound] with t ht hB'
    exact DriftSchur.stripKernelDecay hh hB ht.1 ht.2.1 hB'
  let g (t : ℝ) (x : Lattice) := (x 0 : ℝ) ^ 2 * F t x
  have hlim' (x : Lattice) :
      Tendsto (fun t => g t x) (𝓝[≠] (0 : ℝ)) (𝓝 ((x 0 : ℝ) ^ 2 * D x)) :=
    (hlim x).const_mul _
  let M (x : Lattice) := (B * (32 / h ^ 2)) * Real.exp (-(h / 4) * euclNorm x)
  have hM : Summable M := (DriftHighPrediction.lattice_exp_summable
    (show 0 < h / 4 by positivity)).mul_left _
  have hmaj : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ x, ‖g t x‖ ≤ M x := by
    filter_upwards [hdecay] with t ht x
    have hx : |(x 0 : ℝ)| ≤ latticeSize x :=
      Finset.single_le_sum (fun i _ => abs_nonneg (x i : ℝ)) (Finset.mem_univ 0)
    have hpow := Real.pow_div_factorial_le_exp (h / 4 * |(x 0 : ℝ)|) (by positivity) 2
    have hp : (x 0 : ℝ) ^ 2 ≤ (32 / h ^ 2) * Real.exp (h / 4 * latticeSize x) := by
      norm_num at hpow
      calc
        _ = (32 / h ^ 2) * ((h / 4 * |(x 0 : ℝ)|) ^ 2 / 2) := by
          rw [mul_pow, sq_abs]
          field_simp
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hpow.trans
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx (by positivity)))) (by positivity)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul hp (ht x) (abs_nonneg _) (by positivity)).trans ?_
    dsimp only [M]
    rw [mul_mul_mul_comm, ← Real.exp_add, mul_comm (32 / h ^ 2) B]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left (euclNorm_le_latticeSize x) hh.le]
  have hsum := tendsto_tsum_of_dominated_convergence hM hlim' hmaj
  have hz : (fun t => ∑' x, g t x) =ᶠ[𝓝[≠] (0 : ℝ)] fun _ => (0 : ℝ) := by
    filter_upwards [hweighted] with t ht
    have h := ht.2.2
    unfold driftAffine at h
    exact by dsimp [g]; linarith
  have hzero := tendsto_nhds_unique hsum (tendsto_const_nhds.congr' hz.symm)
  simp [driftAffine, hzero]

end SigmaModel.DriftMapOneStepBounds
