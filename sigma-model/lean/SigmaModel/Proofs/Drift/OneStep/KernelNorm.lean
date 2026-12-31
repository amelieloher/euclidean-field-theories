module

public import SigmaModel.Defs.Drift.Map
public import SigmaModel.Proofs.Obs.FreeStep.Symbol
import SigmaModel.Proofs.Drift.Schur.Input
import SigmaModel.Proofs.Obs.EdgeLift.Geometry

/-!
# Scalar norm conversions for `DriftMapOneStepBounds`

L2410–L2422. Fourier coefficient decay controls the lower Hessian entry
norm in the Ward estimate. The second weighted moment controls the affine
normalization of the scalar recursions.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapOneStepBounds

open FreeStep

/-- The entry norm used for the Hessian in the Ward estimate is controlled
by the strip norm at twice the rate. -/
theorem scalar_entry_le {d : ℕ} {h B : ℝ} {κ : Lattice → ℝ}
    (hh : 0 < h) (hB : 0 ≤ B)
    (hs : Summable (fun x => |κ x| * Real.exp (h * latticeSize x)))
    (he : ∀ x, κ (-x) = κ x) (hN : driftStripNorm κ h ≤ ENNReal.ofReal B) :
    driftTensorNorm (fun x y : Lattice => euclNorm (y - x)) (h / 2)
      (fun (I : Fin 2 → Lattice) (w : Fin 2 → Amb d) =>
        κ (I 1 - I 0) * inner ℝ (w 0) (w 1)) ≤ ENNReal.ofReal B := by
  refine iSup_le fun I => iSup_le fun w => iSup_le fun hw => ENNReal.ofReal_le_ofReal ?_
  let x := I 1 - I 0
  have hdiam : (⨆ (a : Fin 2) (b : Fin 2), euclNorm (I b - I a)) ≤ euclNorm x := by
    refine ciSup_le fun a => ciSup_le fun b => ?_
    fin_cases a <;> fin_cases b
    · simp [euclNorm]
    · exact le_rfl
    · change euclNorm (I 0 - I 1) ≤ euclNorm (I 1 - I 0)
      rw [← neg_sub (I 1) (I 0), ObsEdgeLift.euclNorm_neg]
    · simp [euclNorm]
  have hi : |inner ℝ (w 0) (w 1)| ≤ 1 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    exact (mul_le_mul (hw 0) (hw 1) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hK := DriftSchur.stripKernelDecay hh hB hs he hN x
  have hE := mul_le_mul_of_nonneg_left
    (hdiam.trans (euclNorm_le_latticeSize x)) (show 0 ≤ h / 2 by positivity)
  rw [abs_mul]
  calc
    _ ≤ Real.exp (h / 2 * latticeSize x) * (B * Real.exp (-(h / 2) * latticeSize x)) :=
      mul_le_mul (Real.exp_le_exp.mpr hE)
        ((mul_le_of_le_one_right (abs_nonneg _) hi).trans hK) (by positivity) (by positivity)
    _ = B := by
      rw [mul_left_comm, ← Real.exp_add]
      have hzero : h / 2 * latticeSize x + -(h / 2) * latticeSize x = 0 := by ring
      rw [hzero, Real.exp_zero, mul_one]

/-- The affine functional is bounded on a strip of positive width. -/
theorem affine_le_strip {h : ℝ} (hh : 0 < h) :
    ∃ C : ℝ, 0 < C ∧ ∀ {B : ℝ} {κ : Lattice → ℝ}, 0 ≤ B →
      Summable (fun x => |κ x| * Real.exp (h * latticeSize x)) →
      (∀ x, κ (-x) = κ x) → driftStripNorm κ h ≤ ENNReal.ofReal B →
      |driftAffine κ| ≤ C * B := by
  obtain ⟨C, hC, hMoment⟩ := DriftSchur.stripMomentBound hh 2
  refine ⟨C / 2, half_pos hC, ?_⟩
  intro B κ hB hκ he hN
  obtain ⟨hs, hb⟩ := hMoment hB hκ he hN
  let f (x : Lattice) := (x 0 : ℝ) ^ 2 * κ x
  have hle (x : Lattice) : ‖f x‖ ≤
      |κ x| * (latticeSize x ^ 2 * Real.exp (h / 4 * latticeSize x)) := by
    have hcoord : |(x 0 : ℝ)| ≤ latticeSize x :=
      Finset.single_le_sum (fun i _ => abs_nonneg (x i : ℝ)) (Finset.mem_univ 0)
    have hsize : 0 ≤ latticeSize x := hcoord.trans' (abs_nonneg _)
    have hexp : 1 ≤ Real.exp (h / 4 * latticeSize x) := Real.one_le_exp (by positivity)
    rw [Real.norm_eq_abs, show |f x| = |κ x| * |(x 0 : ℝ)| ^ 2 by simp [f, abs_mul, abs_pow,
      mul_comm]]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (abs_nonneg _) hcoord 2).trans
        (le_mul_of_one_le_right (by positivity) hexp)) (abs_nonneg _)
  have hf : Summable (fun x => ‖f x‖) := hs.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  have hn := (norm_tsum_le_tsum_norm hf).trans ((hf.tsum_le_tsum hle hs).trans hb)
  rw [driftAffine, abs_div, abs_neg, abs_of_pos (by norm_num : 0 < (2 : ℝ))]
  change |∑' x, f x| / 2 ≤ C / 2 * B
  rw [← Real.norm_eq_abs]
  exact (div_le_div_of_nonneg_right hn (by norm_num : 0 ≤ (2 : ℝ))).trans_eq (by ring)

end SigmaModel.DriftMapOneStepBounds
