module

public import SigmaModel.Proofs.Drift.FoldedJets.CutoffCoordinates
public import SigmaModel.Proofs.Drift.FoldedJets.SampleLinear
import SigmaModel.Proofs.Obs.Gaussian.Coordinates

/-!
# Homogeneity of the normalized projection readouts, L2219–2236.
-/

public section

namespace SigmaModel.DriftFoldedJets

open DriftFinite

noncomputable section

theorem lift_tail_smul {d : ℕ} (a : ℝ) (v : Amb d) :
    liftTail (a • v) = a • liftTail v := by
  ext i
  cases i using Fin.cases <;> simp [liftTail]

theorem out_base_scale {d : ℕ} (a t : ℝ) (v : Amb d) :
    outBase (a • v) t = a • outBase v (a*t) := by
  have hnorm : t^2*‖a • v‖^2 = (a*t)^2*‖v‖^2 := by
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    ring
  unfold outBase
  rw [hnorm, lift_tail_smul, norm_smul, mul_pow, Real.norm_eq_abs,sq_abs,
    smul_add, smul_smul]
  congr 1
  congr 1
  ring

theorem parent_base_scale {d : ℕ} (a t : ℝ) (v : Amb d) (w : Amb (d+1)) :
    parentBase (a • v) t (a • w) = a • parentBase v (a*t) w := by
  have hnorm : t^2*‖a • w‖^2 = (a*t)^2*‖w‖^2 := by
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    ring
  have hnorm' : ‖a • w‖^2 = a^2*‖w‖^2 := by
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  unfold parentBase
  rw [hnorm, out_base_scale, hnorm']
  module

variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup X] [AddCommGroup Y]
    [DecidableEq X] {d : ℕ} (I : SigmaModel.FormalInput X Y) (v : Y → Amb d)

omit [Fintype X] [Fintype Y] [DecidableEq X] in
theorem scaled_ref_scale (a t : ℝ) (x : X) :
    scaledRef I (a • v) t x = scaledRef I v (a*t) x := by
  unfold scaledRef
  rw [Pi.smul_apply, out_base_scale, smul_smul, mul_comm t]

omit [DecidableEq X] in
theorem scaled_offset_scale (a t : ℝ) (r : RowOf X ⊕ Y) :
    scaledOffset I (a • v) t r = a • scaledOffset I v (a*t) r := by
  unfold scaledOffset
  simp only [Pi.smul_apply, out_base_scale]
  simp_rw [smul_comm _ a, ← Finset.smul_sum]
  rw [smul_sub]
  cases r <;> simp [smul_comm _ a, ← Finset.smul_sum]

omit [DecidableEq X] in
theorem scaled_mean_scale (a t : ℝ) (x : X) :
    scaledMean I (a • v) t x = a • scaledMean I v (a*t) x := by
  unfold scaledMean
  simp_rw [scaled_ref_scale I v, scaled_offset_scale I v, smul_comm _ a,
    ← Finset.smul_sum, ← GaussianCoordinates.tang_apply,map_smul]
  simp_rw [smul_comm _ a, ← Finset.smul_sum,map_smul,smul_neg]

omit [Fintype Y] in
theorem parent_lin_scale (a t : ℝ) :
    parentLin I (a • v) t = parentLin I v (a*t) := by
  unfold parentLin
  congr 1
  exact funext (scaled_ref_scale I v a t)

omit [Fintype X] [Fintype Y] [DecidableEq X] in
theorem common_projection_scale (a t : ℝ) (w : X → Amb (d+1)) :
    commonProjection I (a • v) t (a • w) = a • commonProjection I v (a*t) w := by
  funext x
  unfold commonProjection
  simp only [Pi.smul_apply, parent_base_scale, ← GaussianCoordinates.tang_apply,map_smul]

omit [Fintype X] [Fintype Y] [DecidableEq X] in
theorem parent_projection_scale (a t : ℝ) (w : X → Amb (d+1)) :
    parentProjection I (a • v) t (a • w) = a • parentProjection I v (a*t) w := by
  have h (w : Amb (d+1)) : readTail (a • w) = a • readTail w := by ext i; rfl
  funext x
  unfold parentProjection
  simp only [Pi.smul_apply, h, out_base_scale, scaled_ref_scale, ← smul_sub,
    ← GaussianCoordinates.tang_apply,map_smul]

end

end SigmaModel.DriftFoldedJets
