module

public import SigmaModel.Proofs.Drift.FoldedJets.ParentPhase
public import SigmaModel.Proofs.Drift.FoldedJets.PhysicalEnergy
public import SigmaModel.Proofs.Drift.FoldedJets.OldEnergy
public import SigmaModel.Proofs.Drift.FoldedJets.QuadraticReadout
public import SigmaModel.Proofs.Drift.FiniteJoint.ObservationExact
import all SigmaModel.Proofs.Drift.FoldedJets.ScaledFields
import all SigmaModel.Proofs.Drift.Finite.PartitionJets

/-!
# Read the total physical and affine squares in scaled coordinates,
L2219–2229.
-/

public section

namespace SigmaModel.DriftFoldedJets

open LowExpansionAux LowExpansionAux.FormalInput DriftFinite DriftFiniteJoint

noncomputable section

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {d : ℕ}
    (I : SigmaModel.FormalInput X Y) (v : Y → Amb d) (Z : X → Amb (d+1))
    (g : ℝ) (hg : ∀ y, g^2*‖v y‖^2 ≤ 1/4)

local notation "φ" => legValue (pole d) (fun y => liftTail (v y)) Z

omit [Fintype X] [DecidableEq X] [DecidableEq Y] in
include hg in
theorem scaled_dual_read (r : RowOf Y) :
    pathDual I φ r g = g • ∑ y, I.rows' r y • outBase (v y) g := by
  unfold pathDual pathApply
  rw [tsum_fintype]
  simp_rw [path_out_chart v Z g, ← out_base_chart _ g (hg _)]
  exact row_scaled _ _ _ (by
    unfold SigmaModel.FormalInput.rows'
    simpa only [tsum_fintype] using finite_row_sum I.coarse.step I.c₀ I.ops.root' r)

omit [Fintype X] [DecidableEq X] [DecidableEq Y] in
include hg in
theorem scaled_energy_read :
    (∑ y, energyPath I φ y g) = g^2 * scaledCoarse I v g := by
  rw [energy_total]
  unfold scaledCoarse
  simp only [scaled_dual_read I v Z g hg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    ← Finset.mul_sum]
  ring

omit [DecidableEq X] [DecidableEq Y] in
include hg in
theorem scaled_affine_read (w : X → Amb (d+1))
    (hw : ∀ x, pathChart I φ x g = g • w x) :
    (∑ r, ‖pathAffine I φ r g‖^2) = g^2 * affineSquare I v g w := by
  unfold pathAffine affineSquare affineField pathApply
  simp only [Pi.add_apply, tsum_fintype, Matrix.of_apply, hw,
    path_offset_scaled I v Z g hg]
  simp_rw [smul_comm _ g, ← Finset.smul_sum, ← smul_add, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs, ← Finset.mul_sum]

omit [DecidableEq X] [DecidableEq Y] in
include hg in
theorem scaled_residual_read :
    (∑ r, ‖pathResidual I φ r g‖^2) =
      g^2 * affineSquare I v g (scaledMean I v g) := by
  unfold pathResidual affineSquare affineField pathApply
  simp only [Pi.add_apply, tsum_fintype, Matrix.of_apply,
    path_mean_scaled I v Z g hg, path_offset_scaled I v Z g hg]
  simp_rw [smul_comm _ g, ← Finset.smul_sum, ← smul_add, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs, ← Finset.mul_sum]

omit [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem scaled_area_read (w : X → Amb (d+1))
    (hw : ∀ x, pathChart I φ x g = g • w x)
    (hsmall : ∀ x, g^2*‖w x‖^2 ≤ 1/4) :
    (∑ x, pathArea I φ x g) = -(∑ x, areaLog (g^2*‖w x‖^2))/2 := by
  unfold pathArea halfLog
  rw [← Finset.sum_neg_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  simp only [hw, real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  unfold areaLog clipped
  rw [Real.smoothTransition.one_of_one_le (by linarith [hsmall x]), mul_one]

end

end SigmaModel.DriftFoldedJets
