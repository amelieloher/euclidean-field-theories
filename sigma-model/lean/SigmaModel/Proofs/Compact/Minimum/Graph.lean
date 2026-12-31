module

public import SigmaModel.Proofs.Spin.Output.Graph
public import SigmaModel.Statements.Compact.Centres

/-!
# Moving tangent coordinates (P2:L997–1002, L1051)

Graph heights and tangent projection used by the minimum and its implicit equation.
-/

public section

open scoped ENat

namespace SigmaModel.CompactMinimumTools

open Compact

noncomputable section

theorem graph_close {n : ℕ} (T : Sph n) (z : Bg.SpinTangent T) (hz : ‖z‖ ≤ 1) :
    ‖Bg.spinGraphChart T z - (T : Amb n)‖ ≤ 2 * ‖z‖ := by
  have hsq : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h0 := Real.sqrt_nonneg (1 - ‖z‖ ^ 2)
  have h1 := Real.sq_sqrt hsq
  have h2 : Real.sqrt (1 - ‖z‖ ^ 2) ≤ 1 := by nlinarith
  have h3 : 1 - Real.sqrt (1 - ‖z‖ ^ 2) ≤ ‖z‖ := by
    have : (1 - ‖z‖) ^ 2 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    nlinarith [sq_nonneg (Real.sqrt (1 - ‖z‖ ^ 2) - (1 - ‖z‖))]
  unfold Bg.spinGraphChart
  rw [show √(1 - ‖z‖ ^ 2) • (T : Amb n) + (z : Amb n) - (T : Amb n) =
      (√(1 - ‖z‖ ^ 2) - 1) • (T : Amb n) + (z : Amb n) by
    rw [sub_smul, one_smul]; abel]
  apply (norm_add_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr h2)]
  simp only [show ‖(T : Amb n)‖ = 1 by simp, mul_one]
  change -(√(1 - ‖z‖ ^ 2) - 1) + ‖z‖ ≤ 2 * ‖z‖
  linarith

theorem graph_contDiffAt {n : ℕ} (T : Sph n) (z : Bg.SpinTangent T) (hz : ‖z‖ < 1) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Bg.spinGraphChart T) z := by
  have hp : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  unfold Bg.spinGraphChart
  exact (((contDiffAt_const.sub (contDiffAt_id.norm_sq (𝕜 := ℝ))).sqrt hp.ne').smul
    contDiffAt_const).add (Bg.SpinTangent T).subtypeL.contDiff.contDiffAt

theorem project_eq_self {n : ℕ} (T : Sph n) (v : Bg.SpinTangent T) :
    SpinOutput.project T (v : Amb n) = v := by
  apply Subtype.ext
  have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property
  simp [SpinOutput.project_coe, Bg.spinProj, h]


end

end SigmaModel.CompactMinimumTools

