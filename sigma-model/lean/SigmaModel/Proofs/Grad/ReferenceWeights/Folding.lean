module

public import SigmaModel.Proofs.Grad.ReferenceWeights.Transport
public import SigmaModel.Proofs.Obs.Trace.Folding
public import SigmaModel.Proofs.Stiff.JetStep.Torus

/-! Exact reference weight folding and its finite consequences, P2:L3228, L3238. -/

public section

namespace SigmaModel.GradReferenceWeights

open Compact Grad SigmaModel.Pred ObsFold ObsTorus
open scoped Matrix

noncomputable section

theorem fine_eq {g : Grid} (hg : g.Legal) (hr : g.remainder = 0) :
    g.fine = g.L * g.coarse := by
  have := hg.2.2.1
  unfold Grid.remainder at hr
  omega

theorem schedule_side_eq (s : Schedule) (i : Fin s.J) :
    s.sideAt true i = s.L * s.sideAt true (i+1) := by
  change referenceSide _ _ _ _ = s.L * referenceSide _ _ _ _
  unfold referenceSide
  rw [show s.J - (i : ℕ) = s.J - (i + 1) + 1 by omega, pow_succ]
  ring

theorem schedule_remainder (s : Schedule) (hs : s.Valid) (i : Fin s.J) :
    (s.grid hs true i).remainder = 0 := by
  change s.sideAt true i - s.L * s.sideAt true (i + 1) = 0
  rw [schedule_side_eq, Nat.sub_self]

theorem fold_push {g : Grid} {P W : Lattice → Lattice → ℝ} (hg : g.Legal)
    (hr : g.remainder = 0) (hp : AbsBound P) (hw : AbsBound W)
    (hc : ∀ x Y z, P (x + g.L • z) (Y+z) = P x Y)
    (ht : ∀ x y z, W (x+z) (y+z) = W x y) :
    planeFold g.coarse (planeWeightPush g.L P W) =
      pushWeight g.L
        (foldKernel (Periods.square g.fine g.fine).lift (Periods.square g.coarse g.coarse).proj P)
        (planeFold g.fine W) := by
  let φ : ℝ → ℝ := fun _ => 1
  have hL : 0 < g.L := by have := hg.2.1; omega
  let : NeZero g.L := ⟨hL.ne'⟩
  let S := Periods.square g.fine g.fine
  let T := Periods.square g.coarse g.coarse
  have hs : S.IsCoarse (ordinaryGrid φ g.L) T := by
    dsimp [S, T]
    rw [fine_eq hg hr]
    exact ObsFold.square_coarse φ g.L g.coarse
  let U := fineSites S T (ordinaryGrid_isLawful φ hL) hs
  let V := coarseSites T
  have hpi : U.Invariant V P := by
    intro z x Y
    change P ((ordinaryGrid φ g.L).mat *ᵥ z.val + x) (z.val + Y) = _
    rw [LiftBandFine.ordinary_mat, add_comm _ x, add_comm _ Y, hc]
  have hwi : U.Invariant U W := by
    intro z x y
    change W ((ordinaryGrid φ g.L).mat *ᵥ z.val + x) ((ordinaryGrid φ g.L).mat *ᵥ z.val + y) = _
    rw [add_comm _ x, add_comm _ y, ht]
  let Pf : Matrix g.X g.Y ℝ := U.fold V P
  let Wf : Matrix g.X g.X ℝ := U.fold U W
  have he : V.fold V (kerMul (kerMul (kerT P) W) P) =
      ((Pf.transpose * Wf) * Pf : Matrix g.Y g.Y ℝ) := by
    rw [V.fold_mul U V (hp.transpose.mul hw).2 hp hpi,
      V.fold_mul U U hp.transpose hw hwi, U.fold_transpose V hpi]
    change kerMul (kerMul Pf.transpose Wf) Pf = _
    rw [ObsTrace.kerMul_matrix, ObsTrace.kerMul_matrix]
  ext Y Z
  change (∑' z : {z // T.proj z = Z},
    (g.L : ℝ)⁻¹ ^ 2 * kerMul (kerMul (kerT P) W) P (T.lift Y) z.val) = _
  rw [tsum_mul_left]
  exact congrArg ((g.L : ℝ)⁻¹ ^ 2 * ·) (congrFun (congrFun he Y) Z)

theorem folded_row {R : ℕ} [NeZero R] {W : Lattice → Lattice → ℝ} {a M : ℝ}
    (ha : 0 ≤ a) (hW : KernelLe latticeDistance a W M M)
    (hm : ∀ x, HasSum (W x) 1) (x : Site R R) :
    rowMass (planeFold R W) x = 1 ∧
      (∑ y, Real.exp (a * siteDist x y) * |planeFold R W x y|) ≤ M := by
  let T := Periods.square R R
  have habs := AbsBound.of_weighted ha latticeDistance_nonneg hW
  have hr := Tools.fold_row_hasSum T.lift T.proj W x (habs.row (T.lift x))
  rw [(hm (T.lift x)).tsum_eq] at hr
  refine ⟨by simpa only [rowMass, planeFold, tsum_fintype] using hr.tsum_eq, ?_⟩
  have hd (y : Lattice) : a * siteDist x (T.proj y) ≤ a * latticeDistance (T.lift x) y := by
    apply mul_le_mul_of_nonneg_left _ ha
    have h := ReferenceJetStep.siteDist_le_stepNorm x (T.proj y) (y - T.lift x)
      (by rw [map_sub, T.proj_lift])
    rw [latticeDistance_comm (T.lift x) y]
    exact_mod_cast h
  have hb := Tools.fold_weighted_row_bound T.lift T.proj W latticeDistance
    (fun x y : Site R R => (siteDist x y : ℝ)) x hd (hW.1 (T.lift x))
  simpa only [planeFold, tsum_fintype, Real.norm_eq_abs] using hb.2

theorem push_posSemidef {X Y : Type*} [Fintype X] [Fintype Y]
    (L : ℕ) (P : Matrix X Y ℝ) {W : Matrix X X ℝ} (hW : W.PosSemidef) :
    (pushWeight L P W).PosSemidef := by
  rw [pushWeight]
  have h := hW.conjTranspose_mul_mul_same P
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact h.smul (by positivity : 0 ≤ (L : ℝ)⁻¹ ^ 2)

end
end SigmaModel.GradReferenceWeights
