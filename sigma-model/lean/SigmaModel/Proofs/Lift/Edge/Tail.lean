module

public import SigmaModel.Proofs.Lift.Edge.Geometry
public import SigmaModel.Proofs.Lift.SourceExpansion.Prediction
public import SigmaModel.Proofs.Lift.Equivariance.Algebra
public import SigmaModel.Proofs.Spin.Planar.Step

/-! Compensated prediction error in LiftOneEdge (L4003 and L4048). -/

public section

open scoped Matrix

namespace SigmaModel.LiftEdge

open Tools LiftOneProof

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L} {X : TorusChain} {i : ℕ}
    (H : Patch D X i)

omit [NeZero L] in
/-- The full prediction preserves constants on the quotient. -/
theorem full_pred_const {A : ℕ → ℝ} {F : FormClass}
    (hg : D.grid.IsRegular A) (hκ : IsForm F D.form) (hc : D.grid.IsCovariance D.form D.covariance)
    (a : Bg.RotPlane n → ℝ) :
    liftPlaneKernel (foldKernel H.T.lift H.U.proj (D.grid.pred D.covariance)) *ᵥ
      (fun Y => a Y.2) = fun x => a x.2 := by
  apply plane_constant
  intro x
  have hh := Tools.fold_row_hasSum H.T.lift H.U.proj (D.grid.pred D.covariance) x
    ((SpinPlanar.pred_abs hg hc).row (H.T.lift x))
  rw [SpinPlanar.pred_mass hg hκ hc] at hh
  simpa only [tsum_fintype] using hh.tsum_eq

/-- Interpolating the exponential row budget with the small absolute tail gives
an entry bound with half the exponential rate. -/
theorem tail_entry {A : ℕ → ℝ} {F : FormClass} {r B : ℝ}
    (hg : D.grid.IsRegular A) (hκ : IsForm F D.form) (hc : D.grid.IsCovariance D.form D.covariance)
    (hr : 0 < r) (hB : 0 < B) (hP : KernelLe D.grid.centreDist r
      (D.grid.pred D.covariance) B B)
    (hsmall : 2 * (Real.exp (-r * H.s ^ 6) * B) ≤ spinNoise D.strength ^ 2)
    (x : X.Grp i) (Y : X.Grp (i + 1)) :
    |foldKernel H.T.lift H.U.proj (liftTruncatedPred D.grid D.covariance H.s) x Y -
      foldKernel H.T.lift H.U.proj (D.grid.pred D.covariance) x Y| ≤
      spinNoise D.strength * ((2 + Real.exp (r * L)) * B + 1) *
        Real.exp (r * L / 2) *
        Real.exp (-(r / 2) * H.U.dist (H.T.blockOf D.grid H.U x) Y) := by
  let v := H.T.lift x
  let p := D.grid.pred D.covariance
  let t := liftTruncatedPred D.grid D.covariance H.s
  let d := X.liftParentDist D.grid i x Y
  let g := spinNoise D.strength
  let M := (2 + Real.exp (r * L)) * B
  let f := foldKernel H.T.lift H.U.proj t x Y - foldKernel H.T.lift H.U.proj p x Y
  have hd : 0 ≤ d := parentDist_nonneg _ _ _ _ _
  have hg0 : 0 ≤ g := by dsimp [g, spinNoise]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  obtain ⟨ht, ht'⟩ := LiftSource.compensated_prediction_row hg hκ hc hr.le hP H.s v
  rw [H.side_eq] at ht
  have hdist (Z : Lattice) :
      r * X.liftParentDist D.grid i x (H.U.proj Z) ≤ r * D.grid.centreDist v Z :=
    mul_le_mul_of_nonneg_left (parentDist_le X D.grid i x _ Z rfl) hr.le
  have hp := fold_weighted_row_bound H.T.lift H.U.proj p D.grid.centreDist
    (fun x Y => X.liftParentDist D.grid i x Y) x hdist (hP.1 v)
  have htf := fold_weighted_row_bound H.T.lift H.U.proj t D.grid.centreDist
    (fun x Y => X.liftParentDist D.grid i x Y) x hdist ht
  have hpointP : Real.exp (r * d) * |foldKernel H.T.lift H.U.proj p x Y| ≤ B := by
    exact (hp.1.le_tsum Y (fun _ _ => by positivity)).trans hp.2
  have hpointT : Real.exp (r * d) * |foldKernel H.T.lift H.U.proj t x Y| ≤
      (1 + Real.exp (r * L)) * B := by
    exact (htf.1.le_tsum Y (fun _ _ => by positivity)).trans htf.2
  have hlarge : Real.exp (r * d) * |f| ≤ M := by
    have h := mul_le_mul_of_nonneg_left
      (abs_sub (foldKernel H.T.lift H.U.proj t x Y) (foldKernel H.T.lift H.U.proj p x Y))
      (Real.exp_nonneg (r * d))
    change Real.exp (r * d) * |f| ≤ _ at h
    dsimp [M]
    nlinarith only [h, hpointP, hpointT]
  have habs := fold_abs_row_bound H.T.lift H.U.proj (fun x Y => t x Y - p x Y) x ht'
  have heq : foldKernel H.T.lift H.U.proj (fun x Y => t x Y - p x Y) x Y = f := by
    have hps := (SpinPlanar.pred_abs hg hc).row v
    have hts := (truncated_row H.s v hps).1
    unfold foldKernel f
    exact (hts.of_norm.subtype _).tsum_sub (hps.of_norm.subtype _)
  have hsmall' : |f| ≤ g ^ 2 := by
    have hh := (habs.1.le_tsum Y (fun _ _ => norm_nonneg _)).trans habs.2
    rw [heq, Real.norm_eq_abs] at hh
    exact hh.trans hsmall
  have hlarge' : |f| ≤ M * Real.exp (-r * d) := by
    have h := mul_le_mul_of_nonneg_right hlarge (Real.exp_nonneg (-r * d))
    rw [mul_comm (Real.exp (r * d)) _, mul_assoc, ← Real.exp_add,
      show r * d + -r * d = 0 by ring, Real.exp_zero, mul_one] at h
    exact h
  have hsq : |f| ^ 2 ≤ g ^ 2 * (M * Real.exp (-r * d)) := by
    rw [pow_two]
    exact mul_le_mul hsmall' hlarge' (abs_nonneg _) (sq_nonneg g)
  have hs : |f| ≤ g * (M + 1) * Real.exp (-(r / 2) * d) := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul,
      show (2 : ℕ) * (-(r / 2) * d) = -r * d by push_cast; ring]
    refine hsq.trans ?_
    have hm : M ≤ (M + 1) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hm (mul_nonneg (sq_nonneg g) (Real.exp_nonneg (-r*d)))]
  have hdist' := LiftChordProof.parentDist_lower X H.lawful i H.period.1 x Y
  rw [H.side_eq] at hdist'
  have hu := dist_nonneg H.U (H.T.blockOf D.grid H.U x) Y
  have hL := H.side
  have hrate : -(r / 2) * d ≤ r * L / 2 -
      r / 2 * H.U.dist (H.T.blockOf D.grid H.U x) Y := by
    nlinarith [mul_le_mul_of_nonneg_left hdist' (half_pos hr).le,
      mul_nonneg (mul_nonneg hr.le hu) (sub_nonneg.mpr hL)]
  refine hs.trans ?_
  change _ ≤ g * (M + 1) * Real.exp (r * L / 2) * _
  rw [mul_assoc (g * (M + 1)), ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

end SigmaModel.LiftEdge
