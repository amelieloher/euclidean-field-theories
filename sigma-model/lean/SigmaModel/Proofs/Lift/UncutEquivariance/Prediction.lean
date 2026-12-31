module

public import SigmaModel.Defs.Lift.One
public import SigmaModel.Proofs.Tools.Kernels.NormalEquations
public import SigmaModel.Proofs.Tools.Kernels.Folding

/-! The compensated prediction in LiftUncutEquivariance, L4003–L4004 and L4014. -/

public section

open scoped Matrix
namespace SigmaModel.LiftUncut

theorem trunc_row {g : StepGrid} {C : Lattice → Lattice → ℝ}
    (s : ℝ) (x : Lattice) (h : Summable fun y => ‖g.pred C x y‖) :
    Summable (fun y => ‖liftTruncatedPred g C s x y‖) ∧
      ∑' y, liftTruncatedPred g C s x y = 1 := by
  classical
  let k (y : Lattice) := if g.centreDist x y ≤ s ^ 6 then g.pred C x y else 0
  have hk : Summable fun y => ‖k y‖ := h.of_nonneg_of_le (fun _ => norm_nonneg _) (by
    intro y
    dsimp [k]
    split <;> simp)
  let c (y : Lattice) := if y = g.index x then 1 - ∑' z, k z else 0
  have hc : Summable fun y => ‖c y‖ := by
    apply summable_of_ne_finset_zero (s := {g.index x})
    intro y hy
    simp [c, Finset.mem_singleton.not.mp hy]
  have he : (liftTruncatedPred g C s x) = k + c := by rfl
  rw [he]
  refine ⟨(hk.add hc).of_nonneg_of_le (fun _ => norm_nonneg _) (fun y => norm_add_le _ _), ?_⟩
  change (∑' y, (k y + c y)) = 1
  rw [hk.of_norm.tsum_add hc.of_norm]
  have hc' : ∑' y, c y = 1 - ∑' z, k z := by
    rw [tsum_eq_single (g.index x)]
    · simp [c]
    · intro y hy
      simp [c, hy]
  rw [hc']
  ring

theorem pred_row {n L : ℕ} [NeZero L] (D : LiftStepData n L)
    {A : ℕ → ℝ} (hg : D.grid.IsRegular A) (hc : D.grid.IsCovariance D.form D.covariance)
    (x : (liftAux L D.strength).Grp 0) :
    ∑ Y : (liftAux L D.strength).Grp 1,
      foldKernel ((liftAux L D.strength).per 0).lift ((liftAux L D.strength).per 1).proj
        (liftTruncatedPred D.grid D.covariance (Real.log D.strength)) x Y = 1 := by
  obtain ⟨r, c, hr, hc', h⟩ := Tools.pred_abs_of_covariance hg hc
  let X := liftAux L D.strength
  have hs : Summable fun y => ‖D.grid.pred D.covariance ((X.per 0).lift x) y‖ := by
    simpa only [zero_mul, Real.exp_zero, one_mul] using (h.1 ((X.per 0).lift x)).1
  obtain ⟨hs', he⟩ := trunc_row (Real.log D.strength) ((X.per 0).lift x) hs
  have hh := Tools.fold_row_hasSum (X.per 0).lift (X.per 1).proj _ x hs'
  rw [he] at hh
  simpa only [tsum_fintype] using hh.tsum_eq

theorem plane_mulVec {X Y : Type*} [Fintype Y] {n : ℕ} (P : X → Y → ℝ)
    (a : LiftLabel Y n → ℝ) (x : LiftLabel X n) :
    (liftPlaneKernel P *ᵥ a) x = ∑ y, P x.1 y * a (y, x.2) := by
  classical
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp [liftPlaneKernel, ite_mul]

theorem pred_constant {n L : ℕ} [NeZero L] (D : LiftStepData n L)
    {A : ℕ → ℝ} (hg : D.grid.IsRegular A) (hc : D.grid.IsCovariance D.form D.covariance)
    (q : Config ((liftAux L D.strength).Grp 0) n)
    (V : Config ((liftAux L D.strength).Grp 1) n) (a : Bg.RotPlane n → ℝ) :
    D.chartPrediction q V *ᵥ (fun Y => a Y.2) = fun x => a x.2 := by
  funext x
  change (liftPlaneKernel _ *ᵥ _) x = _
  rw [plane_mulVec]
  change (∑ y, foldKernel _ _ _ x.1 y * a x.2) = a x.2
  rw [← Finset.sum_mul, pred_row D hg hc, one_mul]

end SigmaModel.LiftUncut
