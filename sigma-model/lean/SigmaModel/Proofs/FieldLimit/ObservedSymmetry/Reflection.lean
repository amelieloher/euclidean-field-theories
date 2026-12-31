module

public import SigmaModel.Proofs.Step.Symmetry.Square
public import SigmaModel.Proofs.Obs.Fold.NormalEquations
public import SigmaModel.Proofs.Drift.Schur.CovarianceStructure
public import SigmaModel.Proofs.Lift.BandFine.Geometry

/-! Reflection of free prediction chains, used at L7986. -/

public section

open scoped Matrix

namespace SigmaModel.FieldObserved

/-- The quarter turn of a prediction is induced by that of the covariance
and the grid average. -/
theorem prediction_turn {g : StepGrid} {A : ℕ → ℝ} {F : FormClass}
    {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    (hg : g.IsRegular A) (hκ : IsForm F κ) (hC : g.IsCovariance κ C)
    (x Y : Lattice) : g.pred C (g.turn x) (quarterTurn Y) = g.pred C x Y := by
  let e := StepSymmetry.quarterEquiv.trans (Equiv.addRight g.offset)
  rw [ObsFold.pred_eq hg.lawful, kerMul, kerMul, ← e.tsum_eq]
  apply tsum_congr
  intro z
  change C (g.turn x) (g.turn z) * g.avg (quarterTurn Y) (g.turn z) =
    C x z * g.avg Y z
  rw [StepSymmetry.cov_turn hg hκ hC, StepSymmetry.avg_turn hg]

/-- Reflection in the centre of the side-`d` square with block index `Z`,
taking the origin square into the square indexed by `Z`. -/
@[expose] def reflected (d : ℕ) (Z x : Lattice) : Lattice :=
  fun i => (d : ℤ) * Z i + (d : ℤ) - 1 - x i

private def reflectedEquiv (d : ℕ) (Z : Lattice) : Lattice ≃ Lattice where
  toFun := reflected d Z
  invFun := reflected d Z
  left_inv x := by funext i; simp only [reflected]; ring
  right_inv x := by funext i; simp only [reflected]; ring

private theorem reflected_one (Z x : Lattice) : reflected 1 Z x = Z - x := by
  funext i
  simp [reflected]

private theorem reflected_succ (L k : ℕ) (Z x : Lattice) :
    reflected (L ^ (k + 1)) Z x = reflected (L ^ k) (reflected L Z 0) x := by
  funext i
  simp only [reflected, pow_succ, Nat.cast_mul, Pi.zero_apply, sub_zero]
  ring

private theorem ordinary_turn_twice (φ : ℝ → ℝ) (L : ℕ) (x : Lattice) :
    (ordinaryGrid φ L).turn ((ordinaryGrid φ L).turn x) = reflected L 0 x := by
  funext i
  fin_cases i <;> simp [StepGrid.turn, ordinaryGrid, quarterTurn, reflected] <;> ring

private theorem prediction_reflected {φ : ℝ → ℝ} {L : ℕ} {A : ℕ → ℝ} {F : FormClass}
    {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    (hg : (ordinaryGrid φ L).IsRegular A) (hκ : IsForm F κ)
    (hC : (ordinaryGrid φ L).IsCovariance κ C) (Z x Y : Lattice) :
    (ordinaryGrid φ L).pred C (reflected L Z x) (Z - Y) =
      (ordinaryGrid φ L).pred C x Y := by
  let g := ordinaryGrid φ L
  have h := prediction_turn hg hκ hC (g.turn x) (quarterTurn Y)
  rw [prediction_turn hg hκ hC x Y, FreeStep.quarterTurn_twice,
    ordinary_turn_twice] at h
  have ht := DriftSchur.prediction_translate hg.lawful (ObsFold.precision_abs hg hκ)
    hC Z (reflected L 0 x) (-Y)
  rw [LiftBandFine.ordinary_mat] at ht
  have hr : reflected L Z x = reflected L 0 x + L • Z := by
    funext i
    simp [reflected, nsmul_eq_mul]
    ring
  rw [hr, sub_eq_neg_add, ht, h]

/-- The multi-level prediction intertwines reflection in the entire descendant
square and reflection in its coarse ancestor. -/
theorem chain_reflected {φ : ℝ → ℝ} {L : ℕ} {A : ℕ → ℝ} {F : FormClass}
    {κ : ℕ → Lattice → ℝ} {C : ℕ → Lattice → Lattice → ℝ}
    (hg : (ordinaryGrid φ L).IsRegular A) (hκ : ∀ i, IsForm F (κ i))
    (hC : ∀ i, (ordinaryGrid φ L).IsCovariance (κ i) (C i))
    (k m : ℕ) (Z x Y : Lattice) :
    predChain (fun _ => ordinaryGrid φ L) C k m (reflected (L ^ m) Z x) (Z - Y) =
      predChain (fun _ => ordinaryGrid φ L) C k m x Y := by
  induction m generalizing Z x Y with
  | zero => simp [predChain, kerOne, reflected_one]
  | succ m ih =>
    let e := reflectedEquiv L Z
    simp only [predChain, reflected_succ, kerMul]
    rw [← e.tsum_eq]
    apply tsum_congr
    intro z
    have hz : e z = reflected L Z 0 - z := by
      funext i
      change reflected L Z z i = _
      simp [reflected]
    rw [show e z = reflected L Z 0 - z from hz, ih, ← hz]
    exact congrArg (fun a => predChain (fun _ => ordinaryGrid φ L) C k m x z * a)
      (prediction_reflected hg (hκ (k + m)) (hC (k + m)) Z z Y)

end SigmaModel.FieldObserved
