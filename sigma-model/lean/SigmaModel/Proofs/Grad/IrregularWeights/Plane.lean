module

public import SigmaModel.Statements.Grad.Weights
public import SigmaModel.Proofs.Pred.Distance.PlaneGeometry
public import SigmaModel.Proofs.Pred.FinitePrecision.GridGeometry
public import SigmaModel.Proofs.Pred.ShortestLift.Bounds

/-!
# Plane kernels of the weight recursion
General facts used by `GradIrregularWeights` (P2:L3249–3297): exponential sums over the fine
sites of a cut grid, and symmetry and periodicity of the plane push `L⁻² Pᵀ W P`.
-/

public section

namespace SigmaModel.GradIrregularWeights

open Compact SigmaModel.Grad SigmaModel.Pred

/-- The exponential of the coarse distance to a fixed block is summable over the fine sites. -/
theorem summable_exp_liftIndex (g : Grid) (hg : g.Legal) {a : ℝ} (ha : 0 < a) (Y : Lattice) :
    Summable (fun x : Lattice => Real.exp (-a * stepNorm (g.liftIndex x - Y))) := by
  have hL : (0 : ℝ) < g.L + 1 := by positivity
  have h0 : g.liftIndex 0 = 0 := by
    funext j
    simp [Grid.liftIndex, Grid.liftAxis, axisIndex]
  have hs := (ShortestLift.summable_stepNorm_exp (div_pos ha hL)).mul_left
    (Real.exp (a * (stepNorm Y + 2)))
  refine hs.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun x => ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have h := (Pred.Distance.liftIndex_bounds g hg x 0).2
  rw [h0, sub_zero, sub_zero] at h
  have htri : stepNorm (g.liftIndex x) ≤ stepNorm (g.liftIndex x - Y) + stepNorm Y := by
    simp only [stepNorm, Pi.sub_apply]
    omega
  have htri' : (stepNorm (g.liftIndex x) : ℝ) ≤
      stepNorm (g.liftIndex x - Y) + stepNorm Y := by exact_mod_cast htri
  have hx : (stepNorm x : ℝ) / (g.L + 1) ≤
      stepNorm (g.liftIndex x - Y) + stepNorm Y + 2 := by
    rw [div_le_iff₀ hL, mul_comm]
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith) hL.le)
  have := mul_le_mul_of_nonneg_left hx ha.le
  have he : -(a / (g.L + 1)) * (stepNorm x : ℝ) = -(a * ((stepNorm x : ℝ) / (g.L + 1))) := by
    ring
  rw [he]
  linarith

/-- A two-sided kernel product is one sum over pairs when the double sum converges. -/
theorem kerMul_two_sided {α β : Type*} (P : α → β → ℝ) (W : α → α → ℝ) (Y Z : β)
    (hs : Summable (fun p : α × α => P p.1 Y * W p.1 p.2 * P p.2 Z)) :
    kerMul (kerMul (kerT P) W) P Y Z = ∑' p : α × α, P p.1 Y * W p.1 p.2 * P p.2 Z := by
  have h : Summable (Function.uncurry fun x y => P x Y * W x y * P y Z) := hs
  rw [hs.tsum_prod, ← h.tsum_comm]
  exact tsum_congr fun y => tsum_mul_right.symm

/-- The two-sided product of a symmetric kernel is symmetric when the double sum converges. -/
theorem kerMul_two_sided_symm {α β : Type*} (P : α → β → ℝ) (W : α → α → ℝ)
    (hW : ∀ x y, W x y = W y x)
    (hs : ∀ Y Z, Summable (fun p : α × α => P p.1 Y * W p.1 p.2 * P p.2 Z)) (Y Z : β) :
    kerMul (kerMul (kerT P) W) P Y Z = kerMul (kerMul (kerT P) W) P Z Y := by
  rw [kerMul_two_sided P W Y Z (hs Y Z), kerMul_two_sided P W Z Y (hs Z Y),
    ← (Equiv.prodComm α α).tsum_eq (fun p : α × α => P p.1 Z * W p.1 p.2 * P p.2 Y)]
  refine tsum_congr fun p => ?_
  change P p.1 Y * W p.1 p.2 * P p.2 Z = P p.2 Z * W p.2 p.1 * P p.1 Y
  rw [hW p.2 p.1]
  ring

/-- The plane push of a symmetric kernel is symmetric when the double sum converges. -/
theorem planeWeightPush_symm (L : ℕ) (P W : Lattice → Lattice → ℝ)
    (hW : ∀ x y, W x y = W y x)
    (hs : ∀ Y Z, Summable (fun p : Lattice × Lattice => P p.1 Y * W p.1 p.2 * P p.2 Z))
    (Y Z : Lattice) : planeWeightPush L P W Y Z = planeWeightPush L P W Z Y :=
  congrArg ((L : ℝ)⁻¹ ^ 2 * ·) (kerMul_two_sided_symm P W hW hs Y Z)

/-- The double sum of the plane push converges for exponentially localised kernels. -/
theorem summable_push_terms (g : Grid) (hg : g.Legal) {a s B M : ℝ} (ha : 0 < a) (hs : 0 < s)
    (P W : Lattice → Lattice → ℝ)
    (hP : ∀ x Y, |P x Y| ≤ B * Real.exp (-a * stepNorm (g.liftIndex x - Y)))
    (hW : ∀ x y, |W x y| ≤ M * Real.exp (-s * stepNorm (x - y))) (Y Z : Lattice) :
    Summable (fun p : Lattice × Lattice => P p.1 Y * W p.1 p.2 * P p.2 Z) := by
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hP 0 0)) (Real.exp_pos _)
  have hM : 0 ≤ M := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hW 0 0)) (Real.exp_pos _)
  have hprod : Summable (fun q : Lattice × Lattice =>
      Real.exp (-a * stepNorm (g.liftIndex q.1 - Y)) * Real.exp (-s * stepNorm q.2)) :=
    (summable_exp_liftIndex g hg ha Y).mul_of_nonneg (ShortestLift.summable_stepNorm_exp hs)
      (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  let e : Lattice × Lattice ≃ Lattice × Lattice :=
    { toFun := fun p => (p.1, p.1 - p.2)
      invFun := fun q => (q.1, q.1 - q.2)
      left_inv := fun p => by simp
      right_inv := fun q => by simp }
  have h := (e.summable_iff.mpr hprod).mul_left (B * M * B)
  refine Summable.of_norm_bounded h fun p => ?_
  have h2 : |P p.2 Z| ≤ B :=
    (hP p.2 Z).trans (mul_le_of_le_one_right hB (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (Nat.cast_nonneg _))))
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  refine (mul_le_mul (mul_le_mul (hP p.1 Y) (hW p.1 p.2) (abs_nonneg _) (by positivity)) h2
    (abs_nonneg _) (by positivity)).trans_eq ?_
  change _ = B * M * B * (Real.exp (-a * stepNorm (g.liftIndex p.1 - Y)) *
    Real.exp (-s * stepNorm (p.1 - p.2)))
  ring

/-- The plane push turns fine periodicity into coarse periodicity. -/
theorem planeWeightPush_shift (L : ℕ) (P W : Lattice → Lattice → ℝ) (u v : Lattice)
    (hP : ∀ x Y, P (x + u) (Y + v) = P x Y) (hW : ∀ x y, W (x + u) (y + u) = W x y)
    (Y Z : Lattice) : planeWeightPush L P W (Y + v) (Z + v) = planeWeightPush L P W Y Z := by
  unfold planeWeightPush kerMul kerT
  congr 1
  rw [← (Equiv.addRight u).tsum_eq]
  refine tsum_congr fun y => ?_
  rw [Equiv.coe_addRight, hP]
  congr 1
  rw [← (Equiv.addRight u).tsum_eq]
  refine tsum_congr fun x => ?_
  rw [Equiv.coe_addRight, hP, hW]

/-- The lifted prediction of a periodic covariance commutes with the periods of the grid. -/
theorem liftP_shift (g : Grid) (φ : ℝ → ℝ) (C : Lattice → Lattice → ℝ)
    (hC : PlanePeriodic g C) (x Y z : Lattice) :
    g.liftP φ C (x + g.fine • z) (Y + g.coarse • z) = g.liftP φ C x Y := by
  unfold Grid.liftP
  rw [← (Equiv.addRight (g.fine • z)).tsum_eq]
  refine tsum_congr fun y => ?_
  rw [Equiv.coe_addRight, hC, PredFinite.liftQ_shift]

end SigmaModel.GradIrregularWeights

end
