module

public import SigmaModel.Proofs.Exp.FreeGaussian.Contraction
public import SigmaModel.Proofs.Exp.FreeGaussian.Geometry
public import SigmaModel.Proofs.Exp.FreeGaussian.Series
public import SigmaModel.Statements.Exp.Terms
import SigmaModel.Proofs.Obs.TorusStep.SiteDist
import SigmaModel.Proofs.Obs.Window.Finite

/-! # Full-region matrix domain (L1244–L1248, L1598–L1634). -/

public section

open Matrix
open scoped Matrix Matrix.Norms.Operator

namespace SigmaModel.FreeGaussian

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] [Fintype G] [Fintype G']
  (X : StepOn 𝕜 n G G') (s : StepState n G G')

open Classical in
theorem full_contraction (K J : ℝ) (a ε e : ℝ) (hK : 1 ≤ K) (hJ : 1 ≤ J)
    (hε : 0 ≤ ε) (ha : 0 ≤ a) (he : 0 ≤ e) (he' : e ≤ 1 / 8)
    (hd : ∀ x y, 0 ≤ X.T.dist x y)
    (hsmall : a + K * ε ≤ 1 / 8)
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hC : (X.walkC s Finset.univ).PosDef) (hA : (X.walkA s Finset.univ).PosDef)
    (hU : let R : Finset G' := Finset.univ
      Bg.KernelBound (fun x y : X.freeIn s R => X.T.dist x y) J⁻¹
        (Matrix.of fun i j : X.freeIn s R =>
          windowDefect X.prec X.T.dist (X.free s.B s.m) X.range 0 i j) e e)
    (hBudget : let R : Finset G' := Finset.univ
      let T := X.walkT s R
      let abs := fun (D : Matrix (X.freeIn s R) (X.freeIn s R) ℝ) =>
        Matrix.of fun x y => |D x y| * Real.exp (X.T.dist x y / K)
      let A := abs (X.walkA s R)
      let C := abs (X.walkC s R)
      let U := abs (Matrix.of fun x y : X.freeIn s R =>
        windowDefect X.prec X.T.dist (X.free s.B s.m) X.range 0 x y)
      let W k := Matrix.of fun x y => (U ^ k * A) x y / 2 * ‖(T x : Amb n) - T y‖ ^ 2
      (∀ x y, Summable fun k => (U ^ k * A) x y) ∧
      (∀ x, ∑ y, (C * W 0) x y ≤ a) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ x, ∑ y, (C * W k) x y ≤ K * ε ^ k)) :
    (X.matC s.B s.m).PosDef ∧
      (Matrix.of (fun x y : X.free s.B s.m => X.prec x y)).PosDef ∧
      ‖X.matC s.B s.m * chordMat (Matrix.of fun x y : X.free s.B s.m => X.prec x y)
        (fun x => X.parent s.V x)‖ < 1 ∧
      ‖X.matC s.B s.m * radialError (X.matC s.B s.m) (fun x => X.parent s.V x)‖ < 1 := by
  let R : Finset G' := Finset.univ
  let A := X.walkA s R
  let C := X.walkC s R
  let T := X.walkT s R
  let U := Matrix.of fun x y : X.freeIn s R =>
    windowDefect X.prec X.T.dist (X.free s.B s.m) X.range 0 x y
  let abs (M : Matrix (X.freeIn s R) (X.freeIn s R) ℝ) :=
    Matrix.of fun x y => |M x y| * Real.exp (X.T.dist x y / K)
  have hrow (x : X.freeIn s R) : ∑ y, |U x y| ≤ e := by
    have h := (hU.1 x).2
    rw [tsum_fintype] at h
    refine (Finset.sum_le_sum fun y _ => ?_).trans h
    rw [Real.norm_eq_abs]
    exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp
      (mul_nonneg (inv_nonneg.mpr (by linarith)) (hd x y)))
  have hnU : ‖U‖ < 1 := (norm_le_rows U he hrow).trans_lt (he'.trans_lt (by norm_num))
  have hab (M : Matrix (X.freeIn s R) (X.freeIn s R) ℝ) (i j : X.freeIn s R) :
      |M i j| ≤ abs M i j := by
    exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp
      (div_nonneg (hd i j) (by linarith)))
  obtain ⟨hs, hzero, hpos⟩ := hBudget
  have hbound (flag : Bool) :
      ‖C * chordMat (if flag then (1 + U)⁻¹ * A else A) T‖ < 1 := by
    refine (norm_le_rows _ (by norm_num : (0 : ℝ) ≤ 1 / 4) ?_).trans_lt (by norm_num)
    exact contracted_rows A C U (abs A) (abs C) (abs U) T hnU (hab A) (hab C) (hab U)
      hK hε hsmall ha hs (by simpa only [pow_zero, one_mul] using hzero) hpos flag
  have h₀ := hbound false
  have h₁ := hbound true
  simp only [Bool.false_eq_true, ite_false, ite_true] at h₀ h₁
  let P (S : Finset G) : Prop :=
    let A := Matrix.of fun x y : S => X.prec x y
    let C := Matrix.of fun x y : S => X.covK s.B s.m x y
    let U := Matrix.of fun x y : S =>
      windowDefect X.prec X.T.dist (X.free s.B s.m) X.range 0 x y
    let T := fun x : S => X.parent s.V x
    C.PosDef ∧ A.PosDef ∧ ‖C * chordMat A T‖ < 1 ∧
      ‖C * chordMat ((1 + U)⁻¹ * A) T‖ < 1
  have hP : P (X.freeIn s Finset.univ) := ⟨hC, hA, h₀, h₁⟩
  rw [freeIn_univ X s hg hc] at hP
  obtain ⟨hC, hA, h₀, h₁⟩ := hP
  let E := X.free s.B s.m
  let A' := Matrix.of fun x y : E => X.prec x y
  let C' := X.matC s.B s.m
  have heq : (1 + Matrix.of (fun x y : E =>
      windowDefect X.prec X.T.dist E X.range 0 x y)) = A' * C' := by
    change 1 + ObsWindow.defectMatrix X.prec X.T.dist E X.range 0 = A' * C'
    rw [ObsWindow.defectMatrix_eq, ObsWindow.precision, zero_smul, add_zero]
    change 1 + (A' * C' - 1) = A' * C'
    abel
  have hh : (A' * C')⁻¹ * A' = C'⁻¹ := by
    symm
    apply Matrix.inv_eq_left_inv
    rw [mul_assoc]
    exact Matrix.nonsing_inv_mul (A' * C')
      ((Matrix.isUnit_iff_isUnit_det _).mp (hA.isUnit.mul hC.isUnit))
  change ‖C' * chordMat ((1 + Matrix.of (fun x y : E =>
    windowDefect X.prec X.T.dist E X.range 0 x y))⁻¹ * A')
      (fun x => X.parent s.V x)‖ < 1 at h₁
  rw [heq, hh] at h₁
  exact ⟨hC, hA, h₀, h₁⟩

end SigmaModel.FreeGaussian

