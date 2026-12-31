module

public import SigmaModel.Proofs.Exp.FreeGaussian.Grouping
public import SigmaModel.Proofs.Exp.FreeGaussian.Series
public import SigmaModel.Proofs.Exp.FreeGaussian.Geometry
import SigmaModel.Proofs.Obs.Gaussian.Coordinates
import SigmaModel.Proofs.Obs.Window.Finite

/-! # Full matrix correction (L1171–L1175, L1457–L1463, L1499). -/

public section

open MeasureTheory Matrix
open scoped Matrix Matrix.Norms.Operator

namespace SigmaModel.FreeGaussian

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] [Fintype G] [Fintype G']
  (X : StepOn 𝕜 n G G') (m : Finset (Mark G G')) (V : Config G' n)

open Classical in
omit [Fintype G] [Fintype G'] in
private theorem mu_tangent (s : StepState n G G') (x : X.free s.B s.m) :
    X.mu s x ∈ Bg.SpinTangent (X.parent s.V x) := by
  rw [StepOn.mu, dite_eq_left x.property]
  unfold tangentMean
  exact Submodule.neg_mem _ (GaussianCoordinates.tang_mem _ _)


open Classical in
noncomputable def windowTerm (E : Finset G) (x : G) : ℝ :=
  ((n : ℝ) - 1) / 2 *
    ((∑' j : ℕ, (-1 : ℝ) ^ j / (j + 1) *
      walkDiag E kerOne (windowDefect X.prec X.T.dist E X.range 0) (j + 1) x) +
     ∑' j : ℕ, ∫ v in Set.Ioi (0 : ℝ), walkDiag E
       (windowCov X.prec X.T.dist E X.range v)
       (fun x y => -windowDefect X.prec X.T.dist E X.range v x y) (j + 1) x)

open Classical in
omit [Fintype G] [Fintype G'] in
private theorem window_summation (B : Finset G') (m : Finset (Mark G G')) (c : ℝ)
    (hlog : let E := X.free B m
      let C := windowCov X.prec X.T.dist E X.range
      let U := windowDefect X.prec X.T.dist E X.range
      c = ∑ x ∈ E, (windowLog X.prec X.T.dist E X.range x +
        ∑' j : ℕ, (-1 : ℝ) ^ j / (j + 1) * walkDiag E kerOne (U 0) (j + 1) x +
        ∑' j : ℕ, ∫ v in Set.Ioi (0 : ℝ), walkDiag E (C v) (fun x y => -U v x y) (j + 1) x)) :
    ∑ x : X.free B m, windowTerm X (X.free B m) x =
      ((n : ℝ) - 1) / 2 * c - ∑ x ∈ X.free B m, X.nu B m x := by
  classical
  rw [Finset.sum_coe_sort (X.free B m) (windowTerm X (X.free B m))]
  unfold windowTerm StepOn.nu
  dsimp only at hlog
  rw [hlog]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring


open Classical in
private noncomputable def sumExplicit (s : StepState n G G') (S : Finset G) : ℝ :=
  let E := X.free s.B s.m
  let A := Matrix.of fun x y : S => X.prec x y
  let C := Matrix.of fun x y : S => windowCov X.prec X.T.dist E X.range 0 x y
  let U := Matrix.of fun x y : S => windowDefect X.prec X.T.dist E X.range 0 x y
  let H := (1 + U)⁻¹ * A
  let T := fun x : S => X.parent s.V x
  let z := fun x : S => X.coord s.V s.q x
  let μ := fun x : S => X.mu s x
  let na := chordMat A T
  let nh := chordMat H T
  let t (J N : Matrix S S ℝ) (v : S → Amb n) j x := tangentTerm X.b J C N T v j x
  let f j x := traceTerm C na j x + (t A na z j x - t A na μ j x)
  let w (x : S) := ((n : ℝ) - 1) / 2 *
    ((∑' j : ℕ, (-1 : ℝ) ^ j / (j + 1) *
      walkDiag S kerOne (windowDefect X.prec X.T.dist E X.range 0) (j + 1) x) +
     ∑' j : ℕ, ∫ v in Set.Ioi (0 : ℝ), walkDiag S
       (windowCov X.prec X.T.dist E X.range v)
       (fun x y => -windowDefect X.prec X.T.dist E X.range v x y) (j + 1) x)
  let g (v : S → Amb n) (x : S) := X.b / 2 * ∑ y, (H - A) x y * inner ℝ (v x) (v y)
  ∑ x, (f 0 x + f 1 x + (∑' j, f (j + 2) x) +
    (w x + (∑' j, (traceTerm C nh j x - traceTerm C na j x)) +
      ((g z x + ∑' j, (t H nh z j x - t A na z j x)) -
        (g μ x + ∑' j, (t H nh μ j x - t A na μ j x)))))

omit [Fintype G] [Fintype G'] in
private theorem sumExplicit_eq (s : StepState n G G') (R : Finset G') :
    (∑ x : X.freeIn s R, (X.matAt s R 0 x + X.matAt s R 1 x +
      (∑' j, X.matAt s R (j + 2) x) + X.resAt s R x)) =
        sumExplicit X s (X.freeIn s R) := rfl

open Classical in
theorem correction (q : Config G n) (hg : X.g.IsLawful)
    (hc : X.T.IsCoarse X.g X.T')
    (hgram : (X.matD Finset.univ m)ᵀ * X.matD Finset.univ m =
      Matrix.of (fun x y : X.free Finset.univ m => X.prec x y))
    (hC : (X.matC Finset.univ m).PosDef)
    (hAp : ((X.matD Finset.univ m)ᵀ * X.matD Finset.univ m).PosDef)
    (hA : ‖X.matC Finset.univ m * chordMat
      ((X.matD Finset.univ m)ᵀ * X.matD Finset.univ m) (fun x => X.parent V x)‖ < 1)
    (hH : ‖X.matC Finset.univ m * radialError (X.matC Finset.univ m)
      (fun x => X.parent V x)‖ < 1)
    (hlog : let E := X.free Finset.univ m
      let C := windowCov X.prec X.T.dist E X.range
      let U := windowDefect X.prec X.T.dist E X.range
      Real.log (X.matC Finset.univ m).det = ∑ x ∈ E, (windowLog X.prec X.T.dist E X.range x +
        ∑' j : ℕ, (-1 : ℝ) ^ j / (j + 1) * walkDiag E kerOne (U 0) (j + 1) x +
        ∑' j : ℕ, ∫ v in Set.Ioi (0 : ℝ), walkDiag E (C v) (fun x y => -U v x y) (j + 1) x)) :
    let s : StepState n G G' := ⟨Finset.univ, m, V, q⟩
    let E := X.free s.B s.m
    let C := X.matC s.B s.m
    let D := X.matD s.B s.m
    let T := fun x : E => X.parent V x
    let z := fun x : E => X.coord V q x
    let μ := fun x : E => X.mu s x
    X.total s {.mat 0, .mat 1, .mat 2, .res} =
      ((((n : ℝ) - 1) / 2 * Real.log C.det - ∑ x ∈ E, X.nu s.B s.m x +
      Real.log (1 + C * radialError C T).det / 2 +
      X.b / 2 * (fieldForm (tangentError D C T) z -
        fieldForm (tangentError D C T) μ) : ℝ) : 𝕜) := by
  intro s E C D T z μ
  have hz (x : E) : z x ∈ Bg.SpinTangent (T x) := GaussianCoordinates.tang_mem _ _
  have hm (x : E) : μ x ∈ Bg.SpinTangent (T x) := mu_tangent X s x
  let A := Dᵀ * D
  let H := C⁻¹
  let U := Matrix.of fun x y : E => windowDefect X.prec X.T.dist E X.range 0 x y
  have hU : 1 + U = A * C := by
    change 1 + ObsWindow.defectMatrix X.prec X.T.dist E X.range 0 = A * C
    rw [ObsWindow.defectMatrix_eq, ObsWindow.precision, zero_smul, add_zero]
    change 1 + (Matrix.of (fun x y : E => X.prec x y) * C - 1) = A * C
    rw [← hgram]
    abel
  have hwH : (1 + U)⁻¹ * A = H := by
    symm
    apply Matrix.inv_eq_left_inv
    rw [mul_assoc, ← hU]
    exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (hU.symm ▸ hAp.isUnit.mul hC.isUnit))
  rw [total_matrix_eq, sumExplicit_eq, freeIn_univ X s hg hc]
  unfold sumExplicit
  dsimp only
  rw [← hgram]
  have hH' : (1 + Matrix.of (fun x y : E =>
      windowDefect X.prec X.T.dist E X.range 0 x y))⁻¹ * (Dᵀ * D) = C⁻¹ := hwH
  rw [hH']
  apply congrArg RCLike.ofReal
  let w (x : E) := windowTerm X E x
  have h := full_matrix_sum X.b D C T (fun x => ⟨z x, hz x⟩) (fun x => ⟨μ x, hm x⟩)
    w hC hA hH
  dsimp only at h
  rw [show ∑ x : E, w x = _ from window_summation X Finset.univ m (Real.log C.det) hlog] at h
  exact h

end SigmaModel.FreeGaussian






