module

public import SigmaModel.Proofs.Exp.ResidualTerms.Contractions
public import SigmaModel.Statements.Exp.Terms

/-!
# Literal matrix form of the residual exponent (L1616–L1619)

Each scalar and tangent contribution is written as a matrix diagonal or row sum.
The formulas preserve the order and signs of the literal series in resAt.
-/

@[expose] public section

namespace SigmaModel.ResidualWalks

open Classical
open scoped Matrix

variable {J : Type} [Fintype J] [DecidableEq J] {n : ℕ}

noncomputable def scalar0 (U : ℝ → Matrix J J ℝ) (k : ℕ) : Matrix J J ℝ :=
  ((-1 : ℝ) ^ k / ((k : ℝ) + 1)) • U 0 ^ (k + 1)

noncomputable def scalar1 (C U : ℝ → Matrix J J ℝ) (v : ℝ) (k : ℕ) : Matrix J J ℝ :=
  C v * (-U v) ^ (k + 1)

noncomputable def traceDifference (H A C : Matrix J J ℝ) (T : J → Sph n)
    (k : ℕ) : Matrix J J ℝ :=
  ((-1 : ℝ) ^ k / (2 * ((k : ℝ) + 1))) •
    ((C * chordMat H T) ^ (k + 1) - (C * chordMat A T) ^ (k + 1))

noncomputable def tangentDifference (H A C : Matrix J J ℝ) (T : J → Sph n) (z : J → Amb n)
    (k : ℕ) : Matrix J J ℝ :=
  let D := tangentEntry H T z
  let D' := tangentEntry A T z
  D * ((-(C * chordMat H T)) ^ k * C) * Dᵀ -
    D' * ((-(C * chordMat A T)) ^ k * C) * D'ᵀ

noncomputable def residualEndpoint (b : ℝ) (H A C : Matrix J J ℝ) (T : J → Sph n)
    (z : J → Amb n) (x : J) : ℝ :=
  b / 2 * (∑ y, directEntry (H - A) z x y) -
    b / 2 * ∑' k : ℕ, ∑ y, tangentDifference H A C T z k x y

noncomputable def residualAt (b : ℝ) (C U : ℝ → Matrix J J ℝ) (H A : Matrix J J ℝ)
    (T : J → Sph n) (ξ μ : J → Amb n) (x : J) : ℝ :=
  ((n : ℝ) - 1) / 2 * ((∑' k : ℕ, scalar0 U k x x) +
    ∑' k : ℕ, ∫ v in Set.Ioi (0 : ℝ), scalar1 C U v k x x) +
      (∑' k : ℕ, traceDifference H A (C 0) T k x x) +
      (residualEndpoint b H A (C 0) T ξ x - residualEndpoint b H A (C 0) T μ x)

private theorem kerOne_eq_one {G : Type} (S : Finset G) [DecidableEq S] :
    Matrix.of (fun x y : S => kerOne (x : G) (y : G)) = 1 := by
  classical
  ext x y
  simp only [kerOne, Matrix.of_apply, Matrix.one_apply, Subtype.coe_inj]

theorem residualEndpoint_eq (b : ℝ) (H A C : Matrix J J ℝ) (T : J → Sph n)
    (z : J → Amb n) (x : J) :
    residualEndpoint b H A C T z x =
      b / 2 * (∑ y, (H - A) x y * inner ℝ (z x) (z y)) +
      ∑' k : ℕ, (tangentTerm b H C (chordMat H T) T z k x -
        tangentTerm b A C (chordMat A T) T z k x) := by
  have he (k : ℕ) :
      tangentTerm b H C (chordMat H T) T z k x -
        tangentTerm b A C (chordMat A T) T z k x =
          -(b / 2) * ∑ y, tangentDifference H A C T z k x y := by
    rw [tangentTerm_matrix, tangentTerm_matrix, ← mul_sub, ← Finset.sum_sub_distrib]
    simp only [tangentDifference, Matrix.sub_apply, mul_assoc]
  unfold residualEndpoint directEntry
  simp_rw [he]
  rw [tsum_mul_left]
  ring

variable {𝕜 : Type} [RCLike 𝕜] {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  (X : StepOn 𝕜 n G G') (s : StepState n G G') (R : Finset G')

theorem resAt_literal (x : X.freeIn s R) :
    let C := fun v => Matrix.of fun i j : X.freeIn s R =>
      windowCov X.prec X.T.dist (X.free s.B s.m) X.range v i j
    let U := fun v => Matrix.of fun i j : X.freeIn s R =>
      windowDefect X.prec X.T.dist (X.free s.B s.m) X.range v i j
    residualAt X.b C U (X.walkH s R) (X.walkA s R) (X.walkT s R)
      (fun i => X.coord s.V s.q i) (fun i => X.mu s i) x = X.resAt s R x := by
  classical
  intro C U
  unfold residualAt StepOn.resAt
  have hC : C 0 = X.walkC s R := by ext i j; rfl
  rw [hC, residualEndpoint_eq, residualEndpoint_eq]
  have hs₀ (k : ℕ) : scalar0 U k x x =
      (-1 : ℝ) ^ k / ((k : ℝ) + 1) *
        walkDiag (X.freeIn s R) kerOne
          (windowDefect X.prec X.T.dist (X.free s.B s.m) X.range 0) (k + 1) x := by
    simp only [scalar0, Matrix.smul_apply, smul_eq_mul, walkDiag, x.property, dite_true,
      kerOne_eq_one, one_mul]
    rfl
  have hs₁ (v : ℝ) (k : ℕ) : scalar1 C U v k x x =
      walkDiag (X.freeIn s R) (windowCov X.prec X.T.dist (X.free s.B s.m) X.range v)
        (fun i j => -windowDefect X.prec X.T.dist (X.free s.B s.m) X.range v i j) (k + 1) x := by
    simp only [scalar1, walkDiag, x.property, dite_true]
    rfl
  have ht (k : ℕ) :
      traceDifference (X.walkH s R) (X.walkA s R) (X.walkC s R) (X.walkT s R) k x x =
        traceTerm (X.walkC s R) (chordMat (X.walkH s R) (X.walkT s R)) k x -
        traceTerm (X.walkC s R) (chordMat (X.walkA s R) (X.walkT s R)) k x := by
    simp [traceDifference, traceTerm, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, mul_sub]
  simp_rw [hs₀, hs₁, ht]

end SigmaModel.ResidualWalks
