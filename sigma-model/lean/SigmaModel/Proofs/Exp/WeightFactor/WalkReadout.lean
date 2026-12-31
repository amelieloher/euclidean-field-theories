module

public import SigmaModel.Proofs.Exp.WeightFactor.MatrixTerms
public import SigmaModel.Proofs.Exp.WeightFactor.WalkDomain

/-! # Ordinary and residual exponent readouts on the retained block set (L7071–L7078). -/

public section

namespace SigmaModel.WeightFactor

open Classical MeasureTheory
open scoped Matrix Matrix.Norms.Operator

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']
    (X : StepOn 𝕜 n G G') (s : StepState n G G') (R : Finset G')

local notation "C" => X.walkC s R
local notation "A" => X.walkA s R
local notation "H" => X.walkH s R
local notation "T" => X.walkT s R
local notation "ξ" => (fun x : X.freeIn s R => X.coord s.V s.q x)
local notation "μ" => (fun x : X.freeIn s R => X.mu s x)

theorem matAt_readout (j : ℕ) (x : X.freeIn s R) :
    X.matAt s R j x = matrixPartial X.b A C (fun i => (T i : Amb n)) ξ μ x j :=
  (matrixPartial_eq X.b A C T ξ μ x j).symm

theorem matTail_readout (x : X.freeIn s R) (h : ‖C*chordMat A T‖ < 1) :
    (∑' j, X.matAt s R (j+2) x) =
      matrixTotal X.b A C (fun i => (T i : Amb n)) ξ μ x -
        matrixPartial X.b A C (fun i => (T i : Amb n)) ξ μ x 0 -
        matrixPartial X.b A C (fun i => (T i : Amb n)) ξ μ x 1 := by
  simp_rw [matAt_readout]
  exact matrixTail_eq X.b A C T ξ μ x h

/-- Scalar window terms have no spin arguments. -/
@[expose] noncomputable def residualScalar (x : X.freeIn s R) : ℝ :=
  let E := X.free s.B s.m
  let CW := fun v => windowCov X.prec X.T.dist E X.range v
  let U := fun v => windowDefect X.prec X.T.dist E X.range v
  ((n : ℝ)-1)/2 *
    ((∑' j : ℕ, (-1 : ℝ)^j / (j+1) * walkDiag (X.freeIn s R) kerOne (U 0) (j+1) x) +
      ∑' j : ℕ, ∫ v in Set.Ioi (0:ℝ),
        walkDiag (X.freeIn s R) (CW v) (fun x y => -U v x y) (j+1) x)

/-- The direct precision difference in the residual exponent. -/
@[expose] noncomputable def residualDirect (v : X.freeIn s R → Amb n) (x : X.freeIn s R) : ℝ :=
  X.b/2 * ∑ y, (H-A) x y * inner ℝ (v x) (v y)

open Classical in
/-- All spin-dependent residual terms are differences of two finite matrix readouts
and two direct quadratic forms. -/
theorem resAt_readout (x : X.freeIn s R)
    (hA : ‖C*chordMat A T‖ < 1) (hH : ‖C*chordMat H T‖ < 1) :
    X.resAt s R x = residualScalar X s R x +
      (matrixTotal X.b H C (fun i => (T i : Amb n)) ξ μ x -
        matrixTotal X.b A C (fun i => (T i : Amb n)) ξ μ x) +
      (residualDirect X s R ξ x-residualDirect X s R μ x) := by
  let NA := chordMat A T
  let NH := chordMat H T
  have hTr : (∑' j, (traceTerm C NH j x-traceTerm C NA j x)) =
      NormedSpace.log (1+C*NH) x x/2 - NormedSpace.log (1+C*NA) x x/2 := by
    rw [(traceTerm_sum C NH hH x).summable.tsum_sub (traceTerm_sum C NA hA x).summable,
      (traceTerm_sum C NH hH x).tsum_eq,(traceTerm_sum C NA hA x).tsum_eq]
  have hTang (v : X.freeIn s R → Amb n) :
      (∑' j, (tangentTerm X.b H C NH T v j x-tangentTerm X.b A C NA T v j x)) =
      tangentEval X.b H ((1+C*NH)⁻¹*C) (fun i => (T i : Amb n)) v x -
        tangentEval X.b A ((1+C*NA)⁻¹*C) (fun i => (T i : Amb n)) v x := by
    rw [(tangentTerm_summable X.b H C NH T v x hH).tsum_sub
        (tangentTerm_summable X.b A C NA T v x hA),
      tangentTerm_sum X.b H C NH T v x hH,tangentTerm_sum X.b A C NA T v x hA]
  have heA : ambientChord A (fun i => (T i : Amb n)) = NA := rfl
  have heH : ambientChord H (fun i => (T i : Amb n)) = NH := rfl
  unfold StepOn.resAt residualScalar residualDirect matrixTotal
  dsimp only
  rw [heA,heH,hTr,hTang ξ,hTang μ]
  ring

end SigmaModel.WeightFactor
