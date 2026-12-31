module

public import SigmaModel.Proofs.Exp.ResidualTerms.Inputs
public import SigmaModel.Proofs.Exp.ResidualTerms.PhysicalExpression
public import SigmaModel.Proofs.Exp.ResidualTerms.PrimitiveBudget
public import SigmaModel.Proofs.Exp.ResidualTerms.WindowIntegrability
public import SigmaModel.Proofs.Exp.ResidualTerms.RangeBounds

/-!
# The padded elementary windows and their absolute budgets (L1598–L1604)

Every entry pays its support coefficient price at its two endpoint blocks.
Both row and column budgets survive the restriction.
-/

public section

namespace SigmaModel.ResidualWalks

open Classical MeasureTheory
open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  {X : StepOn 𝕜 n G G'} (s : StepState n G G') (m : ℕ) (K : ℝ)
  (h : Inputs X m K) (hc : X.T.IsCoarse X.g X.T') (P : Finset G')

private theorem masked_transpose {I J : Type*} [DecidableEq I] (block : J → I)
    (A : Matrix J J ℝ) (R : Finset I) :
    (masked block A R)ᵀ = masked block Aᵀ R := by
  ext i j
  simp [masked, Finset.pair_comm]

theorem stateA_rows (q : ℝ) (hq : 1 ≤ q) :
    RowBound q (stateA X s h.grid hc P) (q ^ 2 * K) :=
  rowBound_masked hq _ _ (h.precision s P).1

theorem stateA_columns (q : ℝ) (hq : 1 ≤ q) :
    RowBound q (fun R => (stateA X s h.grid hc P R)ᵀ) (q ^ 2 * K) := by
  simp_rw [stateA, masked_transpose]
  exact rowBound_masked hq _ _ (h.precision s P).2

theorem stateC_rows (q : ℝ) (hq : 1 ≤ q) (v : ℝ) (hv : 0 ≤ v) :
    RowBound q (stateC X s h.grid hc P v) ((q ^ 2 * K) / (1 + v)) := by
  have hr := rowBound_masked hq (blockIn X s h.grid hc P)
    (fun i j => windowCov X.prec X.T.dist (X.free s.B s.m) X.range v i j)
    (h.windows s P v hv).1
  rw [← mul_div_assoc] at hr
  exact hr

theorem stateU_rows (q : ℝ) (hq : 1 ≤ q) (v : ℝ) (hv : 0 ≤ v) :
    RowBound q (stateU X s h.grid hc P v)
      ((q ^ 2 * K * Real.exp (-(X.M : ℝ) / K)) / (1 + v)) := by
  have hr := rowBound_masked hq (blockIn X s h.grid hc P)
    (fun i j => windowDefect X.prec X.T.dist (X.free s.B s.m) X.range v i j)
    (h.windows s P v hv).2.2.1
  rw [← mul_div_assoc, ← mul_assoc] at hr
  exact hr

theorem stateU_columns (q : ℝ) (hq : 1 ≤ q) (v : ℝ) (hv : 0 ≤ v) :
    RowBound q (fun R => (stateU X s h.grid hc P v R)ᵀ)
      ((q ^ 2 * K * Real.exp (-(X.M : ℝ) / K)) / (1 + v)) := by
  have hr := rowBound_masked hq (blockIn X s h.grid hc P)
    (Matrix.of fun j i => windowDefect X.prec X.T.dist (X.free s.B s.m) X.range v i j)
    (h.windows s P v hv).2.2.2
  rw [← mul_div_assoc, ← mul_assoc] at hr
  have he : (fun R => (stateU X s h.grid hc P v R)ᵀ) =
      masked (blockIn X s h.grid hc P) (Matrix.of fun j i =>
        windowDefect X.prec X.T.dist (X.free s.B s.m) X.range v i j) := by
    funext R
    exact masked_transpose _ _ _
  rw [he]
  exact hr

theorem stateU_unit (R : Finset P) :
    IsUnit (1 + stateU X s h.grid hc P 0 R) := by
  let S := Finset.univ.filter (fun i : X.freeIn s P => blockIn X s h.grid hc P i ∈ R)
  let e := freeInEquiv X s h.grid hc P R
  let U := Matrix.of fun x y : X.freeIn s (R.image Subtype.val) =>
    windowDefect X.prec X.T.dist (X.free s.B s.m) X.range 0 x y
  have hu : IsUnit (1 + U) := h.unit s (R.image Subtype.val)
  have hu' : IsUnit (1 + U.submatrix e.symm e.symm) := by
    have hh : 1 + U.submatrix e.symm e.symm = (1 + U).submatrix e.symm e.symm := by
      rw [← Matrix.submatrix_one_equiv e.symm]
      exact (congrArg (fun f => f e.symm e.symm) (Matrix.submatrix_add 1 U)).symm
    rw [hh, Matrix.isUnit_submatrix_equiv]
    exact hu
  change IsUnit (1 + masked (blockIn X s h.grid hc P)
    (Matrix.of fun i j => windowDefect X.prec X.T.dist (X.free s.B s.m) X.range 0 i j) R)
  rw [masked_defect X s h.grid hc P R 0]
  exact unit_one_add_pad S (U.submatrix e.symm e.symm) hu'

theorem stateC_measurable (R : Finset P) : Measurable (fun v => stateC X s h.grid hc P v R) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  by_cases hij : {blockIn X s h.grid hc P i, blockIn X s h.grid hc P j} ⊆ R
  · simpa [stateC, masked, hij] using windowCov_measurable X.prec X.T.dist
      (X.free s.B s.m) X.range i j
  · simp [stateC, masked, hij]

theorem stateU_measurable (R : Finset P) : Measurable (fun v => stateU X s h.grid hc P v R) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  by_cases hij : {blockIn X s h.grid hc P i, blockIn X s h.grid hc P j} ⊆ R
  · simpa [stateU, masked, hij] using windowDefect_measurable X.prec X.T.dist
      (X.free s.B s.m) X.range i j
  · simp [stateU, masked, hij]

end SigmaModel.ResidualWalks

