module

public import SigmaModel.Proofs.Pred.Prediction.Average
public import SigmaModel.Proofs.Pred.Prediction.RowProduct

/-! Periodization of prediction, precision and Schur kernels, P2:L2433, L3006. -/

public section

namespace SigmaModel.Pred.Prediction

open Compact ObsFold ObsTorus SpinCovarianceProof
open scoped Matrix

private theorem shift_eq (R : ℕ) (a : Lattice) : rectangleShift R R a = R • a := by
  funext j
  fin_cases j <;> rfl

private theorem invariant_square (g : Grid) {K : Lattice → Lattice → ℝ}
    (hK : PlanePeriodic g K) :
    (rectangleQuotient g.fine g.fine).Invariant (rectangleQuotient g.fine g.fine) K := by
  intro a x y
  change K (rectangleShift g.fine g.fine a + x) (rectangleShift g.fine g.fine a + y) = _
  rw [shift_eq,add_comm _ x,add_comm _ y,hK]

private theorem invariant_Q (g : Grid) (φ : ℝ → ℝ) :
    (rectangleQuotient g.coarse g.coarse).Invariant (rectangleQuotient g.fine g.fine)
      (g.liftQ φ) := by
  intro a Y x
  change g.liftQ φ (rectangleShift g.coarse g.coarse a + Y)
    (rectangleShift g.fine g.fine a + x) = _
  rw [shift_eq,shift_eq,add_comm _ Y,add_comm _ x,liftQ_covariant]

private theorem fold_matrix_mul {X Y Z : Type} [Fintype Y]
    (K : Matrix X Y ℝ) (J : Matrix Y Z ℝ) :
    kerMul K J = (K * J : Matrix X Z ℝ) := by
  funext x z
  simp [kerMul,Matrix.mul_apply,tsum_fintype]

private theorem fold_matrix_one {X : Type} [DecidableEq X] :
    (kerOne : X → X → ℝ) = (1 : Matrix X X ℝ) := by
  funext x y
  simp [kerOne,Matrix.one_apply]

/-- Exact algebraic identities for folded prediction kernels. -/
theorem fold_identities (g : Grid) {φ : ℝ → ℝ} (hφ : IsBump φ)
    (K G : Lattice → Lattice → ℝ) (hKp : PlanePeriodic g K) (hGp : PlanePeriodic g G)
    (hKb : AbsBound K) (hGb : AbsBound G) (hG : g.IsLiftInverse φ K G) :
    let K₀ := planeFold g.fine K
    let A := g.A φ K₀
    let T := Periods.square g.fine g.fine
    let T' := Periods.square g.coarse g.coarse
    planeFold g.fine G = g.C φ K₀ ∧
    foldKernel T.lift T'.proj (g.liftP φ G) = g.P φ K₀ ∧
    planeFold g.coarse (LiftSchur g φ G) = GridSchur g φ K₀ ∧
    g.C φ K₀ * A = 1 ∧ A * g.C φ K₀ = 1 ∧
    A * g.P φ K₀ = (g.Q φ).transpose := by
  dsimp only
  let T := rectangleQuotient g.fine g.fine
  let U := rectangleQuotient g.coarse g.coarse
  let Q := g.liftQ φ
  let A := g.liftA φ K
  let P := g.liftP φ G
  let K₀ := planeFold g.fine K
  have hQb : AbsBound Q := liftQ_abs g hφ
  have hQi : U.Invariant T Q := invariant_Q g φ
  have hGi : T.Invariant T G := invariant_square g hGp
  have hKi : T.Invariant T K := invariant_square g hKp
  have hAe : A = fun x y => K x y + kerMul (kerT Q) Q x y := liftA_eq g φ K
  have hAb : AbsBound A := hAe.symm ▸ hKb.add (hQb.transpose.mul hQb).2
  have hAi : T.Invariant T A := by
    rw [hAe]
    exact fun a x y => congrArg₂ (·+·) (hKi a x y) ((hQi.transpose.mul hQi) a x y)
  have hPe : P = kerMul G (kerT Q) := rfl
  have hPb : AbsBound P := hPe.symm ▸ (hGb.mul hQb.transpose).2
  have hPi : T.Invariant U P := hPe.symm ▸ hGi.mul hQi.transpose
  have hQtf : T.fold U (kerT Q) = (g.Q φ).transpose := fold_liftQ_transpose g φ
  have hQf : U.fold T Q = g.Q φ := by
    have h := U.fold_transpose T hQi
    rw [hQtf] at h
    funext Y x
    exact (congrFun (congrFun h x) Y).symm
  have hAf : T.fold T A = g.A φ K₀ := by
    rw [hAe,T.fold_add T hKb (hQb.transpose.mul hQb).2,
      T.fold_mul U T hQb.transpose hQb hQi, hQtf,hQf,fold_matrix_mul]
    rfl
  have hAG : kerMul A G = kerOne := by
    funext x y
    by_cases h : x = y <;> simpa [kerMul,kerOne,A,h] using (hG x y).1.tsum_eq
  have hGA : kerMul G A = kerOne := by
    funext x y
    by_cases h : x = y <;> simpa [kerMul,kerOne,A,h] using (hG x y).2.tsum_eq
  let D : Matrix g.X g.X ℝ := T.fold T G
  have hD : T.fold T G = D := rfl
  have hright : g.A φ K₀ * D = 1 := by
    have h := T.fold_mul T T hAb hGb hGi
    rw [hAG,T.fold_one,hAf,hD] at h
    ext x y
    by_cases he : x = y <;>
      simpa [kerMul,kerOne,Matrix.mul_apply,Matrix.one_apply,tsum_fintype,he] using
        (congrFun (congrFun h x) y).symm
  have hleft : D * g.A φ K₀ = 1 := by
    have h := T.fold_mul T T hGb hAb hAi
    rw [hGA,T.fold_one,hAf,hD] at h
    ext x y
    by_cases he : x = y <;>
      simpa [kerMul,kerOne,Matrix.mul_apply,Matrix.one_apply,tsum_fintype,he] using
        (congrFun (congrFun h x) y).symm
  have hDc : D = g.C φ K₀ := by
    unfold Grid.C
    exact (Matrix.inv_eq_left_inv hleft).symm
  have hCf : T.fold T G = g.C φ K₀ := hD.trans hDc
  have hPf : T.fold U P = g.P φ K₀ := by
    rw [hPe,T.fold_mul T U hGb hQb.transpose hQi.transpose,hCf,hQtf,fold_matrix_mul]
    rfl
  have hSf : U.fold U (LiftSchur g φ G) = GridSchur g φ K₀ := by
    change U.fold U (fun Y Z => kerOne Y Z - kerMul Q P Y Z) = _
    rw [U.fold_sub U absBound_one (hQb.mul hPb).2,U.fold_one,
      U.fold_mul T U hQb hPb hPi,hQf,hPf,fold_matrix_mul,fold_matrix_one]
    rfl
  rw [hDc] at hleft hright
  refine ⟨hCf,hPf,hSf,hleft,hright,?_⟩
  rw [Grid.P,← Matrix.mul_assoc,hright,Matrix.one_mul]

end SigmaModel.Pred.Prediction


