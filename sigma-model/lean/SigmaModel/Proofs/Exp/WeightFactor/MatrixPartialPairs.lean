module

public import SigmaModel.Proofs.Exp.WeightFactor.MatrixPairs
import SigmaModel.Proofs.Bg.Gauss.Charts.MatrixBounds

/-! # Uniform jet comparison of a fixed matrix insertion (L7071–L7078). -/

public section

namespace SigmaModel.WeightFactor

open UniformJets Bg.ChartEstimates
open scoped Matrix Matrix.Norms.Operator

variable {P E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type} [Fintype ι] [DecidableEq ι] {n r : ℕ} {d : P → ℝ}

private theorem matrix_power_pair {A A' : P → E → Matrix ι ι ℝ}
    (hA : UniformJets r d A A') (k : ℕ) :
    UniformJets r d (fun p z => (A p z)^k) (fun p z => (A' p z)^k) := by
  induction k with
  | zero =>
    simp only [pow_zero]
    exact UniformJets.of_common (norm_nonneg (1:Matrix ι ι ℝ)) (fun _ =>
      LiftFlatScore.JetAt.const r (1:Matrix ι ι ℝ) 0)
  | succ k ih =>
    simpa only [pow_succ,ContinuousLinearMap.mul_apply'] using
      ih.bilinear hA (ContinuousLinearMap.mul ℝ (Matrix ι ι ℝ))

/-- A finite insertion retains a uniform difference modulus without a convergence hypothesis. -/
theorem matrixPartial_pair
    {b b' : P → E → ℝ} {H H' C C' : P → E → Matrix ι ι ℝ}
    {T T' v v' μ μ' : P → E → ι → Amb n}
    (hd : ∀ p, 0 ≤ d p) (hb : UniformJets r d b b')
    (hH : UniformJets r d H H') (hC : UniformJets r d C C')
    (hT : ∀ i, UniformJets r d (fun p z => T p z i) (fun p z => T' p z i))
    (hv : ∀ i, UniformJets r d (fun p z => v p z i) (fun p z => v' p z i))
    (hμ : ∀ i, UniformJets r d (fun p z => μ p z i) (fun p z => μ' p z i)) (x : ι) (k : ℕ) :
    UniformJets r d
      (fun p z => matrixPartial (b p z) (H p z) (C p z) (T p z) (v p z) (μ p z) x k)
      (fun p z => matrixPartial (b' p z) (H' p z) (C' p z) (T' p z) (v' p z) (μ' p z) x k) := by
  have hN := chord_pair hd hH hT
  have hQ := hC.bilinear hN (ContinuousLinearMap.mul ℝ (Matrix ι ι ℝ))
  have hZ : UniformJets r d (fun _ (_ : E) => (0:Matrix ι ι ℝ)) (fun _ _ => 0) :=
    UniformJets.of_common (B := 0) le_rfl (fun _ => by
      simpa only [norm_zero] using LiftFlatScore.JetAt.const r (0:Matrix ι ι ℝ) (0:E))
  have hQ' : UniformJets r d (fun p z => -(C p z*ambientChord (H p z) (T p z)))
      (fun p z => -(C' p z*ambientChord (H' p z) (T' p z))) := by
    simpa only [zero_sub,ContinuousLinearMap.mul_apply'] using hZ.sub hQ
  have hK := (matrix_power_pair hQ' k).bilinear hC (ContinuousLinearMap.mul ℝ (Matrix ι ι ℝ))
  let a : ℝ := (-1)^k / (2*(k+1))
  have ha : UniformJets r d (fun _ (_ : E) => a) (fun _ _ => a) :=
    UniformJets.of_common (norm_nonneg _) (fun p => LiftFlatScore.JetAt.const r a 0)
  have hTr : UniformJets r d
      (fun p z => ((C p z*ambientChord (H p z) (T p z))^(k+1)) x x)
      (fun p z => ((C' p z*ambientChord (H' p z) (T' p z))^(k+1)) x x) :=
    (matrix_power_pair hQ (k+1)).map (matrixEntry x x)
  have H := (ha.mul hTr).add
    ((tangentEval_pair hb hH hK hT hv x).sub (tangentEval_pair hb hH hK hT hμ x))
  simpa only [matrixPartial,traceTerm,a,ContinuousLinearMap.mul_apply'] using H

end SigmaModel.WeightFactor

