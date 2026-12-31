module

public import SigmaModel.Proofs.Exp.WeightFactor.UniformReadouts
public import SigmaModel.Proofs.Exp.WeightFactor.MatrixTerms
import Mathlib.Analysis.Normed.Module.FiniteDimension
import SigmaModel.Proofs.Bg.Gauss.Charts.MatrixBounds

/-! # Uniform perturbation of the closed-form matrix exponent (L7071–L7078). -/

public section

namespace SigmaModel.WeightFactor

open UniformJets Bg.ChartEstimates Set
open scoped Matrix Matrix.Norms.Operator Topology

variable {P E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type} [Fintype ι] [DecidableEq ι] {n r : ℕ} {d : P → ℝ}

private theorem scalar_pair (a : ℝ) :
    UniformJets r d (fun _ (_ : E) => a) (fun _ _ => a) :=
  UniformJets.of_common (norm_nonneg a) (fun _ => LiftFlatScore.JetAt.const r a 0)

private theorem scale_pair {f g : P → E → ℝ} (h : UniformJets r d f g) (a : ℝ) :
    UniformJets r d (fun p z => a*f p z) (fun p z => a*g p z) :=
  (scalar_pair a).mul h

theorem tangentEval_pair
    {b b' : P → E → ℝ} {H H' K K' : P → E → Matrix ι ι ℝ}
    {T T' v v' : P → E → ι → Amb n}
    (hb : UniformJets r d b b') (hH : UniformJets r d H H') (hK : UniformJets r d K K')
    (hT : ∀ i, UniformJets r d (fun p z => T p z i) (fun p z => T' p z i))
    (hv : ∀ i, UniformJets r d (fun p z => v p z i) (fun p z => v' p z i)) (x : ι) :
    UniformJets r d (fun p z => tangentEval (b p z) (H p z) (K p z) (T p z) (v p z) x)
      (fun p z => tangentEval (b' p z) (H' p z) (K' p z) (T' p z) (v' p z) x) := by
  have hTan i j : UniformJets r d (fun p z => tang (T p z i) (T p z j))
      (fun p z => tang (T' p z i) (T' p z j)) := by
    unfold tang
    exact (hT j).sub (((hT i).inner (hT j)).smul (hT i))
  have hF i j : UniformJets r d
      (fun p z => inner ℝ (H p z i j • tang (T p z i) (T p z j)) (v p z i))
      (fun p z => inner ℝ (H' p z i j • tang (T' p z i) (T' p z j)) (v' p z i)) :=
    ((hH.map (matrixEntry i j)).smul (hTan i j)).inner (hv i)
  unfold tangentEval
  have hsum : UniformJets r d
      (fun p z => ∑ y, ∑ w, ∑ w', K p z w w' *
        inner ℝ (H p z x w • tang (T p z x) (T p z w)) (v p z x) *
        inner ℝ (H p z y w' • tang (T p z y) (T p z w')) (v p z y))
      (fun p z => ∑ y, ∑ w, ∑ w', K' p z w w' *
        inner ℝ (H' p z x w • tang (T' p z x) (T' p z w)) (v' p z x) *
        inner ℝ (H' p z y w' • tang (T' p z y) (T' p z w')) (v' p z y)) :=
    UniformJets.sum Finset.univ (fun y _ =>
    UniformJets.sum Finset.univ (fun w _ => UniformJets.sum Finset.univ (fun w' _ =>
      ((hK.map (matrixEntry w w')).mul (hF x w)).mul (hF y w'))))
  have hm := (scale_pair hb (-1/2)).mul hsum
  convert hm using 1 <;> funext p z <;> ring

theorem chord_pair {H H' : P → E → Matrix ι ι ℝ} {T T' : P → E → ι → Amb n}
    (hd : ∀ p, 0 ≤ d p) (hH : UniformJets r d H H')
    (hT : ∀ i, UniformJets r d (fun p z => T p z i) (fun p z => T' p z i)) :
    UniformJets r d (fun p z => ambientChord (H p z) (T p z))
      (fun p z => ambientChord (H' p z) (T' p z)) := by
  apply UniformJets.matrix hd
  intro i j
  have H₁ : UniformJets r d (fun p z => -1/2*H p z i j) (fun p z => -1/2*H' p z i j) :=
    scale_pair (hH.map (matrixEntry i j)) (-1/2)
  have H₂ := ((hT i).sub (hT j)).normSq
  have H := H₁.mul H₂
  convert H using 1 <;> funext p z <;> simp only [ambientChord] <;> ring

private theorem matrix_product_pair {A A' B B' : P → E → Matrix ι ι ℝ}
    (hA : UniformJets r d A A') (hB : UniformJets r d B B') :
    UniformJets r d (fun p z => A p z * B p z) (fun p z => A' p z * B' p z) :=
  hA.bilinear hB (ContinuousLinearMap.mul ℝ (Matrix ι ι ℝ))

/-- The total trace and tangent series can be compared as smooth functions of finite matrix jets.
Only the matrix contraction domain is needed for the nonlinear readouts. -/
theorem matrixTotal_pair
    {b b' : P → E → ℝ} {H H' C C' : P → E → Matrix ι ι ℝ}
    {T T' v v' μ μ' : P → E → ι → Amb n}
    (hd : ∀ p, 0 ≤ d p) (hb : UniformJets r d b b')
    (hH : UniformJets r d H H') (hC : UniformJets r d C C')
    (hT : ∀ i, UniformJets r d (fun p z => T p z i) (fun p z => T' p z i))
    (hv : ∀ i, UniformJets r d (fun p z => v p z i) (fun p z => v' p z i))
    (hμ : ∀ i, UniformJets r d (fun p z => μ p z i) (fun p z => μ' p z i))
    (hQ : ∀ p, ‖C p 0 * ambientChord (H p 0) (T p 0)‖ ≤ 1/4)
    (hQ' : ∀ p, ‖C' p 0 * ambientChord (H' p 0) (T' p 0)‖ ≤ 1/4)
    (x : ι) :
    UniformJets r d (fun p z => matrixTotal (b p z) (H p z) (C p z) (T p z) (v p z) (μ p z) x)
      (fun p z => matrixTotal (b' p z) (H' p z) (C' p z) (T' p z) (v' p z) (μ' p z) x) := by
  let S := Metric.closedBall (0 : Matrix ι ι ℝ) (1/4)
  have hS : IsCompact S := isCompact_closedBall _ _
  have hconv : Convex ℝ S := convex_closedBall _ _
  have hsmall (Q : Matrix ι ι ℝ) (h : Q ∈ S) : ‖Q‖ < 1 := by
    have hh : ‖Q‖ ≤ 1/4 := by simpa [S,Metric.mem_closedBall,dist_eq_norm] using h
    linarith
  have hQ₀ p : C p 0*ambientChord (H p 0) (T p 0) ∈ S := by
    simpa [S,Metric.mem_closedBall,dist_eq_norm] using hQ p
  have hQ₁ p : C' p 0*ambientChord (H' p 0) (T' p 0) ∈ S := by
    simpa [S,Metric.mem_closedBall,dist_eq_norm] using hQ' p
  have hM := matrix_product_pair hC (chord_pair hd hH hT)
  have hLog := hM.compact_comp (fun Q => NormedSpace.log (1+Q)) S hS hconv
    (fun Q h => smooth_log_one_add Q (hsmall Q h) (r+1)) hQ₀ hQ₁
  have hInv := hM.compact_comp (fun Q => (1+Q)⁻¹) S hS hconv
    (fun Q h => smooth_inverse_one_add Q (hsmall Q h) (r+1)) hQ₀ hQ₁
  have hK := matrix_product_pair hInv hC
  have hLogEntry : UniformJets r d
      (fun p z => NormedSpace.log (1+C p z*ambientChord (H p z) (T p z)) x x)
      (fun p z => NormedSpace.log (1+C' p z*ambientChord (H' p z) (T' p z)) x x) :=
    hLog.map (matrixEntry x x)
  have h := (scale_pair hLogEntry (1/2)).add
    ((tangentEval_pair hb hH hK hT hv x).sub (tangentEval_pair hb hH hK hT hμ x))
  convert h using 1 <;> funext p z <;> simp only [matrixTotal] <;> ring

end SigmaModel.WeightFactor
