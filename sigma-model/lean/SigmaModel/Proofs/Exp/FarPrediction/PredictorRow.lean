module

public import SigmaModel.Proofs.Exp.FarPrediction.Geometry
public import SigmaModel.Proofs.Exp.FarPrediction.Moments
public import SigmaModel.Proofs.Exp.FarPrediction.PredictorSeries

/-! Absolute convergence of the folded predictor and its polynomial moments for
`FarPrediction` (L1395–L1402). -/

public section

namespace SigmaModel.FarPrediction

open scoped Matrix

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    {g : StepGrid} {T : Periods G} {T' : Periods G'}

/-- Exponential decay in centre distance gives every anchored moment after folding. -/
theorem predictor_moment {a : ℝ} (ha : 0 < a) (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : Lattice → Lattice → ℝ} {B : ℝ},
      g.IsLawful → ∀ (x : G) (o : G'), T'.proj (g.index (T.lift x)) = o →
      Summable (fun Y => Real.exp (a * (g.centreDist (T.lift x) Y / g.side)) *
        |A (T.lift x) Y|) →
      (∑' Y, Real.exp (a * (g.centreDist (T.lift x) Y / g.side)) * |A (T.lift x) Y|) ≤ B →
      Summable (fun Y => |foldKernel T.lift T'.proj A x Y| *
        (1 + (T'.graphDist Y o : ℝ)) ^ d) ∧
      (∑' Y, |foldKernel T.lift T'.proj A x Y| *
        (1 + (T'.graphDist Y o : ℝ)) ^ d) ≤ C * B := by
  obtain ⟨C, hC, h⟩ := moment_row (I := Lattice) ha d
  refine ⟨9 ^ d * C, by positivity, ?_⟩
  intro A B hg x o hx hs hB
  let t (Y : Lattice) := g.centreDist (T.lift x) Y / g.side
  let f (Y : Lattice) := A (T.lift x) Y
  let w (Y : G') := (1 + (T'.graphDist Y o : ℝ)) ^ d
  have ht (Y : Lattice) : 0 ≤ t Y := by dsimp [t, StepGrid.centreDist]; positivity
  have hsum := h f t B ht hs hB
  have hbase : Summable (fun Y => |f Y|) := hs.of_nonneg_of_le (fun Y => abs_nonneg _) fun Y =>
    le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (mul_nonneg ha.le (ht Y)))
  have hw (Y : G') : 0 ≤ w Y := by dsimp [w]; positivity
  have hb (Y : Lattice) : |f Y| * w (T'.proj Y) ≤ 9 ^ d * (|f Y| * (1 + t Y) ^ d) := by
    have hdist := graphDist_pred_bound hg hx Y
    have hle : 1 + (T'.graphDist (T'.proj Y) o : ℝ) ≤ 9 * (1 + t Y) := by
      change (T'.graphDist (T'.proj Y) o : ℝ) ≤ 8 * (1 + t Y) at hdist
      linarith [ht Y]
    have hpow := pow_le_pow_left₀ (by positivity :
      0 ≤ 1 + (T'.graphDist (T'.proj Y) o : ℝ)) hle d
    calc
      _ ≤ |f Y| * (9 * (1 + t Y)) ^ d :=
        mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
      _ = _ := by rw [mul_pow]; ring
  have hmajor := hsum.1.mul_left (9 ^ d)
  have hweighted := hmajor.of_nonneg_of_le (fun Y => mul_nonneg (abs_nonneg _) (hw _)) hb
  obtain ⟨hfold, hfold'⟩ := fold_moments T'.proj hw hbase hweighted
  refine ⟨hfold, hfold'.trans ((hweighted.tsum_le_tsum hb hmajor).trans ?_)⟩
  rw [tsum_mul_left, mul_assoc]
  exact mul_le_mul_of_nonneg_left hsum.2 (by positivity)

end SigmaModel.FarPrediction
