module

public import SigmaModel.Proofs.Exp.FarPrediction.RotationSeries
public import SigmaModel.Statements.Exp.Prediction
import Mathlib.Analysis.Calculus.SmoothSeries

/-! Smoothness and derivatives of the full predictor in `FarPrediction` (L1385–L1402). -/

public section

namespace SigmaModel.FarPrediction

open scoped Matrix

/-- The full predictor can be differentiated under its absolutely convergent series whenever
all polynomial moments of its row are summable. -/
theorem predictor_smooth {I : Type} {n r m : ℕ} {a w : I → ℝ}
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ k : ℕ, Summable fun i => |a i| * w i ^ k)
    (A : Fin m → I → Skew n) (V : Config I n)
    (hA : ∀ i j v, ‖Matrix.toEuclideanLin (A j i : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
      w i * ‖v‖) :
    ContDiff ℝ r (fun z => ∑' i, a i • (rotateSpins A z V i : Amb n)) := by
  obtain ⟨C, hC, h⟩ := rotated_spin_bound n r
  let f (i : I) (z : Fin m → ℝ) := a i • (rotateSpins A z V i : Amb n)
  let b (k : ℕ) (i : I) := (C * m) ^ k * (|a i| * w i ^ k)
  have hs (i : I) : ContDiff ℝ r (f i) := (h A V i).1.const_smul _
  have hb (k : ℕ) : Summable (b k) := (ha k).mul_left _
  have hbound (k : ℕ) (i : I) (z : Fin m → ℝ) (hk : (k : ℕ∞) ≤ r) :
      ‖iteratedFDeriv ℝ k (f i) z‖ ≤ b k i := by
    have hk' : k ≤ r := by exact_mod_cast hk
    rw [show f i = a i • (fun z => (rotateSpins A z V i : Amb n)) from rfl,
      iteratedFDeriv_const_smul_apply ((h A V i).1.contDiffAt.of_le (by exact_mod_cast hk')),
      norm_smul, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left ((h A V i).2 (w i) (hw i) (hA i) z k hk')
      (abs_nonneg _)).trans_eq ?_
    rw [mul_pow]
    unfold b
    ring
  exact contDiff_tsum hs (fun k _ => hb k) hbound

end SigmaModel.FarPrediction
