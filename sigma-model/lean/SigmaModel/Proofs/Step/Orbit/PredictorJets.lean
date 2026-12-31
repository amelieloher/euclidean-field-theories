module

public import SigmaModel.Proofs.Exp.FarPrediction.PredictorSeries
public import Mathlib.Analysis.Calculus.SmoothSeries

/-! Termwise differentiation of the relative predictor actions (L1833–L1840). -/

public section

namespace SigmaModel.Orbit

open FarPrediction
open scoped Matrix

/-- The differentiated predictor is the action of the same row on the differentiated spins.
Polynomial moments through the requested order suffice for this identity. -/
theorem predictor_iteratedFDeriv {I : Type} {n r m : ℕ} {a w : I → ℝ}
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ k ≤ r, Summable fun i => |a i| * w i ^ k)
    (A : Fin m → I → Skew n) (V : Config I n)
    (hA : ∀ i j v, ‖Matrix.toEuclideanLin (A j i : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
      w i * ‖v‖) (z : Fin m → ℝ) (j : ℕ) (hj : j ≤ r) :
    iteratedFDeriv ℝ j (fun t => ∑' i, a i • (rotateSpins A t V i : Amb n)) z =
      ∑' i, a i • iteratedFDeriv ℝ j (fun t => (rotateSpins A t V i : Amb n)) z := by
  obtain ⟨C, hC, h⟩ := rotated_spin_bound n r
  let f (i : I) (t : Fin m → ℝ) := a i • (rotateSpins A t V i : Amb n)
  let b (k : ℕ) (i : I) := (C * m) ^ k * (|a i| * w i ^ k)
  have hs (i : I) : ContDiff ℝ r (f i) := (h A V i).1.const_smul _
  have hb (k : ℕ) (hk : (k : WithTop ℕ∞) ≤ r) : Summable (b k) :=
    (ha k (by exact_mod_cast hk)).mul_left _
  have hbound (k : ℕ) (i : I) (t : Fin m → ℝ) (hk : (k : ℕ∞) ≤ r) :
      ‖iteratedFDeriv ℝ k (f i) t‖ ≤ b k i := by
    have hk' : k ≤ r := by exact_mod_cast hk
    rw [show f i = a i • (fun t => (rotateSpins A t V i : Amb n)) from rfl,
      iteratedFDeriv_const_smul_apply ((h A V i).1.contDiffAt.of_le (by exact_mod_cast hk')),
      norm_smul, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left ((h A V i).2 (w i) (hw i) (hA i) t k hk')
      (abs_nonneg _)).trans_eq ?_
    rw [mul_pow]
    unfold b
    ring
  change iteratedFDeriv ℝ j (fun t => ∑' i, f i t) z = _
  rw [iteratedFDeriv_tsum_apply hs (fun k hk => hb k (by exact_mod_cast hk)) hbound
    (by exact_mod_cast hj)]
  congr 1
  funext i
  rw [show f i = a i • (fun t => (rotateSpins A t V i : Amb n)) from rfl,
    iteratedFDeriv_const_smul_apply ((h A V i).1.contDiffAt.of_le (by exact_mod_cast hj))]

end SigmaModel.Orbit
