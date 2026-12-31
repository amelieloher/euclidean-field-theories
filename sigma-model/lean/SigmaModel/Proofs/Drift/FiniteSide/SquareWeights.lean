module

public import SigmaModel.Proofs.Drift.FiniteSide.PolynomialTail
import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry

/-!
# Squared displacement weights in `DriftFiniteSide`

The centered weights in L334–L337 preserve the lengths of small lifts used
at L2664–L2666, and are bounded by the square of the side.
-/

public section

namespace SigmaModel.DriftFiniteSide

theorem sqNorm_zero {w : ℕ} : sqNorm (0 : Site w w) = 0 := by
  simp [sqNorm, ZMod.valMinAbs_zero]

private theorem valMinAbs_square_neg {w : ℕ} (x : ZMod w) :
    ((-x).valMinAbs : ℝ) ^ 2 = (x.valMinAbs : ℝ) ^ 2 := by
  rw [← sq_abs (((-x).valMinAbs : ℝ)), ← sq_abs ((x.valMinAbs : ℝ))]
  congr 1
  rw [← Int.cast_abs, ← Int.cast_abs, ← Int.natCast_natAbs, ← Int.natCast_natAbs,
    ZMod.natAbs_valMinAbs_neg]

theorem sqNorm_neg {w : ℕ} (x : Site w w) : sqNorm (-x) = sqNorm x := by
  exact congrArg₂ (· + ·) (valMinAbs_square_neg x.1) (valMinAbs_square_neg x.2)

theorem sqNorm_abs_le_side_sq {w : ℕ} [NeZero w] (x : Site w w) : |sqNorm x| ≤ (w : ℝ) ^ 2 := by
  have h (z : ZMod w) : (z.valMinAbs : ℝ) ^ 2 ≤ ((w : ℝ) / 2) ^ 2 := by
    have hh : |(z.valMinAbs : ℝ)| ≤ (w : ℝ) / 2 := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, le_div_iff₀ (by norm_num)]
      have hnat := ZMod.natAbs_valMinAbs_le z
      have hm : z.valMinAbs.natAbs * 2 ≤ w := by omega
      exact_mod_cast hm
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2
  unfold sqNorm
  rw [abs_of_nonneg (by positivity)]
  nlinarith only [h x.1, h x.2, sq_nonneg (w : ℝ)]

private theorem toLattice_neg (x : Site 0 0) : toLattice (-x) = -toLattice x := by
  funext j
  fin_cases j <;> rfl

theorem sqNorm_projected_unit {w : ℕ} [NeZero w] (hw : 3 ≤ w) (i : Fin 2) :
    sqNorm ((Periods.square w w).proj (toLattice (step 0 0 i))) = 1 := by
  have hu : euclNorm (unitStep i) = 1 := by
    fin_cases i <;> simp [euclNorm, unitStep]
  have hw' : (3 : ℝ) ≤ w := by exact_mod_cast hw
  rw [LocSiteSums.toLattice_step, sqNorm_proj_eq_of_near _ (by rw [hu]; linarith), hu, one_pow]

theorem sqNorm_projected_neg_unit {w : ℕ} [NeZero w] (hw : 3 ≤ w) (i : Fin 2) :
    sqNorm ((Periods.square w w).proj (toLattice (-step 0 0 i))) = 1 := by
  rw [toLattice_neg, map_neg, sqNorm_neg, sqNorm_projected_unit hw]

theorem sqMap_preserves_pairing (g : Bool × Bool × Bool) (r s : Site 0 0) :
    (∑ i, (toLattice (sqMap g r) i : ℝ) * (toLattice (sqMap g s) i : ℝ)) =
      dispInner r s := by
  rcases g with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;>
    simp [Fin.sum_univ_two, toLattice, sqMap, dispInner,
      show ∀ z : ZMod 0, coordInt (-z) = -coordInt z from fun _ => rfl] <;> ring

theorem sqMap_preserves_norm (g : Bool × Bool × Bool) (r : Site 0 0) :
    euclNorm (toLattice (sqMap g r)) = euclNorm (toLattice r) := by
  unfold euclNorm
  congr 1
  simpa only [Fin.sum_univ_two, pow_two, toLattice, dispInner, Matrix.cons_val_zero,
    Matrix.cons_val_one] using sqMap_preserves_pairing g r r

end SigmaModel.DriftFiniteSide
