module

public import SigmaModel.Proofs.Drift.FiniteSide.KernelTail
import SigmaModel.Proofs.Obs.Loads.Distance

/-!
# The displacement error for polynomials in `DriftFiniteSide`

For the quadratic polynomials at L2666, the affine test on two
displacements is the polarization of their squared Euclidean lengths.
-/

public section

namespace SigmaModel.DriftFiniteSide

open ObsLoads

/-- The displacement pairing obtained by using centered torus representatives. -/
@[expose] noncomputable def centeredPairing {w : ℕ} (x y : Site w w) : ℝ :=
  (sqNorm x + sqNorm y - sqNorm (y - x)) / 2

theorem centeredPairing_error {w : ℕ} [NeZero w] {a : ℝ} (ha : 0 < a)
    (x y : Lattice) :
    |centeredPairing ((Periods.square w w).proj x) ((Periods.square w w).proj y) -
        ∑ i, (x i : ℝ) * (y i : ℝ)| ≤
      (3 / (a / 2) ^ 2) * Real.exp (a * (euclNorm x + euclNorm y)) *
        Real.exp (-(a * w / 4)) := by
  let T := Periods.square w w
  let D (z : Lattice) := sqNorm (T.proj z) - euclNorm z ^ 2
  let K := 2 / (a / 2) ^ 2
  let E := Real.exp (-(a * (w : ℝ) / 4))
  let M := K * Real.exp (a * (euclNorm x + euclNorm y)) * E
  have hp :
      (euclNorm x ^ 2 + euclNorm y ^ 2 - euclNorm (y - x) ^ 2) / 2 =
        ∑ i, (x i : ℝ) * (y i : ℝ) := by
    have h (z : Lattice) : euclNorm z ^ 2 = (z 0 : ℝ) ^ 2 + (z 1 : ℝ) ^ 2 := by
      rw [euclNorm, Real.sq_sqrt (by positivity)]
    rw [h x, h y, h (y - x)]
    simp only [Fin.sum_univ_two, Pi.sub_apply, Int.cast_sub]
    ring
  have hM {z : Lattice} (hz : euclNorm z ≤ euclNorm x + euclNorm y) : |D z| ≤ M :=
    (centered_weight_error ha z).trans (by
      dsimp [K, E, M]
      gcongr)
  have hx : euclNorm x ≤ euclNorm x + euclNorm y :=
    le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hy : euclNorm y ≤ euclNorm x + euclNorm y :=
    le_add_of_nonneg_left (Real.sqrt_nonneg _)
  have hxy : euclNorm (y - x) ≤ euclNorm x + euclNorm y := by
    rw [sub_eq_add_neg, add_comm (euclNorm x)]
    simpa only [euclNorm_neg] using euclNorm_add_le y (-x)
  rw [← hp, centeredPairing, ← map_sub T.proj,
    show (sqNorm (T.proj x) + sqNorm (T.proj y) - sqNorm (T.proj (y - x))) / 2 -
        (euclNorm x ^ 2 + euclNorm y ^ 2 - euclNorm (y - x) ^ 2) / 2 =
      (D x + D y - D (y - x)) / 2 by dsimp [D]; ring,
    abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ (|D x| + |D y| + |D (y - x)|) / 2 := by
      exact div_le_div_of_nonneg_right ((abs_sub _ _).trans
        (add_le_add_left (abs_add_le _ _) _)) (by norm_num)
    _ ≤ (M + M + M) / 2 := by gcongr <;> exact hM (by assumption)
    _ = _ := by dsimp [M, K, E]; ring

end SigmaModel.DriftFiniteSide
