module

public import SigmaModel.Proofs.Drift.FiniteSide.SmoothResponse
public import SigmaModel.Proofs.Drift.FiniteSide.ResponseAlgebra
public import SigmaModel.Proofs.Drift.FiniteSide.SquareWeights
public import SigmaModel.Proofs.Drift.FiniteSide.Scales

/-!
# The finite-side smooth estimate in `DriftFiniteSide`

L2671–L2677. The small lifts preserve squared distances and the remaining
load is bounded after absorbing the side factors into the exponential.
-/

public section

namespace SigmaModel.DriftFiniteSide

theorem smooth_response_side_bound {w M n : ℕ} [NeZero w] {u δ κ : ℝ}
    (hw : 4 ≤ w) (hM : 1 ≤ M) (hu : 0 < u) (hδ : 0 ≤ δ)
    (hscale : (M : ℝ) ^ 6 * δ / u ^ 2 ≤ 64)
    {D : BulkPart ℝ n} {F : TermFamily ℝ n (Site w w)} {K : WeightFamily ℝ n (Site w w)}
    (hD : D.IsRegular Finset.univ 8 M u 64 δ κ)
    (hF : F.IsRegular (Periods.square w w) 8 M u 64 δ)
    (hA : D.Agrees (Periods.square w w) w F K)
    {e v : Amb n} (h : IsFrame e v) :
    |angleResponse sqNorm (smoothAnglesSum F h)| ≤ 180 * Real.exp (-(2 * (w : ℝ) / M)) := by
  let T := Periods.square w w
  have hw' : (4 : ℝ) ≤ w := by exact_mod_cast hw
  have hT : T.Long w := Periods.long_square w w w le_rfl le_rfl
  have hd (Q : Finset Lattice) (hQ : IsSmallSet (w : ℝ) Q)
      (x : Lattice) (hx : x ∈ Q) (y : Lattice) (hy : y ∈ Q) :
      sqNorm (T.proj y - T.proj x) = euclNorm (y - x) ^ 2 := by
    rw [← map_sub]
    exact sqNorm_proj_eq_of_near _ (smallSupport_diameter hQ hx hy)
  have hbound := smooth_averageResponse_bound hw' hT hM hu hδ hD hF hA sqNorm
    (by positivity : 0 ≤ (w : ℝ) ^ 2) sqNorm_abs_le_side_sq hd h
  have hM' : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M from hM)
  let x := (w : ℝ) / M
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hc : Fintype.card (Site w w) = w * w := by simp [Site]
  rw [hc, Nat.cast_mul] at hbound
  have he : (w : ℝ) = x * M := by dsimp [x]; field_simp
  refine hbound.trans ?_
  calc
    _ = (1 / 4) * ((M : ℝ) ^ 6 * δ / u ^ 2) * (x ^ 6 * Real.exp (-4 * x)) := by
      rw [show -(4 * (w : ℝ) / M) = -4 * x by dsimp [x]; ring]
      rw [he]
      ring
    _ ≤ (1 / 4) * 64 * ((Nat.factorial 6 / ((4 : ℝ) / 2) ^ 6) *
        Real.exp (-(4 / 2) * x)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hscale (by norm_num))
        (absorb_side_power (a := 4) (by norm_num) hx 6) (by positivity) (by norm_num)
    _ = _ := by
      rw [show -(2 * (w : ℝ) / M) = -2 * x by dsimp [x]; ring]
      norm_num [Nat.factorial]
      ring

end SigmaModel.DriftFiniteSide
