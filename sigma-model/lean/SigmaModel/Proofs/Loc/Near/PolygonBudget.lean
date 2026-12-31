module

public import SigmaModel.Proofs.Loc.Near.PolygonGeometry
public import SigmaModel.Proofs.Loc.SiteSums.PolyMagnitude
import all SigmaModel.Proofs.Loc.SiteSums.PolyMagnitude
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith

/-! Summability and the polygon-diameter tail in `LocDerivativeNear` (L2890 and L3008).
The displacement magnitude follows sigma-model's
`SigmaModel/Proofs/Loc/SiteSums/PolyMagnitude.lean`. -/

public section

namespace SigmaModel.LocNear

open LocSiteSums

private theorem abs_coord_le (v : Site 0 0) :
    |(coordInt v.1 : ℝ)| ≤ √(sqNorm v) ∧ |(coordInt v.2 : ℝ)| ≤ √(sqNorm v) := by
  have h : sqNorm v = (coordInt v.1 : ℝ) ^ 2 + (coordInt v.2 : ℝ) ^ 2 := rfl
  exact ⟨Real.abs_le_sqrt (by rw [h]; nlinarith [sq_nonneg (coordInt v.2 : ℝ)]),
    Real.abs_le_sqrt (by rw [h]; nlinarith [sq_nonneg (coordInt v.1 : ℝ)])⟩

@[expose] noncomputable def polygonMagnitude {k : ℕ} (r : Fin k → Site 0 0 × Site 0 0) : ℝ :=
  1 + if k = 1 then |∑ i, dispInner (r i).1 (r i).2| else 0

theorem polygonMagnitude_bound {k : ℕ} (r : Fin k → Site 0 0 × Site 0 0) :
    polygonMagnitude r ≤ 2 * displacementFactor r := by
  unfold polygonMagnitude
  split_ifs with hk
  · subst k
    rw [Fin.sum_univ_one, displacementFactor, Fin.prod_univ_one]
    let v := (r 0).1
    let w := (r 0).2
    have h : |dispInner v w| ≤ 2 * √(sqNorm v) * √(sqNorm w) := by
      obtain ⟨hv₁, hv₂⟩ := abs_coord_le v
      obtain ⟨hw₁, hw₂⟩ := abs_coord_le w
      unfold dispInner
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      linarith [mul_le_mul hv₁ hw₁ (abs_nonneg _) (Real.sqrt_nonneg _),
        mul_le_mul hv₂ hw₂ (abs_nonneg _) (Real.sqrt_nonneg _)]
    dsimp only [v, w] at h
    nlinarith [Real.sqrt_nonneg (sqNorm (r 0).1), Real.sqrt_nonneg (sqNorm (r 0).2)]
  · linarith [displacement_one_le r]

private theorem poly_exp_weight {k : ℕ} (r : Fin k → Site 0 0 × Site 0 0) (σ : ℝ) :
    ∏ j, polyWeight σ (r j).1 * polyWeight σ (r j).2 =
      (displacementFactor r) ^ 3 * Real.exp (σ * polyLength r) := by
  unfold displacementFactor polyLength
  rw [← Finset.prod_pow, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [polyWeight, polyWeight, mul_pow, mul_add, Real.exp_add]
  ring

theorem weighted_polygon_budget {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C : ℝ} (ha : CoefBound a σ C)
    {p : ℕ × ℕ} (hp : p ∈ polyOrders) :
    let W := fun r : Fin p.2 → Site 0 0 × Site 0 0 =>
      |a p.1 p.2 r| * ((displacementFactor r) ^ 3 * Real.exp (σ p.1 p.2 * polyLength r))
    Summable W ∧ (∑' r, W r) ≤ C := by
  intro W
  have h (S : Finset (Fin p.2 → Site 0 0 × Site 0 0)) : (∑ r ∈ S, W r) ≤ C := by
    refine (Finset.sum_le_sum fun r _ => ?_).trans ((ha p hp).2 S)
    dsimp only [W]
    rw [← poly_exp_weight]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by split <;> positivity))
      (abs_nonneg _)
  have hW (r) : 0 ≤ W r := by
    have hr := displacement_one_le r
    dsimp [W]
    positivity
  have hs := summable_of_sum_le hW h
  exact ⟨hs, hs.tsum_le_of_sum_le h⟩

end SigmaModel.LocNear
