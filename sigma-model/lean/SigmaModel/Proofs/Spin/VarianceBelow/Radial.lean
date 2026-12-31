module

public import SigmaModel.Proofs.Tools.TorusDist.Sums
public import SigmaModel.Proofs.Tools.TorusDist.Distance

/-!
# Square-summable radial majorants for spin variance
The finite row bound used in L3765–L3772.
-/

public section

namespace SigmaModel.SpinVarianceProof

/-- The sum of the squares of the two covariance majorants is uniformly bounded. -/
theorem radial_square_bound {a : ℝ} (ha : 0 < a) :
    ∃ D : ℝ, 0 < D ∧ ∀ {G : Type} [AddCommGroup G] [Fintype G]
      (T : Periods G) (x : G),
      (∑ y, (Real.exp (-a * T.dist x y) + (1 + T.dist x y)⁻¹ ^ 2) ^ 2) ≤ D ^ 2 := by
  obtain ⟨C, hC, hsum⟩ := Tools.sum_exp_dist (show 0 < 2 * a by positivity)
  let S := 4 * ∑' r : ℕ, (1 + (r : ℝ)) ^ (-4 + 1 : ℝ)
  have hS : 0 ≤ S := by
    dsimp [S]
    exact mul_nonneg (by norm_num) (tsum_nonneg fun _ => by positivity)
  refine ⟨Real.sqrt (2 * C + 32 * S + 1), Real.sqrt_pos_of_pos (by linarith), ?_⟩
  intro G _ _ T x
  have hp := (Tools.sum_poly_graphDist (show (-4 : ℝ) < -2 by norm_num) T x).2
  rw [tsum_fintype] at hp
  have hpoint (y : G) :
      (Real.exp (-a * T.dist x y) + (1 + T.dist x y)⁻¹ ^ 2) ^ 2 ≤
        2 * Real.exp (-(2 * a) * T.dist x y) +
          32 * (1 + (T.graphDist x y : ℝ)) ^ (-4 : ℝ) := by
    let r := T.dist x y
    let t : ℝ := T.graphDist x y
    have hr : 0 ≤ r := Tools.dist_nonneg T x y
    have ht : 0 ≤ t := by positivity
    have hle : 1 + t ≤ 2 * (1 + r) := by
      have := Tools.graphDist_le_two_dist T x y
      dsimp [r, t] at *
      linarith
    have hi : (1 + r)⁻¹ ≤ 2 * (1 + t)⁻¹ := by
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      simpa using hle
    have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (1 + r)⁻¹) hi 4
    have hex : Real.exp (-a * r) ^ 2 = Real.exp (-(2 * a) * r) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    change (Real.exp (-a * r) + (1 + r)⁻¹ ^ 2) ^ 2 ≤
      2 * Real.exp (-(2 * a) * r) + 32 * (1 + t) ^ (-4 : ℝ)
    rw [Real.rpow_neg (by positivity), Real.rpow_ofNat, ← inv_pow]
    rw [mul_pow] at hpow
    nlinarith [sq_nonneg (Real.exp (-a * r) - (1 + r)⁻¹ ^ 2)]
  rw [Real.sq_sqrt (by linarith)]
  calc
    _ ≤ ∑ y, (2 * Real.exp (-(2 * a) * T.dist x y) +
        32 * (1 + (T.graphDist x y : ℝ)) ^ (-4 : ℝ)) := Finset.sum_le_sum fun y _ => hpoint y
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have he := hsum T x
      change _ ≤ S at hp
      linarith

end SigmaModel.SpinVarianceProof
