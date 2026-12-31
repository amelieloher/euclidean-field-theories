module

public import Phi44Eps.Proofs.S18A.Frozen.Coupling
import Mathlib.Algebra.Field.GeomSum
import Phi44Eps.Proofs.S18A.Frozen.Compare

/-!
# The correlation of the diffusion on a time interval and that of the recursion

Paper `paper/phi44eps.tex`, lines 7762–7768: for `jσ ≤ t ≤ (j+1)σ` the correlations of `f` in the diffusion at the time `t` and in the recursion after `j` steps differ by at most
`‖f‖ ∑ w (8 S₀)^{1/2} σ^{1/2} e^{jσ}`, for a function `f` with the weight `w`.
-/

public section

open MeasureTheory
open scoped NNReal Matrix InnerProductSpace

namespace Phi44Eps.Proofs.FrozenDrift.IsFrozenData

variable {X : Type} [Fintype X] [DecidableEq X] {B : Matrix X X ℝ} {U : (X → ℝ) → ℝ} {M : (X → ℝ) → X → ℝ} {A : Matrix X X ℝ} {S₀ : ℝ}

theorem abs_corr_sub_le (H : IsFrozenData B U M A S₀) (g : Lp ℝ 2 (gibbsMeasure U)) {w : X → ℝ} {F : (X → ℝ) → ℝ} (hF : HasWeight w F) {σ : ℝ} (hσ : 0 ≤ σ) {n : ℕ} {t : ℝ}
    (h1 : n * σ ≤ t) (h2 : t ≤ (n + 1) * σ) :
    |⟪g, diffusionSemigroup B (gibbsMeasure U) t (H.memLp hF).toLp⟫_ℝ - ∫ h, g h * ((FrozenDrift.step M (Bᵀ * B) σ)^[n] F) h ∂gibbsMeasure U| ≤
      ‖g‖ * ((∑ x, w x) * (√(8 * S₀) * √σ * Real.exp (n * σ))) := by
  have hn : 0 ≤ (n : ℝ) * σ := by positivity
  have ht : 0 ≤ t := hn.trans h1
  have hS := H.diag_nonneg
  have hw : 0 ≤ ∑ x, w x := Finset.sum_nonneg fun x _ => hF.nonneg x
  have h3 := H.abs_semigroup_sub_le g hF (n * σ).toNNReal t.toNNReal
  rw [Real.coe_toNNReal _ ht, Real.coe_toNNReal _ hn, abs_of_nonneg (sub_nonneg.2 h1)] at h3
  have h4 := H.abs_semigroup_sub_iterate_le g hσ n hF
  have e1 : √(2 * (t - n * σ) * S₀) ≤ √(8 * S₀) * √σ := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have h5 : t - n * σ ≤ σ := by linarith only [h2]
    have h6 := mul_le_mul_of_nonneg_right h5 hS
    have h7 := mul_nonneg hσ hS
    linarith only [h6, h7]
  have e2 : √(8 * S₀ * σ ^ 3) = √(8 * S₀) * √σ * σ := by
    rw [show 8 * S₀ * σ ^ 3 = 8 * S₀ * σ * σ ^ 2 by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq hσ, Real.sqrt_mul (by positivity)]
  have e3 : σ * ∑ i ∈ Finset.range n, (1 + σ) ^ i = (1 + σ) ^ n - 1 := by
    have h5 := mul_geom_sum (1 + σ) n
    rwa [add_sub_cancel_left] at h5
  have e4 : (1 + σ) ^ n ≤ Real.exp (n * σ) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [Real.add_one_le_exp σ]) n
  refine (_root_.abs_sub_le _ _ _).trans ((add_le_add h3 h4).trans ?_)
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg g)
  rw [mul_assoc (∑ x, w x), ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hw
  rw [e2, mul_assoc (√(8 * S₀) * √σ), e3]
  have h5 : 0 ≤ √(8 * S₀) * √σ := by positivity
  have h6 := mul_le_mul_of_nonneg_left e4 h5
  linarith only [e1, h6]

end Phi44Eps.Proofs.FrozenDrift.IsFrozenData
