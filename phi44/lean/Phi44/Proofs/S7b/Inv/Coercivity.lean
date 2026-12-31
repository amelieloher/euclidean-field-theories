module

public import Phi44.Statements.S7b.MixtureCoercivity
public import Phi44.Proofs.S7b.Shift.Coercive
import Phi44.Proofs.S7b.Gibbs.Moments
import Phi44.Proofs.S7.Coercive.Geometry
import Phi44.Proofs.S7.Coercive.Forms

/-! The coercivity of the conditional potential under the multipliers used in
Proposition 7.10 (paper, lines 1263–1264 and 1302–1312). -/

open scoped ContDiff Matrix

namespace Phi44.Proofs

variable {b n : ℕ} [NeZero b] [NeZero n]

/-- The exponentially weighted multiplier from (e.inverse), with zero power. -/
public theorem inv_exp_isMultiplier {c₀ ζ : ℝ} (hc₀ : 0 ≤ c₀) (hζ : 0 ≤ ζ)
    (o : TorusSite (b * n)) :
    IsMultiplier b c₀ ζ (fun x => Real.exp (c₀ * torusDist x o / b)) := by
  refine ⟨fun x => c₀ * torusDist x o / b, 0, o, ?_, le_rfl, hζ, ?_⟩
  · intro x y
    rw [show c₀ * torusDist x o / b - c₀ * torusDist y o / b =
      c₀ * (torusDist x o - torusDist y o) / b by ring, abs_div, abs_mul,
      abs_of_nonneg hc₀, abs_of_nonneg (show (0 : ℝ) ≤ b from Nat.cast_nonneg _)]
    gcongr
    exact coercive_dist_increment x y o
  · intro x
    rw [Real.rpow_zero, mul_one]

omit [NeZero b] [NeZero n] in
/-- The constant multiplier is allowed in (e.mixcoer). -/
public theorem inv_one_isMultiplier {c₀ ζ : ℝ} (hc₀ : 0 ≤ c₀) (hζ : 0 ≤ ζ) :
    IsMultiplier b c₀ ζ (fun _ : TorusSite (b * n) => 1) := by
  refine ⟨fun _ => 0, 0, 0, ?_, le_rfl, hζ, ?_⟩
  · intro x y
    rw [sub_self, abs_zero]
    exact div_nonneg (mul_nonneg hc₀ (coercive_dist_nonneg x y)) (Nat.cast_nonneg b)
  · intro x
    rw [Real.exp_zero, Real.rpow_zero, mul_one]

/-- The matrix in (e.mixcoer) is the coordinate Hessian of the conditional potential. -/
public theorem inv_conditional_secondPartial {V : TorusField (b * n) → ℝ} (hV : ContDiff ℝ 2 V)
    (p : TorusField n) (φ : TorusField (b * n)) (x y : TorusSite (b * n)) :
    sitePartial x (sitePartial y (conditionalPotential b V p)) φ =
      (hessian V φ + (blockAvg b n)ᵀ * blockAvg b n) x y := by
  rw [shift_conditional_secondPartial hV, Matrix.add_apply, gibbs_secondPartial hV,
    hessian, Matrix.of_apply, derivEntry, iteratedFDeriv_two_apply]
  rfl

/-- The mass term in N controls the squared counting norm. -/
public theorem inv_mass_le_form (f : TorusField (b * n)) :
    ((b : ℝ) ^ 2)⁻¹ * ∑ x, f x ^ 2 ≤
      f ⬝ᵥ ((-laplacian (b * n) +
        ((b : ℝ) ^ 2)⁻¹ • (1 : Matrix (TorusSite (b * n)) (TorusSite (b * n)) ℝ)) *ᵥ f) := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, show f ⬝ᵥ f = ∑ x, f x ^ 2 by simp only [dotProduct, pow_two]]
  exact le_add_of_nonneg_left (coercive_laplacian_nonneg f)

end Phi44.Proofs
