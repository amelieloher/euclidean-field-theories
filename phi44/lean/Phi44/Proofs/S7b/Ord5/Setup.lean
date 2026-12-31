module

public import Phi44.Proofs.S7b.Ord5.Geometry
public import Phi44.Proofs.S7b.Ord5.Deformation
public import Phi44.Statements.Foundations.Fnd.Gaussian
import Phi44.Proofs.S7b.Ord5.QuadraticLaw
import Phi44.Proofs.S7b.Mix.Calculus
import Phi44.Proofs.S7b.Adm.Calculus

/-!
# Coercivity and the Gaussian endpoint of the mode deformation

The mixture bound at paper line 1236 applies with multiplier one.
At the quadratic endpoints it bounds the inverse covariance diagonal
used for the exponential moment at line 1507.
-/

open Filter MeasureTheory ProbabilityTheory Finset
open scoped Matrix ContDiff

namespace Phi44.Proofs

variable {b n : ℕ} [NeZero b] [NeZero n]

/-- At multiplier one, the mixture estimate is a bound by the screened
energy. -/
public theorem ordFive_unweighted_coercivity {c c₀ ζ : ℝ} (hc₀ : 0 ≤ c₀) (hζ : 0 ≤ ζ)
    {V : TorusField (b * n) → ℝ}
    (h : ∀ ρ : TorusField (b * n), IsMultiplier b c₀ ζ ρ → ∀ φ f : TorusField (b * n),
        c * (f ⬝ᵥ ((-laplacian (b * n) +
          ((b : ℝ) ^ 2)⁻¹ • (1 : Matrix (TorusSite (b * n)) (TorusSite (b * n)) ℝ)) *ᵥ f)) ≤
        (fun x => ρ x * f x) ⬝ᵥ ((hessian V φ + (blockAvg b n)ᵀ * blockAvg b n) *ᵥ fun x => f x / ρ x)) :
    ∀ φ f : TorusField (b * n), c * coerciveEnergy b f ≤
      f ⬝ᵥ ((hessian V φ + (blockAvg b n)ᵀ * blockAvg b n) *ᵥ f) := by
  have hone : IsMultiplier b c₀ ζ (fun _ : TorusSite (b * n) => 1) := by
    refine ⟨fun _ => 0, 0, 0, ?_, le_rfl, hζ, ?_⟩
    · intro x y
      simpa only [sub_self, abs_zero, torusDist] using
        div_nonneg (mul_nonneg hc₀ (Real.sqrt_nonneg _)) (Nat.cast_nonneg (α := ℝ) b)
    · intro x
      rw [Real.exp_zero, Real.rpow_zero, one_mul]
  intro φ f
  simpa only [coerciveEnergy, coerciveQ, one_mul, div_one] using h _ hone φ f

/-- Adding the block penalty to the quadratic path gives positive
definite precision and the Gaussian law of paper line 1460. -/
public theorem ordFive_gaussian_setup (hquad : GibbsLaw.quadratic.Stmt)
    {H : TorusField (b * n) → ℝ} (hH : ContDiff ℝ ∞ H)
    (φ : TorusField (b * n)) {c : ℝ} (hc : 0 < c) (u : ℝ)
    (hco : ∀ x f : TorusField (b * n), c * coerciveEnergy b f ≤
      f ⬝ᵥ ((hessian (ordFiveQuadratic H φ u) x + (blockAvg b n)ᵀ * blockAvg b n) *ᵥ f)) :
    let T := blockAvg b n
    let A := hessian H 0 + Tᵀ * T + u • (hessian H φ - hessian H 0)
    A.PosDef ∧ (∀ f, c * coerciveEnergy b f ≤ f ⬝ᵥ (A *ᵥ f)) ∧
    ∀ z', conditionalLaw b (ordFiveQuadratic H φ u) z' =
      (multivariateGaussian (WithLp.toLp 2 ((A⁻¹ * Tᵀ) *ᵥ z')) A⁻¹).map WithLp.ofLp := by
  let T := blockAvg b n
  let B := hessian H 0 + u • (hessian H φ - hessian H 0)
  let A := hessian H 0 + Tᵀ * T + u • (hessian H φ - hessian H 0)
  have he : B + Tᵀ * T = A := add_right_comm _ _ _
  have hB : B.IsSymm := (mix_hessian_isSymm hH 0).add
    (((mix_hessian_isSymm hH φ).sub (mix_hessian_isSymm hH 0)).smul u)
  have hA : A.IsSymm := by
    rw [← he]
    exact hB.add (by unfold Matrix.IsSymm; rw [Matrix.transpose_mul, Matrix.transpose_transpose])
  have hQ : ordFiveQuadratic H φ u = fun z => 1 / 2 * (z ⬝ᵥ (B *ᵥ z)) :=
    funext (ordFive_quadratic_form (hessian H 0) (hessian H φ) u)
  have hForm (f : TorusField (b * n)) : c * coerciveEnergy b f ≤ f ⬝ᵥ (A *ᵥ f) := by
    have h := hco 0 f
    rwa [hQ, (mix_quadratic_derivatives hB).2, he] at h
  have hp : A.PosDef := by
    apply Matrix.posDef_iff_dotProduct_mulVec.mpr
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr hA, fun f hf => ?_⟩
    rw [star_trivial]
    have hnorm : 0 < ∑ x, f x ^ 2 := by
      obtain ⟨x, hx⟩ := Function.ne_iff.mp hf
      exact (sq_pos_of_ne_zero hx).trans_le
        (single_le_sum (f := fun x => f x ^ 2) (fun _ _ => sq_nonneg _) (mem_univ x))
    apply lt_of_lt_of_le (mul_pos hc ?_) (hForm f)
    rw [coercive_energy_eq, coerciveMass]
    have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
    exact add_pos_of_nonneg_of_pos (coercive_laplacian_nonneg f) (mul_pos (inv_pos.mpr (pow_pos hb _)) hnorm)
  refine ⟨hp, hForm, fun z' => ?_⟩
  have h := ordFive_quadratic_law hquad B (by rw [he]; exact hp) z'
  change conditionalLaw b (ordFiveQuadratic H φ u) z' =
    (multivariateGaussian (WithLp.toLp 2 ((A⁻¹ * Tᵀ) *ᵥ z')) A⁻¹).map WithLp.ofLp
  rw [← he, hQ]
  exact h

/-- Raising the size cutoff preserves the mixture class. -/
public theorem ordFive_mixture_mono {K : AdmConstants} {m : ℕ} {ε ε₀ : ℝ}
    {V : TorusField (b * n) → ℝ}
    (hε : ε ≤ ε₀) (hV : IsMixture K b m (b * n) ε V) : IsMixture K b m (b * n) ε₀ V := by
  obtain ⟨a, ha⟩ := hV
  refine ⟨a, convexHull_mono ?_ ha⟩
  intro F hF
  change IsMixtureComponent K b m (b * n) ε F at hF
  change IsMixtureComponent K b m (b * n) ε₀ F
  cases hF with
  | shifted H η z f hη hH => exact IsMixtureComponent.shifted H η z f (hη.trans hε) hH
  | quadratic H η z hη hH => exact IsMixtureComponent.quadratic H η z (hη.trans hε) hH
  | reference ν t hν ht => exact IsMixtureComponent.reference ν t hν ht

end Phi44.Proofs
