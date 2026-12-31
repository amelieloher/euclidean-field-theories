module

public import Phi44Eps.Statements.Foundations.FndB.FormDomain
import Phi44Eps.Proofs.Foundations.FormDomain.Lipschitz
import Phi44Eps.Proofs.Foundations.FormDomain.Multiplier
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The form domain under a change of the law

The target is `formDomainChangeOfLaw` (`paper/phi44eps.tex`, lines 6205 and 6341). Both parts are cases of the product rule `HasFormGradient.mul`: with `h = 1` and the laws exchanged, and with the density
`h = e^{U-U'}`, whose gradient is `e^{U-U'} (∂U - ∂U')`.
-/

public section

open MeasureTheory Filter Topology

namespace Phi44Eps.Proofs

variable {X : Type} [Fintype X] [DecidableEq X] {U U' : (X → ℝ) → ℝ}

open FormDomain

private theorem exp_shift (a b : ℝ) : Real.exp (-b) = Real.exp (a - b) * Real.exp (-a) := by
  rw [← Real.exp_add]
  ring_nf

private theorem gradE_density (hU : ContDiff ℝ 2 U) (hU' : ContDiff ℝ 2 U') (φ : X → ℝ) :
    gradE (fun ψ => Real.exp (U ψ - U' ψ)) φ = Real.exp (U φ - U' φ) • (WithLp.toLp 2 (spinGradient U φ - spinGradient U' φ) : EuclideanSpace ℝ X) := by
  have h₁ := (hU.differentiable two_ne_zero φ).hasFDerivAt
  have h₂ := (hU'.differentiable two_ne_zero φ).hasFDerivAt
  ext x
  rw [gradE_apply, (h₁.fun_sub h₂).exp.fderiv]
  rfl

omit [DecidableEq X] in
private theorem norm_toLp_sq (v : X → ℝ) : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ X)‖ ^ 2 = normSq v := by
  simp [EuclideanSpace.norm_sq_eq, normSq]

/-- A bounded density preserves the form domain, and multiplication with a density maps the form domain of the new law into that of the old one. -/
theorem formDomainChangeOfLaw : FormDomainChangeOfLaw.Stmt := by
  intro X _ _ U U' C hU hU' _ _ hC
  have hC₀ : 0 ≤ C := (Real.exp_pos _).le.trans (hC 0)
  refine ⟨fun f V hf => ?_, fun hD f V hf => ?_⟩
  · have hz (φ : X → ℝ) : gradE (fun _ : X → ℝ => (1 : ℝ)) φ = 0 := by
      ext x
      simp [gradE_apply]
    have key := HasFormGradient.mul hU'.continuous hU.continuous (h := fun _ => 1) (.const 1) (Real.sqrt_nonneg C) (fun φ => by
        rw [Real.sq_sqrt hC₀, one_pow, one_mul, exp_shift (U φ) (U' φ)]
        exact mul_le_mul_of_nonneg_right (hC φ) (Real.exp_pos _).le)
      (Eventually.of_forall fun φ => by
        rw [hz, norm_zero, Real.sq_sqrt hC₀]
        have := mul_nonneg hC₀ (Real.exp_pos (-U φ)).le
        simpa using this) (hasFormGradient_coe hf)
    obtain ⟨h₁, h₂, h₃⟩ := key
    refine ⟨_, _, h₃, h₁.coeFn_toLp.trans (Eventually.of_forall fun φ => one_mul _), h₂.coeFn_toLp.trans (Eventually.of_forall fun φ => ?_)⟩
    simp only [hz, one_smul, smul_zero, add_zero]
  · have hs : ContDiff ℝ 1 fun φ => Real.exp (U φ - U' φ) := ((hU.of_le one_le_two).sub (hU'.of_le one_le_two)).exp
    have key := HasFormGradient.mul hU.continuous hU'.continuous (h := fun φ => Real.exp (U φ - U' φ)) hs.locallyLipschitz (Real.sqrt_nonneg C) (fun φ => by
        rw [Real.sq_sqrt hC₀, sq, mul_assoc, ← exp_shift (U φ) (U' φ)]
        exact mul_le_mul_of_nonneg_right (hC φ) (Real.exp_pos _).le)
      (Eventually.of_forall fun φ => by
        rw [gradE_density hU hU', norm_smul, mul_pow, norm_toLp_sq, Real.norm_of_nonneg (Real.exp_pos _).le, Real.sq_sqrt hC₀]
        calc Real.exp (U φ - U' φ) ^ 2 * normSq (spinGradient U φ - spinGradient U' φ) * Real.exp (-U φ) =
            Real.exp (U φ - U' φ) * normSq (spinGradient U φ - spinGradient U' φ) * (Real.exp (U φ - U' φ) * Real.exp (-U φ)) := by ring
          _ = Real.exp (U φ - U' φ) * normSq (spinGradient U φ - spinGradient U' φ) * Real.exp (-U' φ) := by rw [← exp_shift (U φ) (U' φ)]
          _ ≤ _ := mul_le_mul_of_nonneg_right (hD φ) (Real.exp_pos _).le) (hasFormGradient_coe hf)
    obtain ⟨h₁, h₂, h₃⟩ := key
    refine ⟨_, _, h₃, h₁.coeFn_toLp, ?_⟩
    filter_upwards [h₂.coeFn_toLp] with φ hφ
    rw [hφ, gradE_density hU hU', smul_comm, ← smul_add]
    rfl

end Phi44Eps.Proofs
