module

public import Phi44.Statements.Foundations.Fnd.Inequalities

/-! The finite-volume Dirichlet energy in coordinate differences. -/

open Finset Real

namespace Phi44.Proofs

variable {n : ℕ} [NeZero n]

@[expose] public def gradEnergy (f : TorusField n) : ℝ :=
  ∑ x, ∑ k, (f (x + unitSite k) - f x) ^ 2

@[expose] public noncomputable def sbForm (b : ℕ) (f : TorusField n) : ℝ :=
  gradEnergy f + ((b : ℝ) ^ 2)⁻¹ * ∑ x, f x ^ 2

public theorem gradEnergy_nonneg (f : TorusField n) : 0 ≤ gradEnergy f :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

public theorem sbForm_nonneg (b : ℕ) (f : TorusField n) : 0 ≤ sbForm b f :=
  add_nonneg (gradEnergy_nonneg f) (by positivity)

end Phi44.Proofs
