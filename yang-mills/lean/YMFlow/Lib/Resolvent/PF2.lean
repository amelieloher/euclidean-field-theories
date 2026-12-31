module

public import YMFlow.M456.Statements.Local

/-!
# YMFlow.Lib.Resolvent.PF2

For M4-M6 QuadApprox, moved unchanged except for the namespace,
from `YMFlow.M456.Proofs.LinearSolution` (`LinearSolution/Consts.lean`): `chi_of_poly`, `|χ_j(t)| ≤ C_P (1+j²t)⁻³` on
`[0, λ*]` from `Filters.PolyClaims`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Resolvent

section

open Polynomial YMFlow.M456

theorem chi_of_poly {lam CP : ℝ} (h : Filters.PolyClaims lam CP) (hlam : 0 ≤ lam) {j : ℕ} (hj : 2 ≤ j) :
    0 ≤ CP ∧ X * psiPoly lam j = 1 - chiPoly lam j ∧
      ∀ μ : ℝ, 0 ≤ μ → μ ≤ lam →
        |(chiPoly lam j).eval μ| ≤ CP * ((1 + ((j : ℝ) ^ 2) * μ) ^ 3)⁻¹ := by
  obtain ⟨-, -, hpol, -, -, -, -, hb⟩ := h j hj
  have hb' : ∀ μ : ℝ, 0 ≤ μ → μ ≤ lam →
      |(chiPoly lam j).eval μ| ≤ CP * ((1 + ((j : ℝ) ^ 2) * μ) ^ 3)⁻¹ := by
    intro μ h1 h2
    obtain ⟨b1, b2, -⟩ := hb μ h1 h2
    rw [abs_of_nonneg b1]
    simpa only [_root_.zpow_neg, zpow_ofNat] using b2
  refine ⟨?_, hpol, hb'⟩
  have := hb' 0 le_rfl hlam
  simp only [mul_zero, add_zero, one_pow, inv_one, mul_one] at this
  exact (abs_nonneg _).trans this

end

end YMFlow.Lib.Resolvent
