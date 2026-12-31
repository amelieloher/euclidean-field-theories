module

public import Phi44.Proofs.S1011.Qdiff.Algebra
public import Phi44.Proofs.S1011.Qdiff.GaussianJet
import Mathlib.Tactic.Ring

/-! Assembling the fourth jet, the two fits and the profile subtraction
(paper lines 3648 and 3672). -/

open MeasureTheory

namespace Phi44.Proofs

variable {b N i : ℕ} [NeZero b] [NeZero N]
variable {ρ t ν ν₁ ν₂ g₁ g₂ : ℝ} {H₁ H₂ : TorusField N → ℝ}

/-- Integrability and the identity for averaging the difference of the
energies under the common reference law. -/
public theorem qdiff_refAvg_sub (h₁ : IsRegularEnergy H₁) (h₂ : IsRegularEnergy H₂)
    (xs : Fin 4 → TorusSite N) :
    Integrable (fun φ => derivEntry 4 (fun ψ => H₁ ψ - H₂ ψ) φ xs) (refLaw b i N ν t) ∧
      refAvgDeriv b i N ν t 4 (fun ψ => H₁ ψ - H₂ ψ) xs =
        refAvgDeriv b i N ν t 4 H₁ xs - refAvgDeriv b i N ν t 4 H₂ xs := by
  have hd (φ : TorusField N) : derivEntry 4 (fun ψ => H₁ ψ - H₂ ψ) φ xs =
      derivEntry 4 H₁ φ xs - derivEntry 4 H₂ φ xs := by
    have hc₁ : ContDiff ℝ 4 H₁ := contDiff_infty.mp h₁.1 _
    have hc₂ : ContDiff ℝ 4 H₂ := contDiff_infty.mp h₂.1 _
    simp only [derivEntry, fun_iteratedFDeriv_sub_apply hc₁.contDiffAt hc₂.contDiffAt,
      sub_apply]
  have hi₁ : Integrable (fun φ => derivEntry 4 H₁ φ xs) (refLaw b i N ν t) :=
    qdiff_integrable_jet h₁ (by decide : 2 ≤ 4) xs
  have hi₂ : Integrable (fun φ => derivEntry 4 H₂ φ xs) (refLaw b i N ν t) :=
    qdiff_integrable_jet h₂ (by decide : 2 ≤ 4) xs
  constructor
  · have hh : (fun φ => derivEntry 4 (fun ψ => H₁ ψ - H₂ ψ) φ xs) =
        ((fun φ => derivEntry 4 H₁ φ xs) - fun φ => derivEntry 4 H₂ φ xs) := funext hd
    rw [hh]
    exact hi₁.sub hi₂
  · simp only [hd, refAvgDeriv, integral_sub hi₁ hi₂]

/-- The three estimates combine in the prescribed weighted norm. -/
public theorem qdiff_readout (h₁ : IsRegularEnergy H₁) (h₂ : IsRegularEnergy H₂)
    {A B P F : ℝ}
    (hA : norm4 ρ (fun xs => refAvgDeriv b i N ν t 4 H₁ xs -
      refAvgDeriv b i N ν₁ t 4 H₁ xs) ≤ A)
    (hB : norm4 ρ (fun xs => refAvgDeriv b i N ν t 4 H₂ xs -
      refAvgDeriv b (i - 1) N ν₂ t 4 H₂ xs) ≤ B)
    (hP : norm4 ρ (fun xs =>
      ν₁ ^ 2 * g₁ * quarticProfile b i N ν₁ t xs -
      ν₂ ^ 2 * g₂ * quarticProfile b (i - 1) N ν₂ t xs -
      (ν₁ ^ 2 * g₁ - ν₂ ^ 2 * g₂) * quarticProfile b i N ν t xs) ≤ P)
    (hF : norm4 ρ (fun xs => coordF4 b i N t H₁ ν₁ g₁ xs -
      coordF4 b (i - 1) N t H₂ ν₂ g₂ xs) ≤ F) :
    norm4 ρ (fun xs => refAvgDeriv b i N ν t 4 (fun ψ => H₁ ψ - H₂ ψ) xs -
      6 * (ν₁ ^ 2 * g₁ - ν₂ ^ 2 * g₂) * quarticProfile b i N ν t xs) ≤ A + B + (6 * P + F) := by
  let a := fun xs => refAvgDeriv b i N ν t 4 H₁ xs - refAvgDeriv b i N ν₁ t 4 H₁ xs
  let d := fun xs => refAvgDeriv b i N ν t 4 H₂ xs - refAvgDeriv b (i - 1) N ν₂ t 4 H₂ xs
  let p := fun xs => ν₁ ^ 2 * g₁ * quarticProfile b i N ν₁ t xs -
    ν₂ ^ 2 * g₂ * quarticProfile b (i - 1) N ν₂ t xs -
    (ν₁ ^ 2 * g₁ - ν₂ ^ 2 * g₂) * quarticProfile b i N ν t xs
  let f := fun xs => coordF4 b i N t H₁ ν₁ g₁ xs - coordF4 b (i - 1) N t H₂ ν₂ g₂ xs
  have h : (fun xs => refAvgDeriv b i N ν t 4 (fun ψ => H₁ ψ - H₂ ψ) xs -
      6 * (ν₁ ^ 2 * g₁ - ν₂ ^ 2 * g₂) * quarticProfile b i N ν t xs) =
      fun xs => (a xs - d xs) + (6 * p xs + f xs) := by
    funext xs
    rw [(qdiff_refAvg_sub h₁ h₂ xs).2]
    simp only [a, d, p, f, coordF4]
    ring
  rw [h]
  refine qdiff_norm_triangle.trans (add_le_add (qdiff_norm_sub_bound hA hB) ?_)
  refine qdiff_norm_triangle.trans (add_le_add ?_ hF)
  exact qdiff_norm_mul_bound (by norm_num) (qdiff_norm_nonneg.trans hP) hP

end Phi44.Proofs
