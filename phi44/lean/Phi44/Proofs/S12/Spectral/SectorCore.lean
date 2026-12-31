module

public import Phi44.Proofs.S12.Spectral.TorusForm
import Phi44.Proofs.S12.Bochner.Tests
import Phi44.Proofs.S12.Exist.Wave
import Phi44.Proofs.S12.Exist.Symmetry
public import Phi44.Proofs.S12.Exist.GibbsData
import Phi44.Proofs.S1314.Analytic.TorusForm
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-! Compactly supported smooth approximations projected to the momentum
sector and then made orthogonal to its wave. -/

public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace ContDiff

namespace Phi44.Proofs.S12Spectral

open S12Exist

variable {L : ℕ} [NeZero L]

theorem weakGradSub {μ : Measure (TorusField L)}
    {u v : TorusField L → ℂ} {U V : TorusField L → TorusSite L → ℂ}
    (hu : IsWeakGrad μ u U) (hv : IsWeakGrad μ v V) :
    IsWeakGrad μ (fun φ => u φ - v φ) (fun φ x => U φ x - V φ x) := by
  refine ⟨hu.1.sub hv.1, fun i => (hu.2.1 i).sub (hv.2.1 i), ?_⟩
  intro ψ hs hc i
  obtain ⟨hu₁, hu₂, eu⟩ := hu.2.2 ψ hs hc i
  obtain ⟨hv₁, hv₂, ev⟩ := hv.2.2 ψ hs hc i
  simp only [sub_mul]
  rw [integral_sub hu₁ hv₁, integral_sub hu₂ hv₂, eu, ev, neg_sub_neg]
  exact ⟨hu₁.sub hv₁, hu₂.sub hv₂, (neg_sub _ _).symm⟩

end Phi44.Proofs.S12Spectral
