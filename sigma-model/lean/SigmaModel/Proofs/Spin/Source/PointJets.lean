module

public import SigmaModel.Proofs.Spin.Source.HarmonicCoefficients
public import SigmaModel.Proofs.Spin.Source.ScalarTaylor
public import SigmaModel.Proofs.Spin.Source.RateBound

/-!
# Uniform coefficient budgets for the actual point rows
L3479–L3482. Project the common tensor coefficients to any scalar
contraction, lowering the rate to the common source rate.
-/

public section

namespace SigmaModel.SpinSource

open Bg

/-- Scalar charts for a localized row exist with a common anchored budget. -/
theorem uniform_scalar_jets (n l : ℕ) (hn : 3 ≤ n) (hl : 1 ≤ l)
    (c B : ℝ) (hc : 0 < c) (hB : 0 < B) :
    ∃ η₀ C₀ : ℝ, 0 < η₀ ∧ 0 < C₀ ∧
      ∀ η : ℝ, η ≤ η₀ → ∀ {X : Type} [Fintype X] (dist : X → X → ℝ) (o : X)
        (j₀ : Fin n) (e : Sph n) (σ : ℝ), 0 < σ →
        (∀ x, 0 ≤ dist o x) → ∀ p : X → ℝ, (∑ x, p x) = 1 →
        (∑ x, Real.exp (c * dist o x) * |p x|) ≤ B →
        ∀ (L : Tensor n l →L[ℝ] ℝ), ‖L‖ ≤ 1 →
        ∃ J : ScalarChartJet e σ p L,
          ∀ m, spinWickAnchor (fun i j => dist i.1 j.1) η (o,j₀) (J.scalar m) ≤ C₀ := by
  obtain ⟨η₀, C₀, hη₀, hC₀, H⟩ := harmonic_coefficient_family n l hn hl c B hc hB
  let K := 1 + (Fintype.card (Fin l → Fin n) : ℝ) * C₀
  refine ⟨η₀, K, hη₀, by dsimp only [K]; positivity, ?_⟩
  intro η hη X _ dist o j₀ e σ hσ hd p hp hpW L hL
  obtain ⟨A, hA, hAb⟩ := H dist o e σ hσ hd p hp hpW
  have hA' (m : Fin 5) (j : Fin l → Fin n) :
      spinWickAnchor (fun i j : X × Fin n => dist i.1 j.1) η (o,j₀) (A m j) ≤ C₀ :=
    (anchor_rate_mono (A m j) _ (o,j₀) hη (fun i => hd i.1)).trans (hAb m j)
  obtain ⟨J, hJ⟩ := scalar_chart_jet e σ p L hL A hA _ (o,j₀) η C₀ hA'
  exact ⟨J, fun m => (hJ m).trans (by dsimp only [K]; linarith)⟩

end SigmaModel.SpinSource
