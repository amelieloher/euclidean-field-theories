module

public import Phi44.Proofs.S8b.Fixed.MassDomination
public import Phi44.Proofs.S8b.Fixed.MassJets

/-! Differentiated one-step propagation on the open shooting interval,
paper lines 2411–2417. -/

open MeasureTheory Set
open scoped ContDiff

namespace Phi44.Proofs.Fixed

/-- Apply the local domination, differentiated mean, and localized cumulant
estimates to the same family on an open interval. -/
public theorem step_mass_jets {b N : ℕ} [NeZero b] [NeZero N] {U : Set ℝ}
    (hU : IsOpen U) (hcU : Convex ℝ U)
    (hmean : TiltedMean.hasDerivWithinAt_family.Stmt)
    {H : ℝ → TorusField (b * N) → ℝ}
    (hH : ContDiff ℝ ∞ (Function.uncurry H))
    {c ρ L B₁ B₂ : ℝ} (hc : 0 < c) (hρ : 0 ≤ ρ) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hco : ∀ l ∈ U, ∀ ψ, HessianGE c (conditionalPotential b (H l) ψ))
    (hcum :
      ∀ a ∈ U, ∀ l : ℕ, 1 ≤ l → l ≤ 2 →
      ∀ (F : Fin l → TorusField (b * N) → ℝ) (B : Fin l → ℝ),
        (∀ j, ContDiff ℝ 2 (F j)) →
        (∀ j, DerivBound ρ 1 (F j) (B j)) →
        (∀ j, DerivBound ρ 2 (F j) (B j)) →
        ContDiff ℝ ∞ (fun p => jointCumulant (conditionalLaw b (H a) p) F) ∧
        ∀ k, 1 ≤ k → k ≤ 5 →
          DerivBound ρ k (fun p => jointCumulant (conditionalLaw b (H a) p) F) (L * ∏ j, B j))
    (h₁ : ∀ a ∈ U, ∀ k, 1 ≤ k → k ≤ 2 →
      DerivBound ρ k (fun φ => deriv (fun l => H l φ) a) B₁)
    (h₂ : ∀ a ∈ U, ∀ k, 1 ≤ k → k ≤ 2 →
      DerivBound ρ k (fun φ => deriv (fun l => deriv (fun u => H u φ) l) a) B₂)
    {a : ℝ} (ha : a ∈ U) :
    ∀ k, 1 ≤ k → k ≤ 5 →
      DerivBound ρ k (fun ψ => deriv (fun l => rgStep b N (H l) ψ) a) (L * B₁) ∧
      DerivBound ρ k (fun ψ => deriv (fun l => deriv (fun u => rgStep b N (H u) ψ) l) a)
        (L * (B₂ + B₁ ^ 2)) := by
  let D₁ (u : ℝ) (φ : TorusField (b * N)) := deriv (fun l => H l φ) u
  let D₂ (u : ℝ) (φ : TorusField (b * N)) := deriv (fun l => D₁ l φ) u
  have hs₁ : ContDiff ℝ ∞ (Function.uncurry D₁) := mass_derivative_smooth hH
  have hs₂ : ContDiff ℝ ∞ (Function.uncurry D₂) := mass_derivative_smooth hs₁
  have hsmooth {F : ℝ → TorusField (b * N) → ℝ}
      (hF : ContDiff ℝ ∞ (Function.uncurry F)) (u : ℝ) : ContDiff ℝ ∞ (F u) :=
    hF.comp (contDiff_const.prodMk contDiff_id)
  have hmass {F : ℝ → TorusField (b * N) → ℝ} (hF : ContDiff ℝ ∞ (Function.uncurry F))
      (φ : TorusField (b * N)) (u : ℝ) : DifferentiableAt ℝ (fun l => F l φ) u :=
    ((hF.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) u
  have hidentity (ψ : TorusField N) := rgStep_mass_derivatives hU hcU hmean
    (H₁ := D₁) (H₂ := D₂)
    (fun φ u _ => (hmass hH φ u).hasDerivAt)
    (fun φ u _ => (hmass hs₁ φ u).hasDerivAt)
    (fun u => (hsmooth hH u).continuous.measurable)
    (fun u => (hsmooth hs₁ u).continuous.measurable)
    (fun u => (hsmooth hs₂ u).continuous.measurable) ψ
    (fun u _ => mass_step_domination hH hs₁ hs₂ hc hρ hB₁ hB₂
      (fun l hl => h₁ l hl 1 le_rfl (by decide)) (fun l hl => h₂ l hl 1 le_rfl (by decide))
      ψ (fun l hl => hco l hl ψ) u) ha
  exact (mass_jets_of_cumulants (hcum a ha) ((hsmooth hs₁ a).of_le (by simp))
    ((hsmooth hs₂ a).of_le (by simp)) (h₁ a ha) (h₂ a ha)
    (fun ψ => (hidentity ψ).1.deriv) (fun ψ => (hidentity ψ).2.deriv)).2.2

end Phi44.Proofs.Fixed
