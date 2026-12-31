module

public import Phi44.Statements.Foundations.S7b.CumulantCalculus
public import Phi44.Defs.S8a.Growth
import Phi44.Proofs.Foundations.Fnd.Cumul.Basic
import Phi44.Proofs.S8a.Cumbd.Factors
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Propagation of the first and second bare-mass field derivatives
through the mean and variance identities of paper line 2413. -/

open Finset MeasureTheory
open scoped ContDiff

namespace Phi44.Proofs.Fixed

variable {b N : ℕ} [NeZero b] [NeZero N]
  {V D₁ D₂ : TorusField (b * N) → ℝ} {D₁' D₂' : TorusField N → ℝ}

private theorem repeated_observable_product (B : ℝ) :
    (∏ _ : Fin 2, B) = B ^ 2 := by simp [pow_two]

/-- At one step, a bound (L) on the localized conditional cumulant
operators propagates the first two mass derivatives with constants
(L B₁) and (L(B₂+B₁^2)). -/
public theorem mass_jets_of_cumulants {ρ L B₁ B₂ : ℝ}
    (hcum :
      ∀ l : ℕ, 1 ≤ l → l ≤ 2 →
      ∀ (F : Fin l → TorusField (b * N) → ℝ) (B : Fin l → ℝ),
        (∀ j, ContDiff ℝ 2 (F j)) →
        (∀ j, DerivBound ρ 1 (F j) (B j)) →
        (∀ j, DerivBound ρ 2 (F j) (B j)) →
        ContDiff ℝ ∞ (fun p => jointCumulant (conditionalLaw b V p) F) ∧
        ∀ k, 1 ≤ k → k ≤ 5 →
          DerivBound ρ k (fun p => jointCumulant (conditionalLaw b V p) F) (L * ∏ j, B j))
    (hD₁ : ContDiff ℝ 2 D₁) (hD₂ : ContDiff ℝ 2 D₂)
    (h₁ : ∀ k, 1 ≤ k → k ≤ 2 → DerivBound ρ k D₁ B₁)
    (h₂ : ∀ k, 1 ≤ k → k ≤ 2 → DerivBound ρ k D₂ B₂)
    (hstep₁ : ∀ p, D₁' p = ∫ x, D₁ x ∂conditionalLaw b V p)
    (hstep₂ : ∀ p, D₂' p = (∫ x, D₂ x ∂conditionalLaw b V p) -
      jointCumulant (conditionalLaw b V p) ![D₁, D₁]) :
    ContDiff ℝ ∞ D₁' ∧ ContDiff ℝ ∞ D₂' ∧
    ∀ k, 1 ≤ k → k ≤ 5 →
      DerivBound ρ k D₁' (L * B₁) ∧ DerivBound ρ k D₂' (L * (B₂ + B₁ ^ 2)) := by
  let A (p : TorusField N) := jointCumulant (conditionalLaw b V p) (fun _ : Fin 1 => D₁)
  let B (p : TorusField N) := jointCumulant (conditionalLaw b V p) (fun _ : Fin 1 => D₂)
  let C (p : TorusField N) := jointCumulant (conditionalLaw b V p) (fun _ : Fin 2 => D₁)
  have he₁ : D₁' = A := by
    funext p
    rw [hstep₁]
    dsimp only [A]
    rw [jointCumulant_fin_one]
  have he₂ : D₂' = B - C := by
    funext p
    rw [hstep₂, Pi.sub_apply]
    dsimp only [B, C]
    rw [jointCumulant_fin_one]
    congr 1
  have hA := hcum 1 le_rfl (by decide) (fun _ => D₁) (fun _ => B₁)
    (fun _ => hD₁) (fun _ => h₁ 1 le_rfl (by decide)) (fun _ => h₁ 2 (by decide) le_rfl)
  have hB := hcum 1 le_rfl (by decide) (fun _ => D₂) (fun _ => B₂)
    (fun _ => hD₂) (fun _ => h₂ 1 le_rfl (by decide)) (fun _ => h₂ 2 (by decide) le_rfl)
  have hC := hcum 2 (by decide) le_rfl (fun _ => D₁) (fun _ => B₁)
    (fun _ => hD₁) (fun _ => h₁ 1 le_rfl (by decide)) (fun _ => h₁ 2 (by decide) le_rfl)
  rw [he₁, he₂]
  refine ⟨hA.1, hB.1.sub hC.1, fun k hk hk' => ⟨?_, ?_⟩⟩
  · simpa only [Fin.prod_univ_one] using hA.2 k hk hk'
  · intro p ys
    have hBk : ContDiff ℝ k B := hB.1.of_le (by simp)
    have hCk : ContDiff ℝ k C := hC.1.of_le (by simp)
    have hb : |derivEntry k B p ys| ≤ L * B₂ * envGrowth ρ 1 ys p := by
      simpa only [Fin.prod_univ_one] using hB.2 k hk hk' p ys
    have hc : |derivEntry k C p ys| ≤ L * B₁ ^ 2 * envGrowth ρ 1 ys p := by
      simpa only [repeated_observable_product] using hC.2 k hk hk' p ys
    change |derivEntry k (B - C) p ys| ≤ _
    rw [derivEntry, iteratedFDeriv_sub_apply hBk.contDiffAt hCk.contDiffAt]
    exact (abs_sub _ _).trans ((add_le_add hb hc).trans_eq (by ring))

end Phi44.Proofs.Fixed
