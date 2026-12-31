module

public import Phi44.Statements.S1314.Columns
public import Phi44.Statements.S12.ResponseIdentities
public import Phi44.Statements.Foundations.S1011.LevelLaw

/-!
# Corrector columns for the two response gradients

The weak solutions at the two lengths have gradients represented by
the correctors, by (e.Ncolumn). These are the columns used for the
rare-event estimate at line 5266.
-/

open Filter MeasureTheory

namespace Phi44.Proofs.TwoGrad

/-- The constant column datum belongs to (L²) of the Gibbs law. -/
public theorem corrector_exists_in_chain (hLaw : LevelLawChain.Stmt)
    (hH : HResolventExistsUnique.Stmt) (b Q M : ℕ) [NeZero b] [NeZero Q]
    (mass g : ℝ) (hg : 0 < g) (r : ℝ) (hr : 0 < r) :
    ∃ N GN, IsCorrector (torusGibbs (levelSide Q b M 0) mass g) mass g r N GN := by
  have hd := (hLaw b Q M mass g hg).1
  have hprob : IsProbabilityMeasure (torusGibbs (levelSide Q b M 0) mass g) :=
    hd.isProbabilityMeasure
  exact (hH _ mass g hg r hr (fun _ _ => 1) (fun _ => memLp_const _)).1

/-- The expansion in corrector columns in Step 2. Multiplying by the
square of the torus side cancels the normalization of the zero wave. -/
public theorem gradient_increment_columns (hBridge : CorrectorResponseBridge.Stmt)
    {L : ℕ} [NeZero L] (mass g : ℝ) (hg : 0 < g)
    (A : ℝ → ℝ) (Z : ℝ → TorusField L → ℂ) (G : ℝ → TorusField L → TorusSite L → ℂ)
    (hResp : IsResponseFamily (torusGibbs L mass g) (wave 0) (waveCoeff 0) A Z G)
    (R r q : ℝ) (hR : 0 < R) (hr : 0 < r)
    (N₁ N₂ : TorusField L → TorusSite L → ℂ)
    (GN₁ GN₂ : TorusSite L → TorusField L → TorusSite L → ℂ)
    (h₁ : IsCorrector (torusGibbs L mass g) mass g R N₁ GN₁)
    (h₂ : IsCorrector (torusGibbs L mass g) mass g r N₂ GN₂) :
    let μ := torusGibbs L mass g
    let α := fun s => responseCoeff μ (wave 0) (Z s)
    ∀ x : TorusSite L, ∀ᵐ ψ ∂μ,
      (L : ℂ) ^ 2 * ((q : ℂ) * (G R ψ x / α R - G r ψ x / α r)) =
        (q : ℂ) * ((((R ^ 2 * A R : ℝ) : ℂ) / α R) * N₁ ψ x -
          ((((r ^ 2 * A r : ℝ) : ℂ) / α r) * N₂ ψ x)) := by
  intro μ α x
  have hcol₁ := ((hBridge L mass g hg R hR (A R) (Z R) (G R) (hResp R hR) N₁ GN₁ h₁).2 x).1
  have hcol₂ := ((hBridge L mass g hg r hr (A r) (Z r) (G r) (hResp r hr) N₂ GN₂ h₂).2 x).1
  filter_upwards [hcol₁, hcol₂] with ψ he₁ he₂
  rw [mul_left_comm ((L : ℂ) ^ 2), mul_sub, ← mul_div_assoc, ← mul_div_assoc, he₁, he₂]
  ring

/-- An elementary bound on each column coefficient in line 5266. -/
public theorem column_coefficient_le {α r n : ℝ} (hα : 1 ≤ α) (hn : 0 ≤ n)
    (h : r ^ 2 * n ≤ 1) : |(α + r ^ 2 * n) / α| ≤ 2 := by
  have hp : 0 < α := zero_lt_one.trans_le hα
  rw [abs_of_nonneg (by positivity), div_le_iff₀ hp]
  linarith

end Phi44.Proofs.TwoGrad
