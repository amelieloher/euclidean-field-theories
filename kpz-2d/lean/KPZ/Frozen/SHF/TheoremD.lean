module
-- FROZEN_ANCHOR_PREFIX_BEGIN

import KPZ.Proofs.SHF.Main.TheoremD
public import KPZ.Statements.SHF.FreeEnergy

/-!
# Theorem D of paper 3: free energy of the flow

Source: `paper-shf/sections/01-introduction.tex:232-249`. The statement is `KPZ.SHF.TheoremD.Stmt` of
`KPZ/Statements/SHF/FreeEnergy.lean`, written out; the docstring there quotes the printed statement and says how the
Lean form departs from it. Frozen on 20 December 2026 with the authors' approval: a change of this statement, or of
a definition it uses, needs their approval.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace KPZ.SHF

/-- **Theorem D of paper 3**: free energy of the flow. -/
theorem theoremD :
    ∀ η : Mollifier, ∃ C T₀ : ℝ, 0 < C ∧ ∃ Cp : ℝ → ℝ, (∀ p, 0 < Cp p) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z₀ : Flow Ω),
      IsRefLimitPoint η P Z₀ →
      let γ₀ := gammaZero η (thetaStar η) P Z₀
      γ₀ < 0 ∧
      ∀ θ : ℝ,
        let Z := dilate (unitLength η θ) Z₀
        let R2 := unitLength η θ ^ 2
        let A := flowSize P Z R2
        let G : ℝ → Ω → ℝ := fun T => flowGain Z R2 0 T 0 0
        gammaZero η θ P Z = γ₀ ∧
        -- (a)
        (∀ b p : ℝ, 0 < b → 1 ≤ p →
          Tendsto (fun T => eLpNorm (fun ω => flowGain Z b 0 T 0 0 ω / T - γ₀ * Real.exp θ)
            (ENNReal.ofReal p) P) atTop (𝓝 0)) ∧
        -- (b)
        (∀ T : ℝ, 2 * R2 < T →
          -C ≤ γ₀ * Real.exp θ * T - ∫ ω, G T ω ∂P ∧
          γ₀ * Real.exp θ * T - ∫ ω, G T ω ∂P ≤ C * min (A T) ((T / R2) ^ (3 / 5 : ℝ)) ∧
          ∀ p : ℝ, 1 ≤ p → eLpNorm (fun ω => G T ω - γ₀ * Real.exp θ * T) (ENNReal.ofReal p) P ≤
            ENNReal.ofReal (Cp p * A T)) ∧
        -- (c)
        (∀ T z : ℝ, T₀ * R2 ≤ T → 0 ≤ z →
          ENNReal.ofReal (Real.exp (-C * (1 + z) ^ 2)) ≤
            P {ω | γ₀ * Real.exp θ * T + z * A T ≤ G T ω}) ∧
        -- (d)
        ∀ d p : ℝ, 0 < d → 1 ≤ p →
          Tendsto (fun t => eLpNorm (fun ω => diskLog Z t (d * Real.sqrt t) ω / t -
            γ₀ * Real.exp θ) (ENNReal.ofReal p) P) atTop (𝓝 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact KPZ.SHF.TheoremD.proof
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZ.SHF
-- FROZEN_ANCHOR_SUFFIX_END
