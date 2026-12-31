module

public import SigmaModel.Statements.FieldLocal.Versions
public import SigmaModel.Statements.Main

/-! # u.model.local-topology (L515–L524, L8308–L8314)

The local-topology corollary of Theorem G.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff SchwartzMap NNReal

namespace SigmaModel

/-- L515–L522, proved at L8308–L8314. For every exhaustion of
the plane, the anchored field has local paths on every admissible realization.
The limit is one jointly measurable local path on the noise space of Theorem G,
with all its cutoff versions. The sphere-valued directions agree a.e. with
the ambient directions of Theorem G. Kernel integrability comes from its
second clause. The uniform threshold is independent of the realization,
as in `TheoremG.Stmt`; existence and measurability use
`FieldLocalSpinPaths.Stmt` and `FieldLocalVersions.Stmt`, and the passage to
local paths uses `FieldLocalTopology.Stmt`. That `LocalFieldPath` is the local
space of L522, with the topology of all cutoff norms and independent of the
exhaustion, is `FieldLocalIdentification.Stmt`: read both together. That the
process exists on every torus is the first clause of `TheoremG.Stmt`. -/
def FieldLocalConvergence.Stmt : Prop :=
  FieldCutoffExhaustion.Stmt ∧
  ∀ n : ℕ, 3 ≤ n →
    ∀ a : ℝ, 0 < a → ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ h : E2 → ℝ, IsAnchorWeight h →
      ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
        (E : Ω' → Amb n) (W : (ℝ × E2 → ℝ) → Ω' → Amb n), IsLimitData P' E W ∧
        (∀ t : ℝ, 0 ≤ t → ∀ f : E2 → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
          MemLp (limitKernel h t f) 2 (volume : Measure (ℝ × E2))) ∧
        ∀ T ε : ℝ, 0 < T → 0 < ε → ∀ χ : ℕ → 𝓢(E2, ℂ), IsFieldCutoffExhaustion χ →
          ∃ (D : Ω' → Sph n) (Y : Ω' → LocalFieldPath n ε T χ),
            Measurable (fun o => (E o, Y o)) ∧ Measurable (fun o => (D o, Y o)) ∧
            (∀ᵐ o ∂P', (D o : Amb n) = E o) ∧ IsLocalLimitPath P' E W h Y ∧
            (∀ β : ℝ, β₀ ≤ β → ∀ (R : ℕ) [NeZero R], 3 ≤ R → a * rBeta n β ≤ R →
              ∀ r B : ℝ, IsRemaining n β r B →
              ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
                (q : ℝ≥0 → Ω → Config (Site R R) n), IsLangevin β R P q →
                ∃ (D₀ : Ω → Sph n) (X : Ω → LocalFieldPath n ε T χ),
                  IsLocalSpinSample P β r B h q D₀ X) ∧
            ∀ (G : BoundedContinuousFunction (Sph n × LocalFieldPath n ε T χ) ℝ)
              (η : ℝ), 0 < η →
              ∃ M : ℝ, 1 ≤ M ∧ ∀ β : ℝ, β₀ ≤ β →
                ∀ (R : ℕ) [NeZero R], 3 ≤ R → a * rBeta n β ≤ R →
                ∀ r B : ℝ, M ≤ r → M ≤ B → IsRemaining n β r B →
                ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
                  (q : ℝ≥0 → Ω → Config (Site R R) n), IsLangevin β R P q →
                  ∀ (D₀ : Ω → Sph n) (X : Ω → LocalFieldPath n ε T χ),
                    IsLocalSpinSample P β r B h q D₀ X →
                    |∫ o, G (D₀ o, X o) ∂P - ∫ o, G (D o, Y o) ∂P'| ≤ η

end SigmaModel
