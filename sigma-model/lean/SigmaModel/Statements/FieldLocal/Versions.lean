module

public import SigmaModel.Statements.FieldLocal.Topology
public import SigmaModel.Statements.Field.SpinPaths
public import SigmaModel.Statements.Field.Anchor
public import SigmaModel.Statements.Field.LimitLaws

/-! # u.model.local-topology (L487–L504, L8297, L8309–L8313)

Local paths of the spins and the common Gaussian limit.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff SchwartzMap NNReal

namespace SigmaModel

/-- L487–L494, L8309–L8313. On every admissible realization, `FieldSpinPaths.Stmt`
gives the measurable cutoff paths at all indices, even before taking the limit.
The integral identity ensures compatibility and reality pointwise. Use
`FieldLocalClosed.Stmt` for measurability of the local path. The measurable direction
and nonzero anchor come from `FieldAnchorNonzero.Stmt`. Replace the null exceptional
direction by a fixed unit vector to obtain the sphere-valued random variable. -/
def FieldLocalSpinPaths.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (h : E2 → ℝ), IsAnchorWeight h →
    ∀ T ε : ℝ, 0 < T → 0 < ε → ∀ χ : ℕ → 𝓢(E2, ℂ), IsFieldCutoffExhaustion χ →
    ∀ (β : ℝ) (R : ℕ) [NeZero R] (r B : ℝ), 3 ≤ R → IsRemaining n β r B →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (q : ℝ≥0 → Ω → Config (Site R R) n), IsLangevin β R P q →
      ∃ (D : Ω → Sph n) (X : Ω → LocalFieldPath n ε T χ),
        IsLocalSpinSample P β r B h q D X

/-- L499–L504, L8297, L8309–L8313. Given all the versions on the same noise space,
they are compatible a.e. across the countable family. Testing the cutoff map
(`FieldCutoffMap.Stmt`) gives the smaller version and
`FieldCutoffVersionUnique.Stmt` gives equality of paths. Reality follows from
`IsLimitPath` and the zero noise test (`FieldLimitLaw.Stmt`); use countable
separating real tests and dense times. The kernel tests are square integrable
by the kernel clause of `TheoremG.Stmt` (also `FieldPast.Stmt`).
Measurable versions of the countably many paths can be changed to the zero
family off the closed compatible subspace (`FieldLocalClosed.Stmt`).
The direction has its prescribed spherical law by `IsLimitData.uniform`. -/
def FieldLocalVersions.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (h : E2 → ℝ), IsAnchorWeight h →
    ∀ T ε : ℝ, 0 < T → 0 < ε → ∀ χ : ℕ → 𝓢(E2, ℂ), IsFieldCutoffExhaustion χ →
    (∀ t : ℝ, 0 ≤ t → ∀ f : E2 → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      MemLp (limitKernel h t f) 2 (volume : Measure (ℝ × E2))) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (E : Ω → Amb n) (W : (ℝ × E2 → ℝ) → Ω → Amb n), IsLimitData P E W →
    ∀ Y : ℕ → Ω → PathSpace n ε T,
      (∀ j, AEMeasurable (Y j) P ∧ IsLimitPath P E W h (fun x => (χ j x).re) (Y j)) →
      ∃ (D : Ω → Sph n) (Z : Ω → LocalFieldPath n ε T χ),
        Measurable (fun o => (E o, Z o)) ∧ Measurable (fun o => (D o, Z o)) ∧
        (∀ᵐ o ∂P, (D o : Amb n) = E o) ∧ IsLocalLimitPath P E W h Z ∧
        ∀ j, (fun o => (Z o).val j) =ᵐ[P] Y j

end SigmaModel
