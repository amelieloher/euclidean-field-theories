module

public import SigmaModel.Defs.FieldLimit.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # x.s1719.field-scale, l.field.values, p.field.drift (L7890–L7896, L7942–L7946,
L7964, L8062–L8076) -/

@[expose] public section

open MeasureTheory
open scoped ContDiff ENNReal

namespace SigmaModel

/-- x.s1719.field-scale (L7890–L7896). Compact support gives integrability
of the cut profile. The finite weighted jet gives integrability of the discarded tail. -/
def FieldLocalization.Stmt : Prop :=
  ∀ (ζ h : E2 → ℝ), IsFieldCutoff ζ → IsAnchorWeight h →
    ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ m : ℝ, 1 ≤ m →
    ∀ f : E2 → ℝ, ContDiff ℝ j f → fieldJet j f < (⊤ : ℝ≥0∞) →
      let g := fieldLocalize ζ h m f
      Integrable f ∧ Integrable g ∧ ContDiff ℝ j g ∧
      (∀ x, 2 * m < ‖x‖ → g x = 0) ∧ (∫ x, g x) = (∫ x, f x) ∧
      eLpNorm g 1 volume ≤ eLpNorm f 1 volume ∧
      fieldJet j g ≤ ENNReal.ofReal C * fieldJet j f ∧
      ((∀ x, m < ‖x‖ → f x = 0) → fieldLocalize ζ h m f = f)

/-- l.field.values (L7942–L7946), including e.field.weights. The finite support
follows from the half-open grid and `FieldLocalization.Stmt`. Use `Bg.CellJensen.Stmt`
and the translation bounds for the first derivative. -/
def FieldWeights.Stmt : Prop :=
  ∀ (ζ h : E2 → ℝ), IsFieldCutoff ζ → IsAnchorWeight h →
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℝ, 1 ≤ m →
    ∀ f : E2 → ℝ, ContDiff ℝ 1 f → fieldJet 1 f < (⊤ : ℝ≥0∞) →
      let w := fieldWeight m⁻¹ (fieldLocalize ζ h m f)
      (Function.support w).Finite ∧ (∑' z, w z) = ∫ x, f x ∧
      ∑ i : Fin 2,
        ((∑' z, |w z|) + m * Real.sqrt (∑' z, w z ^ 2) +
          m * (∑' z, |w (z + Bg.latticeStep i) - w z|) +
          m ^ 2 * Real.sqrt (∑' z, (w (z + Bg.latticeStep i) - w z) ^ 2)) ≤
        C * (fieldJet 1 f).toReal

/-- l.field.values (L7942, L7964), the deterministic covariance of cell masses.
Use orthogonality of cell means and `Bg.CellPoincareL2.Stmt`. Finiteness of the jets
and `FieldLocalization.Stmt` justify all integrals and sums. -/
def FieldWeightCovariance.Stmt : Prop :=
  ∀ (ζ h : E2 → ℝ), IsFieldCutoff ζ → IsAnchorWeight h →
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℝ, 1 ≤ m →
    ∀ (f g : E2 → ℝ), ContDiff ℝ 1 f → ContDiff ℝ 1 g →
      fieldJet 1 f < (⊤ : ℝ≥0∞) → fieldJet 1 g < (⊤ : ℝ≥0∞) →
      let w := fieldWeight m⁻¹ (fieldLocalize ζ h m f)
      let v := fieldWeight m⁻¹ (fieldLocalize ζ h m g)
      Integrable (fun x => f x * g x) ∧
      |m ^ 2 * (∑' z, w z * v z) - ∫ x, f x * g x| ≤
        C * (fieldJet 1 f).toReal * (fieldJet 1 g).toReal / m ^ 2

/-- x.s1719.field-scale (L7890), the two planar cutoff radii admit a smooth choice. -/
theorem exists_fieldCutoff : ∃ ζ : E2 → ℝ, IsFieldCutoff ζ := by
  let ζ : ContDiffBump (0 : E2) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  refine ⟨ζ, ζ.contDiff, fun x => ⟨ζ.nonneg, ζ.le_one⟩, ?_, ?_⟩
  · intro x hx
    exact ζ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hx)
  · intro x hx
    exact ζ.zero_of_le_dist (by simpa only [dist_zero_right] using hx.le)

end SigmaModel

