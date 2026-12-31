module

public import SigmaModel.Statements.Bg.Lattice.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# b.cell-poincare

For `e.field.split` (L7912–L7927) and `l.field.increments` (L8120–L8135),
the parent side and subdivision are supplied by the observation grid, and the
test has integrable translation differences bounded by its variation times
the displacement. `l.field.values` uses the smooth square-average estimate
at L7942 and L7964. The normalized localized indicators at L8280 are also covered.

The square-integral estimate can be adapted from drift-lean,
`IsotropicDrift/Proofs/UpdateStage3/Poincare.lean`,
`IsotropicDrift.UpdateStage3.stage3_poincare_cube_sq` (`LICENSE`, Apache 2.0).
Use the smooth gradient and ignore the null cell boundary.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ContDiff

namespace SigmaModel.Bg

/-- The translation form of the variation bound. The integrable input in the statements
ensures all the translated differences are integrable. -/
def HasTranslationVariation (f : Amb 2 → ℝ) (V : ℝ) : Prop :=
  ∀ h : Amb 2, (∫ x, |f (x + h) - f x|) ≤ V * ‖h‖

/-- The literal mass on a grid square. -/
noncomputable def cellMass (f : Amb 2 → ℝ) (a : Amb 2) (h : ℝ) (z : Lattice) : ℝ :=
  ∫ x in gridCell a h z, f x

/-- The constant is universal, including uniformity in the subdivision and grid origin.
`L = 1` gives zero on the left. The two fields provide absolute summability and both
bounds of the minimum in L7926. -/
def CellPoincare.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (f : Amb 2 → ℝ), Integrable f →
    ∀ V : ℝ, 0 ≤ V → HasTranslationVariation f V →
    ∀ (a : Amb 2) (h : ℝ) (L : ℕ), 0 < h → 0 < L →
      let weight := fun z : Lattice => ∑ k : Fin 2 → Fin L,
        |cellMass f a (h / L) (fun i => (L : ℤ) * z i + ((k i : ℕ) : ℤ)) -
          cellMass f a h z / (L : ℝ) ^ 2|
      Summable weight ∧ (∑' z, weight z) ≤ min (2 * (∫ x, |f x|)) (C * h * V)

/-- Jensen's square estimate at L8109, with summability over the entire grid. -/
def CellJensen.Stmt : Prop :=
  ∀ (f : Amb 2 → ℝ), MemLp f 2 volume →
    ∀ (a : Amb 2) (h : ℝ), 0 < h →
      (∀ z, IntegrableOn f (gridCell a h z)) ∧
      Summable (fun z => cellMass f a h z ^ 2) ∧
      (∑' z, cellMass f a h z ^ 2) ≤ h ^ 2 * ∫ x, |f x| ^ 2

/-- The constant is universal. The smooth inputs at L7964 and the dual tests at L8289
supply the first derivatives. This is stated locally to allow a sum over a finite
partition or the whole grid, using the same bound on each cell. -/
def CellPoincareL2.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (f : Amb 2 → ℝ), ContDiff ℝ 1 f →
    ∀ (a : Amb 2) (h : ℝ), 0 < h →
      let D := planeCell a h
      let avg := (∫ x in D, f x) / h ^ 2
      (∫ x in D, |f x - avg| ^ 2) ≤ C * h ^ 2 * ∫ x in D, ‖fderiv ℝ f x‖ ^ 2

/-- The constant is universal. L8280 supplies a fixed smooth cutoff with first
derivative bounded by `B`. The variation bound includes the boundary and interior terms. -/
def CellCutoffVariation.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (χ : Amb 2 → ℝ) (B : ℝ), ContDiff ℝ 1 χ →
    (∀ x, |χ x| ≤ B ∧ ‖fderiv ℝ χ x‖ ≤ B) →
    ∀ (a : Amb 2) (h : ℝ), 0 < h →
      let f := (planeCell a h).indicator (fun x => χ x / h ^ 2)
      Integrable f ∧ MemLp f 2 volume ∧
      (∫ x, |f x|) ≤ B ∧ (∫ x, |f x| ^ 2) ≤ B ^ 2 / h ^ 2 ∧
      HasTranslationVariation f (C * B * (1 + h⁻¹))

/-- The two translation bounds for smooth tests, with the gradient norms as the constants. -/
def SmoothTranslationVariation.Stmt : Prop :=
  ∀ f : Amb 2 → ℝ, ContDiff ℝ 1 f →
    (Integrable (fderiv ℝ f) → HasTranslationVariation f (∫ x, ‖fderiv ℝ f x‖)) ∧
    (MemLp (fderiv ℝ f) 2 volume → ∀ h : Amb 2,
      (∫ x, |f (x + h) - f x| ^ 2) ≤ ‖h‖ ^ 2 * ∫ x, ‖fderiv ℝ f x‖ ^ 2)

end SigmaModel.Bg
