module

public import SigmaModel.Defs.Dynamics
public import SigmaModel.Defs.Mob.Direction
public import SigmaModel.Defs.Point.Correlation
public import SigmaModel.Statements.Bg.Lattice.CellPoincare
public import Mathlib.Analysis.InnerProductSpace.Laplacian

/-! # x.s1719.field-scale (L7883–L7904, L7912–L7921)

Cell weights live on the plane, with the origin at a cell corner. Only the site
lookup reduces modulo the period. The microscopic spin field and anchor are fixed
by `SigmaModel.Defs.Dynamics`.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff ENNReal NNReal

namespace SigmaModel

noncomputable section

/-- The scale before rounding to the grid, L7885. -/
def fieldMin (r B : ℝ) : ℝ := min r (B ^ (1 / 6 : ℝ))

/-- The selected grid level, L7885, on the domain of `FieldScale.Stmt`. -/
def fieldLevel (L : ℕ) (r B : ℝ) : ℕ := ⌊Real.log (r / fieldMin r B) / Real.log L⌋₊

/-- The number of selected cells per unit of rescaled length, L7886. -/
def fieldSide (L : ℕ) (r B : ℝ) : ℝ := r / (L : ℝ) ^ fieldLevel L r B

/-- The cutoff of L7890. Smooth is `∞` in the extended differentiability order. -/
structure IsFieldCutoff (ζ : E2 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ζ
  unitInterval : ∀ x, ζ x ∈ Set.Icc (0 : ℝ) 1
  one : ∀ x, ‖x‖ ≤ 1 → ζ x = 1
  zero : ∀ x, 2 < ‖x‖ → ζ x = 0

/-- Preserve the integral when cutting off a profile, L7890–L7892. -/
def fieldLocalize (ζ h : E2 → ℝ) (m : ℝ) (f : E2 → ℝ) : E2 → ℝ :=
  let cut := fun x => ζ (m⁻¹ • x)
  fun x => cut x * f x + (∫ y, (1 - cut y) * f y) * h x

/-- Weighted derivative norm from L7892, in the equivalent operator norms of the derivatives. -/
def fieldJet (j : ℕ) (f : E2 → ℝ) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (j + 1), ⨆ x : E2,
    ENNReal.ofReal ((1 + ‖x‖) ^ 8 * ‖iteratedFDeriv ℝ k f x‖)

/-- The positive Laplacian of L7902, with the opposite sign to the heat generator. -/
def fieldLap (f : E2 → ℝ) : E2 → ℝ := -InnerProductSpace.laplacianWithin f Set.univ

/-- Cell weight at rescaled mesh size `s`. -/
def fieldWeight (s : ℝ) (f : E2 → ℝ) (z : Lattice) : ℝ := Bg.cellMass f 0 s z

/-- Microscopic corner of a cell of side `s`, including negative indices. -/
def fieldCorner (t w s : ℕ) (z : Lattice) : Site t w :=
  Bg.reduceSite t w (fun i => (s : ℤ) * z i)

/-- The direction `y_Z` from p.mob.direction, read using the Mob offset convention. -/
def fieldDirection {t w n L : ℕ} [NeZero L]
    (ρ : ℝ → ℝ) (c : ℝ) (S : ℕ → ℝ) (i : ℕ) (z : Lattice)
    (q : Config (Site t w) n) : Amb n :=
  mobDirection (L := L) ρ c S i
    (ambient (mobCellSpins (s := L ^ i) (fieldCorner t w (L ^ i) z) q))

/-- Ambient extension of the smooth average of L7898, also used for its derivatives.
The sum is finite on the support in L7890–L7896. -/
def fieldSmoothAmbient {t w n L : ℕ} [NeZero L]
    (ρ : ℝ → ℝ) (c : ℝ) (S : ℕ → ℝ) (i : ℕ) (m : ℝ)
    (ζ h f : E2 → ℝ) (q : Site t w → Amb n) : Amb n :=
  Real.sqrt (S i) • ∑' z : Lattice,
    fieldWeight m⁻¹ (fieldLocalize ζ h m f) z •
      mobDirection (L := L) ρ c S i
        (fun x => q (mobSite (fieldCorner t w (L ^ i) z) x))

/-- The restriction of the ambient extension to spin configurations. -/
def fieldSmooth {t w n L : ℕ} [NeZero L]
    (ρ : ℝ → ℝ) (c : ℝ) (S : ℕ → ℝ) (i : ℕ) (m : ℝ)
    (ζ h f : E2 → ℝ) (q : Config (Site t w) n) : Amb n :=
  fieldSmoothAmbient (L := L) ρ c S i m ζ h f (ambient q)

/-- The rescaled original spins tested against a profile, L7917. -/
def fieldSpinValue {R n : ℕ} (β r B : ℝ) (f : E2 → ℝ)
    (q : Config (Site R R) n) : Amb n :=
  ∫ x, f x • rescaledField β r B (fun _ => q) 0 x

/-- The anchored original spins tested against a profile, L8098–L8102. -/
def fieldAnchoredValue {R n : ℕ} (β r B : ℝ) (h f : E2 → ℝ)
    (q : ℝ≥0 → Config (Site R R) n) (t : ℝ) : Amb n :=
  ∫ x, f x • anchoredField β r B h q t x

/-- The smooth anchor without the stiffness multiplier, L7898. -/
def fieldMeanAnchor {t w n L : ℕ} [NeZero L]
    (ρ : ℝ → ℝ) (c : ℝ) (S : ℕ → ℝ) (i : ℕ) (m : ℝ)
    (ζ h : E2 → ℝ) (q : Config (Site t w) n) : Amb n :=
  ∑' z : Lattice,
    fieldWeight m⁻¹ (fieldLocalize ζ h m h) z • fieldDirection (L := L) ρ c S i z q

/-- The input test may be a normalized indicator times a cutoff, L8093 and L8280. -/
def IsFieldBV (f : E2 → ℝ) (A V : ℝ) : Prop :=
  Measurable f ∧ Integrable f ∧ MemLp f 2 volume ∧ 0 ≤ V ∧
    (∀ x, A < ‖x‖ → f x = 0) ∧ (∃ K : ℝ, ∀ x, |f x| ≤ K) ∧
    Bg.HasTranslationVariation f V

/-- The inhomogeneous test norm with a prescribed variation bound, L8093. -/
def fieldBVSize (f : E2 → ℝ) (V : ℝ) : ℝ≥0∞ :=
  eLpNorm f 1 volume + eLpNorm f 2 volume + ENNReal.ofReal V

/-- The level-`i` approximation of L7914–L7916. Use on embedded cells,
including wrapped ones. The weight sum is finite for bounded support. -/
def fieldLevelAverage {t w n : ℕ} (L : ℕ) (β r B : ℝ) (S : ℕ → ℝ) (i : ℕ)
    (f : E2 → ℝ) (q : Config (Site t w) n) : Amb n :=
  (Real.sqrt (β / mobilityScale n β B) * mobAmplitude n β (S i)) •
    ∑' z : Lattice, fieldWeight ((L : ℝ) ^ i / r) f z •
      mobMean (mobAmplitude n β (S i)) (square (fieldCorner t w (L ^ i) z) (L ^ i)) q

/-- Contraction of real gradients, with the row index corresponding to the first test, L7903. -/
def fieldGamma {ι : Type*} [Fintype ι] {n : ℕ} (T : ℝ)
    (F G : (ι → Amb n) → Amb n) (q : Config ι n) : Matrix (Fin n) (Fin n) ℝ :=
  T • (mobJacobian F q * (mobJacobian G q).transpose)

end

end SigmaModel
