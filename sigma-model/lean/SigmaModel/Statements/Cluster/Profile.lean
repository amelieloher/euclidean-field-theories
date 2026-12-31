module

public import SigmaModel.Defs.Cluster.Screening
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

/-!
# Annular profiles and the spectral filter
x.s1415.profile, L5856–L5867, and u.s1415.filter, L6051–L6054.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory

namespace SigmaModel

/-- x.s1415.profile, L5856. Mathlib's smooth transition supplies the cutoff. -/
def ScreenCutoff.Stmt : Prop := ∃ χ : Amb 2 → ℝ, IsScreenCutoff χ

/-- x.s1415.profile, L5856–L5860. Inputs: IsScreenCutoff and screenProfile.
The interval stays away from zero, so the defining integral is integrable.
Both derivative bounds use one constant depending only on the cutoff. The bound of `f` itself
serves the coefficients of the first tiles in L6034–L6041. -/
def ScreenProfile.Stmt : Prop :=
  ∀ χ : Amb 2 → ℝ, IsScreenCutoff χ → ∃ C : ℝ, 0 < C ∧
    ∀ u v : ℝ, 0 < u → Real.exp 1 * u ≤ v →
      (∀ z : Amb 2, IntervalIntegrable (fun t : ℝ => χ (t⁻¹ • z) / t) volume u v) ∧
      let f := screenProfile χ u v
      0 < screenProfileLog u v ∧ ContDiff ℝ ∞ f ∧ (∀ z, f (-z) = f z) ∧ (∀ z, |f z| ≤ C) ∧
      (∀ z, ‖z‖ ≤ u → f z = 1) ∧ (∀ z, 2 * v ≤ ‖z‖ → f z = 0) ∧
      ∀ (i : ℕ), 1 ≤ i → i ≤ 2 → ∀ z : Amb 2, 0 < ‖z‖ →
        ‖iteratedFDeriv ℝ i f z‖ ≤ C / (screenProfileLog u v * ‖z‖ ^ i)

/-- x.s1415.profile, L5862–L5867 and L5881–L5889.
Input: ScreenProfile.Stmt. The margin is imposed at y only. The one-bond
collar of the hole is included, so only bonds of I contribute to the score.
Distances between the two centres use their Euclidean displacement on the patch. -/
def ScreenProfileSupport.Stmt : Prop :=
  ∀ χ : Amb 2 → ℝ, IsScreenCutoff χ →
    ∀ (εloc : ℝ), 0 < εloc → εloc < 1 → ∀ (r₀ : ℕ), 0 < r₀ →
    let u := screenProfileInner r₀ εloc
    ∀ v : ℝ, Real.exp 1 * u ≤ v →
    ∀ (t w : ℕ), (t = 0 ∨ 3 ≤ t) → (w = 0 ∨ 3 ≤ w) →
    ∀ (X : Finset (Site t w)) (y z : Site t w),
    (∀ x ∉ X, 4 * v + 10 ≤ siteDist y x) →
    ((↑((z.1 - y.1).valMinAbs.natAbs) : ℝ) ^ 2 +
      (↑((z.2 - y.2).valMinAbs.natAbs) : ℝ) ^ 2 ≤ (3 * (r₀ : ℝ)) ^ 2) →
    let f := screenProfile χ u v
    (∀ x, max (x.1 - y.1).valMinAbs.natAbs (x.2 - y.2).valMinAbs.natAbs ≤ 8 * r₀ + 1 →
      screenProfileAt f y x = 1 ∧ screenProfileAt f z x = 1) ∧
    ∀ x, (∃ x' ∉ X, siteDist x x' ≤ 1) →
      screenProfileAt f y x = 0 ∧ screenProfileAt f z x = 0

/-- u.s1415.filter, L6051–L6054, used at L6055–L6068.
The cosine is continuous and integrable on the unit interval. -/
def ScreenWaveFilter.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (β r₀ z : ℝ), 0 < β → 0 ≤ r₀ → 0 ≤ z →
    let Q := screenWaveFilter β r₀ z
    let R := screenResolvent β r₀ z
    0 < R ∧ Q ^ 2 ≤ C * R ∧ (1 - Q) ^ 2 / R ≤ C * r₀ ^ 2 * z / β

end SigmaModel
