module

public import SigmaModel.Defs.Scales
public import SigmaModel.Defs.Spins
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Screening scales and profiles
x.s1415.scale, x.s1415.distP, x.s1415.slow, x.s1415.profile and
u.s1415.filter, L5705–L5723, L5773, L5812–L5835, L5856–L5867 and L6051–L6054.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory

namespace SigmaModel

noncomputable section

/-- The entry scale, in its paper domain where j₀ ≤ N. -/
def screenBase (n L j₀ : ℕ) (H β : ℝ) : ℕ := L ^ (gridTop n L H β - j₀)

/-- Spacing S at the k-th screening scale, L6083 and L6143. -/
def screenSpacing (L k r₀ : ℕ) : ℕ := L ^ k * r₀

/-- The sparse-tiling scale W. -/
def screenWidth (r₀ : ℕ) : ℕ := 16 * r₀

/-- The logarithmic weight, used at strictly positive lengths. -/
def screenLog (r₀ t : ℝ) : ℝ := 1 + max 0 (Real.log (r₀ / t))

/-- Shortest graph distance when all sites of P are identified. The set includes
the direct route, so P empty gives the original distance. -/
def screenDist {t w : ℕ} (P : Finset (Site t w)) (x y : Site t w) : ℕ :=
  sInf ({siteDist x y} ∪ {d | ∃ p ∈ P, ∃ q ∈ P, d = siteDist x p + siteDist q y})

/-- Distance to a site set in the contracted graph. Distance to the empty set is ∞. -/
def screenDistSet {t w : ℕ} (P D : Finset (Site t w)) (x : Site t w) : ℕ∞ :=
  ⨅ y : D, (screenDist P x y : ℕ∞)

/-- Slowed speeds for E containing P. The distance to E can be taken after
collapsing P, since all of P is already in E. -/
def screenSpeed {t w : ℕ} (h ε εloc : ℝ) (E : Finset (Site t w)) (x : Site t w) : ℝ :=
  if E.Nonempty then
    min h (ε + εloc * (sInf {d : ℕ | ∃ y ∈ E, d = siteDist x y} : ℕ))
  else h

/-- D_* is the site remainder of the subdivision. -/
def screenSlowSites {t w : ℕ} (X : Finset (Site t w)) (s : Site t w → ℝ) :
    Finset (Site t w) := X.filter fun x => s x < 1

/-- Ancestor at side L^j of a point in a tiling aligned at o.
The tiling is clipped only by choosing X as a union of whole top tiles. -/
def screenTile {t w : ℕ} (o : Site t w) (ℓ : ℕ) (x : Site t w) : Finset (Site t w) :=
  let i := (x.1 - o.1).valMinAbs / (ℓ : ℤ)
  let j := (x.2 - o.2).valMinAbs / (ℓ : ℤ)
  square (o + ((↑(i * (ℓ : ℤ)) : ZMod t), (↑(j * (ℓ : ℤ)) : ZMod w))) ℓ

/-- D_(L^j) for a top tiling of side L^J. A retained tile is eligible and
every strict ancestor up to the top failed. -/
def screenRetained {t w : ℕ} (X : Finset (Site t w)) (o : Site t w) (L J j : ℕ)
    (s : Site t w → ℝ) : Finset (Site t w) :=
  X.filter fun x => j ≤ J ∧ (∀ y ∈ screenTile o (L ^ j) x, (L ^ j : ℕ) ≤ s y) ∧
    ∀ i ∈ Finset.Ioc j J, ∃ y ∈ screenTile o (L ^ i) x, s y < (L ^ i : ℕ)

/-- The scalar resolvent function used in L5812 and L6053. -/
def screenResolvent (β h z : ℝ) : ℝ := (1 + h ^ 2 * z / β)⁻¹

/-- Average of the scalar waves, on the nonnegative spectrum. -/
def screenWaveFilter (β r₀ z : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.cos (t * r₀ * Real.sqrt (z / β))

/-- Lower radius u of the profile. -/
def screenProfileInner (r₀ εloc : ℝ) : ℝ := 100 * r₀ / εloc

/-- The factor a_f. -/
def screenProfileLog (u v : ℝ) : ℝ := Real.log (v / u)

/-- Smooth radial cutoff used in the annular average (L5856). The regularity is `∞`; in Mathlib
`⊤` means analytic, and no analytic function has these values. -/
def IsScreenCutoff (χ : Amb 2 → ℝ) : Prop :=
  ContDiff ℝ ∞ χ ∧ (∀ x y, ‖x‖ = ‖y‖ → χ x = χ y) ∧
    (∀ x, ‖x‖ ≤ 1 → χ x = 1) ∧ (∀ x, 2 ≤ ‖x‖ → χ x = 0)

/-- The literal annular integral. Its denominator is positive for v ≥ e u and u > 0. -/
def screenProfile (χ : Amb 2 → ℝ) (u v : ℝ) (z : Amb 2) : ℝ :=
  (screenProfileLog u v)⁻¹ * ∫ t in u..v, χ (t⁻¹ • z) / t

/-- A translated profile, using the centered displacement on a periodic patch. -/
def screenProfileAt {t w : ℕ} (f : Amb 2 → ℝ) (y x : Site t w) : ℝ :=
  f (WithLp.toLp 2 ![((x.1 - y.1).valMinAbs : ℝ), ((x.2 - y.2).valMinAbs : ℝ)])

/-- The bound D(f_y) in L5867. -/
def screenProfileSingleBound (u v : ℝ) : ℝ := (screenProfileLog u v)⁻¹

/-- The bound D(f_y-f_z) in L5867, with d the Euclidean distance between centres. -/
def screenProfileDiffBound (u v d : ℝ) : ℝ :=
  d ^ 2 / (u ^ 2 * screenProfileLog u v ^ 2)

end

end SigmaModel
