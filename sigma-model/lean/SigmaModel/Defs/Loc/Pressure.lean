module

public import SigmaModel.Defs.Plane
public import SigmaModel.Defs.Scales
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! t.loc.pressure and e.loc.det (L3115-L3128, L3138-L3155). -/

@[expose] public section

open MeasureTheory

namespace SigmaModel

/-- The `k`-th term of the shape series, indexed from zero. -/
noncomputable def locShapeTerm (r : ℝ) (k : ℕ) : ℝ :=
  Real.log (1 - Real.exp (-2 * Real.pi * (k + 1 : ℕ) * r))

/-- The aspect contribution to the reduced log determinant (L3118). -/
noncomputable def locRectShape (r : ℝ) : ℝ :=
  -Real.pi * r / 3 + 4 * ∑' k, locShapeTerm r k

/-- Unnormalized sphere area, from the area measure used by `sphUnif` (L208, L3117). -/
noncomputable def locSphereArea (n : ℕ) : ℝ :=
  (volume : Measure (Amb n)).toSphere Set.univ |>.toReal

/-- The shape correction to the excess (L3117), with `d = n - 1`. -/
noncomputable def locPressureShape (n : ℕ) (r : ℝ) : ℝ :=
  Real.log (locSphereArea n) -
    ((n : ℝ) - 1) / 2 * (Real.log (2 * Real.pi * r) + locRectShape r)

/-- The Gaussian bulk free energy in the tangent chart (L3152). -/
noncomputable def locGaussianBulk (n : ℕ) (b avgLog : ℝ) : ℝ :=
  -Real.log (locSphereArea n) + ((n : ℝ) - 1) / 2 *
    (Real.log (2 * Real.pi / b) - avgLog)

/-- The interval of aspect ratios used before any period is selected. -/
def LocAspect (r₀ r₁ : ℝ) (t w : ℕ) : Prop :=
  (t : ℝ) / w ∈ Set.Icc r₀ r₁

/-- The reference value of the excess (L3125). -/
noncomputable def locPressureRef (n : ℕ) (B : ℝ) (t w : ℕ) : ℝ :=
  ((n : ℝ) - 1) / 2 * Real.log B + locPressureShape n ((t : ℝ) / w)

/-- The error of t.loc.pressure (L3126). -/
noncomputable def locPressureErr (A w : ℕ) (B : ℝ) : ℝ :=
  (w : ℝ)⁻¹ ^ 2 + B ^ (-(1 / 2 : ℝ)) * (1 + Real.log B) ^ A

end SigmaModel

