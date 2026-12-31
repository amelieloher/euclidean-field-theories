module

public import YMFlow.M1.Proofs.CubeGauge.Geo
public import YMFlow.M1.Proofs.CubeGauge.Path

/-!
# Statement 5.11 (CubeGauge): the flat region of a coarse link

Facts about a coarse link `e` whose neighbourhood of radius `(R₀+2) b` lies in the cube `Ỹ`: the plaquettes
near `e` are plaquettes of the cube, and the links of `ℤ⁴` near `0`, read in the translate of the periodic
extension of a fine field, are links of the cube.
-/

public section

namespace YMFlow.M1.CubeGauge

open YMFlow
open YMFlow.CubeGauge (InCornerCube)

variable {N : ℕ} {ε : ℝ}

theorem cube_of_ball (K : Construction N ε) {Lc Lf : ℕ+} (h : (Lf : ℕ) = K.b * Lc) (z : Pt (Torus Lf))
    (d : ℕ) (e : Link (Torus Lc))
    (hcube : ∀ x : Pt (Torus Lf), pdist x (coarsePt h e.1) ≤ (K.R₀ + 2) * K.b → InCornerCube z d x) :
    ∀ x : Pt (Torus Lf), pdist x (coarsePt h e.1) ≤ K.R₀ * K.b + 1 → InCornerCube z d x := by
  intro x hx
  refine hcube x (hx.trans ?_)
  have h3 := K.three_le_b
  have : (K.R₀ + 2) * K.b = K.R₀ * K.b + 2 * K.b := by ring
  omega

/-- The plaquettes near the coarse link `e` are plaquettes of the cube. -/
theorem plaqNear_bound (K : Construction N ε) {Lc Lf : ℕ+} (h : (Lf : ℕ) = K.b * Lc)
    (z : Pt (Torus Lf)) (d : ℕ) (e : Link (Torus Lc))
    (hcube : ∀ x : Pt (Torus Lf), pdist x (coarsePt h e.1) ≤ (K.R₀ + 2) * K.b → InCornerCube z d x)
    (U : Field (Torus Lf) (SU N)) (δ : ℝ)
    (hU : ∀ p : Plaq (Torus Lf), PlaqWithin (InCornerCube z d) p → absSU (hol U p) ≤ δ) :
    ∀ p ∈ plaqNear (coarsePos h e) (K.R₀ * K.b), absSU (hol U p) ≤ δ := fun p hp =>
  hU p (plaqWithin_of_near _ (cube_of_ball K h z d e hcube) p fun k => hp k)

/-- The link read in the translate of the periodic extension is a link of the torus near the coarse link. -/
theorem translate_periodic (K : Construction N ε) {Lc Lf : ℕ+} (h : (Lf : ℕ) = K.b * Lc)
    (e : Link (Torus Lc)) (U : Field (Torus Lf) (SU N)) (f : Link ℤ) :
    translate (coarseZ K.b (liftPt e.1)) (periodic Lf U) f =
      U ((fun k => (f.1 k : Torus Lf) + coarsePt h e.1 k), f.2) := by
  simp only [translate, periodic, projLink]
  congr 2
  funext k
  simp [proj, coarseZ, liftPt, coarsePt]

/-- The links of `ℤ⁴` near `0`, read in the translate of the periodic extension, are internal links of the cube. -/
theorem V_bound (K : Construction N ε) {Lc Lf : ℕ+} (h : (Lf : ℕ) = K.b * Lc) (z : Pt (Torus Lf))
    (d : ℕ) (e : Link (Torus Lc))
    (hcube : ∀ x : Pt (Torus Lf), pdist x (coarsePt h e.1) ≤ (K.R₀ + 2) * K.b → InCornerCube z d x)
    (U : Field (Torus Lf) (SU N)) (ρ : ℝ)
    (hU : ∀ f ∈ linksWithin (InCornerCube z d), absSU (U f) ≤ ρ) :
    ∀ f ∈ ballLinks (K.R₀ * K.b), absSU (translate (coarseZ K.b (liftPt e.1)) (periodic Lf U) f) ≤ ρ := by
  intro f hf
  rw [translate_periodic K h e U f]
  exact hU _ (ball_link_within _ (cube_of_ball K h z d e hcube) f hf)

end YMFlow.M1.CubeGauge
