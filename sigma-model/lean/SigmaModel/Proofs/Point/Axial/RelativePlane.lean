module

public import SigmaModel.Statements.Point.Tail
public import SigmaModel.Statements.Point.Limit
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry

/-!
# PointRelativePlane (L7800–L7804)

A fixed pair of plane sites has the same graph distance on sufficiently large tori.
The closed relative bound then passes through the scalar correlation limit.
-/

public section

open MeasureTheory Filter
open scoped Topology

namespace SigmaModel

/-- The graph distance of two fixed plane sites is preserved on sufficiently large squares. -/
theorem PointRelativePlane.eventually_siteDist (x y : Site 0 0) :
    ∀ᶠ R : ℕ in atTop,
      siteDist (toTorus (R + 3) x) (toTorus (R + 3) y) = siteDist x y := by
  let a : ℤ := coordInt x.1 - coordInt y.1
  let b : ℤ := coordInt x.2 - coordInt y.2
  filter_upwards [eventually_ge_atTop (2 * a.natAbs + 2 * b.natAbs)] with R hR
  have ha : 2 * a ∈ Set.Ioc (-(R + 3 : ℕ) : ℤ) (R + 3 : ℕ) := by
    constructor <;> omega
  have hb : 2 * b ∈ Set.Ioc (-(R + 3 : ℕ) : ℤ) (R + 3 : ℕ) := by
    constructor <;> omega
  change ((coordInt x.1 : ZMod (R + 3)) - (coordInt y.1 : ZMod (R + 3))).valMinAbs.natAbs +
    ((coordInt x.2 : ZMod (R + 3)) - (coordInt y.2 : ZMod (R + 3))).valMinAbs.natAbs = _
  rw [← Int.cast_sub, ← Int.cast_sub]
  change (a : ZMod (R + 3)).valMinAbs.natAbs +
    (b : ZMod (R + 3)).valMinAbs.natAbs = _
  rw [Bg.PathGeometry.centered_cast a (Or.inr ha), Bg.PathGeometry.centered_cast b (Or.inr hb)]
  rfl

theorem PointRelativePlane.proof_of (hLimit : PointCorrelationLimit.Stmt) :
    PointRelativePlane.Stmt := by
  intro n hn a ha l hl C B₀ hB₀ hTor β μ _ hμ x y t ht B hB hlarge
  have hβ : 0 < β := (by positivity : 0 < (2 * Real.pi)⁻¹).trans_le hB.2.1
  obtain ⟨N, hN⟩ := exists_nat_ge (a * rBeta n β)
  have hbound : ∀ᶠ R : ℕ in atTop,
      |corrHarmonic (torusLaw β (R + 3) (R + 3) n) l t
        (toTorus (R + 3) x) (toTorus (R + 3) y) -
        (B / β) ^ harmonicExponent n l| ≤ C / B * (B / β) ^ harmonicExponent n l := by
    filter_upwards [eventually_ge_atTop N, PointRelativePlane.eventually_siteDist x y]
      with R hR hd
    have hside : a * rBeta n β ≤ (R + 3 : ℕ) :=
      hN.trans (by exact_mod_cast (show N ≤ R + 3 by omega))
    apply hTor β (R + 3) (by omega) hside _ _ t ht B _ hlarge
    rw [hd]
    exact hB
  exact le_of_tendsto ((hLimit n hn β hβ μ hμ l x y t ht).sub_const _ |>.abs) hbound

end SigmaModel
