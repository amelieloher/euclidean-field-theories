module

public import SigmaModel.Proofs.Step.WindowTail.Geometry
public import SigmaModel.Proofs.Exp.Region.Geometry

/-! The short retained supports lie well inside the gather ball. Separated origins
with short supports have disjoint read regions (L2036–L2055). -/

public section

namespace SigmaModel.WindowRetained

open Classical Finset

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
  (X : StepOn 𝕜 n Lattice Lattice)

theorem short_support_radius (hT : X.T' = Periods.plane) (hg : X.g.IsLawful)
    (hside : (1000 : ℝ) ≤ X.g.side) (hM : (100 : ℝ) ≤ X.M')
    (hMM' : (X.M : ℝ) ≤ 2 * X.M') {o y : Lattice}
    (hy : y ∈ wide X.g X.T' X.M 22 {o}) :
    Periods.plane.dist o y ≤ (X.M' : ℝ) / 4 := by
  obtain ⟨z,hz,hd⟩ := ExpRegion.wide_dist X hy hg
  rw [Finset.mem_singleton.mp hz,hT] at hd
  apply le_of_mul_le_mul_left _ (by linarith : 0 < (X.g.side : ℝ))
  refine hd.trans ?_
  nlinarith only [hside,hM,hMM',
    mul_nonneg (show 0 ≤ (X.g.side : ℝ) - 1000 by linarith)
      (show 0 ≤ (X.M' : ℝ) / 4 - 3 by linarith)]

/-- Origins in the inner half-ball have all short support sets in the gather ball. -/
theorem interior_short_support (hT : X.T' = Periods.plane) (hg : X.g.IsLawful)
    (hside : (1000 : ℝ) ≤ X.g.side) (hM : (100 : ℝ) ≤ X.M')
    (hMM' : (X.M : ℝ) ≤ 2 * X.M') {Y o : Lattice}
    (ho : Periods.plane.dist Y o ≤ (X.M' : ℝ) / 2) :
    wide X.g X.T' X.M 22 {o} ⊆ Periods.plane.ball X.M' Y := by
  intro y hy
  apply (WindowTail.ball_iff Y y X.M').mpr
  have h := short_support_radius X hT hg hside hM hMM' hy
  linarith [Tools.dist_triangle Periods.plane Y o y]

/-- Two such supports cannot overlap at origins farther apart than half the gather radius. -/
theorem outer_short_support_disjoint (hT : X.T' = Periods.plane) (hg : X.g.IsLawful)
    (hside : (1000 : ℝ) ≤ X.g.side) (hM : (100 : ℝ) ≤ X.M')
    (hMM' : (X.M : ℝ) ≤ 2 * X.M') {Y o : Lattice}
    (ho : (X.M' : ℝ) / 2 < Periods.plane.dist Y o) :
    Disjoint (wide X.g X.T' X.M 22 {Y}) (wide X.g X.T' X.M 22 {o}) := by
  rw [Finset.disjoint_left]
  intro y hy hyo
  have h₁ := short_support_radius X hT hg hside hM hMM' hy
  have h₂ := short_support_radius X hT hg hside hM hMM' hyo
  have ht := Tools.dist_triangle Periods.plane Y y o
  rw [Tools.dist_symm Periods.plane y o] at ht
  linarith

end SigmaModel.WindowRetained

