module

public import SigmaModel.Statements.Ends.LocalTests
public import SigmaModel.Proofs.Bg.Sphere.Group.Compact
public import SigmaModel.Proofs.Ends.MarkMass.BallMass
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# u.cpt.mark-mass (P2:L1708, L1750–1753)

`CompactReplacementMarkMass.proof`: the product of Haar balls about prescribed rotations has
mass bounded below, uniformly for a bounded number of sites. Compactness of the rotation group
gives one lower bound for all balls of a fixed radius; the product formula does the rest.
-/

public section

open MeasureTheory Metric
open scoped ENNReal Matrix.Norms.Elementwise

namespace SigmaModel

theorem CompactReplacementMarkMass.proof : CompactReplacementMarkMass.Stmt := by
  intro μ hμ hHaar k ε hε
  let G := Matrix.specialOrthogonalGroup (Fin 3) ℝ
  let : MeasurableSpace G := borel G
  -- restate the instances for the topology of the entrywise metric, in which the balls live
  have : @CompactSpace G PseudoMetricSpace.toUniformSpace.toTopologicalSpace :=
    Bg.RotationGroupCompact.proof 3
  have : @Measure.IsOpenPosMeasure G PseudoMetricSpace.toUniformSpace.toTopologicalSpace
    _ μ := hHaar.toIsOpenPosMeasure
  have : @BorelSpace G PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ := ⟨rfl⟩
  obtain ⟨m, hm, hball⟩ := CompactBallMass.exists_pos_le_measure_ball μ hε
  have htop : min m 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hpos : 0 < (min m 1).toReal :=
    ENNReal.toReal_pos (lt_min hm zero_lt_one).ne' htop
  refine ⟨(min m 1).toReal ^ k, pow_pos hpos k, fun X _ hX O => ?_⟩
  have hS : {O' : X → G | ∀ x, dist (O' x) (O x) < ε}
      = Set.univ.pi fun x => ball (O x) ε := by
    ext O'
    simp [mem_ball]
  change MeasurableSet {O' : X → G | ∀ x, dist (O' x) (O x) < ε} ∧
    ENNReal.ofReal ((min m 1).toReal ^ k)
      ≤ (Measure.pi fun _ : X => μ) {O' : X → G | ∀ x, dist (O' x) (O x) < ε}
  rw [hS]
  refine ⟨MeasurableSet.univ_pi fun _ => measurableSet_ball, ?_⟩
  rw [Measure.pi_pi, ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal htop]
  calc min m 1 ^ k ≤ min m 1 ^ Fintype.card X :=
        pow_le_pow_right_of_le_one' (min_le_right _ _) hX
    _ = ∏ _x : X, min m 1 := by rw [Finset.prod_const, Finset.card_univ]
    _ ≤ ∏ x, μ (ball (O x) ε) :=
        Finset.prod_le_prod fun x _ => (min_le_left _ _).trans (hball (O x))

end SigmaModel
