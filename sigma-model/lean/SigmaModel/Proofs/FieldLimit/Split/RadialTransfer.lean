module

public import SigmaModel.Statements.FieldLimit.Scale
public import SigmaModel.Proofs.Mass.LocalDirection.Read
public import SigmaModel.Proofs.Mob.TrialGradient.Direction
public import SigmaModel.Proofs.Mob.Nested.CellSums
public import SigmaModel.Proofs.Screen.PairScore.Geometry

/-! Transfer the cell-length moments used at L7922. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.FieldSplit

/-- On an embedded cell the normalized mean is the mean of the array of lifted offsets. -/
theorem mobMean_cell {n R d : ℕ} (a : Site R R) (hd : d ≤ R) (c : ℝ)
    (q : Config (Site R R) n) :
    mobMean c (square a d) q = mobMean c Finset.univ (mobCellSpins (s := d) a q) := by
  unfold mobMean
  rw [ScreenPairScore.square_card (Or.inr hd) (Or.inr hd),
    MobNested.square_sum a (Or.inr hd) (Or.inr hd)]
  simp [mobCellSpins, Fintype.card_prod, Fintype.card_fin, pow_two]

/-- The scalar transfer for the error from a normalized microscopic mean to
its direction applies on arbitrary translated cells, including wrapped ones. -/
theorem transfer_mean {n R P d : ℕ} [NeZero R] [NeZero P] {β p K D c : ℝ}
    (hdR : d ≤ R) (hdP : d ≤ P) (hK : 0 ≤ K)
    (hside : ∀ (a : Site 0 0) (F : Config (square a d) n → ℝ), Measurable F →
      eLpNorm (massRead (t := R) (w := R) Subtype.val F) (ENNReal.ofReal p)
        (torusLaw β R R n) ≤ ENNReal.ofReal K *
      eLpNorm (massRead (t := P) (w := P) Subtype.val F) (ENNReal.ofReal (4 * p))
        (torusLaw β P P n))
    (hc : ∀ a : Site P P,
      eLpNorm (fun q => mobMean c (square a d) q - meanDir q (square a d))
        (ENNReal.ofReal (4*p)) (torusLaw β P P n) ≤ ENNReal.ofReal D)
    (a : Site R R) :
    eLpNorm (fun q => mobMean c (square a d) q - meanDir q (square a d))
      (ENNReal.ofReal p) (torusLaw β R R n) ≤ ENNReal.ofReal (K*D) := by
  let F (q : Config (MobOffset d) n) :=
    ‖mobMean c Finset.univ q - meanDir q Finset.univ‖
  have hF : Measurable F := ((MobTrialGradientProof.measurable_mobMean _ _).sub
    (MassLocalDirection.measurable_mean _)).norm
  have hread {T : ℕ} [NeZero T] (hdT : d ≤ T) (o : Site T T) (qexp : ℝ) :
      eLpNorm (fun q => F (mobCellSpins o q)) (ENNReal.ofReal qexp) (torusLaw β T T n) =
      eLpNorm (fun q => mobMean c (square o d) q - meanDir q (square o d))
        (ENNReal.ofReal qexp) (torusLaw β T T n) := by
    have hmeas : Measurable (fun q : Config (Site T T) n =>
        mobMean c (square o d) q - meanDir q (square o d)) :=
      (MobTrialGradientProof.measurable_mobMean _ _).sub
        (MassLocalDirection.measurable_mean _)
    rw [← eLpNorm_norm _ hmeas.aestronglyMeasurable]
    congr 1
    funext q
    unfold F
    rw [← mobMean_cell o hdT, MassLocalDirection.mean_cell o hdT]
  have h := MassLocalDirection.cell_transfer hside F hF a
  rw [hread hdR, hread hdP] at h
  exact h.trans (by rw [ENNReal.ofReal_mul hK]; gcongr; exact hc _)

end SigmaModel.FieldSplit
