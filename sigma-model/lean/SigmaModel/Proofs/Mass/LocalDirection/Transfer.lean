module

public import SigmaModel.Proofs.Mass.LocalDirection.Estimates

/-! L6262 and L6269: transfer the approximation to the microscopic mean direction. -/

public section

namespace SigmaModel.MassLocalDirection

open MeasureTheory
open scoped ENNReal

theorem transfer_closeness {n R P ℓ : ℕ} [NeZero R] [NeZero P]
    {β p K D : ℝ} (hR : ℓ ≤ R) (hP : ℓ ≤ P) (hD : 0 ≤ D)
    {y : (MobOffset ℓ → Amb n) → Amb n} (hy : Continuous y)
    (transfer : ∀ (F : Config (MobOffset ℓ) n → ℝ), Measurable F →
        ∀ d : ℝ, 0 ≤ d →
        (∀ o : Site P P, eLpNorm (fun q => F (mobCellSpins o q)) (ENNReal.ofReal (4 * p))
          (torusLaw β P P n) ≤ ENNReal.ofReal d) →
        ∀ o : Site R R, eLpNorm (fun q => F (mobCellSpins o q)) (ENNReal.ofReal p)
          (torusLaw β R R n) ≤ ENNReal.ofReal (K * d))
    (hc : ∀ o : Site P P,
      eLpNorm (fun q => y (ambient (mobCellSpins o q)) - meanDir q (square o ℓ))
        (ENNReal.ofReal (4 * p)) (torusLaw β P P n) ≤ ENNReal.ofReal D) :
    ∀ o : Site R R,
      eLpNorm (fun q => y (ambient (mobCellSpins o q)) - meanDir q (square o ℓ))
        (ENNReal.ofReal p) (torusLaw β R R n) ≤ ENNReal.ofReal (K * D) := by
  let F (q : Config (MobOffset ℓ) n) := ‖y (ambient q) - meanDir q Finset.univ‖
  have hF : Measurable F :=
    ((continuous_direction hy).measurable.sub (measurable_mean _)).norm
  have hread {T : ℕ} [NeZero T] (hT : ℓ ≤ T) (o : Site T T) (r : ℝ) :
      eLpNorm (fun q => F (mobCellSpins o q)) (ENNReal.ofReal r) (torusLaw β T T n) =
        eLpNorm (fun q => y (ambient (mobCellSpins o q)) - meanDir q (square o ℓ))
          (ENNReal.ofReal r) (torusLaw β T T n) := by
    have hm : Measurable (fun q : Config (Site T T) n =>
        y (ambient (mobCellSpins o q)) - meanDir q (square o ℓ)) :=
      ((continuous_direction hy).comp (continuous_cell o)).measurable.sub (measurable_mean _)
    have he : (fun q => F (mobCellSpins o q)) =
        (fun q => ‖y (ambient (mobCellSpins o q)) - meanDir q (square o ℓ)‖) := by
      funext q
      dsimp [F]
      rw [mean_cell o hT q]
    rw [he, eLpNorm_norm _ hm.aestronglyMeasurable]
  intro o
  rw [← hread hR o p]
  exact transfer F hF D hD (fun a => (hread hP a (4 * p)).trans_le (hc a)) o

end SigmaModel.MassLocalDirection
