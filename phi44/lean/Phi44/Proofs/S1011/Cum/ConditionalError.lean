module

public import Phi44.Proofs.S1011.Cum.ConditionalAffine
import Phi44.Proofs.S1011.Cum.InterpolationAverage
import Phi44.Proofs.S7b.Ord5.Geometry
import Phi44.Proofs.S7b.Ord5.Setup

/-!
# Averaged errors in an affine posterior interpolation

The cumulant error needed when replacing an interpolated potential
by the Gaussian potential, paper lines 3720–3722.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Matrix ContDiff ENNReal

namespace Phi44.Proofs.Cum

variable {b N : ℕ} [NeZero b] [NeZero N]

/-- An averaged bound on the inserted cumulant gives an averaged
absolute error for the conditional cumulant at the endpoints. -/
theorem averaged_conditional_cumulant_difference
    (μ : Measure (TorusField N)) [SFinite μ]
    {W G : TorusField (b * N) → ℝ}
    (hW : ContDiff ℝ ∞ W) (hGs : ContDiff ℝ ∞ G) (hG : HasExpGrowth G)
    {c : ℝ} (hc : 0 < c)
    (hco : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, HessianGE c (conditionalPotential b (fun x => W x + s * G x) z))
    {l : ℕ} (hl : 1 ≤ l) (F : Fin l → TorusField (b * N) → ℝ) (hF : ∀ j, HasExpGrowth (F j))
    {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ s ∈ Ioc (0 : ℝ) 1,
      (∫⁻ z, ENNReal.ofReal |jointCumulant
        (conditionalLaw b (fun x => W x + s * G x) z) (Fin.cons G F)| ∂μ) ≤ ENNReal.ofReal B) :
    let E := fun z => jointCumulant (conditionalLaw b (fun x => W x + G x) z) F -
      jointCumulant (conditionalLaw b W z) F
    Integrable E μ ∧ (∫ z, |E z| ∂μ) ≤ B := by
  let A (p : ℝ × TorusField N) :=
    -jointCumulant (conditionalLaw b (fun x => W x + p.1 * G x) p.2) (Fin.cons G F)
  have hA : Measurable A := (affine_conditional_cumulant_measurable hW.continuous.measurable
    hGs.continuous.measurable (Fin.cons G F) (fun j => Fin.cases hG.1.measurable
      (fun i => (hF i).1.measurable) j)).neg
  have he (z : TorusField N) :
      jointCumulant (conditionalLaw b (fun x => W x + G x) z) F -
        jointCumulant (conditionalLaw b W z) F = ∫ s in (0 : ℝ)..1, A (s,z) := by
    simpa only [one_mul, zero_mul, add_zero, A] using
      (affine_conditional_cumulant_difference hW hGs hG hc z (fun s hs => hco s hs z) hl F hF)
  dsimp only
  simp_rw [he]
  exact interpolation_average_bound μ A hA hB (fun s hs => by simpa only [A, abs_neg] using h s hs)

end Phi44.Proofs.Cum
