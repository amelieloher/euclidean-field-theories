module

public import Phi44.Proofs.S1011.Cum.ForcingError
import Phi44.Proofs.S1011.Cum.RoughForcing
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring

/-!
# Assembling the local Wick forcing

The sum of the two terms in (e.recursion), using the rough marginal
estimate and the Gaussian covariance comparison at paper lines 3718–3735.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Matrix ContDiff ENNReal

namespace Phi44.Proofs.Cum

variable {b N : ℕ} [NeZero b] [NeZero N]
variable {V B G H F : TorusField (b * N) → ℝ}

/-- Assemble the two interpolation errors and the reference readout.
Here B is the primed energy, G is its difference from V, and H is the
difference between the two tuned energies. The rough and third-cumulant
inputs are the corresponding conclusions of Lemma 11.1. -/
theorem conditional_forcing_bound
    (μ η μref : Measure (TorusField N))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    (hB : ContDiff ℝ ∞ B) (hV : ContDiff ℝ ∞ V)
    (hHs : ContDiff ℝ ∞ H) (hGs : ContDiff ℝ ∞ G)
    (hH : HasExpGrowth H) (hG : HasExpGrowth G) (hF : HasExpGrowth F)
    (hVB : (fun x => V x + G x) = B)
    (hGH : ∀ s ∈ Icc (0 : ℝ) 1, HasExpGrowth (fun x => B x + s * H x - V x))
    {c : ℝ} (hc : 0 < c)
    (hco : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, ∀ z,
      HessianGE c (conditionalPotential b (fun x => V x + u * (B x + s * H x - V x)) z))
    {M K E₁ E₂ E₃ E₄ q Θ : ℝ} (hM : 0 ≤ M) (hE₁ : 0 ≤ E₁)
    (hμ : ∀ x : TorusSite N, (∫⁻ φ, ENNReal.ofReal (Real.exp (8 * |φ x|)) ∂μ) ≤ ENNReal.ofReal M)
    (hη : ∀ x : TorusSite N, (∫⁻ φ, ENNReal.ofReal (Real.exp (8 * |φ x|)) ∂η) ≤ ENNReal.ofReal M)
    (htriple : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Ioc (0 : ℝ) 1,
      (∫⁻ z, ENNReal.ofReal |jointCumulant
        (conditionalLaw b (fun x => V x + u * (B x + s * H x - V x)) z)
        ![F,H,fun x => B x + s * H x - V x]| ∂μ) ≤ ENNReal.ofReal E₁)
    (hstar : ∀ s ∈ Ioc (0 : ℝ) 1, ∃ f, IsStarBound
      (fun z => covariance F G (conditionalLaw b (fun x => V x + s * G x) z)) f ∧ starSum f ≤ K)
    (hrough : ∀ (T : TorusField N → ℝ) f, IsStarBound T f → starSum f ≤ K →
      Integrable T μ ∧ Integrable T η ∧ |(∫ z, T z ∂μ) - ∫ z, T z ∂η| ≤ E₂)
    (hCovI : Integrable (fun z => covariance F H (conditionalLaw b V z)) μ)
    (hCompare : |(∫ z, covariance F H (conditionalLaw b V z) ∂μ) -
      ∫ z, covariance F H (conditionalLaw b V z) ∂μref| ≤ E₃)
    (hRef : |(∫ z, covariance F H (conditionalLaw b V z) ∂μref) - 6 * q * Θ| ≤ E₄) :
    let PA := condExp b (fun x => B x + H x) F
    let PB := condExp b B F
    let P := condExp b V F
    let R₁ := fun z => PA z - PB z
    let R₂ := fun z => PB z - P z
    let R := (∫ z, R₁ z ∂μ) + ((∫ z, R₂ z ∂μ) - ∫ z, R₂ z ∂η)
    Integrable R₁ μ ∧ Integrable R₂ μ ∧ Integrable R₂ η ∧
      |R + 6 * q * Θ| ≤ E₁ + E₂ + E₃ + E₄ := by
  obtain ⟨hI₁, ht₁⟩ := forcing_mean_replacement μ hV hB hHs hH hF hGH hc hco hE₁ htriple hCovI
  have hcVG (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (z : TorusField N) :
      HessianGE c (conditionalPotential b (fun x => V x + s * G x) z) := by
    have hh := hco 0 ⟨le_rfl, zero_le_one⟩ s hs z
    have he (x : TorusField (b * N)) : B x - V x = G x := by
      rw [← hVB]
      exact add_sub_cancel_left _ _
    simpa only [zero_mul, add_zero, he] using hh
  obtain ⟨hI₂, hI₂', ht₂⟩ := forcing_mean_rough μ η hV hGs hG hF hc hcVG hM hμ hη hstar hrough
  rw [hVB] at hI₂ hI₂' ht₂
  dsimp only
  refine ⟨hI₁, hI₂, hI₂', ?_⟩
  let a := ∫ z, condExp b (fun x => B x + H x) F z - condExp b B F z ∂μ
  let d := (∫ z, condExp b B F z - condExp b V F z ∂μ) -
    ∫ z, condExp b B F z - condExp b V F z ∂η
  let k := ∫ z, covariance F H (conditionalLaw b V z) ∂μ
  let l := ∫ z, covariance F H (conditionalLaw b V z) ∂μref
  change |a + d + 6 * q * Θ| ≤ _
  rw [show a + d + 6 * q * Θ = (a + k) + d - (k - l) - (l - 6 * q * Θ) by ring]
  exact (abs_sub _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add ((abs_add_le ..).trans (add_le_add ht₁ ht₂)) hCompare)) hRef)

end Phi44.Proofs.Cum
