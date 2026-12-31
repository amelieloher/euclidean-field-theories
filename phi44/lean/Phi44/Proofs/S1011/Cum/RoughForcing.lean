module

public import Phi44.Proofs.S1011.Cum.ConditionalCovarianceError
import Phi44.Proofs.S1011.Cum.InterpolationDifference
import Phi44.Proofs.S1011.Cum.StarMoments
import Mathlib.Tactic.Ring

/-!
# Rough comparison of the posterior means

The second forcing term of (e.recursion), paper line 3718.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Matrix ContDiff ENNReal

namespace Phi44.Proofs.Cum

variable {b N : ℕ} [NeZero b] [NeZero N]
variable {W G F : TorusField (b * N) → ℝ}

/-- The rough comparison can be applied inside the parameter integral.
Centering at the zero coarse field supplies an integrable majorant
without choosing the star weights measurably in the parameter. -/
theorem forcing_mean_rough (μ η : Measure (TorusField N))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    (hW : ContDiff ℝ ∞ W) (hGs : ContDiff ℝ ∞ G) (hG : HasExpGrowth G) (hF : HasExpGrowth F)
    {c : ℝ} (hc : 0 < c)
    (hco : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, HessianGE c (conditionalPotential b (fun x => W x + s * G x) z))
    {M K E : ℝ} (hM : 0 ≤ M)
    (hμ : ∀ x : TorusSite N, (∫⁻ φ, ENNReal.ofReal (Real.exp (8 * |φ x|)) ∂μ) ≤ ENNReal.ofReal M)
    (hη : ∀ x : TorusSite N, (∫⁻ φ, ENNReal.ofReal (Real.exp (8 * |φ x|)) ∂η) ≤ ENNReal.ofReal M)
    (hstar : ∀ s ∈ Ioc (0 : ℝ) 1, ∃ f, IsStarBound
      (fun z => covariance F G (conditionalLaw b (fun x => W x + s * G x) z)) f ∧ starSum f ≤ K)
    (hrough : ∀ (T : TorusField N → ℝ) f, IsStarBound T f → starSum f ≤ K →
      Integrable T μ ∧ Integrable T η ∧ |(∫ z, T z ∂μ) - ∫ z, T z ∂η| ≤ E) :
    let R := fun z => condExp b (fun x => W x + G x) F z - condExp b W F z
    Integrable R μ ∧ Integrable R η ∧ |(∫ z, R z ∂μ) - ∫ z, R z ∂η| ≤ E := by
  let V (s : ℝ) (x : TorusField (b * N)) := W x + s * G x
  let C (s : ℝ) (z : TorusField N) := jointCumulant (conditionalLaw b (V s) z) ![F,G]
  let A (p : ℝ × TorusField N) := C p.1 0 - C p.1 p.2
  have hFG : ∀ j : Fin 2, HasExpGrowth ((![F,G] : Fin 2 → TorusField (b * N) → ℝ) j) := by
    intro j
    fin_cases j <;> first | exact hF | exact hG
  have hC (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (z : TorusField N) :
      covariance F G (conditionalLaw b (V s) z) = C s z :=
    conditional_covariance_pair (hW.add (contDiff_const.mul hGs)) hc (hco s hs z) hF hG
  have hmC : Measurable (fun p : ℝ × TorusField N => C p.1 p.2) :=
    affine_conditional_cumulant_measurable hW.continuous.measurable hGs.continuous.measurable _
      (fun j => (hFG j).1.measurable)
  have hmA : Measurable A := (hmC.comp (measurable_fst.prodMk measurable_const)).sub hmC
  have hstar' (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) : ∃ f, IsStarBound (C s) f ∧ starSum f ≤ K := by
    obtain ⟨f, hf, hk⟩ := hstar s hs
    rw [funext (hC s ⟨hs.1.le, hs.2⟩)] at hf
    exact ⟨f, hf, hk⟩
  have hL (τ : Measure (TorusField N))
      (hτ : ∀ x : TorusSite N, (∫⁻ z, ENNReal.ofReal (Real.exp (8 * |z x|)) ∂τ) ≤ ENNReal.ofReal M)
      (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) :
      (∫⁻ z, ENNReal.ofReal |A (s,z)| ∂τ) ≤ ENNReal.ofReal (M * K) := by
    obtain ⟨f, hf, hk⟩ := hstar' s hs
    simpa only [A, abs_sub_comm (C s 0)] using
      ((star_centered_absolute_integral hf τ hM hτ).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hk hM)))
  have hdiff (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) :
      |(∫ z, A (s,z) ∂μ) - ∫ z, A (s,z) ∂η| ≤ E := by
    obtain ⟨f, hf, hk⟩ := hstar' s hs
    obtain ⟨hiμ, hiη, he⟩ := hrough (C s) f hf hk
    simp only [A, integral_sub (integrable_const _) hiμ, integral_sub (integrable_const _) hiη,
      integral_const, probReal_univ, one_smul]
    rw [show (C s 0 - ∫ z, C s z ∂μ) - (C s 0 - ∫ z, C s z ∂η) =
      -((∫ z, C s z ∂μ) - ∫ z, C s z ∂η) by ring, abs_neg]
    exact he
  obtain ⟨hiμ, hiη, hComp⟩ := interpolation_signed_difference μ η A hmA (hL μ hμ) (hL η hη) hdiff
  let R (z : TorusField N) := condExp b (fun x => W x + G x) F z - condExp b W F z
  have he (z : TorusField N) : R z - R 0 = ∫ s in (0 : ℝ)..1, A (s,z) := by
    have hh (z : TorusField N) : R z = ∫ s in (0 : ℝ)..1, -C s z :=
      affine_conditional_mean_difference hW hGs hG hF hc z (fun s hs => hco s hs z)
    have hcont (z : TorusField N) : ContinuousOn (fun s => C s z) (Icc 0 1) :=
      affine_conditional_cumulant_continuousOn hW hGs hG hc z (fun s hs => hco s hs z) (by decide)
        ![F,G] hFG
    change _ = ∫ s in (0 : ℝ)..1, C s 0 - C s z
    rw [hh z, hh 0, intervalIntegral.integral_sub
      ((hcont 0).intervalIntegrable_of_Icc zero_le_one) ((hcont z).intervalIntegrable_of_Icc zero_le_one),
      intervalIntegral.integral_neg, intervalIntegral.integral_neg]
    ring
  simp_rw [← he] at hiμ hiη hComp
  have hi {τ : Measure (TorusField N)} [IsProbabilityMeasure τ]
      (h : Integrable (fun z => R z - R 0) τ) : Integrable R τ := by
    have he' : (fun z => R z - R 0) + (fun _ => R 0) = R := funext fun _ => sub_add_cancel _ _
    rw [← he']
    exact h.add (integrable_const _)
  have hIμ := hi hiμ
  have hIη := hi hiη
  refine ⟨hIμ, hIη, ?_⟩
  rw [integral_sub hIμ (integrable_const _), integral_sub hIη (integrable_const _)] at hComp
  simp only [integral_const, probReal_univ, one_smul] at hComp
  convert hComp using 2
  ring

end Phi44.Proofs.Cum
