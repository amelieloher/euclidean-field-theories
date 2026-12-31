module

public import Phi44.Proofs.S1011.Cum.ConditionalCovarianceError
import Phi44.Proofs.S1011.Cum.InterpolationAverage
import Mathlib.Tactic.Ring

/-!
# The two interpolated contributions to the Wick forcing

The covariance replacement and the rough mean comparison at paper
lines 3718–3722.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Matrix ContDiff ENNReal

namespace Phi44.Proofs.Cum

variable {b N : ℕ} [NeZero b] [NeZero N]
variable {W B H F : TorusField (b * N) → ℝ}

/-- The averaged difference between two conditional means is minus
the Gaussian covariance, up to the averaged third-cumulant error. -/
theorem forcing_mean_replacement (μ : Measure (TorusField N)) [SFinite μ]
    (hW : ContDiff ℝ ∞ W) (hB : ContDiff ℝ ∞ B) (hHs : ContDiff ℝ ∞ H)
    (hH : HasExpGrowth H) (hF : HasExpGrowth F)
    (hG : ∀ s ∈ Icc (0 : ℝ) 1, HasExpGrowth (fun x => B x + s * H x - W x))
    {c : ℝ} (hc : 0 < c)
    (hco : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, ∀ z,
      HessianGE c (conditionalPotential b (fun x => W x + u * (B x + s * H x - W x)) z))
    {E : ℝ} (hE : 0 ≤ E)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Ioc (0 : ℝ) 1,
      (∫⁻ z, ENNReal.ofReal |jointCumulant
        (conditionalLaw b (fun x => W x + u * (B x + s * H x - W x)) z)
        ![F,H,fun x => B x + s * H x - W x]| ∂μ) ≤ ENNReal.ofReal E)
    (hCovI : Integrable (fun z => covariance F H (conditionalLaw b W z)) μ) :
    let R := fun z => condExp b (fun x => B x + H x) F z - condExp b B F z
    Integrable R μ ∧ |(∫ z, R z ∂μ) + ∫ z, covariance F H (conditionalLaw b W z) ∂μ| ≤ E := by
  let V (s : ℝ) (x : TorusField (b * N)) := B x + s * H x
  let C (s : ℝ) (z : TorusField N) := jointCumulant (conditionalLaw b (V s) z) ![F,H]
  let C₀ (z : TorusField N) := covariance F H (conditionalLaw b W z)
  let A (p : ℝ × TorusField N) := C₀ p.2 - C p.1 p.2
  have hC (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (z : TorusField N) :
      HessianGE c (conditionalPotential b (V s) z) := by
    have hh := hco s hs 1 ⟨zero_le_one, le_rfl⟩ z
    convert hh using 2
    funext x
    simp only [V, one_mul]
    ring
  have hC₀ (z : TorusField N) : HessianGE c (conditionalPotential b W z) := by
    simpa only [zero_mul, add_zero] using hco 0 ⟨le_rfl, zero_le_one⟩ 0 ⟨le_rfl, zero_le_one⟩ z
  have hV (s : ℝ) : ContDiff ℝ ∞ (V s) := hB.add (contDiff_const.mul hHs)
  have hcumb (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (z : TorusField N) :
      covariance F H (conditionalLaw b (V s) z) = C s z :=
    conditional_covariance_pair (hV s) hc (hC s hs z) hF hH
  have hcumb₀ (z : TorusField N) : C₀ z = jointCumulant (conditionalLaw b W z) ![F,H] :=
    conditional_covariance_pair hW hc (hC₀ z) hF hH
  have hm : ∀ j : Fin 2, Measurable ((![F,H] : Fin 2 → TorusField (b * N) → ℝ) j) := by
    intro j
    fin_cases j <;> first | exact hF.1.measurable | exact hH.1.measurable
  have hmC : Measurable (fun p : ℝ × TorusField N => C p.1 p.2) :=
    affine_conditional_cumulant_measurable hB.continuous.measurable hHs.continuous.measurable _ hm
  have hm₀ : Measurable C₀ := by
    rw [funext hcumb₀]
    have hme := affine_conditional_cumulant_measurable hW.continuous.measurable
      (G := fun _ => 0) measurable_const _ hm
    simpa only [Function.comp_def, Prod.fst, Prod.snd, mul_zero, add_zero, id_eq] using hme.comp (measurable_const (a := (0 : ℝ)).prodMk measurable_id)
  have hA : Measurable A := (hm₀.comp measurable_snd).sub hmC
  have hL (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) :
      (∫⁻ z, ENNReal.ofReal |A (s,z)| ∂μ) ≤ ENNReal.ofReal E := by
    let G := fun x => V s x - W x
    have hGs : ContDiff ℝ ∞ G := (hV s).sub hW
    obtain ⟨hi, hI⟩ := averaged_conditional_covariance_difference μ hW hGs (hG s ⟨hs.1.le, hs.2⟩) hF hH hc
      (hco s ⟨hs.1.le, hs.2⟩) hE (h s ⟨hs.1.le, hs.2⟩)
    have he (z : TorusField N) : A (s,z) =
        -(covariance F H (conditionalLaw b (fun x => W x + G x) z) - C₀ z) := by
      have hh : (fun x => W x + G x) = V s := by funext x; dsimp only [G]; ring
      rw [hh, hcumb s ⟨hs.1.le, hs.2⟩ z]
      exact (neg_sub _ _).symm
    simp_rw [he, abs_neg]
    rw [← ofReal_integral_eq_lintegral_ofReal hi.abs (ae_of_all _ fun _ => abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hI
  obtain ⟨hI, hav⟩ := interpolation_average_bound μ A hA hE hL
  let R := fun z => condExp b (fun x => B x + H x) F z - condExp b B F z
  have he (z : TorusField N) : R z + C₀ z = ∫ s in (0 : ℝ)..1, A (s,z) := by
    have hh := affine_conditional_mean_difference hB hHs hH hF hc z (fun s hs => hC s hs z)
    change R z = ∫ s in (0 : ℝ)..1, -C s z at hh
    have hCF : ∀ j : Fin 2, HasExpGrowth ((![F,H] : Fin 2 → TorusField (b * N) → ℝ) j) := by
      intro j
      fin_cases j <;> first | exact hF | exact hH
    have hcont : ContinuousOn (fun s => C s z) (Icc 0 1) :=
      affine_conditional_cumulant_continuousOn hB hHs hH hc z (fun s hs => hC s hs z) (by decide)
        ![F,H] hCF
    change R z + C₀ z = ∫ s in (0 : ℝ)..1, C₀ z - C s z
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (hcont.intervalIntegrable_of_Icc zero_le_one), intervalIntegral.integral_const,
      hh, intervalIntegral.integral_neg]
    simp only [sub_zero, one_smul]
    ring
  have hsum : Integrable (fun z => R z + C₀ z) μ := (funext he).symm ▸ hI
  have hR : Integrable R μ := by
    have hh := hsum.sub (show Integrable C₀ μ from hCovI)
    have hR' : (fun z => R z + C₀ z) - C₀ = R := by
      funext z
      exact add_sub_cancel_right (R z) (C₀ z)
    rwa [hR'] at hh
  change Integrable R μ ∧ |(∫ z, R z ∂μ) + ∫ z, C₀ z ∂μ| ≤ E
  refine ⟨hR, ?_⟩
  rw [← integral_add hR hCovI]
  refine abs_integral_le_integral_abs.trans ?_
  change (∫ z, |R z + C₀ z| ∂μ) ≤ E
  simp_rw [he]
  exact hav

end Phi44.Proofs.Cum
