module

public import Phi44Eps.Defs.Core.Kernels
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Phi44Eps.Proofs.Foundations.GammaTwo.Bipolar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Radial integrals on `ℝ³`

Background for Lemma 19.2 (paper `paper/phi44eps.tex`, lines 8031–8081): the integral of a radial function, by bipolar coordinates, and the bound
`∫_{|q| ≤ s} |q|^{-β} dq ≤ 4π s^{3-β}` for `β ≤ 2`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Phi44Eps.Proofs.GammaConstant

/-- Integrals of radial functions. -/
theorem lintegral_radial {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q : Space, F ‖q‖ = .ofReal (4 * Real.pi) * ∫⁻ t in Ioi (0 : ℝ), .ofReal (t ^ 2) * F t := by
  have h := bipolarCoordinates (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (by simp) (fun t => F t.1) (by fun_prop)
  change _ = ∫⁻ t in GammaTwo.bipolarSet, _ at h
  rw [h, GammaTwo.setLIntegral_bipolarSet (by fun_prop), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  have h1 (s : ℝ) : ENNReal.ofReal (2 * Real.pi * t * s) * F t = ENNReal.ofReal (2 * Real.pi * t) * F t * ENNReal.ofReal s := by
    rw [ENNReal.ofReal_mul (p := 2 * Real.pi * t) (by positivity)]; ring
  simp only [h1]
  rw [lintegral_const_mul _ (by fun_prop), GammaTwo.lintegral_slice ht, mul_right_comm, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc (ENNReal.ofReal (4 * Real.pi)),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

/-- The profile of `|q|^{-β}` on the ball of radius `s`. -/
@[expose] noncomputable def ballProfile (s β t : ℝ) : ℝ≥0∞ := (Iic s).indicator (fun t => .ofReal (t ^ (-β))) t

theorem measurable_ballProfile (s β : ℝ) : Measurable (ballProfile s β) :=
  (by fun_prop : Measurable fun t : ℝ => ENNReal.ofReal (t ^ (-β))).indicator measurableSet_Iic

/-- `∫_{|q| ≤ s} |q|^{-β} dq ≤ 4π s^{3-β}` for `β ≤ 2`. -/
theorem lintegral_ballProfile_le {s β : ℝ} (hs : 0 < s) (hβ : β ≤ 2) :
    ∫⁻ q : Space, ballProfile s β ‖q‖ ≤ .ofReal (4 * Real.pi * s ^ (3 - β)) := by
  rw [lintegral_radial (measurable_ballProfile s β), ENNReal.ofReal_mul (p := 4 * Real.pi) (by positivity)]
  refine mul_le_mul_right ?_ _
  calc ∫⁻ t in Ioi (0 : ℝ), .ofReal (t ^ 2) * ballProfile s β t
      ≤ ∫⁻ t in Ioi (0 : ℝ), (Iic s).indicator (fun _ => .ofReal (s ^ (2 - β))) t := by
        refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) => ?_
        by_cases h : t ∈ Iic s
        · rw [ballProfile, indicator_of_mem h, indicator_of_mem h, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast, ← Real.rpow_add ht]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [show ((2 : ℕ) : ℝ) + -β = 2 - β by push_cast; ring]
          exact Real.rpow_le_rpow ht.le h (by linarith)
        · rw [ballProfile, indicator_of_notMem h, indicator_of_notMem h, mul_zero]
    _ = .ofReal (s ^ (3 - β)) := by
        rw [setLIntegral_indicator measurableSet_Iic, setLIntegral_const, Iic_inter_Ioi, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by positivity),
          ← Real.rpow_add_one hs.ne']
        congr 2
        ring

end Phi44Eps.Proofs.GammaConstant
