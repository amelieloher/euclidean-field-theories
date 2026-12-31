module

public import SigmaModel.Statements.Geom.Profile
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Plane radial integration for P2:L3982 and L4149. -/

public section

open MeasureTheory Set Filter

namespace SigmaModel.InsertionEnergyAux

theorem radial_integrable_iff (f : ℝ → ℝ) :
    Integrable (fun x : E2 => f ‖x‖) ↔
      IntegrableOn (fun r => r * f r) (Ioi 0) := by
  simpa [E2, smul_eq_mul] using
    (integrable_fun_norm_addHaar (volume : Measure E2) (f := f))

theorem radial_integral (f : ℝ → ℝ) :
    (∫ x : E2, f ‖x‖) = 2 * Real.pi * ∫ r in Ioi 0, r * f r := by
  rw [integral_fun_norm_addHaar]
  simp [E2, Measure.real, EuclideanSpace.volume_ball_fin_two, Real.pi_pos.le,
    smul_eq_mul, mul_assoc]

/-- Radial primitive for the squared reciprocal of a quadratic denominator. -/
theorem quadratic_radial (t R : ℝ) (hR : 0 ≤ R) (h : 0 < R ^ 2 + t ^ 2) :
    IntegrableOn (fun r : ℝ => r / (r ^ 2 + t ^ 2) ^ 2) (Ioi R) ∧
      (∫ r in Ioi R, r / (r ^ 2 + t ^ 2) ^ 2) = 1 / (2 * (R ^ 2 + t ^ 2)) := by
  let g := fun r : ℝ => (-1 / 2) * (r ^ 2 + t ^ 2)⁻¹
  have hg : ∀ r ∈ Ici R, HasDerivAt g (r / (r ^ 2 + t ^ 2) ^ 2) r := by
    intro r hr
    have hr' : R ≤ r := hr
    have hn : r ^ 2 + t ^ 2 ≠ 0 := by
      have := pow_le_pow_left₀ hR hr' 2
      linarith
    have hd := ((hasDerivAt_id r).fun_pow 2).fun_add (hasDerivAt_const r (t ^ 2))
    have he := HasDerivAt.const_mul (-1 / 2 : ℝ) (hd.inv hn)
    convert he using 1
    · funext s
      rfl
    · simp only [id_eq, Nat.cast_ofNat, Nat.reduceSubDiff, pow_one, mul_one, add_zero]
      ring
  have hpos : ∀ r ∈ Ioi R, 0 ≤ r / (r ^ 2 + t ^ 2) ^ 2 := by
    intro r hr
    exact div_nonneg (hR.trans hr.le) (sq_nonneg _)
  have htop : Tendsto (fun r : ℝ => r ^ 2 + t ^ 2) atTop atTop := by
    apply tendsto_atTop_mono (fun r => le_add_of_nonneg_right (sq_nonneg t))
    exact tendsto_pow_atTop (by decide)
  have hlim : Tendsto g atTop (nhds 0) := by
    simpa [g] using htop.inv_tendsto_atTop.const_mul (-1 / 2 : ℝ)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hg hpos hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hg hpos hlim]
  dsimp [g]
  field_simp
  ring

/-- Mass of the stereographic density, independent of the positive scale. -/
theorem uncut_radial (t : ℝ) (ht : 0 < t) :
    Integrable (fun x : E2 => t ^ 2 / (‖x‖ ^ 2 + t ^ 2) ^ 2) ∧
      (∫ x : E2, t ^ 2 / (‖x‖ ^ 2 + t ^ 2) ^ 2) = Real.pi := by
  obtain ⟨hi, he⟩ := quadratic_radial t 0 le_rfl (by positivity)
  have heq : (fun r : ℝ => r * (t ^ 2 / (r ^ 2 + t ^ 2) ^ 2)) =
      fun r => t ^ 2 * (r / (r ^ 2 + t ^ 2) ^ 2) := by
    funext r
    ring
  constructor
  · rw [radial_integrable_iff (fun r => t ^ 2 / (r ^ 2 + t ^ 2) ^ 2), heq]
    exact hi.const_mul _
  · rw [radial_integral (fun r => t ^ 2 / (r ^ 2 + t ^ 2) ^ 2), heq, integral_const_mul, he]
    simp only [zero_pow two_ne_zero, zero_add]
    field_simp

/-- Change of variables by an invertible real linear chart. -/
theorem linear_integral (A : E2 ≃L[ℝ] E2) {f : E2 → ℝ}
    (hf : Measurable f) (hint : Integrable f) :
    Integrable (fun x => f (A x)) ∧
      (∫ x, f (A x)) = (∫ x, f x) / |LinearMap.det A.toLinearEquiv.toLinearMap| := by
  let d := LinearMap.det A.toLinearEquiv.toLinearMap
  have hd : d ≠ 0 := by
    rw [show d = ↑(LinearEquiv.det A.toLinearEquiv) from
      (LinearEquiv.coe_det _).symm]
    exact Units.ne_zero _
  have hm : Measure.map A (volume : Measure E2) = ENNReal.ofReal |d⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hd
  have hmeas := A.continuous.measurable
  constructor
  · apply (integrable_map_measure hf.aestronglyMeasurable hmeas.aemeasurable).mp
    rw [hm]
    apply hint.smul_measure
    exact ENNReal.ofReal_ne_top
  · rw [← integral_map hmeas.aemeasurable hf.aestronglyMeasurable, hm,
      integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul, abs_inv]
    ring

end SigmaModel.InsertionEnergyAux
